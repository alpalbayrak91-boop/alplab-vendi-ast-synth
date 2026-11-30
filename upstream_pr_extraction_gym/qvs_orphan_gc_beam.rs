// SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
// SPDX-License-Identifier: MIT
//
// Quality-Weighted Vendi Diversity Beam Extractor with Root-Reachable Orphan GC:
//   src/extract/qvs_orphan_gc_beam.rs
//
// Closes three structural failure modes in naive e-graph beam extraction (cf. PR #48):
//   1. PR48-D1 (Orphan Cost Inflation): garbage-collects unreachable e-classes on every
//      candidate transition and evaluates exact root-reachable topological DAG cost.
//   2. PR48-D2 (Negative-Cost Descendant Cutoff Trap): clamps negative node costs to 0.0
//      when computing bottom-up admissibility lower bounds so negative-cost rewrites
//      are never unsoundly pruned.
//   3. PR48-D3 (Clone Collapse in Beam Width B): combines Incumbent-as-Ingredient
//      (FasterGreedyDag + FasterGreedyDagCoupledPostPass) with quality-weighted
//      Vendi / Jaccard-novelty beam selection (Nguyen & Dieng, ICML 2024,
//      https://arxiv.org/abs/2405.02449) to cross 2-step shared-cone barriers.

use super::*;
use crate::extract::faster_bottom_up::FasterBottomUpExtractor;
use crate::extract::faster_greedy_dag::FasterGreedyDagExtractor;
use crate::extract::faster_greedy_dag_coupled_postpass::FasterGreedyDagCoupledPostPassExtractor;
use ordered_float::NotNan;
use rustc_hash::{FxHashMap, FxHashSet};
use std::collections::VecDeque;

const BEAM_WIDTH: usize = 6;
const BEAM_ROUNDS: usize = 3;
const MAX_SWITCH_CLASSES: usize = 28;
const MAX_ALTS_PER_CLASS: usize = 4;
const DIVERSITY_LAMBDA: f64 = 0.18;

pub struct QvsOrphanGcBeamExtractor;

#[derive(Clone)]
pub struct BeamCandidate {
    pub choices: IndexMap<ClassId, NodeId>,
    pub dag_cost: f64,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum VisitState {
    Visiting,
    Visited,
}

impl QvsOrphanGcBeamExtractor {
    /// Collect valid roots present in `egraph` and their reachable e-class cone.
    fn reachable_classes_from_roots(egraph: &EGraph, roots: &[ClassId]) -> (Vec<ClassId>, FxHashSet<ClassId>) {
        let valid_roots: Vec<ClassId> = roots
            .iter()
            .filter(|rt| egraph.classes().get(*rt).is_some())
            .cloned()
            .collect();
        let mut cone: FxHashSet<ClassId> = FxHashSet::default();
        let mut q: VecDeque<ClassId> = VecDeque::new();
        for rt in &valid_roots {
            if cone.insert(rt.clone()) {
                q.push_back(rt.clone());
            }
        }
        while let Some(cid) = q.pop_front() {
            if let Some(cls) = egraph.classes().get(&cid) {
                for nid in &cls.nodes {
                    for ch_nid in &egraph[nid].children {
                        let ch_cid = egraph.nid_to_cid(ch_nid);
                        if cone.insert(ch_cid.clone()) {
                            q.push_back(ch_cid.clone());
                        }
                    }
                }
            }
        }
        (valid_roots, cone)
    }

    /// Sign-safe nonnegative bottom-up lower bound (closes PR48-D2) + guaranteed acyclic fallback map.
    fn compute_sign_safe_bounds_and_fallback(
        egraph: &EGraph,
        valid_roots: &[ClassId],
        cone: &FxHashSet<ClassId>,
    ) -> (FxHashMap<ClassId, f64>, IndexMap<ClassId, NodeId>) {
        let bu_res = FasterBottomUpExtractor.extract(egraph, valid_roots);
        let mut nonneg_lb: FxHashMap<ClassId, f64> = FxHashMap::default();
        for cid in cone {
            nonneg_lb.insert(cid.clone(), f64::INFINITY);
        }
        let mut changed = true;
        let mut guard = 0usize;
        let max_iters = cone.len().saturating_add(4);
        while changed && guard < max_iters {
            changed = false;
            guard += 1;
            for cid in cone {
                if let Some(cls) = egraph.classes().get(cid) {
                    let mut best = *nonneg_lb.get(cid).unwrap_or(&f64::INFINITY);
                    for nid in &cls.nodes {
                        let node = &egraph[nid];
                        let mut sum_c = node.cost.into_inner().max(0.0);
                        let mut finite = true;
                        for ch_nid in &node.children {
                            let ch_cid = egraph.nid_to_cid(ch_nid);
                            let ch_lb = *nonneg_lb.get(ch_cid).unwrap_or(&f64::INFINITY);
                            if !ch_lb.is_finite() {
                                finite = false;
                                break;
                            }
                            sum_c += ch_lb;
                        }
                        if finite && sum_c + 1e-12 < best {
                            best = sum_c;
                            changed = true;
                        }
                    }
                    nonneg_lb.insert(cid.clone(), best);
                }
            }
        }
        (nonneg_lb, bu_res.choices)
    }

    /// Root-reachable Orphan Garbage Collection + cycle-safe completion + exact DAG cost (closes PR48-D1).
    fn orphan_gc_rebuild_and_eval(
        egraph: &EGraph,
        valid_roots: &[ClassId],
        raw_choices: &IndexMap<ClassId, NodeId>,
        fallback_choices: &IndexMap<ClassId, NodeId>,
    ) -> Option<BeamCandidate> {
        let mut completed: IndexMap<ClassId, NodeId> = raw_choices.clone();
        let mut work: Vec<ClassId> = valid_roots.to_vec();
        let mut seen: FxHashSet<ClassId> = FxHashSet::default();
        while let Some(cid) = work.pop() {
            if !seen.insert(cid.clone()) {
                continue;
            }
            let chosen_nid = if let Some(nid) = completed.get(&cid) {
                nid.clone()
            } else if let Some(fb_nid) = fallback_choices.get(&cid) {
                completed.insert(cid.clone(), fb_nid.clone());
                fb_nid.clone()
            } else {
                return None;
            };
            let node = &egraph[&chosen_nid];
            if node.eclass != cid {
                return None;
            }
            for ch_nid in &node.children {
                work.push(egraph.nid_to_cid(ch_nid).clone());
            }
        }

        let mut state: FxHashMap<ClassId, VisitState> = FxHashMap::default();
        let mut stack: Vec<(ClassId, bool)> = Vec::new();
        let mut reachable_order: Vec<ClassId> = Vec::new();
        for rt in valid_roots {
            if !state.contains_key(rt) {
                stack.push((rt.clone(), false));
            }
            while let Some((cid, expanded)) = stack.pop() {
                if expanded {
                    state.insert(cid.clone(), VisitState::Visited);
                    reachable_order.push(cid);
                    continue;
                }
                match state.get(&cid).copied() {
                    Some(VisitState::Visited) => continue,
                    Some(VisitState::Visiting) => return None,
                    None => {
                        state.insert(cid.clone(), VisitState::Visiting);
                        stack.push((cid.clone(), true));
                        let nid = completed.get(&cid)?;
                        for ch_nid in &egraph[nid].children {
                            let ch_cid = egraph.nid_to_cid(ch_nid);
                            match state.get(ch_cid).copied() {
                                Some(VisitState::Visiting) => return None,
                                Some(VisitState::Visited) => {}
                                None => stack.push((ch_cid.clone(), false)),
                            }
                        }
                    }
                }
            }
        }

        let mut clean_choices: IndexMap<ClassId, NodeId> = IndexMap::with_capacity(reachable_order.len());
        let mut dag_cost = 0.0f64;
        for cid in reachable_order {
            if let Some(nid) = completed.get(&cid) {
                let c = egraph[nid].cost.into_inner();
                if !c.is_finite() || NotNan::new(c).is_err() {
                    return None;
                }
                dag_cost += c;
                clean_choices.insert(cid, nid.clone());
            }
        }
        if !dag_cost.is_finite() {
            return None;
        }
        Some(BeamCandidate {
            choices: clean_choices,
            dag_cost,
        })
    }

    fn choice_jaccard_similarity(a: &BeamCandidate, b: &BeamCandidate) -> f64 {
        if a.choices.is_empty() && b.choices.is_empty() {
            return 1.0;
        }
        let mut inter = 0usize;
        for (cid, nid_a) in &a.choices {
            if let Some(nid_b) = b.choices.get(cid) {
                if nid_a == nid_b {
                    inter += 1;
                }
            }
        }
        let union = a.choices.len() + b.choices.len() - inter;
        if union == 0 {
            1.0
        } else {
            (inter as f64) / (union as f64)
        }
    }

    pub fn beam_collision_vendi_vs2(beam: &[BeamCandidate]) -> f64 {
        let n = beam.len();
        if n <= 1 {
            return 1.0;
        }
        let mut sum_sq = 0.0f64;
        for i in 0..n {
            for j in 0..n {
                let kij = if i == j {
                    1.0
                } else {
                    Self::choice_jaccard_similarity(&beam[i], &beam[j])
                };
                sum_sq += kij * kij;
            }
        }
        let mean_sq = sum_sq / ((n * n) as f64);
        if mean_sq <= 1e-12 {
            1.0
        } else {
            1.0 / mean_sq
        }
    }

    fn select_qvs_diverse_beam(mut pool: Vec<BeamCandidate>, width: usize) -> Vec<BeamCandidate> {
        pool.sort_by(|x, y| {
            x.dag_cost
                .partial_cmp(&y.dag_cost)
                .unwrap_or(std::cmp::Ordering::Equal)
        });
        let mut unique: Vec<BeamCandidate> = Vec::new();
        for cand in pool {
            let is_dup = unique.iter().any(|u| {
                u.choices.len() == cand.choices.len()
                    && (u.dag_cost - cand.dag_cost).abs() <= 1e-12
                    && Self::choice_jaccard_similarity(u, &cand) >= 1.0 - 1e-12
            });
            if !is_dup {
                unique.push(cand);
            }
        }
        if unique.len() <= width {
            return unique;
        }
        let best_cost = unique[0].dag_cost;
        let scale = best_cost.abs().max(1.0);
        let mut selected: Vec<BeamCandidate> = Vec::with_capacity(width);
        let mut used = vec![false; unique.len()];
        selected.push(unique[0].clone());
        used[0] = true;

        while selected.len() < width {
            let mut best_idx: Option<usize> = None;
            let mut best_score = f64::NEG_INFINITY;
            for (idx, cand) in unique.iter().enumerate() {
                if used[idx] {
                    continue;
                }
                let excess = (cand.dag_cost - best_cost).max(0.0) / scale;
                let quality = 1.0 / (1.0 + excess);
                let max_sim = selected
                    .iter()
                    .map(|s| Self::choice_jaccard_similarity(s, cand))
                    .fold(0.0f64, f64::max);
                let novelty = 1.0 - max_sim;
                let qvs_utility = quality * (1.0 + DIVERSITY_LAMBDA * novelty);
                if qvs_utility > best_score {
                    best_score = qvs_utility;
                    best_idx = Some(idx);
                }
            }
            if let Some(chosen) = best_idx {
                used[chosen] = true;
                selected.push(unique[chosen].clone());
            } else {
                break;
            }
        }
        selected.sort_by(|x, y| {
            x.dag_cost
                .partial_cmp(&y.dag_cost)
                .unwrap_or(std::cmp::Ordering::Equal)
        });
        selected
    }
}

impl Extractor for QvsOrphanGcBeamExtractor {
    fn extract(&self, egraph: &EGraph, roots: &[ClassId]) -> ExtractionResult {
        let (valid_roots, cone) = Self::reachable_classes_from_roots(egraph, roots);
        if valid_roots.is_empty() {
            return ExtractionResult::default();
        }
        let (nonneg_lb, fallback_choices) = Self::compute_sign_safe_bounds_and_fallback(
            egraph,
            &valid_roots,
            &cone,
        );

        let inc_fast = FasterGreedyDagExtractor.extract(egraph, &valid_roots);
        let inc_post = FasterGreedyDagCoupledPostPassExtractor.extract(egraph, &valid_roots);

        let mut initial_pool: Vec<BeamCandidate> = Vec::new();
        if let Some(c_post) = Self::orphan_gc_rebuild_and_eval(
            egraph,
            &valid_roots,
            &inc_post.choices,
            &fallback_choices,
        ) {
            initial_pool.push(c_post);
        }
        if let Some(c_fast) = Self::orphan_gc_rebuild_and_eval(
            egraph,
            &valid_roots,
            &inc_fast.choices,
            &fallback_choices,
        ) {
            initial_pool.push(c_fast);
        }
        if let Some(c_bu) = Self::orphan_gc_rebuild_and_eval(
            egraph,
            &valid_roots,
            &fallback_choices,
            &fallback_choices,
        ) {
            initial_pool.push(c_bu);
        }
        if initial_pool.is_empty() {
            return inc_post;
        }

        let mut switchable: Vec<(ClassId, Vec<NodeId>, f64)> = Vec::new();
        for cid in &cone {
            if let Some(cls) = egraph.classes().get(cid) {
                if cls.nodes.len() < 2 {
                    continue;
                }
                let mut scored_nodes: Vec<(NodeId, f64)> = cls
                    .nodes
                    .iter()
                    .filter_map(|nid| {
                        let node = &egraph[nid];
                        let mut est = node.cost.into_inner();
                        for ch_nid in &node.children {
                            let ch_cid = egraph.nid_to_cid(ch_nid);
                            let lb = *nonneg_lb.get(ch_cid).unwrap_or(&f64::INFINITY);
                            if !lb.is_finite() {
                                return None;
                            }
                            est += lb;
                        }
                        if est.is_finite() {
                            Some((nid.clone(), est))
                        } else {
                            None
                        }
                    })
                    .collect();
                if scored_nodes.len() < 2 {
                    continue;
                }
                scored_nodes.sort_by(|a, b| a.1.partial_cmp(&b.1).unwrap_or(std::cmp::Ordering::Equal));
                let spread = (scored_nodes.last().unwrap().1 - scored_nodes[0].1).abs();
                let alts: Vec<NodeId> = scored_nodes
                    .into_iter()
                    .take(MAX_ALTS_PER_CLASS)
                    .map(|x| x.0)
                    .collect();
                switchable.push((cid.clone(), alts, spread));
            }
        }
        switchable.sort_by(|a, b| b.2.partial_cmp(&a.2).unwrap_or(std::cmp::Ordering::Equal));
        switchable.truncate(MAX_SWITCH_CLASSES);

        let mut beam = Self::select_qvs_diverse_beam(initial_pool, BEAM_WIDTH);

        if !switchable.is_empty() && cone.len() <= 25_000 {
            for _round in 0..BEAM_ROUNDS {
                let prev_best = beam[0].dag_cost;
                let mut next_pool: Vec<BeamCandidate> = beam.clone();
                for state in &beam {
                    for (cid, alts, _spread) in &switchable {
                        if !state.choices.contains_key(cid) {
                            continue;
                        }
                        for alt_nid in alts {
                            if state.choices.get(cid) == Some(alt_nid) {
                                continue;
                            }
                            let mut mutated = state.choices.clone();
                            mutated.insert(cid.clone(), alt_nid.clone());
                            if let Some(cand) = Self::orphan_gc_rebuild_and_eval(
                                egraph,
                                &valid_roots,
                                &mutated,
                                &fallback_choices,
                            ) {
                                next_pool.push(cand);
                            }
                        }
                    }
                }
                beam = Self::select_qvs_diverse_beam(next_pool, BEAM_WIDTH);
                if (prev_best - beam[0].dag_cost).abs() <= 1e-12 && _round >= 1 {
                    break;
                }
            }
        }

        ExtractionResult {
            choices: beam.remove(0).choices,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn closes_pr48_d1_orphan_cost_inflation() {
        let json = r#"{
            "nodes": {
                "Dead.0": {"op": "heavy_dead", "children": [], "eclass": "Dead", "cost": 50.0},
                "A.0": {"op": "use_dead", "children": ["Dead.0"], "eclass": "R", "cost": 12.0},
                "B.0": {"op": "clean_alt", "children": [], "eclass": "R", "cost": 20.0}
            },
            "root_eclasses": ["R"]
        }"#;
        let egraph: EGraph = serde_json::from_str(json).expect("valid egraph");
        let mut stale_raw: IndexMap<ClassId, NodeId> = IndexMap::new();
        stale_raw.insert(ClassId::from("Dead"), NodeId::from("Dead.0"));
        stale_raw.insert(ClassId::from("R"), NodeId::from("B.0"));
        let (_roots, cone) = QvsOrphanGcBeamExtractor::reachable_classes_from_roots(
            &egraph,
            &egraph.root_eclasses,
        );
        let (_lb, fb) = QvsOrphanGcBeamExtractor::compute_sign_safe_bounds_and_fallback(
            &egraph,
            &egraph.root_eclasses,
            &cone,
        );
        let cleaned = QvsOrphanGcBeamExtractor::orphan_gc_rebuild_and_eval(
            &egraph,
            &egraph.root_eclasses,
            &stale_raw,
            &fb,
        )
        .expect("valid cleaned candidate");
        assert_eq!(cleaned.choices.len(), 1);
        assert!(!cleaned.choices.contains_key(&ClassId::from("Dead")));
        assert!((cleaned.dag_cost - 20.0).abs() < EPSILON_ALLOWANCE);

        let res = QvsOrphanGcBeamExtractor.extract(&egraph, &egraph.root_eclasses);
        res.check(&egraph);
        assert!((res.dag_cost(&egraph, &egraph.root_eclasses).into_inner() - 20.0).abs() < EPSILON_ALLOWANCE);
    }

    #[test]
    fn closes_pr48_d2_negative_node_cost_cutoff_trap() {
        let json = r#"{
            "nodes": {
                "Neg.0": {"op": "credit_bonus", "children": [], "eclass": "Neg", "cost": -8.0},
                "Sub.0": {"op": "wrap", "children": ["Neg.0"], "eclass": "Sub", "cost": 15.0},
                "R.0": {"op": "greedy_trap", "children": [], "eclass": "R", "cost": 10.0},
                "R.1": {"op": "via_sub", "children": ["Sub.0"], "eclass": "R", "cost": 1.0}
            },
            "root_eclasses": ["R"]
        }"#;
        let egraph: EGraph = serde_json::from_str(json).expect("valid egraph");
        let (valid_roots, cone) = QvsOrphanGcBeamExtractor::reachable_classes_from_roots(
            &egraph,
            &egraph.root_eclasses,
        );
        let (nonneg_lb, _fb) = QvsOrphanGcBeamExtractor::compute_sign_safe_bounds_and_fallback(
            &egraph,
            &valid_roots,
            &cone,
        );
        assert!((*nonneg_lb.get(&ClassId::from("Neg")).unwrap() - 0.0).abs() < EPSILON_ALLOWANCE);
        let res = QvsOrphanGcBeamExtractor.extract(&egraph, &egraph.root_eclasses);
        res.check(&egraph);
        let dag = res.dag_cost(&egraph, &egraph.root_eclasses).into_inner();
        assert!((dag - 8.0).abs() < EPSILON_ALLOWANCE);
    }

    #[test]
    fn closes_pr48_d3_two_step_clone_valley_via_qvs_beam() {
        let json = r#"{
            "nodes": {
                "H.0": {"op": "shared_hub", "children": [], "eclass": "H", "cost": 18.0},
                "U.0": {"op": "u_solo", "children": [], "eclass": "U", "cost": 10.0},
                "U.1": {"op": "u_hub", "children": ["H.0"], "eclass": "U", "cost": 2.0},
                "V.0": {"op": "v_solo", "children": [], "eclass": "V", "cost": 10.0},
                "V.1": {"op": "v_hub", "children": ["H.0"], "eclass": "V", "cost": 2.0},
                "W.0": {"op": "w_solo", "children": [], "eclass": "W", "cost": 10.0},
                "W.1": {"op": "w_hub", "children": ["H.0"], "eclass": "W", "cost": 2.0},
                "N.0": {"op": "n0", "children": [], "eclass": "N", "cost": 0.0},
                "N.1": {"op": "n1", "children": [], "eclass": "N", "cost": 0.05},
                "N.2": {"op": "n2", "children": [], "eclass": "N", "cost": 0.10},
                "N.3": {"op": "n3", "children": [], "eclass": "N", "cost": 0.15},
                "N.4": {"op": "n4", "children": [], "eclass": "N", "cost": 0.20},
                "R.0": {"op": "root", "children": ["U.0", "V.0", "W.0", "N.0"], "eclass": "R", "cost": 1.0}
            },
            "root_eclasses": ["R"]
        }"#;
        let egraph: EGraph = serde_json::from_str(json).expect("valid egraph");
        let fast = FasterGreedyDagExtractor.extract(&egraph, &egraph.root_eclasses);
        let beam_res = QvsOrphanGcBeamExtractor.extract(&egraph, &egraph.root_eclasses);
        beam_res.check(&egraph);
        let fast_dag = fast.dag_cost(&egraph, &egraph.root_eclasses).into_inner();
        let beam_dag = beam_res.dag_cost(&egraph, &egraph.root_eclasses).into_inner();
        assert!((fast_dag - 31.0).abs() < EPSILON_ALLOWANCE);
        assert!((beam_dag - 25.0).abs() < EPSILON_ALLOWANCE);
    }

    #[test]
    fn dangling_root_safe_and_beam_vendi_vs2_exceeds_clone_collapse() {
        let json = r#"{
            "nodes": {
                "A.0": {"op": "a0", "children": [], "eclass": "A", "cost": 5.0},
                "A.1": {"op": "a1", "children": [], "eclass": "A", "cost": 6.0},
                "B.0": {"op": "b0", "children": [], "eclass": "B", "cost": 5.0},
                "B.1": {"op": "b1", "children": [], "eclass": "B", "cost": 6.0},
                "R.0": {"op": "r", "children": ["A.0", "B.0"], "eclass": "R", "cost": 1.0}
            },
            "root_eclasses": ["R"]
        }"#;
        let egraph: EGraph = serde_json::from_str(json).expect("valid egraph");
        let roots = vec![ClassId::from("R"), ClassId::from("NONEXISTENT_ROOT")];
        let res = QvsOrphanGcBeamExtractor.extract(&egraph, &roots);
        assert!(res.choices.contains_key(&ClassId::from("R")));

        let mut m1 = IndexMap::new();
        m1.insert(ClassId::from("A"), NodeId::from("A.0"));
        let mut m2 = IndexMap::new();
        m2.insert(ClassId::from("A"), NodeId::from("A.1"));
        let vs2_clones = QvsOrphanGcBeamExtractor::beam_collision_vendi_vs2(&[
            BeamCandidate { choices: m1.clone(), dag_cost: 5.0 },
            BeamCandidate { choices: m1.clone(), dag_cost: 5.0 },
        ]);
        let vs2_div = QvsOrphanGcBeamExtractor::beam_collision_vendi_vs2(&[
            BeamCandidate { choices: m1, dag_cost: 5.0 },
            BeamCandidate { choices: m2, dag_cost: 6.0 },
        ]);
        assert!((vs2_clones - 1.0).abs() < EPSILON_ALLOWANCE);
        assert!((vs2_div - 2.0).abs() < EPSILON_ALLOWANCE);
    }
}
