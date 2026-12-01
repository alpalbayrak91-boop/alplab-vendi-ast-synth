// SPDX-License-Identifier: MIT
use std::iter;

use rpds::HashTrieSet;
use rustc_hash::{FxHashMap, FxHashSet};

use super::faster_bottom_up::FasterBottomUpExtractor;
use super::*;

type TermId = usize;

#[derive(Clone, PartialEq, Eq, Hash)]
struct Term {
    node: NodeId,
    children: Vec<TermId>,
}

type Reachable = HashTrieSet<ClassId>;
type ReachableTerms = HashTrieSet<TermId>;

struct TermInfo {
    eclass: ClassId,
    node_cost: Cost,
    total_cost: Cost,
    // Store both reachable eclasses (for cycle prevention) and reachable TermIds
    // (for exact O(1) persistent subterm deduplication without dropping descendants).
    reachable: Reachable,
    reachable_terms: ReachableTerms,
    size: usize,
}

#[derive(Default)]
pub struct TermDag {
    nodes: Vec<Term>,
    info: Vec<TermInfo>,
    hash_cons: HashMap<Term, TermId>,
}

impl TermDag {
    pub fn make(
        &mut self,
        node_id: NodeId,
        node: &Node,
        children: Vec<TermId>,
        target: Cost,
        non_negative_costs: bool,
    ) -> Option<TermId> {
        let term = Term {
            node: node_id,
            children: children.clone(),
        };

        if let Some(id) = self.hash_cons.get(&term) {
            return Some(*id);
        }

        let node_cost = node.cost;

        if children.is_empty() {
            let next_id = self.nodes.len();
            self.nodes.push(term.clone());
            self.info.push(TermInfo {
                eclass: node.eclass.clone(),
                node_cost,
                total_cost: node_cost,
                reachable: iter::once(node.eclass.clone()).collect(),
                reachable_terms: iter::once(next_id).collect(),
                size: 1,
            });
            self.hash_cons.insert(term, next_id);
            Some(next_id)
        } else {
            for child in &children {
                if self.info[*child].reachable.contains(&node.eclass) {
                    return None;
                }
            }

            let biggest_child = (0..children.len())
                .max_by_key(|i| self.info[children[*i]].size)
                .unwrap();

            let mut cost = node_cost + self.total_cost(children[biggest_child]);
            let mut reachable = self.info[children[biggest_child]].reachable.clone();
            let mut reachable_terms = self.info[children[biggest_child]].reachable_terms.clone();
            let next_id = self.nodes.len();

            for child in children.iter() {
                if cost > target {
                    return None;
                }
                let child_cost = self.get_cost(&mut reachable, &mut reachable_terms, *child);
                cost += child_cost;
            }

            if non_negative_costs {
                for child in &children {
                    let ch_tot = self.total_cost(*child);
                    if cost < ch_tot {
                        cost = ch_tot;
                    }
                }
            }

            if cost > target {
                return None;
            }

            reachable = reachable.insert(node.eclass.clone());
            reachable_terms = reachable_terms.insert(next_id);

            self.info.push(TermInfo {
                node_cost,
                eclass: node.eclass.clone(),
                total_cost: cost,
                reachable,
                reachable_terms,
                size: 1 + children.iter().map(|c| self.info[*c].size).sum::<usize>(),
            });
            self.nodes.push(term.clone());
            self.hash_cons.insert(term, next_id);
            Some(next_id)
        }
    }

    fn get_cost(
        &self,
        shared_classes: &mut Reachable,
        shared_terms: &mut ReachableTerms,
        id: TermId,
    ) -> Cost {
        if shared_terms.contains(&id) {
            return NotNan::<f64>::new(0.0).unwrap();
        }
        let eclass = self.info[id].eclass.clone();
        let mut cost = self.node_cost(id);
        for child in &self.nodes[id].children {
            let child_cost = self.get_cost(shared_classes, shared_terms, *child);
            cost += child_cost;
        }
        *shared_classes = shared_classes.insert(eclass);
        *shared_terms = shared_terms.insert(id);
        cost
    }

    pub fn node_cost(&self, id: TermId) -> Cost {
        self.info[id].node_cost
    }

    pub fn total_cost(&self, id: TermId) -> Cost {
        self.info[id].total_cost
    }
}

fn compute_reachable_cone(egraph: &EGraph, roots: &[ClassId]) -> FxHashSet<ClassId> {
    let mut cone: FxHashSet<ClassId> = FxHashSet::default();
    let mut stack: Vec<ClassId> = Vec::new();
    for r in roots.iter().chain(egraph.root_eclasses.iter()) {
        if cone.insert(r.clone()) {
            stack.push(r.clone());
        }
    }
    while let Some(cid) = stack.pop() {
        if let Some(class) = egraph.classes().get(&cid) {
            for nid in &class.nodes {
                let node = &egraph[nid];
                for ch in &node.children {
                    let ch_cid = egraph.nid_to_cid(ch);
                    if cone.insert(ch_cid.clone()) {
                        stack.push(ch_cid.clone());
                    }
                }
            }
        }
    }
    cone
}

pub struct GlobalGreedyDagExtractor;
impl Extractor for GlobalGreedyDagExtractor {
    fn extract(&self, egraph: &EGraph, roots: &[ClassId]) -> ExtractionResult {
        let cone = compute_reachable_cone(egraph, roots);
        let mut cone_nodes: Vec<(NodeId, Node)> = Vec::with_capacity(egraph.nodes.len());
        let mut non_negative_costs = true;
        for (nid, node) in &egraph.nodes {
            if cone.contains(&node.eclass) {
                if node.cost.into_inner() < 0.0 {
                    non_negative_costs = false;
                }
                cone_nodes.push((nid.clone(), node.clone()));
            }
        }

        let mut termdag = TermDag::default();
        let mut best_in_class: FxHashMap<ClassId, TermId> = FxHashMap::default();

        let mut keep_going = true;
        let mut iter_idx = 0usize;
        let max_iters = 256usize;
        while keep_going && iter_idx < max_iters {
            iter_idx += 1;
            log::debug!("iteration {}", iter_idx);
            keep_going = false;

            'node_loop: for (node_id, node) in &cone_nodes {
                let mut children: Vec<TermId> = Vec::with_capacity(node.children.len());
                for child in &node.children {
                    let child_cid = egraph.nid_to_cid(child);
                    if let Some(best) = best_in_class.get(child_cid) {
                        children.push(*best);
                    } else {
                        continue 'node_loop;
                    }
                }

                let old_cost = best_in_class
                    .get(&node.eclass)
                    .map(|id| termdag.total_cost(*id))
                    .unwrap_or(INFINITY);

                if let Some(candidate) = termdag.make(
                    node_id.clone(),
                    node,
                    children,
                    old_cost,
                    non_negative_costs,
                ) {
                    let candidate_cost = termdag.total_cost(candidate);
                    let improved = if old_cost == INFINITY {
                        candidate_cost < INFINITY
                    } else {
                        let tol = 1e-12 * old_cost.into_inner().abs().max(1.0);
                        candidate_cost.into_inner() + tol < old_cost.into_inner()
                    };
                    if improved {
                        best_in_class.insert(node.eclass.clone(), candidate);
                        keep_going = true;
                    }
                }
            }
        }

        let mut result = ExtractionResult::default();
        for (class, term) in best_in_class {
            result.choose(class, termdag.nodes[term].node.clone());
        }

        let mut check_roots: Vec<ClassId> = roots.to_vec();
        for r in &egraph.root_eclasses {
            if !check_roots.contains(r) {
                check_roots.push(r.clone());
            }
        }
        let all_roots_covered = check_roots.iter().all(|r| result.choices.contains_key(r));
        if !all_roots_covered || !result.find_cycles(egraph, &check_roots).is_empty() {
            return FasterBottomUpExtractor.extract(egraph, roots);
        }
        result
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_issue28_unmerged_duplicate_op_classes() {
        let mut egraph = EGraph::default();
        egraph.add_node(
            "a0",
            Node {
                op: "const_zero".to_string(),
                children: vec![],
                eclass: "A".into(),
                cost: Cost::new(1.0).unwrap(),
            },
        );
        egraph.add_node(
            "b_hi",
            Node {
                op: "const_zero".to_string(),
                children: vec![],
                eclass: "B".into(),
                cost: Cost::new(10.0).unwrap(),
            },
        );
        egraph.add_node(
            "b_lo",
            Node {
                op: "const_zero".to_string(),
                children: vec![],
                eclass: "B".into(),
                cost: Cost::new(4.0).unwrap(),
            },
        );
        egraph.add_node(
            "r0",
            Node {
                op: "add".to_string(),
                children: vec!["a0".into(), "b_hi".into()],
                eclass: "R".into(),
                cost: Cost::new(1.0).unwrap(),
            },
        );
        egraph.root_eclasses.push("R".into());

        let result = GlobalGreedyDagExtractor.extract(&egraph, &egraph.root_eclasses);
        result.check(&egraph);

        assert_eq!(result.choices[&ClassId::from("A")], NodeId::from("a0"));
        assert_eq!(result.choices[&ClassId::from("B")], NodeId::from("b_lo"));
        assert_eq!(result.choices[&ClassId::from("R")], NodeId::from("r0"));

        let dag = result.dag_cost(&egraph, &egraph.root_eclasses).into_inner();
        assert!((dag - 6.0).abs() < EPSILON_ALLOWANCE);
    }

    #[test]
    fn test_issue36_shared_eclass_early_exit_no_cycle() {
        let mut egraph = EGraph::default();
        for k in 0..6 {
            let z_nid = format!("z{}", k);
            let z_cid = format!("Z{}", k);
            egraph.add_node(
                z_nid,
                Node {
                    op: "zleaf".to_string(),
                    children: vec![],
                    eclass: z_cid.into(),
                    cost: Cost::new(0.25).unwrap(),
                },
            );
        }
        egraph.add_node(
            "f_init",
            Node {
                op: "fleaf".to_string(),
                children: vec![],
                eclass: "F".into(),
                cost: Cost::new(1.0).unwrap(),
            },
        );
        egraph.add_node(
            "x_ancient",
            Node {
                op: "x_anc".to_string(),
                children: vec![
                    "z0".into(),
                    "z1".into(),
                    "z2".into(),
                    "z3".into(),
                    "z4".into(),
                    "z5".into(),
                ],
                eclass: "X".into(),
                cost: Cost::new(0.5).unwrap(),
            },
        );
        egraph.add_node(
            "d_wrap",
            Node {
                op: "d_op".to_string(),
                children: vec![
                    "x_ancient".into(),
                    "z0".into(),
                    "z1".into(),
                    "z2".into(),
                    "z3".into(),
                ],
                eclass: "D".into(),
                cost: Cost::new(0.0).unwrap(),
            },
        );
        egraph.add_node(
            "x_better",
            Node {
                op: "x_from_f".to_string(),
                children: vec!["f_init".into()],
                eclass: "X".into(),
                cost: Cost::new(0.0).unwrap(),
            },
        );
        egraph.add_node(
            "p_merge",
            Node {
                op: "p_op".to_string(),
                children: vec!["x_better".into(), "d_wrap".into()],
                eclass: "P".into(),
                cost: Cost::new(0.0).unwrap(),
            },
        );
        egraph.add_node(
            "f_cycle",
            Node {
                op: "f_from_p".to_string(),
                children: vec!["p_merge".into()],
                eclass: "F".into(),
                cost: Cost::new(0.0).unwrap(),
            },
        );
        egraph.root_eclasses.push("P".into());

        let result = GlobalGreedyDagExtractor.extract(&egraph, &egraph.root_eclasses);
        result.check(&egraph);
        assert!(result.find_cycles(&egraph, &egraph.root_eclasses).is_empty());
    }
}
