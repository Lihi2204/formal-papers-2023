module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Friggstad, Ramin Mousavi, "An
   $O(\log k)$-Approximation for Directed Steiner Tree in Planar Graphs", arXiv:2302.04747,
   https://arxiv.org/abs/2302.04747. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_04747.PolyTime

import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Certificate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Concrete Non-Degenerate Planar Witnesses (Joint-Hypothesis Non-Vacuity)

This module constructs concrete, non-degenerate planar directed multigraph instances (with explicit
genus-zero rotation certificates verified by kernel decision) witnessing that the joint hypotheses
of all main results in `Papers.arxiv_2302_04747`—single-rooted planar DST (Theorem 1, Lemma 8),
multi-rooted planar MR-DST (Theorem 2, Lemmas 12 and 13), node-weighted planar DST/MR-DST, and
their `Turing.MultiTapeTM.ComputableInPolyTime` algorithmic certificates—are simultaneously
satisfiable on intended-domain planar digraphs with Steiner vertices, multiple terminals, multiple
roots, and strictly positive optimal costs.

## Main definitions

* `Papers.arxiv_2302_04747.witnessDiamondGraph`: 4-vertex planar digraph with root `0`, Steiner
  node `1`, and terminals `2, 3`.
* `Papers.arxiv_2302_04747.witnessMultiRootGraph`: 5-vertex planar digraph with two roots `0, 4`,
  Steiner node `1`, and two terminals `2, 3`.
* `Papers.arxiv_2302_04747.witnessNatDSTInstance`,
  `Papers.arxiv_2302_04747.witnessNatMRDSTInstance`,
  `Papers.arxiv_2302_04747.witnessNatNodeWeightedDST`: concrete binary-encoded inputs for the
  polynomial-time solvers.

## Main results

* `Papers.arxiv_2302_04747.witnessDST_joint_nonvacuous`: simultaneous witness for planar DST
  (Theorems 1, 3, Corollary 4, Lemma 5, Lemma 8).
* `Papers.arxiv_2302_04747.witnessMRDST_joint_nonvacuous`: simultaneous witness for planar MR-DST
  (Theorem 2, Lemma 12, Lemma 13).
* `Papers.arxiv_2302_04747.witnessNodeWeighted_joint_nonvacuous`: simultaneous witness for
  node-weighted planar DST and MR-DST.
* `Papers.arxiv_2302_04747.witnessNatDST_joint_nonvacuous`,
  `Papers.arxiv_2302_04747.witnessNatMRDST_joint_nonvacuous`,
  `Papers.arxiv_2302_04747.witnessNatNodeWeighted_joint_nonvacuous`: simultaneous witnesses for
  all six `ComputableInPolyTime` flagship theorems in `PolyTime`.
-/

public section

namespace Papers.arxiv_2302_04747

open Cslib.Complexity Cslib.Complexity.Graph

/-- Helper proving `IsPlanar G` from an accepted genus-zero `RotationCertificate`. -/
private theorem isPlanar_of_verifyGenusZero {G : Graph} (hG : ValidGraph G)
    (c : RotationCertificate) (hc : RotationCertificate.verifyGenusZero G c = true) :
    IsPlanar G := by
  rw [isPlanar_iff_exists_numericalGenusZero hG]
  obtain ⟨hr, hgenus⟩ := (RotationCertificate.verifyGenusZero_eq_true_iff G c).mp hc
  exact ⟨RotationCertificate.decode G c hr, hgenus⟩

/-- Concrete 4-vertex planar directed graph: root `0`, Steiner node `1`, terminals `2` and `3`,
with edges `(0, 1)`, `(1, 2)`, `(1, 3)`, and `(0, 2)`. -/
@[expose] def witnessDiamondGraph : Graph :=
  ⟨[0, 1, 2, 3], [(0, 1), (1, 2), (1, 3), (0, 2)]⟩

/-- `witnessDiamondGraph` is valid. -/
theorem validGraph_witnessDiamondGraph : ValidGraph witnessDiamondGraph := by
  rw [validGraph_iff]
  decide

/-- `witnessDiamondGraph` is topologically planar, witnessed by a genus-zero rotation system. -/
theorem isPlanar_witnessDiamondGraph : IsPlanar witnessDiamondGraph :=
  isPlanar_of_verifyGenusZero validGraph_witnessDiamondGraph
    ⟨[6, 4, 1, 7, 2, 5, 0, 3]⟩ (by decide)

/-- Non-degenerate planar single-rooted DST instance on `witnessDiamondGraph` with root `0`,
Steiner node `1`, terminals `{2, 3}`, and positive integer edge costs `[2, 1, 1, 5]`. -/
@[expose] def witnessDSTInstance : DSTInstance where
  graph := witnessDiamondGraph
  cost e := match e.val with
    | 0 => 2
    | 1 => 1
    | 2 => 1
    | _ => 5
  cost_nonneg e := by fin_cases e <;> norm_num
  valid := validGraph_witnessDiamondGraph
  root := 0
  root_mem := by decide
  terminals := {2, 3}
  terminals_sub t ht := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;> decide
  root_notMem_terminals := by decide

/-- Joint non-vacuity witness for single-rooted planar DST (Theorems 1, 3, Corollary 4, Lemma 5,
Lemma 8): `witnessDSTInstance` is planar, feasible, has `2` terminals, positive integer edge costs,
and strictly positive optimal cost. -/
theorem witnessDST_joint_nonvacuous :
    IsPlanar witnessDSTInstance.graph ∧
    witnessDSTInstance.toMRDSTInstance.Feasible ∧
    witnessDSTInstance.terminals.card = 2 ∧
    (∀ e : Fin witnessDSTInstance.graph.edges.length,
      ∃ m : ℕ, 1 ≤ m ∧ witnessDSTInstance.cost e = (m : ℝ)) ∧
    0 < witnessDSTInstance.optCost := by
  have hP : IsPlanar witnessDSTInstance.graph := isPlanar_witnessDiamondGraph
  have hfeas : witnessDSTInstance.toMRDSTInstance.Feasible := by
    rw [MRDSTInstance.feasible_iff, MRDSTInstance.isFeasible_iff]
    intro t ht
    refine ⟨0, Finset.mem_singleton_self 0, ?_⟩
    change t ∈ ({2, 3} : Finset ℕ) at ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact Reachable.of_isDiwalk (p := [⟨0, by decide⟩, ⟨1, by decide⟩]) (by
        rw [isDiwalk_cons, isDiwalk_cons, isDiwalk_nil]
        exact ⟨Finset.mem_univ _, rfl, Finset.mem_univ _, rfl, rfl⟩)
    · exact Reachable.of_isDiwalk (p := [⟨0, by decide⟩, ⟨2, by decide⟩]) (by
        rw [isDiwalk_cons, isDiwalk_cons, isDiwalk_nil]
        exact ⟨Finset.mem_univ _, rfl, Finset.mem_univ _, rfl, rfl⟩)
  have hposInt : ∀ e : Fin witnessDSTInstance.graph.edges.length,
      ∃ m : ℕ, 1 ≤ m ∧ witnessDSTInstance.cost e = (m : ℝ) := fun e => by
    fin_cases e
    · exact ⟨2, by omega, by dsimp [witnessDSTInstance]; norm_num⟩
    · exact ⟨1, by omega, by dsimp [witnessDSTInstance]; norm_num⟩
    · exact ⟨1, by omega, by dsimp [witnessDSTInstance]; norm_num⟩
    · exact ⟨5, by omega, by dsimp [witnessDSTInstance]; norm_num⟩
  obtain ⟨optNat, hopt1, hoptEq⟩ := optCost_pos_nat_of_posInt hfeas
    ⟨2, by decide⟩ hposInt
  have hoptPos : 0 < witnessDSTInstance.optCost := by
    rw [DSTInstance.optCost_eq_toMRDST, hoptEq]
    exact_mod_cast (by omega : 0 < optNat)
  exact ⟨hP, hfeas, by decide, hposInt, hoptPos⟩

/-- Concrete 5-vertex planar directed graph for multi-rooted DST: roots `{0, 4}`, Steiner node `1`,
terminals `{2, 3}`, with edges `(0, 1), (1, 2), (1, 3), (0, 2), (4, 1), (4, 3)`. -/
@[expose] def witnessMultiRootGraph : Graph :=
  ⟨[0, 1, 2, 3, 4], [(0, 1), (1, 2), (1, 3), (0, 2), (4, 1), (4, 3)]⟩

/-- `witnessMultiRootGraph` is valid. -/
theorem validGraph_witnessMultiRootGraph : ValidGraph witnessMultiRootGraph := by
  rw [validGraph_iff]
  decide

/-- `witnessMultiRootGraph` is topologically planar, witnessed by a genus-zero rotation system. -/
theorem isPlanar_witnessMultiRootGraph : IsPlanar witnessMultiRootGraph :=
  isPlanar_of_verifyGenusZero validGraph_witnessMultiRootGraph
    ⟨[6, 2, 4, 7, 9, 11, 0, 3, 10, 1, 8, 5]⟩ (by decide)

/-- Non-degenerate 2-root planar MR-DST instance on `witnessMultiRootGraph` with roots `{0, 4}`,
Steiner node `1`, terminals `{2, 3}`, and positive integer edge costs `[2, 1, 1, 5, 2, 5]`. -/
@[expose] def witnessMRDSTInstance : MRDSTInstance where
  graph := witnessMultiRootGraph
  cost e := match e.val with
    | 0 => 2
    | 1 => 1
    | 2 => 1
    | 3 => 5
    | 4 => 2
    | _ => 5
  cost_nonneg e := by fin_cases e <;> norm_num
  valid := validGraph_witnessMultiRootGraph
  roots := {0, 4}
  roots_sub r hr := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl <;> decide
  roots_nonempty := ⟨0, by decide⟩
  terminals := {2, 3}
  terminals_sub t ht := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;> decide
  disjoint_roots_terminals := by decide

/-- Joint non-vacuity witness for multi-rooted planar MR-DST (Theorem 2, Lemmas 12 and 13):
`witnessMRDSTInstance` is planar, feasible, has `2` roots and `2` terminals, positive integer edge
costs, and strictly positive optimal cost. -/
theorem witnessMRDST_joint_nonvacuous :
    IsPlanar witnessMRDSTInstance.graph ∧
    witnessMRDSTInstance.Feasible ∧
    witnessMRDSTInstance.roots.card = 2 ∧
    witnessMRDSTInstance.terminals.card = 2 ∧
    (∀ e : Fin witnessMRDSTInstance.graph.edges.length,
      ∃ m : ℕ, 1 ≤ m ∧ witnessMRDSTInstance.cost e = (m : ℝ)) ∧
    0 < witnessMRDSTInstance.optCost := by
  have hP : IsPlanar witnessMRDSTInstance.graph := isPlanar_witnessMultiRootGraph
  have hfeas : witnessMRDSTInstance.Feasible := by
    rw [MRDSTInstance.feasible_iff, MRDSTInstance.isFeasible_iff]
    intro t ht
    change t ∈ ({2, 3} : Finset ℕ) at ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · refine ⟨0, by decide, Reachable.of_isDiwalk (p := [⟨0, by decide⟩, ⟨1, by decide⟩]) (by
        rw [isDiwalk_cons, isDiwalk_cons, isDiwalk_nil]
        exact ⟨Finset.mem_univ _, rfl, Finset.mem_univ _, rfl, rfl⟩)⟩
    · refine ⟨4, by decide, Reachable.of_isDiwalk (p := [⟨4, by decide⟩, ⟨2, by decide⟩]) (by
        rw [isDiwalk_cons, isDiwalk_cons, isDiwalk_nil]
        exact ⟨Finset.mem_univ _, rfl, Finset.mem_univ _, rfl, rfl⟩)⟩
  have hposInt : ∀ e : Fin witnessMRDSTInstance.graph.edges.length,
      ∃ m : ℕ, 1 ≤ m ∧ witnessMRDSTInstance.cost e = (m : ℝ) := fun e => by
    fin_cases e
    · exact ⟨2, by omega, by dsimp [witnessMRDSTInstance]; norm_num⟩
    · exact ⟨1, by omega, by dsimp [witnessMRDSTInstance]; norm_num⟩
    · exact ⟨1, by omega, by dsimp [witnessMRDSTInstance]; norm_num⟩
    · exact ⟨5, by omega, by dsimp [witnessMRDSTInstance]; norm_num⟩
    · exact ⟨2, by omega, by dsimp [witnessMRDSTInstance]; norm_num⟩
    · exact ⟨5, by omega, by dsimp [witnessMRDSTInstance]; norm_num⟩
  obtain ⟨optNat, hopt1, hoptEq⟩ := optCost_pos_nat_of_posInt hfeas ⟨2, by decide⟩ hposInt
  have hoptPos : 0 < witnessMRDSTInstance.optCost := by
    rw [hoptEq]; exact_mod_cast (by omega : 0 < optNat)
  exact ⟨hP, hfeas, by decide, by decide, hposInt, hoptPos⟩

/-- Non-degenerate node-weighted planar DST instance on `witnessDiamondGraph` where Steiner node `1`
has strictly positive cost `3` and is mandatory to reach terminal `3`. -/
@[expose] def witnessNodeWeightedDST : NodeWeightedMRDSTInstance where
  graph := witnessDiamondGraph
  nodeCost v := if v = 1 then 3 else 0
  nodeCost_nonneg v := by split_ifs <;> norm_num
  valid := validGraph_witnessDiamondGraph
  roots := {0}
  roots_sub r hr := by rw [Finset.mem_singleton.mp hr]; decide
  roots_nonempty := ⟨0, Finset.mem_singleton_self 0⟩
  terminals := {2, 3}
  terminals_sub t ht := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;> decide
  disjoint_roots_terminals := by decide

/-- Joint non-vacuity witness for node-weighted planar DST and MR-DST: `witnessNodeWeightedDST`
is planar, single-rooted, feasible via Steiner node `{1}` of cost `3`, and infeasible for `∅`. -/
theorem witnessNodeWeighted_joint_nonvacuous :
    IsPlanar witnessNodeWeightedDST.graph ∧
    witnessNodeWeightedDST.roots.card = 1 ∧
    witnessNodeWeightedDST.IsFeasible {1} ∧
    witnessNodeWeightedDST.steinerCost {1} = 3 ∧
    ¬ witnessNodeWeightedDST.IsFeasible ∅ := by
  have hfeas1 : witnessNodeWeightedDST.IsFeasible {1} := by
    rw [NodeWeightedMRDSTInstance.isFeasible_iff]
    refine ⟨fun v hv => by rw [Finset.mem_singleton.mp hv]; decide, by decide, fun t ht => ?_⟩
    change t ∈ ({2, 3} : Finset ℕ) at ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · refine ⟨0, Finset.mem_singleton_self 0,
        Reachable.of_isDiwalk (p := [⟨0, by decide⟩, ⟨1, by decide⟩]) (by
          rw [isDiwalk_cons, isDiwalk_cons, isDiwalk_nil,
            mem_inducedEdges_iff, mem_inducedEdges_iff]
          exact ⟨by decide, rfl, by decide, rfl, rfl⟩)⟩
    · refine ⟨0, Finset.mem_singleton_self 0,
        Reachable.of_isDiwalk (p := [⟨0, by decide⟩, ⟨2, by decide⟩]) (by
          rw [isDiwalk_cons, isDiwalk_cons, isDiwalk_nil,
            mem_inducedEdges_iff, mem_inducedEdges_iff]
          exact ⟨by decide, rfl, by decide, rfl, rfl⟩)⟩
  have hnot0 : ¬ witnessNodeWeightedDST.IsFeasible ∅ := by
    intro h0
    rw [NodeWeightedMRDSTInstance.isFeasible_iff] at h0
    obtain ⟨r, hr, hreach⟩ := h0.2.2 3 (by decide)
    obtain ⟨p, hp⟩ := reachable_iff_exists_isDipath.mp hreach
    have hr0 : r = 0 := Finset.mem_singleton.mp hr
    subst hr0
    have hno3 : ∀ (u : ℕ) (l : List (Fin witnessDiamondGraph.edges.length)),
        IsDiwalk witnessDiamondGraph
          (inducedEdges witnessDiamondGraph ({0} ∪ {2, 3} ∪ ∅)) u 3 l → u = 3 := by
      intro u l hl
      induction l generalizing u with
      | nil => rw [isDiwalk_nil] at hl; exact hl
      | cons e es ih =>
        rw [isDiwalk_cons] at hl
        have he := (mem_inducedEdges_iff _ _ _).mp hl.1
        have h3 := ih _ hl.2.2
        fin_cases e <;> simp [witnessDiamondGraph] at he h3
    exact (by decide : (0 : ℕ) ≠ 3) (hno3 0 p hp.isDiwalk)
  refine ⟨isPlanar_witnessDiamondGraph, by decide, hfeas1, ?_, hnot0⟩
  rw [NodeWeightedMRDSTInstance.steinerCost_eq_sum, Finset.sum_singleton]
  dsimp [witnessNodeWeightedDST]

/-- Concrete computable single-rooted planar DST input for `planarDSTApproxMask`. -/
@[expose] def witnessNatDSTInstance : NatMRDSTInstance where
  graph := witnessDiamondGraph
  costs := [2, 1, 1, 5]
  roots := [0]
  terminals := [2, 3]

/-- Joint non-vacuity witness for `computableInPolyTime_planar_dst_approx` and
`computableInPolyTime_planar_dst_approx_logb` (Theorem 1, polynomial-time certificates). -/
theorem witnessNatDST_joint_nonvacuous :
    ∃ hwf : witnessNatDSTInstance.WellFormed,
      IsPlanar witnessNatDSTInstance.graph ∧
      (witnessNatDSTInstance.toMRDSTInstance hwf).Feasible ∧
      (witnessNatDSTInstance.toMRDSTInstance hwf).roots.card = 1 ∧
      (witnessNatDSTInstance.toMRDSTInstance hwf).terminals.Nonempty ∧
      0 < (witnessNatDSTInstance.toMRDSTInstance hwf).optCost := by
  have hwf : witnessNatDSTInstance.WellFormed :=
    ⟨validGraph_witnessDiamondGraph, rfl, by decide, by decide, by decide, by decide⟩
  have hEq : witnessNatDSTInstance.toMRDSTInstance hwf = witnessDSTInstance.toMRDSTInstance := by
    refine MRDSTInstance.ext rfl (heq_of_eq ?_)
      (by change ([0] : List ℕ).toFinset = {0}; decide)
      (by change ([2, 3] : List ℕ).toFinset = {2, 3}; decide)
    exact funext fun e : Fin witnessDiamondGraph.edges.length => by
      have h1 := NatMRDSTInstance.toMRDSTInstance_cost witnessNatDSTInstance hwf e
      have h2 := DSTInstance.toMRDSTInstance_cost witnessDSTInstance e
      have h3 : (witnessNatDSTInstance.costs.getD e.val 0 : ℝ) = witnessDSTInstance.cost e := by
        fin_cases e <;> simp [witnessNatDSTInstance, witnessDSTInstance]
      exact h1.trans (h3.trans h2.symm)
  obtain ⟨hP, hfeas, hcard, -, hopt⟩ := witnessDST_joint_nonvacuous
  refine ⟨hwf, hP, ?_, ?_, ?_, ?_⟩
  · rw [hEq]; exact hfeas
  · rw [hEq]; decide
  · rw [hEq]; exact ⟨2, by decide⟩
  · rw [hEq, ← DSTInstance.optCost_eq_toMRDST]; exact hopt

/-- Concrete computable 2-root planar MR-DST input for `planarMRDSTApproxMask`. -/
@[expose] def witnessNatMRDSTInstance : NatMRDSTInstance where
  graph := witnessMultiRootGraph
  costs := [2, 1, 1, 5, 2, 5]
  roots := [0, 4]
  terminals := [2, 3]

/-- Joint non-vacuity witness for `computableInPolyTime_planar_mrdst_approx` and
`computableInPolyTime_planar_mrdst_approx_logb` (Theorem 2, polynomial-time certificates). -/
theorem witnessNatMRDST_joint_nonvacuous :
    ∃ hwf : witnessNatMRDSTInstance.WellFormed,
      IsPlanar witnessNatMRDSTInstance.graph ∧
      (witnessNatMRDSTInstance.toMRDSTInstance hwf).Feasible ∧
      (witnessNatMRDSTInstance.toMRDSTInstance hwf).roots.card = 2 ∧
      (witnessNatMRDSTInstance.toMRDSTInstance hwf).terminals.Nonempty ∧
      0 < (witnessNatMRDSTInstance.toMRDSTInstance hwf).optCost := by
  have hwf : witnessNatMRDSTInstance.WellFormed :=
    ⟨validGraph_witnessMultiRootGraph, rfl, by decide, by decide, by decide, by decide⟩
  have hEq : witnessNatMRDSTInstance.toMRDSTInstance hwf = witnessMRDSTInstance := by
    refine MRDSTInstance.ext rfl (heq_of_eq ?_)
      (by change ([0, 4] : List ℕ).toFinset = {0, 4}; decide)
      (by change ([2, 3] : List ℕ).toFinset = {2, 3}; decide)
    exact funext fun e : Fin witnessMultiRootGraph.edges.length => by
      have h1 := NatMRDSTInstance.toMRDSTInstance_cost witnessNatMRDSTInstance hwf e
      exact h1.trans (by fin_cases e <;> simp [witnessNatMRDSTInstance, witnessMRDSTInstance])
  obtain ⟨hP, hfeas, hR, -, -, hopt⟩ := witnessMRDST_joint_nonvacuous
  refine ⟨hwf, hP, ?_, ?_, ?_, ?_⟩
  · rw [hEq]; exact hfeas
  · rw [hEq]; exact hR
  · rw [hEq]; exact ⟨2, by decide⟩
  · rw [hEq]; exact hopt

/-- Concrete computable node-weighted planar DST/MR-DST input for
`planarNodeWeightedDSTApprox` and `planarNodeWeightedMRDSTApprox`. -/
@[expose] def witnessNatNodeWeightedDST : NatNodeWeightedMRDSTInstance where
  graph := witnessDiamondGraph
  nodeCosts := [(1, 3)]
  roots := [0]
  terminals := [2, 3]

/-- Joint non-vacuity witness for `computableInPolyTime_planar_nodeWeighted_dst_approx` and
`computableInPolyTime_planar_nodeWeighted_mrdst_approx`. -/
theorem witnessNatNodeWeighted_joint_nonvacuous :
    ∃ hwf : witnessNatNodeWeightedDST.WellFormed,
      IsPlanar witnessNatNodeWeightedDST.graph ∧
      (witnessNatNodeWeightedDST.toNodeWeightedMRDSTInstance hwf).roots.card = 1 ∧
      (witnessNatNodeWeightedDST.toNodeWeightedMRDSTInstance hwf).IsFeasible {1} ∧
      ¬ (witnessNatNodeWeightedDST.toNodeWeightedMRDSTInstance hwf).IsFeasible ∅ := by
  have hwf : witnessNatNodeWeightedDST.WellFormed :=
    ⟨validGraph_witnessDiamondGraph, by decide, by decide, by decide, by decide⟩
  have hEq : witnessNatNodeWeightedDST.toNodeWeightedMRDSTInstance hwf =
      witnessNodeWeightedDST := by
    have hcost : ∀ v : ℕ, (lookupNat [(1, 3)] v : ℝ) = if v = 1 then 3 else 0 := by
      intro v
      rw [lookupNat_cons, lookupNat_nil]
      by_cases hv : v = 1
      · subst hv; simp
      · simp [hv, Ne.symm hv]
    have hroots : ([0] : List ℕ).toFinset = ({0} : Finset ℕ) := by decide
    have hterms : ([2, 3] : List ℕ).toFinset = ({2, 3} : Finset ℕ) := by decide
    cases h1 : witnessNatNodeWeightedDST.toNodeWeightedMRDSTInstance hwf
    cases h2 : witnessNodeWeightedDST
    have hg := (congrArg NodeWeightedMRDSTInstance.graph h1).symm.trans
      ((NatNodeWeightedMRDSTInstance.toNodeWeightedMRDSTInstance_graph _ _).trans
        (congrArg NodeWeightedMRDSTInstance.graph h2))
    have hc : ∀ v, (witnessNatNodeWeightedDST.toNodeWeightedMRDSTInstance hwf).nodeCost v =
        witnessNodeWeightedDST.nodeCost v := fun v => by
      rw [NatNodeWeightedMRDSTInstance.toNodeWeightedMRDSTInstance_nodeCost]
      exact hcost v
    have hr := (congrArg NodeWeightedMRDSTInstance.roots h1).symm.trans
      ((NatNodeWeightedMRDSTInstance.toNodeWeightedMRDSTInstance_roots _ _).trans
        (hroots.trans (congrArg NodeWeightedMRDSTInstance.roots h2)))
    have ht := (congrArg NodeWeightedMRDSTInstance.terminals h1).symm.trans
      ((NatNodeWeightedMRDSTInstance.toNodeWeightedMRDSTInstance_terminals _ _).trans
        (hterms.trans (congrArg NodeWeightedMRDSTInstance.terminals h2)))
    rw [h1, h2] at hc
    congr 1
    exact funext hc
  obtain ⟨hP, hR, hfeas1, -, hnot0⟩ := witnessNodeWeighted_joint_nonvacuous
  refine ⟨hwf, hP, ?_, ?_, ?_⟩
  · rw [hEq]; exact hR
  · rw [hEq]; exact hfeas1
  · rw [hEq]; exact hnot0

end Papers.arxiv_2302_04747
