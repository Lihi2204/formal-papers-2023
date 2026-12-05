module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianyi Zhang, Dengji Zhao, Junyu Zhang,
   Sizhe Gu, "Cost Sharing under Private Costs and Connection Control on Directed Acyclic
   Graphs", arXiv:2311.08903, https://arxiv.org/abs/2311.08903. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_08903.ShortestPathMechanism

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Refutations of Individual Rationality and Truthfulness for Algorithm 3

This module provides unconditional disproofs under standard Lean axioms for two theorems
claimed in Subsection 5.1 of Tianyi Zhang, Dengji Zhao, Junyu Zhang, and Sizhe Gu,
*Cost Sharing under Private Costs and Connection Control on Directed Acyclic Graphs*
(`arXiv:2311.08903`):

1. **Individual Rationality** (`main.tex:549-551`): refuted by
   `shortestPathMechanismWith_not_ir` and `shortestPathMechanism_not_ir`. Because Algorithm 3
   selects `f(θ') = A` rather than the winning contractor's MST, the selected edges can cost
   strictly more than the second-lowest MST (`22 > 21`), giving the winning contractor
   utility `-1 < 0` even when every node and contractor reports truthfully.
2. **Truthfulness** (`main.tex:495-497`): refuted in **both** components by
   `shortestPathMechanismWith_not_contractorTruthful`,
   `shortestPathMechanismWith_not_nodeTruthful`, and `shortestPathMechanism_not_truthful`.

Every counterexample satisfies all standing model hypotheses (`ConnectedReportProfile`,
strictly positive integer weights, `2` contractors, unique MSTs, unique shortest paths) and
holds universally over **all** valid descending-depth tie-breaking orders and **all** valid
shortest-path selectors.

## Main results

- `shortestPathMechanismWith_not_ir`, `shortestPathMechanism_not_ir`
- `shortestPathMechanismWith_not_contractorTruthful`,
  `shortestPathMechanism_not_contractorTruthful`
- `shortestPathMechanismWith_not_nodeTruthful`, `shortestPathMechanism_not_nodeTruthful`
- `shortestPathMechanismWith_not_truthful`, `shortestPathMechanism_not_truthful`
-/

public section

namespace Papers.arxiv_2311_08903

/-! ### Counterexample 1: IR (`main.tex:549`) and Contractor Truthfulness (`main.tex:495`) -/

section IrAndContractorCounterexample

private def irGraph : Digraph (Option (Fin 3)) where
  Adj u w :=
    (u = none ∧ w = some 0) ∨
    (u = none ∧ w = some 1) ∨
    (u = some 0 ∧ w = some 2) ∨
    (u = some 1 ∧ w = some 2)

private def irCost (k : Fin 2) (e : Option (Fin 3) × Option (Fin 3)) : ℝ :=
  if k = 0 then
    if e = (none, some 0) then 2
    else if e = (some 0, some 2) then 12
    else if e = (none, some 1) then 8
    else if e = (some 1, some 2) then 10
    else 1
  else
    if e = (none, some 0) then 2
    else if e = (some 0, some 2) then 12
    else if e = (none, some 1) then 8
    else if e = (some 1, some 2) then 11
    else 1

private def irProfile : ReportProfile (Fin 3) (Fin 2) where
  graph := irGraph
  cost := irCost

private theorem irGraph_isDAG : IsDAG irGraph :=
  IsDAG.of_rank (fun x => match x with | none => 0 | some y => if y.1 = 2 then 2 else 1)
    (fun _ _ h => by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)

private theorem irCost_pos (k : Fin 2) (u w : Option (Fin 3)) (h : irGraph.Adj u w) :
    0 < irCost k (u, w) := by
  have hk : k = 0 ∨ k = 1 := by fin_cases k <;> simp
  rcases hk with rfl | rfl <;>
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    norm_num [irCost]

private theorem irProfile_connected : ConnectedReportProfile irProfile := by
  refine ⟨⟨irGraph_isDAG, irCost_pos⟩, fun v => ?_⟩
  have hv : v = 0 ∨ v = 1 ∨ v = 2 := by fin_cases v <;> simp
  rcases hv with rfl | rfl | rfl
  · exact Reachable.single (Or.inl ⟨rfl, rfl⟩)
  · exact Reachable.single (Or.inr (Or.inl ⟨rfl, rfl⟩))
  · exact Reachable.tail (v := some 0) (Reachable.single (Or.inl ⟨rfl, rfl⟩))
      (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))

private theorem irGraph_reachableNodes : reachableNodes irGraph = Finset.univ :=
  irProfile_connected.reachableNodes_eq_univ

private theorem irGraph_depths :
    nodeDepth irGraph 0 = 1 ∧ nodeDepth irGraph 1 = 1 ∧ nodeDepth irGraph 2 = 2 := by
  refine ⟨nodeDepth_eq_one_of_adj (Or.inl ⟨rfl, rfl⟩),
    nodeDepth_eq_one_of_adj (Or.inr (Or.inl ⟨rfl, rfl⟩)), ?_⟩
  have hle : nodeDepth irGraph 2 ≤ 2 := by
    have h1 : irGraph.Adj none (some 0) := Or.inl ⟨rfl, rfl⟩
    have h2 : irGraph.Adj (some 0) (some 2) := Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    have h := nodeDepth_le_length (DirWalk.cons h1 (DirWalk.cons h2 DirWalk.nil))
    rw [DirWalk.length_cons, DirWalk.length_cons, DirWalk.length_nil] at h
    exact h
  have hpos : 0 < nodeDepth irGraph 2 :=
    nodeDepth_pos_of_reachable (irProfile_connected.connected 2)
  have hne1 : nodeDepth irGraph 2 ≠ 1 := by
    intro h1
    have hadj := adj_source_of_nodeDepth_eq_one (irProfile_connected.connected 2) h1
    rcases hadj with ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
  omega

private theorem irProfile_mstCost0 : contractorMstCost irProfile 0 = 20 := by
  rw [contractorMstCost_eq, mstCostOfGraph_eq_sum]
  change ∑ v ∈ reachableNodes irGraph, minInCost irGraph (irCost 0) v = 20
  rw [irGraph_reachableNodes, Fin.sum_univ_three]
  have h0 : minInCost irGraph (irCost 0) 0 = 2 := by
    rw [minInCost_eq_of_unique_parent (irCost 0) Reachable.refl (Or.inl ⟨rfl, rfl⟩) (fun u h => by
      rcases h with ⟨rfl, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
      · rfl
      · cases h
      · cases h
      · cases h)]
    norm_num [irCost]
  have h1 : minInCost irGraph (irCost 0) 1 = 8 := by
    rw [minInCost_eq_of_unique_parent (irCost 0) Reachable.refl (Or.inr (Or.inl ⟨rfl, rfl⟩))
      (fun u h => by
        rcases h with ⟨_, h⟩ | ⟨rfl, _⟩ | ⟨_, h⟩ | ⟨_, h⟩
        · cases h
        · rfl
        · cases h
        · cases h)]
    norm_num [irCost]
  have h2 : minInCost irGraph (irCost 0) 2 = 10 := by
    have hr1 : Reachable irGraph none (some 1) := irProfile_connected.connected 1
    rw [minInCost_eq_of_two_parents (irCost 0) hr1
      (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))) (u₂ := some 0)
      (fun u h => by
        rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
        · cases h
        · cases h
        · exact Or.inr rfl
        · exact Or.inl rfl)
      (by norm_num [irCost])]
    norm_num [irCost]
  linarith

private theorem irProfile_mstCost1 : contractorMstCost irProfile 1 = 21 := by
  rw [contractorMstCost_eq, mstCostOfGraph_eq_sum]
  change ∑ v ∈ reachableNodes irGraph, minInCost irGraph (irCost 1) v = 21
  rw [irGraph_reachableNodes, Fin.sum_univ_three]
  have h0 : minInCost irGraph (irCost 1) 0 = 2 := by
    rw [minInCost_eq_of_unique_parent (irCost 1) Reachable.refl (Or.inl ⟨rfl, rfl⟩) (fun u h => by
      rcases h with ⟨rfl, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
      · rfl
      · cases h
      · cases h
      · cases h)]
    norm_num [irCost]
  have h1 : minInCost irGraph (irCost 1) 1 = 8 := by
    rw [minInCost_eq_of_unique_parent (irCost 1) Reachable.refl (Or.inr (Or.inl ⟨rfl, rfl⟩))
      (fun u h => by
        rcases h with ⟨_, h⟩ | ⟨rfl, _⟩ | ⟨_, h⟩ | ⟨_, h⟩
        · cases h
        · rfl
        · cases h
        · cases h)]
    norm_num [irCost]
  have h2 : minInCost irGraph (irCost 1) 2 = 11 := by
    have hr1 : Reachable irGraph none (some 1) := irProfile_connected.connected 1
    rw [minInCost_eq_of_two_parents (irCost 1) hr1
      (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))) (u₂ := some 0)
      (fun u h => by
        rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
        · cases h
        · cases h
        · exact Or.inr rfl
        · exact Or.inl rfl)
      (by norm_num [irCost])]
    norm_num [irCost]
  linarith

private theorem ir_step1_unique {step : PathStep (Fin 3)}
    (hstep : IsShortestPathStep irGraph (irCost 0) {none} 2 step) :
    minPathCost irGraph (irCost 0) {none} (some 2) = 14 ∧
      step.verts = {none, some 0, some 2} ∧
      step.edges = {(none, some 0), (some 0, some 2)} := by
  have hwalk_cases : ∀ (p : DirWalk irGraph none (some 2)),
      (p.cost (irCost 0) = 14 ∧ p.vertices = {none, some 0, some 2} ∧
        p.edges = {(none, some 0), (some 0, some 2)}) ∨
      p.cost (irCost 0) = 18 := by
    intro p
    cases p with
    | @cons _ b _ h1 q1 =>
      have hb : b = some 0 ∨ b = some 1 := by
        rcases h1 with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · cases hbad
        · cases hbad
      rcases hb with rfl | rfl
      · cases q1 with
        | @cons _ c _ h2 q2 =>
          have hc : c = some 2 := by
            rcases h2 with ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨_, rfl⟩ | ⟨hbad, _⟩
            · cases hbad
            · cases hbad
            · rfl
            · cases hbad
          subst hc
          cases q2 with
          | nil =>
            left
            refine ⟨?_, ?_, ?_⟩
            · rw [DirWalk.cost_cons, DirWalk.cost_cons, DirWalk.cost_nil]
              norm_num [irCost]
            · simp [DirWalk.vertices_cons, DirWalk.vertices_nil]
            · simp [DirWalk.edges_cons, DirWalk.edges_nil]
          | cons h3 _ =>
            rcases h3 with ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩ <;> cases hbad
      · cases q1 with
        | @cons _ c _ h2 q2 =>
          have hc : c = some 2 := by
            rcases h2 with ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨_, rfl⟩
            · cases hbad
            · cases hbad
            · cases hbad
            · rfl
          subst hc
          cases q2 with
          | nil =>
            right
            rw [DirWalk.cost_cons, DirWalk.cost_cons, DirWalk.cost_nil]
            norm_num [irCost]
          | cons h3 _ =>
            rcases h3 with ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩ <;> cases hbad
  have hmin : minPathCost irGraph (irCost 0) {none} (some 2) = 14 := by
    apply le_antisymm
    · have h1 : irGraph.Adj none (some 0) := Or.inl ⟨rfl, rfl⟩
      have h2 : irGraph.Adj (some 0) (some 2) := Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      have hle := minPathCost_le_walk_cost irGraph_isDAG (irCost 0)
        (Finset.mem_singleton_self none) (DirWalk.cons h1 (DirWalk.cons h2 DirWalk.nil))
      rw [DirWalk.cost_cons, DirWalk.cost_cons, DirWalk.cost_nil] at hle
      norm_num [irCost] at hle
      exact hle
    · obtain ⟨u, hu, p, hp⟩ := exists_walk_cost_eq_minPathCost irGraph_isDAG (irCost 0)
        ⟨none, Finset.mem_singleton_self none, irProfile_connected.connected 2⟩
      simp only [Finset.mem_singleton] at hu
      subst hu
      rcases hwalk_cases p with ⟨hc, _, _⟩ | hc <;> linarith
  rcases hstep with ⟨u, hu, p, hpc, hpv, hpe⟩
  simp only [Finset.mem_singleton] at hu
  subst hu
  rw [hmin] at hpc
  rcases hwalk_cases p with ⟨_, hpv', hpe'⟩ | hc
  · exact ⟨hmin, hpv.symm.trans hpv', hpe.symm.trans hpe'⟩
  · linarith

private theorem ir_selectedEdges_cost (ord : List (Fin 3))
    (hord : IsDescendingDepthOrder irGraph ord)
    (stepFn : Finset (Option (Fin 3)) → Fin 3 → PathStep (Fin 3))
    (hstep : ∀ S v, none ∈ S → v ∈ reachableNodes irGraph →
      IsShortestPathStep irGraph (irCost 0) S v (stepFn S v)) :
    edgeSetCost (irCost 0)
      (spLoop irGraph (irCost 0) stepFn ord (spInitState (Fin 3))).selected = 22 := by
  have hcases := descendingOrder_fin3_top2 hord irGraph_reachableNodes irGraph_depths.1
    irGraph_depths.2.1 irGraph_depths.2.2
  have hs1 := ir_step1_unique
    (hstep {none} 2 (by simp) (by rw [irGraph_reachableNodes]; exact Finset.mem_univ 2))
  have hno_in_none : ∀ u, ¬ irGraph.Adj u none := fun u h => by
    rcases h with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ <;> cases h2
  have huniq1 : ∀ u, irGraph.Adj u (some 1) → u = none := fun u h => by
    rcases h with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
    · cases h2
    · exact h1
    · cases h2
    · cases h2
  have hs_vis1 : ({none} ∪ (stepFn {none} 2).verts : Finset (Option (Fin 3))) =
      {none, some 0, some 2} := by
    rw [hs1.2.1]; ext x; simp
  have hs_sel1 : (∅ ∪ (stepFn {none} 2).edges : Finset (Option (Fin 3) × Option (Fin 3))) =
      {(none, some 0), (some 0, some 2)} := by
    rw [hs1.2.2]; simp
  have hset_cost : edgeSetCost (irCost 0)
      ({(none, some (0 : Fin 3)), (some 0, some 2), (none, some 1)} : Finset _) = 22 := by
    rw [edgeSetCost_eq_sum]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    norm_num [irCost]
  rcases hcases with rfl | rfl
  · rw [spLoop_cons]
    simp only [spInitState_visited, spInitState_selected, hs_vis1, hs_sel1]
    have hstep0 := isShortestPathStep_of_mem irGraph_isDAG (irCost_pos 0)
      (S := {none, some 0, some 2}) (v := 0) (by simp)
      (hstep _ 0 (by simp) (by rw [irGraph_reachableNodes]; exact Finset.mem_univ 0))
    rw [spLoop_cons]
    have hvis2 : ({none, some 0, some 2} ∪ (stepFn {none, some 0, some 2} 0).verts :
        Finset (Option (Fin 3))) = {none, some 0, some 2} := by
      rw [hstep0.2.1]; ext x; simp
    have hsel2 : ({(none, some (0 : Fin 3)), (some 0, some 2)} ∪
        (stepFn {none, some 0, some 2} 0).edges : Finset (Option (Fin 3) × Option (Fin 3))) =
        {(none, some 0), (some 0, some 2)} := by
      rw [hstep0.2.2]; simp
    simp only [hvis2, hsel2]
    have hstep1 := isShortestPathStep_unique_parent_source irGraph_isDAG (wt := irCost 0)
      (S := {none, some 0, some 2}) (v := 1) (by simp) (by decide)
      (Or.inr (Or.inl ⟨rfl, rfl⟩)) huniq1 hno_in_none
      (hstep _ 1 (by simp) (by rw [irGraph_reachableNodes]; exact Finset.mem_univ 1))
    rw [spLoop_cons, spLoop_nil]
    dsimp only
    rw [hstep1.2.2]
    have heq : ({(none, some (0 : Fin 3)), (some 0, some 2)} ∪ {(none, some 1)} :
        Finset (Option (Fin 3) × Option (Fin 3))) =
        {(none, some 0), (some 0, some 2), (none, some 1)} := by
      ext e; simp [or_comm]
    rw [heq]
    exact hset_cost
  · rw [spLoop_cons]
    simp only [spInitState_visited, spInitState_selected, hs_vis1, hs_sel1]
    have hstep1 := isShortestPathStep_unique_parent_source irGraph_isDAG (wt := irCost 0)
      (S := {none, some 0, some 2}) (v := 1) (by simp) (by decide)
      (Or.inr (Or.inl ⟨rfl, rfl⟩)) huniq1 hno_in_none
      (hstep _ 1 (by simp) (by rw [irGraph_reachableNodes]; exact Finset.mem_univ 1))
    rw [spLoop_cons]
    have hvis2 : ({none, some 0, some 2} ∪ (stepFn {none, some 0, some 2} 1).verts :
        Finset (Option (Fin 3))) = {none, some 0, some 2, some 1} := by
      rw [hstep1.2.1]; ext x; simp [or_comm]
    have hsel2 : ({(none, some (0 : Fin 3)), (some 0, some 2)} ∪
        (stepFn {none, some 0, some 2} 1).edges : Finset (Option (Fin 3) × Option (Fin 3))) =
        {(none, some 0), (some 0, some 2), (none, some 1)} := by
      rw [hstep1.2.2]; ext e; simp [or_comm]
    simp only [hvis2, hsel2]
    have hstep0 := isShortestPathStep_of_mem irGraph_isDAG (irCost_pos 0)
      (S := {none, some 0, some 2, some 1}) (v := 0) (by simp)
      (hstep _ 0 (by simp) (by rw [irGraph_reachableNodes]; exact Finset.mem_univ 0))
    rw [spLoop_cons, spLoop_nil]
    dsimp only
    rw [hstep0.2.2, Finset.union_empty]
    exact hset_cost

private theorem ir_winner_utility (hN : 2 ≤ Fintype.card (Fin 2))
    (ordFn : Digraph (Option (Fin 3)) → List (Fin 3))
    (stepFn : Digraph (Option (Fin 3)) → (Option (Fin 3) × Option (Fin 3) → ℝ) →
      Finset (Option (Fin 3)) → Fin 3 → PathStep (Fin 3))
    (hord : ∀ G, IsDescendingDepthOrder G (ordFn G))
    (hstep : ∀ G wt S v, IsDAG G → none ∈ S → v ∈ reachableNodes G →
      IsShortestPathStep G wt S v (stepFn G wt S v)) :
    (shortestPathMechanismWith hN ordFn stepFn).contractorUtility (irProfile.cost 0) 0 irProfile =
      -1 := by
  have hw : selectWinner hN irProfile = 0 := by
    refine selectWinner_eq_of_strict_min hN irProfile 0 fun j hj => ?_
    have hj1 : j = 1 := by omega
    subst hj1
    rw [irProfile_mstCost0, irProfile_mstCost1]
    norm_num
  have hs : selectSecond hN irProfile = 1 := selectSecond_fin2_eq hN irProfile hw (by decide)
  rw [CostSharingMechanism.contractorUtility_of_winner _ _
      (by rw [shortestPathMechanismWith_winner, hw]),
    shortestPathMechanismWith_payment, shortestPathMechanismWith_selectedEdges, hw]
  have hpay : |vickreyPayment hN irProfile 0| = 21 := by
    rw [← hw, vickreyPayment_winner, hs, irProfile_mstCost1]
    norm_num
  have hedges : edgeSetCost (irProfile.cost 0)
      (spLoop irProfile.graph (irProfile.cost 0) (stepFn irProfile.graph (irProfile.cost 0))
        (ordFn irProfile.graph) (spInitState (Fin 3))).selected = 22 :=
    ir_selectedEdges_cost (ordFn irGraph) (hord irGraph) (stepFn irGraph (irCost 0))
      (fun S v hnone hv => hstep irGraph (irCost 0) S v irGraph_isDAG hnone hv)
  rw [hpay, hedges]
  norm_num

end IrAndContractorCounterexample

/-- Refutation of Theorem (`main.tex:549-551`, `arXiv:2311.08903`): the shortest path based
mechanism does NOT satisfy individual rationality under any valid descending-depth tie-breaking
order or shortest-path selector. On `irProfile` (`ConnectedReportProfile` with strictly positive
integer weights), the winning contractor receives utility `21 - 22 = -1 < 0` when all agents and
contractors report truthfully. -/
theorem shortestPathMechanismWith_not_ir (hN : 2 ≤ Fintype.card (Fin 2))
    (ordFn : Digraph (Option (Fin 3)) → List (Fin 3))
    (stepFn : Digraph (Option (Fin 3)) → (Option (Fin 3) × Option (Fin 3) → ℝ) →
      Finset (Option (Fin 3)) → Fin 3 → PathStep (Fin 3))
    (hord : ∀ G, IsDescendingDepthOrder G (ordFn G))
    (hstep : ∀ G wt S v, IsDAG G → none ∈ S → v ∈ reachableNodes G →
      IsShortestPathStep G wt S v (stepFn G wt S v)) :
    ¬ SatisfiesIR (shortestPathMechanismWith hN ordFn stepFn) := by
  intro hir
  have h0 := hir irProfile irProfile_connected.toValidReportProfile 0
  rw [ir_winner_utility hN ordFn stepFn hord hstep] at h0
  linarith

/-- Refutation of Theorem (`main.tex:549-551`, `arXiv:2311.08903`) for the canonical
`shortestPathMechanism`. -/
theorem shortestPathMechanism_not_ir (hN : 2 ≤ Fintype.card (Fin 2)) :
    ¬ SatisfiesIR (V := Fin 3) (N := Fin 2) (shortestPathMechanism hN) := by
  rw [shortestPathMechanism_eq]
  exact shortestPathMechanismWith_not_ir hN defaultDepthOrder defaultPathStep defaultDepthOrder_spec
    (fun _ wt _ _ hDAG hnone hv =>
      defaultPathStep_spec hDAG wt ⟨none, hnone, mem_reachableNodes.1 hv⟩)

/-- Refutation of the contractor-truthfulness half of Theorem (`main.tex:495-497`,
`arXiv:2311.08903`) under any valid descending-depth tie-breaking order and shortest-path
selector. On `irProfile`, contractor `0` gets utility `-1` when truthful, but increases its
utility to `0` by misreporting all edge weights as `100` (so contractor `1` wins). -/
theorem shortestPathMechanismWith_not_contractorTruthful (hN : 2 ≤ Fintype.card (Fin 2))
    (ordFn : Digraph (Option (Fin 3)) → List (Fin 3))
    (stepFn : Digraph (Option (Fin 3)) → (Option (Fin 3) × Option (Fin 3) → ℝ) →
      Finset (Option (Fin 3)) → Fin 3 → PathStep (Fin 3))
    (hord : ∀ G, IsDescendingDepthOrder G (ordFn G))
    (hstep : ∀ G wt S v, IsDAG G → none ∈ S → v ∈ reachableNodes G →
      IsShortestPathStep G wt S v (stepFn G wt S v)) :
    ¬ SatisfiesContractorTruthfulness (shortestPathMechanismWith hN ordFn stepFn) := by
  intro hct
  let highCost : Option (Fin 3) × Option (Fin 3) → ℝ := fun _ => 100
  let θHigh : ReportProfile (Fin 3) (Fin 2) := irProfile.updateContractor 0 highCost
  have hθHigh : ValidReportProfile θHigh :=
    irProfile_connected.toValidReportProfile.updateContractor 0
      (fun _ _ _ => by norm_num [highCost])
  have hgraphHigh : θHigh.graph = irGraph := ReportProfile.updateContractor_graph _ _ _
  have hback : θHigh.updateContractor 0 (irProfile.cost 0) = irProfile := by
    ext u w
    · rw [ReportProfile.updateContractor_graph, ReportProfile.updateContractor_graph]
    · by_cases hu : u = 0
      · subst hu
        rw [ReportProfile.updateContractor_cost_same]
      · rw [ReportProfile.updateContractor_cost_ne _ hu,
          ReportProfile.updateContractor_cost_ne _ hu]
  have hineq := hct θHigh hθHigh 0 (irProfile.cost 0)
    (fun u w h => irCost_pos 0 u w (hgraphHigh ▸ h))
  rw [hback, ir_winner_utility hN ordFn stepFn hord hstep] at hineq
  have hmst0 : contractorMstCost θHigh 0 = 300 := by
    rw [contractorMstCost_eq, mstCostOfGraph_eq_sum, hgraphHigh,
      ReportProfile.updateContractor_cost_same, irGraph_reachableNodes, Fin.sum_univ_three]
    have hconst : ∀ v : Fin 3, minInCost irGraph highCost v = 100 := fun v => by
      have hv : v ∈ reachableNodes irGraph := by
        rw [irGraph_reachableNodes]; exact Finset.mem_univ v
      rw [minInCost_eq_cost_minInParent highCost hv]
    simp only [hconst]
    norm_num
  have hmst1 : contractorMstCost θHigh 1 = 21 := by
    rw [contractorMstCost_eq, hgraphHigh,
      ReportProfile.updateContractor_cost_ne _ (by decide : (1 : Fin 2) ≠ 0)]
    have h1 := irProfile_mstCost1
    rw [contractorMstCost_eq] at h1
    exact h1
  have hwHigh : selectWinner hN θHigh = 1 := by
    refine selectWinner_eq_of_strict_min hN θHigh 1 fun j hj => ?_
    have hj0 : j = 0 := by omega
    subst hj0
    rw [hmst0, hmst1]
    norm_num
  have hutilHigh : (shortestPathMechanismWith hN ordFn stepFn).contractorUtility
      (irProfile.cost 0) 0 θHigh = 0 :=
    CostSharingMechanism.contractorUtility_of_ne_winner _ _
      (by rw [shortestPathMechanismWith_winner, hwHigh]; decide)
  rw [hutilHigh] at hineq
  linarith

/-- Refutation of contractor-side truthfulness (`main.tex:495-497`) for the canonical
`shortestPathMechanism`. -/
theorem shortestPathMechanism_not_contractorTruthful (hN : 2 ≤ Fintype.card (Fin 2)) :
    ¬ SatisfiesContractorTruthfulness (V := Fin 3) (N := Fin 2) (shortestPathMechanism hN) := by
  rw [shortestPathMechanism_eq]
  exact shortestPathMechanismWith_not_contractorTruthful hN defaultDepthOrder defaultPathStep
    defaultDepthOrder_spec (fun _ wt _ _ hDAG hnone hv =>
      defaultPathStep_spec hDAG wt ⟨none, hnone, mem_reachableNodes.1 hv⟩)

/-! ### Counterexample 2: Node Truthfulness (`main.tex:495-497`) -/

section NodeTruthfulnessCounterexample

private def ntGraph : Digraph (Option (Fin 3)) where
  Adj u w :=
    (u = none ∧ w = some 0) ∨
    (u = some 0 ∧ w = some 2) ∨
    (u = some 2 ∧ w = some 1) ∨
    (u = none ∧ w = some 1)

private def ntCutGraph : Digraph (Option (Fin 3)) where
  Adj u w :=
    (u = none ∧ w = some 0) ∨
    (u = some 0 ∧ w = some 2) ∨
    (u = none ∧ w = some 1)

private def ntCost (k : Fin 2) (e : Option (Fin 3) × Option (Fin 3)) : ℝ :=
  if k = 0 then
    if e = (none, some 0) then 1
    else if e = (some 0, some 2) then 1
    else if e = (some 2, some 1) then 1
    else if e = (none, some 1) then 10
    else 1
  else
    if e = (none, some 0) then 100
    else if e = (some 0, some 2) then 100
    else if e = (some 2, some 1) then 1000
    else if e = (none, some 1) then 100
    else 1

private def ntProfile : ReportProfile (Fin 3) (Fin 2) where
  graph := ntGraph
  cost := ntCost

private def ntCutProfile : ReportProfile (Fin 3) (Fin 2) where
  graph := ntCutGraph
  cost := ntCost

private theorem ntGraph_isDAG : IsDAG ntGraph :=
  IsDAG.of_rank (fun x => match x with | none => 0 | some y => if y.1 = 0 then 1 else
      if y.1 = 2 then 2 else 3)
    (fun _ _ h => by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)

private theorem ntCost_pos (k : Fin 2) (u w : Option (Fin 3)) (h : ntGraph.Adj u w) :
    0 < ntCost k (u, w) := by
  have hk : k = 0 ∨ k = 1 := by fin_cases k <;> simp
  rcases hk with rfl | rfl <;>
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    norm_num [ntCost]

private theorem ntCutGraph_le : ntCutGraph ≤ ntGraph := by
  intro u w h
  rcases h with h1 | h2 | h3
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (Or.inr h3))

private theorem ntCutProfile_connected : ConnectedReportProfile ntCutProfile := by
  refine ⟨⟨ntGraph_isDAG.mono ntCutGraph_le, fun k u w h => ntCost_pos k u w (ntCutGraph_le h)⟩,
    fun v => ?_⟩
  have hv : v = 0 ∨ v = 1 ∨ v = 2 := by fin_cases v <;> simp
  rcases hv with rfl | rfl | rfl
  · exact Reachable.single (Or.inl ⟨rfl, rfl⟩)
  · exact Reachable.single (Or.inr (Or.inr ⟨rfl, rfl⟩))
  · exact Reachable.tail (v := some 0) (Reachable.single (Or.inl ⟨rfl, rfl⟩))
      (Or.inr (Or.inl ⟨rfl, rfl⟩))

private theorem ntProfile_connected : ConnectedReportProfile ntProfile :=
  ⟨⟨ntGraph_isDAG, ntCost_pos⟩,
    fun v => (ntCutProfile_connected.connected v).mono ntCutGraph_le⟩

private theorem ntGraph_reachableNodes : reachableNodes ntGraph = Finset.univ :=
  ntProfile_connected.reachableNodes_eq_univ

private theorem ntCutGraph_reachableNodes : reachableNodes ntCutGraph = Finset.univ :=
  ntCutProfile_connected.reachableNodes_eq_univ

private theorem ntCutProfile_update_eq :
    ntCutProfile.updateNode 2 (ntProfile.graph.Adj (some 2)) = ntProfile := by
  ext u w
  · rw [ReportProfile.updateNode_adj]
    simp only [ntCutProfile, ntProfile, ntCutGraph, ntGraph]
    split_ifs with hu
    · subst hu
      simp
    · constructor
      · rintro (h | h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inr h))
      · rintro (h | h | ⟨rfl, _⟩ | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact absurd rfl hu
        · exact Or.inr (Or.inr h)
  · rw [ReportProfile.updateNode_cost]
    rfl

private theorem ntGraph_depths :
    nodeDepth ntGraph 0 = 1 ∧ nodeDepth ntGraph 1 = 1 ∧ nodeDepth ntGraph 2 = 2 := by
  refine ⟨nodeDepth_eq_one_of_adj (Or.inl ⟨rfl, rfl⟩),
    nodeDepth_eq_one_of_adj (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))), ?_⟩
  have hle : nodeDepth ntGraph 2 ≤ 2 := by
    have h1 : ntGraph.Adj none (some 0) := Or.inl ⟨rfl, rfl⟩
    have h2 : ntGraph.Adj (some 0) (some 2) := Or.inr (Or.inl ⟨rfl, rfl⟩)
    have h := nodeDepth_le_length (DirWalk.cons h1 (DirWalk.cons h2 DirWalk.nil))
    rw [DirWalk.length_cons, DirWalk.length_cons, DirWalk.length_nil] at h
    exact h
  have hpos : 0 < nodeDepth ntGraph 2 :=
    nodeDepth_pos_of_reachable (ntProfile_connected.connected 2)
  have hne1 : nodeDepth ntGraph 2 ≠ 1 := by
    intro h1
    have hadj := adj_source_of_nodeDepth_eq_one (ntProfile_connected.connected 2) h1
    rcases hadj with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ <;> cases h
  omega

private theorem ntCutGraph_depths :
    nodeDepth ntCutGraph 0 = 1 ∧ nodeDepth ntCutGraph 1 = 1 ∧ nodeDepth ntCutGraph 2 = 2 := by
  refine ⟨nodeDepth_eq_one_of_adj (Or.inl ⟨rfl, rfl⟩),
    nodeDepth_eq_one_of_adj (Or.inr (Or.inr ⟨rfl, rfl⟩)), ?_⟩
  have hle : nodeDepth ntCutGraph 2 ≤ 2 := by
    have h1 : ntCutGraph.Adj none (some 0) := Or.inl ⟨rfl, rfl⟩
    have h2 : ntCutGraph.Adj (some 0) (some 2) := Or.inr (Or.inl ⟨rfl, rfl⟩)
    have h := nodeDepth_le_length (DirWalk.cons h1 (DirWalk.cons h2 DirWalk.nil))
    rw [DirWalk.length_cons, DirWalk.length_cons, DirWalk.length_nil] at h
    exact h
  have hpos : 0 < nodeDepth ntCutGraph 2 :=
    nodeDepth_pos_of_reachable (ntCutProfile_connected.connected 2)
  have hne1 : nodeDepth ntCutGraph 2 ≠ 1 := by
    intro h1
    have hadj := adj_source_of_nodeDepth_eq_one (ntCutProfile_connected.connected 2) h1
    rcases hadj with ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, h⟩ <;> cases h
  omega

private theorem ntProfile_mstCost0 : contractorMstCost ntProfile 0 = 3 := by
  rw [contractorMstCost_eq, mstCostOfGraph_eq_sum]
  change ∑ v ∈ reachableNodes ntGraph, minInCost ntGraph (ntCost 0) v = 3
  rw [ntGraph_reachableNodes, Fin.sum_univ_three]
  have h0 : minInCost ntGraph (ntCost 0) 0 = 1 := by
    rw [minInCost_eq_of_unique_parent (ntCost 0) Reachable.refl (Or.inl ⟨rfl, rfl⟩) (fun u h => by
      rcases h with ⟨rfl, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
      · rfl
      · cases h
      · cases h
      · cases h)]
    norm_num [ntCost]
  have h1 : minInCost ntGraph (ntCost 0) 1 = 1 := by
    have hr2 : Reachable ntGraph none (some 2) := ntProfile_connected.connected 2
    rw [minInCost_eq_of_two_parents (ntCost 0) hr2
      (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) (u₂ := none)
      (fun u h => by
        rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
        · cases h
        · cases h
        · exact Or.inl rfl
        · exact Or.inr rfl)
      (by norm_num [ntCost])]
    norm_num [ntCost]
  have h2 : minInCost ntGraph (ntCost 0) 2 = 1 := by
    have hr0 : Reachable ntGraph none (some 0) := ntProfile_connected.connected 0
    rw [minInCost_eq_of_unique_parent (ntCost 0) hr0
      (Or.inr (Or.inl ⟨rfl, rfl⟩)) (fun u h => by
        rcases h with ⟨_, h⟩ | ⟨rfl, _⟩ | ⟨_, h⟩ | ⟨_, h⟩
        · cases h
        · rfl
        · cases h
        · cases h)]
    norm_num [ntCost]
  linarith

private theorem ntProfile_mstCost1 : contractorMstCost ntProfile 1 = 300 := by
  rw [contractorMstCost_eq, mstCostOfGraph_eq_sum]
  change ∑ v ∈ reachableNodes ntGraph, minInCost ntGraph (ntCost 1) v = 300
  rw [ntGraph_reachableNodes, Fin.sum_univ_three]
  have h0 : minInCost ntGraph (ntCost 1) 0 = 100 := by
    rw [minInCost_eq_of_unique_parent (ntCost 1) Reachable.refl (Or.inl ⟨rfl, rfl⟩) (fun u h => by
      rcases h with ⟨rfl, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
      · rfl
      · cases h
      · cases h
      · cases h)]
    norm_num [ntCost]
  have h1 : minInCost ntGraph (ntCost 1) 1 = 100 := by
    rw [minInCost_eq_of_two_parents (ntCost 1) Reachable.refl
      (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))) (u₂ := some 2)
      (fun u h => by
        rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
        · cases h
        · cases h
        · exact Or.inr rfl
        · exact Or.inl rfl)
      (by norm_num [ntCost])]
    norm_num [ntCost]
  have h2 : minInCost ntGraph (ntCost 1) 2 = 100 := by
    have hr0 : Reachable ntGraph none (some 0) := ntProfile_connected.connected 0
    rw [minInCost_eq_of_unique_parent (ntCost 1) hr0
      (Or.inr (Or.inl ⟨rfl, rfl⟩)) (fun u h => by
        rcases h with ⟨_, h⟩ | ⟨rfl, _⟩ | ⟨_, h⟩ | ⟨_, h⟩
        · cases h
        · rfl
        · cases h
        · cases h)]
    norm_num [ntCost]
  linarith

private theorem ntCutProfile_mstCost0 : contractorMstCost ntCutProfile 0 = 12 := by
  rw [contractorMstCost_eq, mstCostOfGraph_eq_sum]
  change ∑ v ∈ reachableNodes ntCutGraph, minInCost ntCutGraph (ntCost 0) v = 12
  rw [ntCutGraph_reachableNodes, Fin.sum_univ_three]
  have h0 : minInCost ntCutGraph (ntCost 0) 0 = 1 := by
    rw [minInCost_eq_of_unique_parent (ntCost 0) Reachable.refl (Or.inl ⟨rfl, rfl⟩) (fun u h => by
      rcases h with ⟨rfl, _⟩ | ⟨_, h⟩ | ⟨_, h⟩
      · rfl
      · cases h
      · cases h)]
    norm_num [ntCost]
  have h1 : minInCost ntCutGraph (ntCost 0) 1 = 10 := by
    rw [minInCost_eq_of_unique_parent (ntCost 0) Reachable.refl (Or.inr (Or.inr ⟨rfl, rfl⟩))
      (fun u h => by
        rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, _⟩
        · cases h
        · cases h
        · rfl)]
    norm_num [ntCost]
  have h2 : minInCost ntCutGraph (ntCost 0) 2 = 1 := by
    have hr0 : Reachable ntCutGraph none (some 0) := ntCutProfile_connected.connected 0
    rw [minInCost_eq_of_unique_parent (ntCost 0) hr0
      (Or.inr (Or.inl ⟨rfl, rfl⟩)) (fun u h => by
        rcases h with ⟨_, h⟩ | ⟨rfl, _⟩ | ⟨_, h⟩
        · cases h
        · rfl
        · cases h)]
    norm_num [ntCost]
  linarith

private theorem ntCutProfile_mstCost1 : contractorMstCost ntCutProfile 1 = 300 := by
  rw [contractorMstCost_eq, mstCostOfGraph_eq_sum]
  change ∑ v ∈ reachableNodes ntCutGraph, minInCost ntCutGraph (ntCost 1) v = 300
  rw [ntCutGraph_reachableNodes, Fin.sum_univ_three]
  have h0 : minInCost ntCutGraph (ntCost 1) 0 = 100 := by
    rw [minInCost_eq_of_unique_parent (ntCost 1) Reachable.refl (Or.inl ⟨rfl, rfl⟩) (fun u h => by
      rcases h with ⟨rfl, _⟩ | ⟨_, h⟩ | ⟨_, h⟩
      · rfl
      · cases h
      · cases h)]
    norm_num [ntCost]
  have h1 : minInCost ntCutGraph (ntCost 1) 1 = 100 := by
    rw [minInCost_eq_of_unique_parent (ntCost 1) Reachable.refl (Or.inr (Or.inr ⟨rfl, rfl⟩))
      (fun u h => by
        rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, _⟩
        · cases h
        · cases h
        · rfl)]
    norm_num [ntCost]
  have h2 : minInCost ntCutGraph (ntCost 1) 2 = 100 := by
    have hr0 : Reachable ntCutGraph none (some 0) := ntCutProfile_connected.connected 0
    rw [minInCost_eq_of_unique_parent (ntCost 1) hr0
      (Or.inr (Or.inl ⟨rfl, rfl⟩)) (fun u h => by
        rcases h with ⟨_, h⟩ | ⟨rfl, _⟩ | ⟨_, h⟩
        · cases h
        · rfl
        · cases h)]
    norm_num [ntCost]
  linarith

private theorem nt_step1_unique {G : Digraph (Option (Fin 3))}
    (hDAG : IsDAG G) (hle : G ≤ ntGraph)
    (h0 : G.Adj none (some 0)) (h02 : G.Adj (some 0) (some 2))
    {step : PathStep (Fin 3)}
    (hstep : IsShortestPathStep G (ntCost 0) {none} 2 step) :
    minPathCost G (ntCost 0) {none} (some 2) = 2 ∧
      step.verts = {none, some 0, some 2} := by
  have hwalk_eq : ∀ (p : DirWalk G none (some 2)),
      p.cost (ntCost 0) = 2 ∧ p.vertices = {none, some 0, some 2} := by
    intro p
    cases p with
    | @cons _ b _ h1 q1 =>
      have hb : b = some 0 ∨ b = some 1 := by
        rcases hle h1 with ⟨_, rfl⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨_, rfl⟩
        · exact Or.inl rfl
        · cases hbad
        · cases hbad
        · exact Or.inr rfl
      rcases hb with rfl | rfl
      · cases q1 with
        | @cons _ c _ h2 q2 =>
          have hc : c = some 2 := by
            rcases hle h2 with ⟨hbad, _⟩ | ⟨_, rfl⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩
            · cases hbad
            · rfl
            · cases hbad
            · cases hbad
          subst hc
          cases q2 with
          | nil =>
            refine ⟨?_, ?_⟩
            · rw [DirWalk.cost_cons, DirWalk.cost_cons, DirWalk.cost_nil]
              norm_num [ntCost]
            · simp [DirWalk.vertices_cons, DirWalk.vertices_nil]
          | @cons _ d _ h3 q3 =>
            have hd : d = some 1 := by
              rcases hle h3 with ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨_, rfl⟩ | ⟨hbad, _⟩
              · cases hbad
              · cases hbad
              · rfl
              · cases hbad
            subst hd
            cases q3 with
            | cons h4 _ =>
              rcases hle h4 with ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩ <;> cases hbad
      · cases q1 with
        | cons h2 _ =>
          rcases hle h2 with ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩ <;> cases hbad
  have hmin : minPathCost G (ntCost 0) {none} (some 2) = 2 := by
    apply le_antisymm
    · have hle' := minPathCost_le_walk_cost hDAG (ntCost 0) (Finset.mem_singleton_self none)
        (DirWalk.cons h0 (DirWalk.cons h02 DirWalk.nil))
      rw [DirWalk.cost_cons, DirWalk.cost_cons, DirWalk.cost_nil] at hle'
      norm_num [ntCost] at hle'
      exact hle'
    · obtain ⟨u, hu, p, hp⟩ := exists_walk_cost_eq_minPathCost hDAG (ntCost 0)
        ⟨none, Finset.mem_singleton_self none,
          Reachable.tail (v := some 0) (Reachable.single h0) h02⟩
      simp only [Finset.mem_singleton] at hu
      subst hu
      rw [← hp, (hwalk_eq p).1]
  rcases hstep with ⟨u, hu, p, _, hpv, _⟩
  simp only [Finset.mem_singleton] at hu
  subst hu
  exact ⟨hmin, hpv.symm.trans (hwalk_eq p).2⟩

private theorem ntFull_minPathCost1 :
    minPathCost ntGraph (ntCost 0) {none, some 0, some 2} (some 1) = 1 := by
  apply le_antisymm
  · have hmem : (some (2 : Fin 3)) ∈ ({none, some 0, some 2} : Finset (Option (Fin 3))) := by simp
    have h21 : ntGraph.Adj (some 2) (some 1) := Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    have hle := minPathCost_le_walk_cost ntGraph_isDAG (ntCost 0) hmem
      (DirWalk.cons h21 DirWalk.nil)
    rw [DirWalk.cost_cons, DirWalk.cost_nil] at hle
    norm_num [ntCost] at hle
    exact hle
  · have hreach : ∃ u ∈ ({none, some 0, some 2} : Finset (Option (Fin 3))),
        Reachable ntGraph u (some 1) :=
      ⟨none, Finset.mem_insert_self _ _, ntProfile_connected.connected 1⟩
    obtain ⟨u, hu, p, hp⟩ := exists_walk_cost_eq_minPathCost ntGraph_isDAG (ntCost 0) hreach
    rw [← hp]
    cases p with
    | nil =>
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with h | h | h <;> cases h
    | @cons _ v _ h1 q1 =>
      have hnn := q1.cost_nonneg (fun x y hxy => le_of_lt (ntCost_pos 0 x y hxy))
      rw [DirWalk.cost_cons]
      have hval : 1 ≤ ntCost 0 (u, v) := by
        rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num [ntCost]
      linarith

private theorem ntFull_share2 (hN : 2 ≤ Fintype.card (Fin 2))
    (ordFn : Digraph (Option (Fin 3)) → List (Fin 3))
    (stepFn : Digraph (Option (Fin 3)) → (Option (Fin 3) × Option (Fin 3) → ℝ) →
      Finset (Option (Fin 3)) → Fin 3 → PathStep (Fin 3))
    (hord : ∀ G, IsDescendingDepthOrder G (ordFn G))
    (hstep : ∀ G wt S v, IsDAG G → none ∈ S → v ∈ reachableNodes G →
      IsShortestPathStep G wt S v (stepFn G wt S v)) :
    (shortestPathMechanismWith hN ordFn stepFn).share ntProfile 2 = 200 := by
  have hw : selectWinner hN ntProfile = 0 := by
    refine selectWinner_eq_of_strict_min hN ntProfile 0 fun j hj => ?_
    have hj1 : j = 1 := by omega
    subst hj1
    rw [ntProfile_mstCost0, ntProfile_mstCost1]
    norm_num
  have hs : selectSecond hN ntProfile = 1 := selectSecond_fin2_eq hN ntProfile hw (by decide)
  have hcases := descendingOrder_fin3_top2 (hord ntGraph) ntGraph_reachableNodes ntGraph_depths.1
    ntGraph_depths.2.1 ntGraph_depths.2.2
  have hs1 := nt_step1_unique ntGraph_isDAG le_rfl (Or.inl ⟨rfl, rfl⟩) (Or.inr (Or.inl ⟨rfl, rfl⟩))
    (hstep ntGraph (ntCost 0) {none} 2 ntGraph_isDAG (by simp)
      (by rw [ntGraph_reachableNodes]; exact Finset.mem_univ 2))
  have hvis1 : ({none} ∪ (stepFn ntGraph (ntCost 0) {none} 2).verts : Finset (Option (Fin 3))) =
      {none, some 0, some 2} := by
    rw [hs1.2]; ext x; simp
  have hres :
      (spLoop ntGraph (ntCost 0) (stepFn ntGraph (ntCost 0)) (ordFn ntGraph)
        (spInitState (Fin 3))).dist 2 = 2 ∧
      (spLoop ntGraph (ntCost 0) (stepFn ntGraph (ntCost 0)) (ordFn ntGraph)
        (spInitState (Fin 3))).totalDist = 3 := by
    rcases hcases with hord_eq | hord_eq <;> rw [hord_eq]
    · rw [spLoop_cons]
      simp only [spInitState_visited, spInitState_totalDist, hvis1, hs1.1]
      have hstep0 := isShortestPathStep_of_mem ntGraph_isDAG (ntCost_pos 0)
        (S := {none, some 0, some 2}) (v := 0) (by simp)
        (hstep ntGraph (ntCost 0) _ 0 ntGraph_isDAG (by simp)
          (by rw [ntGraph_reachableNodes]; exact Finset.mem_univ 0))
      have hvis2 : ({none, some 0, some 2} ∪
          (stepFn ntGraph (ntCost 0) {none, some 0, some 2} 0).verts :
          Finset (Option (Fin 3))) = {none, some 0, some 2} := by
        rw [hstep0.2.1]; ext x; simp
      rw [spLoop_cons]
      simp only [hvis2, hstep0.1]
      rw [spLoop_cons, spLoop_nil]
      dsimp only
      rw [ntFull_minPathCost1]
      refine ⟨by simp [Function.update], by norm_num⟩
    · rw [spLoop_cons]
      simp only [spInitState_visited, spInitState_totalDist, hvis1, hs1.1]
      have h0_in : some (0 : Fin 3) ∈ {none, some 0, some 2} ∪
          (stepFn ntGraph (ntCost 0) {none, some 0, some 2} 1).verts :=
        Finset.mem_union_left _ (by simp)
      have hstep0 := isShortestPathStep_of_mem ntGraph_isDAG (ntCost_pos 0) h0_in
        (hstep ntGraph (ntCost 0) _ 0 ntGraph_isDAG (Finset.mem_union_left _ (by simp))
          (by rw [ntGraph_reachableNodes]; exact Finset.mem_univ 0))
      rw [spLoop_cons, spLoop_cons, spLoop_nil]
      dsimp only
      rw [ntFull_minPathCost1, hstep0.1]
      refine ⟨by simp [Function.update], by norm_num⟩
  rw [shortestPathMechanismWith_share, hw, hs, ntProfile_mstCost1]
  change ((spLoop ntGraph (ntCost 0) (stepFn ntGraph (ntCost 0)) (ordFn ntGraph)
      (spInitState (Fin 3))).dist 2 /
    (spLoop ntGraph (ntCost 0) (stepFn ntGraph (ntCost 0)) (ordFn ntGraph)
      (spInitState (Fin 3))).totalDist) * 300 = 200
  rw [hres.1, hres.2]
  norm_num

private theorem ntCut_share2 (hN : 2 ≤ Fintype.card (Fin 2))
    (ordFn : Digraph (Option (Fin 3)) → List (Fin 3))
    (stepFn : Digraph (Option (Fin 3)) → (Option (Fin 3) × Option (Fin 3) → ℝ) →
      Finset (Option (Fin 3)) → Fin 3 → PathStep (Fin 3))
    (hord : ∀ G, IsDescendingDepthOrder G (ordFn G))
    (hstep : ∀ G wt S v, IsDAG G → none ∈ S → v ∈ reachableNodes G →
      IsShortestPathStep G wt S v (stepFn G wt S v)) :
    (shortestPathMechanismWith hN ordFn stepFn).share ntCutProfile 2 = 50 := by
  have hw : selectWinner hN ntCutProfile = 0 := by
    refine selectWinner_eq_of_strict_min hN ntCutProfile 0 fun j hj => ?_
    have hj1 : j = 1 := by omega
    subst hj1
    rw [ntCutProfile_mstCost0, ntCutProfile_mstCost1]
    norm_num
  have hs : selectSecond hN ntCutProfile = 1 := selectSecond_fin2_eq hN ntCutProfile hw (by decide)
  have hDAG : IsDAG ntCutGraph := ntCutProfile_connected.isDAG
  have hpos0 : ∀ a b, ntCutGraph.Adj a b → 0 < ntCost 0 (a, b) :=
    fun a b hab => ntCost_pos 0 a b (ntCutGraph_le hab)
  have hcases := descendingOrder_fin3_top2 (hord ntCutGraph) ntCutGraph_reachableNodes
    ntCutGraph_depths.1 ntCutGraph_depths.2.1 ntCutGraph_depths.2.2
  have hs1 := nt_step1_unique hDAG ntCutGraph_le (Or.inl ⟨rfl, rfl⟩) (Or.inr (Or.inl ⟨rfl, rfl⟩))
    (hstep ntCutGraph (ntCost 0) {none} 2 hDAG (by simp)
      (by rw [ntCutGraph_reachableNodes]; exact Finset.mem_univ 2))
  have hvis1 : ({none} ∪ (stepFn ntCutGraph (ntCost 0) {none} 2).verts :
      Finset (Option (Fin 3))) = {none, some 0, some 2} := by
    rw [hs1.2]; ext x; simp
  have hno_in_none : ∀ u, ¬ ntCutGraph.Adj u none := fun u h => by
    rcases h with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ <;> cases h2
  have huniq1 : ∀ u, ntCutGraph.Adj u (some 1) → u = none := fun u h => by
    rcases h with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
    · cases h2
    · cases h2
    · exact h1
  have hstep1_cut := isShortestPathStep_unique_parent_source hDAG (wt := ntCost 0)
    (S := {none, some 0, some 2}) (v := 1) (by simp) (by decide)
    (Or.inr (Or.inr ⟨rfl, rfl⟩)) huniq1 hno_in_none
    (hstep ntCutGraph (ntCost 0) {none, some 0, some 2} 1 hDAG (by simp)
      (by rw [ntCutGraph_reachableNodes]; exact Finset.mem_univ 1))
  have hcost1_cut : minPathCost ntCutGraph (ntCost 0) {none, some 0, some 2} (some 1) = 10 := by
    rw [hstep1_cut.1]; norm_num [ntCost]
  have hres :
      (spLoop ntCutGraph (ntCost 0) (stepFn ntCutGraph (ntCost 0)) (ordFn ntCutGraph)
        (spInitState (Fin 3))).dist 2 = 2 ∧
      (spLoop ntCutGraph (ntCost 0) (stepFn ntCutGraph (ntCost 0)) (ordFn ntCutGraph)
        (spInitState (Fin 3))).totalDist = 12 := by
    rcases hcases with hord_eq | hord_eq <;> rw [hord_eq]
    · rw [spLoop_cons]
      simp only [spInitState_visited, spInitState_totalDist, hvis1, hs1.1]
      have hstep0 := isShortestPathStep_of_mem hDAG hpos0
        (S := {none, some 0, some 2}) (v := 0) (by simp)
        (hstep ntCutGraph (ntCost 0) _ 0 hDAG (by simp)
          (by rw [ntCutGraph_reachableNodes]; exact Finset.mem_univ 0))
      have hvis2 : ({none, some 0, some 2} ∪
          (stepFn ntCutGraph (ntCost 0) {none, some 0, some 2} 0).verts :
          Finset (Option (Fin 3))) = {none, some 0, some 2} := by
        rw [hstep0.2.1]; ext x; simp
      rw [spLoop_cons]
      simp only [hvis2, hstep0.1]
      rw [spLoop_cons, spLoop_nil]
      dsimp only
      rw [hcost1_cut]
      refine ⟨by simp [Function.update], by norm_num⟩
    · rw [spLoop_cons]
      simp only [spInitState_visited, spInitState_totalDist, hvis1, hs1.1]
      have h0_in : some (0 : Fin 3) ∈ {none, some 0, some 2} ∪
          (stepFn ntCutGraph (ntCost 0) {none, some 0, some 2} 1).verts :=
        Finset.mem_union_left _ (by simp)
      have hstep0 := isShortestPathStep_of_mem hDAG hpos0 h0_in
        (hstep ntCutGraph (ntCost 0) _ 0 hDAG (Finset.mem_union_left _ (by simp))
          (by rw [ntCutGraph_reachableNodes]; exact Finset.mem_univ 0))
      rw [spLoop_cons, spLoop_cons, spLoop_nil]
      dsimp only
      rw [hcost1_cut, hstep0.1]
      refine ⟨by simp [Function.update], by norm_num⟩
  rw [shortestPathMechanismWith_share, hw, hs, ntCutProfile_mstCost1]
  change ((spLoop ntCutGraph (ntCost 0) (stepFn ntCutGraph (ntCost 0)) (ordFn ntCutGraph)
      (spInitState (Fin 3))).dist 2 /
    (spLoop ntCutGraph (ntCost 0) (stepFn ntCutGraph (ntCost 0)) (ordFn ntCutGraph)
      (spInitState (Fin 3))).totalDist) * 300 = 50
  rw [hres.1, hres.2]
  norm_num

end NodeTruthfulnessCounterexample

/-- Refutation of the node-truthfulness half of Theorem (`main.tex:495-497`, `arXiv:2311.08903`)
under any valid descending-depth tie-breaking order and shortest-path selector. On `ntProfile`
(`ConnectedReportProfile`), depth-2 node `2` reduces its cost share from `200` to `50` by
cutting edge `(2, 1)` to depth-1 node `1`, while all nodes remain connected. -/
theorem shortestPathMechanismWith_not_nodeTruthful (hN : 2 ≤ Fintype.card (Fin 2))
    (ordFn : Digraph (Option (Fin 3)) → List (Fin 3))
    (stepFn : Digraph (Option (Fin 3)) → (Option (Fin 3) × Option (Fin 3) → ℝ) →
      Finset (Option (Fin 3)) → Fin 3 → PathStep (Fin 3))
    (hord : ∀ G, IsDescendingDepthOrder G (ordFn G))
    (hstep : ∀ G wt S v, IsDAG G → none ∈ S → v ∈ reachableNodes G →
      IsShortestPathStep G wt S v (stepFn G wt S v)) :
    ¬ SatisfiesNodeTruthfulness (shortestPathMechanismWith hN ordFn stepFn) := by
  intro hnt
  have hineq := hnt ntProfile ntCutProfile ntProfile_connected
    ntCutProfile_connected.toValidReportProfile ntCutGraph_le
    (fun w => by
      simp only [ntCutProfile, ntProfile, ntCutGraph, ntGraph]
      constructor
      · rintro (h | ⟨h, _⟩ | h)
        · exact Or.inl h
        · cases h
        · exact Or.inr (Or.inr (Or.inr h))
      · rintro (h | ⟨h, _⟩ | ⟨h, _⟩ | h)
        · exact Or.inl h
        · cases h
        · cases h
        · exact Or.inr (Or.inr h))
    ntCost_pos 2
  rw [ntCutProfile_update_eq, ntFull_share2 hN ordFn stepFn hord hstep,
    ntCut_share2 hN ordFn stepFn hord hstep] at hineq
  norm_num at hineq

/-- Refutation of node-side truthfulness (`main.tex:495-497`) for the canonical
`shortestPathMechanism`. -/
theorem shortestPathMechanism_not_nodeTruthful (hN : 2 ≤ Fintype.card (Fin 2)) :
    ¬ SatisfiesNodeTruthfulness (V := Fin 3) (N := Fin 2) (shortestPathMechanism hN) := by
  rw [shortestPathMechanism_eq]
  exact shortestPathMechanismWith_not_nodeTruthful hN defaultDepthOrder defaultPathStep
    defaultDepthOrder_spec (fun _ wt _ _ hDAG hnone hv =>
      defaultPathStep_spec hDAG wt ⟨none, hnone, mem_reachableNodes.1 hv⟩)

/-- Refutation of Theorem (`main.tex:495-497`, `arXiv:2311.08903`): the shortest path based
mechanism does NOT satisfy truthfulness under any valid descending-depth tie-breaking order and
shortest-path selector. -/
theorem shortestPathMechanismWith_not_truthful (hN : 2 ≤ Fintype.card (Fin 2))
    (ordFn : Digraph (Option (Fin 3)) → List (Fin 3))
    (stepFn : Digraph (Option (Fin 3)) → (Option (Fin 3) × Option (Fin 3) → ℝ) →
      Finset (Option (Fin 3)) → Fin 3 → PathStep (Fin 3))
    (hord : ∀ G, IsDescendingDepthOrder G (ordFn G))
    (hstep : ∀ G wt S v, IsDAG G → none ∈ S → v ∈ reachableNodes G →
      IsShortestPathStep G wt S v (stepFn G wt S v)) :
    ¬ SatisfiesTruthfulness (shortestPathMechanismWith hN ordFn stepFn) :=
  fun hT => shortestPathMechanismWith_not_nodeTruthful hN ordFn stepFn hord hstep hT.1

/-- Refutation of Theorem (`main.tex:495-497`, `arXiv:2311.08903`) for the canonical
`shortestPathMechanism`. -/
theorem shortestPathMechanism_not_truthful (hN : 2 ≤ Fintype.card (Fin 2)) :
    ¬ SatisfiesTruthfulness (V := Fin 3) (N := Fin 2) (shortestPathMechanism hN) :=
  fun hT => shortestPathMechanism_not_nodeTruthful hN hT.1

end Papers.arxiv_2311_08903
