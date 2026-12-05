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

public import Papers.arxiv_2311_08903.Model

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The Bird Rule Based Cost Sharing Mechanism on DAGs

This module formalizes Subsection 4.2 (`main.tex:297-383`) of
Tianyi Zhang, Dengji Zhao, Junyu Zhang, and Sizhe Gu,
*Cost Sharing under Private Costs and Connection Control on Directed Acyclic Graphs*
(`arXiv:2311.08903`).

## Main definitions

- `birdMechanism`: Algorithm 2 (, `main.tex:306-333`), allocating the
  second-minimum MST cost `c_{k*}^{mst}` in proportion to each reachable node's incident edge cost
  `k_i = minInCost` on the winning contractor's MST.

## Main results

- `birdMechanism_not_truthful`: Theorem (`main.tex:337-339`), via the 3-node counterexample in
  `main.tex:353-357` (`x_C = 20` before cutting `(C, B)` vs. `10 < 20` after).
- `birdMechanism_budgetBalance`: Theorem (`main.tex:360-362`).
- `birdMechanism_positiveness`: Theorem (`main.tex:367-369`).
- `birdMechanism_ir`: Theorem (`main.tex:375-377`).
- `birdMechanism_contractorTruthful`: contractor-side truthfulness holds even though node-side
  truthfulness fails.
-/

public section

namespace Papers.arxiv_2311_08903

/-! ### Algorithm 2: The Bird Rule Based Mechanism -/

/-- Algorithm 2: The Bird Rule Based Mechanism (, `main.tex:306-333`).
Each reachable node `i` pays `(k_i / c_{j*}^{mst}) * c_{k*}^{mst}`, where `k_i` is the cost of
`i`'s incident edge on the winning contractor's MST (`minInCost`). Unreachable nodes pay `0`. -/
noncomputable def birdMechanism {V N : Type*} [Fintype V] [DecidableEq V]
    [Fintype N] [DecidableEq N] (hN : 2 ≤ Fintype.card N) : CostSharingMechanism V N where
  winner := selectWinner hN
  payment := vickreyPayment hN
  selectedEdges θ' := dagMstEdges θ'.graph (θ'.cost (selectWinner hN θ'))
  share θ' i :=
    if i ∈ reachableNodes θ'.graph then
      (minInCost θ'.graph (θ'.cost (selectWinner hN θ')) i /
        contractorMstCost θ' (selectWinner hN θ')) *
        contractorMstCost θ' (selectSecond hN θ')
    else 0

@[simp]
theorem birdMechanism_winner {V N : Type*} [Fintype V] [DecidableEq V]
    [Fintype N] [DecidableEq N] (hN : 2 ≤ Fintype.card N) (θ' : ReportProfile V N) :
    (birdMechanism hN).winner θ' = selectWinner hN θ' := by rfl

@[simp]
theorem birdMechanism_payment {V N : Type*} [Fintype V] [DecidableEq V]
    [Fintype N] [DecidableEq N] (hN : 2 ≤ Fintype.card N) (θ' : ReportProfile V N) (j : N) :
    (birdMechanism hN).payment θ' j = vickreyPayment hN θ' j := by rfl

/-- Selected edge set of `birdMechanism`. -/
theorem birdMechanism_selectedEdges {V N : Type*} [Fintype V] [DecidableEq V]
    [Fintype N] [DecidableEq N] (hN : 2 ≤ Fintype.card N) (θ' : ReportProfile V N) :
    (birdMechanism hN).selectedEdges θ' =
      dagMstEdges θ'.graph (θ'.cost (selectWinner hN θ')) := by rfl

/-- Cost share of node `i` under `birdMechanism`. -/
theorem birdMechanism_share {V N : Type*} [Fintype V] [DecidableEq V]
    [Fintype N] [DecidableEq N] (hN : 2 ≤ Fintype.card N) (θ' : ReportProfile V N) (i : V) :
    (birdMechanism hN).share θ' i =
      if i ∈ reachableNodes θ'.graph then
        (minInCost θ'.graph (θ'.cost (selectWinner hN θ')) i /
          contractorMstCost θ' (selectWinner hN θ')) *
          contractorMstCost θ' (selectSecond hN θ')
      else 0 := by rfl

/-! ### Positive properties: Budget Balance, Positiveness, IR, Contractor Truthfulness -/

/-- Theorem (`main.tex:360-362`): The Bird rule based mechanism satisfies budget balance. -/
theorem birdMechanism_budgetBalance {V N : Type*} [Fintype V] [DecidableEq V]
    [Fintype N] [DecidableEq N] (hN : 2 ≤ Fintype.card N) :
    SatisfiesBB (V := V) (birdMechanism hN) := by
  intro θ' hθ'
  rw [show (birdMechanism hN).payment = vickreyPayment hN from rfl]
  rw [sum_abs_vickreyPayment hN hθ']
  set jStar := selectWinner hN θ'
  set kStar := selectSecond hN θ'
  by_cases hne : (reachableNodes θ'.graph).Nonempty
  · have hposW : 0 < contractorMstCost θ' jStar := by
      rw [contractorMstCost_eq]
      exact mstCostOfGraph_pos (fun a b hab => hθ'.posCost jStar a b hab) hne
    have hsum :
        ∑ i : V, (birdMechanism hN).share θ' i =
          ∑ i ∈ reachableNodes θ'.graph,
            (minInCost θ'.graph (θ'.cost jStar) i / contractorMstCost θ' jStar) *
              contractorMstCost θ' kStar := by
      calc
        ∑ i : V, (birdMechanism hN).share θ' i
          = ∑ i ∈ reachableNodes θ'.graph, (birdMechanism hN).share θ' i := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
            simp only [birdMechanism, hi, ↓reduceIte]
        _ = ∑ i ∈ reachableNodes θ'.graph,
              (minInCost θ'.graph (θ'.cost jStar) i / contractorMstCost θ' jStar) *
                contractorMstCost θ' kStar := by
            refine Finset.sum_congr rfl fun i hi => ?_
            simp only [birdMechanism, hi, ↓reduceIte, jStar, kStar]
    rw [hsum, ← Finset.sum_mul, ← Finset.sum_div]
    rw [contractorMstCost_eq, mstCostOfGraph_eq_sum]
    have hposW' : 0 < ∑ v ∈ reachableNodes θ'.graph, minInCost θ'.graph (θ'.cost jStar) v := by
      simpa [contractorMstCost_eq, mstCostOfGraph_eq_sum] using hposW
    rw [div_self (ne_of_gt hposW'), one_mul]
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hzeroS : contractorMstCost θ' kStar = 0 := by
      rw [contractorMstCost_eq, mstCostOfGraph_eq_sum, hne]
      simp
    rw [hzeroS]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hi : i ∉ reachableNodes θ'.graph := by simp [hne]
    simp only [birdMechanism, hi, ↓reduceIte]

/-- Theorem (`main.tex:367-369`): The Bird rule based mechanism satisfies positiveness. -/
theorem birdMechanism_positiveness {V N : Type*} [Fintype V] [DecidableEq V]
    [Fintype N] [DecidableEq N] (hN : 2 ≤ Fintype.card N) :
    SatisfiesPositiveness (V := V) (birdMechanism hN) := by
  intro θ' hθ' i
  unfold birdMechanism
  dsimp only
  split_ifs
  · refine mul_nonneg (div_nonneg ?_ ?_) ?_
    · exact minInCost_nonneg (fun a b hab => le_of_lt (hθ'.posCost _ a b hab)) i
    · rw [contractorMstCost_eq]
      exact mstCostOfGraph_nonneg (fun a b hab => le_of_lt (hθ'.posCost _ a b hab))
    · rw [contractorMstCost_eq]
      exact mstCostOfGraph_nonneg (fun a b hab => le_of_lt (hθ'.posCost _ a b hab))
  · exact le_rfl

/-- Theorem (`main.tex:375-377`): The Bird rule based mechanism satisfies individual rationality. -/
theorem birdMechanism_ir {V N : Type*} [Fintype V] [DecidableEq V]
    [Fintype N] [DecidableEq N] (hN : 2 ≤ Fintype.card N) :
    SatisfiesIR (V := V) (birdMechanism hN) :=
  satisfiesIR_of_mst_vickrey hN (birdMechanism hN) rfl rfl (fun _ => rfl)

/-- The Bird rule based mechanism satisfies contractor-side truthfulness. -/
theorem birdMechanism_contractorTruthful {V N : Type*} [Fintype V] [DecidableEq V]
    [Fintype N] [DecidableEq N] (hN : 2 ≤ Fintype.card N) :
    SatisfiesContractorTruthfulness (V := V) (birdMechanism hN) :=
  satisfiesContractorTruthfulness_of_mst_vickrey hN (birdMechanism hN) rfl rfl (fun _ => rfl)

/-! ### Failure of truthfulness (Theorem, `main.tex:337-357`) -/

section Counterexample

/- Nodes: `0 = A`, `1 = C`, `2 = B` (topological order `s < A < C < B`). -/
private def brGraph : Digraph (Option (Fin 3)) where
  Adj u w :=
    (u = none ∧ w = some 0) ∨
    (u = none ∧ w = some 1) ∨
    (u = some 1 ∧ w = some 2) ∨
    (u = some 0 ∧ w = some 2)

private def brCutGraph : Digraph (Option (Fin 3)) where
  Adj u w :=
    (u = none ∧ w = some 0) ∨
    (u = none ∧ w = some 1) ∨
    (u = some 0 ∧ w = some 2)

private def brCost (k : Fin 2) (e : Option (Fin 3) × Option (Fin 3)) : ℝ :=
  if k = 0 then
    if e = (none, some 0) then 2
    else if e = (none, some 1) then 4
    else if e = (some 1, some 2) then 1
    else if e = (some 0, some 2) then 8
    else 1
  else
    if e = (none, some 0) then 10
    else if e = (none, some 1) then 10
    else if e = (some 0, some 2) then 15
    else if e = (some 1, some 2) then 20
    else 1

private def brProfile : ReportProfile (Fin 3) (Fin 2) where
  graph := brGraph
  cost := brCost

private def brCutProfile : ReportProfile (Fin 3) (Fin 2) where
  graph := brCutGraph
  cost := brCost

private theorem brGraph_isDAG : IsDAG brGraph :=
  IsDAG.of_rank (fun x => match x with | none => 0 | some y => y.1 + 1)
    (fun _ _ h => by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)

private theorem brCost_pos (k : Fin 2) (u w : Option (Fin 3)) (h : brGraph.Adj u w) :
    0 < brCost k (u, w) := by
  fin_cases k <;> rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    norm_num [brCost]

private theorem brCutGraph_le : brCutGraph ≤ brGraph := by
  intro u w h
  rcases h with h1 | h2 | h3
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (Or.inr h3))

private theorem brCutProfile_connected : ConnectedReportProfile brCutProfile := by
  refine ⟨⟨brGraph_isDAG.mono brCutGraph_le, fun k u w h => brCost_pos k u w (brCutGraph_le h)⟩,
    fun v => ?_⟩
  fin_cases v
  · exact Reachable.single (Or.inl ⟨rfl, rfl⟩)
  · exact Reachable.single (Or.inr (Or.inl ⟨rfl, rfl⟩))
  · exact Reachable.tail (v := some 0) (Reachable.single (Or.inl ⟨rfl, rfl⟩))
      (Or.inr (Or.inr ⟨rfl, rfl⟩))

private theorem brProfile_connected : ConnectedReportProfile brProfile :=
  ⟨⟨brGraph_isDAG, brCost_pos⟩,
    fun v => (brCutProfile_connected.connected v).mono brCutGraph_le⟩

private theorem brCutProfile_update_eq :
    brCutProfile.updateNode 1 (brProfile.graph.Adj (some 1)) = brProfile := by
  ext u w
  · rw [ReportProfile.updateNode_adj]
    simp only [brCutProfile, brProfile, brCutGraph, brGraph]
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

private theorem br_minIn_full0 (v : Fin 3) :
    minInCost brGraph (brCost 0) v = match v with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 4 | ⟨2, _⟩ => 1 := by
  have hreach : reachableNodes brGraph = Finset.univ := brProfile_connected.reachableNodes_eq_univ
  have hv : v = 0 ∨ v = 1 ∨ v = 2 := by fin_cases v <;> simp
  rcases hv with rfl | rfl | rfl
  · apply le_antisymm
    · exact minInCost_le (brCost 0) Reachable.refl (Or.inl ⟨rfl, rfl⟩)
    · have hadj := minInParent_adj (brCost 0) (by rw [hreach]; exact Finset.mem_univ 0)
      rw [minInCost_eq_cost_minInParent (brCost 0) (by rw [hreach]; exact Finset.mem_univ 0)]
      rcases hadj with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
      · rw [h1]; norm_num [brCost]
      · cases h2
      · cases h2
      · cases h2
  · apply le_antisymm
    · exact minInCost_le (brCost 0) Reachable.refl (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · have hadj := minInParent_adj (brCost 0) (by rw [hreach]; exact Finset.mem_univ 1)
      rw [minInCost_eq_cost_minInParent (brCost 0) (by rw [hreach]; exact Finset.mem_univ 1)]
      rcases hadj with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
      · cases h2
      · rw [h1]; norm_num [brCost]
      · cases h2
      · cases h2
  · apply le_antisymm
    · exact minInCost_le (brCost 0) (brProfile_connected.connected 1)
        (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    · have hadj := minInParent_adj (brCost 0) (by rw [hreach]; exact Finset.mem_univ 2)
      rw [minInCost_eq_cost_minInParent (brCost 0) (by rw [hreach]; exact Finset.mem_univ 2)]
      rcases hadj with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
      · cases h2
      · cases h2
      · rw [h1]; norm_num [brCost]
      · rw [h1]; norm_num [brCost]

private theorem br_minIn_full1 (v : Fin 3) :
    minInCost brGraph (brCost 1) v =
      match v with | ⟨0, _⟩ => 10 | ⟨1, _⟩ => 10 | ⟨2, _⟩ => 15 := by
  have hreach : reachableNodes brGraph = Finset.univ := brProfile_connected.reachableNodes_eq_univ
  have hv : v = 0 ∨ v = 1 ∨ v = 2 := by fin_cases v <;> simp
  rcases hv with rfl | rfl | rfl
  · apply le_antisymm
    · exact minInCost_le (brCost 1) Reachable.refl (Or.inl ⟨rfl, rfl⟩)
    · have hadj := minInParent_adj (brCost 1) (by rw [hreach]; exact Finset.mem_univ 0)
      rw [minInCost_eq_cost_minInParent (brCost 1) (by rw [hreach]; exact Finset.mem_univ 0)]
      rcases hadj with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
      · rw [h1]; norm_num [brCost]
      · cases h2
      · cases h2
      · cases h2
  · apply le_antisymm
    · exact minInCost_le (brCost 1) Reachable.refl (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · have hadj := minInParent_adj (brCost 1) (by rw [hreach]; exact Finset.mem_univ 1)
      rw [minInCost_eq_cost_minInParent (brCost 1) (by rw [hreach]; exact Finset.mem_univ 1)]
      rcases hadj with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
      · cases h2
      · rw [h1]; norm_num [brCost]
      · cases h2
      · cases h2
  · apply le_antisymm
    · exact minInCost_le (brCost 1) (brProfile_connected.connected 0)
        (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
    · have hadj := minInParent_adj (brCost 1) (by rw [hreach]; exact Finset.mem_univ 2)
      rw [minInCost_eq_cost_minInParent (brCost 1) (by rw [hreach]; exact Finset.mem_univ 2)]
      rcases hadj with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
      · cases h2
      · cases h2
      · rw [h1]; norm_num [brCost]
      · rw [h1]; norm_num [brCost]

private theorem br_minIn_cut0 (v : Fin 3) :
    minInCost brCutGraph (brCost 0) v =
      match v with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 4 | ⟨2, _⟩ => 8 := by
  have hreach : reachableNodes brCutGraph = Finset.univ :=
    brCutProfile_connected.reachableNodes_eq_univ
  have hv : v = 0 ∨ v = 1 ∨ v = 2 := by fin_cases v <;> simp
  rcases hv with rfl | rfl | rfl
  · apply le_antisymm
    · exact minInCost_le (brCost 0) Reachable.refl (Or.inl ⟨rfl, rfl⟩)
    · have hadj := minInParent_adj (brCost 0) (by rw [hreach]; exact Finset.mem_univ 0)
      rw [minInCost_eq_cost_minInParent (brCost 0) (by rw [hreach]; exact Finset.mem_univ 0)]
      rcases hadj with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
      · rw [h1]; norm_num [brCost]
      · cases h2
      · cases h2
  · apply le_antisymm
    · exact minInCost_le (brCost 0) Reachable.refl (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · have hadj := minInParent_adj (brCost 0) (by rw [hreach]; exact Finset.mem_univ 1)
      rw [minInCost_eq_cost_minInParent (brCost 0) (by rw [hreach]; exact Finset.mem_univ 1)]
      rcases hadj with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨_, h2⟩
      · cases h2
      · rw [h1]; norm_num [brCost]
      · cases h2
  · apply le_antisymm
    · exact minInCost_le (brCost 0) (brCutProfile_connected.connected 0)
        (Or.inr (Or.inr ⟨rfl, rfl⟩))
    · have hadj := minInParent_adj (brCost 0) (by rw [hreach]; exact Finset.mem_univ 2)
      rw [minInCost_eq_cost_minInParent (brCost 0) (by rw [hreach]; exact Finset.mem_univ 2)]
      rcases hadj with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
      · cases h2
      · cases h2
      · rw [h1]; norm_num [brCost]

private theorem br_minIn_cut1 (v : Fin 3) :
    minInCost brCutGraph (brCost 1) v =
      match v with | ⟨0, _⟩ => 10 | ⟨1, _⟩ => 10 | ⟨2, _⟩ => 15 := by
  have hreach : reachableNodes brCutGraph = Finset.univ :=
    brCutProfile_connected.reachableNodes_eq_univ
  have hv : v = 0 ∨ v = 1 ∨ v = 2 := by fin_cases v <;> simp
  rcases hv with rfl | rfl | rfl
  · apply le_antisymm
    · exact minInCost_le (brCost 1) Reachable.refl (Or.inl ⟨rfl, rfl⟩)
    · have hadj := minInParent_adj (brCost 1) (by rw [hreach]; exact Finset.mem_univ 0)
      rw [minInCost_eq_cost_minInParent (brCost 1) (by rw [hreach]; exact Finset.mem_univ 0)]
      rcases hadj with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
      · rw [h1]; norm_num [brCost]
      · cases h2
      · cases h2
  · apply le_antisymm
    · exact minInCost_le (brCost 1) Reachable.refl (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · have hadj := minInParent_adj (brCost 1) (by rw [hreach]; exact Finset.mem_univ 1)
      rw [minInCost_eq_cost_minInParent (brCost 1) (by rw [hreach]; exact Finset.mem_univ 1)]
      rcases hadj with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨_, h2⟩
      · cases h2
      · rw [h1]; norm_num [brCost]
      · cases h2
  · apply le_antisymm
    · exact minInCost_le (brCost 1) (brCutProfile_connected.connected 0)
        (Or.inr (Or.inr ⟨rfl, rfl⟩))
    · have hadj := minInParent_adj (brCost 1) (by rw [hreach]; exact Finset.mem_univ 2)
      rw [minInCost_eq_cost_minInParent (brCost 1) (by rw [hreach]; exact Finset.mem_univ 2)]
      rcases hadj with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
      · cases h2
      · cases h2
      · rw [h1]; norm_num [brCost]

private theorem brProfile_mstCost0 : contractorMstCost brProfile 0 = 7 := by
  rw [contractorMstCost_eq, mstCostOfGraph_eq_sum]
  rw [brProfile_connected.reachableNodes_eq_univ, Fin.sum_univ_three]
  simp only [brProfile, br_minIn_full0]
  norm_num

private theorem brProfile_mstCost1 : contractorMstCost brProfile 1 = 35 := by
  rw [contractorMstCost_eq, mstCostOfGraph_eq_sum]
  rw [brProfile_connected.reachableNodes_eq_univ, Fin.sum_univ_three]
  simp only [brProfile, br_minIn_full1]
  norm_num

private theorem brCutProfile_mstCost0 : contractorMstCost brCutProfile 0 = 14 := by
  rw [contractorMstCost_eq, mstCostOfGraph_eq_sum]
  rw [brCutProfile_connected.reachableNodes_eq_univ, Fin.sum_univ_three]
  simp only [brCutProfile, br_minIn_cut0]
  norm_num

private theorem brCutProfile_mstCost1 : contractorMstCost brCutProfile 1 = 35 := by
  rw [contractorMstCost_eq, mstCostOfGraph_eq_sum]
  rw [brCutProfile_connected.reachableNodes_eq_univ, Fin.sum_univ_three]
  simp only [brCutProfile, br_minIn_cut1]
  norm_num

end Counterexample

/-- Theorem (`main.tex:337-339`): The Bird rule based mechanism does not satisfy truthfulness.
Witnessed by the exact 3-node, 2-contractor DAG from `main.tex:353-357`, where node `C` (`1`)
reduces its cost share from `4 / 7 * 35 = 20` to `4 / 14 * 35 = 10` by cutting `(C, B)`. -/
theorem birdMechanism_not_truthful (hN : 2 ≤ Fintype.card (Fin 2)) :
    ¬ SatisfiesTruthfulness (V := Fin 3) (N := Fin 2) (birdMechanism hN) := by
  intro hT
  have hnode := hT.1 brProfile brCutProfile brProfile_connected
    brCutProfile_connected.toValidReportProfile brCutGraph_le
    (fun w => by
      simp only [brCutProfile, brProfile, brCutGraph, brGraph]
      constructor
      · rintro (h | h | ⟨h, _⟩)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · cases h
      · rintro (h | h | ⟨h, _⟩ | ⟨h, _⟩)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · cases h
        · cases h)
    brCost_pos 1
  rw [brCutProfile_update_eq] at hnode
  have hwFull : selectWinner hN brProfile = 0 := by
    refine selectWinner_eq_of_strict_min hN brProfile 0 fun j hj => ?_
    have hj1 : j = 1 := by omega
    subst hj1
    rw [brProfile_mstCost0, brProfile_mstCost1]
    norm_num
  have hsFull : selectSecond hN brProfile = 1 :=
    selectSecond_fin2_eq hN brProfile hwFull (by decide)
  have hwCut : selectWinner hN brCutProfile = 0 := by
    refine selectWinner_eq_of_strict_min hN brCutProfile 0 fun j hj => ?_
    have hj1 : j = 1 := by omega
    subst hj1
    rw [brCutProfile_mstCost0, brCutProfile_mstCost1]
    norm_num
  have hsCut : selectSecond hN brCutProfile = 1 :=
    selectSecond_fin2_eq hN brCutProfile hwCut (by decide)
  have hshareFull : (birdMechanism hN).share brProfile 1 = 20 := by
    unfold birdMechanism
    dsimp only
    have hi : (1 : Fin 3) ∈ reachableNodes brProfile.graph := by
      rw [brProfile_connected.reachableNodes_eq_univ]; exact Finset.mem_univ 1
    simp only [hi, ↓reduceIte, hwFull, hsFull, brProfile_mstCost0, brProfile_mstCost1]
    change (minInCost brGraph (brCost 0) 1 / 7) * 35 = 20
    rw [br_minIn_full0]
    norm_num
  have hshareCut : (birdMechanism hN).share brCutProfile 1 = 10 := by
    unfold birdMechanism
    dsimp only
    have hi : (1 : Fin 3) ∈ reachableNodes brCutProfile.graph := by
      rw [brCutProfile_connected.reachableNodes_eq_univ]; exact Finset.mem_univ 1
    simp only [hi, ↓reduceIte, hwCut, hsCut, brCutProfile_mstCost0, brCutProfile_mstCost1]
    change (minInCost brCutGraph (brCost 0) 1 / 14) * 35 = 10
    rw [br_minIn_cut0]
    norm_num
  rw [hshareFull, hshareCut] at hnode
  norm_num at hnode

end Papers.arxiv_2311_08903
