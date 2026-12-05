module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyang Xu, Hu Ding, "A Novel Skip
   Orthogonal List for Dynamic Optimal Transport Problem", arXiv:2310.18446 (v1),
   https://arxiv.org/abs/2310.18446, DOI: https://doi.org/10.1609/aaai.v38i18.30073. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_18446.CutAndLink
public import Papers.arxiv_2310_18446.Domination
public import Papers.arxiv_2310_18446.TopLevelBounds
public import PaperLib.Combinatorics.SimpleGraph.TreeSplitting
public import PaperLib.Optimization.Combinatorial.SpanningTree
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.EdgeSide

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fin.VecNotation

/-!
# Dynamic Optimal Transport, Pivot Basis Updates, and Simplex Iteration Correctness

Formalization of Section 4 and Appendix B.3 of `arXiv:2310.18446v1` under standard Lean axioms:
1. **Unique Tree Potential**: `treePotential` and `existsUnique_potential_of_isOrientationOf`.
2. **Pivot Update** (`body.tex:738-911`): `pivotBasisGraph`, `pivotBasisDigraph`, `updatedDual`,
   `adjustedCost_updatedDual_eq_rangeUpdateMatrix`, `satisfiesComplementarySlackness_pivot`, and
   `networkFlowCost_pivot_eq`.
3. **Dynamic OT & Insertion** (`body.tex:543-593`, `appendix.tex:349-382`):
`weightModify_balance_and_dualFeasible`,
   zero-weight insertion feasibility, basis orientation, complementary slackness, optimality,
   `insertLeafGraphIsoLinkTree`, and `insert_expected_complexity_linear`.
4. **Simplex Iteration**: optimality from
   `0 ≤ globalMinQuery L`, `spatialModify_feasible_and_dualRestore`, 4-piece `IsLazyConsistent`
   update, top-layer bounds, and `expected_simplexIteration_totalWork_lt`.
5. **Concrete `2 × 2` Witness**: `Fin 2 ⊕ Fin 2` pivot from `7 / 2` to `3 / 2`.

## Main declarations

- `Papers.arxiv_2310_18446.treePotential`,
  `Papers.arxiv_2310_18446.existsUnique_potential_of_isOrientationOf`
- `Papers.arxiv_2310_18446.updatedDual`, `Papers.arxiv_2310_18446.pivotBasisGraph`,
  `Papers.arxiv_2310_18446.pivotBasisDigraph`,
  `Papers.arxiv_2310_18446.satisfiesComplementarySlackness_pivot`,
  `Papers.arxiv_2310_18446.networkFlowCost_pivot_eq`
- `Papers.arxiv_2310_18446.weightModify_balance_and_dualFeasible`,
  `Papers.arxiv_2310_18446.insertZeroWeight_isOptimalNetworkFlow`,
  `Papers.arxiv_2310_18446.insertZeroWeightDemand_isOptimalOTPlan`,
  `Papers.arxiv_2310_18446.insertLeafGraphIsoLinkTree`,
  `Papers.arxiv_2310_18446.insert_expected_complexity_linear`
- `Papers.arxiv_2310_18446.spatialModify_feasible_and_dualRestore`,
  `Papers.arxiv_2310_18446.isOptimalNetworkFlow_of_globalMinQuery_nonneg`,
  `Papers.arxiv_2310_18446.isLazyConsistent_postPivoting_pieces`,
  `Papers.arxiv_2310_18446.expected_simplexIteration_totalWork_lt`
- `Papers.arxiv_2310_18446.isOptimalOTPlan_otWitnessOptPlan`

## Source correspondence

- `body.tex`,
  `appendix.tex`.

## Formalization Notes

None in this module (see `README.md#formalization-notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2310_18446

open Finset Function MeasureTheory ProbabilityTheory SimpleGraph
open scoped BigOperators

/-! ### 1. Unique Potential on an Oriented Tree Basis -/

section TreePotential

variable {V : Type*}

private def walkPotentialDelta {T : SimpleGraph V} (B : Digraph V) [DecidableRel B.Adj]
    (C : V → V → ℝ) : ∀ {u v : V}, T.Walk u v → ℝ
  | _, _, .nil => 0
  | u, _, .cons (v := w) _ q => (if B.Adj u w then -C u w else C w u) + walkPotentialDelta B C q

private lemma walkPotentialDelta_concat {T : SimpleGraph V} (B : Digraph V) [DecidableRel B.Adj]
    (C : V → V → ℝ) {u v w : V} (p : T.Walk u v) (h : T.Adj v w) :
    walkPotentialDelta B C (p.concat h) =
      walkPotentialDelta B C p + (if B.Adj v w then -C v w else C w v) := by
  induction p with
  | nil => rw [Walk.concat_nil]; simp [walkPotentialDelta]
  | cons _ q ih =>
      change _ + walkPotentialDelta B C (q.concat h) = (_ + walkPotentialDelta B C q) + _
      rw [ih, add_assoc]

/-- Canonical dual potential `π : V → ℝ` on `(T, B)` fixing `π r = π₀`. -/
def treePotential {T : SimpleGraph V} (hT : T.IsTree) (B : Digraph V) (C : V → V → ℝ)
    (r : V) (π₀ : ℝ) (v : V) : ℝ := by
  classical exact π₀ + walkPotentialDelta B C (hT.uniquePath r v)

private lemma treePotential_def {T : SimpleGraph V} (hT : T.IsTree) (B : Digraph V) (C : V → V → ℝ)
    (r : V) (π₀ : ℝ) (v : V) :
    treePotential hT B C r π₀ v = by
      classical exact π₀ + walkPotentialDelta B C (hT.uniquePath r v) := by rfl

/-- At the root vertex `r`, `treePotential` equals `π₀`. -/
@[simp] theorem treePotential_root {T : SimpleGraph V} (hT : T.IsTree) (B : Digraph V)
    (C : V → V → ℝ) (r : V) (π₀ : ℝ) : treePotential hT B C r π₀ r = π₀ := by
  classical rw [treePotential_def, IsTree.uniquePath_self]; exact add_zero π₀

private lemma eq_of_satisfiesComplementarySlackness_walk {T : SimpleGraph V} {B : Digraph V}
    (hB : B.IsOrientationOf T) {C : V → V → ℝ} {π₁ π₂ : V → ℝ}
    (h₁ : SatisfiesComplementarySlackness B C π₁) (h₂ : SatisfiesComplementarySlackness B C π₂)
    {u v : V} (p : T.Walk u v) (hu : π₁ u = π₂ u) : π₁ v = π₂ v := by
  rw [satisfiesComplementarySlackness_iff] at h₁ h₂
  induction p with
  | nil => exact hu
  | cons hab _ ih =>
      refine ih ?_; rcases hB.adj_or_adj_of_adj hab with hd | hd <;>
        [have a1 := h₁ hd; have a1 := h₁ hd] <;> [have a2 := h₂ hd; have a2 := h₂ hd] <;> linarith

/-- `treePotential` satisfies complementary slackness on every arc of an oriented tree basis. -/
theorem satisfiesComplementarySlackness_treePotential {T : SimpleGraph V} (hT : T.IsTree)
    {B : Digraph V} (hB : B.IsOrientationOf T) (C : V → V → ℝ) (r : V) (π₀ : ℝ) :
    SatisfiesComplementarySlackness B C (treePotential hT B C r π₀) := by
  classical
  rw [satisfiesComplementarySlackness_iff]; intro u v hBuv
  have hTuv : T.Adj u v := hB.adj_of_adj hBuv
  rw [treePotential_def, treePotential_def]
  change (π₀ + walkPotentialDelta B C (hT.uniquePath r u)) -
    (π₀ + walkPotentialDelta B C (hT.uniquePath r v)) = C u v
  by_cases hv : v ∈ (hT.uniquePath r u).support
  · have hvu : hT.uniquePath v u = hTuv.symm.toWalk :=
      (hT.uniquePath_eq_of_isPath (Walk.IsPath.of_adj hTuv.symm)).symm
    rw [show hT.uniquePath r u = (hT.uniquePath r v).concat hTuv.symm from by
        rw [← hT.uniquePath_append_of_mem_support hv, hvu, Walk.concat_eq_append],
      walkPotentialDelta_concat,
      ite_eq_right_iff.mpr fun h ↦ absurd h (hB.isOriented.not_adj_symm hBuv)]; ring
  · rw [show hT.uniquePath r v = (hT.uniquePath r u).concat hTuv from
        (hT.uniquePath_eq_of_isPath ((hT.uniquePath_isPath r u).concat hv hTuv)).symm,
      walkPotentialDelta_concat, ite_eq_left_iff.mpr fun h ↦ absurd hBuv h]; ring

/-- Existence and uniqueness of a dual potential `π` fixing `π r = π₀` and satisfying
complementary slackness along an oriented spanning tree `B`. -/
theorem existsUnique_potential_of_isOrientationOf {T : SimpleGraph V} (hT : T.IsTree)
    {B : Digraph V} (hB : B.IsOrientationOf T) (C : V → V → ℝ) (r : V) (π₀ : ℝ) :
    ∃! π : V → ℝ, π r = π₀ ∧ SatisfiesComplementarySlackness B C π := by
  refine ⟨treePotential hT B C r π₀,
    ⟨treePotential_root hT B C r π₀, satisfiesComplementarySlackness_treePotential hT hB C r π₀⟩,
    fun π ⟨hroot, hcs⟩ ↦ funext fun v ↦ ?_⟩
  obtain ⟨p⟩ := hT.connected r v
  exact eq_of_satisfiesComplementarySlackness_walk hB hcs
    (satisfiesComplementarySlackness_treePotential hT hB C r π₀) p
    (hroot.trans (treePotential_root hT B C r π₀).symm)

end TreePotential

/-! ### 2. Post-Pivoting Basis Exchange and Dual Potential Update -/

section PivotUpdate

variable {V : Type*}

/-- Post-pivoting dual update: adds `t` to `π u` on `V₁`. -/
def updatedDual (V₁ : Set V) [DecidablePred (· ∈ V₁)] (t : ℝ) (π : V → ℝ) (u : V) : ℝ :=
  π u + if u ∈ V₁ then t else 0

/-- Definitional equation for `updatedDual`. -/
lemma updatedDual_def (V₁ : Set V) [DecidablePred (· ∈ V₁)] (t : ℝ) (π : V → ℝ) (u : V) :
    updatedDual V₁ t π u = π u + if u ∈ V₁ then t else 0 := by rfl

@[simp] theorem updatedDual_apply_mem (V₁ : Set V) [DecidablePred (· ∈ V₁)] (t : ℝ) (π : V → ℝ)
    {u : V} (hu : u ∈ V₁) : updatedDual V₁ t π u = π u + t := by
  rw [updatedDual_def, ite_eq_left_iff.mpr fun h ↦ absurd hu h]

@[simp] theorem updatedDual_apply_notMem (V₁ : Set V) [DecidablePred (· ∈ V₁)] (t : ℝ) (π : V → ℝ)
    {u : V} (hu : u ∉ V₁) : updatedDual V₁ t π u = π u := by
  rw [updatedDual_def, ite_eq_right_iff.mpr fun h ↦ absurd h hu, add_zero]

/-- Adjusted cost matrix after `updatedDual` equals `rangeUpdateMatrix V₁ t (adjustedCost C π)`. -/
theorem adjustedCost_updatedDual_eq_rangeUpdateMatrix (V₁ : Set V) [DecidablePred (· ∈ V₁)]
    (t : ℝ) (C : V → V → ℝ) (π : V → ℝ) :
    adjustedCost C (updatedDual V₁ t π) = rangeUpdateMatrix V₁ t (adjustedCost C π) := by
  funext u v; rw [adjustedCost_apply, rangeUpdateMatrix_def, adjustedCost_apply]
  by_cases hu : u ∈ V₁ <;> by_cases hv : v ∈ V₁ <;> simp [hu, hv] <;> ring

/-- Four-piece adjusted cost transformation across `(V₁, V₂)` from cutting `s(i_out, j_out)`. -/
theorem postPivoting_four_pieces_eq [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {i_out j_out : V} (hout : T.Adj i_out j_out) (t : ℝ) (C : V → V → ℝ) (π : V → ℝ)
    {V₁ : Set V} [DecidablePred (· ∈ V₁)] (hV₁ : V₁ = (T.edgeSide i_out j_out : Set V)) :
    let V₂ : Set V := (T.edgeSide j_out i_out : Set V)
    (∀ u ∈ V₁, ∀ v ∈ V₁, adjustedCost C (updatedDual V₁ t π) u v = adjustedCost C π u v) ∧
    (∀ u ∈ V₁, ∀ v ∈ V₂, adjustedCost C (updatedDual V₁ t π) u v = adjustedCost C π u v - t) ∧
    (∀ u ∈ V₂, ∀ v ∈ V₁, adjustedCost C (updatedDual V₁ t π) u v = adjustedCost C π u v + t) ∧
    (∀ u ∈ V₂, ∀ v ∈ V₂, adjustedCost C (updatedDual V₁ t π) u v = adjustedCost C π u v) := by
  intro V₂
  have hnot : ∀ v ∈ V₂, v ∉ V₁ := fun v hv hv₁ ↦ by
    rw [hV₁] at hv₁
    exact Finset.disjoint_left.mp (hT.isBridge_of_adj hout).disjoint_edgeSide hv₁ hv
  rw [adjustedCost_updatedDual_eq_rangeUpdateMatrix]
  exact ⟨fun _ hu _ hv ↦ rangeUpdateMatrix_mem_mem t _ hu hv,
    fun _ hu _ hv ↦ rangeUpdateMatrix_mem_notMem t _ hu (hnot _ hv),
    fun _ hu _ hv ↦ rangeUpdateMatrix_notMem_mem t _ (hnot _ hu) hv,
    fun _ hu _ hv ↦ rangeUpdateMatrix_notMem_notMem t _ (hnot _ hu) (hnot _ hv)⟩

/-- Updating `π` with `t = adjustedCost C π i_in j_in` zeroes `(i_in, j_in)`'s adjusted cost. -/
theorem adjustedCost_updatedDual_entering (V₁ : Set V) [DecidablePred (· ∈ V₁)]
    (C : V → V → ℝ) (π : V → ℝ) {i_in j_in : V} (hi : i_in ∈ V₁) (hj : j_in ∉ V₁) :
    adjustedCost C (updatedDual V₁ (adjustedCost C π i_in j_in) π) i_in j_in = 0 := by
  rw [adjustedCost_updatedDual_eq_rangeUpdateMatrix, rangeUpdateMatrix_mem_notMem _ _ hi hj,
    sub_self]

/-- Undirected spanning tree obtained by replacing edge `s(i_out, j_out)` with `s(i_in, j_in)`. -/
def pivotBasisGraph (T : SimpleGraph V) (i_out j_out i_in j_in : V) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet (insert s(i_in, j_in) (T.edgeSet \ {s(i_out, j_out)}))

/-- Definitional equation for `pivotBasisGraph`. -/
lemma pivotBasisGraph_def (T : SimpleGraph V) (i_out j_out i_in j_in : V) :
    pivotBasisGraph T i_out j_out i_in j_in =
      SimpleGraph.fromEdgeSet (insert s(i_in, j_in) (T.edgeSet \ {s(i_out, j_out)})) := by rfl

/-- Replacing leaving tree edge `s(i_out, j_out)` by cut-crossing `s(i_in, j_in)` preserves
`IsTree`. -/
theorem isTree_pivotBasisGraph [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {i_out j_out i_in j_in : V} (hout : T.Adj i_out j_out)
    (hi : i_in ∈ T.edgeSide i_out j_out) (hj : j_in ∉ T.edgeSide i_out j_out) :
    (pivotBasisGraph T i_out j_out i_in j_in).IsTree := by
  rw [pivotBasisGraph_def]
  by_cases hsame : s(i_in, j_in) = s(i_out, j_out)
  · rw [hsame, Set.insert_sdiff_singleton, Set.insert_eq_of_mem (T.mem_edgeSet.mpr hout),
      SimpleGraph.fromEdgeSet_edgeSet]; exact hT
  · have hdj : Disjoint T.edgeSet Sym2.diagSet :=
      Set.disjoint_left.mpr fun _ he ↦ T.not_isDiag_of_mem_edgeSet he
    have hT' : (SimpleGraph.fromEdgeSet T.edgeSet).IsTree := by
      simpa only [SimpleGraph.fromEdgeSet_edgeSet] using hT
    have heT : s(i_in, j_in) ∉ T.edgeSet := fun hadj ↦
      hj ((SimpleGraph.Adj.mem_edgeSide_iff (T.mem_edgeSet.mp hadj) hsame).mp hi)
    have hsub : ∀ e ∈ (hT.uniquePath i_in j_in).edges,
        e ∈ (SimpleGraph.fromEdgeSet T.edgeSet).edgeSet := fun e he ↦ by
      rw [edgeSet_fromEdgeSet, hdj.sdiff_eq_left]; exact Walk.edges_subset_edgeSet _ he
    have hmem : s(i_out, j_out) ∈
        ((hT.uniquePath i_in j_in).transfer (SimpleGraph.fromEdgeSet T.edgeSet) hsub).edges := by
      rw [Walk.edges_transfer]
      exact (hT.mem_edges_iff_crosses_edgeSide hout (hT.uniquePath_isPath i_in j_in)).mpr
        (Sym2.crosses_mk_iff.mpr (Or.inl ⟨hi, hj⟩))
    exact hT'.fromEdgeSet_insert_sdiff_singleton hdj (fun (h : i_in = j_in) ↦ hj (h ▸ hi)) heT
      ((hT.uniquePath_isPath i_in j_in).transfer hsub) hmem

/-- Oriented digraph basis replacing the arc over `s(i_out, j_out)` with `(i_in, j_in)`. -/
def pivotBasisDigraph (B : Digraph V) (i_out j_out i_in j_in : V) : Digraph V where
  Adj u v := (B.Adj u v ∧ s(u, v) ≠ s(i_out, j_out)) ∨ (u = i_in ∧ v = j_in)

/-- Definitional equation for `pivotBasisDigraph`. -/
lemma pivotBasisDigraph_def (B : Digraph V) (i_out j_out i_in j_in : V) :
    pivotBasisDigraph B i_out j_out i_in j_in =
      ⟨fun u v ↦ (B.Adj u v ∧ s(u, v) ≠ s(i_out, j_out)) ∨ (u = i_in ∧ v = j_in)⟩ := by rfl

@[simp, grind =] theorem pivotBasisDigraph_adj (B : Digraph V) (i_out j_out i_in j_in u v : V) :
    (pivotBasisDigraph B i_out j_out i_in j_in).Adj u v ↔
      (B.Adj u v ∧ s(u, v) ≠ s(i_out, j_out)) ∨ (u = i_in ∧ v = j_in) := by
  rw [pivotBasisDigraph_def]

/-- `pivotBasisDigraph` is an orientation of `pivotBasisGraph`. -/
theorem isOrientationOf_pivotBasisDigraph [Fintype V] {T : SimpleGraph V} {B : Digraph V}
    (hB : B.IsOrientationOf T) {i_out j_out i_in j_in : V}
    (hi : i_in ∈ T.edgeSide i_out j_out) (hj : j_in ∉ T.edgeSide i_out j_out) :
    (pivotBasisDigraph B i_out j_out i_in j_in).IsOrientationOf
      (pivotBasisGraph T i_out j_out i_in j_in) := by
  have hij_ne : i_in ≠ j_in := fun (h : i_in = j_in) ↦ hj (h ▸ hi)
  rw [Digraph.isOrientationOf_iff, Digraph.isOriented_iff]; refine ⟨fun u v huv hvu ↦ ?_, ?_⟩
  · rw [pivotBasisDigraph_adj] at huv hvu
    rcases huv with ⟨hBuv, hne⟩ | ⟨rfl, rfl⟩
    · rcases hvu with ⟨hBvu, _⟩ | ⟨rfl, rfl⟩
      · exact hB.isOriented.not_adj_symm hBuv hBvu
      · rw [Sym2.eq_swap] at hne
        exact hj ((SimpleGraph.Adj.mem_edgeSide_iff (hB.adj_of_adj hBuv).symm hne).mp hi)
    · rcases hvu with ⟨hBji, hne⟩ | ⟨h1, _⟩
      · rw [Sym2.eq_swap] at hne
        exact hj ((SimpleGraph.Adj.mem_edgeSide_iff (hB.adj_of_adj hBji).symm hne).mp hi)
      · exact hij_ne h1.symm
  · ext u v
    simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, pivotBasisDigraph_adj,
      pivotBasisGraph_def, SimpleGraph.fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_sdiff,
      SimpleGraph.mem_edgeSet, Set.mem_singleton_iff]
    rw [and_comm (b := u ≠ v)]; refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
    · rintro ((⟨hBuv, hne⟩ | ⟨rfl, rfl⟩) | (⟨hBvu, hne⟩ | ⟨rfl, rfl⟩))
      · exact Or.inr ⟨hB.adj_of_adj hBuv, hne⟩
      · exact Or.inl rfl
      · rw [Sym2.eq_swap] at hne; exact Or.inr ⟨(hB.adj_of_adj hBvu).symm, hne⟩
      · exact Or.inl Sym2.eq_swap
    · rintro (heq | ⟨hTuv, hne⟩)
      · rcases Sym2.eq_iff.mp heq with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;>
          [exact Or.inl (Or.inr ⟨hu, hv⟩); exact Or.inr (Or.inr ⟨hv, hu⟩)]
      · rcases hB.adj_or_adj_of_adj hTuv with hBuv | hBvu
        · exact Or.inl (Or.inl ⟨hBuv, hne⟩)
        · rw [Sym2.eq_swap] at hne; exact Or.inr (Or.inl ⟨hBvu, hne⟩)

/-- **Pivot Complementary Slackness Preservation**. -/
theorem satisfiesComplementarySlackness_pivot [Fintype V] {T : SimpleGraph V} {B : Digraph V}
    (hB : B.IsOrientationOf T) {C : V → V → ℝ} {π : V → ℝ}
    (hcs : SatisfiesComplementarySlackness B C π) {i_out j_out i_in j_in : V}
    (hi : i_in ∈ T.edgeSide i_out j_out) (hj : j_in ∉ T.edgeSide i_out j_out)
    {V₁ : Set V} [DecidablePred (· ∈ V₁)] (hV₁ : V₁ = (T.edgeSide i_out j_out : Set V)) :
    SatisfiesComplementarySlackness (pivotBasisDigraph B i_out j_out i_in j_in) C
      (updatedDual V₁ (adjustedCost C π i_in j_in) π) := by
  rw [satisfiesComplementarySlackness_iff_adjustedCost_eq_zero]; intro u v huv
  rw [adjustedCost_updatedDual_eq_rangeUpdateMatrix]; rw [pivotBasisDigraph_adj] at huv
  rcases huv with ⟨hBuv, hne⟩ | ⟨rfl, rfl⟩
  · have heqv : u ∈ V₁ ↔ v ∈ V₁ := by
      rw [hV₁]; exact SimpleGraph.Adj.mem_edgeSide_iff (hB.adj_of_adj hBuv) hne
    have hzero := satisfiesComplementarySlackness_iff_adjustedCost_eq_zero.mp hcs hBuv
    by_cases hu : u ∈ V₁
    · rw [rangeUpdateMatrix_mem_mem _ _ hu (heqv.mp hu), hzero]
    · rw [rangeUpdateMatrix_notMem_notMem _ _ hu (fun hv ↦ hu (heqv.mpr hv)), hzero]
  · rw [rangeUpdateMatrix_mem_notMem _ _ (by rw [hV₁]; exact hi) (by rw [hV₁]; exact hj),
      sub_self]

/-- Primal-dual equality for a feasible flow supported on a basis satisfying complementary
slackness. -/
theorem networkFlowCost_eq_sum_dual_of_complementarySlackness [Fintype V] {w : V → ℝ}
    {C : V → V → ℝ} {X : V → V → ℝ} {B : Digraph V} {π : V → ℝ}
    (hX : IsFeasibleNetworkFlow w X) (hsupp : ∀ u v : V, ¬ B.Adj u v → X u v = 0)
    (hcs : SatisfiesComplementarySlackness B C π) : networkFlowCost C X = ∑ u : V, π u * w u := by
  have hid := networkFlowCost_sub_dual_eq_sum_adjustedCost hX C π
  have hsum0 : ∑ u : V, ∑ v : V, adjustedCost C π u v * X u v = 0 :=
    Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ by
      by_cases hB : B.Adj u v
      · rw [satisfiesComplementarySlackness_iff_adjustedCost_eq_zero.mp hcs hB, zero_mul]
      · rw [hsupp u v hB, mul_zero]
  linarith

/-- Dual objective change under `updatedDual V₁ t π`. -/
theorem sum_updatedDual_mul_eq [Fintype V] (V₁ : Set V) [DecidablePred (· ∈ V₁)] (t : ℝ)
    (π w : V → ℝ) :
    ∑ u : V, updatedDual V₁ t π u * w u =
      (∑ u : V, π u * w u) + t * ∑ u : V, (if u ∈ V₁ then w u else 0) := by
  have hterm : ∀ u : V, updatedDual V₁ t π u * w u =
      π u * w u + t * (if u ∈ V₁ then w u else 0) := fun u ↦ by
    by_cases hu : u ∈ V₁
    · rw [updatedDual_apply_mem V₁ t π hu, ite_eq_left_iff.mpr fun h ↦ absurd hu h]; ring
    · rw [updatedDual_apply_notMem V₁ t π hu, ite_eq_right_iff.mpr fun h ↦ absurd h hu]; ring
  simp only [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Cut flow conservation across `T.edgeSide i_out j_out`. -/
theorem sum_mem_edgeSide_eq_cut_netFlow [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {B : Digraph V} (hB : B.IsOrientationOf T) {w : V → ℝ} {X : V → V → ℝ}
    (hX : IsFeasibleNetworkFlow w X) (hsupp : ∀ u v : V, ¬ B.Adj u v → X u v = 0)
    {i_out j_out : V} (hout : T.Adj i_out j_out) :
    ∑ u ∈ T.edgeSide i_out j_out, w u = X i_out j_out - X j_out i_out := by
  classical
  let S : Finset V := T.edgeSide i_out j_out
  have hiS : i_out ∈ S := T.self_mem_edgeSide i_out j_out
  have hjS : j_out ∉ S := (hT.isBridge_of_adj hout).notMem_edgeSide
  have hne_side : ∀ {u v : V}, u ∈ S → v ∈ Sᶜ → T.Adj u v → u = i_out ∧ v = j_out := by
    intro u v hu hv hTuv; by_contra hne
    have he : s(u, v) ≠ s(i_out, j_out) := fun h ↦ by
      rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hne ⟨rfl, rfl⟩
      · exact (Finset.mem_compl.mp hv) hiS
    exact (Finset.mem_compl.mp hv) ((SimpleGraph.Adj.mem_edgeSide_iff hTuv he).mp hu)
  have hcut : ∀ u ∈ S, ∀ v ∈ Sᶜ, u ≠ i_out ∨ v ≠ j_out → X u v = 0 ∧ X v u = 0 := by
    intro u hu v hv hne; refine ⟨?_, ?_⟩ <;> by_contra hnz <;>
      [have hT := hB.adj_of_adj (by by_contra hn; exact hnz (hsupp u v hn));
       have hT := (hB.adj_of_adj (by by_contra hn; exact hnz (hsupp v u hn))).symm] <;>
      exact hne.elim (fun h ↦ h (hne_side hu hv hT).1) (fun h ↦ h (hne_side hu hv hT).2)
  have hsingle : ∀ g : V → V → ℝ,
      (∀ u ∈ S, ∀ v ∈ Sᶜ, u ≠ i_out ∨ v ≠ j_out → g u v = 0) →
      ∑ u ∈ S, ∑ v ∈ Sᶜ, g u v = g i_out j_out := fun g hg ↦ by
    rw [Finset.sum_eq_single i_out (fun u hu hui ↦ Finset.sum_eq_zero fun v hv ↦
        hg u hu v hv (Or.inl hui)) (fun h ↦ absurd hiS h)]
    exact Finset.sum_eq_single j_out (fun v hv hvj ↦ hg i_out hiS v hv (Or.inr hvj))
      (fun h ↦ absurd (Finset.mem_compl.mpr hjS) h)
  calc ∑ u ∈ S, w u = (∑ u ∈ S, ∑ v : V, X u v) - ∑ u ∈ S, ∑ v : V, X v u := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun u _ ↦ by
          rw [← (isFeasibleNetworkFlow_iff.mp hX).2 u, netOutflow_apply]
    _ = (∑ u ∈ S, ∑ v ∈ Sᶜ, X u v) - ∑ u ∈ S, ∑ v ∈ Sᶜ, X v u := by
        simp only [← Finset.sum_add_sum_compl S, Finset.sum_add_distrib]
        rw [Finset.sum_comm (f := fun u v ↦ X v u)]; ring
    _ = X i_out j_out - X j_out i_out := by
        rw [hsingle X (fun u hu v hv h ↦ (hcut u hu v hv h).1),
          hsingle (fun u v ↦ X v u) (fun u hu v hv h ↦ (hcut u hu v hv h).2)]

/-- Exact primal cost change along a simplex pivot. -/
theorem networkFlowCost_pivot_eq [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) {B : Digraph V}
    (hB : B.IsOrientationOf T) {w : V → ℝ} {C : V → V → ℝ} {X X' : V → V → ℝ} {π : V → ℝ}
    (hX : IsFeasibleNetworkFlow w X) (hsupp : ∀ u v : V, ¬ B.Adj u v → X u v = 0)
    (hcs : SatisfiesComplementarySlackness B C π) {i_out j_out i_in j_in : V}
    (hout_B : B.Adj i_out j_out) (hi : i_in ∈ T.edgeSide i_out j_out)
    (hj : j_in ∉ T.edgeSide i_out j_out) (hX' : IsFeasibleNetworkFlow w X')
    (hsupp' : ∀ u v : V, ¬ (pivotBasisDigraph B i_out j_out i_in j_in).Adj u v → X' u v = 0) :
    networkFlowCost C X' - networkFlowCost C X =
      adjustedCost C π i_in j_in * X i_out j_out := by
  classical
  let V₁ : Set V := (T.edgeSide i_out j_out : Set V)
  have hsum_ite : (∑ u : V, if u ∈ V₁ then w u else 0) =
      ∑ u ∈ T.edgeSide i_out j_out, w u := by
    rw [← Finset.sum_filter]; exact Finset.sum_congr (by ext u; simp [V₁]) fun _ _ ↦ rfl
  rw [networkFlowCost_eq_sum_dual_of_complementarySlackness hX' hsupp'
      (satisfiesComplementarySlackness_pivot hB hcs hi hj (V₁ := V₁) rfl),
    networkFlowCost_eq_sum_dual_of_complementarySlackness hX hsupp hcs,
    sum_updatedDual_mul_eq, hsum_ite,
    sum_mem_edgeSide_eq_cut_netFlow hT hB hX hsupp (hB.adj_of_adj hout_B),
    hsupp j_out i_out (hB.isOriented.not_adj_symm hout_B), sub_zero]
  ring

end PivotUpdate

/-! ### 3. Dynamic OT Operations & Zero-Weight Insertion -/

section DynamicOTOperations

variable {V : Type*}

/-- Weight transfer: shifts `δ` from `u₀` to `v₀`. -/
def modifyWeight [DecidableEq V] (w : V → ℝ) (u₀ v₀ : V) (δ : ℝ) (u : V) : ℝ :=
  w u - (if u = u₀ then δ else 0) + (if u = v₀ then δ else 0)

/-- Definitional equation for `modifyWeight`. -/
lemma modifyWeight_def [DecidableEq V] (w : V → ℝ) (u₀ v₀ : V) (δ : ℝ) (u : V) :
    modifyWeight w u₀ v₀ δ u =
      w u - (if u = u₀ then δ else 0) + (if u = v₀ then δ else 0) := by rfl

/-- Weight modification preserves total node balance `∑ u, w u = 0`. -/
theorem sum_modifyWeight_eq_zero [Fintype V] [DecidableEq V] {w : V → ℝ}
    (hw : ∑ u : V, w u = 0) (u₀ v₀ : V) (δ : ℝ) : ∑ u : V, modifyWeight w u₀ v₀ δ u = 0 := by
  simp only [modifyWeight_def, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sub_add_cancel, hw]

/-- Weight modification (`\label{sec:dynamicmodel}`, `body.tex:548-550, 575-582`): modifying `w`
via `modifyWeight w u₀ v₀ δ` preserves zero total weight and dual feasibility under `(C, π)` so any
feasible `X'` supported on `B` is optimal; in particular, if `δ ≥ 0` and `(v₀, u₀)` is in `B`,
augmenting `X` along `(v₀, u₀)` by `δ` gives an optimal flow. -/
theorem weightModify_balance_and_dualFeasible [Fintype V] [DecidableEq V] {w : V → ℝ}
    {C : V → V → ℝ} {X : V → V → ℝ} {B : Digraph V} {π : V → ℝ}
    (hX : IsFeasibleNetworkFlow w X) (hsupp : ∀ u v : V, ¬ B.Adj u v → X u v = 0)
    (hcs : SatisfiesComplementarySlackness B C π) (hnn : ∀ u v : V, 0 ≤ adjustedCost C π u v)
    (u₀ v₀ : V) (δ : ℝ) :
    (∑ u : V, modifyWeight w u₀ v₀ δ u = 0) ∧
    (∀ X' : V → V → ℝ, IsFeasibleNetworkFlow (modifyWeight w u₀ v₀ δ) X' →
      (∀ u v : V, ¬ B.Adj u v → X' u v = 0) →
      IsOptimalNetworkFlow (modifyWeight w u₀ v₀ δ) C X') ∧
    (0 ≤ δ → B.Adj v₀ u₀ → IsOptimalNetworkFlow (modifyWeight w u₀ v₀ δ) C
      fun u v ↦ X u v + if u = v₀ ∧ v = u₀ then δ else 0) := by
  have hbal : ∑ u : V, modifyWeight w u₀ v₀ δ u = 0 :=
    sum_modifyWeight_eq_zero (sum_eq_zero_of_isFeasibleNetworkFlow hX) u₀ v₀ δ
  have hopt_of : ∀ X' : V → V → ℝ, IsFeasibleNetworkFlow (modifyWeight w u₀ v₀ δ) X' →
      (∀ u v : V, ¬ B.Adj u v → X' u v = 0) →
      IsOptimalNetworkFlow (modifyWeight w u₀ v₀ δ) C X' :=
    fun X' hX' hsupp' ↦ isOptimalNetworkFlow_of_adjustedCost_nonneg hX' hsupp' hcs hnn
  refine ⟨hbal, hopt_of, fun hδ hBvu ↦ hopt_of _ ?_ ?_⟩
  · rw [isFeasibleNetworkFlow_iff] at hX ⊢
    refine ⟨fun u v ↦ add_nonneg (hX.1 u v) (by split_ifs <;> [exact hδ; exact le_rfl]), fun u ↦ ?_⟩
    rw [netOutflow_apply]
    have hrow : ∑ v : V, (if u = v₀ ∧ v = u₀ then δ else 0) = if u = v₀ then δ else 0 := by
      by_cases hu : u = v₀
      · subst hu; simp
      · simp [hu]
    have hcol : ∑ v : V, (if v = v₀ ∧ u = u₀ then δ else 0) = if u = u₀ then δ else 0 := by
      by_cases hu : u = u₀
      · subst hu; simp
      · simp [hu]
    simp only [Finset.sum_add_distrib, hrow, hcol]
    have hXu := (netOutflow_apply X u).symm.trans (hX.2 u)
    rw [modifyWeight_def]; linarith
  · intro u v hna
    have hne : ¬ (u = v₀ ∧ v = u₀) := fun ⟨h1, h2⟩ ↦ hna (h1 ▸ h2 ▸ hBvu)
    rw [hsupp u v hna, ite_eq_right_iff.mpr fun h ↦ absurd h hne, add_zero]

/-- Zero-weight vertex insertion on `Option V`, assigning weight `0` to `none`. -/
def insertZeroWeight (w : V → ℝ) (o : Option V) : ℝ := Option.elim o 0 w

/-- Definitional equation for `insertZeroWeight`. -/
lemma insertZeroWeight_def (w : V → ℝ) (o : Option V) :
    insertZeroWeight w o = Option.elim o 0 w := by rfl

@[simp, grind =] theorem insertZeroWeight_none (w : V → ℝ) : insertZeroWeight w none = 0 := by rfl

@[simp, grind =] theorem insertZeroWeight_some (w : V → ℝ) (v : V) :
    insertZeroWeight w (some v) = w v := by rfl

/-- Zero-weight insertion on `Option V` preserves `∑ v, w v = 0`. -/
theorem sum_insertZeroWeight_eq_zero [Fintype V] {w : V → ℝ} (hw : ∑ v : V, w v = 0) :
    ∑ o : Option V, insertZeroWeight w o = 0 := by
  rw [Fintype.sum_option, insertZeroWeight_none, zero_add]; simpa [insertZeroWeight_some] using hw

/-- Deleting a zero-weight vertex `v₀` preserves `∑ v, w v = 0` on `{v : V // v ≠ v₀}`. -/
theorem sum_deleteZeroWeight_eq_zero [Fintype V] [DecidableEq V] {w : V → ℝ}
    (hw : ∑ v : V, w v = 0) {v₀ : V} (hv₀ : w v₀ = 0) : ∑ v : {v : V // v ≠ v₀}, w v.1 = 0 := by
  have hsum := Fintype.sum_subtype_add_sum_subtype (fun v ↦ v ≠ v₀) w
  have hsub : ∑ v : {v : V // ¬ v ≠ v₀}, w v.1 = w v₀ :=
    Fintype.sum_eq_single (⟨v₀, by simp⟩ : {v : V // ¬ v ≠ v₀}) fun v hv ↦
      absurd (not_not.mp v.2) fun h ↦ hv (Subtype.ext h)
  rw [hsub, hv₀, add_zero, hw] at hsum; exact hsum

/-- Zero-extended flow on `Option V × Option V` after inserting a zero-weight node `none`. -/
def insertZeroWeightFlow (X : V → V → ℝ) : Option V → Option V → ℝ
  | some u, some v => X u v | _, _ => 0

/-- Definitional equation for `insertZeroWeightFlow`. -/
lemma insertZeroWeightFlow_def (X : V → V → ℝ) (x y : Option V) :
    insertZeroWeightFlow X x y = match x, y with | some u, some v => X u v | _, _ => 0 := by rfl

@[simp, grind =] theorem insertZeroWeightFlow_some_some (X : V → V → ℝ) (u v : V) :
    insertZeroWeightFlow X (some u) (some v) = X u v := by rfl

@[simp, grind =] theorem insertZeroWeightFlow_none_left (X : V → V → ℝ) (y : Option V) :
    insertZeroWeightFlow X none y = 0 := by cases y <;> rfl

@[simp, grind =] theorem insertZeroWeightFlow_none_right (X : V → V → ℝ) (x : Option V) :
    insertZeroWeightFlow X x none = 0 := by cases x <;> rfl

/-- Undirected tree extension on `Option V` attaching leaf `none` to `some u₀`. -/
def insertLeafGraph (T : SimpleGraph V) (u₀ : V) : SimpleGraph (Option V) where
  Adj x y := match x, y with
    | some u, some v => T.Adj u v | some u, none => u = u₀
    | none, some v => v = u₀ | none, none => False
  symm := ⟨fun {x y} h ↦ by
    cases x <;> cases y <;> dsimp at h ⊢ <;> first | exact h | exact h.symm⟩
  loopless := ⟨fun {x} h ↦ by
    cases x with | some _ => exact T.loopless.irrefl _ h | none => exact h⟩

/-- Definitional equation for `insertLeafGraph`. -/
lemma insertLeafGraph_def (T : SimpleGraph V) (u₀ : V) (x y : Option V) :
    (insertLeafGraph T u₀).Adj x y ↔ match x, y with
      | some u, some v => T.Adj u v | some u, none => u = u₀
      | none, some v => v = u₀ | none, none => False := by rfl

@[simp] theorem insertLeafGraph_adj_some_some (T : SimpleGraph V) (u₀ u v : V) :
    (insertLeafGraph T u₀).Adj (some u) (some v) ↔ T.Adj u v := by rfl

@[simp] theorem insertLeafGraph_adj_some_none (T : SimpleGraph V) (u₀ u : V) :
    (insertLeafGraph T u₀).Adj (some u) none ↔ u = u₀ := by rfl

@[simp] theorem insertLeafGraph_adj_none_some (T : SimpleGraph V) (u₀ v : V) :
    (insertLeafGraph T u₀).Adj none (some v) ↔ v = u₀ := by rfl

/-- `none` is not adjacent to `none` in `insertLeafGraph T u₀`. -/
theorem insertLeafGraph_adj_none_none (T : SimpleGraph V) (u₀ : V) :
    ¬ (insertLeafGraph T u₀).Adj none none := by intro h; exact h

private abbrev someEmb (V : Type*) : V ↪ Option V := ⟨some, Option.some_injective V⟩

private def unmapSomeWalk {T : SimpleGraph V} (d : V) :
    ∀ {x y : Option V}, (T.map (someEmb V)).Walk x y → T.Walk (x.getD d) (y.getD d)
  | _, _, .nil => .nil
  | x, _, .cons (v := z) hadj q =>
      .cons (by obtain ⟨_, _, huv, rfl, rfl⟩ := (SimpleGraph.map_adj (someEmb V) T x z).mp hadj
                exact huv) (unmapSomeWalk d q)

private lemma unmapSomeWalk_edges_support {T : SimpleGraph V} (d : V) {x y : Option V}
    (p : (T.map (someEmb V)).Walk x y) : ∀ u : V, x = some u →
      (unmapSomeWalk d p).edges.map (Sym2.map some) = p.edges ∧
      (unmapSomeWalk d p).support.map some = p.support := by
  induction p with
  | nil => intro u hx; subst hx; exact ⟨rfl, rfl⟩
  | @cons x z y hadj q ih =>
      intro u hx; subst hx
      obtain ⟨u', v', _, hu, hz⟩ := (SimpleGraph.map_adj (someEmb V) T (some u) z).mp hadj
      rcases Option.some.inj hu with rfl; subst hz; obtain ⟨he, hs⟩ := ih v' rfl
      exact ⟨congrArg (s(u', v').map some :: ·) he, congrArg (some u' :: ·) hs⟩

/-- Attaching a leaf `none` to `some u₀` in a tree `T` preserves `IsTree`. -/
theorem isTree_insertLeafGraph {T : SimpleGraph V} (hT : T.IsTree) (u₀ : V) :
    (insertLeafGraph T u₀).IsTree := by
  have heq : insertLeafGraph T u₀ = T.map (someEmb V) ⊔ SimpleGraph.edge (some u₀) none := by
    ext x y; rw [SimpleGraph.sup_adj, SimpleGraph.edge_adj, SimpleGraph.map_adj (someEmb V)]
    cases x <;> cases y <;> simp [insertLeafGraph_def]
  have hmap_acyc : (T.map (someEmb V)).IsAcyclic := by
    intro x c hc; cases c with
    | nil => exact hc.ne_nil rfl
    | @cons _ z _ hadj q =>
        obtain ⟨u', _, _, hx, _⟩ := (SimpleGraph.map_adj (someEmb V) T x z).mp hadj; subst hx
        set c₀ := unmapSomeWalk u' (.cons hadj q)
        obtain ⟨he, hs⟩ := unmapSomeWalk_edges_support u' (.cons hadj q) u' rfl
        have hnil : c₀ ≠ Walk.nil := fun h ↦ by
          have hlen := congrArg List.length hs
          rw [show unmapSomeWalk u' (.cons hadj q) = c₀ from rfl, h] at hlen
          simp only [Walk.support_nil, List.map_singleton, List.length_singleton,
            Walk.length_support, Walk.length_cons] at hlen; omega
        have htail : c₀.support.tail.map some = (Walk.cons hadj q).support.tail := by
          rw [← hs, List.map_tail]
        exact hT.isAcyclic c₀ ⟨⟨⟨List.Nodup.of_map (Sym2.map some) (he.symm ▸ hc.edges_nodup)⟩,
          hnil⟩, List.Nodup.of_map some (htail.symm ▸ hc.support_nodup)⟩
  have hnreach : ¬ (T.map (someEmb V)).Reachable (some u₀) none := by
    rintro ⟨p⟩; cases hrev : p.reverse with
    | cons hadj _ =>
        obtain ⟨_, _, _, hnone, _⟩ := (SimpleGraph.map_adj (someEmb V) T none _).mp hadj
        simp [someEmb] at hnone
  refine ⟨?_, by rw [heq]; exact hmap_acyc.sup_edge_of_not_reachable hnreach⟩
  rw [SimpleGraph.connected_iff_exists_forall_reachable]; refine ⟨some u₀, fun x ↦ ?_⟩
  cases x with
  | none => exact Adj.reachable (by simp)
  | some v => obtain ⟨p⟩ := hT.connected u₀ v; exact ⟨p.map ⟨some, fun h ↦ by simp [h]⟩⟩

/-- Oriented basis digraph on `Option V` extending `B` by `(some u₀, none)`. -/
def insertZeroWeightBasis (B : Digraph V) (u₀ : V) : Digraph (Option V) where
  Adj x y := match x, y with | some u, some v => B.Adj u v | some u, none => u = u₀ | _, _ => False

/-- Definitional equation for `insertZeroWeightBasis`. -/
lemma insertZeroWeightBasis_def (B : Digraph V) (u₀ : V) (x y : Option V) :
    (insertZeroWeightBasis B u₀).Adj x y ↔
      match x, y with | some u, some v => B.Adj u v | some u, none => u = u₀ | _, _ => False := by
  rfl

@[simp] theorem insertZeroWeightBasis_adj_some_some (B : Digraph V) (u₀ u v : V) :
    (insertZeroWeightBasis B u₀).Adj (some u) (some v) ↔ B.Adj u v := by rfl

@[simp] theorem insertZeroWeightBasis_adj_some_none (B : Digraph V) (u₀ u : V) :
    (insertZeroWeightBasis B u₀).Adj (some u) none ↔ u = u₀ := by rfl

@[simp] theorem insertZeroWeightBasis_adj_none_left (B : Digraph V) (u₀ : V) (y : Option V) :
    ¬ (insertZeroWeightBasis B u₀).Adj none y := by intro h; exact h

/-- `insertZeroWeightBasis B u₀` is an orientation of `insertLeafGraph T u₀`. -/
theorem isOrientationOf_insertZeroWeightBasis {T : SimpleGraph V} {B : Digraph V}
    (hB : B.IsOrientationOf T) (u₀ : V) :
    (insertZeroWeightBasis B u₀).IsOrientationOf (insertLeafGraph T u₀) := by
  rw [Digraph.isOrientationOf_iff, Digraph.isOriented_iff]; refine ⟨fun x y hxy hyx ↦ ?_, ?_⟩
  · cases x <;> cases y <;> simp only [insertZeroWeightBasis_adj_some_some,
      insertZeroWeightBasis_adj_some_none, insertZeroWeightBasis_adj_none_left] at hxy hyx
    exact hB.isOriented.not_adj_symm hxy hyx
  · ext x y; simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
    cases x <;> cases y
    · simp
    · simp [insertLeafGraph_adj_none_some]
    · simp [insertLeafGraph_adj_some_none]
    · simp only [insertZeroWeightBasis_adj_some_some, insertLeafGraph_adj_some_some]
      exact ⟨fun ⟨_, h⟩ ↦ h.elim hB.adj_of_adj (fun hvu ↦ (hB.adj_of_adj hvu).symm),
        fun hTuv ↦ ⟨by simpa using hTuv.ne, hB.adj_or_adj_of_adj hTuv⟩⟩

/-- Updated dual potential on `Option V` for zero-weight insertion. -/
def insertZeroWeightPotential (C' : Option V → Option V → ℝ) (π : V → ℝ) (u₀ : V) :
    Option V → ℝ
  | some u => π u | none => π u₀ - C' (some u₀) none

/-- Definitional equation for `insertZeroWeightPotential`. -/
lemma insertZeroWeightPotential_def (C' : Option V → Option V → ℝ) (π : V → ℝ) (u₀ : V)
    (x : Option V) :
    insertZeroWeightPotential C' π u₀ x =
      match x with | some u => π u | none => π u₀ - C' (some u₀) none := by rfl

@[simp, grind =] theorem insertZeroWeightPotential_some (C' : Option V → Option V → ℝ)
    (π : V → ℝ) (u₀ u : V) : insertZeroWeightPotential C' π u₀ (some u) = π u := by rfl

@[simp, grind =] theorem insertZeroWeightPotential_none (C' : Option V → Option V → ℝ)
    (π : V → ℝ) (u₀ : V) : insertZeroWeightPotential C' π u₀ none = π u₀ - C' (some u₀) none := by
  rfl

/-- Existence of a maximizing parent `u₀` for `u ↦ π u - C' (some u) none`. -/
theorem exists_argmax_insertZeroWeight [Finite V] [Nonempty V]
    (C' : Option V → Option V → ℝ) (π : V → ℝ) :
    ∃ u₀ : V, ∀ u : V, π u - C' (some u) none ≤ π u₀ - C' (some u₀) none := by
  cases nonempty_fintype V
  obtain ⟨u₀, -, hu₀⟩ := Finset.exists_max_image (Finset.univ : Finset V)
    (fun u ↦ π u - C' (some u) none) Finset.univ_nonempty
  exact ⟨u₀, fun u ↦ hu₀ u (Finset.mem_univ u)⟩

/-- Correctness of zero-weight insertion: preserves feasibility and flow
cost, maintains complementary slackness, and makes incoming adjusted costs non-negative. -/
theorem insertZeroWeight_feasible_and_cs_and_incoming_nonneg [Fintype V] {w : V → ℝ}
    {C : V → V → ℝ} {C' : Option V → Option V → ℝ} {X : V → V → ℝ} {B : Digraph V} {π : V → ℝ}
    (hC' : ∀ u v : V, C' (some u) (some v) = C u v) (hX : IsFeasibleNetworkFlow w X)
    (hcs : SatisfiesComplementarySlackness B C π)
    {u₀ : V} (hu₀ : ∀ u : V, π u - C' (some u) none ≤ π u₀ - C' (some u₀) none) :
    IsFeasibleNetworkFlow (insertZeroWeight w) (insertZeroWeightFlow X) ∧
    networkFlowCost C' (insertZeroWeightFlow X) = networkFlowCost C X ∧
    SatisfiesComplementarySlackness (insertZeroWeightBasis B u₀) C'
      (insertZeroWeightPotential C' π u₀) ∧
    adjustedCost C' (insertZeroWeightPotential C' π u₀) (some u₀) none = 0 ∧
    ∀ u : V, 0 ≤ adjustedCost C' (insertZeroWeightPotential C' π u₀) (some u) none := by
  rw [isFeasibleNetworkFlow_iff] at hX
  refine ⟨?_, ?_, ?_, by simp [adjustedCost_apply], fun u ↦ ?_⟩
  · rw [isFeasibleNetworkFlow_iff]; refine ⟨by rintro (_ | u) (_ | v) <;> simp [hX.1], fun x ↦ ?_⟩
    cases x with
    | none => simp [netOutflow_apply]
    | some u =>
        simp only [netOutflow_apply, Fintype.sum_option, insertZeroWeightFlow_none_right,
          insertZeroWeightFlow_some_some, zero_add, insertZeroWeightFlow_none_left,
          insertZeroWeight_some]; exact (netOutflow_apply X u).symm.trans (hX.2 u)
  · rw [networkFlowCost_def, networkFlowCost_def, Fintype.sum_option]
    simp only [insertZeroWeightFlow_none_left, mul_zero, Finset.sum_const_zero, zero_add]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Fintype.sum_option, insertZeroWeightFlow_none_right, mul_zero, zero_add]
    exact Finset.sum_congr rfl fun v _ ↦ by rw [hC', insertZeroWeightFlow_some_some]
  · rw [satisfiesComplementarySlackness_iff]
    rintro (_ | u) (_ | v) huv <;> simp only [insertZeroWeightBasis_adj_some_some,
      insertZeroWeightBasis_adj_some_none, insertZeroWeightBasis_adj_none_left] at huv
    · subst huv; simp
    · rw [hC' u v]; exact satisfiesComplementarySlackness_iff.mp hcs huv
  · simp only [adjustedCost_apply, insertZeroWeightPotential_some, insertZeroWeightPotential_none]
    linarith [hu₀ u]

/-- Network-flow optimality after zero-weight demand insertion. -/
theorem insertZeroWeight_isOptimalNetworkFlow [Fintype V] {w : V → ℝ}
    {C : V → V → ℝ} {C' : Option V → Option V → ℝ} {X : V → V → ℝ} {B : Digraph V} {π : V → ℝ}
    (hC' : ∀ u v : V, C' (some u) (some v) = C u v) (hX : IsFeasibleNetworkFlow w X)
    (hsupp : ∀ u v : V, ¬ B.Adj u v → X u v = 0) (hcs : SatisfiesComplementarySlackness B C π)
    (hnn_old : ∀ u v : V, 0 ≤ adjustedCost C π u v)
    {u₀ : V} (hu₀ : ∀ u : V, π u - C' (some u) none ≤ π u₀ - C' (some u₀) none)
    (hnn_out : ∀ y : Option V, 0 ≤ adjustedCost C' (insertZeroWeightPotential C' π u₀) none y) :
    IsOptimalNetworkFlow (insertZeroWeight w) C' (insertZeroWeightFlow X) := by
  have hres := insertZeroWeight_feasible_and_cs_and_incoming_nonneg hC' hX hcs hu₀
  refine isOptimalNetworkFlow_of_adjustedCost_nonneg hres.1 ?_ hres.2.2.1 ?_
  · rintro (_ | u) (_ | v) hna <;> simp only [insertZeroWeightFlow_none_left,
      insertZeroWeightFlow_none_right, insertZeroWeightFlow_some_some]
    exact hsupp u v fun hB ↦ hna hB
  · rintro (_ | u) (_ | v)
    · exact hnn_out none
    · exact hnn_out (some v)
    · exact hres.2.2.2.2 u
    · simpa [adjustedCost_apply, hC' u v] using hnn_old u v

private lemma optimalTransportCost_eq_of_isOptimal {A B : Type*} [Fintype A] [Fintype B]
    {α : A → ℝ} {β : B → ℝ} {C : A → B → ℝ} {X : A → B → ℝ}
    (hX : IsOptimalOTPlan α β C X) : optimalTransportCost α β C = otPlanCost C X := by
  rw [optimalTransportCost_def]; obtain ⟨hXc, hXo⟩ := isOptimalOTPlan_iff.mp hX
  exact le_antisymm
    (csInf_le ⟨otPlanCost C X, by rintro _ ⟨Y, hY, rfl⟩; exact hXo Y hY⟩ ⟨X, hXc, rfl⟩)
    (le_csInf ⟨otPlanCost C X, ⟨X, hXc, rfl⟩⟩ (by rintro _ ⟨Y, hY, rfl⟩; exact hXo Y hY))

/-- Bipartite optimal-transport optimality of zero-weight demand insertion. -/
theorem insertZeroWeightDemand_isOptimalOTPlan {A B : Type*} [Fintype A] [Fintype B]
    {α : A → ℝ} {β : B → ℝ} {C_old : A → B → ℝ} {C_new : A → Option B → ℝ}
    {X : A → B → ℝ} (hC : ∀ a b, C_new a (some b) = C_old a b)
    (hX : IsOptimalOTPlan α β C_old X) :
    let X' : A → Option B → ℝ := fun a o ↦ Option.elim o 0 (X a)
    IsOptimalOTPlan α (insertZeroWeight β) C_new X' ∧
    otPlanCost C_new X' = otPlanCost C_old X ∧
    optimalTransportCost α (insertZeroWeight β) C_new = optimalTransportCost α β C_old := by
  intro X'; obtain ⟨hX_coup, hX_opt⟩ := isOptimalOTPlan_iff.mp hX
  have hXc := hX_coup; rw [isDiscreteCoupling_iff] at hXc
  have hX'_coup : IsDiscreteCoupling α (insertZeroWeight β) X' := by
    rw [isDiscreteCoupling_iff]; refine ⟨by rintro a (_ | b) <;> simp [X', hXc.1],
      fun a ↦ by rw [Fintype.sum_option]; simpa [X'] using hXc.2.1 a,
      by rintro (_ | b) <;> simp [X', hXc.2.2]⟩
  have hcost_eq : otPlanCost C_new X' = otPlanCost C_old X := by
    rw [otPlanCost_def, otPlanCost_def]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Fintype.sum_option]; simp [X', hC]
  have hopt' : ∀ Y : A → Option B → ℝ, IsDiscreteCoupling α (insertZeroWeight β) Y →
      otPlanCost C_new X' ≤ otPlanCost C_new Y := by
    intro Y hY; have hYc := hY; rw [isDiscreteCoupling_iff] at hYc
    have hY_none : ∀ a : A, Y a none = 0 := fun a ↦
      ((Finset.sum_eq_zero_iff_of_nonneg fun a' _ ↦ hYc.1 a' none).mp
        (by simpa using hYc.2.2 none)) a (Finset.mem_univ a)
    have hY₀ : IsDiscreteCoupling α β (fun a b ↦ Y a (some b)) := by
      rw [isDiscreteCoupling_iff]; refine ⟨fun a b ↦ hYc.1 a (some b), fun a ↦ ?_, fun b ↦ ?_⟩
      · have ha := hYc.2.1 a; rwa [Fintype.sum_option, hY_none a, zero_add] at ha
      · simpa using hYc.2.2 (some b)
    have hcost_Y : otPlanCost C_new Y = otPlanCost C_old (fun a b ↦ Y a (some b)) := by
      rw [otPlanCost_def, otPlanCost_def]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Fintype.sum_option, hY_none a, mul_zero, zero_add]
      exact Finset.sum_congr rfl fun b _ ↦ by rw [hC a b]
    rw [hcost_eq, hcost_Y]; exact hX_opt _ hY₀
  have hot' : IsOptimalOTPlan α (insertZeroWeight β) C_new X' :=
    isOptimalOTPlan_iff.mpr ⟨hX'_coup, hopt'⟩
  exact ⟨hot', hcost_eq, by
    rw [optimalTransportCost_eq_of_isOptimal hot', optimalTransportCost_eq_of_isOptimal hX,
      hcost_eq]⟩

/-- Graph isomorphism between `linkTree T (⊥ : SimpleGraph Unit) u₀ ()` and
`insertLeafGraph T u₀`. -/
def insertLeafGraphIsoLinkTree (T : SimpleGraph V) (u₀ : V) :
    linkTree T (⊥ : SimpleGraph Unit) u₀ () ≃g insertLeafGraph T u₀ where
  toFun := Sum.elim some (fun _ ↦ none)
  invFun x := Option.elim x (Sum.inr ()) Sum.inl
  left_inv x := by rcases x with a | ⟨⟩ <;> rfl
  right_inv x := by rcases x with _ | a <;> rfl
  map_rel_iff' {x y} := by
    rcases x with a | ⟨⟩ <;> rcases y with b | ⟨⟩ <;> simp [insertLeafGraph_def]

/-- Expected `O(|V|)` time complexity of `Insert` (`\label{alg:insert}`, `appendix.tex:379-382`):
adding a full row and column across `EulerTourArc T` plus calling `Link` on
`linkTree T (⊥ : SimpleGraph Unit) u₀ ()` (isomorphic to `insertLeafGraph T u₀`) visits at most
`6 * (9 * p + 4) / (p * (1 - p)) * |V|` expected nodes. -/
theorem insert_expected_complexity_linear [Fintype V] [Nonempty V] {T : SimpleGraph V}
    (hT : T.IsTree) (u₀ : V) [Fintype (EulerTourArc T)]
    [Fintype (EulerTourArc (linkTree T (⊥ : SimpleGraph Unit) u₀ ()))] {n₁ n₂ : ℕ}
    (e₁ : Fin n₁ ≃ EulerTourArc ((linkTree T (⊥ : SimpleGraph Unit) u₀ ()).induce
      ((linkTree T (⊥ : SimpleGraph Unit) u₀ ()).edgeSide (Sum.inl u₀) (Sum.inr ()) :
        Set (V ⊕ Unit))))
    (e₂ : Fin n₂ ≃ EulerTourArc ((linkTree T (⊥ : SimpleGraph Unit) u₀ ()).induce
      ((linkTree T (⊥ : SimpleGraph Unit) u₀ ()).edgeSide (Sum.inr ()) (Sum.inl u₀) :
        Set (V ⊕ Unit))))
    {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    (∫ ω : EulerTourArc T → ℕ, ((2 * ∑ e : EulerTourArc T, (ω e + 1) : ℕ) : ℝ)
        ∂canonicalSkipMeasure (EulerTourArc T) p) +
    (∫ ω' : EulerTourArc (linkTree T (⊥ : SimpleGraph Unit) u₀ ()) → ℕ,
        (cutTotalAffectedWork ((linkTree_adj_inl_inr T (⊥ : SimpleGraph Unit) u₀ () u₀ ()).mpr
          ⟨rfl, rfl⟩) e₁ e₂ ω' : ℝ)
        ∂canonicalSkipMeasure (EulerTourArc (linkTree T (⊥ : SimpleGraph Unit) u₀ ())) p) ≤
      6 * (9 * p + 4) / (p * (1 - p)) * (Fintype.card V : ℝ) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp₁
  have hcast :
      (fun ω : EulerTourArc T → ℕ ↦ ((2 * ∑ e : EulerTourArc T, (ω e + 1) : ℕ) : ℝ)) =
      fun ω ↦ 2 * ∑ e : EulerTourArc T, ((ω e + 1 : ℕ) : ℝ) := by
    ext ω; rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum]
  have hrowcol : (∫ ω : EulerTourArc T → ℕ, ((2 * ∑ e : EulerTourArc T, (ω e + 1) : ℕ) : ℝ)
        ∂canonicalSkipMeasure (EulerTourArc T) p) ≤
      6 / (1 - p) * (Fintype.card V : ℝ) := by
    rw [hcast, MeasureTheory.integral_const_mul (2 : ℝ), expected_sum_height_add_one _ hp₀ hp₁]
    have hc : (Fintype.card (EulerTourArc T) : ℝ) ≤ 3 * (Fintype.card V : ℝ) := by
      rw [card_eulerTourArc_eq_of_isTree hT]
      exact_mod_cast (by omega : 3 * Fintype.card V - 2 ≤ 3 * Fintype.card V)
    have hmul := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hc h1p.le)
      (by norm_num : (0 : ℝ) ≤ 2)
    linarith [show 2 * (3 * (Fintype.card V : ℝ) / (1 - p)) =
      6 / (1 - p) * (Fintype.card V : ℝ) by ring]
  have hlink := link_expected_complexity_linear hT SimpleGraph.IsTree.of_subsingleton u₀ ()
    e₁ e₂ hp₀ hp₁
  have hV1 : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.card_pos (α := V)
  have hunit : (Fintype.card V : ℝ) + (Fintype.card Unit : ℝ) ≤ 2 * (Fintype.card V : ℝ) := by
    rw [Fintype.card_unit, Nat.cast_one]; linarith
  have hlink_V := hlink.trans (mul_le_mul_of_nonneg_left hunit (by positivity))
  have hcomb : 6 / (1 - p) * (Fintype.card V : ℝ) +
      12 * (2 * p + 1) / (p * (1 - p)) * (2 * (Fintype.card V : ℝ)) =
      6 * (9 * p + 4) / (p * (1 - p)) * (Fintype.card V : ℝ) := by
    field_simp [hp₀.ne', h1p.ne']; ring
  linarith

end DynamicOTOperations

/-! ### 4. Skip Orthogonal List Simplex Iteration & Top-Level Complexity -/

section SimplexIteration

variable {V : Type*}

/-- Under `IsLazyConsistent`, `globalMinQuery L` equals the infimum of `adjustedCost C π`. -/
theorem globalMinQuery_adjustedCost_eq_inf [CircularOrder V] [Fintype V] [Nonempty V]
    {L : AugmentedSkipList V} {C : V → V → ℝ} {π : V → ℝ}
    (hL : IsLazyConsistent L (Function.uncurry (adjustedCost C π))) :
    globalMinQuery L =
      Finset.univ.inf' Finset.univ_nonempty (Function.uncurry (adjustedCost C π)) :=
  globalMinQuery_eq_inf hL

/-- Existence of a minimizing entering pair `(i_in, j_in)` realized by `globalMinQuery L`. -/
theorem exists_minEntry_of_globalMinQuery [CircularOrder V] [Fintype V] [Nonempty V]
    {L : AugmentedSkipList V} {C : V → V → ℝ} {π : V → ℝ}
    (hL : IsLazyConsistent L (Function.uncurry (adjustedCost C π))) :
    ∃ i_in j_in : V, adjustedCost C π i_in j_in = globalMinQuery L ∧
      ∀ u v : V, adjustedCost C π i_in j_in ≤ adjustedCost C π u v := by
  obtain ⟨⟨i_in, j_in⟩, -, hij⟩ :=
    Finset.exists_mem_eq_inf' Finset.univ_nonempty (Function.uncurry (adjustedCost C π))
  refine ⟨i_in, j_in, by rw [globalMinQuery_adjustedCost_eq_inf hL, hij]; rfl, fun u v ↦ ?_⟩
  change Function.uncurry (adjustedCost C π) (i_in, j_in) ≤
    Function.uncurry (adjustedCost C π) (u, v)
  rw [← hij]; exact Finset.inf'_le (Function.uncurry (adjustedCost C π)) (Finset.mem_univ (u, v))

/-- Simplex stopping criterion: `0 ≤ globalMinQuery L` implies optimality of `X`. -/
theorem isOptimalNetworkFlow_of_globalMinQuery_nonneg [CircularOrder V] [Fintype V] [Nonempty V]
    {w : V → ℝ} {C : V → V → ℝ} {X : V → V → ℝ} {B : Digraph V} {π : V → ℝ}
    {L : AugmentedSkipList V} (hX : IsFeasibleNetworkFlow w X)
    (hsupp : ∀ u v : V, ¬ B.Adj u v → X u v = 0) (hcs : SatisfiesComplementarySlackness B C π)
    (hL : IsLazyConsistent L (Function.uncurry (adjustedCost C π)))
    (hmin : 0 ≤ globalMinQuery L) : IsOptimalNetworkFlow w C X := by
  refine isOptimalNetworkFlow_of_adjustedCost_nonneg hX hsupp hcs fun u v ↦ ?_
  rw [globalMinQuery_adjustedCost_eq_inf hL] at hmin
  exact hmin.trans (Finset.inf'_le (Function.uncurry (adjustedCost C π)) (Finset.mem_univ (u, v)))

/-- Spatial position modification (`\label{sec:dynamicmodel}`, `body.tex:545-547, 566-573`):
after updating costs to `C'`, the primal flow `X` remains feasible on basis `(T, B)`, recomputing
`π' := treePotential hT B C' r π₀` restores complementary slackness and primal-dual equality,
and `0 ≤ globalMinQuery L'` certifies optimality of `X` under `C'`. -/
theorem spatialModify_feasible_and_dualRestore [CircularOrder V] [Fintype V] [Nonempty V]
    {T : SimpleGraph V} (hT : T.IsTree) {B : Digraph V} (hB : B.IsOrientationOf T)
    {w : V → ℝ} (C' : V → V → ℝ) {X : V → V → ℝ}
    (hX : IsFeasibleNetworkFlow w X) (hsupp : ∀ u v : V, ¬ B.Adj u v → X u v = 0)
    (r : V) (π₀ : ℝ) {L' : AugmentedSkipList V}
    (hL' : IsLazyConsistent L'
      (Function.uncurry (adjustedCost C' (treePotential hT B C' r π₀)))) :
    let π' := treePotential hT B C' r π₀
    IsFeasibleNetworkFlow w X ∧
    SatisfiesComplementarySlackness B C' π' ∧
    networkFlowCost C' X = ∑ u : V, π' u * w u ∧
    (0 ≤ globalMinQuery L' → IsOptimalNetworkFlow w C' X) := by
  intro π'
  have hcs' : SatisfiesComplementarySlackness B C' π' :=
    satisfiesComplementarySlackness_treePotential hT hB C' r π₀
  exact ⟨hX, hcs', networkFlowCost_eq_sum_dual_of_complementarySlackness hX hsupp hcs',
    fun hmin ↦ isOptimalNetworkFlow_of_globalMinQuery_nonneg hX hsupp hcs' hL' hmin⟩

/-- Post-pivoting lazy consistency across the four cut pieces. -/
theorem isLazyConsistent_postPivoting_pieces
    {S₁₁ S₁₂ S₂₁ S₂₂ : Type*}
    [CircularOrder S₁₁] [Fintype S₁₁] [Nonempty S₁₁]
    [CircularOrder S₁₂] [Fintype S₁₂] [Nonempty S₁₂]
    [CircularOrder S₂₁] [Fintype S₂₁] [Nonempty S₂₁]
    [CircularOrder S₂₂] [Fintype S₂₂] [Nonempty S₂₂]
    (V₁ : Set V) [DecidablePred (· ∈ V₁)] (t : ℝ) (C : V → V → ℝ) (π : V → ℝ)
    {L₁₁ : AugmentedSkipList S₁₁} {L₁₂ : AugmentedSkipList S₁₂}
    {L₂₁ : AugmentedSkipList S₂₁} {L₂₂ : AugmentedSkipList S₂₂}
    {r₁₁ c₁₁ : S₁₁ → V} (hr₁₁ : ∀ s, r₁₁ s ∈ V₁) (hc₁₁ : ∀ s, c₁₁ s ∈ V₁)
    {r₁₂ c₁₂ : S₁₂ → V} (hr₁₂ : ∀ s, r₁₂ s ∈ V₁) (hc₁₂ : ∀ s, c₁₂ s ∉ V₁)
    {r₂₁ c₂₁ : S₂₁ → V} (hr₂₁ : ∀ s, r₂₁ s ∉ V₁) (hc₂₁ : ∀ s, c₂₁ s ∈ V₁)
    {r₂₂ c₂₂ : S₂₂ → V} (hr₂₂ : ∀ s, r₂₂ s ∉ V₁) (hc₂₂ : ∀ s, c₂₂ s ∉ V₁)
    (hL₁₁ : IsLazyConsistent L₁₁ fun p ↦ adjustedCost C π (r₁₁ p.1) (c₁₁ p.2))
    (hL₁₂ : IsLazyConsistent L₁₂ fun p ↦ adjustedCost C π (r₁₂ p.1) (c₁₂ p.2))
    (hL₂₁ : IsLazyConsistent L₂₁ fun p ↦ adjustedCost C π (r₂₁ p.1) (c₂₁ p.2))
    (hL₂₂ : IsLazyConsistent L₂₂ fun p ↦ adjustedCost C π (r₂₂ p.1) (c₂₂ p.2)) :
    let π' := updatedDual V₁ t π
    IsLazyConsistent L₁₁ (fun p ↦ adjustedCost C π' (r₁₁ p.1) (c₁₁ p.2)) ∧
    IsLazyConsistent (applyTopLayerRangeAdd L₁₂ (-t))
      (fun p ↦ adjustedCost C π' (r₁₂ p.1) (c₁₂ p.2)) ∧
    IsLazyConsistent (applyTopLayerRangeAdd L₂₁ t)
      (fun p ↦ adjustedCost C π' (r₂₁ p.1) (c₂₁ p.2)) ∧
    IsLazyConsistent L₂₂ (fun p ↦ adjustedCost C π' (r₂₂ p.1) (c₂₂ p.2)) := by
  intro π'; refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show (fun p : S₁₁ × S₁₁ ↦ adjustedCost C π' (r₁₁ p.1) (c₁₁ p.2)) = _ from
      funext fun p ↦ by rw [adjustedCost_updatedDual_eq_rangeUpdateMatrix,
        rangeUpdateMatrix_mem_mem _ _ (hr₁₁ p.1) (hc₁₁ p.2)]]; exact hL₁₁
  · rw [show (fun p : S₁₂ × S₁₂ ↦ adjustedCost C π' (r₁₂ p.1) (c₁₂ p.2)) =
      fun p ↦ adjustedCost C π (r₁₂ p.1) (c₁₂ p.2) + (-t) from funext fun p ↦ by
      rw [adjustedCost_updatedDual_eq_rangeUpdateMatrix,
        rangeUpdateMatrix_mem_notMem _ _ (hr₁₂ p.1) (hc₁₂ p.2), sub_eq_add_neg]]
    exact hL₁₂.applyTopLayerRangeAdd (-t)
  · rw [show (fun p : S₂₁ × S₂₁ ↦ adjustedCost C π' (r₂₁ p.1) (c₂₁ p.2)) =
      fun p ↦ adjustedCost C π (r₂₁ p.1) (c₂₁ p.2) + t from funext fun p ↦ by
      rw [adjustedCost_updatedDual_eq_rangeUpdateMatrix,
        rangeUpdateMatrix_notMem_mem _ _ (hr₂₁ p.1) (hc₂₁ p.2)]]
    exact hL₂₁.applyTopLayerRangeAdd t
  · rw [show (fun p : S₂₂ × S₂₂ ↦ adjustedCost C π' (r₂₂ p.1) (c₂₂ p.2)) = _ from
      funext fun p ↦ by rw [adjustedCost_updatedDual_eq_rangeUpdateMatrix,
        rangeUpdateMatrix_notMem_notMem _ _ (hr₂₂ p.1) (hc₂₂ p.2)]]; exact hL₂₂

/-- Expected `O(|V|)` top-level query and range-update work per simplex iteration. -/
theorem expected_simplexIteration_topLayer_lt [Fintype V] [Nonempty V] {T : SimpleGraph V}
    (hT : T.IsTree) (S R K : Type*) [Fintype S] [Nonempty S] [Fintype R] [Nonempty R]
    [Fintype K] [Nonempty K]
    (hn : Fintype.card R + Fintype.card K + 2 = (eulerTourDigraph T).arcCount)
    {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    (∫ ω, (Set.ncard (skipOrthogonalLayer ω (skipTopLevel ω)) : ℝ) ∂canonicalSkipMeasure S p) +
    (∫ ω, (Set.ncard (skipOrthogonalLayer ω (skipTopLevel ω)) : ℝ) ∂canonicalSkipMeasure R p) +
    (∫ ω, (Set.ncard (skipOrthogonalLayer ω (skipTopLevel ω)) : ℝ) ∂canonicalSkipMeasure K p) +
    (∫ ω, (rectTopLayerSize (ω ∘ Sum.inl) (ω ∘ Sum.inr) : ℝ) ∂canonicalSkipMeasure (R ⊕ K) p) +
    (∫ ω, (rectTopLayerSize (ω ∘ Sum.inl) (ω ∘ Sum.inr) : ℝ) ∂canonicalSkipMeasure (K ⊕ R) p) <
      3 * (2 / p ^ 2 - 1 / p) + 2 * ((3 * (Fintype.card V : ℝ) - 2) / p) := by
  have hn₁ : Fintype.card R + Fintype.card K + 2 = 3 * Fintype.card V - 2 :=
    hn.trans (arcCount_eulerTourDigraph_of_isTree hT)
  have hn₂ : Fintype.card K + Fintype.card R + 2 = 3 * Fintype.card V - 2 := by omega
  have hRK := expected_rectTopLayerSize_lt_of_add_two_eq R K hp₀ hp₁ hn₁
  have hKR := expected_rectTopLayerSize_lt_of_add_two_eq K R hp₀ hp₁ hn₂
  have hpos : 2 ≤ 3 * Fintype.card V := by have := Fintype.card_pos (α := V); omega
  have hcast : ((3 * Fintype.card V - 2 : ℕ) : ℝ) = 3 * (Fintype.card V : ℝ) - 2 := by
    rw [Nat.cast_sub hpos]; push_cast; ring
  rw [hcast] at hRK hKR
  linarith [expected_topLayerSize_lt S hp₀ hp₁, expected_topLayerSize_lt R hp₀ hp₁,
    expected_topLayerSize_lt K hp₀ hp₁]

/-- **Main Complexity Theorem (`\label{thm:main}`, `body.tex:820-823`)**: combining
`GlobalMinQuery` (`expected_topLayerSize_lt`),
`Cut` (`cut_expected_complexity_linear`), `RangeUpdate` on both off-diagonal pieces
(`expected_rectTopLayerSize_lt_of_add_two_eq`), and `Link` (`link_expected_complexity_linear`), a
full Skip Orthogonal List simplex iteration has total expected work strictly bounded by
`((2 / p ^ 2 + 5 / p + 24 * (2 * p + 1) / (p * (1 - p))) * |V|) = O(|V|)`. -/
theorem expected_simplexIteration_totalWork_lt [Fintype V] [Nonempty V] {T : SimpleGraph V}
    (hT : T.IsTree) {i_out j_out : V} (hout : T.Adj i_out j_out)
    (i_in : (T.edgeSide i_out j_out : Set V)) (j_in : (T.edgeSide j_out i_out : Set V))
    [Fintype (EulerTourArc T)] [Nonempty (EulerTourArc T)]
    (R K : Type*) [Fintype R] [Nonempty R] [Fintype K] [Nonempty K]
    (hR : R ≃ EulerTourArc (T.induce (T.edgeSide i_out j_out : Set V)))
    (hK : K ≃ EulerTourArc (T.induce (T.edgeSide j_out i_out : Set V)))
    {n₁ n₂ : ℕ} (e₁ : Fin n₁ ≃ R) (e₂ : Fin n₂ ≃ K)
    [Fintype (EulerTourArc (linkTree (T.induce (T.edgeSide i_out j_out : Set V))
      (T.induce (T.edgeSide j_out i_out : Set V)) i_in j_in))]
    {n₁' n₂' : ℕ}
    (e₁' : Fin n₁' ≃ EulerTourArc ((linkTree (T.induce (T.edgeSide i_out j_out : Set V))
      (T.induce (T.edgeSide j_out i_out : Set V)) i_in j_in).induce
      ((linkTree (T.induce (T.edgeSide i_out j_out : Set V))
        (T.induce (T.edgeSide j_out i_out : Set V)) i_in j_in).edgeSide
        (Sum.inl i_in) (Sum.inr j_in) : Set _)))
    (e₂' : Fin n₂' ≃ EulerTourArc ((linkTree (T.induce (T.edgeSide i_out j_out : Set V))
      (T.induce (T.edgeSide j_out i_out : Set V)) i_in j_in).induce
      ((linkTree (T.induce (T.edgeSide i_out j_out : Set V))
        (T.induce (T.edgeSide j_out i_out : Set V)) i_in j_in).edgeSide
        (Sum.inr j_in) (Sum.inl i_in) : Set _)))
    {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    (∫ ω, (Set.ncard (skipOrthogonalLayer ω (skipTopLevel ω)) : ℝ)
        ∂canonicalSkipMeasure (EulerTourArc T) p) +
    (∫ ω, (cutTotalAffectedWork hout (e₁.trans hR) (e₂.trans hK) ω : ℝ)
        ∂canonicalSkipMeasure (EulerTourArc T) p) +
    (∫ ω, (rectTopLayerSize (ω ∘ Sum.inl) (ω ∘ Sum.inr) : ℝ)
        ∂canonicalSkipMeasure (R ⊕ K) p) +
    (∫ ω, (rectTopLayerSize (ω ∘ Sum.inl) (ω ∘ Sum.inr) : ℝ)
        ∂canonicalSkipMeasure (K ⊕ R) p) +
    (∫ ω', (cutTotalAffectedWork ((linkTree_adj_inl_inr
        (T.induce (T.edgeSide i_out j_out : Set V)) (T.induce (T.edgeSide j_out i_out : Set V))
        i_in j_in i_in j_in).mpr ⟨rfl, rfl⟩) e₁' e₂' ω' : ℝ)
        ∂canonicalSkipMeasure (EulerTourArc (linkTree
          (T.induce (T.edgeSide i_out j_out : Set V))
          (T.induce (T.edgeSide j_out i_out : Set V)) i_in j_in)) p) <
      (2 / p ^ 2 + 5 / p + 24 * (2 * p + 1) / (p * (1 - p))) * (Fintype.card V : ℝ) := by
  classical
  let _ : Nonempty (T.edgeSide i_out j_out : Set V) := ⟨i_in⟩
  let _ : Nonempty (T.edgeSide j_out i_out : Set V) := ⟨j_in⟩
  have hq := expected_topLayerSize_lt (EulerTourArc T) hp₀ hp₁
  have hcut := cut_expected_complexity_linear hT hout (e₁.trans hR) (e₂.trans hK) hp₀ hp₁
  have hparts := card_eulerTourArc_cut_partition hT hout
  have hn₁₂ : Fintype.card R + Fintype.card K + 2 = 3 * Fintype.card V - 2 := by
    rw [← Nat.card_eq_fintype_card (α := R), ← Nat.card_eq_fintype_card (α := K),
      Nat.card_congr hR, Nat.card_congr hK]
    exact hparts.1.trans hparts.2.1
  have hn₂₁ : Fintype.card K + Fintype.card R + 2 = 3 * Fintype.card V - 2 := by omega
  have hru₁ := expected_rectTopLayerSize_lt_of_add_two_eq R K hp₀ hp₁ hn₁₂
  have hru₂ := expected_rectTopLayerSize_lt_of_add_two_eq K R hp₀ hp₁ hn₂₁
  have hlink := link_expected_complexity_linear
    (isTree_induce_edgeSide hT hout) (isTree_induce_edgeSide hT hout.symm)
    i_in j_in e₁' e₂' hp₀ hp₁
  have hside_card : (Fintype.card (T.edgeSide i_out j_out : Set V) : ℝ) +
      (Fintype.card (T.edgeSide j_out i_out : Set V) : ℝ) = (Fintype.card V : ℝ) := by
    exact_mod_cast card_edgeSide_add_card_edgeSide hT hout
  rw [hside_card] at hlink
  have hpos : 2 ≤ 3 * Fintype.card V := by have := Fintype.card_pos (α := V); omega
  have hcast : ((3 * Fintype.card V - 2 : ℕ) : ℝ) = 3 * (Fintype.card V : ℝ) - 2 := by
    rw [Nat.cast_sub hpos]; push_cast; ring
  rw [hcast] at hru₁ hru₂
  have hV1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos (α := V)
  have hconst_pos : 0 ≤ 2 / p ^ 2 - 1 / p := by
    rw [show 2 / p ^ 2 - 1 / p = (2 - p) / p ^ 2 by field_simp [hp₀.ne']]
    exact div_nonneg (by linarith) (sq_nonneg p)
  have hq_V : 2 / p ^ 2 - 1 / p ≤ (2 / p ^ 2 - 1 / p) * (Fintype.card V : ℝ) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hV1 hconst_pos
  have hru_V : 2 * ((3 * (Fintype.card V : ℝ) - 2) / p) ≤ 6 / p * (Fintype.card V : ℝ) := by
    rw [show 2 * ((3 * (Fintype.card V : ℝ) - 2) / p) =
        6 / p * (Fintype.card V : ℝ) - 4 / p by ring]
    linarith [div_pos (by norm_num : (0 : ℝ) < 4) hp₀]
  have halg : (2 / p ^ 2 - 1 / p) * (Fintype.card V : ℝ) +
      12 * (2 * p + 1) / (p * (1 - p)) * (Fintype.card V : ℝ) +
      6 / p * (Fintype.card V : ℝ) +
      12 * (2 * p + 1) / (p * (1 - p)) * (Fintype.card V : ℝ) =
      (2 / p ^ 2 + 5 / p + 24 * (2 * p + 1) / (p * (1 - p))) * (Fintype.card V : ℝ) := by ring
  linarith

end SimplexIteration

/-! ### 5. Concrete `2 × 2` Optimal Transport Pivot Witness -/

section TwoByTwoWitness

/-- Uniform `2`-point supply weight vector `![1 / 2, 1 / 2]`. -/
def otWitnessAlpha : Fin 2 → ℝ := ![1 / 2, 1 / 2]

/-- Uniform `2`-point demand weight vector `![1 / 2, 1 / 2]`. -/
def otWitnessBeta : Fin 2 → ℝ := ![1 / 2, 1 / 2]

/-- Non-constant `2 × 2` transport cost matrix `![![4, 1], ![2, 3]]`. -/
def otWitnessCost : Fin 2 → Fin 2 → ℝ := ![![4, 1], ![2, 3]]

/-- Finite extended cost matrix on `Fin 2 ⊕ Fin 2`. -/
def otWitnessExtendedCost : Fin 2 ⊕ Fin 2 → Fin 2 ⊕ Fin 2 → ℝ
  | Sum.inl a, Sum.inr b => otWitnessCost a b | _, _ => 10

/-- Initial suboptimal diagonal transport plan `![![1 / 2, 0], ![0, 1 / 2]]` (cost `7 / 2`). -/
def otWitnessInitPlan : Fin 2 → Fin 2 → ℝ := ![![1 / 2, 0], ![0, 1 / 2]]

/-- Post-pivot optimal anti-diagonal transport plan `![![0, 1 / 2], ![1 / 2, 0]]` (cost `3 / 2`). -/
def otWitnessOptPlan : Fin 2 → Fin 2 → ℝ := ![![0, 1 / 2], ![1 / 2, 0]]

/-- Initial spanning-tree basis `inl 0 — inr 0 — inl 1 — inr 1` on `Fin 2 ⊕ Fin 2`. -/
def otWitnessInitTree : SimpleGraph (Fin 2 ⊕ Fin 2) :=
  SimpleGraph.fromEdgeSet
    {s(Sum.inl 0, Sum.inr 0), s(Sum.inl 1, Sum.inr 0), s(Sum.inl 1, Sum.inr 1)}

/-- Initial oriented spanning-tree basis digraph on `Fin 2 ⊕ Fin 2`. -/
def otWitnessInitBasis : Digraph (Fin 2 ⊕ Fin 2) where
  Adj u v := (u = Sum.inl 0 ∧ v = Sum.inr 0) ∨ (u = Sum.inl 1 ∧ v = Sum.inr 0) ∨
    (u = Sum.inl 1 ∧ v = Sum.inr 1)

/-- Initial dual potential on `Fin 2 ⊕ Fin 2` for `otWitnessInitBasis`. -/
def otWitnessInitPotential : Fin 2 ⊕ Fin 2 → ℝ
  | Sum.inl 0 => 0 | Sum.inl 1 => -2 | Sum.inr 0 => -4 | Sum.inr 1 => -5

/-- Cut side `V₁ = {Sum.inl 0}` obtained by cutting the leaving edge `(inl 0, inr 0)`. -/
def otWitnessCutSide : Finset (Fin 2 ⊕ Fin 2) := {Sum.inl 0}

/-- Post-pivot oriented basis digraph replacing `(inl 0, inr 0)` with `(inl 0, inr 1)`. -/
def otWitnessPivotBasis : Digraph (Fin 2 ⊕ Fin 2) :=
  pivotBasisDigraph otWitnessInitBasis (Sum.inl 0) (Sum.inr 0) (Sum.inl 0) (Sum.inr 1)

/-- Post-pivot dual potential updated via `updatedDual`. -/
def otWitnessPivotPotential : Fin 2 ⊕ Fin 2 → ℝ :=
  updatedDual (otWitnessCutSide : Set (Fin 2 ⊕ Fin 2))
    (adjustedCost otWitnessExtendedCost otWitnessInitPotential (Sum.inl 0) (Sum.inr 1))
    otWitnessInitPotential

/-- Feasibility of `otWitnessAlpha`, `otWitnessBeta`, `otWitnessInitPlan`, and
`otWitnessOptPlan`. -/
theorem isDiscreteCoupling_otWitnessPlans :
    IsWeightVec otWitnessAlpha ∧ IsWeightVec otWitnessBeta ∧
    IsDiscreteCoupling otWitnessAlpha otWitnessBeta otWitnessInitPlan ∧
    IsDiscreteCoupling otWitnessAlpha otWitnessBeta otWitnessOptPlan := by
  rw [isWeightVec_iff, isWeightVec_iff, isDiscreteCoupling_iff, isDiscreteCoupling_iff]
  refine ⟨⟨fun i ↦ by fin_cases i <;> norm_num [otWitnessAlpha],
      by simp [otWitnessAlpha, Fin.sum_univ_two]; norm_num⟩,
    ⟨fun i ↦ by fin_cases i <;> norm_num [otWitnessBeta],
      by simp [otWitnessBeta, Fin.sum_univ_two]; norm_num⟩,
    ⟨fun a b ↦ by fin_cases a <;> fin_cases b <;> norm_num [otWitnessInitPlan],
      fun a ↦ by fin_cases a <;> simp [otWitnessInitPlan, otWitnessAlpha, Fin.sum_univ_two],
      fun b ↦ by fin_cases b <;> simp [otWitnessInitPlan, otWitnessBeta, Fin.sum_univ_two]⟩,
    ⟨fun a b ↦ by fin_cases a <;> fin_cases b <;> norm_num [otWitnessOptPlan],
      fun a ↦ by fin_cases a <;> simp [otWitnessOptPlan, otWitnessAlpha, Fin.sum_univ_two],
      fun b ↦ by fin_cases b <;> simp [otWitnessOptPlan, otWitnessBeta, Fin.sum_univ_two]⟩⟩

private def otWitnessIsoPathFour : otWitnessInitTree ≃g SimpleGraph.pathGraph 4 where
  toFun | Sum.inl 0 => 0 | Sum.inr 0 => 1 | Sum.inl 1 => 2 | Sum.inr 1 => 3
  invFun | 0 => Sum.inl 0 | 1 => Sum.inr 0 | 2 => Sum.inl 1 | 3 => Sum.inr 1
  left_inv x := by rcases x with a | b <;> [fin_cases a; fin_cases b] <;> rfl
  right_inv i := by fin_cases i <;> rfl
  map_rel_iff' {x y} := by
    rcases x with a | b <;> rcases y with c | d <;>
      [fin_cases a <;> fin_cases c; fin_cases a <;> fin_cases d;
       fin_cases b <;> fin_cases c; fin_cases b <;> fin_cases d] <;>
      simp [otWitnessInitTree, SimpleGraph.fromEdgeSet_adj, SimpleGraph.pathGraph_adj]

/-- `otWitnessInitTree` is a spanning tree and `otWitnessInitBasis` is an orientation of it. -/
theorem isTree_and_isOrientationOf_otWitnessInit :
    otWitnessInitTree.IsTree ∧ otWitnessInitBasis.IsOrientationOf otWitnessInitTree := by
  refine ⟨otWitnessIsoPathFour.isTree_iff.mpr (SimpleGraph.isTree_pathGraph.mpr (by decide)), ?_⟩
  rw [Digraph.isOrientationOf_iff, Digraph.isOriented_iff]
  refine ⟨fun u v huv hvu ↦ by
      rcases u with a | b <;> rcases v with c | d <;> simp [otWitnessInitBasis] at huv hvu, ?_⟩
  ext u v; rcases u with a | b <;> rcases v with c | d <;>
    [fin_cases a <;> fin_cases c; fin_cases a <;> fin_cases d;
     fin_cases b <;> fin_cases c; fin_cases b <;> fin_cases d] <;>
    simp [Digraph.toSimpleGraphInclusive, otWitnessInitBasis, otWitnessInitTree,
      SimpleGraph.fromEdgeSet_adj]

private lemma otWitnessCutSide_eq_edgeSide :
    (otWitnessCutSide : Set (Fin 2 ⊕ Fin 2)) =
      (otWitnessInitTree.edgeSide (Sum.inl 0) (Sum.inr 0) : Set (Fin 2 ⊕ Fin 2)) := by
  have hsing : otWitnessInitTree.edgeSide (Sum.inl 0) (Sum.inr 0) = {Sum.inl 0} := by
    refine SimpleGraph.edgeSide_eq_singleton fun y hy ↦ ?_; rcases y with a | b
    · fin_cases a <;> simp [otWitnessInitTree, SimpleGraph.fromEdgeSet_adj] at hy
    · fin_cases b <;> [rfl; simp [otWitnessInitTree, SimpleGraph.fromEdgeSet_adj] at hy]
  rw [hsing, otWitnessCutSide]

/-- Initial complementary slackness and negative entering reduced cost `-4` at `(inl 0, inr 1)`. -/
theorem satisfiesComplementarySlackness_otWitnessInit_and_entering_neg :
    SatisfiesComplementarySlackness otWitnessInitBasis otWitnessExtendedCost
      otWitnessInitPotential ∧
    adjustedCost otWitnessExtendedCost otWitnessInitPotential (Sum.inl 0) (Sum.inr 1) = -4 := by
  refine ⟨?_, by norm_num [adjustedCost_apply, otWitnessExtendedCost, otWitnessCost,
    otWitnessInitPotential]⟩
  rw [satisfiesComplementarySlackness_iff]; intro u v huv
  rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    norm_num [otWitnessInitPotential, otWitnessExtendedCost, otWitnessCost]

/-- Post-pivot tree basis, orientation, complementary slackness, and non-negativity of all
adjusted costs after pivoting `(inl 0, inr 0)` out and `(inl 0, inr 1)` in via `updatedDual`. -/
theorem otWitnessPivot_valid_and_adjustedCost_nonneg :
    (pivotBasisGraph otWitnessInitTree (Sum.inl 0) (Sum.inr 0) (Sum.inl 0) (Sum.inr 1)).IsTree ∧
    otWitnessPivotBasis.IsOrientationOf
      (pivotBasisGraph otWitnessInitTree (Sum.inl 0) (Sum.inr 0) (Sum.inl 0) (Sum.inr 1)) ∧
    SatisfiesComplementarySlackness otWitnessPivotBasis otWitnessExtendedCost
      otWitnessPivotPotential ∧
    ∀ u v : Fin 2 ⊕ Fin 2,
      0 ≤ adjustedCost otWitnessExtendedCost otWitnessPivotPotential u v := by
  have hout : otWitnessInitTree.Adj (Sum.inl 0) (Sum.inr 0) := by
    simp [otWitnessInitTree, SimpleGraph.fromEdgeSet_adj]
  have hi : Sum.inl 0 ∈ otWitnessInitTree.edgeSide (Sum.inl 0) (Sum.inr 0) :=
    otWitnessInitTree.self_mem_edgeSide _ _
  have hj : Sum.inr 1 ∉ otWitnessInitTree.edgeSide (Sum.inl 0) (Sum.inr 0) := fun hmem ↦ by
    have hmem' : (Sum.inr 1 : Fin 2 ⊕ Fin 2) ∈ (otWitnessCutSide : Set (Fin 2 ⊕ Fin 2)) := by
      rw [otWitnessCutSide_eq_edgeSide]; exact hmem
    simp [otWitnessCutSide] at hmem'
  refine ⟨isTree_pivotBasisGraph isTree_and_isOrientationOf_otWitnessInit.1 hout hi hj,
    isOrientationOf_pivotBasisDigraph isTree_and_isOrientationOf_otWitnessInit.2 hi hj,
    satisfiesComplementarySlackness_pivot isTree_and_isOrientationOf_otWitnessInit.2
      satisfiesComplementarySlackness_otWitnessInit_and_entering_neg.1 hi hj
      otWitnessCutSide_eq_edgeSide,
    fun u v ↦ ?_⟩
  rw [otWitnessPivotPotential, adjustedCost_updatedDual_eq_rangeUpdateMatrix,
    satisfiesComplementarySlackness_otWitnessInit_and_entering_neg.2]
  rcases u with a | b <;> rcases v with c | d <;>
    [fin_cases a <;> fin_cases c; fin_cases a <;> fin_cases d;
     fin_cases b <;> fin_cases c; fin_cases b <;> fin_cases d] <;>
    norm_num [rangeUpdateMatrix_def, adjustedCost_apply, otWitnessCutSide,
      otWitnessExtendedCost, otWitnessCost, otWitnessInitPotential]

/-- The post-pivot plan `otWitnessOptPlan` is optimal (`3 / 2 < 7 / 2`). -/
theorem isOptimalOTPlan_otWitnessOptPlan :
    IsOptimalOTPlan otWitnessAlpha otWitnessBeta otWitnessCost otWitnessOptPlan ∧
    otPlanCost otWitnessCost otWitnessOptPlan = 3 / 2 ∧
    otPlanCost otWitnessCost otWitnessInitPlan = 7 / 2 ∧
    optimalTransportCost otWitnessAlpha otWitnessBeta otWitnessCost = 3 / 2 := by
  have hsupp : ∀ u v : Fin 2 ⊕ Fin 2, ¬ otWitnessPivotBasis.Adj u v →
      liftOTPlan otWitnessOptPlan u v = 0 := by
    intro u v hna; rcases u with a | b <;> rcases v with c | d <;> simp only
      [liftOTPlan_inl_inl, liftOTPlan_inr_inl, liftOTPlan_inr_inr, liftOTPlan_inl_inr]
    fin_cases a <;> fin_cases d <;>
      simp [otWitnessOptPlan, otWitnessPivotBasis, pivotBasisDigraph_adj,
        otWitnessInitBasis] at hna ⊢
  have hflow_opt := isOptimalNetworkFlow_of_adjustedCost_nonneg
    (isDiscreteCoupling_iff_isFeasibleNetworkFlow_lift.mp isDiscreteCoupling_otWitnessPlans.2.2.2)
    hsupp otWitnessPivot_valid_and_adjustedCost_nonneg.2.2.1
    otWitnessPivot_valid_and_adjustedCost_nonneg.2.2.2
  have hcost_lift : ∀ Y : Fin 2 → Fin 2 → ℝ,
      networkFlowCost otWitnessExtendedCost (liftOTPlan Y) = otPlanCost otWitnessCost Y :=
    fun Y ↦ by
      rw [networkFlowCost_def, otPlanCost_def, Fintype.sum_sum_type]
      simp [Fintype.sum_sum_type, otWitnessExtendedCost]
  have hot_opt : IsOptimalOTPlan otWitnessAlpha otWitnessBeta otWitnessCost otWitnessOptPlan := by
    rw [isOptimalOTPlan_iff]
    refine ⟨isDiscreteCoupling_otWitnessPlans.2.2.2, fun Y hY ↦ ?_⟩
    rw [← hcost_lift otWitnessOptPlan, ← hcost_lift Y]
    exact (isOptimalNetworkFlow_iff.mp hflow_opt).2 (liftOTPlan Y)
      (isDiscreteCoupling_iff_isFeasibleNetworkFlow_lift.mp hY)
  have hopt_val : otPlanCost otWitnessCost otWitnessOptPlan = 3 / 2 := by
    rw [otPlanCost_def, Fin.sum_univ_two]
    simp only [Fin.sum_univ_two, otWitnessCost, otWitnessOptPlan]; norm_num
  have hinit_val : otPlanCost otWitnessCost otWitnessInitPlan = 7 / 2 := by
    rw [otPlanCost_def, Fin.sum_univ_two]
    simp only [Fin.sum_univ_two, otWitnessCost, otWitnessInitPlan]; norm_num
  exact ⟨hot_opt, hopt_val, hinit_val,
    (optimalTransportCost_eq_of_isOptimal hot_opt).trans hopt_val⟩

end TwoByTwoWitness

end Papers.arxiv_2310_18446
