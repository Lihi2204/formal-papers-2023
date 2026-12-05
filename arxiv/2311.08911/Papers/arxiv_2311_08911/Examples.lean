module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianyi Zhang, Dengji Zhao, Junyu Zhang,
   Sizhe Gu, "Connection Incentives in Cost Sharing Mechanisms with Budgets", arXiv:2311.08911,
   https://arxiv.org/abs/2311.08911. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_08911.SCSM
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Worked Examples and Non-Vacuity Witnesses

This module formalizes the explicitly specified worked examples and separation witnesses of
Zhang, Zhao, Zhang, and Gu, *Connection Incentives in Cost Sharing Mechanisms with Budgets*
(`arXiv:2311.08911`):

* **Example 2** (`\label{exep21}`, `main.tex:430-433`): 3-agent tree `s - A` (cost `6`),
  `A - B` (cost `4`), `A - C` (cost `5`) with AMCM / Claus–Kleitman cost shares `(2, 6, 7)`.
* **Example 4** (`\label{exep22}`, `main.tex:642-645`): the same 3-agent tree with budgets
  `(8, 7, 6)` and SCSM cost shares `(4, 11/2, 11/2)`, also showing that AMCM violates budget
  feasibility (`x_C = 7 > 6 = B_C`, cf. `main.tex:535`).
* **Non-tree cyclic witness**: 2-agent triangle `s - A - B - s` with costs `c(s, A) = 10`,
  `c(s, B) = 6`, `c(A, B) = 2` and budgets `B_A = 3`, `B_B = 7`, exhibiting strict Steiner
  routing (`v({A}) = 8 < 10`), AMCM budget-feasibility violation (`x_A = 5 > 3`), and full
  SCSM feasibility (`x_A = 5/2 ≤ 3`, `x_B = 11/2 ≤ 7`).

## Main results

* `Papers.arxiv_2311_08911.example2_amcm_shares`: exact verification of Example 2
  (`\label{exep21}`, `main.tex:430-433`).
* `Papers.arxiv_2311_08911.example4_scsm_shares`: exact verification of Example 4
  (`\label{exep22}`, `main.tex:642-645`).
* `Papers.arxiv_2311_08911.example4_amcm_not_budgetFeasible`: AMCM fails budget feasibility
  on the Example 4 tree (`x_C = 7 > 6 = B_C`).
* `Papers.arxiv_2311_08911.triangle_not_isTree`,
  `Papers.arxiv_2311_08911.triangle_amcm_not_budgetFeasible`,
  `Papers.arxiv_2311_08911.triangle_scsm_shares`: non-degenerate cyclic graph witness separating
  AMCM and SCSM.
-/

public section

namespace Papers.arxiv_2311_08911

open Cslib.GameTheory

/-! ## Examples 2 and 4: 3-Agent Tree (`exep21` and `exep22`) -/

/-- The 3-agent tree of Examples 2 and 4 (`main.tex:430-433, 642-645`):
`0 = A`, `1 = B`, `2 = C`, with edges `(s, A)`, `(A, B)`, and `(A, C)`. -/
def treeExGraph : SimpleGraph (Option (Fin 3)) :=
  SimpleGraph.fromEdgeSet {s(none, some 0), s(some 0, some 1), s(some 0, some 2)}

/-- Edge weights for Examples 2 and 4: `c(s, A) = 6`, `c(A, B) = 4`, `c(A, C) = 5`. -/
def treeExCost (e : Sym2 (Option (Fin 3))) : ℝ :=
  if e = s(none, some 0) then 6
  else if e = s(some 0, some 1) then 4
  else if e = s(some 0, some 2) then 5
  else 0

theorem treeExCost_nonneg (e : Sym2 (Option (Fin 3))) : 0 ≤ treeExCost e := by
  unfold treeExCost
  split_ifs <;> norm_num

/-- Budgets for Example 4 (`main.tex:644`): `B_A = 8`, `B_B = 7`, `B_C = 6`. -/
def treeExBudget : Fin 3 → ℝ
  | 0 => 8
  | 1 => 7
  | 2 => 6

theorem treeExBudget_pos (i : Fin 3) : 0 < treeExBudget i := by
  fin_cases i <;> norm_num [treeExBudget]

/-- Truthful report profile for the tree of Examples 2 and 4. -/
noncomputable def treeExProfile : ReportProfile (Fin 3) :=
  ReportProfile.ofSimpleGraph treeExGraph

theorem inducedGraph_treeExProfile : inducedGraph treeExProfile = treeExGraph :=
  inducedGraph_ofSimpleGraph treeExGraph

private theorem treeExGraph_adj_sA : treeExGraph.Adj none (some 0) := by
  simp [treeExGraph, SimpleGraph.fromEdgeSet_adj]

private theorem treeExGraph_adj_AB : treeExGraph.Adj (some 0) (some 1) := by
  simp [treeExGraph, SimpleGraph.fromEdgeSet_adj]

private theorem treeExGraph_adj_AC : treeExGraph.Adj (some 0) (some 2) := by
  simp [treeExGraph, SimpleGraph.fromEdgeSet_adj]

private theorem treeExGraph_mem_edgeSet (e : Sym2 (Option (Fin 3))) :
    e ∈ treeExGraph.edgeSet ↔
      e = s(none, some 0) ∨ e = s(some 0, some 1) ∨ e = s(some 0, some 2) := by
  simp only [treeExGraph, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · exact fun h ↦ h.1
  · rintro (rfl | rfl | rfl)
    · exact ⟨.inl rfl, by simp⟩
    · exact ⟨.inr (.inl rfl), by simp⟩
    · exact ⟨.inr (.inr rfl), by simp⟩

/-- `treeExGraph` is a tree on `4` vertices (`s, A, B, C`) with `3` edges. -/
theorem treeExGraph_isTree : treeExGraph.IsTree := by
  classical
  have hreach : ∀ u : Option (Fin 3), treeExGraph.Reachable none u := by
    intro u
    cases u with
    | none => exact SimpleGraph.Reachable.refl none
    | some i =>
      fin_cases i
      · exact treeExGraph_adj_sA.reachable
      · exact treeExGraph_adj_sA.reachable.trans treeExGraph_adj_AB.reachable
      · exact treeExGraph_adj_sA.reachable.trans treeExGraph_adj_AC.reachable
  have hconn : treeExGraph.Connected := ⟨fun u v ↦ (hreach u).symm.trans (hreach v)⟩
  have hedges : treeExGraph.edgeFinset =
      ({s(none, some 0), s(some 0, some 1), s(some 0, some 2)} :
        Finset (Sym2 (Option (Fin 3)))) := by
    ext e
    rw [SimpleGraph.mem_edgeFinset, treeExGraph_mem_edgeSet]
    simp
  have hcard : treeExGraph.edgeFinset.card + 1 = Fintype.card (Option (Fin 3)) := by
    rw [hedges]
    decide
  rw [SimpleGraph.isTree_iff_connected_and_card, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
  exact ⟨hconn, hcard⟩

private theorem treeEx_path_0 :
    treePath treeExGraph_isTree (some 0) =
      SimpleGraph.Walk.cons treeExGraph_adj_sA SimpleGraph.Walk.nil := by
  refine (treePath_unique treeExGraph_isTree ?_).symm
  exact SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp)

private theorem treeEx_path_1 :
    treePath treeExGraph_isTree (some 1) =
      SimpleGraph.Walk.cons treeExGraph_adj_sA
        (SimpleGraph.Walk.cons treeExGraph_adj_AB SimpleGraph.Walk.nil) := by
  refine (treePath_unique treeExGraph_isTree ?_).symm
  refine SimpleGraph.Walk.IsPath.cons ?_ (by simp)
  exact SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp)

private theorem treeEx_path_2 :
    treePath treeExGraph_isTree (some 2) =
      SimpleGraph.Walk.cons treeExGraph_adj_sA
        (SimpleGraph.Walk.cons treeExGraph_adj_AC SimpleGraph.Walk.nil) := by
  refine (treePath_unique treeExGraph_isTree ?_).symm
  refine SimpleGraph.Walk.IsPath.cons ?_ (by simp)
  exact SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp)

private theorem treeEx_desc_sA :
    treeEdgeDescendants treeExGraph_isTree s(none, some 0) = Finset.univ := by
  ext i
  rw [mem_treeEdgeDescendants_iff]
  fin_cases i
  · simp [treeEx_path_0]
  · simp [treeEx_path_1]
  · simp [treeEx_path_2]

private theorem treeEx_desc_AB :
    treeEdgeDescendants treeExGraph_isTree s(some 0, some 1) = {1} := by
  ext i
  rw [mem_treeEdgeDescendants_iff]
  fin_cases i
  · simp [treeEx_path_0]
  · simp [treeEx_path_1]
  · simp [treeEx_path_2]

private theorem treeEx_desc_AC :
    treeEdgeDescendants treeExGraph_isTree s(some 0, some 2) = {2} := by
  ext i
  rw [mem_treeEdgeDescendants_iff]
  fin_cases i
  · simp [treeEx_path_0]
  · simp [treeEx_path_1]
  · simp [treeEx_path_2]

/-- **Example 2** (`\label{exep21}`, `main.tex:430-433`): on the 3-agent tree with edge weights
`c(s, A) = 6`, `c(A, B) = 4`, `c(A, C) = 5`, both AMCM and Claus–Kleitman assign cost shares
`x_A = 2`, `x_B = 6`, `x_C = 7`. -/
theorem example2_amcm_shares :
    (amcmMechanism treeExCost treeExCost_nonneg).costShare treeExProfile 0 = 2 ∧
    (amcmMechanism treeExCost treeExCost_nonneg).costShare treeExProfile 1 = 6 ∧
    (amcmMechanism treeExCost treeExCost_nonneg).costShare treeExProfile 2 = 7 := by
  classical
  have hind : inducedGraph treeExProfile = treeExGraph :=
    inducedGraph_ofSimpleGraph treeExGraph
  have hT : (inducedGraph treeExProfile).IsTree := hind ▸ treeExGraph_isTree
  have hck : ∀ i : Fin 3,
      (amcmMechanism treeExCost treeExCost_nonneg).costShare treeExProfile i =
        clausKleitmanShare treeExGraph_isTree treeExCost i := by
    intro i
    rw [amcmCostShare_eq_clausKleitman_on_tree treeExCost treeExCost_nonneg treeExProfile hT i]
    exact clausKleitmanShare_congr_tree hind hT treeExGraph_isTree treeExCost i
  have hedges : treeExGraph.edgeFinset =
      ({s(none, some 0), s(some 0, some 1), s(some 0, some 2)} :
        Finset (Sym2 (Option (Fin 3)))) := by
    ext e
    rw [SimpleGraph.mem_edgeFinset, treeExGraph_mem_edgeSet]
    simp
  have heval : ∀ i : Fin 3, clausKleitmanShare treeExGraph_isTree treeExCost i =
      ∑ e ∈ ({s(none, some 0), s(some 0, some 1), s(some 0, some 2)} :
        Finset (Sym2 (Option (Fin 3)))),
        if i ∈ treeEdgeDescendants treeExGraph_isTree e then
          treeExCost e / ((treeEdgeDescendants treeExGraph_isTree e).card : ℝ)
        else 0 := by
    intro i
    rw [clausKleitmanShare_eq_sum treeExGraph_isTree treeExCost i, hedges]
  refine ⟨?_, ?_, ?_⟩
  · rw [hck 0, heval 0]
    repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton, treeEx_desc_sA, treeEx_desc_AB, treeEx_desc_AC]
    norm_num [treeExCost]
  · rw [hck 1, heval 1]
    repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton, treeEx_desc_sA, treeEx_desc_AB, treeEx_desc_AC]
    norm_num [treeExCost]
  · rw [hck 2, heval 2]
    repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton, treeEx_desc_sA, treeEx_desc_AB, treeEx_desc_AC]
    norm_num [treeExCost]

/-- **AMCM violates budget feasibility** (`main.tex:535`): on the Example 4 tree with budgets
`(8, 7, 6)`, agent `C` receives AMCM share `7 > 6 = B_C`. -/
theorem example4_amcm_not_budgetFeasible :
    ¬ (amcmMechanism treeExCost treeExCost_nonneg).IsBudgetFeasible treeExBudget := by
  intro hbf
  have h2 := hbf treeExProfile 2
  have hx2 := example2_amcm_shares.2.2
  rw [hx2] at h2
  norm_num [treeExBudget] at h2

/-- **Example 4** (`\label{exep22}`, `main.tex:642-645`): on the 3-agent tree with edge weights
`c(s, A) = 6`, `c(A, B) = 4`, `c(A, C) = 5` and budgets `B_A = 8`, `B_B = 7`, `B_C = 6`, SCSM
selects all three nodes and assigns cost shares `x_A = 4`, `x_B = 11/2`, `x_C = 11/2`. -/
theorem example4_scsm_shares :
    (scsmMechanism treeExCost treeExCost_nonneg treeExBudget treeExBudget_pos).costShare
        treeExProfile 0 = 4 ∧
    (scsmMechanism treeExCost treeExCost_nonneg treeExBudget treeExBudget_pos).costShare
        treeExProfile 1 = 11 / 2 ∧
    (scsmMechanism treeExCost treeExCost_nonneg treeExBudget treeExBudget_pos).costShare
        treeExProfile 2 = 11 / 2 := by
  classical
  have hind : inducedGraph treeExProfile = treeExGraph :=
    inducedGraph_ofSimpleGraph treeExGraph
  have hT : (inducedGraph treeExProfile).IsTree := hind ▸ treeExGraph_isTree
  have hsel : scsmNodeSelect treeExCost treeExBudget treeExProfile = Finset.univ := by
    ext i
    rw [scsmNodeSelect_eq, hind, mem_selectionFunction_iff]
    simp only [Finset.mem_univ, iff_true]
    have h0 : BudgetReachable treeExGraph treeExCost treeExBudget Finset.univ (some 0) :=
      .step .source (Finset.mem_univ 0) treeExGraph_adj_sA
        (by norm_num [treeExCost, treeExBudget])
    fin_cases i
    · exact h0
    · exact .step h0 (Finset.mem_univ 1) treeExGraph_adj_AB
        (by norm_num [treeExCost, treeExBudget])
    · exact .step h0 (Finset.mem_univ 2) treeExGraph_adj_AC
        (by norm_num [treeExCost, treeExBudget])
  have hanc0 : treeAncestors treeExGraph_isTree 0 = {0} := by
    ext j; rw [mem_treeAncestors_iff, treeEx_path_0]; fin_cases j <;> simp
  have hanc1 : treeAncestors treeExGraph_isTree 1 = {0, 1} := by
    ext j; rw [mem_treeAncestors_iff, treeEx_path_1]; fin_cases j <;> simp
  have hanc2 : treeAncestors treeExGraph_isTree 2 = {0, 2} := by
    ext j; rw [mem_treeAncestors_iff, treeEx_path_2]; fin_cases j <;> simp
  have hpar0 : treeParentEdge treeExGraph_isTree 0 = s(none, some 0) := by
    rw [treeParentEdge_eq, treeParent_eq_of_reverse_cons treeExGraph_isTree (p := none)
      (hadj := treeExGraph_adj_sA.symm) (rest := SimpleGraph.Walk.nil)
      (by simp [treeEx_path_0])]
  have hpar1 : treeParentEdge treeExGraph_isTree 1 = s(some 0, some 1) := by
    rw [treeParentEdge_eq, treeParent_eq_of_reverse_cons treeExGraph_isTree (p := some 0)
      (hadj := treeExGraph_adj_AB.symm)
      (rest := SimpleGraph.Walk.cons treeExGraph_adj_sA.symm SimpleGraph.Walk.nil)
      (by simp [treeEx_path_1])]
  have hpar2 : treeParentEdge treeExGraph_isTree 2 = s(some 0, some 2) := by
    rw [treeParentEdge_eq, treeParent_eq_of_reverse_cons treeExGraph_isTree (p := some 0)
      (hadj := treeExGraph_adj_AC.symm)
      (rest := SimpleGraph.Walk.cons treeExGraph_adj_sA.symm SimpleGraph.Walk.nil)
      (by simp [treeEx_path_2])]
  have hts : ∀ i : Fin 3,
      (scsmMechanism treeExCost treeExCost_nonneg treeExBudget treeExBudget_pos).costShare
          treeExProfile i =
        treeSavingsCostShare treeExGraph_isTree treeExCost treeExBudget Finset.univ i := by
    intro i
    rw [scsmCostShare_eq_treeSavings_on_tree treeExCost treeExCost_nonneg treeExBudget
      treeExBudget_pos treeExProfile hT i, hsel]
    exact treeSavingsCostShare_congr_tree hind hT treeExGraph_isTree treeExCost treeExBudget _ i
  have huniv3 : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  refine ⟨?_, ?_, ?_⟩
  · rw [hts 0, treeSavingsCostShare_of_mem _ _ _ (Finset.mem_univ 0), huniv3]
    repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton, hanc0, hanc1, hanc2, hpar0, hpar1, hpar2]
    norm_num [treeExCost, treeExBudget]
  · rw [hts 1, treeSavingsCostShare_of_mem _ _ _ (Finset.mem_univ 1), huniv3]
    repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton, hanc0, hanc1, hanc2, hpar0, hpar1, hpar2]
    norm_num [treeExCost, treeExBudget]
  · rw [hts 2, treeSavingsCostShare_of_mem _ _ _ (Finset.mem_univ 2), huniv3]
    repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton, hanc0, hanc1, hanc2, hpar0, hpar1, hpar2]
    norm_num [treeExCost, treeExBudget]

/-! ## Non-Tree Cyclic Graph Witness (Strict Steiner Routing and AMCM vs. SCSM Separation) -/

/-- A 2-agent cyclic (triangle) graph `s - A - B - s` on `Option (Fin 2)` (`0 = A`, `1 = B`). -/
def triangleGraph : SimpleGraph (Option (Fin 2)) :=
  SimpleGraph.fromEdgeSet {s(none, some 0), s(none, some 1), s(some 0, some 1)}

/-- Edge weights on the triangle graph: `c(s, A) = 10`, `c(s, B) = 6`, `c(A, B) = 2`. -/
def triangleCost (e : Sym2 (Option (Fin 2))) : ℝ :=
  if e = s(none, some 0) then 10
  else if e = s(none, some 1) then 6
  else if e = s(some 0, some 1) then 2
  else 0

theorem triangleCost_nonneg (e : Sym2 (Option (Fin 2))) : 0 ≤ triangleCost e := by
  unfold triangleCost
  split_ifs <;> norm_num

/-- Budgets on the triangle graph: `B_A = 3`, `B_B = 7`. -/
def triangleBudget : Fin 2 → ℝ
  | 0 => 3
  | 1 => 7

theorem triangleBudget_pos (i : Fin 2) : 0 < triangleBudget i := by
  fin_cases i <;> norm_num [triangleBudget]

/-- Truthful report profile for the cyclic triangle graph. -/
noncomputable def triangleProfile : ReportProfile (Fin 2) :=
  ReportProfile.ofSimpleGraph triangleGraph

theorem inducedGraph_triangleProfile : inducedGraph triangleProfile = triangleGraph :=
  inducedGraph_ofSimpleGraph triangleGraph

private theorem tri_adj_s0 : triangleGraph.Adj none (some 0) := by
  simp [triangleGraph, SimpleGraph.fromEdgeSet_adj]

private theorem tri_adj_s1 : triangleGraph.Adj none (some 1) := by
  simp [triangleGraph, SimpleGraph.fromEdgeSet_adj]

private theorem tri_adj_01 : triangleGraph.Adj (some 0) (some 1) := by
  simp [triangleGraph, SimpleGraph.fromEdgeSet_adj]

/-- `triangleGraph` contains a 3-cycle and is therefore not a tree. -/
theorem triangle_not_isTree : ¬ triangleGraph.IsTree := by
  intro hT
  let cyc : triangleGraph.Walk none none :=
    SimpleGraph.Walk.cons tri_adj_s0
      (SimpleGraph.Walk.cons tri_adj_01
        (SimpleGraph.Walk.cons tri_adj_s1.symm SimpleGraph.Walk.nil))
  have hcyc : cyc.IsCycle := by
    rw [SimpleGraph.Walk.isCycle_def]
    refine ⟨⟨by simp [cyc]⟩, by simp [cyc], by simp [cyc]⟩
  exact hT.isAcyclic cyc hcyc

/-- Exact Steiner values on the cyclic triangle graph, exhibiting strict Steiner routing
(`v({A}) = 8 < 10 = c(s, A)` via intermediate node `B`). -/
theorem triangle_steiner_values :
    steinerCost triangleGraph triangleCost {0} = 8 ∧
    steinerCost triangleGraph triangleCost {1} = 6 ∧
    steinerCost triangleGraph triangleCost Finset.univ = 8 := by
  classical
  let H_s1_01 : SimpleGraph (Option (Fin 2)) :=
    SimpleGraph.fromEdgeSet {s(none, some 1), s(some 0, some 1)}
  have hH_edges : H_s1_01.edgeFinset = {s(none, some 1), s(some 0, some 1)} := by
    ext e
    rw [SimpleGraph.mem_edgeFinset]
    simp only [H_s1_01, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff, Set.mem_insert_iff,
      Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · exact fun h ↦ h.1
    · rintro (rfl | rfl)
      · exact ⟨.inl rfl, by simp⟩
      · exact ⟨.inr rfl, by simp⟩
  have hH_wt : SimpleGraph.edgeWeightSum H_s1_01 triangleCost = 8 := by
    rw [SimpleGraph.edgeWeightSum_eq_sum_edgeFinset, hH_edges, Finset.sum_pair (by decide)]
    norm_num [triangleCost]
  have hH_le : H_s1_01 ≤ triangleGraph := by
    intro u v huv
    rw [SimpleGraph.fromEdgeSet_adj] at huv
    rcases huv.1 with h | h
    · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact tri_adj_s1
      · exact tri_adj_s1.symm
    · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact tri_adj_01
      · exact tri_adj_01.symm
  have hH_adj_s1 : H_s1_01.Adj none (some 1) := by
    simp [H_s1_01, SimpleGraph.fromEdgeSet_adj]
  have hH_adj_01 : H_s1_01.Adj (some 0) (some 1) := by
    simp [H_s1_01, SimpleGraph.fromEdgeSet_adj]
  have hH_conn_univ : ConnectsToSource triangleGraph H_s1_01 Finset.univ := by
    refine ⟨hH_le, fun i _ ↦ ?_⟩
    fin_cases i
    · exact hH_adj_s1.reachable.trans hH_adj_01.symm.reachable
    · exact hH_adj_s1.reachable
  have hv0_ge : 8 ≤ steinerCost triangleGraph triangleCost {0} := by
    obtain ⟨H, hH_conn, hH_wt', _⟩ := exists_steinerMinimizer triangleCost_nonneg
      (G := triangleGraph) (S := {0}) (fun i hi ↦ by
        simp only [Finset.mem_singleton] at hi; subst hi; exact tri_adj_s0.reachable)
    rw [← hH_wt', SimpleGraph.edgeWeightSum_eq_sum_edgeFinset]
    by_cases h0 : s(none, some 0) ∈ H.edgeFinset
    · calc (8 : ℝ) ≤ triangleCost s(none, some 0) := by norm_num [triangleCost]
        _ ≤ ∑ e ∈ H.edgeFinset, triangleCost e :=
            Finset.single_le_sum (fun e _ ↦ triangleCost_nonneg e) h0
    · have hs1 : s(none, some 1) ∈ H.edgeFinset := by
        obtain ⟨w, _⟩ := (hH_conn.2 0 (Finset.mem_singleton_self 0)).exists_isPath
        cases w with
        | @cons _ b _ hab _ =>
          cases b with
          | none => exact (hab.ne rfl).elim
          | some k =>
            fin_cases k
            · exact (h0 (SimpleGraph.mem_edgeFinset.mpr hab)).elim
            · exact SimpleGraph.mem_edgeFinset.mpr hab
      have h01 : s(some 0, some 1) ∈ H.edgeFinset := by
        obtain ⟨w, _⟩ := (hH_conn.2 0 (Finset.mem_singleton_self 0)).exists_isPath
        cases w.reverse with
        | @cons _ b _ hab _ =>
          cases b with
          | none => exact (h0 (SimpleGraph.mem_edgeFinset.mpr hab.symm)).elim
          | some k =>
            fin_cases k
            · exact (hab.ne rfl).elim
            · exact SimpleGraph.mem_edgeFinset.mpr hab
      have hsub : ({s(none, some 1), s(some 0, some 1)} : Finset (Sym2 (Option (Fin 2)))) ⊆
          H.edgeFinset := by
        intro e he
        rcases Finset.mem_insert.mp he with rfl | he'
        · exact hs1
        · rwa [Finset.mem_singleton.mp he']
      calc (8 : ℝ) =
            ∑ e ∈ ({s(none, some 1), s(some 0, some 1)} : Finset (Sym2 (Option (Fin 2)))),
              triangleCost e := by rw [Finset.sum_pair (by decide)]; norm_num [triangleCost]
        _ ≤ ∑ e ∈ H.edgeFinset, triangleCost e :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ ↦ triangleCost_nonneg e
  have hv0 : steinerCost triangleGraph triangleCost {0} = 8 := by
    refine le_antisymm ?_ hv0_ge
    calc steinerCost triangleGraph triangleCost {0}
        ≤ SimpleGraph.edgeWeightSum H_s1_01 triangleCost :=
          steinerCost_le_of_connectsToSource
            ⟨hH_le, fun i _ ↦ hH_conn_univ.2 i (Finset.mem_univ i)⟩
      _ = 8 := hH_wt
  have hv_univ : steinerCost triangleGraph triangleCost Finset.univ = 8 := by
    refine le_antisymm ?_ ?_
    · calc steinerCost triangleGraph triangleCost Finset.univ
          ≤ SimpleGraph.edgeWeightSum H_s1_01 triangleCost :=
            steinerCost_le_of_connectsToSource hH_conn_univ
        _ = 8 := hH_wt
    · calc (8 : ℝ) = steinerCost triangleGraph triangleCost {0} := hv0.symm
        _ ≤ steinerCost triangleGraph triangleCost Finset.univ :=
            steinerCost_mono_set triangleCost_nonneg (Finset.subset_univ _) fun i _ ↦ by
              fin_cases i
              · exact tri_adj_s0.reachable
              · exact tri_adj_s1.reachable
  have hv1 : steinerCost triangleGraph triangleCost {1} = 6 := by
    let H_s1 : SimpleGraph (Option (Fin 2)) := SimpleGraph.fromEdgeSet {s(none, some 1)}
    have h1_le : H_s1 ≤ triangleGraph := by
      intro u v huv
      rw [SimpleGraph.fromEdgeSet_adj] at huv
      rcases Sym2.eq_iff.mp huv.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact tri_adj_s1
      · exact tri_adj_s1.symm
    have h1_edges : H_s1.edgeFinset = {s(none, some 1)} := by
      ext e
      rw [SimpleGraph.mem_edgeFinset]
      simp only [H_s1, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff, Set.mem_singleton_iff,
        Finset.mem_singleton]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by rw [h]; simp⟩⟩
    have h1_upper : steinerCost triangleGraph triangleCost {1} ≤ 6 := by
      calc steinerCost triangleGraph triangleCost {1}
          ≤ SimpleGraph.edgeWeightSum H_s1 triangleCost := by
            refine steinerCost_le_of_connectsToSource ⟨h1_le, fun i hi ↦ ?_⟩
            rw [Finset.mem_singleton.mp hi]
            exact (by simp [H_s1, SimpleGraph.fromEdgeSet_adj] : H_s1.Adj none (some 1)).reachable
        _ = 6 := by
            rw [SimpleGraph.edgeWeightSum_eq_sum_edgeFinset, h1_edges, Finset.sum_singleton]
            norm_num [triangleCost]
    have h1_lower : 6 ≤ steinerCost triangleGraph triangleCost {1} := by
      obtain ⟨H, hH_conn, hH_wt', _⟩ := exists_steinerMinimizer triangleCost_nonneg
        (G := triangleGraph) (S := {1}) (fun i hi ↦ by
          simp only [Finset.mem_singleton] at hi; subst hi; exact tri_adj_s1.reachable)
      rw [← hH_wt', SimpleGraph.edgeWeightSum_eq_sum_edgeFinset]
      obtain ⟨w, _⟩ := (hH_conn.2 1 (Finset.mem_singleton_self 1)).exists_isPath
      cases w with
      | @cons _ b _ hab _ =>
        cases b with
        | none => exact (hab.ne rfl).elim
        | some k =>
          fin_cases k
          · calc (6 : ℝ) ≤ triangleCost s(none, some 0) := by norm_num [triangleCost]
              _ ≤ ∑ e ∈ H.edgeFinset, triangleCost e :=
                  Finset.single_le_sum (fun e _ ↦ triangleCost_nonneg e)
                    (SimpleGraph.mem_edgeFinset.mpr hab)
          · calc (6 : ℝ) ≤ triangleCost s(none, some 1) := by norm_num [triangleCost]
              _ ≤ ∑ e ∈ H.edgeFinset, triangleCost e :=
                  Finset.single_le_sum (fun e _ ↦ triangleCost_nonneg e)
                    (SimpleGraph.mem_edgeFinset.mpr hab)
    exact le_antisymm h1_upper h1_lower
  exact ⟨hv0, hv1, hv_univ⟩

/-- On the cyclic triangle graph, AMCM gives shares `(5, 3)`, violating budget feasibility for
agent `A` (`5 > 3 = B_A`). -/
theorem triangle_amcm_shares :
    (amcmMechanism triangleCost triangleCost_nonneg).costShare triangleProfile 0 = 5 ∧
    (amcmMechanism triangleCost triangleCost_nonneg).costShare triangleProfile 1 = 3 := by
  have hind : inducedGraph triangleProfile = triangleGraph :=
    inducedGraph_ofSimpleGraph triangleGraph
  have hsel : amcmNodeSelect triangleProfile = Finset.univ := by
    ext i
    simp only [mem_amcmNodeSelect_iff, hind, Finset.mem_univ, iff_true]
    fin_cases i
    · exact tri_adj_s0.reachable
    · exact tri_adj_s1.reachable
  obtain ⟨hv0, hv1, hv_univ⟩ := triangle_steiner_values
  have hv_empty : steinerCost triangleGraph triangleCost ∅ = 0 :=
    steinerCost_empty triangleGraph triangleCost_nonneg
  have h01 : ({0, 1} : Finset (Fin 2)) = Finset.univ := by decide
  have h10 : ({1, 0} : Finset (Fin 2)) = Finset.univ := by decide
  have her0 : ((Finset.univ : Finset (Fin 2)).erase 0).powerset = {∅, {1}} := by decide
  have her1 : ((Finset.univ : Finset (Fin 2)).erase 1).powerset = {∅, {0}} := by decide
  have hw0 : shapleyWeight 2 0 = 1 / 2 := by norm_num [shapleyWeight_eq, Nat.factorial]
  have hw1 : shapleyWeight 2 1 = 1 / 2 := by norm_num [shapleyWeight_eq, Nat.factorial]
  refine ⟨?_, ?_⟩
  · rw [amcmMechanism_costShare, amcmCostShare_eq, hsel, CostSharingGame.shapleyScheme_share]
    simp only [Finset.mem_univ, ↓reduceIte, her0, Finset.card_univ, Fintype.card_fin]
    rw [Finset.sum_pair (by decide)]
    simp only [amcmGame_cost, hind, Finset.card_empty, Finset.card_singleton,
      Finset.insert_empty, h01]
    norm_num [hw0, hw1, hv_empty, hv0, hv1, hv_univ]
  · rw [amcmMechanism_costShare, amcmCostShare_eq, hsel, CostSharingGame.shapleyScheme_share]
    simp only [Finset.mem_univ, ↓reduceIte, her1, Finset.card_univ, Fintype.card_fin]
    rw [Finset.sum_pair (by decide)]
    simp only [amcmGame_cost, hind, Finset.card_empty, Finset.card_singleton,
      Finset.insert_empty, h10]
    norm_num [hw0, hw1, hv_empty, hv0, hv1, hv_univ]

theorem triangle_amcm_not_budgetFeasible :
    ¬ (amcmMechanism triangleCost triangleCost_nonneg).IsBudgetFeasible triangleBudget := by
  intro hbf
  have h0 := hbf triangleProfile 0
  rw [triangle_amcm_shares.1] at h0
  norm_num [triangleBudget] at h0

/-- On the cyclic triangle graph, SCSM selects both agents and assigns budget-feasible shares
`x_A = 5/2 ≤ 3` and `x_B = 11/2 ≤ 7` summing to the MST cost `8`. -/
theorem triangle_scsm_shares :
    (scsmMechanism triangleCost triangleCost_nonneg triangleBudget triangleBudget_pos).costShare
        triangleProfile 0 = 5 / 2 ∧
    (scsmMechanism triangleCost triangleCost_nonneg triangleBudget triangleBudget_pos).costShare
        triangleProfile 1 = 11 / 2 := by
  have hind : inducedGraph triangleProfile = triangleGraph :=
    inducedGraph_ofSimpleGraph triangleGraph
  have hsel_univ : scsmNodeSelect triangleCost triangleBudget triangleProfile = Finset.univ := by
    ext i
    rw [scsmNodeSelect_eq, hind, mem_selectionFunction_iff]
    simp only [Finset.mem_univ, iff_true]
    have h1 : BudgetReachable triangleGraph triangleCost triangleBudget Finset.univ (some 1) :=
      .step .source (Finset.mem_univ 1) tri_adj_s1 (by norm_num [triangleCost, triangleBudget])
    fin_cases i
    · exact .step h1 (Finset.mem_univ 0) tri_adj_01.symm
        (by norm_num [triangleCost, triangleBudget])
    · exact h1
  have hsel_0 : selectionFunction triangleGraph triangleCost triangleBudget {0} = ∅ := by
    ext i
    simp only [mem_selectionFunction_iff, Finset.notMem_empty, iff_false]
    intro hreach
    cases hreach with
    | @step a b ha hb hadj hcost =>
      have hi0 : i = 0 := Finset.mem_singleton.mp hb
      subst hi0
      cases a with
      | none => norm_num [triangleCost, triangleBudget] at hcost
      | some k =>
        have hk0 : k = 0 := Finset.mem_singleton.mp ha.mem_of_some
        subst hk0
        exact hadj.ne rfl
  have hsel_1 : selectionFunction triangleGraph triangleCost triangleBudget {1} = {1} := by
    ext i
    simp only [mem_selectionFunction_iff, Finset.mem_singleton]
    refine ⟨fun h ↦ Finset.mem_singleton.mp h.mem_of_some, fun h ↦ ?_⟩
    subst h
    exact .step .source (Finset.mem_singleton_self 1) tri_adj_s1
      (by norm_num [triangleCost, triangleBudget])
  have hmst_1 : mstWeight triangleGraph triangleCost {1} = 6 := by
    have hconn : (inducedOn triangleGraph {1}).Connected :=
      hsel_1 ▸ inducedOn_selectionFunction_connected triangleGraph triangleCost triangleBudget {1}
    classical
    have hedge : (mstTree triangleGraph triangleCost {1}).edgeFinset =
        {s(⟨none, none_mem_withSource {1}⟩,
          ⟨some 1, (some_mem_withSource_iff {1} 1).mpr (Finset.mem_singleton_self 1)⟩)} := by
      have hcard : (mstTree triangleGraph triangleCost {1}).edgeFinset.card = 1 := by
        have h1 :=
          (mstTree_isMST (G := triangleGraph) (c := triangleCost) hconn).1.2.card_edgeFinset
        rw [Fintype.card_coe, card_withSource, Finset.card_singleton] at h1
        omega
      have hsub : (mstTree triangleGraph triangleCost {1}).edgeFinset ⊆
          {s(⟨none, none_mem_withSource {1}⟩,
            ⟨some 1, (some_mem_withSource_iff {1} 1).mpr (Finset.mem_singleton_self 1)⟩)} := by
        intro e he
        induction e using Sym2.ind with
        | _ x y =>
          have hadj := (mstTree_isMST (G := triangleGraph) (c := triangleCost) hconn).1.1
            (SimpleGraph.mem_edgeFinset.mp he)
          have hmem : ∀ z : {u : Option (Fin 2) // u ∈ withSource ({1} : Finset (Fin 2))},
              z = ⟨none, none_mem_withSource {1}⟩ ∨
                z = ⟨some 1,
                  (some_mem_withSource_iff {1} 1).mpr (Finset.mem_singleton_self 1)⟩ := by
            intro ⟨z, hz⟩
            cases z with
            | none => exact .inl rfl
            | some k =>
              have hk : k = 1 := Finset.mem_singleton.mp ((some_mem_withSource_iff {1} k).mp hz)
              subst hk; exact .inr rfl
          rcases hmem x with rfl | rfl <;> rcases hmem y with rfl | rfl
          · exact (hadj.ne rfl).elim
          · exact Finset.mem_singleton_self _
          · rw [Sym2.eq_swap]; exact Finset.mem_singleton_self _
          · exact (hadj.ne rfl).elim
      exact Finset.eq_of_subset_of_card_le hsub (by simp [hcard])
    rw [mstWeight_eq_edgeWeightSum hconn, SimpleGraph.edgeWeightSum_eq_sum_edgeFinset, hedge,
      Finset.sum_singleton, restrictCost_mk]
    norm_num [triangleCost]
  have hmst_univ : mstWeight triangleGraph triangleCost Finset.univ = 8 := by
    have hcomp : amcmNodeSelect triangleProfile = Finset.univ := by
      ext i
      simp only [mem_amcmNodeSelect_iff, hind, Finset.mem_univ, iff_true]
      fin_cases i
      · exact tri_adj_s0.reachable
      · exact tri_adj_s1.reachable
    have h :=
      steinerCost_amcmNodeSelect_eq_mstWeight triangleCost triangleCost_nonneg triangleProfile
    rw [hind, hcomp, triangle_steiner_values.2.2] at h
    exact h.symm
  have hv_empty : scsmValue triangleCost triangleBudget triangleProfile ∅ = 0 :=
    scsmValue_empty _ _ _
  have hv_0 : scsmValue triangleCost triangleBudget triangleProfile {0} = 0 := by
    rw [scsmValue_eq, hind, hsel_0]
    simp
  have hv_1 : scsmValue triangleCost triangleBudget triangleProfile {1} = 1 := by
    rw [scsmValue_eq, hind, hsel_1, Finset.sum_singleton, hmst_1]
    norm_num [triangleBudget]
  have hv_univ : scsmValue triangleCost triangleBudget triangleProfile Finset.univ = 2 := by
    have hsel_u : selectionFunction triangleGraph triangleCost triangleBudget Finset.univ =
        Finset.univ := by
      simpa only [scsmNodeSelect_eq, hind] using hsel_univ
    rw [scsmValue_eq, hind, hsel_u, hmst_univ]
    have hsumB : ∑ i : Fin 2, triangleBudget i = 10 := by
      rw [Fin.sum_univ_two]
      norm_num [triangleBudget]
    linarith
  have h01 : ({0, 1} : Finset (Fin 2)) = Finset.univ := by decide
  have h10 : ({1, 0} : Finset (Fin 2)) = Finset.univ := by decide
  have her0 : ((Finset.univ : Finset (Fin 2)).erase 0).powerset = {∅, {1}} := by decide
  have her1 : ((Finset.univ : Finset (Fin 2)).erase 1).powerset = {∅, {0}} := by decide
  have hw0 : shapleyWeight 2 0 = 1 / 2 := by norm_num [shapleyWeight_eq, Nat.factorial]
  have hw1 : shapleyWeight 2 1 = 1 / 2 := by norm_num [shapleyWeight_eq, Nat.factorial]
  have h0_mem : (0 : Fin 2) ∈ scsmNodeSelect triangleCost triangleBudget triangleProfile := by
    rw [hsel_univ]; exact Finset.mem_univ 0
  have h1_mem : (1 : Fin 2) ∈ scsmNodeSelect triangleCost triangleBudget triangleProfile := by
    rw [hsel_univ]; exact Finset.mem_univ 1
  refine ⟨?_, ?_⟩
  · rw [scsmMechanism_costShare, scsmCostShare_of_mem h0_mem, scsmSavingShare_eq, hsel_univ,
      CostSharingGame.shapleyScheme_share]
    simp only [Finset.mem_univ, ↓reduceIte, her0, Finset.card_univ, Fintype.card_fin]
    rw [Finset.sum_pair (by decide)]
    simp only [scsmGame_cost, Finset.card_empty, Finset.card_singleton, Finset.insert_empty, h01]
    norm_num [triangleBudget, hw0, hw1, hv_empty, hv_0, hv_1, hv_univ]
  · rw [scsmMechanism_costShare, scsmCostShare_of_mem h1_mem, scsmSavingShare_eq, hsel_univ,
      CostSharingGame.shapleyScheme_share]
    simp only [Finset.mem_univ, ↓reduceIte, her1, Finset.card_univ, Fintype.card_fin]
    rw [Finset.sum_pair (by decide)]
    simp only [scsmGame_cost, Finset.card_empty, Finset.card_singleton, Finset.insert_empty, h10]
    norm_num [triangleBudget, hw0, hw1, hv_empty, hv_0, hv_1, hv_univ]

end Papers.arxiv_2311_08911
