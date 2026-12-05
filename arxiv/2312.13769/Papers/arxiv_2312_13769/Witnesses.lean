module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Volker Turau, "Counting Problems in Trees,
   with Applications to Fixed Points of Cellular Automata", arXiv:2312.13769,
   https://arxiv.org/abs/2312.13769. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_13769.Algorithm
public import Papers.arxiv_2312_13769.FixedPointBounds
public import Papers.arxiv_2312_13769.FixedPointSpecial
public import Papers.arxiv_2312_13769.PureCycleSpecial

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases

/-!
# Non-Degenerate Joint-Hypothesis Witnesses and Appendix A Worked Example

Concrete, non-degenerate intended-domain witnesses verifying joint hypothesis satisfiability and
exact numerical agreement across the main results of Turau (`arXiv:2312.13769`):
- **Appendix A worked example (`fig:compFix_App`, `main.tex:1442-1478`)**: 14-vertex tree with 8
  inner vertices (`appendixATree`), confirming `countFixedPointsM 14 appendixAAdj = 62`
  and `|F_M(T)| = 62` under both minority and majority rules via **Theorem 1**.
- **Theorem 2 & Section 4.1 (`treeNDH 10 6 3`, `spider12Graph`)**: non-degenerate joint witnesses
  for `theorem2_fixedPoint_bounds`, `lem_nDh`, `lem_special1`, and `lem_fix_sharp`.
- **Theorem 3 & Section 5.1 (`combTree 10 5` = $H_{10}$, `pureStarGraph 8 5`, `doubleStar8`)**:
  non-degenerate sharp witnesses for `theorem3_pureTwoCycle_bounds`, `lem_pureDiam`,
  `lem_pure_large_maxDegree`, and `lem_pureB3` (with $\delta_T = 4$).
-/

public section

namespace Papers.arxiv_2312_13769

open SimpleGraph
open Cslib.Algorithms.Lean

/-! ### Part 1: Appendix A Worked Example (`main.tex:1442-1478`, $|F_M(T)| = 62$) -/

/-- Explicit adjacency lists for the 14-vertex tree (8 inner nodes `0..7` and 6 leaves `8..13`)
from Appendix A (`fig:compFix_App`, `main.tex:1442-1478`). -/
@[expose]
def appendixAAdj : Fin 14 → List (Fin 14)
  | ⟨0, _⟩ => [1, 4, 7, 8]
  | ⟨1, _⟩ => [0, 9]
  | ⟨2, _⟩ => [4, 10]
  | ⟨3, _⟩ => [4, 11]
  | ⟨4, _⟩ => [0, 2, 3]
  | ⟨5, _⟩ => [7, 12]
  | ⟨6, _⟩ => [7, 13]
  | ⟨7, _⟩ => [0, 5, 6]
  | ⟨8, _⟩ => [0]
  | ⟨9, _⟩ => [1]
  | ⟨10, _⟩ => [2]
  | ⟨11, _⟩ => [3]
  | ⟨12, _⟩ => [5]
  | ⟨13, _⟩ => [6]

/-- The 14-vertex tree of Appendix A (`fig:compFix_App`, `main.tex:1442-1478`), realizing the exact
DP table `W` with $w(T_4, 2) = 8$, $w(T_7, 2) = 31$, and $|\mathcal{F}_{\mathcal{M}}(T)| = 62$. -/
@[expose]
def appendixATree : SimpleGraph (Fin 14) where
  Adj u v := v ∈ appendixAAdj u
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance instDecidableRelAppendixATreeAdj : DecidableRel appendixATree.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (v ∈ appendixAAdj u))

/-- `appendixATree` is a valid tree on 14 vertices. -/
theorem isTree_appendixATree : appendixATree.IsTree := by
  have : Nonempty (Fin 14) := ⟨0⟩
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨⟨fun u v ↦ ?_⟩, ?_⟩
  · have h0 : ∀ x : Fin 14, appendixATree.Reachable 0 x := fun x ↦ by
      fin_cases x
      · exact Reachable.rfl
      · exact Adj.reachable (by decide : appendixATree.Adj 0 1)
      · exact (Adj.reachable (by decide : appendixATree.Adj 0 4)).trans
          (Adj.reachable (by decide : appendixATree.Adj 4 2))
      · exact (Adj.reachable (by decide : appendixATree.Adj 0 4)).trans
          (Adj.reachable (by decide : appendixATree.Adj 4 3))
      · exact Adj.reachable (by decide : appendixATree.Adj 0 4)
      · exact (Adj.reachable (by decide : appendixATree.Adj 0 7)).trans
          (Adj.reachable (by decide : appendixATree.Adj 7 5))
      · exact (Adj.reachable (by decide : appendixATree.Adj 0 7)).trans
          (Adj.reachable (by decide : appendixATree.Adj 7 6))
      · exact Adj.reachable (by decide : appendixATree.Adj 0 7)
      · exact Adj.reachable (by decide : appendixATree.Adj 0 8)
      · exact (Adj.reachable (by decide : appendixATree.Adj 0 1)).trans
          (Adj.reachable (by decide : appendixATree.Adj 1 9))
      · exact (Adj.reachable (by decide : appendixATree.Adj 0 4)).trans
          ((Adj.reachable (by decide : appendixATree.Adj 4 2)).trans
            (Adj.reachable (by decide : appendixATree.Adj 2 10)))
      · exact (Adj.reachable (by decide : appendixATree.Adj 0 4)).trans
          ((Adj.reachable (by decide : appendixATree.Adj 4 3)).trans
            (Adj.reachable (by decide : appendixATree.Adj 3 11)))
      · exact (Adj.reachable (by decide : appendixATree.Adj 0 7)).trans
          ((Adj.reachable (by decide : appendixATree.Adj 7 5)).trans
            (Adj.reachable (by decide : appendixATree.Adj 5 12)))
      · exact (Adj.reachable (by decide : appendixATree.Adj 0 7)).trans
          ((Adj.reachable (by decide : appendixATree.Adj 7 6)).trans
            (Adj.reachable (by decide : appendixATree.Adj 6 13)))
    exact (h0 u).symm.trans (h0 v)
  · rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin]
    have hcardE : Fintype.card appendixATree.edgeSet = appendixATree.edgeFinset.card := by
      convert Fintype.card_coe appendixATree.edgeFinset using 1
      refine Fintype.card_congr
        ⟨fun e ↦ ⟨e.val, SimpleGraph.mem_edgeFinset.mpr e.prop⟩,
         fun e ↦ ⟨e.val, SimpleGraph.mem_edgeFinset.mp e.prop⟩,
         fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [hcardE]
    have h13 : appendixATree.edgeFinset.card = 13 := by decide
    omega

/-- `appendixAAdj` is a valid adjacency list representation of `appendixATree`. -/
theorem isValidAdjList_appendixA : IsValidAdjList appendixATree appendixAAdj := by
  rw [isValidAdjList_iff]
  intro u
  exact ⟨by fin_cases u <;> decide, fun _ ↦ Iff.rfl⟩

/-- Non-degenerate joint witness for **Theorem 1** (`theorem1_counting_algorithm`) and the
**Appendix A worked example** (`main.tex:1442-1478`): Algorithm 1 computes exactly `62` fixed
points and `6` pure 2-cycles on `appendixATree` (matching `|fixedPoints|` and `|pureTwoCycles|`
for both minority and majority rules) within the $6(n \Delta + 1)$ step bound. -/
theorem appendixA_theorem1_witness (r : Rule) :
    (countFixedPointsM 14 appendixAAdj).ret = 62 ∧
    (fixedPoints appendixATree r).card = 62 ∧
    (countPureTwoCyclesM 14 appendixAAdj).ret = 6 ∧
    (pureTwoCycles appendixATree r).card = 6 ∧
    (countFixedPointsM 14 appendixAAdj).time ≤ 6 * (14 * appendixATree.maxDegree + 1) ∧
    (countPureTwoCyclesM 14 appendixAAdj).time ≤ 6 * (14 * appendixATree.maxDegree + 1) := by
  have h1 := theorem1_counting_algorithm isTree_appendixATree isValidAdjList_appendixA r
  have hIV : (List.finRange 14).filter (fun v ↦ 2 ≤ (appendixAAdj v).length) =
      [0, 1, 2, 3, 4, 5, 6, 7] := by decide
  have hrt : (buildTreeM appendixAAdj (fun v ↦ decide (2 ≤ (appendixAAdj v).length))
      14 none 0).ret =
      .node 0 [.node 1 [], .node 4 [.node 2 [], .node 3 []], .node 7 [.node 5 [], .node 6 []]] := by
    simp [buildTreeM_succ_ret, buildForestM_nil_ret, buildForestM_cons_ret, appendixAAdj]
  have hBFix : (List.finRange 14).foldl (fun acc v ↦ max acc ((appendixAAdj v).length / 2)) 0 =
      2 := by decide
  have hBPure : (List.finRange 14).foldl
      (fun acc v ↦ max acc (((appendixAAdj v).length - 1) / 2)) 0 = 1 := by decide
  have hfix : (countFixedPointsM 14 appendixAAdj).ret = 62 := by
    rw [countFixedPointsM_ret_of_cons hIV, hrt, hBFix]
    simp [algoRunTreeM_node_ret, algoFoldChildrenM_nil_ret, algoFoldChildrenM_cons_ret,
      algoCombineRowM_ret, RootedTree.root_node, appendixAAdj]
  have hpure : (countPureTwoCyclesM 14 appendixAAdj).ret = 6 := by
    rw [countPureTwoCyclesM_ret_of_cons hIV, hrt, hBPure]
    simp [algoRunTreeM_node_ret, algoFoldChildrenM_nil_ret, algoFoldChildrenM_cons_ret,
      algoCombineRowM_ret, RootedTree.root_node, appendixAAdj]
  exact ⟨hfix, h1.1.symm.trans hfix, hpure, h1.2.1.symm.trans hpure, h1.2.2.1, h1.2.2.2⟩

/-! ### Part 2: Non-Degenerate Witnesses for Theorem 2 and Section 4.1 -/

/-- Non-degenerate joint witness for **Theorem 2** (`theorem2_fixedPoint_bounds`) and **Lemma
`lem:nDh`** on the 10-vertex tree $T_{10, 6, 3}$ (`|E_fix| = 20`, `|F_M| = 40`). -/
theorem theorem2_and_lem_nDh_witness (r : Rule) :
    (treeNDH 10 6 3).IsTree ∧
    (eFix (treeNDH 10 6 3)).card = 20 ∧
    (fixedPoints (treeNDH 10 6 3) r).card = 40 ∧
    max (2 ^ ((innerCountOfLeafPruned (treeNDH 10 6 3) + 1) / 2 + 1))
        (2 * Nat.fib (treeNDH 10 6 3).diam) ≤ 40 ∧
    40 ≤ min (2 ^ (10 - (treeNDH 10 6 3).maxDegree))
        (2 * Nat.fib (10 - ((treeNDH 10 6 3).maxDegree + 1) / 2)) := by
  have hT : (treeNDH 10 6 3).IsTree := isTree_treeNDH (by omega) (by omega)
  have hefix : (eFix (treeNDH 10 6 3)).card = 20 := by
    rw [lem_nDh (n := 10) (D := 6) (h := 3) (by omega) (by omega) (by omega)]
    decide
  have hfp : (fixedPoints (treeNDH 10 6 3) r).card = 40 := by
    rw [card_fixedPoints_eq_two_mul_card_eFix hT r, hefix]
  have h2 := theorem2_fixedPoint_bounds hT r
  rw [hfp, Fintype.card_fin] at h2
  exact ⟨hT, hefix, hfp, h2.1, h2.2.2⟩

/-- Non-degenerate sharp witnesses for **Lemma `lem:special1`** (`n = 7, Δ = 4`) and **Lemma
`lem:fix_sharp`** (`n = 10, Δ = 5`). -/
theorem lem_special1_and_fix_sharp_witness :
    ((spider12Graph 7 4).IsTree ∧ (spider12Graph 7 4).maxDegree = 4 ∧
      (eFix (spider12Graph 7 4)).card = 4) ∧
    ((spider12Graph 10 5).IsTree ∧ (spider12Graph 10 5).maxDegree = 5 ∧
      (eFix (spider12Graph 10 5)).card = 11) := by
  have h1 := spider12Graph_spec (n := 7) (Δ := 4) (by omega) (by omega) (by omega)
  have h2 := spider12Graph_spec (n := 10) (Δ := 5) (by omega) (by omega) (by omega)
  refine ⟨⟨h1.1, h1.2.1, ?_⟩, ⟨h2.1, h2.2.1, ?_⟩⟩
  · rw [h1.2.2]; decide
  · rw [h2.2.2]; decide

/-! ### Part 3: Non-Degenerate Witnesses for Theorem 3 and Section 5.1 -/

/-- Non-degenerate sharp witness for **Theorem 3** (`theorem3_pureTwoCycle_bounds`) and **Lemma
`lem:pureDiam`** on the 10-vertex comb tree $H_{10} = \mathrm{combTree}(10, 5)$ (Fig. `fig:kamm`),
which has diameter $5$, $|E_{pure}(H_{10})| = \mathbb{F}_5 = 5$, and
$|\mathcal{P}_{\mathcal{M}}(H_{10})| = 10$. -/
theorem theorem3_and_pureDiam_witness_H10 (r : Rule) :
    (combTree 10 5).IsTree ∧
    (combTree 10 5).diam = 5 ∧
    (ePure (combTree 10 5)).card = 5 ∧
    (pureTwoCycles (combTree 10 5) r).card = 10 ∧
    (pureTwoCycles (combTree 10 5) r).card ≤
      min (2 ^ (10 - (combTree 10 5).maxDegree)) (2 * Nat.fib (10 / 2)) := by
  obtain ⟨hT, hdiam, hePure, hPure⟩ := card_pureTwoCycles_combTree_even (D := 5) (by omega) r
  have h3 := theorem3_pureTwoCycle_bounds hT r
  rw [Fintype.card_fin] at h3
  have hfib5 : Nat.fib 5 = 5 := by decide
  rw [hfib5] at hePure hPure
  exact ⟨hT, hdiam, hePure, hPure, h3⟩

/-- Non-degenerate sharp witness for the unlabeled large-maximum-degree Lemma (`main.tex:1281-1286`)
on `pureStarGraph 8 5` ($n = 8, \Delta = 5 < 2 \Delta + 1$, $|E_{pure}| = 2$). -/
theorem lem_pure_large_maxDegree_witness :
    (pureStarGraph 8 5).IsTree ∧
    (pureStarGraph 8 5).maxDegree = 5 ∧
    (ePure (pureStarGraph 8 5)).card = 2 := by
  have h := lem_pure_large_maxDegree_sharp (n := 8) (Δ := 5) (by omega) (by omega) (by omega)
  exact ⟨h.1, h.2.1, by simpa using h.2.2⟩

/-- Explicit adjacency lists for the 8-vertex double-star tree (`doubleStar8`): two adjacent
degree-4 centers `0, 1`, each with three leaf neighbors (`2, 3, 4` and `5, 6, 7`). -/
@[expose]
def doubleStar8Adj : Fin 8 → List (Fin 8)
  | ⟨0, _⟩ => [1, 2, 3, 4]
  | ⟨1, _⟩ => [0, 5, 6, 7]
  | ⟨2, _⟩ => [0]
  | ⟨3, _⟩ => [0]
  | ⟨4, _⟩ => [0]
  | ⟨5, _⟩ => [1]
  | ⟨6, _⟩ => [1]
  | ⟨7, _⟩ => [1]

/-- The 8-vertex double-star tree with $\Delta = \delta_T = 4$ and $n' = 8$, witnessing sharpness
of **Lemma `lem:pureB3`** (`main.tex:1302-1305`) in the $\delta_T \ge 4$ regime
(`main.tex:1321`). -/
@[expose]
def doubleStar8 : SimpleGraph (Fin 8) where
  Adj u v := v ∈ doubleStar8Adj u
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance instDecidableRelDoubleStar8Adj : DecidableRel doubleStar8.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (v ∈ doubleStar8Adj u))

/-- Non-degenerate sharp witness for **Lemma `lem:pureB3`** (`lem_pureB3`) on `doubleStar8`:
$\Delta = \delta_T = 4$, $n' = 8$, and $|E_{pure}| = 2 = 2^{(8 - 2)/(4 - 1) - 1}$. -/
theorem lem_pureB3_witness :
    doubleStar8.IsTree ∧
    doubleStar8.maxDegree = 4 ∧
    minHighDeg doubleStar8 = 4 ∧
    Fintype.card (DegNeTwoVert doubleStar8) = 8 ∧
    (ePure doubleStar8).card = 2 ∧
    (ePure doubleStar8).card ≤
      2 ^ ((Fintype.card (DegNeTwoVert doubleStar8) - 2) / (minHighDeg doubleStar8 - 1) - 1) := by
  have hT : doubleStar8.IsTree := by
    have : Nonempty (Fin 8) := ⟨0⟩
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨⟨fun u v ↦ ?_⟩, ?_⟩
    · have h0 : ∀ x : Fin 8, doubleStar8.Reachable 0 x := fun x ↦ by
        fin_cases x
        · exact Reachable.rfl
        · exact Adj.reachable (by decide : doubleStar8.Adj 0 1)
        · exact Adj.reachable (by decide : doubleStar8.Adj 0 2)
        · exact Adj.reachable (by decide : doubleStar8.Adj 0 3)
        · exact Adj.reachable (by decide : doubleStar8.Adj 0 4)
        · exact (Adj.reachable (by decide : doubleStar8.Adj 0 1)).trans
            (Adj.reachable (by decide : doubleStar8.Adj 1 5))
        · exact (Adj.reachable (by decide : doubleStar8.Adj 0 1)).trans
            (Adj.reachable (by decide : doubleStar8.Adj 1 6))
        · exact (Adj.reachable (by decide : doubleStar8.Adj 0 1)).trans
            (Adj.reachable (by decide : doubleStar8.Adj 1 7))
      exact (h0 u).symm.trans (h0 v)
    · rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin]
      have hcardE : Fintype.card doubleStar8.edgeSet = doubleStar8.edgeFinset.card := by
        convert Fintype.card_coe doubleStar8.edgeFinset using 1
        refine Fintype.card_congr
          ⟨fun e ↦ ⟨e.val, SimpleGraph.mem_edgeFinset.mpr e.prop⟩,
           fun e ↦ ⟨e.val, SimpleGraph.mem_edgeFinset.mp e.prop⟩,
           fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [hcardE]
      have h7 : doubleStar8.edgeFinset.card = 7 := by decide
      omega
  have hmax : doubleStar8.maxDegree = 4 := by decide
  have hmin : minHighDeg doubleStar8 = 4 := by decide
  have hn' : Fintype.card (DegNeTwoVert doubleStar8) = 8 := by decide
  have hadj : IsValidAdjList doubleStar8 doubleStar8Adj := by
    rw [isValidAdjList_iff]
    intro u
    exact ⟨by fin_cases u <;> decide, fun _ ↦ Iff.rfl⟩
  have hePure : (ePure doubleStar8).card = 2 := by
    have h1 := (theorem1_counting_algorithm hT hadj .minority).2.1
    rw [card_pureTwoCycles_eq_two_mul_card_ePure hT .minority] at h1
    have hIV : (List.finRange 8).filter (fun v ↦ 2 ≤ (doubleStar8Adj v).length) = [0, 1] := by
      decide
    have hrt : (buildTreeM doubleStar8Adj (fun v ↦ decide (2 ≤ (doubleStar8Adj v).length))
        8 none 0).ret = .node 0 [.node 1 []] := by
      simp [buildTreeM_succ_ret, buildForestM_nil_ret, buildForestM_cons_ret, doubleStar8Adj]
    have hBPure : (List.finRange 8).foldl
        (fun acc v ↦ max acc (((doubleStar8Adj v).length - 1) / 2)) 0 = 1 := by decide
    have h4 : (countPureTwoCyclesM 8 doubleStar8Adj).ret = 4 := by
      rw [countPureTwoCyclesM_ret_of_cons hIV, hrt, hBPure]
      simp [algoRunTreeM_node_ret, algoFoldChildrenM_nil_ret, algoFoldChildrenM_cons_ret,
        algoCombineRowM_ret, RootedTree.root_node, doubleStar8Adj]
    omega
  exact ⟨hT, hmax, hmin, hn', hePure, lem_pureB3 hT (by omega)⟩

end Papers.arxiv_2312_13769
