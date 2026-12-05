module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hriday G, Pranav Saikiran Sista, Apurba
   Das, "Efficient Batch Dynamic Graphlet Counting", arXiv:2308.14493,
   https://arxiv.org/abs/2308.14493. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_14493.FullyDynamic

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases

/-!
# Intended-Domain Non-Vacuity and Hypothesis-Sharpness Witnesses

This module constructs concrete, non-degenerate finite graphs on `Fin 8` and `Fin 4` certifying:
1. **Joint non-vacuity and strict locality for Algorithm 1 (`IGC`) / Lemma 1**: on an 8-vertex
   graph consisting of a 3-path on `{0, 1, 2, 3}` and a disjoint 4-clique on `{4, 5, 6, 7}`,
   adding a 2-edge batch `{s(0, 3), s(0, 2)}` satisfies `Disjoint G.edgeSet B`, visits strictly
   fewer than all vertices (`4 ∉ (incGraphA G B 3).verts`), subsumes the 3-path (delta `-1`),
   creates a diamond (delta `+1`), and leaves the remote 4-clique untouched.
2. **Joint non-vacuity and strict locality for Algorithm 2 (`FDGC`) / Lemma 2**: on the resulting
   8-vertex graph (diamond + remote 4-clique), simultaneously adding `{s(1, 3)}` and deleting
   `{s(0, 1), s(2, 3)}` satisfies `DynamicBatch.ValidFor`, visits strictly fewer than all vertices
   (`4 ∉ (fdGraphA G A D 3).verts`), destroys the diamond (delta `-1`), creates a 4-cycle
   (delta `+1`), and leaves the remote 4-clique untouched.
3. **Hypothesis sharpness**: concrete counterexamples on `Fin 4` proving that omitting
   `Disjoint G.edgeSet A` (re-adding an existing edge) falsifies both Lemma 1 and Lemma 2, and
   omitting `D ⊆ G.edgeSet` (deleting a non-existent edge) falsifies Lemma 2.

## Main results

- `Papers.arxiv_2308_14493.igc_nonvacuity_witness`
- `Papers.arxiv_2308_14493.fdgc_nonvacuity_witness`
- `Papers.arxiv_2308_14493.lemma1_sharpness_existing_edge`
- `Papers.arxiv_2308_14493.lemma2_sharpness_missing_deleted_edge`
-/

public section

namespace Papers.arxiv_2308_14493

open SimpleGraph

/-! ### 1. Non-Degenerate Two-Component Graph on `Fin 8` -/

/-- Edge set of the witness base graph on `Fin 8`: a 3-path on `{0, 1, 2, 3}` disjoint from a
4-clique on `{4, 5, 6, 7}`. -/
@[expose]
def witnessBaseEdges : Finset (Sym2 (Fin 8)) :=
  {s(0, 1), s(1, 2), s(2, 3),
   s(4, 5), s(4, 6), s(4, 7), s(5, 6), s(5, 7), s(6, 7)}

/-- Witness base graph on `Fin 8` (`P_4 ⊔ K_4`). -/
@[expose]
def witnessBaseGraph : SimpleGraph (Fin 8) :=
  SimpleGraph.fromEdgeSet (witnessBaseEdges : Set (Sym2 (Fin 8)))

/-- Decidable adjacency for `witnessBaseGraph`. -/
instance instDecidableRelWitnessBaseGraph : DecidableRel witnessBaseGraph.Adj := fun u v ↦
  decidable_of_iff (s(u, v) ∈ witnessBaseEdges ∧ u ≠ v)
    (SimpleGraph.fromEdgeSet_adj (witnessBaseEdges : Set (Sym2 (Fin 8)))).symm

/-- Incremental batch on `Fin 8`: adds `{s(0, 3), s(0, 2)}` to transform the 3-path on
`{0, 1, 2, 3}` into a diamond. -/
@[expose]
def witnessIncBatch : Finset (Sym2 (Fin 8)) :=
  {s(0, 3), s(0, 2)}

/-- Fully dynamic batch on `Fin 8`: simultaneously adds `{s(1, 3)}` and deletes
`{s(0, 1), s(2, 3)}` to transform the diamond on `{0, 1, 2, 3}` into a 4-cycle. -/
@[expose]
def witnessFdBatch : DynamicBatchFin (Fin 8) where
  add := {s(1, 3)}
  del := {s(0, 1), s(2, 3)}

private lemma witnessBase_disjoint_incBatch :
    Disjoint witnessBaseGraph.edgeSet (witnessIncBatch : Set (Sym2 (Fin 8))) := by
  rw [Set.disjoint_left]
  intro e heG heB
  revert e heG heB
  refine Sym2.ind fun u v hG hB ↦ ?_
  have hG' : s(u, v) ∈ witnessBaseEdges ∧ u ≠ v := by
    simpa [witnessBaseGraph, SimpleGraph.mem_edgeSet, SimpleGraph.fromEdgeSet_adj] using hG
  have hB' : s(u, v) ∈ witnessIncBatch := hB
  revert u v hG' hB'
  decide

private lemma witness_after_inc_valid_fd :
    witnessFdBatch.toDynamicBatch.ValidFor
      (applyAdd witnessBaseGraph (witnessIncBatch : Set (Sym2 (Fin 8)))) := by
  rw [DynamicBatch.validFor_iff]
  refine ⟨?_, ?_⟩
  · rw [Set.disjoint_left]
    intro e heG heA
    revert e heG heA
    refine Sym2.ind fun u v hG hA ↦ ?_
    have hG' : (s(u, v) ∈ witnessBaseEdges ∧ u ≠ v) ∨ (s(u, v) ∈ witnessIncBatch ∧ u ≠ v) := by
      simpa [applyAdd_adj, witnessBaseGraph, SimpleGraph.mem_edgeSet,
        SimpleGraph.fromEdgeSet_adj] using hG
    have hA' : s(u, v) ∈ witnessFdBatch.add := hA
    clear hG hA
    revert u v hG' hA'
    decide
  · intro e heD
    revert e heD
    refine Sym2.ind fun u v hD ↦ ?_
    have hD' : s(u, v) ∈ witnessFdBatch.del := hD
    have hres : (s(u, v) ∈ witnessBaseEdges ∧ u ≠ v) ∨ (s(u, v) ∈ witnessIncBatch ∧ u ≠ v) := by
      clear hD
      revert u v hD'
      decide
    simpa [applyAdd_adj, witnessBaseGraph, SimpleGraph.mem_edgeSet,
      SimpleGraph.fromEdgeSet_adj] using hres

private lemma witness_remote_not_mem_incVerts :
    (4 : Fin 8) ∉ (incGraphA witnessBaseGraph (witnessIncBatch : Set (Sym2 (Fin 8))) 3).verts := by
  rw [← coe_igcVerts_eq_incGraphA_verts]
  change (4 : Fin 8) ∉ localVertsFinset
    (applyAdd witnessBaseGraph (witnessIncBatch : Set (Sym2 (Fin 8)))) witnessIncBatch 3
  decide

private lemma witness_remote_not_mem_fdVerts :
    (4 : Fin 8) ∉ (fdGraphA
      (applyAdd witnessBaseGraph (witnessIncBatch : Set (Sym2 (Fin 8))))
      (witnessFdBatch.add : Set (Sym2 (Fin 8)))
      (witnessFdBatch.del : Set (Sym2 (Fin 8))) 3).verts := by
  rw [← coe_fdgcVerts_eq_fdGraphA_verts]
  change (4 : Fin 8) ∉ localVertsFinset
    (applyAdd witnessBaseGraph (witnessIncBatch : Set (Sym2 (Fin 8))))
    (witnessFdBatch.add ∪ witnessFdBatch.del) 3
  decide

/-- **Joint non-vacuity and strict locality witness for Algorithm 1 (`IGC`) and Lemma 1**:
on the 8-vertex graph `P_4 ⊔ K_4`, adding the 2-edge batch `{s(0, 3), s(0, 2)}` satisfies
`Disjoint G.edgeSet B`, excludes vertex `4` from `(incGraphA G B 3).verts`, updates
`path3 : 1 → 0`, `diamond : 0 → 1`, and preserves `clique4 : 1 → 1` via `igcStep`. -/
theorem igc_nonvacuity_witness :
    Disjoint witnessBaseGraph.edgeSet (witnessIncBatch : Set (Sym2 (Fin 8))) ∧
    (4 : Fin 8) ∉
      (incGraphA witnessBaseGraph (witnessIncBatch : Set (Sym2 (Fin 8))) 3).verts ∧
    graphlet4FreqInt witnessBaseGraph .path3 = 1 ∧
    graphlet4FreqInt witnessBaseGraph .diamond = 0 ∧
    graphlet4FreqInt witnessBaseGraph .clique4 = 1 ∧
    igcStep witnessBaseGraph (pgdInt witnessBaseGraph) witnessIncBatch .path3 = 0 ∧
    igcStep witnessBaseGraph (pgdInt witnessBaseGraph) witnessIncBatch .diamond = 1 ∧
    igcStep witnessBaseGraph (pgdInt witnessBaseGraph) witnessIncBatch .clique4 = 1 := by
  have hbase :
      pgdInt witnessBaseGraph .path3 = 1 ∧
      pgdInt witnessBaseGraph .diamond = 0 ∧
      pgdInt witnessBaseGraph .clique4 = 1 := by
    decide
  have hstep :
      igcStep witnessBaseGraph (pgdInt witnessBaseGraph) witnessIncBatch .path3 = 0 ∧
      igcStep witnessBaseGraph (pgdInt witnessBaseGraph) witnessIncBatch .diamond = 1 ∧
      igcStep witnessBaseGraph (pgdInt witnessBaseGraph) witnessIncBatch .clique4 = 1 := by
    decide
  refine ⟨witnessBase_disjoint_incBatch, witness_remote_not_mem_incVerts, ?_, ?_, ?_,
    hstep.1, hstep.2.1, hstep.2.2⟩
  · rw [← pgdInt_eq_graphlet4FreqInt]; exact hbase.1
  · rw [← pgdInt_eq_graphlet4FreqInt]; exact hbase.2.1
  · rw [← pgdInt_eq_graphlet4FreqInt]; exact hbase.2.2

/-- **Joint non-vacuity and strict locality witness for Algorithm 2 (`FDGC`) and Lemma 2**:
starting from the 8-vertex graph `diamond ⊔ K_4`, the mixed batch adding `{s(1, 3)}` and
deleting `{s(0, 1), s(2, 3)}` is valid, excludes vertex `4` from `(fdGraphA G A D 3).verts`,
updates `diamond : 1 → 0`, `cycle4 : 0 → 1`, and preserves `clique4 : 1 → 1` via `fdgcStep`. -/
theorem fdgc_nonvacuity_witness :
    let G₁ := applyAdd witnessBaseGraph (witnessIncBatch : Set (Sym2 (Fin 8)))
    witnessFdBatch.toDynamicBatch.ValidFor G₁ ∧
    witnessFdBatch.add.Nonempty ∧
    witnessFdBatch.del.Nonempty ∧
    (4 : Fin 8) ∉ (fdGraphA G₁ (witnessFdBatch.add : Set (Sym2 (Fin 8)))
      (witnessFdBatch.del : Set (Sym2 (Fin 8))) 3).verts ∧
    graphlet4FreqInt G₁ .diamond = 1 ∧
    graphlet4FreqInt G₁ .cycle4 = 0 ∧
    graphlet4FreqInt G₁ .clique4 = 1 ∧
    fdgcStep G₁ (pgdInt G₁) witnessFdBatch .diamond = 0 ∧
    fdgcStep G₁ (pgdInt G₁) witnessFdBatch .cycle4 = 1 ∧
    fdgcStep G₁ (pgdInt G₁) witnessFdBatch .clique4 = 1 := by
  let G₁ := applyAdd witnessBaseGraph (witnessIncBatch : Set (Sym2 (Fin 8)))
  have hg1 :
      pgdInt G₁ .diamond = 1 ∧
      pgdInt G₁ .cycle4 = 0 ∧
      pgdInt G₁ .clique4 = 1 := by
    decide
  have hstep :
      fdgcStep G₁ (pgdInt G₁) witnessFdBatch .diamond = 0 ∧
      fdgcStep G₁ (pgdInt G₁) witnessFdBatch .cycle4 = 1 ∧
      fdgcStep G₁ (pgdInt G₁) witnessFdBatch .clique4 = 1 := by
    decide
  refine ⟨witness_after_inc_valid_fd, ⟨s(1, 3), by simp [witnessFdBatch]⟩,
    ⟨s(0, 1), by simp [witnessFdBatch]⟩, witness_remote_not_mem_fdVerts, ?_, ?_, ?_,
    hstep.1, hstep.2.1, hstep.2.2⟩
  · rw [← pgdInt_eq_graphlet4FreqInt]; exact hg1.1
  · rw [← pgdInt_eq_graphlet4FreqInt]; exact hg1.2.1
  · rw [← pgdInt_eq_graphlet4FreqInt]; exact hg1.2.2

/-! ### 2. Hypothesis-Sharpness Witnesses -/

/-- **Hypothesis sharpness (`Disjoint G.edgeSet B`)**: re-adding an existing edge `s(0, 1)` to
`pathGraph 4` falsifies Lemma 1's update formula (the true count stays `1`, while `F_4 + C_a - C_b`
gives `2`). -/
theorem lemma1_sharpness_existing_edge :
    let G := Graphlet4.path3.toSimpleGraph
    let B : Finset (Sym2 (Fin 4)) := {s(0, 1)}
    ¬Disjoint G.edgeSet (B : Set (Sym2 (Fin 4))) ∧
    graphlet4FreqInt (applyAdd G (B : Set (Sym2 (Fin 4)))) .path3 ≠
      graphlet4FreqInt G .path3 +
        graphlet4FreqInt (incGraphA G (B : Set (Sym2 (Fin 4))) 3).coe .path3 -
        graphlet4FreqInt (incGraphB G (B : Set (Sym2 (Fin 4))) 3).coe .path3 := by
  let G := Graphlet4.path3.toSimpleGraph
  let B : Finset (Sym2 (Fin 4)) := {s(0, 1)}
  have hnotdisj : ¬Disjoint G.edgeSet (B : Set (Sym2 (Fin 4))) := by
    intro hd
    have hG : s(0, 1) ∈ G.edgeSet := by
      change G.Adj 0 1
      decide
    have hB : s(0, 1) ∈ (B : Set (Sym2 (Fin 4))) := by simp [B]
    exact Set.disjoint_left.mp hd hG hB
  have hA : graphlet4FreqInt (incGraphA G (B : Set (Sym2 (Fin 4))) 3).coe .path3 =
      pgdInt (igcGraphA G B) .path3 := by
    rw [pgdInt_eq_graphlet4FreqInt]
    simp only [graphlet4FreqInt_eq]
    exact congrArg Nat.cast (graphlet4Freq_congr (igcGraphAIso G B) .path3).symm
  have hB' : graphlet4FreqInt (incGraphB G (B : Set (Sym2 (Fin 4))) 3).coe .path3 =
      pgdInt (igcGraphB G B) .path3 := by
    rw [pgdInt_eq_graphlet4FreqInt]
    simp only [graphlet4FreqInt_eq]
    exact congrArg Nat.cast (graphlet4Freq_congr (igcGraphBIso G B) .path3).symm
  have hvals :
      pgdInt (applyAdd G (B : Set (Sym2 (Fin 4)))) .path3 = 1 ∧
      pgdInt G .path3 = 1 ∧
      pgdInt (igcGraphA G B) .path3 = 1 ∧
      pgdInt (igcGraphB G B) .path3 = 0 := by
    decide
  refine ⟨hnotdisj, ?_⟩
  rw [← pgdInt_eq_graphlet4FreqInt, ← pgdInt_eq_graphlet4FreqInt, hA, hB',
    hvals.1, hvals.2.1, hvals.2.2.1, hvals.2.2.2]
  omega

/-- **Hypothesis sharpness (`D ⊆ G.edgeSet`)**: deleting a non-existent edge `s(2, 3)` from the
2-edge path on `Fin 4` falsifies Lemma 2's update formula (the true count stays `0`, while
`F_4 + C_a - C_b` gives `-1`). -/
theorem lemma2_sharpness_missing_deleted_edge :
    let E0 : Finset (Sym2 (Fin 4)) := {s(0, 1), s(1, 2)}
    let G : SimpleGraph (Fin 4) := SimpleGraph.fromEdgeSet (E0 : Set (Sym2 (Fin 4)))
    let A : Finset (Sym2 (Fin 4)) := ∅
    let D : Finset (Sym2 (Fin 4)) := {s(2, 3)}
    ¬((D : Set (Sym2 (Fin 4))) ⊆ G.edgeSet) ∧
    graphlet4FreqInt (applyBatch G (A : Set (Sym2 (Fin 4))) (D : Set (Sym2 (Fin 4)))) .path3 ≠
      graphlet4FreqInt G .path3 +
        graphlet4FreqInt (fdGraphA G (A : Set (Sym2 (Fin 4))) (D : Set (Sym2 (Fin 4))) 3).coe
          .path3 -
        graphlet4FreqInt (fdGraphB G (A : Set (Sym2 (Fin 4))) (D : Set (Sym2 (Fin 4))) 3).coe
          .path3 := by
  let E0 : Finset (Sym2 (Fin 4)) := {s(0, 1), s(1, 2)}
  let G : SimpleGraph (Fin 4) := SimpleGraph.fromEdgeSet (E0 : Set (Sym2 (Fin 4)))
  let _ : DecidableRel G.Adj := fun u v ↦
    decidable_of_iff (s(u, v) ∈ E0 ∧ u ≠ v)
      (SimpleGraph.fromEdgeSet_adj (E0 : Set (Sym2 (Fin 4)))).symm
  let A : Finset (Sym2 (Fin 4)) := ∅
  let D : Finset (Sym2 (Fin 4)) := {s(2, 3)}
  have hnotsub : ¬((D : Set (Sym2 (Fin 4))) ⊆ G.edgeSet) := by
    intro hsub
    have hmem : s(2, 3) ∈ G.edgeSet := hsub (by simp [D])
    have h23 : s(2, 3) ∈ E0 := by
      simpa [G, SimpleGraph.mem_edgeSet, SimpleGraph.fromEdgeSet_adj] using hmem
    revert h23
    decide
  have hA : graphlet4FreqInt
      (fdGraphA G (A : Set (Sym2 (Fin 4))) (D : Set (Sym2 (Fin 4))) 3).coe .path3 =
      pgdInt (fdgcGraphA G A D) .path3 := by
    rw [pgdInt_eq_graphlet4FreqInt]
    simp only [graphlet4FreqInt_eq]
    exact congrArg Nat.cast (graphlet4Freq_congr (fdgcGraphAIso G A D) .path3).symm
  have hB : graphlet4FreqInt
      (fdGraphB G (A : Set (Sym2 (Fin 4))) (D : Set (Sym2 (Fin 4))) 3).coe .path3 =
      pgdInt (fdgcGraphB G A D) .path3 := by
    rw [pgdInt_eq_graphlet4FreqInt]
    simp only [graphlet4FreqInt_eq]
    exact congrArg Nat.cast (graphlet4Freq_congr (fdgcGraphBIso G A D) .path3).symm
  have hvals :
      pgdInt (applyBatch G (A : Set (Sym2 (Fin 4))) (D : Set (Sym2 (Fin 4)))) .path3 = 0 ∧
      pgdInt G .path3 = 0 ∧
      pgdInt (fdgcGraphA G A D) .path3 = 0 ∧
      pgdInt (fdgcGraphB G A D) .path3 = 1 := by
    decide
  refine ⟨hnotsub, ?_⟩
  rw [← pgdInt_eq_graphlet4FreqInt, ← pgdInt_eq_graphlet4FreqInt, hA, hB,
    hvals.1, hvals.2.1, hvals.2.2.1, hvals.2.2.2]
  omega

end Papers.arxiv_2308_14493
