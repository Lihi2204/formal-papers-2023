module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Silvia Noschese and Lothar Reichel, "Network analysis with the aid of the path length matrix",
arXiv:2305.07978 (staged 2023-05-13), https://arxiv.org/abs/2305.07978. Original paper
copyright (c) 2023 Silvia Noschese and Lothar Reichel, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements,
algorithms, and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2305_07978.HarmonicEfficiency
public import Papers.arxiv_2305_07978.PowersVsTropicalExamples

import Mathlib.Tactic.FinCases

/-!
# Concrete Graph Centrality and Global Measure Computations (Example 2)

This module formalizes Example 2 (`\label{ex2}`, Tables 1 and 2) from Section 3.4 of Silvia
Noschese and Lothar Reichel, *Network analysis with the aid of the path length matrix*
(`arXiv:2305.07978v1`):

1. **Canonical graph representatives (`completeBipartiteGraph (Fin 2) (Fin 3)` and
   `pathGraph 3`)**:
   - Table 1 invariants (`graphDiam`, `graphRadiusOut`, `avgShortestPathLength`,
     `globalEfficiency`), out-centers and harmonic out-centers (`graphCenterOut`,
     `harmonicCenterOut`), and Table 2 vertex-wise eccentricity, harmonic centrality, and closeness
     centrality (`completeBipartiteGraph_two_three_table1`,
     `completeBipartiteGraph_two_three_centers`, `completeBipartiteGraph_two_three_table2`,
     `pathGraph_three_table1`, `pathGraph_three_centers`, `pathGraph_three_table2`).
2. **Transported Example 2 computations on `matrixA1` (`Fin 5`) and `matrixA2` (`Fin 3`)**:
   - Using `graphG1Iso`, `graphG2Iso`, and the reindexing equivariance theorems from
     `CentralityAndMeasures` and `HarmonicEfficiency`, we obtain exact Table 1 values (including
     attainment of the Wiener upper bound `(3 + 1) / 3` by `matrixA2`), center identifications
     (`graphCenterOut matrixA1 = Set.univ`, `harmonicCenterOut matrixA1 = {0, 1}`, and
     `graphCenterOut matrixA2 = harmonicCenterOut matrixA2 = {2}`), and Table 2 vertex-wise
     measures (`matrixA1_table1`, `matrixA1_centers`, `matrixA1_table2`, `matrixA2_table1`,
     `matrixA2_centers`, `matrixA2_table2`).

## Main declarations

- `completeBipartiteGraph_two_three_table1`, `completeBipartiteGraph_two_three_centers`,
  `completeBipartiteGraph_two_three_table2`
- `pathGraph_three_table1`, `pathGraph_three_centers`, `pathGraph_three_table2`
- `matrixA1_table1`, `matrixA1_centers`, `matrixA1_table2`
- `matrixA2_table1`, `matrixA2_centers`, `matrixA2_table2`

## Source correspondence

- `main.tex` (`\label{ex2}`, Tables 1 and 2, lines 540–592):
  all declarations in this module.
-/

public section

namespace Papers.arxiv_2305_07978

open Matrix SimpleGraph

/-- Local decidable adjacency instance for `completeBipartiteGraph (Fin 2) (Fin 3)`. -/
local instance instDecidableRelK23 :
    DecidableRel (completeBipartiteGraph (Fin 2) (Fin 3)).Adj :=
  fun _ _ ↦ by rw [completeBipartiteGraph_adj]; infer_instance

section IsoTransportHelpers

private lemma adjMatrix_submatrix_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    (H.adjMatrix ℝ).submatrix e e = G.adjMatrix ℝ := by
  ext i j; simp [SimpleGraph.adjMatrix_apply, e.map_rel_iff]

private lemma matrixA1_eq_submatrix :
    matrixA1 =
      ((completeBipartiteGraph (Fin 2) (Fin 3)).adjMatrix ℝ).submatrix
        graphG1Iso.toEquiv graphG1Iso.toEquiv := by
  rw [← graphG1_adjMatrix]
  exact (adjMatrix_submatrix_iso graphG1Iso).symm

private lemma matrixA2_eq_submatrix :
    matrixA2 = ((pathGraph 3).adjMatrix ℝ).submatrix graphG2Iso.toEquiv graphG2Iso.toEquiv := by
  rw [← graphG2_adjMatrix]
  exact (adjMatrix_submatrix_iso graphG2Iso).symm

end IsoTransportHelpers

/-! ### Example 2 on `completeBipartiteGraph (Fin 2) (Fin 3)` -/

section CompleteBipartiteTwoThree

private lemma k23_connected : (completeBipartiteGraph (Fin 2) (Fin 3)).Connected := by
  let G := completeBipartiteGraph (Fin 2) (Fin 3)
  have hadj : ∀ (i : Fin 2) (j : Fin 3), G.Adj (Sum.inl i) (Sum.inr j) := fun _ _ ↦ by simp [G]
  refine ⟨fun u v ↦ ?_⟩; rcases u with i | j <;> rcases v with i' | j'
  · exact (hadj i 0).reachable.trans (hadj i' 0).symm.reachable
  · exact (hadj i j').reachable
  · exact (hadj i' j).symm.reachable
  · exact (hadj 0 j).symm.reachable.trans (hadj 0 j').reachable

private lemma k23_dist (u v : Fin 2 ⊕ Fin 3) :
    (completeBipartiteGraph (Fin 2) (Fin 3)).dist u v = match u, v with
      | Sum.inl i, Sum.inl i' => if i = i' then 0 else 2
      | Sum.inl _, Sum.inr _ => 1 | Sum.inr _, Sum.inl _ => 1
      | Sum.inr j, Sum.inr j' => if j = j' then 0 else 2 := by
  let G := completeBipartiteGraph (Fin 2) (Fin 3)
  rcases u with i | j <;> rcases v with i' | j'
  · by_cases hii' : i = i'
    · subst hii'; simp
    · have hed : G.edist (Sum.inl i) (Sum.inl i') = 2 := edist_eq_two_iff.mpr
        ⟨by simp [hii'], by simp [G],
          ⟨Sum.inr 0, G.mem_commonNeighbors.mpr ⟨by simp [G], by simp [G]⟩⟩⟩
      simp [SimpleGraph.dist, G, hed, hii']
  · have hed : G.edist (Sum.inl i) (Sum.inr j') = 1 := edist_eq_one_iff_adj.mpr (by simp [G])
    simp [SimpleGraph.dist, G, hed]
  · have hed : G.edist (Sum.inr j) (Sum.inl i') = 1 := edist_eq_one_iff_adj.mpr (by simp [G])
    simp [SimpleGraph.dist, G, hed]
  · by_cases hjj' : j = j'
    · subst hjj'; simp
    · have hed : G.edist (Sum.inr j) (Sum.inr j') = 2 := edist_eq_two_iff.mpr
        ⟨by simp [hjj'], by simp [G],
          ⟨Sum.inl 0, G.mem_commonNeighbors.mpr ⟨by simp [G], by simp [G]⟩⟩⟩
      simp [SimpleGraph.dist, G, hed, hjj']

private lemma k23_eccent (u : Fin 2 ⊕ Fin 3) :
    (completeBipartiteGraph (Fin 2) (Fin 3)).eccent u = 2 := by
  let G := completeBipartiteGraph (Fin 2) (Fin 3); have hconn := k23_connected
  refine le_antisymm (eccent_le_iff _ _ |>.mpr fun v ↦ ?_) ?_
  · rw [← (hconn u v).coe_dist_eq_edist, k23_dist]
    rcases u with i | j <;> rcases v with i' | j' <;> dsimp only <;>
      first | (split_ifs <;> norm_num) | norm_num
  · rcases u with i | j
    · let i' : Fin 2 := if i = 0 then 1 else 0; have hii' : i ≠ i' := by fin_cases i <;> decide
      exact (by rw [← (hconn _ _).coe_dist_eq_edist, k23_dist]; simp [hii'] :
        G.edist (Sum.inl i) (Sum.inl i') = 2) ▸ edist_le_eccent
    · let j' : Fin 3 := if j = 0 then 1 else 0; have hjj' : j ≠ j' := by fin_cases j <;> decide
      exact (by rw [← (hconn _ _).coe_dist_eq_edist, k23_dist]; simp [hjj'] :
        G.edist (Sum.inr j) (Sum.inr j') = 2) ▸ edist_le_eccent

private lemma k23_closeness (u : Fin 2 ⊕ Fin 3) :
    closenessOut ((completeBipartiteGraph (Fin 2) (Fin 3)).adjMatrix ℝ) u =
      match u with | Sum.inl _ => 1 / 5 | Sum.inr _ => 1 / 6 := by
  rw [closenessOut_adjMatrix]
  cases u with
  | inl i => simp only [Fintype.sum_sum_type, k23_dist, Fin.sum_univ_two, Fin.sum_univ_three]
             fin_cases i <;> norm_num
  | inr j => simp only [Fintype.sum_sum_type, k23_dist, Fin.sum_univ_two, Fin.sum_univ_three]
             fin_cases j <;> norm_num

private lemma k23_harmonic (u : Fin 2 ⊕ Fin 3) :
    harmonicOut ((completeBipartiteGraph (Fin 2) (Fin 3)).adjMatrix ℝ) u =
      match u with | Sum.inl _ => 3.5 | Sum.inr _ => 3 := by
  rw [harmonicOut_adjMatrix_eq]
  cases u with
  | inl i => simp only [Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_three]
             fin_cases i <;> simp [k23_dist] <;> norm_num
  | inr j => simp only [Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_three]
             fin_cases j <;> simp [k23_dist] <;> norm_num

/-- Example 2 (Table 1 for `K_{2,3}`): diameter `2`, radius `2`, average shortest path length
`7 / 5` (`1.40`), and global efficiency `4 / 5` (`0.80`). -/
theorem completeBipartiteGraph_two_three_table1 :
    let A := (completeBipartiteGraph (Fin 2) (Fin 3)).adjMatrix ℝ
    graphDiam A = 2 ∧ graphRadiusOut A = 2 ∧
      avgShortestPathLength A = 7 / 5 ∧ globalEfficiency A = 4 / 5 := by
  dsimp only; refine ⟨?_, ?_, ?_, ?_⟩
  · rw [graphDiam_adjMatrix, SimpleGraph.diam, ediam,
      show (⨆ u, (completeBipartiteGraph (Fin 2) (Fin 3)).eccent u) = 2 from by simp [k23_eccent]]
    norm_num
  · rw [graphRadiusOut_adjMatrix, radius,
      show (⨅ u, (completeBipartiteGraph (Fin 2) (Fin 3)).eccent u) = 2 from by simp [k23_eccent]]
    norm_num
  · rw [avgShortestPathLength_adjMatrix_eq_avgDist]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_three, k23_dist,
      Fintype.card_sum, Fintype.card_fin]; norm_num
  · rw [globalEfficiency_eq_sum_harmonicOut]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_three, k23_harmonic,
      Fintype.card_sum, Fintype.card_fin]; norm_num

/-- Example 2 (centers of `K_{2,3}`): center is `Set.univ` and `h`-center is
`{Sum.inl 0, Sum.inl 1}`. -/
theorem completeBipartiteGraph_two_three_centers :
    let A := (completeBipartiteGraph (Fin 2) (Fin 3)).adjMatrix ℝ
    graphCenterOut A = Set.univ ∧ harmonicCenterOut A = {Sum.inl 0, Sum.inl 1} := by
  dsimp only; refine ⟨?_, ?_⟩
  · rw [graphCenterOut_adjMatrix]; ext u; simp [mem_center_iff, radius, k23_eccent]
  · ext u; rw [mem_harmonicCenterOut_iff]; cases u with
    | inl i => refine ⟨fun _ ↦ by fin_cases i <;> simp, fun _ v ↦ ?_⟩
               rw [k23_harmonic, k23_harmonic]; cases v <;> norm_num
    | inr j => refine ⟨fun h ↦ ?_, fun h ↦ by simp at h⟩
               have h0 := h (Sum.inl 0); rw [k23_harmonic, k23_harmonic] at h0; norm_num at h0

/-- Example 2 (Table 2 for `K_{2,3}`): vertex-wise eccentricity, harmonic centrality, and
closeness centrality on both bipartition parts. -/
theorem completeBipartiteGraph_two_three_table2 :
    let A := (completeBipartiteGraph (Fin 2) (Fin 3)).adjMatrix ℝ
    (∀ i : Fin 2, eccentOut A (Sum.inl i) = 2 ∧ harmonicOut A (Sum.inl i) = 3.5 ∧
        closenessOut A (Sum.inl i) = 1 / 5) ∧
      (∀ j : Fin 3, eccentOut A (Sum.inr j) = 2 ∧ harmonicOut A (Sum.inr j) = 3 ∧
        closenessOut A (Sum.inr j) = 1 / 6 ∧ |closenessOut A (Sum.inr j) - 0.17| < 0.005) := by
  refine ⟨fun i ↦ ⟨?_, k23_harmonic (Sum.inl i), k23_closeness (Sum.inl i)⟩,
    fun j ↦ ⟨?_, k23_harmonic (Sum.inr j), k23_closeness (Sum.inr j), ?_⟩⟩ <;>
    first | (rw [eccentOut_adjMatrix, k23_eccent]; norm_num) | (rw [k23_closeness]; norm_num)

end CompleteBipartiteTwoThree

/-! ### Example 2 on `pathGraph 3` -/

section PathGraphThree

private lemma p3_dist (u v : Fin 3) :
    (pathGraph 3).dist u v = if u = v then 0 else if u = 1 ∨ v = 1 then 1 else 2 := by
  have h02 : (pathGraph 3).edist 0 2 = 2 := edist_eq_two_iff.mpr
    ⟨by decide, by simp [pathGraph_adj], ⟨1, ((pathGraph 3).mem_commonNeighbors).mpr
      ⟨by simp [pathGraph_adj], by simp [pathGraph_adj]⟩⟩⟩
  have h20 : (pathGraph 3).edist 2 0 = 2 := by rw [edist_comm, h02]
  have hed : ∀ a b : Fin 3, (pathGraph 3).edist a b =
      if a = b then 0 else if a = 1 ∨ b = 1 then 1 else 2 := by
    intro a b; fin_cases a <;> fin_cases b <;>
      first | (simp; done) | (simp [pathGraph_adj]; done) | (simpa using h02) | (simpa using h20)
  rw [SimpleGraph.dist, hed u v]; split_ifs <;> rfl

private lemma p3_eccent (u : Fin 3) : (pathGraph 3).eccent u = if u = 1 then 1 else 2 := by
  have hconn : (pathGraph 3).Connected := connected_pathGraph_add_one 2
  refine le_antisymm (eccent_le_iff _ _ |>.mpr fun v ↦ ?_) ?_
  · rw [← (hconn u v).coe_dist_eq_edist, p3_dist]; fin_cases u <;> fin_cases v <;> norm_num
  · fin_cases u
    · exact (by rw [← (hconn 0 2).coe_dist_eq_edist, p3_dist]; norm_num :
        (pathGraph 3).edist 0 2 = 2) ▸ edist_le_eccent (u := (0 : Fin 3)) (v := 2)
    · exact (by rw [← (hconn 1 0).coe_dist_eq_edist, p3_dist]; norm_num :
        (pathGraph 3).edist 1 0 = 1) ▸ edist_le_eccent (u := (1 : Fin 3)) (v := 0)
    · exact (by rw [← (hconn 2 0).coe_dist_eq_edist, p3_dist]; norm_num :
        (pathGraph 3).edist 2 0 = 2) ▸ edist_le_eccent (u := (2 : Fin 3)) (v := 0)

private lemma p3_radius : (pathGraph 3).radius = 1 :=
  le_antisymm ((iInf_le (pathGraph 3).eccent 1).trans_eq (p3_eccent 1))
    (le_iInf fun u ↦ by rw [p3_eccent]; fin_cases u <;> norm_num)

private lemma p3_closeness (u : Fin 3) :
    closenessOut ((pathGraph 3).adjMatrix ℝ) u = if u = 1 then 0.5 else 1 / 3 := by
  rw [closenessOut_adjMatrix]; simp only [Fin.sum_univ_three, p3_dist]; fin_cases u <;> norm_num

private lemma p3_harmonic (u : Fin 3) :
    harmonicOut ((pathGraph 3).adjMatrix ℝ) u = if u = 1 then 2 else 1.5 := by
  rw [harmonicOut_adjMatrix_eq, Fin.sum_univ_three]
  fin_cases u <;> simp [p3_dist] <;> norm_num

/-- Example 2 (Table 1 for `P_3`): diameter `2`, radius `1`, average shortest path length
`4 / 3` (`≈ 1.33`), and global efficiency `5 / 6` (`≈ 0.83`). -/
theorem pathGraph_three_table1 :
    let A := (pathGraph 3).adjMatrix ℝ
    graphDiam A = 2 ∧ graphRadiusOut A = 1 ∧
      avgShortestPathLength A = 4 / 3 ∧ |avgShortestPathLength A - 1.33| < 0.005 ∧
      globalEfficiency A = 5 / 6 ∧ |globalEfficiency A - 0.83| < 0.005 := by
  dsimp only
  have hdiam : graphDiam ((pathGraph 3).adjMatrix ℝ) = 2 := by
    rw [graphDiam_adjMatrix, SimpleGraph.diam, ediam,
      show (⨆ u : Fin 3, (pathGraph 3).eccent u) = 2 from
        le_antisymm (iSup_le fun u ↦ by rw [p3_eccent]; fin_cases u <;> norm_num)
          ((p3_eccent 0).symm.trans_le (le_iSup (pathGraph 3).eccent 0))]; norm_num
  have hrad : graphRadiusOut ((pathGraph 3).adjMatrix ℝ) = 1 := by
    rw [graphRadiusOut_adjMatrix, p3_radius]; norm_num
  have havg : avgShortestPathLength ((pathGraph 3).adjMatrix ℝ) = 4 / 3 := by
    rw [avgShortestPathLength_adjMatrix_pathGraph 3 (by norm_num)]; norm_num
  have heff : globalEfficiency ((pathGraph 3).adjMatrix ℝ) = 5 / 6 := by
    rw [globalEfficiency_eq_sum_harmonicOut]
    simp only [Fin.sum_univ_three, p3_harmonic, Fintype.card_fin]; norm_num
  refine ⟨hdiam, hrad, havg, ?_, heff, ?_⟩ <;> [rw [havg]; rw [heff]] <;> norm_num

/-- Example 2 (centers of `P_3`): both the center and the `h`-center consist solely of `1`. -/
theorem pathGraph_three_centers :
    let A := (pathGraph 3).adjMatrix ℝ
    graphCenterOut A = {1} ∧ harmonicCenterOut A = {1} := by
  dsimp only; refine ⟨?_, ?_⟩
  · rw [graphCenterOut_adjMatrix]; ext u; rw [mem_center_iff, p3_radius, p3_eccent]
    fin_cases u <;> simp
  · ext u; rw [mem_harmonicCenterOut_iff]; fin_cases u
    · exact ⟨fun h ↦ by have h1 := h 1; rw [p3_harmonic, p3_harmonic] at h1; norm_num at h1,
        by simp⟩
    · exact ⟨by simp, fun _ v ↦ by rw [p3_harmonic, p3_harmonic]; fin_cases v <;> norm_num⟩
    · exact ⟨fun h ↦ by have h1 := h 1; rw [p3_harmonic, p3_harmonic] at h1; norm_num at h1,
        by simp⟩

/-- Example 2 (Table 2 for `P_3`): vertex-wise eccentricity, harmonic centrality, and closeness
centrality on `0, 1, 2`. -/
theorem pathGraph_three_table2 :
    let A := (pathGraph 3).adjMatrix ℝ
    (eccentOut A 0 = 2 ∧ eccentOut A 1 = 1 ∧ eccentOut A 2 = 2) ∧
      (harmonicOut A 0 = 1.5 ∧ harmonicOut A 1 = 2 ∧ harmonicOut A 2 = 1.5) ∧
      (closenessOut A 0 = 1 / 3 ∧ closenessOut A 1 = 0.5 ∧ closenessOut A 2 = 1 / 3 ∧
        |closenessOut A 0 - 0.33| < 0.005) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;>
    first | (rw [eccentOut_adjMatrix, p3_eccent]; norm_num) | (rw [p3_harmonic]; norm_num) |
      (rw [p3_closeness]; norm_num)

end PathGraphThree

/-! ### Transported Example 2 computations on `matrixA1` (`Fin 5`) and `matrixA2` (`Fin 3`) -/

section MatrixA1AndMatrixA2

/-- Example 2 (Table 1 for `A₁` on `Fin 5`): diameter `2`, radius `2`, average shortest path
length `7 / 5` (`1.40`), and global efficiency `4 / 5` (`0.80`). -/
theorem matrixA1_table1 :
    graphDiam matrixA1 = 2 ∧ graphRadiusOut matrixA1 = 2 ∧
      avgShortestPathLength matrixA1 = 7 / 5 ∧ globalEfficiency matrixA1 = 4 / 5 := by
  obtain ⟨hdiam, hrad, havg, heff⟩ := completeBipartiteGraph_two_three_table1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [matrixA1_eq_submatrix, reindex_graphDiam]; exact hdiam
  · rw [matrixA1_eq_submatrix, reindex_graphRadiusOut]; exact hrad
  · rw [matrixA1_eq_submatrix, reindex_avgShortestPathLength]; exact havg
  · rw [matrixA1_eq_submatrix, reindex_globalEfficiency]; exact heff

/-- Example 2 (centers of `A₁` on `Fin 5`): the center is `Set.univ` and the `h`-center is
`{0, 1}` (corresponding to `{v₁, v₂}`). -/
theorem matrixA1_centers :
    graphCenterOut matrixA1 = Set.univ ∧ harmonicCenterOut matrixA1 = {0, 1} := by
  obtain ⟨hc, hhc⟩ := completeBipartiteGraph_two_three_centers
  refine ⟨?_, ?_⟩
  · ext i; rw [matrixA1_eq_submatrix, reindex_graphCenterOut, hc]; simp
  · ext i; rw [matrixA1_eq_submatrix, reindex_harmonicCenterOut, hhc]
    fin_cases i <;> simp [graphG1Iso_apply]

/-- Example 2 (Table 2 for `A₁` on `Fin 5`): vertex-wise eccentricity `e_i = 2`, harmonic
centrality `h_0 = h_1 = 3.5`, `h_2 = h_3 = h_4 = 3`, and closeness centrality `c_0 = c_1 = 0.2`,
`c_2 = c_3 = c_4 = 1 / 6` (`≈ 0.17`). -/
theorem matrixA1_table2 :
    (∀ i : Fin 5, eccentOut matrixA1 i = 2) ∧
      (harmonicOut matrixA1 0 = 3.5 ∧ harmonicOut matrixA1 1 = 3.5 ∧
        harmonicOut matrixA1 2 = 3 ∧ harmonicOut matrixA1 3 = 3 ∧ harmonicOut matrixA1 4 = 3) ∧
      (closenessOut matrixA1 0 = 0.2 ∧ closenessOut matrixA1 1 = 0.2 ∧
        closenessOut matrixA1 2 = 1 / 6 ∧ closenessOut matrixA1 3 = 1 / 6 ∧
        closenessOut matrixA1 4 = 1 / 6 ∧
        ∀ i : Fin 5, 2 ≤ i.val → |closenessOut matrixA1 i - 0.17| < 0.005) := by
  obtain ⟨hl, hr⟩ := completeBipartiteGraph_two_three_table2
  have hecc : ∀ i : Fin 5, eccentOut matrixA1 i = 2 := fun i ↦ by
    rw [matrixA1_eq_submatrix, reindex_eccentOut]
    fin_cases i <;> simp [graphG1Iso_apply, (hl _).1, (hr _).1]
  have hh0 : harmonicOut matrixA1 0 = 3.5 := by
    rw [matrixA1_eq_submatrix, reindex_harmonicOut]; simp [graphG1Iso_apply, (hl 0).2.1]
  have hh1 : harmonicOut matrixA1 1 = 3.5 := by
    rw [matrixA1_eq_submatrix, reindex_harmonicOut]; simp [graphG1Iso_apply, (hl 1).2.1]
  have hh2 : harmonicOut matrixA1 2 = 3 := by
    rw [matrixA1_eq_submatrix, reindex_harmonicOut]; simp [graphG1Iso_apply, (hr 0).2.1]
  have hh3 : harmonicOut matrixA1 3 = 3 := by
    rw [matrixA1_eq_submatrix, reindex_harmonicOut]; simp [graphG1Iso_apply, (hr 1).2.1]
  have hh4 : harmonicOut matrixA1 4 = 3 := by
    rw [matrixA1_eq_submatrix, reindex_harmonicOut]; simp [graphG1Iso_apply, (hr 2).2.1]
  have hc0 : closenessOut matrixA1 0 = 0.2 := by
    rw [matrixA1_eq_submatrix, reindex_closenessOut]; simp [graphG1Iso_apply, (hl 0).2.2]; norm_num
  have hc1 : closenessOut matrixA1 1 = 0.2 := by
    rw [matrixA1_eq_submatrix, reindex_closenessOut]; simp [graphG1Iso_apply, (hl 1).2.2]; norm_num
  have hc2 : closenessOut matrixA1 2 = 1 / 6 := by
    rw [matrixA1_eq_submatrix, reindex_closenessOut]; simp [graphG1Iso_apply, (hr 0).2.2.1]
  have hc3 : closenessOut matrixA1 3 = 1 / 6 := by
    rw [matrixA1_eq_submatrix, reindex_closenessOut]; simp [graphG1Iso_apply, (hr 1).2.2.1]
  have hc4 : closenessOut matrixA1 4 = 1 / 6 := by
    rw [matrixA1_eq_submatrix, reindex_closenessOut]; simp [graphG1Iso_apply, (hr 2).2.2.1]
  refine ⟨hecc, ⟨hh0, hh1, hh2, hh3, hh4⟩, ⟨hc0, hc1, hc2, hc3, hc4, fun i hi ↦ ?_⟩⟩
  fin_cases i <;> simp at hi
  · simp [hc2]; norm_num
  · simp [hc3]; norm_num
  · simp [hc4]; norm_num

/-- Example 2 (Table 1 for `A₂` on `Fin 3`): diameter `2`, radius `1`, average shortest path
length `4 / 3 = (3 + 1) / 3` (`≈ 1.33`, attaining the Wiener upper bound), and global
efficiency `5 / 6` (`≈ 0.83`). -/
theorem matrixA2_table1 :
    graphDiam matrixA2 = 2 ∧ graphRadiusOut matrixA2 = 1 ∧
      avgShortestPathLength matrixA2 = 4 / 3 ∧
      avgShortestPathLength matrixA2 = ((3 : ℝ) + 1) / 3 ∧
      |avgShortestPathLength matrixA2 - 1.33| < 0.005 ∧
      globalEfficiency matrixA2 = 5 / 6 ∧ |globalEfficiency matrixA2 - 0.83| < 0.005 := by
  obtain ⟨hdiam, hrad, havg, havg_approx, heff, heff_approx⟩ := pathGraph_three_table1
  have havgA2 : avgShortestPathLength matrixA2 = 4 / 3 := by
    rw [matrixA2_eq_submatrix, reindex_avgShortestPathLength]; exact havg
  refine ⟨?_, ?_, havgA2, ?_, ?_, ?_, ?_⟩
  · rw [matrixA2_eq_submatrix, reindex_graphDiam]; exact hdiam
  · rw [matrixA2_eq_submatrix, reindex_graphRadiusOut]; exact hrad
  · rw [havgA2]; norm_num
  · rw [matrixA2_eq_submatrix, reindex_avgShortestPathLength]; exact havg_approx
  · rw [matrixA2_eq_submatrix, reindex_globalEfficiency]; exact heff
  · rw [matrixA2_eq_submatrix, reindex_globalEfficiency]; exact heff_approx

/-- Example 2 (centers of `A₂` on `Fin 3`): both the center and the `h`-center consist solely of
vertex `2` (corresponding to `v₃`). -/
theorem matrixA2_centers :
    graphCenterOut matrixA2 = {2} ∧ harmonicCenterOut matrixA2 = {2} := by
  obtain ⟨hc, hhc⟩ := pathGraph_three_centers
  refine ⟨?_, ?_⟩
  · ext i; rw [matrixA2_eq_submatrix, reindex_graphCenterOut, hc]
    fin_cases i <;> simp [graphG2Iso_apply]
  · ext i; rw [matrixA2_eq_submatrix, reindex_harmonicCenterOut, hhc]
    fin_cases i <;> simp [graphG2Iso_apply]

/-- Example 2 (Table 2 for `A₂` on `Fin 3`): vertex-wise eccentricity, harmonic centrality, and
closeness centrality for `0, 1, 2` (`v₁, v₂, v₃`). -/
theorem matrixA2_table2 :
    (eccentOut matrixA2 0 = 2 ∧ eccentOut matrixA2 1 = 2 ∧ eccentOut matrixA2 2 = 1) ∧
      (harmonicOut matrixA2 0 = 1.5 ∧ harmonicOut matrixA2 1 = 1.5 ∧
        harmonicOut matrixA2 2 = 2) ∧
      (closenessOut matrixA2 0 = 1 / 3 ∧ closenessOut matrixA2 1 = 1 / 3 ∧
        closenessOut matrixA2 2 = 0.5 ∧
        |closenessOut matrixA2 0 - 0.33| < 0.005 ∧
        |closenessOut matrixA2 1 - 0.33| < 0.005) := by
  obtain ⟨⟨he0, he1, he2⟩, ⟨hh0, hh1, hh2⟩, ⟨hc0, hc1, hc2, _⟩⟩ := pathGraph_three_table2
  have hc0A2 : closenessOut matrixA2 0 = 1 / 3 := by
    rw [matrixA2_eq_submatrix, reindex_closenessOut]; simp [graphG2Iso_apply, hc0]
  have hc1A2 : closenessOut matrixA2 1 = 1 / 3 := by
    rw [matrixA2_eq_submatrix, reindex_closenessOut]; simp [graphG2Iso_apply, hc2]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨hc0A2, hc1A2, ?_, ?_, ?_⟩⟩
  · rw [matrixA2_eq_submatrix, reindex_eccentOut]; simp [graphG2Iso_apply, he0]
  · rw [matrixA2_eq_submatrix, reindex_eccentOut]; simp [graphG2Iso_apply, he2]
  · rw [matrixA2_eq_submatrix, reindex_eccentOut]; simp [graphG2Iso_apply, he1]
  · rw [matrixA2_eq_submatrix, reindex_harmonicOut]; simp [graphG2Iso_apply, hh0]
  · rw [matrixA2_eq_submatrix, reindex_harmonicOut]; simp [graphG2Iso_apply, hh2]
  · rw [matrixA2_eq_submatrix, reindex_harmonicOut]; simp [graphG2Iso_apply, hh1]
  · rw [matrixA2_eq_submatrix, reindex_closenessOut]; simp [graphG2Iso_apply, hc1]
  · rw [hc0A2]; norm_num
  · rw [hc1A2]; norm_num

end MatrixA1AndMatrixA2

end Papers.arxiv_2305_07978
