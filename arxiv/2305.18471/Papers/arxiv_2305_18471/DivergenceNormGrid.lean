module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bohan Wang, Huishuai Zhang, Zhi-Ming Ma,
   Wei Chen, "Convergence of AdaGrad for Non-convex Objectives: Simple Proofs and Relaxed
   Assumptions", arXiv:2305.18471 (v1), https://arxiv.org/abs/2305.18471. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_18471.DivergenceNormCert
public import Papers.arxiv_2305_18471.DivergenceNormData
public import Papers.arxiv_2305_18471.DivergenceNormGridA
public import Papers.arxiv_2305_18471.DivergenceNormGridB
public import Papers.arxiv_2305_18471.DivergenceNormGridC
public import Papers.arxiv_2305_18471.DivergenceNormGridD
public import Papers.arxiv_2305_18471.DivergenceNormGridE
public import Papers.arxiv_2305_18471.DivergenceNormGridF

/-!
# Combined AdaGrad-Norm Affine Quadtree Certificate (Theorem 5)

Combines the six parallel row-slice verifications (`DivergenceNormGridA`–`F`) into
`norm_checkCertGridAff`, certifying all `384` cells (`7,596` leaves) of `normTrees`.
-/

public section

namespace Papers.arxiv_2305_18471

/-- Verified `12 × 32` affine quadtree certificate for `normSpec` and `normVint`. -/
theorem norm_checkCertGridAff : checkCertGridAff 1048576 normSpec normVint normTrees = true := by
  change ((List.range 12).all fun ks ↦
    let row := normTrees.getD ks #[]
    (List.range 32).all fun k ↦
      checkCertCellAff 1048576 normSpec normVint ks k (row.getD k .L)) = true
  have hr : List.range 12 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] := rfl
  rw [hr]
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (List.range 32).all (fun k ↦
        checkCertCellAff 1048576 normSpec normVint 0 k (normRow0.getD k .L)) = true
    exact normRow0_check
  · change (List.range 32).all (fun k ↦
        checkCertCellAff 1048576 normSpec normVint 1 k (normRow1.getD k .L)) = true
    exact normRow1_check
  · change (List.range 32).all (fun k ↦
        checkCertCellAff 1048576 normSpec normVint 2 k (normRow2.getD k .L)) = true
    exact normRow2_check
  · change (List.range 32).all (fun k ↦
        checkCertCellAff 1048576 normSpec normVint 3 k (normRow3.getD k .L)) = true
    exact normRow3_check
  · change (List.range 32).all (fun k ↦
        checkCertCellAff 1048576 normSpec normVint 4 k (normRow4.getD k .L)) = true
    exact normRow4_check
  · change (List.range 32).all (fun k ↦
        checkCertCellAff 1048576 normSpec normVint 5 k (normRow5.getD k .L)) = true
    exact normRow5_check
  · change (List.range 32).all (fun k ↦
        checkCertCellAff 1048576 normSpec normVint 6 k (normRow6.getD k .L)) = true
    exact normRow6_check
  · change (List.range 32).all (fun k ↦
        checkCertCellAff 1048576 normSpec normVint 7 k (normRow7.getD k .L)) = true
    exact normRow7_check
  · change (List.range 32).all (fun k ↦
        checkCertCellAff 1048576 normSpec normVint 8 k (normRow8.getD k .L)) = true
    exact normRow8_check
  · change (List.range 32).all (fun k ↦
        checkCertCellAff 1048576 normSpec normVint 9 k (normRow9.getD k .L)) = true
    exact normRow9_check
  · change (List.range 32).all (fun k ↦
        checkCertCellAff 1048576 normSpec normVint 10 k (normRow10.getD k .L)) = true
    exact normRow10_check
  · change (List.range 32).all (fun k ↦
        checkCertCellAff 1048576 normSpec normVint 11 k (normRow11.getD k .L)) = true
    exact normRow11_check

end Papers.arxiv_2305_18471
