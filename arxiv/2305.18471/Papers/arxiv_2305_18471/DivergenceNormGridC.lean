module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bohan Wang, Huishuai Zhang, Zhi-Ming Ma,
   Wei Chen, "Convergence of AdaGrad for Non-convex Objectives: Simple Proofs and Relaxed
   Assumptions", arXiv:2305.18471 (v2), https://arxiv.org/abs/2305.18471. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_18471.DivergenceNormCert
public import Papers.arxiv_2305_18471.DivergenceNormData

/-!
# AdaGrad-Norm Affine Quadtree Certificate Verification: Rows 4–5 (Theorem 5)

Verifies by kernel reduction (`rfl`) the `64` cells of rows `4` and `5` of `normTrees`.
-/

public section

namespace Papers.arxiv_2305_18471

private def normCellOk_C (ks k : ℕ) (t : CertTree) : Bool :=
  checkCertCellAff 1048576 normSpec normVint ks k t

private theorem c_4_0 : normCellOk_C 4 0 (normRow4.getD 0 .L) = true := rfl
private theorem c_4_1 : normCellOk_C 4 1 (normRow4.getD 1 .L) = true := rfl
private theorem c_4_2 : normCellOk_C 4 2 (normRow4.getD 2 .L) = true := rfl
private theorem c_4_3 : normCellOk_C 4 3 (normRow4.getD 3 .L) = true := rfl
private theorem c_4_4 : normCellOk_C 4 4 (normRow4.getD 4 .L) = true := rfl
private theorem c_4_5 : normCellOk_C 4 5 (normRow4.getD 5 .L) = true := rfl
private theorem c_4_6 : normCellOk_C 4 6 (normRow4.getD 6 .L) = true := rfl
private theorem c_4_7 : normCellOk_C 4 7 (normRow4.getD 7 .L) = true := rfl
private theorem c_4_8 : normCellOk_C 4 8 (normRow4.getD 8 .L) = true := rfl
private theorem c_4_9 : normCellOk_C 4 9 (normRow4.getD 9 .L) = true := rfl
private theorem c_4_10 : normCellOk_C 4 10 (normRow4.getD 10 .L) = true := rfl
private theorem c_4_11 : normCellOk_C 4 11 (normRow4.getD 11 .L) = true := rfl
private theorem c_4_12 : normCellOk_C 4 12 (normRow4.getD 12 .L) = true := rfl
private theorem c_4_13 : normCellOk_C 4 13 (normRow4.getD 13 .L) = true := rfl
private theorem c_4_14 : normCellOk_C 4 14 (normRow4.getD 14 .L) = true := rfl
private theorem c_4_15 : normCellOk_C 4 15 (normRow4.getD 15 .L) = true := rfl
private theorem c_4_16 : normCellOk_C 4 16 (normRow4.getD 16 .L) = true := rfl
private theorem c_4_17 : normCellOk_C 4 17 (normRow4.getD 17 .L) = true := rfl
private theorem c_4_18 : normCellOk_C 4 18 (normRow4.getD 18 .L) = true := rfl
private theorem c_4_19 : normCellOk_C 4 19 (normRow4.getD 19 .L) = true := rfl
private theorem c_4_20 : normCellOk_C 4 20 (normRow4.getD 20 .L) = true := rfl
private theorem c_4_21 : normCellOk_C 4 21 (normRow4.getD 21 .L) = true := rfl
private theorem c_4_22 : normCellOk_C 4 22 (normRow4.getD 22 .L) = true := rfl
private theorem c_4_23 : normCellOk_C 4 23 (normRow4.getD 23 .L) = true := rfl
private theorem c_4_24 : normCellOk_C 4 24 (normRow4.getD 24 .L) = true := rfl
private theorem c_4_25 : normCellOk_C 4 25 (normRow4.getD 25 .L) = true := rfl
private theorem c_4_26 : normCellOk_C 4 26 (normRow4.getD 26 .L) = true := rfl
private theorem c_4_27 : normCellOk_C 4 27 (normRow4.getD 27 .L) = true := rfl
private theorem c_4_28 : normCellOk_C 4 28 (normRow4.getD 28 .L) = true := rfl
private theorem c_4_29 : normCellOk_C 4 29 (normRow4.getD 29 .L) = true := rfl
private theorem c_4_30 : normCellOk_C 4 30 (normRow4.getD 30 .L) = true := rfl
private theorem c_4_31 : normCellOk_C 4 31 (normRow4.getD 31 .L) = true := rfl
private theorem c_5_0 : normCellOk_C 5 0 (normRow5.getD 0 .L) = true := rfl
private theorem c_5_1 : normCellOk_C 5 1 (normRow5.getD 1 .L) = true := rfl
private theorem c_5_2 : normCellOk_C 5 2 (normRow5.getD 2 .L) = true := rfl
private theorem c_5_3 : normCellOk_C 5 3 (normRow5.getD 3 .L) = true := rfl
private theorem c_5_4 : normCellOk_C 5 4 (normRow5.getD 4 .L) = true := rfl
private theorem c_5_5 : normCellOk_C 5 5 (normRow5.getD 5 .L) = true := rfl
private theorem c_5_6 : normCellOk_C 5 6 (normRow5.getD 6 .L) = true := rfl
private theorem c_5_7 : normCellOk_C 5 7 (normRow5.getD 7 .L) = true := rfl
private theorem c_5_8 : normCellOk_C 5 8 (normRow5.getD 8 .L) = true := rfl
private theorem c_5_9 : normCellOk_C 5 9 (normRow5.getD 9 .L) = true := rfl
private theorem c_5_10 : normCellOk_C 5 10 (normRow5.getD 10 .L) = true := rfl
private theorem c_5_11 : normCellOk_C 5 11 (normRow5.getD 11 .L) = true := rfl
private theorem c_5_12 : normCellOk_C 5 12 (normRow5.getD 12 .L) = true := rfl
private theorem c_5_13 : normCellOk_C 5 13 (normRow5.getD 13 .L) = true := rfl
private theorem c_5_14 : normCellOk_C 5 14 (normRow5.getD 14 .L) = true := rfl
private theorem c_5_15 : normCellOk_C 5 15 (normRow5.getD 15 .L) = true := rfl
private theorem c_5_16 : normCellOk_C 5 16 (normRow5.getD 16 .L) = true := rfl
private theorem c_5_17 : normCellOk_C 5 17 (normRow5.getD 17 .L) = true := rfl
private theorem c_5_18 : normCellOk_C 5 18 (normRow5.getD 18 .L) = true := rfl
private theorem c_5_19 : normCellOk_C 5 19 (normRow5.getD 19 .L) = true := rfl
private theorem c_5_20 : normCellOk_C 5 20 (normRow5.getD 20 .L) = true := rfl
private theorem c_5_21 : normCellOk_C 5 21 (normRow5.getD 21 .L) = true := rfl
private theorem c_5_22 : normCellOk_C 5 22 (normRow5.getD 22 .L) = true := rfl
private theorem c_5_23 : normCellOk_C 5 23 (normRow5.getD 23 .L) = true := rfl
private theorem c_5_24 : normCellOk_C 5 24 (normRow5.getD 24 .L) = true := rfl
private theorem c_5_25 : normCellOk_C 5 25 (normRow5.getD 25 .L) = true := rfl
private theorem c_5_26 : normCellOk_C 5 26 (normRow5.getD 26 .L) = true := rfl
private theorem c_5_27 : normCellOk_C 5 27 (normRow5.getD 27 .L) = true := rfl
private theorem c_5_28 : normCellOk_C 5 28 (normRow5.getD 28 .L) = true := rfl
private theorem c_5_29 : normCellOk_C 5 29 (normRow5.getD 29 .L) = true := rfl
private theorem c_5_30 : normCellOk_C 5 30 (normRow5.getD 30 .L) = true := rfl
private theorem c_5_31 : normCellOk_C 5 31 (normRow5.getD 31 .L) = true := rfl

private theorem normRow_ok_C {ks : ℕ} {row : Array CertTree}
    (h0 : normCellOk_C ks 0 (row.getD 0 .L) = true)
    (h1 : normCellOk_C ks 1 (row.getD 1 .L) = true)
    (h2 : normCellOk_C ks 2 (row.getD 2 .L) = true)
    (h3 : normCellOk_C ks 3 (row.getD 3 .L) = true)
    (h4 : normCellOk_C ks 4 (row.getD 4 .L) = true)
    (h5 : normCellOk_C ks 5 (row.getD 5 .L) = true)
    (h6 : normCellOk_C ks 6 (row.getD 6 .L) = true)
    (h7 : normCellOk_C ks 7 (row.getD 7 .L) = true)
    (h8 : normCellOk_C ks 8 (row.getD 8 .L) = true)
    (h9 : normCellOk_C ks 9 (row.getD 9 .L) = true)
    (h10 : normCellOk_C ks 10 (row.getD 10 .L) = true)
    (h11 : normCellOk_C ks 11 (row.getD 11 .L) = true)
    (h12 : normCellOk_C ks 12 (row.getD 12 .L) = true)
    (h13 : normCellOk_C ks 13 (row.getD 13 .L) = true)
    (h14 : normCellOk_C ks 14 (row.getD 14 .L) = true)
    (h15 : normCellOk_C ks 15 (row.getD 15 .L) = true)
    (h16 : normCellOk_C ks 16 (row.getD 16 .L) = true)
    (h17 : normCellOk_C ks 17 (row.getD 17 .L) = true)
    (h18 : normCellOk_C ks 18 (row.getD 18 .L) = true)
    (h19 : normCellOk_C ks 19 (row.getD 19 .L) = true)
    (h20 : normCellOk_C ks 20 (row.getD 20 .L) = true)
    (h21 : normCellOk_C ks 21 (row.getD 21 .L) = true)
    (h22 : normCellOk_C ks 22 (row.getD 22 .L) = true)
    (h23 : normCellOk_C ks 23 (row.getD 23 .L) = true)
    (h24 : normCellOk_C ks 24 (row.getD 24 .L) = true)
    (h25 : normCellOk_C ks 25 (row.getD 25 .L) = true)
    (h26 : normCellOk_C ks 26 (row.getD 26 .L) = true)
    (h27 : normCellOk_C ks 27 (row.getD 27 .L) = true)
    (h28 : normCellOk_C ks 28 (row.getD 28 .L) = true)
    (h29 : normCellOk_C ks 29 (row.getD 29 .L) = true)
    (h30 : normCellOk_C ks 30 (row.getD 30 .L) = true)
    (h31 : normCellOk_C ks 31 (row.getD 31 .L) = true)
    : (List.range 32).all (fun k ↦
      checkCertCellAff 1048576 normSpec normVint ks k (row.getD k .L)) = true := by
  have hr : List.range 32 =
      [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15,
       16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] := rfl
  rw [hr]
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
    h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31⟩

/-- Verified `32`-cell affine quadtree certificate for `normRow4`. -/
theorem normRow4_check : (List.range 32).all (fun k ↦
    checkCertCellAff 1048576 normSpec normVint 4 k (normRow4.getD k .L)) = true := by
  exact normRow_ok_C c_4_0 c_4_1 c_4_2 c_4_3 c_4_4 c_4_5 c_4_6 c_4_7 c_4_8 c_4_9 c_4_10
    c_4_11 c_4_12 c_4_13 c_4_14 c_4_15 c_4_16 c_4_17 c_4_18 c_4_19 c_4_20 c_4_21
    c_4_22 c_4_23 c_4_24 c_4_25 c_4_26 c_4_27 c_4_28 c_4_29 c_4_30 c_4_31

/-- Verified `32`-cell affine quadtree certificate for `normRow5`. -/
theorem normRow5_check : (List.range 32).all (fun k ↦
    checkCertCellAff 1048576 normSpec normVint 5 k (normRow5.getD k .L)) = true := by
  exact normRow_ok_C c_5_0 c_5_1 c_5_2 c_5_3 c_5_4 c_5_5 c_5_6 c_5_7 c_5_8 c_5_9 c_5_10
    c_5_11 c_5_12 c_5_13 c_5_14 c_5_15 c_5_16 c_5_17 c_5_18 c_5_19 c_5_20 c_5_21
    c_5_22 c_5_23 c_5_24 c_5_25 c_5_26 c_5_27 c_5_28 c_5_29 c_5_30 c_5_31

end Papers.arxiv_2305_18471
