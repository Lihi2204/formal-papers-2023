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

/-!
# AdaGrad-Norm Affine Quadtree Certificate Verification: Rows 2–3 (Theorem 5)

Verifies by kernel reduction (`rfl`) the `64` cells of rows `2` and `3` of `normTrees`.
-/

public section

namespace Papers.arxiv_2305_18471

private def normCellOk_B (ks k : ℕ) (t : CertTree) : Bool :=
  checkCertCellAff 1048576 normSpec normVint ks k t

private theorem c_2_0 : normCellOk_B 2 0 (normRow2.getD 0 .L) = true := rfl
private theorem c_2_1 : normCellOk_B 2 1 (normRow2.getD 1 .L) = true := rfl
private theorem c_2_2 : normCellOk_B 2 2 (normRow2.getD 2 .L) = true := rfl
private theorem c_2_3 : normCellOk_B 2 3 (normRow2.getD 3 .L) = true := rfl
private theorem c_2_4 : normCellOk_B 2 4 (normRow2.getD 4 .L) = true := rfl
private theorem c_2_5 : normCellOk_B 2 5 (normRow2.getD 5 .L) = true := rfl
private theorem c_2_6 : normCellOk_B 2 6 (normRow2.getD 6 .L) = true := rfl
private theorem c_2_7 : normCellOk_B 2 7 (normRow2.getD 7 .L) = true := rfl
private theorem c_2_8 : normCellOk_B 2 8 (normRow2.getD 8 .L) = true := rfl
private theorem c_2_9 : normCellOk_B 2 9 (normRow2.getD 9 .L) = true := rfl
private theorem c_2_10 : normCellOk_B 2 10 (normRow2.getD 10 .L) = true := rfl
private theorem c_2_11 : normCellOk_B 2 11 (normRow2.getD 11 .L) = true := rfl
private theorem c_2_12 : normCellOk_B 2 12 (normRow2.getD 12 .L) = true := rfl
private theorem c_2_13 : normCellOk_B 2 13 (normRow2.getD 13 .L) = true := rfl
private theorem c_2_14 : normCellOk_B 2 14 (normRow2.getD 14 .L) = true := rfl
private theorem c_2_15 : normCellOk_B 2 15 (normRow2.getD 15 .L) = true := rfl
private theorem c_2_16 : normCellOk_B 2 16 (normRow2.getD 16 .L) = true := rfl
private theorem c_2_17 : normCellOk_B 2 17 (normRow2.getD 17 .L) = true := rfl
private theorem c_2_18 : normCellOk_B 2 18 (normRow2.getD 18 .L) = true := rfl
private theorem c_2_19 : normCellOk_B 2 19 (normRow2.getD 19 .L) = true := rfl
private theorem c_2_20 : normCellOk_B 2 20 (normRow2.getD 20 .L) = true := rfl
private theorem c_2_21 : normCellOk_B 2 21 (normRow2.getD 21 .L) = true := rfl
private theorem c_2_22 : normCellOk_B 2 22 (normRow2.getD 22 .L) = true := rfl
private theorem c_2_23 : normCellOk_B 2 23 (normRow2.getD 23 .L) = true := rfl
private theorem c_2_24 : normCellOk_B 2 24 (normRow2.getD 24 .L) = true := rfl
private theorem c_2_25 : normCellOk_B 2 25 (normRow2.getD 25 .L) = true := rfl
private theorem c_2_26 : normCellOk_B 2 26 (normRow2.getD 26 .L) = true := rfl
private theorem c_2_27 : normCellOk_B 2 27 (normRow2.getD 27 .L) = true := rfl
private theorem c_2_28 : normCellOk_B 2 28 (normRow2.getD 28 .L) = true := rfl
private theorem c_2_29 : normCellOk_B 2 29 (normRow2.getD 29 .L) = true := rfl
private theorem c_2_30 : normCellOk_B 2 30 (normRow2.getD 30 .L) = true := rfl
private theorem c_2_31 : normCellOk_B 2 31 (normRow2.getD 31 .L) = true := rfl
private theorem c_3_0 : normCellOk_B 3 0 (normRow3.getD 0 .L) = true := rfl
private theorem c_3_1 : normCellOk_B 3 1 (normRow3.getD 1 .L) = true := rfl
private theorem c_3_2 : normCellOk_B 3 2 (normRow3.getD 2 .L) = true := rfl
private theorem c_3_3 : normCellOk_B 3 3 (normRow3.getD 3 .L) = true := rfl
private theorem c_3_4 : normCellOk_B 3 4 (normRow3.getD 4 .L) = true := rfl
private theorem c_3_5 : normCellOk_B 3 5 (normRow3.getD 5 .L) = true := rfl
private theorem c_3_6 : normCellOk_B 3 6 (normRow3.getD 6 .L) = true := rfl
private theorem c_3_7 : normCellOk_B 3 7 (normRow3.getD 7 .L) = true := rfl
private theorem c_3_8 : normCellOk_B 3 8 (normRow3.getD 8 .L) = true := rfl
private theorem c_3_9 : normCellOk_B 3 9 (normRow3.getD 9 .L) = true := rfl
private theorem c_3_10 : normCellOk_B 3 10 (normRow3.getD 10 .L) = true := rfl
private theorem c_3_11 : normCellOk_B 3 11 (normRow3.getD 11 .L) = true := rfl
private theorem c_3_12 : normCellOk_B 3 12 (normRow3.getD 12 .L) = true := rfl
private theorem c_3_13 : normCellOk_B 3 13 (normRow3.getD 13 .L) = true := rfl
private theorem c_3_14 : normCellOk_B 3 14 (normRow3.getD 14 .L) = true := rfl
private theorem c_3_15 : normCellOk_B 3 15 (normRow3.getD 15 .L) = true := rfl
private theorem c_3_16 : normCellOk_B 3 16 (normRow3.getD 16 .L) = true := rfl
private theorem c_3_17 : normCellOk_B 3 17 (normRow3.getD 17 .L) = true := rfl
private theorem c_3_18 : normCellOk_B 3 18 (normRow3.getD 18 .L) = true := rfl
private theorem c_3_19 : normCellOk_B 3 19 (normRow3.getD 19 .L) = true := rfl
private theorem c_3_20 : normCellOk_B 3 20 (normRow3.getD 20 .L) = true := rfl
private theorem c_3_21 : normCellOk_B 3 21 (normRow3.getD 21 .L) = true := rfl
private theorem c_3_22 : normCellOk_B 3 22 (normRow3.getD 22 .L) = true := rfl
private theorem c_3_23 : normCellOk_B 3 23 (normRow3.getD 23 .L) = true := rfl
private theorem c_3_24 : normCellOk_B 3 24 (normRow3.getD 24 .L) = true := rfl
private theorem c_3_25 : normCellOk_B 3 25 (normRow3.getD 25 .L) = true := rfl
private theorem c_3_26 : normCellOk_B 3 26 (normRow3.getD 26 .L) = true := rfl
private theorem c_3_27 : normCellOk_B 3 27 (normRow3.getD 27 .L) = true := rfl
private theorem c_3_28 : normCellOk_B 3 28 (normRow3.getD 28 .L) = true := rfl
private theorem c_3_29 : normCellOk_B 3 29 (normRow3.getD 29 .L) = true := rfl
private theorem c_3_30 : normCellOk_B 3 30 (normRow3.getD 30 .L) = true := rfl
private theorem c_3_31 : normCellOk_B 3 31 (normRow3.getD 31 .L) = true := rfl

private theorem normRow_ok_B {ks : ℕ} {row : Array CertTree}
    (h0 : normCellOk_B ks 0 (row.getD 0 .L) = true)
    (h1 : normCellOk_B ks 1 (row.getD 1 .L) = true)
    (h2 : normCellOk_B ks 2 (row.getD 2 .L) = true)
    (h3 : normCellOk_B ks 3 (row.getD 3 .L) = true)
    (h4 : normCellOk_B ks 4 (row.getD 4 .L) = true)
    (h5 : normCellOk_B ks 5 (row.getD 5 .L) = true)
    (h6 : normCellOk_B ks 6 (row.getD 6 .L) = true)
    (h7 : normCellOk_B ks 7 (row.getD 7 .L) = true)
    (h8 : normCellOk_B ks 8 (row.getD 8 .L) = true)
    (h9 : normCellOk_B ks 9 (row.getD 9 .L) = true)
    (h10 : normCellOk_B ks 10 (row.getD 10 .L) = true)
    (h11 : normCellOk_B ks 11 (row.getD 11 .L) = true)
    (h12 : normCellOk_B ks 12 (row.getD 12 .L) = true)
    (h13 : normCellOk_B ks 13 (row.getD 13 .L) = true)
    (h14 : normCellOk_B ks 14 (row.getD 14 .L) = true)
    (h15 : normCellOk_B ks 15 (row.getD 15 .L) = true)
    (h16 : normCellOk_B ks 16 (row.getD 16 .L) = true)
    (h17 : normCellOk_B ks 17 (row.getD 17 .L) = true)
    (h18 : normCellOk_B ks 18 (row.getD 18 .L) = true)
    (h19 : normCellOk_B ks 19 (row.getD 19 .L) = true)
    (h20 : normCellOk_B ks 20 (row.getD 20 .L) = true)
    (h21 : normCellOk_B ks 21 (row.getD 21 .L) = true)
    (h22 : normCellOk_B ks 22 (row.getD 22 .L) = true)
    (h23 : normCellOk_B ks 23 (row.getD 23 .L) = true)
    (h24 : normCellOk_B ks 24 (row.getD 24 .L) = true)
    (h25 : normCellOk_B ks 25 (row.getD 25 .L) = true)
    (h26 : normCellOk_B ks 26 (row.getD 26 .L) = true)
    (h27 : normCellOk_B ks 27 (row.getD 27 .L) = true)
    (h28 : normCellOk_B ks 28 (row.getD 28 .L) = true)
    (h29 : normCellOk_B ks 29 (row.getD 29 .L) = true)
    (h30 : normCellOk_B ks 30 (row.getD 30 .L) = true)
    (h31 : normCellOk_B ks 31 (row.getD 31 .L) = true)
    : (List.range 32).all (fun k ↦
      checkCertCellAff 1048576 normSpec normVint ks k (row.getD k .L)) = true := by
  have hr : List.range 32 =
      [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15,
       16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] := rfl
  rw [hr]
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
    h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31⟩

/-- Verified `32`-cell affine quadtree certificate for `normRow2`. -/
theorem normRow2_check : (List.range 32).all (fun k ↦
    checkCertCellAff 1048576 normSpec normVint 2 k (normRow2.getD k .L)) = true := by
  exact normRow_ok_B c_2_0 c_2_1 c_2_2 c_2_3 c_2_4 c_2_5 c_2_6 c_2_7 c_2_8 c_2_9 c_2_10
    c_2_11 c_2_12 c_2_13 c_2_14 c_2_15 c_2_16 c_2_17 c_2_18 c_2_19 c_2_20 c_2_21
    c_2_22 c_2_23 c_2_24 c_2_25 c_2_26 c_2_27 c_2_28 c_2_29 c_2_30 c_2_31

/-- Verified `32`-cell affine quadtree certificate for `normRow3`. -/
theorem normRow3_check : (List.range 32).all (fun k ↦
    checkCertCellAff 1048576 normSpec normVint 3 k (normRow3.getD k .L)) = true := by
  exact normRow_ok_B c_3_0 c_3_1 c_3_2 c_3_3 c_3_4 c_3_5 c_3_6 c_3_7 c_3_8 c_3_9 c_3_10
    c_3_11 c_3_12 c_3_13 c_3_14 c_3_15 c_3_16 c_3_17 c_3_18 c_3_19 c_3_20 c_3_21
    c_3_22 c_3_23 c_3_24 c_3_25 c_3_26 c_3_27 c_3_28 c_3_29 c_3_30 c_3_31

end Papers.arxiv_2305_18471
