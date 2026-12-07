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
# AdaGrad-Norm Affine Quadtree Certificate Verification: Rows 10–11 (Theorem 5)

Verifies by kernel reduction (`rfl`) the `64` cells of rows `10` and `11` of `normTrees`.
-/

public section

namespace Papers.arxiv_2305_18471

private def normCellOk_F (ks k : ℕ) (t : CertTree) : Bool :=
  checkCertCellAff 1048576 normSpec normVint ks k t

private theorem c_10_0 : normCellOk_F 10 0 (normRow10.getD 0 .L) = true := rfl
private theorem c_10_1 : normCellOk_F 10 1 (normRow10.getD 1 .L) = true := rfl
private theorem c_10_2 : normCellOk_F 10 2 (normRow10.getD 2 .L) = true := rfl
private theorem c_10_3 : normCellOk_F 10 3 (normRow10.getD 3 .L) = true := rfl
private theorem c_10_4 : normCellOk_F 10 4 (normRow10.getD 4 .L) = true := rfl
private theorem c_10_5 : normCellOk_F 10 5 (normRow10.getD 5 .L) = true := rfl
private theorem c_10_6 : normCellOk_F 10 6 (normRow10.getD 6 .L) = true := rfl
private theorem c_10_7 : normCellOk_F 10 7 (normRow10.getD 7 .L) = true := rfl
private theorem c_10_8 : normCellOk_F 10 8 (normRow10.getD 8 .L) = true := rfl
private theorem c_10_9 : normCellOk_F 10 9 (normRow10.getD 9 .L) = true := rfl
private theorem c_10_10 : normCellOk_F 10 10 (normRow10.getD 10 .L) = true := rfl
private theorem c_10_11 : normCellOk_F 10 11 (normRow10.getD 11 .L) = true := rfl
private theorem c_10_12 : normCellOk_F 10 12 (normRow10.getD 12 .L) = true := rfl
private theorem c_10_13 : normCellOk_F 10 13 (normRow10.getD 13 .L) = true := rfl
private theorem c_10_14 : normCellOk_F 10 14 (normRow10.getD 14 .L) = true := rfl
private theorem c_10_15 : normCellOk_F 10 15 (normRow10.getD 15 .L) = true := rfl
private theorem c_10_16 : normCellOk_F 10 16 (normRow10.getD 16 .L) = true := rfl
private theorem c_10_17 : normCellOk_F 10 17 (normRow10.getD 17 .L) = true := rfl
private theorem c_10_18 : normCellOk_F 10 18 (normRow10.getD 18 .L) = true := rfl
private theorem c_10_19 : normCellOk_F 10 19 (normRow10.getD 19 .L) = true := rfl
private theorem c_10_20 : normCellOk_F 10 20 (normRow10.getD 20 .L) = true := rfl
private theorem c_10_21 : normCellOk_F 10 21 (normRow10.getD 21 .L) = true := rfl
private theorem c_10_22 : normCellOk_F 10 22 (normRow10.getD 22 .L) = true := rfl
private theorem c_10_23 : normCellOk_F 10 23 (normRow10.getD 23 .L) = true := rfl
private theorem c_10_24 : normCellOk_F 10 24 (normRow10.getD 24 .L) = true := rfl
private theorem c_10_25 : normCellOk_F 10 25 (normRow10.getD 25 .L) = true := rfl
private theorem c_10_26 : normCellOk_F 10 26 (normRow10.getD 26 .L) = true := rfl
private theorem c_10_27 : normCellOk_F 10 27 (normRow10.getD 27 .L) = true := rfl
private theorem c_10_28 : normCellOk_F 10 28 (normRow10.getD 28 .L) = true := rfl
private theorem c_10_29 : normCellOk_F 10 29 (normRow10.getD 29 .L) = true := rfl
private theorem c_10_30 : normCellOk_F 10 30 (normRow10.getD 30 .L) = true := rfl
private theorem c_10_31 : normCellOk_F 10 31 (normRow10.getD 31 .L) = true := rfl
private theorem c_11_0 : normCellOk_F 11 0 (normRow11.getD 0 .L) = true := rfl
private theorem c_11_1 : normCellOk_F 11 1 (normRow11.getD 1 .L) = true := rfl
private theorem c_11_2 : normCellOk_F 11 2 (normRow11.getD 2 .L) = true := rfl
private theorem c_11_3 : normCellOk_F 11 3 (normRow11.getD 3 .L) = true := rfl
private theorem c_11_4 : normCellOk_F 11 4 (normRow11.getD 4 .L) = true := rfl
private theorem c_11_5 : normCellOk_F 11 5 (normRow11.getD 5 .L) = true := rfl
private theorem c_11_6 : normCellOk_F 11 6 (normRow11.getD 6 .L) = true := rfl
private theorem c_11_7 : normCellOk_F 11 7 (normRow11.getD 7 .L) = true := rfl
private theorem c_11_8 : normCellOk_F 11 8 (normRow11.getD 8 .L) = true := rfl
private theorem c_11_9 : normCellOk_F 11 9 (normRow11.getD 9 .L) = true := rfl
private theorem c_11_10 : normCellOk_F 11 10 (normRow11.getD 10 .L) = true := rfl
private theorem c_11_11 : normCellOk_F 11 11 (normRow11.getD 11 .L) = true := rfl
private theorem c_11_12 : normCellOk_F 11 12 (normRow11.getD 12 .L) = true := rfl
private theorem c_11_13 : normCellOk_F 11 13 (normRow11.getD 13 .L) = true := rfl
private theorem c_11_14 : normCellOk_F 11 14 (normRow11.getD 14 .L) = true := rfl
private theorem c_11_15 : normCellOk_F 11 15 (normRow11.getD 15 .L) = true := rfl
private theorem c_11_16 : normCellOk_F 11 16 (normRow11.getD 16 .L) = true := rfl
private theorem c_11_17 : normCellOk_F 11 17 (normRow11.getD 17 .L) = true := rfl
private theorem c_11_18 : normCellOk_F 11 18 (normRow11.getD 18 .L) = true := rfl
private theorem c_11_19 : normCellOk_F 11 19 (normRow11.getD 19 .L) = true := rfl
private theorem c_11_20 : normCellOk_F 11 20 (normRow11.getD 20 .L) = true := rfl
private theorem c_11_21 : normCellOk_F 11 21 (normRow11.getD 21 .L) = true := rfl
private theorem c_11_22 : normCellOk_F 11 22 (normRow11.getD 22 .L) = true := rfl
private theorem c_11_23 : normCellOk_F 11 23 (normRow11.getD 23 .L) = true := rfl
private theorem c_11_24 : normCellOk_F 11 24 (normRow11.getD 24 .L) = true := rfl
private theorem c_11_25 : normCellOk_F 11 25 (normRow11.getD 25 .L) = true := rfl
private theorem c_11_26 : normCellOk_F 11 26 (normRow11.getD 26 .L) = true := rfl
private theorem c_11_27 : normCellOk_F 11 27 (normRow11.getD 27 .L) = true := rfl
private theorem c_11_28 : normCellOk_F 11 28 (normRow11.getD 28 .L) = true := rfl
private theorem c_11_29 : normCellOk_F 11 29 (normRow11.getD 29 .L) = true := rfl
private theorem c_11_30 : normCellOk_F 11 30 (normRow11.getD 30 .L) = true := rfl
private theorem c_11_31 : normCellOk_F 11 31 (normRow11.getD 31 .L) = true := rfl

private theorem normRow_ok_F {ks : ℕ} {row : Array CertTree}
    (h0 : normCellOk_F ks 0 (row.getD 0 .L) = true)
    (h1 : normCellOk_F ks 1 (row.getD 1 .L) = true)
    (h2 : normCellOk_F ks 2 (row.getD 2 .L) = true)
    (h3 : normCellOk_F ks 3 (row.getD 3 .L) = true)
    (h4 : normCellOk_F ks 4 (row.getD 4 .L) = true)
    (h5 : normCellOk_F ks 5 (row.getD 5 .L) = true)
    (h6 : normCellOk_F ks 6 (row.getD 6 .L) = true)
    (h7 : normCellOk_F ks 7 (row.getD 7 .L) = true)
    (h8 : normCellOk_F ks 8 (row.getD 8 .L) = true)
    (h9 : normCellOk_F ks 9 (row.getD 9 .L) = true)
    (h10 : normCellOk_F ks 10 (row.getD 10 .L) = true)
    (h11 : normCellOk_F ks 11 (row.getD 11 .L) = true)
    (h12 : normCellOk_F ks 12 (row.getD 12 .L) = true)
    (h13 : normCellOk_F ks 13 (row.getD 13 .L) = true)
    (h14 : normCellOk_F ks 14 (row.getD 14 .L) = true)
    (h15 : normCellOk_F ks 15 (row.getD 15 .L) = true)
    (h16 : normCellOk_F ks 16 (row.getD 16 .L) = true)
    (h17 : normCellOk_F ks 17 (row.getD 17 .L) = true)
    (h18 : normCellOk_F ks 18 (row.getD 18 .L) = true)
    (h19 : normCellOk_F ks 19 (row.getD 19 .L) = true)
    (h20 : normCellOk_F ks 20 (row.getD 20 .L) = true)
    (h21 : normCellOk_F ks 21 (row.getD 21 .L) = true)
    (h22 : normCellOk_F ks 22 (row.getD 22 .L) = true)
    (h23 : normCellOk_F ks 23 (row.getD 23 .L) = true)
    (h24 : normCellOk_F ks 24 (row.getD 24 .L) = true)
    (h25 : normCellOk_F ks 25 (row.getD 25 .L) = true)
    (h26 : normCellOk_F ks 26 (row.getD 26 .L) = true)
    (h27 : normCellOk_F ks 27 (row.getD 27 .L) = true)
    (h28 : normCellOk_F ks 28 (row.getD 28 .L) = true)
    (h29 : normCellOk_F ks 29 (row.getD 29 .L) = true)
    (h30 : normCellOk_F ks 30 (row.getD 30 .L) = true)
    (h31 : normCellOk_F ks 31 (row.getD 31 .L) = true)
    : (List.range 32).all (fun k ↦
      checkCertCellAff 1048576 normSpec normVint ks k (row.getD k .L)) = true := by
  have hr : List.range 32 =
      [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15,
       16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] := rfl
  rw [hr]
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
    h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31⟩

/-- Verified `32`-cell affine quadtree certificate for `normRow10`. -/
theorem normRow10_check : (List.range 32).all (fun k ↦
    checkCertCellAff 1048576 normSpec normVint 10 k (normRow10.getD k .L)) = true := by
  exact normRow_ok_F c_10_0 c_10_1 c_10_2 c_10_3 c_10_4 c_10_5 c_10_6 c_10_7 c_10_8 c_10_9 c_10_10
    c_10_11 c_10_12 c_10_13 c_10_14 c_10_15 c_10_16 c_10_17 c_10_18 c_10_19 c_10_20 c_10_21
    c_10_22 c_10_23 c_10_24 c_10_25 c_10_26 c_10_27 c_10_28 c_10_29 c_10_30 c_10_31

/-- Verified `32`-cell affine quadtree certificate for `normRow11`. -/
theorem normRow11_check : (List.range 32).all (fun k ↦
    checkCertCellAff 1048576 normSpec normVint 11 k (normRow11.getD k .L)) = true := by
  exact normRow_ok_F c_11_0 c_11_1 c_11_2 c_11_3 c_11_4 c_11_5 c_11_6 c_11_7 c_11_8 c_11_9 c_11_10
    c_11_11 c_11_12 c_11_13 c_11_14 c_11_15 c_11_16 c_11_17 c_11_18 c_11_19 c_11_20 c_11_21
    c_11_22 c_11_23 c_11_24 c_11_25 c_11_26 c_11_27 c_11_28 c_11_29 c_11_30 c_11_31

end Papers.arxiv_2305_18471
