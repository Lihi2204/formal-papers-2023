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
# AdaGrad-Norm Affine Quadtree Certificate Verification: Rows 0–1 (Theorem 5)

Verifies by kernel reduction (`rfl`) the `64` cells of rows `0` and `1` of `normTrees`.
-/

public section

namespace Papers.arxiv_2305_18471

private def normCellOk_A (ks k : ℕ) (t : CertTree) : Bool :=
  checkCertCellAff 1048576 normSpec normVint ks k t

private theorem c_0_0 : normCellOk_A 0 0 (normRow0.getD 0 .L) = true := rfl
private theorem c_0_1 : normCellOk_A 0 1 (normRow0.getD 1 .L) = true := rfl
private theorem c_0_2 : normCellOk_A 0 2 (normRow0.getD 2 .L) = true := rfl
private theorem c_0_3 : normCellOk_A 0 3 (normRow0.getD 3 .L) = true := rfl
private theorem c_0_4 : normCellOk_A 0 4 (normRow0.getD 4 .L) = true := rfl
private theorem c_0_5 : normCellOk_A 0 5 (normRow0.getD 5 .L) = true := rfl
private theorem c_0_6 : normCellOk_A 0 6 (normRow0.getD 6 .L) = true := rfl
private theorem c_0_7 : normCellOk_A 0 7 (normRow0.getD 7 .L) = true := rfl
private theorem c_0_8 : normCellOk_A 0 8 (normRow0.getD 8 .L) = true := rfl
private theorem c_0_9 : normCellOk_A 0 9 (normRow0.getD 9 .L) = true := rfl
private theorem c_0_10 : normCellOk_A 0 10 (normRow0.getD 10 .L) = true := rfl
private theorem c_0_11 : normCellOk_A 0 11 (normRow0.getD 11 .L) = true := rfl
private theorem c_0_12 : normCellOk_A 0 12 (normRow0.getD 12 .L) = true := rfl
private theorem c_0_13 : normCellOk_A 0 13 (normRow0.getD 13 .L) = true := rfl
private theorem c_0_14 : normCellOk_A 0 14 (normRow0.getD 14 .L) = true := rfl
private theorem c_0_15 : normCellOk_A 0 15 (normRow0.getD 15 .L) = true := rfl
private theorem c_0_16 : normCellOk_A 0 16 (normRow0.getD 16 .L) = true := rfl
private theorem c_0_17 : normCellOk_A 0 17 (normRow0.getD 17 .L) = true := rfl
private theorem c_0_18 : normCellOk_A 0 18 (normRow0.getD 18 .L) = true := rfl
private theorem c_0_19 : normCellOk_A 0 19 (normRow0.getD 19 .L) = true := rfl
private theorem c_0_20 : normCellOk_A 0 20 (normRow0.getD 20 .L) = true := rfl
private theorem c_0_21 : normCellOk_A 0 21 (normRow0.getD 21 .L) = true := rfl
private theorem c_0_22 : normCellOk_A 0 22 (normRow0.getD 22 .L) = true := rfl
private theorem c_0_23 : normCellOk_A 0 23 (normRow0.getD 23 .L) = true := rfl
private theorem c_0_24 : normCellOk_A 0 24 (normRow0.getD 24 .L) = true := rfl
private theorem c_0_25 : normCellOk_A 0 25 (normRow0.getD 25 .L) = true := rfl
private theorem c_0_26 : normCellOk_A 0 26 (normRow0.getD 26 .L) = true := rfl
private theorem c_0_27 : normCellOk_A 0 27 (normRow0.getD 27 .L) = true := rfl
private theorem c_0_28 : normCellOk_A 0 28 (normRow0.getD 28 .L) = true := rfl
private theorem c_0_29 : normCellOk_A 0 29 (normRow0.getD 29 .L) = true := rfl
private theorem c_0_30 : normCellOk_A 0 30 (normRow0.getD 30 .L) = true := rfl
private theorem c_0_31 : normCellOk_A 0 31 (normRow0.getD 31 .L) = true := rfl
private theorem c_1_0 : normCellOk_A 1 0 (normRow1.getD 0 .L) = true := rfl
private theorem c_1_1 : normCellOk_A 1 1 (normRow1.getD 1 .L) = true := rfl
private theorem c_1_2 : normCellOk_A 1 2 (normRow1.getD 2 .L) = true := rfl
private theorem c_1_3 : normCellOk_A 1 3 (normRow1.getD 3 .L) = true := rfl
private theorem c_1_4 : normCellOk_A 1 4 (normRow1.getD 4 .L) = true := rfl
private theorem c_1_5 : normCellOk_A 1 5 (normRow1.getD 5 .L) = true := rfl
private theorem c_1_6 : normCellOk_A 1 6 (normRow1.getD 6 .L) = true := rfl
private theorem c_1_7 : normCellOk_A 1 7 (normRow1.getD 7 .L) = true := rfl
private theorem c_1_8 : normCellOk_A 1 8 (normRow1.getD 8 .L) = true := rfl
private theorem c_1_9 : normCellOk_A 1 9 (normRow1.getD 9 .L) = true := rfl
private theorem c_1_10 : normCellOk_A 1 10 (normRow1.getD 10 .L) = true := rfl
private theorem c_1_11 : normCellOk_A 1 11 (normRow1.getD 11 .L) = true := rfl
private theorem c_1_12 : normCellOk_A 1 12 (normRow1.getD 12 .L) = true := rfl
private theorem c_1_13 : normCellOk_A 1 13 (normRow1.getD 13 .L) = true := rfl
private theorem c_1_14 : normCellOk_A 1 14 (normRow1.getD 14 .L) = true := rfl
private theorem c_1_15 : normCellOk_A 1 15 (normRow1.getD 15 .L) = true := rfl
private theorem c_1_16 : normCellOk_A 1 16 (normRow1.getD 16 .L) = true := rfl
private theorem c_1_17 : normCellOk_A 1 17 (normRow1.getD 17 .L) = true := rfl
private theorem c_1_18 : normCellOk_A 1 18 (normRow1.getD 18 .L) = true := rfl
private theorem c_1_19 : normCellOk_A 1 19 (normRow1.getD 19 .L) = true := rfl
private theorem c_1_20 : normCellOk_A 1 20 (normRow1.getD 20 .L) = true := rfl
private theorem c_1_21 : normCellOk_A 1 21 (normRow1.getD 21 .L) = true := rfl
private theorem c_1_22 : normCellOk_A 1 22 (normRow1.getD 22 .L) = true := rfl
private theorem c_1_23 : normCellOk_A 1 23 (normRow1.getD 23 .L) = true := rfl
private theorem c_1_24 : normCellOk_A 1 24 (normRow1.getD 24 .L) = true := rfl
private theorem c_1_25 : normCellOk_A 1 25 (normRow1.getD 25 .L) = true := rfl
private theorem c_1_26 : normCellOk_A 1 26 (normRow1.getD 26 .L) = true := rfl
private theorem c_1_27 : normCellOk_A 1 27 (normRow1.getD 27 .L) = true := rfl
private theorem c_1_28 : normCellOk_A 1 28 (normRow1.getD 28 .L) = true := rfl
private theorem c_1_29 : normCellOk_A 1 29 (normRow1.getD 29 .L) = true := rfl
private theorem c_1_30 : normCellOk_A 1 30 (normRow1.getD 30 .L) = true := rfl
private theorem c_1_31 : normCellOk_A 1 31 (normRow1.getD 31 .L) = true := rfl

private theorem normRow_ok_A {ks : ℕ} {row : Array CertTree}
    (h0 : normCellOk_A ks 0 (row.getD 0 .L) = true)
    (h1 : normCellOk_A ks 1 (row.getD 1 .L) = true)
    (h2 : normCellOk_A ks 2 (row.getD 2 .L) = true)
    (h3 : normCellOk_A ks 3 (row.getD 3 .L) = true)
    (h4 : normCellOk_A ks 4 (row.getD 4 .L) = true)
    (h5 : normCellOk_A ks 5 (row.getD 5 .L) = true)
    (h6 : normCellOk_A ks 6 (row.getD 6 .L) = true)
    (h7 : normCellOk_A ks 7 (row.getD 7 .L) = true)
    (h8 : normCellOk_A ks 8 (row.getD 8 .L) = true)
    (h9 : normCellOk_A ks 9 (row.getD 9 .L) = true)
    (h10 : normCellOk_A ks 10 (row.getD 10 .L) = true)
    (h11 : normCellOk_A ks 11 (row.getD 11 .L) = true)
    (h12 : normCellOk_A ks 12 (row.getD 12 .L) = true)
    (h13 : normCellOk_A ks 13 (row.getD 13 .L) = true)
    (h14 : normCellOk_A ks 14 (row.getD 14 .L) = true)
    (h15 : normCellOk_A ks 15 (row.getD 15 .L) = true)
    (h16 : normCellOk_A ks 16 (row.getD 16 .L) = true)
    (h17 : normCellOk_A ks 17 (row.getD 17 .L) = true)
    (h18 : normCellOk_A ks 18 (row.getD 18 .L) = true)
    (h19 : normCellOk_A ks 19 (row.getD 19 .L) = true)
    (h20 : normCellOk_A ks 20 (row.getD 20 .L) = true)
    (h21 : normCellOk_A ks 21 (row.getD 21 .L) = true)
    (h22 : normCellOk_A ks 22 (row.getD 22 .L) = true)
    (h23 : normCellOk_A ks 23 (row.getD 23 .L) = true)
    (h24 : normCellOk_A ks 24 (row.getD 24 .L) = true)
    (h25 : normCellOk_A ks 25 (row.getD 25 .L) = true)
    (h26 : normCellOk_A ks 26 (row.getD 26 .L) = true)
    (h27 : normCellOk_A ks 27 (row.getD 27 .L) = true)
    (h28 : normCellOk_A ks 28 (row.getD 28 .L) = true)
    (h29 : normCellOk_A ks 29 (row.getD 29 .L) = true)
    (h30 : normCellOk_A ks 30 (row.getD 30 .L) = true)
    (h31 : normCellOk_A ks 31 (row.getD 31 .L) = true)
    : (List.range 32).all (fun k ↦
      checkCertCellAff 1048576 normSpec normVint ks k (row.getD k .L)) = true := by
  have hr : List.range 32 =
      [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15,
       16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] := rfl
  rw [hr]
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
    h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31⟩

/-- Verified `32`-cell affine quadtree certificate for `normRow0`. -/
theorem normRow0_check : (List.range 32).all (fun k ↦
    checkCertCellAff 1048576 normSpec normVint 0 k (normRow0.getD k .L)) = true := by
  exact normRow_ok_A c_0_0 c_0_1 c_0_2 c_0_3 c_0_4 c_0_5 c_0_6 c_0_7 c_0_8 c_0_9 c_0_10
    c_0_11 c_0_12 c_0_13 c_0_14 c_0_15 c_0_16 c_0_17 c_0_18 c_0_19 c_0_20 c_0_21
    c_0_22 c_0_23 c_0_24 c_0_25 c_0_26 c_0_27 c_0_28 c_0_29 c_0_30 c_0_31

/-- Verified `32`-cell affine quadtree certificate for `normRow1`. -/
theorem normRow1_check : (List.range 32).all (fun k ↦
    checkCertCellAff 1048576 normSpec normVint 1 k (normRow1.getD k .L)) = true := by
  exact normRow_ok_A c_1_0 c_1_1 c_1_2 c_1_3 c_1_4 c_1_5 c_1_6 c_1_7 c_1_8 c_1_9 c_1_10
    c_1_11 c_1_12 c_1_13 c_1_14 c_1_15 c_1_16 c_1_17 c_1_18 c_1_19 c_1_20 c_1_21
    c_1_22 c_1_23 c_1_24 c_1_25 c_1_26 c_1_27 c_1_28 c_1_29 c_1_30 c_1_31

end Papers.arxiv_2305_18471
