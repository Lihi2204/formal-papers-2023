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
# AdaGrad-Norm Affine Quadtree Certificate Verification: Rows 6–7 (Theorem 5)

Verifies by kernel reduction (`rfl`) the `64` cells of rows `6` and `7` of `normTrees`.
-/

public section

namespace Papers.arxiv_2305_18471

private def normCellOk_D (ks k : ℕ) (t : CertTree) : Bool :=
  checkCertCellAff 1048576 normSpec normVint ks k t

private theorem c_6_0 : normCellOk_D 6 0 (normRow6.getD 0 .L) = true := rfl
private theorem c_6_1 : normCellOk_D 6 1 (normRow6.getD 1 .L) = true := rfl
private theorem c_6_2 : normCellOk_D 6 2 (normRow6.getD 2 .L) = true := rfl
private theorem c_6_3 : normCellOk_D 6 3 (normRow6.getD 3 .L) = true := rfl
private theorem c_6_4 : normCellOk_D 6 4 (normRow6.getD 4 .L) = true := rfl
private theorem c_6_5 : normCellOk_D 6 5 (normRow6.getD 5 .L) = true := rfl
private theorem c_6_6 : normCellOk_D 6 6 (normRow6.getD 6 .L) = true := rfl
private theorem c_6_7 : normCellOk_D 6 7 (normRow6.getD 7 .L) = true := rfl
private theorem c_6_8 : normCellOk_D 6 8 (normRow6.getD 8 .L) = true := rfl
private theorem c_6_9 : normCellOk_D 6 9 (normRow6.getD 9 .L) = true := rfl
private theorem c_6_10 : normCellOk_D 6 10 (normRow6.getD 10 .L) = true := rfl
private theorem c_6_11 : normCellOk_D 6 11 (normRow6.getD 11 .L) = true := rfl
private theorem c_6_12 : normCellOk_D 6 12 (normRow6.getD 12 .L) = true := rfl
private theorem c_6_13 : normCellOk_D 6 13 (normRow6.getD 13 .L) = true := rfl
private theorem c_6_14 : normCellOk_D 6 14 (normRow6.getD 14 .L) = true := rfl
private theorem c_6_15 : normCellOk_D 6 15 (normRow6.getD 15 .L) = true := rfl
private theorem c_6_16 : normCellOk_D 6 16 (normRow6.getD 16 .L) = true := rfl
private theorem c_6_17 : normCellOk_D 6 17 (normRow6.getD 17 .L) = true := rfl
private theorem c_6_18 : normCellOk_D 6 18 (normRow6.getD 18 .L) = true := rfl
private theorem c_6_19 : normCellOk_D 6 19 (normRow6.getD 19 .L) = true := rfl
private theorem c_6_20 : normCellOk_D 6 20 (normRow6.getD 20 .L) = true := rfl
private theorem c_6_21 : normCellOk_D 6 21 (normRow6.getD 21 .L) = true := rfl
private theorem c_6_22 : normCellOk_D 6 22 (normRow6.getD 22 .L) = true := rfl
private theorem c_6_23 : normCellOk_D 6 23 (normRow6.getD 23 .L) = true := rfl
private theorem c_6_24 : normCellOk_D 6 24 (normRow6.getD 24 .L) = true := rfl
private theorem c_6_25 : normCellOk_D 6 25 (normRow6.getD 25 .L) = true := rfl
private theorem c_6_26 : normCellOk_D 6 26 (normRow6.getD 26 .L) = true := rfl
private theorem c_6_27 : normCellOk_D 6 27 (normRow6.getD 27 .L) = true := rfl
private theorem c_6_28 : normCellOk_D 6 28 (normRow6.getD 28 .L) = true := rfl
private theorem c_6_29 : normCellOk_D 6 29 (normRow6.getD 29 .L) = true := rfl
private theorem c_6_30 : normCellOk_D 6 30 (normRow6.getD 30 .L) = true := rfl
private theorem c_6_31 : normCellOk_D 6 31 (normRow6.getD 31 .L) = true := rfl
private theorem c_7_0 : normCellOk_D 7 0 (normRow7.getD 0 .L) = true := rfl
private theorem c_7_1 : normCellOk_D 7 1 (normRow7.getD 1 .L) = true := rfl
private theorem c_7_2 : normCellOk_D 7 2 (normRow7.getD 2 .L) = true := rfl
private theorem c_7_3 : normCellOk_D 7 3 (normRow7.getD 3 .L) = true := rfl
private theorem c_7_4 : normCellOk_D 7 4 (normRow7.getD 4 .L) = true := rfl
private theorem c_7_5 : normCellOk_D 7 5 (normRow7.getD 5 .L) = true := rfl
private theorem c_7_6 : normCellOk_D 7 6 (normRow7.getD 6 .L) = true := rfl
private theorem c_7_7 : normCellOk_D 7 7 (normRow7.getD 7 .L) = true := rfl
private theorem c_7_8 : normCellOk_D 7 8 (normRow7.getD 8 .L) = true := rfl
private theorem c_7_9 : normCellOk_D 7 9 (normRow7.getD 9 .L) = true := rfl
private theorem c_7_10 : normCellOk_D 7 10 (normRow7.getD 10 .L) = true := rfl
private theorem c_7_11 : normCellOk_D 7 11 (normRow7.getD 11 .L) = true := rfl
private theorem c_7_12 : normCellOk_D 7 12 (normRow7.getD 12 .L) = true := rfl
private theorem c_7_13 : normCellOk_D 7 13 (normRow7.getD 13 .L) = true := rfl
private theorem c_7_14 : normCellOk_D 7 14 (normRow7.getD 14 .L) = true := rfl
private theorem c_7_15 : normCellOk_D 7 15 (normRow7.getD 15 .L) = true := rfl
private theorem c_7_16 : normCellOk_D 7 16 (normRow7.getD 16 .L) = true := rfl
private theorem c_7_17 : normCellOk_D 7 17 (normRow7.getD 17 .L) = true := rfl
private theorem c_7_18 : normCellOk_D 7 18 (normRow7.getD 18 .L) = true := rfl
private theorem c_7_19 : normCellOk_D 7 19 (normRow7.getD 19 .L) = true := rfl
private theorem c_7_20 : normCellOk_D 7 20 (normRow7.getD 20 .L) = true := rfl
private theorem c_7_21 : normCellOk_D 7 21 (normRow7.getD 21 .L) = true := rfl
private theorem c_7_22 : normCellOk_D 7 22 (normRow7.getD 22 .L) = true := rfl
private theorem c_7_23 : normCellOk_D 7 23 (normRow7.getD 23 .L) = true := rfl
private theorem c_7_24 : normCellOk_D 7 24 (normRow7.getD 24 .L) = true := rfl
private theorem c_7_25 : normCellOk_D 7 25 (normRow7.getD 25 .L) = true := rfl
private theorem c_7_26 : normCellOk_D 7 26 (normRow7.getD 26 .L) = true := rfl
private theorem c_7_27 : normCellOk_D 7 27 (normRow7.getD 27 .L) = true := rfl
private theorem c_7_28 : normCellOk_D 7 28 (normRow7.getD 28 .L) = true := rfl
private theorem c_7_29 : normCellOk_D 7 29 (normRow7.getD 29 .L) = true := rfl
private theorem c_7_30 : normCellOk_D 7 30 (normRow7.getD 30 .L) = true := rfl
private theorem c_7_31 : normCellOk_D 7 31 (normRow7.getD 31 .L) = true := rfl

private theorem normRow_ok_D {ks : ℕ} {row : Array CertTree}
    (h0 : normCellOk_D ks 0 (row.getD 0 .L) = true)
    (h1 : normCellOk_D ks 1 (row.getD 1 .L) = true)
    (h2 : normCellOk_D ks 2 (row.getD 2 .L) = true)
    (h3 : normCellOk_D ks 3 (row.getD 3 .L) = true)
    (h4 : normCellOk_D ks 4 (row.getD 4 .L) = true)
    (h5 : normCellOk_D ks 5 (row.getD 5 .L) = true)
    (h6 : normCellOk_D ks 6 (row.getD 6 .L) = true)
    (h7 : normCellOk_D ks 7 (row.getD 7 .L) = true)
    (h8 : normCellOk_D ks 8 (row.getD 8 .L) = true)
    (h9 : normCellOk_D ks 9 (row.getD 9 .L) = true)
    (h10 : normCellOk_D ks 10 (row.getD 10 .L) = true)
    (h11 : normCellOk_D ks 11 (row.getD 11 .L) = true)
    (h12 : normCellOk_D ks 12 (row.getD 12 .L) = true)
    (h13 : normCellOk_D ks 13 (row.getD 13 .L) = true)
    (h14 : normCellOk_D ks 14 (row.getD 14 .L) = true)
    (h15 : normCellOk_D ks 15 (row.getD 15 .L) = true)
    (h16 : normCellOk_D ks 16 (row.getD 16 .L) = true)
    (h17 : normCellOk_D ks 17 (row.getD 17 .L) = true)
    (h18 : normCellOk_D ks 18 (row.getD 18 .L) = true)
    (h19 : normCellOk_D ks 19 (row.getD 19 .L) = true)
    (h20 : normCellOk_D ks 20 (row.getD 20 .L) = true)
    (h21 : normCellOk_D ks 21 (row.getD 21 .L) = true)
    (h22 : normCellOk_D ks 22 (row.getD 22 .L) = true)
    (h23 : normCellOk_D ks 23 (row.getD 23 .L) = true)
    (h24 : normCellOk_D ks 24 (row.getD 24 .L) = true)
    (h25 : normCellOk_D ks 25 (row.getD 25 .L) = true)
    (h26 : normCellOk_D ks 26 (row.getD 26 .L) = true)
    (h27 : normCellOk_D ks 27 (row.getD 27 .L) = true)
    (h28 : normCellOk_D ks 28 (row.getD 28 .L) = true)
    (h29 : normCellOk_D ks 29 (row.getD 29 .L) = true)
    (h30 : normCellOk_D ks 30 (row.getD 30 .L) = true)
    (h31 : normCellOk_D ks 31 (row.getD 31 .L) = true)
    : (List.range 32).all (fun k ↦
      checkCertCellAff 1048576 normSpec normVint ks k (row.getD k .L)) = true := by
  have hr : List.range 32 =
      [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15,
       16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] := rfl
  rw [hr]
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
    h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31⟩

/-- Verified `32`-cell affine quadtree certificate for `normRow6`. -/
theorem normRow6_check : (List.range 32).all (fun k ↦
    checkCertCellAff 1048576 normSpec normVint 6 k (normRow6.getD k .L)) = true := by
  exact normRow_ok_D c_6_0 c_6_1 c_6_2 c_6_3 c_6_4 c_6_5 c_6_6 c_6_7 c_6_8 c_6_9 c_6_10
    c_6_11 c_6_12 c_6_13 c_6_14 c_6_15 c_6_16 c_6_17 c_6_18 c_6_19 c_6_20 c_6_21
    c_6_22 c_6_23 c_6_24 c_6_25 c_6_26 c_6_27 c_6_28 c_6_29 c_6_30 c_6_31

/-- Verified `32`-cell affine quadtree certificate for `normRow7`. -/
theorem normRow7_check : (List.range 32).all (fun k ↦
    checkCertCellAff 1048576 normSpec normVint 7 k (normRow7.getD k .L)) = true := by
  exact normRow_ok_D c_7_0 c_7_1 c_7_2 c_7_3 c_7_4 c_7_5 c_7_6 c_7_7 c_7_8 c_7_9 c_7_10
    c_7_11 c_7_12 c_7_13 c_7_14 c_7_15 c_7_16 c_7_17 c_7_18 c_7_19 c_7_20 c_7_21
    c_7_22 c_7_23 c_7_24 c_7_25 c_7_26 c_7_27 c_7_28 c_7_29 c_7_30 c_7_31

end Papers.arxiv_2305_18471
