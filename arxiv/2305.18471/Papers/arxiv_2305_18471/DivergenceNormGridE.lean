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
# AdaGrad-Norm Affine Quadtree Certificate Verification: Rows 8–9 (Theorem 5)

Verifies by kernel reduction (`rfl`) the `64` cells of rows `8` and `9` of `normTrees`.
-/

public section

namespace Papers.arxiv_2305_18471

private def normCellOk_E (ks k : ℕ) (t : CertTree) : Bool :=
  checkCertCellAff 1048576 normSpec normVint ks k t

private theorem c_8_0 : normCellOk_E 8 0 (normRow8.getD 0 .L) = true := rfl
private theorem c_8_1 : normCellOk_E 8 1 (normRow8.getD 1 .L) = true := rfl
private theorem c_8_2 : normCellOk_E 8 2 (normRow8.getD 2 .L) = true := rfl
private theorem c_8_3 : normCellOk_E 8 3 (normRow8.getD 3 .L) = true := rfl
private theorem c_8_4 : normCellOk_E 8 4 (normRow8.getD 4 .L) = true := rfl
private theorem c_8_5 : normCellOk_E 8 5 (normRow8.getD 5 .L) = true := rfl
private theorem c_8_6 : normCellOk_E 8 6 (normRow8.getD 6 .L) = true := rfl
private theorem c_8_7 : normCellOk_E 8 7 (normRow8.getD 7 .L) = true := rfl
private theorem c_8_8 : normCellOk_E 8 8 (normRow8.getD 8 .L) = true := rfl
private theorem c_8_9 : normCellOk_E 8 9 (normRow8.getD 9 .L) = true := rfl
private theorem c_8_10 : normCellOk_E 8 10 (normRow8.getD 10 .L) = true := rfl
private theorem c_8_11 : normCellOk_E 8 11 (normRow8.getD 11 .L) = true := rfl
private theorem c_8_12 : normCellOk_E 8 12 (normRow8.getD 12 .L) = true := rfl
private theorem c_8_13 : normCellOk_E 8 13 (normRow8.getD 13 .L) = true := rfl
private theorem c_8_14 : normCellOk_E 8 14 (normRow8.getD 14 .L) = true := rfl
private theorem c_8_15 : normCellOk_E 8 15 (normRow8.getD 15 .L) = true := rfl
private theorem c_8_16 : normCellOk_E 8 16 (normRow8.getD 16 .L) = true := rfl
private theorem c_8_17 : normCellOk_E 8 17 (normRow8.getD 17 .L) = true := rfl
private theorem c_8_18 : normCellOk_E 8 18 (normRow8.getD 18 .L) = true := rfl
private theorem c_8_19 : normCellOk_E 8 19 (normRow8.getD 19 .L) = true := rfl
private theorem c_8_20 : normCellOk_E 8 20 (normRow8.getD 20 .L) = true := rfl
private theorem c_8_21 : normCellOk_E 8 21 (normRow8.getD 21 .L) = true := rfl
private theorem c_8_22 : normCellOk_E 8 22 (normRow8.getD 22 .L) = true := rfl
private theorem c_8_23 : normCellOk_E 8 23 (normRow8.getD 23 .L) = true := rfl
private theorem c_8_24 : normCellOk_E 8 24 (normRow8.getD 24 .L) = true := rfl
private theorem c_8_25 : normCellOk_E 8 25 (normRow8.getD 25 .L) = true := rfl
private theorem c_8_26 : normCellOk_E 8 26 (normRow8.getD 26 .L) = true := rfl
private theorem c_8_27 : normCellOk_E 8 27 (normRow8.getD 27 .L) = true := rfl
private theorem c_8_28 : normCellOk_E 8 28 (normRow8.getD 28 .L) = true := rfl
private theorem c_8_29 : normCellOk_E 8 29 (normRow8.getD 29 .L) = true := rfl
private theorem c_8_30 : normCellOk_E 8 30 (normRow8.getD 30 .L) = true := rfl
private theorem c_8_31 : normCellOk_E 8 31 (normRow8.getD 31 .L) = true := rfl
private theorem c_9_0 : normCellOk_E 9 0 (normRow9.getD 0 .L) = true := rfl
private theorem c_9_1 : normCellOk_E 9 1 (normRow9.getD 1 .L) = true := rfl
private theorem c_9_2 : normCellOk_E 9 2 (normRow9.getD 2 .L) = true := rfl
private theorem c_9_3 : normCellOk_E 9 3 (normRow9.getD 3 .L) = true := rfl
private theorem c_9_4 : normCellOk_E 9 4 (normRow9.getD 4 .L) = true := rfl
private theorem c_9_5 : normCellOk_E 9 5 (normRow9.getD 5 .L) = true := rfl
private theorem c_9_6 : normCellOk_E 9 6 (normRow9.getD 6 .L) = true := rfl
private theorem c_9_7 : normCellOk_E 9 7 (normRow9.getD 7 .L) = true := rfl
private theorem c_9_8 : normCellOk_E 9 8 (normRow9.getD 8 .L) = true := rfl
private theorem c_9_9 : normCellOk_E 9 9 (normRow9.getD 9 .L) = true := rfl
private theorem c_9_10 : normCellOk_E 9 10 (normRow9.getD 10 .L) = true := rfl
private theorem c_9_11 : normCellOk_E 9 11 (normRow9.getD 11 .L) = true := rfl
private theorem c_9_12 : normCellOk_E 9 12 (normRow9.getD 12 .L) = true := rfl
private theorem c_9_13 : normCellOk_E 9 13 (normRow9.getD 13 .L) = true := rfl
private theorem c_9_14 : normCellOk_E 9 14 (normRow9.getD 14 .L) = true := rfl
private theorem c_9_15 : normCellOk_E 9 15 (normRow9.getD 15 .L) = true := rfl
private theorem c_9_16 : normCellOk_E 9 16 (normRow9.getD 16 .L) = true := rfl
private theorem c_9_17 : normCellOk_E 9 17 (normRow9.getD 17 .L) = true := rfl
private theorem c_9_18 : normCellOk_E 9 18 (normRow9.getD 18 .L) = true := rfl
private theorem c_9_19 : normCellOk_E 9 19 (normRow9.getD 19 .L) = true := rfl
private theorem c_9_20 : normCellOk_E 9 20 (normRow9.getD 20 .L) = true := rfl
private theorem c_9_21 : normCellOk_E 9 21 (normRow9.getD 21 .L) = true := rfl
private theorem c_9_22 : normCellOk_E 9 22 (normRow9.getD 22 .L) = true := rfl
private theorem c_9_23 : normCellOk_E 9 23 (normRow9.getD 23 .L) = true := rfl
private theorem c_9_24 : normCellOk_E 9 24 (normRow9.getD 24 .L) = true := rfl
private theorem c_9_25 : normCellOk_E 9 25 (normRow9.getD 25 .L) = true := rfl
private theorem c_9_26 : normCellOk_E 9 26 (normRow9.getD 26 .L) = true := rfl
private theorem c_9_27 : normCellOk_E 9 27 (normRow9.getD 27 .L) = true := rfl
private theorem c_9_28 : normCellOk_E 9 28 (normRow9.getD 28 .L) = true := rfl
private theorem c_9_29 : normCellOk_E 9 29 (normRow9.getD 29 .L) = true := rfl
private theorem c_9_30 : normCellOk_E 9 30 (normRow9.getD 30 .L) = true := rfl
private theorem c_9_31 : normCellOk_E 9 31 (normRow9.getD 31 .L) = true := rfl

private theorem normRow_ok_E {ks : ℕ} {row : Array CertTree}
    (h0 : normCellOk_E ks 0 (row.getD 0 .L) = true)
    (h1 : normCellOk_E ks 1 (row.getD 1 .L) = true)
    (h2 : normCellOk_E ks 2 (row.getD 2 .L) = true)
    (h3 : normCellOk_E ks 3 (row.getD 3 .L) = true)
    (h4 : normCellOk_E ks 4 (row.getD 4 .L) = true)
    (h5 : normCellOk_E ks 5 (row.getD 5 .L) = true)
    (h6 : normCellOk_E ks 6 (row.getD 6 .L) = true)
    (h7 : normCellOk_E ks 7 (row.getD 7 .L) = true)
    (h8 : normCellOk_E ks 8 (row.getD 8 .L) = true)
    (h9 : normCellOk_E ks 9 (row.getD 9 .L) = true)
    (h10 : normCellOk_E ks 10 (row.getD 10 .L) = true)
    (h11 : normCellOk_E ks 11 (row.getD 11 .L) = true)
    (h12 : normCellOk_E ks 12 (row.getD 12 .L) = true)
    (h13 : normCellOk_E ks 13 (row.getD 13 .L) = true)
    (h14 : normCellOk_E ks 14 (row.getD 14 .L) = true)
    (h15 : normCellOk_E ks 15 (row.getD 15 .L) = true)
    (h16 : normCellOk_E ks 16 (row.getD 16 .L) = true)
    (h17 : normCellOk_E ks 17 (row.getD 17 .L) = true)
    (h18 : normCellOk_E ks 18 (row.getD 18 .L) = true)
    (h19 : normCellOk_E ks 19 (row.getD 19 .L) = true)
    (h20 : normCellOk_E ks 20 (row.getD 20 .L) = true)
    (h21 : normCellOk_E ks 21 (row.getD 21 .L) = true)
    (h22 : normCellOk_E ks 22 (row.getD 22 .L) = true)
    (h23 : normCellOk_E ks 23 (row.getD 23 .L) = true)
    (h24 : normCellOk_E ks 24 (row.getD 24 .L) = true)
    (h25 : normCellOk_E ks 25 (row.getD 25 .L) = true)
    (h26 : normCellOk_E ks 26 (row.getD 26 .L) = true)
    (h27 : normCellOk_E ks 27 (row.getD 27 .L) = true)
    (h28 : normCellOk_E ks 28 (row.getD 28 .L) = true)
    (h29 : normCellOk_E ks 29 (row.getD 29 .L) = true)
    (h30 : normCellOk_E ks 30 (row.getD 30 .L) = true)
    (h31 : normCellOk_E ks 31 (row.getD 31 .L) = true)
    : (List.range 32).all (fun k ↦
      checkCertCellAff 1048576 normSpec normVint ks k (row.getD k .L)) = true := by
  have hr : List.range 32 =
      [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15,
       16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] := rfl
  rw [hr]
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
    h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31⟩

/-- Verified `32`-cell affine quadtree certificate for `normRow8`. -/
theorem normRow8_check : (List.range 32).all (fun k ↦
    checkCertCellAff 1048576 normSpec normVint 8 k (normRow8.getD k .L)) = true := by
  exact normRow_ok_E c_8_0 c_8_1 c_8_2 c_8_3 c_8_4 c_8_5 c_8_6 c_8_7 c_8_8 c_8_9 c_8_10
    c_8_11 c_8_12 c_8_13 c_8_14 c_8_15 c_8_16 c_8_17 c_8_18 c_8_19 c_8_20 c_8_21
    c_8_22 c_8_23 c_8_24 c_8_25 c_8_26 c_8_27 c_8_28 c_8_29 c_8_30 c_8_31

/-- Verified `32`-cell affine quadtree certificate for `normRow9`. -/
theorem normRow9_check : (List.range 32).all (fun k ↦
    checkCertCellAff 1048576 normSpec normVint 9 k (normRow9.getD k .L)) = true := by
  exact normRow_ok_E c_9_0 c_9_1 c_9_2 c_9_3 c_9_4 c_9_5 c_9_6 c_9_7 c_9_8 c_9_9 c_9_10
    c_9_11 c_9_12 c_9_13 c_9_14 c_9_15 c_9_16 c_9_17 c_9_18 c_9_19 c_9_20 c_9_21
    c_9_22 c_9_23 c_9_24 c_9_25 c_9_26 c_9_27 c_9_28 c_9_29 c_9_30 c_9_31

end Papers.arxiv_2305_18471
