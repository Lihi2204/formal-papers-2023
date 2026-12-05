module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jerzy Dydak, "Unifying Linear Algebra",
   arXiv:2306.01490, https://arxiv.org/abs/2306.01490. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.CofactorMinor
public import Papers.arxiv_2306_01490.ElementaryFactorizations

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Cofactor Expansion and Benchmark Witnesses

This module formalizes Laplace cofactor expansion along arbitrary rows and columns (Corollary 4.9)
from Section 4 of Jerzy Dydak, *"Unifying Linear Algebra"* (`arXiv:2306.01490v1`), together with
non-degenerate $3 \times 3$ rational benchmark witnesses, proved under standard Lean axioms.

Building on `paperDet`, transpose invariance `paperDet_transpose`, and `IsNDeterminant` from
`Papers.«arxiv-2306.01490».SquareMatrices` and
`Papers.«arxiv-2306.01490».ElementaryFactorizations`, and bridging to `Matrix.cofactor` from
`PaperLib.LinearAlgebra.Matrix.CofactorMinor`, we express each cofactor as a signed minor of
`paperDet` (`cofactor_eq_sign_mul_minor_paperDet`) and prove cofactor expansion along any column
(`paperDet_eq_sum_col_cofactor`) and any row (`paperDet_eq_sum_row_cofactor`). We then instantiate
Cramer's rule, nonsingular elementary diagonal factorization, and middle-row cofactor expansion on
the explicit `3 × 3` rational witness matrix `ratThreeWitnessMatrix` of determinant `13`.

## Main declarations

* `Papers.«arxiv-2306.01490».cofactor_eq_sign_mul_minor_paperDet`,
  `paperDet_eq_sum_col_cofactor`, and `paperDet_eq_sum_row_cofactor`: signed-minor formula for
  `Matrix.cofactor` and Laplace cofactor expansion along arbitrary columns and rows.
* `Papers.«arxiv-2306.01490».ratThreeWitnessMatrix`, `ratThreeWitnessRhs`,
  `paperDet_ratThreeWitnessMatrix`, `linearIndependent_rows_ratThreeWitnessMatrix`,
  `cramers_rule_ratThreeWitnessMatrix`, `exists_elementary_mul_diagonal_ratThreeWitnessMatrix`,
  and `sum_row_cofactor_ratThreeWitnessMatrix`: non-degenerate $3 \times 3$ rational witness
  evaluating determinant `13`, Cramer's rule, elementary diagonal factorization, and row cofactor
  expansion.

## Source correspondence

* Corollary 4.9 (`\label{CofactorExpansion}`, lines 397–415):
  `cofactor_eq_sign_mul_minor_paperDet`, `paperDet_eq_sum_col_cofactor`,
  `paperDet_eq_sum_row_cofactor`.
* Intended-domain $3 \times 3$ rational witnesses (joint satisfiability of Section 3 Cramer's rule
  and Section 4 nonsingular factorization and cofactor expansion): `ratThreeWitnessMatrix`,
  `ratThreeWitnessRhs`, `paperDet_ratThreeWitnessMatrix`,
  `linearIndependent_rows_ratThreeWitnessMatrix`, `cramers_rule_ratThreeWitnessMatrix`,
  `exists_elementary_mul_diagonal_ratThreeWitnessMatrix`,
  `sum_row_cofactor_ratThreeWitnessMatrix`.
-/

public section

namespace Papers.arxiv_2306_01490

open scoped Matrix

/-! ### Cofactor expansion along arbitrary rows and columns -/

section CofactorExpansion

/-- Expresses `A.cofactor i j` from `PaperLib.LinearAlgebra.Matrix.CofactorMinor` directly in
terms of the recursive determinant `paperDet`. -/
theorem cofactor_eq_sign_mul_minor_paperDet {F : Type*} [CommRing F] {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (i j : Fin (n + 1)) :
    A.cofactor i j =
      (-1 : F) ^ ((i : ℕ) + (j : ℕ)) * paperDet (A.submatrix i.succAbove j.succAbove) := by
  rw [Matrix.cofactor_eq_sign_mul_minor_det, paperDet_eq_det]

private lemma swap_comp_succAbove_castSucc {n : ℕ} (k : Fin n) :
    Equiv.swap k.castSucc k.succ ∘ k.castSucc.succAbove = k.succ.succAbove := by
  ext q
  simp only [Function.comp_apply]
  rcases lt_trichotomy (q : ℕ) (k : ℕ) with hlt | heq | hgt
  · have h1 : q.castSucc < k.castSucc := hlt
    have h2 : q.castSucc < k.succ := Nat.lt_succ_of_lt hlt
    rw [Fin.succAbove_of_castSucc_lt _ _ h1, Fin.succAbove_of_castSucc_lt _ _ h2,
      Equiv.swap_apply_of_ne_of_ne (ne_of_lt h1) (ne_of_lt h2)]
  · rw [Fin.ext heq]
    have h1 : k.castSucc ≤ k.castSucc := le_rfl
    have h2 : k.castSucc < k.succ := Nat.lt_succ_self (k : ℕ)
    rw [Fin.succAbove_of_le_castSucc _ _ h1, Fin.succAbove_of_castSucc_lt _ _ h2,
      Equiv.swap_apply_right]
  · have h1 : k.castSucc ≤ q.castSucc := Nat.le_of_lt hgt
    have h2 : k.succ ≤ q.castSucc := hgt
    have hne1 : q.succ ≠ k.castSucc := by
      intro h
      have hv := congr_arg Fin.val h
      simp [Fin.val_castSucc] at hv
      omega
    have hne2 : q.succ ≠ k.succ := (Fin.succ_injective n).ne (ne_of_gt hgt)
    rw [Fin.succAbove_of_le_castSucc _ _ h1, Fin.succAbove_of_le_castSucc _ _ h2,
      Equiv.swap_apply_of_ne_of_ne hne1 hne2]

private lemma paperDet_eq_sum_col_cofactor_aux {F : Type*} [Field F] {n : ℕ} :
    ∀ (m : ℕ) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (j : Fin (n + 1)),
      (j : ℕ) = m → paperDet A = ∑ i : Fin (n + 1), A i j * A.cofactor i j
  | 0, A, j, hj => by
    have hj0 : j = 0 := Fin.ext hj
    subst hj0
    rw [paperDet_succ, extendDet_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [cofactor_eq_sign_mul_minor_paperDet, Fin.val_zero, add_zero, Fin.succAbove_zero]
    change (-1 : F) ^ (i : ℕ) * A i 0 * paperDet (A.submatrix i.succAbove Fin.succ) =
      A i 0 * ((-1 : F) ^ (i : ℕ) * paperDet (A.submatrix i.succAbove Fin.succ))
    ring
  | m + 1, A, j, hj => by
    have hm_lt : m < n := by
      have := j.isLt
      omega
    let k : Fin n := ⟨m, hm_lt⟩
    have hk_succ : k.succ = j := Fin.ext (by change m + 1 = (j : ℕ); exact hj.symm)
    have hk_ne : k.castSucc ≠ k.succ := by
      intro h
      have hv := congr_arg Fin.val h
      simp [Fin.val_castSucc] at hv
    let B : Matrix (Fin (n + 1)) (Fin (n + 1)) F :=
      A.submatrix id (Equiv.swap k.castSucc k.succ)
    have hBT : Bᵀ = Matrix.of (tupleInterchange k.castSucc k.succ (fun r s ↦ Aᵀ r s)) := by
      ext r s
      simp [B, tupleInterchange_apply]
    have hpdet :
        IsNDeterminant (fun M : Fin (n + 1) → Fin (n + 1) → F ↦ paperDet (Matrix.of M)) :=
      isNDeterminant_paperDet (n + 1)
    have hdetB : paperDet B = -paperDet A := by
      rw [← paperDet_transpose B, hBT]
      exact (hpdet.apply_tupleInterchange hk_ne (fun r s ↦ Aᵀ r s)).trans
        (congr_arg Neg.neg (paperDet_transpose A))
    have hA_eq_negB : paperDet A = -paperDet B := by
      rw [hdetB, neg_neg]
    rw [hA_eq_negB, paperDet_eq_sum_col_cofactor_aux m B k.castSucc rfl, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hBij : B i k.castSucc = A i j := by
      simp [B, hk_succ]
    have hsub : B.submatrix i.succAbove k.castSucc.succAbove =
        A.submatrix i.succAbove j.succAbove := by
      ext r s
      simp only [B, Matrix.submatrix_apply, id_eq]
      rw [← Function.comp_apply (f := Equiv.swap k.castSucc k.succ) (g := k.castSucc.succAbove),
        swap_comp_succAbove_castSucc, hk_succ]
    rw [hBij, cofactor_eq_sign_mul_minor_paperDet, cofactor_eq_sign_mul_minor_paperDet, hsub,
      Fin.val_castSucc, ← hk_succ, Fin.val_succ]
    change -(A i k.succ * ((-1 : F) ^ ((i : ℕ) + m) * _)) =
      A i k.succ * ((-1 : F) ^ ((i : ℕ) + (m + 1)) * _)
    rw [← add_assoc, pow_succ]
    ring

/-- Cofactor expansion of `paperDet A` along the `j`-th column:
`paperDet A = ∑ i, A i j * A.cofactor i j`. -/
theorem paperDet_eq_sum_col_cofactor {F : Type*} [Field F] {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (j : Fin (n + 1)) :
    paperDet A = ∑ i : Fin (n + 1), A i j * A.cofactor i j :=
  paperDet_eq_sum_col_cofactor_aux (j : ℕ) A j rfl

/-- Cofactor expansion of `paperDet A` along the `i`-th row:
`paperDet A = ∑ j, A i j * A.cofactor i j`. -/
theorem paperDet_eq_sum_row_cofactor {F : Type*} [Field F] {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (i : Fin (n + 1)) :
    paperDet A = ∑ j : Fin (n + 1), A i j * A.cofactor i j := by
  rw [← paperDet_transpose A, paperDet_eq_sum_col_cofactor Aᵀ i]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [Matrix.transpose_apply, Matrix.cofactor_transpose, Matrix.transpose_apply]

end CofactorExpansion

/-! ### Non-degenerate $3 \times 3$ intended-domain benchmark witnesses -/

section BenchmarkWitnesses

/-- Non-degenerate `3 × 3` rational matrix `[[1, 2, 0], [0, 1, 3], [2, 0, 1]]` of determinant `13`,
inhabiting the hypotheses of Cramer's rule and nonsingular elementary diagonal factorization in
dimension `3 > 1`. -/
def ratThreeWitnessMatrix : Matrix (Fin 3) (Fin 3) ℚ :=
  Matrix.of ![![1, 2, 0], ![0, 1, 3], ![2, 0, 1]]

theorem ratThreeWitnessMatrix_def :
    ratThreeWitnessMatrix = Matrix.of ![![1, 2, 0], ![0, 1, 3], ![2, 0, 1]] := by
  rfl

/-- Right-hand side vector `![7, 4, 9]` for benchmarking Cramer's rule on
`ratThreeWitnessMatrix`. -/
def ratThreeWitnessRhs : Fin 3 → ℚ :=
  ![7, 4, 9]

theorem ratThreeWitnessRhs_def :
    ratThreeWitnessRhs = ![7, 4, 9] := by
  rfl

private lemma paperDet_fin_one {F : Type*} [CommRing F] (M : Matrix (Fin 1) (Fin 1) F) :
    paperDet M = M 0 0 := by
  rw [paperDet_eq_det, Matrix.det_fin_one]

private lemma paperDet_fin_two {F : Type*} [CommRing F] (M : Matrix (Fin 2) (Fin 2) F) :
    paperDet M = M 0 0 * M 1 1 - M 1 0 * M 0 1 := by
  rw [paperDet_succ, extendDet_def, Fin.sum_univ_two]
  change (-1 : F) ^ (0 : ℕ) * M 0 0 * paperDet (M.submatrix (0 : Fin 2).succAbove Fin.succ) +
      (-1 : F) ^ (1 : ℕ) * M 1 0 * paperDet (M.submatrix (1 : Fin 2).succAbove Fin.succ) =
    M 0 0 * M 1 1 - M 1 0 * M 0 1
  rw [paperDet_fin_one, paperDet_fin_one]
  change (-1 : F) ^ (0 : ℕ) * M 0 0 * M ((0 : Fin 2).succAbove 0) (0 : Fin 1).succ +
      (-1 : F) ^ (1 : ℕ) * M 1 0 * M ((1 : Fin 2).succAbove 0) (0 : Fin 1).succ =
    M 0 0 * M 1 1 - M 1 0 * M 0 1
  have h0 : (0 : Fin 2).succAbove 0 = 1 := rfl
  have h1 : (1 : Fin 2).succAbove 0 = 0 := rfl
  have hs : (0 : Fin 1).succ = 1 := rfl
  rw [h0, h1, hs]
  ring

private lemma paperDet_fin_three {F : Type*} [CommRing F] (M : Matrix (Fin 3) (Fin 3) F) :
    paperDet M =
      M 0 0 * (M 1 1 * M 2 2 - M 2 1 * M 1 2) -
        M 1 0 * (M 0 1 * M 2 2 - M 2 1 * M 0 2) +
        M 2 0 * (M 0 1 * M 1 2 - M 1 1 * M 0 2) := by
  rw [paperDet_succ, extendDet_def, Fin.sum_univ_three]
  change (-1 : F) ^ (0 : ℕ) * M 0 0 * paperDet (M.submatrix (0 : Fin 3).succAbove Fin.succ) +
      (-1 : F) ^ (1 : ℕ) * M 1 0 * paperDet (M.submatrix (1 : Fin 3).succAbove Fin.succ) +
      (-1 : F) ^ (2 : ℕ) * M 2 0 * paperDet (M.submatrix (2 : Fin 3).succAbove Fin.succ) = _
  rw [paperDet_fin_two, paperDet_fin_two, paperDet_fin_two]
  simp only [Matrix.submatrix_apply]
  have h00 : (0 : Fin 3).succAbove 0 = 1 := rfl
  have h01 : (0 : Fin 3).succAbove 1 = 2 := rfl
  have h10 : (1 : Fin 3).succAbove 0 = 0 := rfl
  have h11 : (1 : Fin 3).succAbove 1 = 2 := rfl
  have h20 : (2 : Fin 3).succAbove 0 = 0 := rfl
  have h21 : (2 : Fin 3).succAbove 1 = 1 := rfl
  have hs0 : (0 : Fin 2).succ = 1 := rfl
  have hs1 : (1 : Fin 2).succ = 2 := rfl
  rw [h00, h01, h10, h11, h20, h21, hs0, hs1]
  ring

/-- The `3 × 3` benchmark matrix `ratThreeWitnessMatrix` has determinant `13`. -/
theorem paperDet_ratThreeWitnessMatrix : paperDet ratThreeWitnessMatrix = 13 := by
  rw [paperDet_fin_three]
  norm_num [ratThreeWitnessMatrix]

/-- The rows of `ratThreeWitnessMatrix` are linearly independent over `ℚ`. -/
theorem linearIndependent_rows_ratThreeWitnessMatrix :
    LinearIndependent ℚ ratThreeWitnessMatrix :=
  (isNDeterminant_paperDet (F := ℚ) 3).apply_ne_zero_iff_linearIndependent.mp
    (by rw [paperDet_ratThreeWitnessMatrix]; norm_num)

/-- Cramer's rule instantiated on the `3 × 3` benchmark matrix `ratThreeWitnessMatrix` and
right-hand side `ratThreeWitnessRhs = ![7, 4, 9]` yields the unique coordinate solution
`![1, 2, 3]`. -/
theorem cramers_rule_ratThreeWitnessMatrix (x : Fin 3 → ℚ) :
    (∑ k : Fin 3, x k • ratThreeWitnessMatrix k = ratThreeWitnessRhs) ↔ x = ![1, 2, 3] := by
  let R : Fin 3 → Fin 3 → ℚ := fun i j ↦ ratThreeWitnessMatrix i j
  change (∑ k : Fin 3, x k • R k = ratThreeWitnessRhs) ↔ x = ![1, 2, 3]
  have hD : IsNDeterminant (fun M : Fin 3 → Fin 3 → ℚ ↦ paperDet (Matrix.of M)) :=
    isNDeterminant_paperDet 3
  have hli : LinearIndependent ℚ R := linearIndependent_rows_ratThreeWitnessMatrix
  rw [cramers_rule_iff hD hli ratThreeWitnessRhs x]
  have hu0 : Matrix.of (Function.update R 0 ratThreeWitnessRhs) =
      Matrix.of ![![7, 4, 9], ![0, 1, 3], ![2, 0, 1]] := by
    ext a b; fin_cases a <;> fin_cases b <;> rfl
  have hu1 : Matrix.of (Function.update R 1 ratThreeWitnessRhs) =
      Matrix.of ![![1, 2, 0], ![7, 4, 9], ![2, 0, 1]] := by
    ext a b; fin_cases a <;> fin_cases b <;> rfl
  have hu2 : Matrix.of (Function.update R 2 ratThreeWitnessRhs) =
      Matrix.of ![![1, 2, 0], ![0, 1, 3], ![7, 4, 9]] := by
    ext a b; fin_cases a <;> fin_cases b <;> rfl
  have hd0 : paperDet (Matrix.of (Function.update R 0 ratThreeWitnessRhs)) = 13 := by
    rw [hu0, paperDet_fin_three]; norm_num
  have hd1 : paperDet (Matrix.of (Function.update R 1 ratThreeWitnessRhs)) = 26 := by
    rw [hu1, paperDet_fin_three]; norm_num
  have hd2 : paperDet (Matrix.of (Function.update R 2 ratThreeWitnessRhs)) = 39 := by
    rw [hu2, paperDet_fin_three]; norm_num
  have hdR : paperDet (Matrix.of R) = 13 := paperDet_ratThreeWitnessMatrix
  rw [hdR]
  constructor
  · intro hx
    ext k
    fin_cases k
    · have h := hx 0; rw [hd0] at h; norm_num at h; exact h
    · have h := hx 1; rw [hd1] at h; norm_num at h; exact h
    · have h := hx 2; rw [hd2] at h; norm_num at h; exact h
  · rintro rfl k
    fin_cases k
    · change (![1, 2, 3] : Fin 3 → ℚ) 0 =
        paperDet (Matrix.of (Function.update R 0 ratThreeWitnessRhs)) / 13
      rw [hd0]; norm_num
    · change (![1, 2, 3] : Fin 3 → ℚ) 1 =
        paperDet (Matrix.of (Function.update R 1 ratThreeWitnessRhs)) / 13
      rw [hd1]; norm_num
    · change (![1, 2, 3] : Fin 3 → ℚ) 2 =
        paperDet (Matrix.of (Function.update R 2 ratThreeWitnessRhs)) / 13
      rw [hd2]; norm_num

/-- Nonsingular elementary diagonal factorization instantiated on `ratThreeWitnessMatrix`:
`ratThreeWitnessMatrix` factors into unscaled `3 × 3` elementary matrices times a nonsingular
diagonal matrix of determinant `±13`. -/
theorem exists_elementary_mul_diagonal_ratThreeWitnessMatrix :
    ∃ (L : List (ElementaryMatrix 3 ℚ)) (d : Fin 3 → ℚ),
      (∀ E ∈ L, E.scaleFactor = 1) ∧ (∀ i : Fin 3, d i ≠ 0) ∧
        ratThreeWitnessMatrix = (L.map ElementaryMatrix.toMatrix).prod * Matrix.diagonal d := by
  have hne : paperDet ratThreeWitnessMatrix ≠ 0 := by
    rw [paperDet_ratThreeWitnessMatrix]
    norm_num
  obtain ⟨L, d, hL, hfac⟩ := exists_elementary_mul_diagonal_of_paperDet_ne_zero hne
  refine ⟨L, d, hL, fun i ↦ ?_, hfac⟩
  have hprod : ∏ k : Fin 3, d k ≠ 0 := by
    intro hz
    apply hne
    rw [hfac, paperDet_elementary_prod_mul_diagonal_of_scaleFactor_one hL, hz, zero_mul]
  exact (Finset.prod_ne_zero_iff.mp hprod) i (Finset.mem_univ i)

/-- Middle-row cofactor expansion instantiated on `ratThreeWitnessMatrix` evaluates to `13`. -/
theorem sum_row_cofactor_ratThreeWitnessMatrix :
    ∑ j : Fin 3, ratThreeWitnessMatrix 1 j * ratThreeWitnessMatrix.cofactor 1 j = 13 := by
  rw [← paperDet_eq_sum_row_cofactor, paperDet_ratThreeWitnessMatrix]

end BenchmarkWitnesses

end Papers.arxiv_2306_01490
