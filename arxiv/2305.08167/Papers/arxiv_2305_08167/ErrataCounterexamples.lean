module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lasha Ephremidze, Ilya Spitkovsky, "Random
   Generator of Orthogonal Matrices in Finite Fields", arXiv:2305.08167 (v1),
   https://arxiv.org/abs/2305.08167. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2305_08167.FilterBankReconstruction
public import Papers.arxiv_2305_08167.LaurentPrelims
public import Papers.arxiv_2305_08167.ParaunitaryCirculant
public import Papers.arxiv_2305_08167.SimulationsAndExamples
public import Papers.arxiv_2305_08167.SystemReduction

import TauCeti.Algebra.Polynomial.Laurent.Coeff

/-!
# Counterexamples for Source Statement Discrepancies

This module provides compiling Lean counterexamples over finite fields (`ZMod 3` and `ZMod 5`)
for the statement discrepancies in `arXiv:2305.08167v1` documented in
`README.md#formalization-notes`.

## Main declarations

1. **Theorem 1 hypothesis discrepancy (`Δ^{(1)}` vs `Δ^{(3)}`)**:
   `errata_deltaThm1_vs_deltaSec3` (`ZMod 5`, `n = 2`, `N = 2`).
2. **Theorem 1 omitted uniqueness conditions**:
   `errata_thm1_nonuniqueness_without_paraunitary` (`ZMod 3`, `n = 2`, `N = 1`).
3. **Section 4 converse omitted hypotheses**:
   `reconstructCoeff_degOne_eq`, `errata_sec4_converse_counterexample_det` (`ZMod 5`, `n = 3`,
   `N = 1`), `errata_sec4_converse_counterexample_evalOne` (`ZMod 3`, `n = 2`, `N = 1`).

## Source correspondence

* `document.tex` (`arXiv:2305.08167v1`):
  * Section 1 (Theorem 1, `\label{Gm}`, `\label{Dt}`) and Section 3 (`\label{DtX}`):
    `errata_deltaThm1_vs_deltaSec3`, `errata_thm1_nonuniqueness_without_paraunitary`.
  * Section 4 (Converse claim around `\label{zeta}`):
    `reconstructCoeff_degOne_eq`, `errata_sec4_converse_counterexample_det`,
    `errata_sec4_converse_counterexample_evalOne`.

## Formalization notes

* Every counterexample in this module satisfies the paper's standing finite-field and matrix
  assumptions and refutes an omitted or mismatched hypothesis in `arXiv:2305.08167v1`.
-/

@[expose] public section

open scoped BigOperators LaurentPolynomial Matrix

namespace Papers.arxiv_2305_08167

section ErrataCounterexamples

private def errataGamma1 : Fin 1 → Fin 2 → ZMod 5 :=
  fun _ _ ↦ 1

private def errataGamma2 : Fin 1 → Fin 2 → ZMod 5 :=
  fun _ k ↦ if k = 0 then 2 else 1

private lemma deltaThm1_errataGamma1_eq :
    deltaThm1 (n := 2) errataGamma1 = Matrix.of fun r c : Fin 3 ↦
      if (r = 0 ∧ c = 0) ∨ (r = 1 ∧ c = 1) then (3 : ZMod 5)
      else if r = 2 ∧ c = 2 then 2
      else if (r = 0 ∧ c = 1) ∨ (r = 1 ∧ c = 0) ∨ (r = 1 ∧ c = 2) ∨ (r = 2 ∧ c = 1) then 1
      else 0 := by
  ext r c
  rw [deltaThm1_def, Matrix.add_apply, Matrix.sum_apply, Fin.sum_univ_one, pow_two,
    Matrix.mul_apply, Fin.sum_univ_three, hankelFull_def]
  fin_cases r <;> fin_cases c <;> decide

private lemma deltaSec3_errataGamma1_eq :
    deltaSec3 (n := 2) errataGamma1 = Matrix.of fun r c : Fin 3 ↦
      if r = 0 ∧ c = 0 then (4 : ZMod 5)
      else if r = 1 ∧ c = 0 then 4
      else if (r = 0 ∧ c = 1) ∨ (r = 1 ∧ c = 1) ∨ (r = 2 ∧ c = 2) then 1
      else if r = 2 ∧ c = 0 then 3
      else if r = 2 ∧ c = 1 then 4
      else 0 := by
  have hM : diffDInv 2 * hankelSec3 (errataGamma1 0) = Matrix.of fun r c : Fin 3 ↦
      if r = 0 ∧ c = 0 then (3 : ZMod 5)
      else if r = 0 ∧ c = 1 then 4
      else if (r = 1 ∧ c = 0) ∨ (r = 1 ∧ c = 1) ∨ (r = 2 ∧ c = 0) then 1
      else 0 := by
    ext r c
    rw [Matrix.mul_apply, Fin.sum_univ_three, diffDInv_def, hankelSec3_def]
    fin_cases r <;> fin_cases c <;> decide
  ext r c
  rw [deltaSec3_def, Matrix.add_apply, Matrix.sum_apply, Fin.sum_univ_one, pow_two, hM,
    Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases r <;> fin_cases c <;> decide

private lemma deltaThm1_errataGamma2_eq :
    deltaThm1 (n := 2) errataGamma2 = Matrix.of fun r c : Fin 3 ↦
      if (r = 0 ∧ c = 0) ∨ (r = 1 ∧ c = 1) then (1 : ZMod 5)
      else if (r = 0 ∧ c = 1) ∨ (r = 1 ∧ c = 0) ∨ (r = 1 ∧ c = 2) ∨ (r = 2 ∧ c = 1) ∨
        (r = 2 ∧ c = 2) then 2
      else 0 := by
  ext r c
  rw [deltaThm1_def, Matrix.add_apply, Matrix.sum_apply, Fin.sum_univ_one, pow_two,
    Matrix.mul_apply, Fin.sum_univ_three, hankelFull_def]
  fin_cases r <;> fin_cases c <;> decide

private lemma deltaSec3_errataGamma2_eq :
    deltaSec3 (n := 2) errataGamma2 = Matrix.of fun r c : Fin 3 ↦
      if r = 0 ∧ c = 0 then (3 : ZMod 5)
      else if r = 0 ∧ c = 1 then 2
      else if (r = 1 ∧ c = 0) ∨ (r = 2 ∧ c = 2) then 1
      else if r = 2 ∧ c = 0 then 2
      else if r = 2 ∧ c = 1 then 4
      else 0 := by
  have hM : diffDInv 2 * hankelSec3 (errataGamma2 0) = Matrix.of fun r c : Fin 3 ↦
      if r = 0 ∧ c = 0 then (2 : ZMod 5)
      else if r = 0 ∧ c = 1 then 4
      else if r = 1 ∧ c = 0 then 2
      else if (r = 1 ∧ c = 1) ∨ (r = 2 ∧ c = 0) then 1
      else 0 := by
    ext r c
    rw [Matrix.mul_apply, Fin.sum_univ_three, diffDInv_def, hankelSec3_def]
    fin_cases r <;> fin_cases c <;> decide
  ext r c
  rw [deltaSec3_def, Matrix.add_apply, Matrix.sum_apply, Fin.sum_univ_one, pow_two, hM,
    Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases r <;> fin_cases c <;> decide

private lemma det_deltaThm1_errataGamma1_ne : (deltaThm1 (n := 2) errataGamma1).det ≠ 0 := by
  rw [deltaThm1_errataGamma1_eq, Matrix.det_fin_three]
  decide

private lemma det_deltaSec3_errataGamma1_eq : (deltaSec3 (n := 2) errataGamma1).det = 0 := by
  rw [deltaSec3_errataGamma1_eq, Matrix.det_fin_three]
  decide

private lemma det_deltaThm1_errataGamma2_eq : (deltaThm1 (n := 2) errataGamma2).det = 0 := by
  rw [deltaThm1_errataGamma2_eq, Matrix.det_fin_three]
  decide

private lemma det_deltaSec3_errataGamma2_ne : (deltaSec3 (n := 2) errataGamma2).det ≠ 0 := by
  rw [deltaSec3_errataGamma2_eq, Matrix.det_fin_three]
  decide

/-- **Theorem 1 condition discrepancy (`det Δ^(1) ≠ 0` vs `det Δ^(3) ≠ 0`)**:
Over `ZMod 5` with `n = 2` and `N = 2`, neither non-singularity condition implies the other:
- `γ₁ = ![1, 1]` satisfies `(deltaThm1 γ₁).det ≠ 0`, yet `(deltaSec3 γ₁).det = 0`,
  `\eqref{S1}` + `\eqref{X1}` has no column solutions, and no polynomial matrix `U` satisfies the
  Section 1 / Section 3 conditions for `γ₁`.
- `γ₂ = ![2, 1]` satisfies `(deltaThm1 γ₂).det = 0`, yet `(deltaSec3 γ₂).det ≠ 0`, so
  `sec3MatrixPoly γ₂` satisfies all conclusions of Theorem 1. -/
theorem errata_deltaThm1_vs_deltaSec3 :
    let γ₁ : Fin 1 → Fin 2 → ZMod 5 := fun _ _ ↦ 1
    let γ₂ : Fin 1 → Fin 2 → ZMod 5 := fun _ k ↦ if k = 0 then 2 else 1
    (deltaThm1 (n := 2) γ₁).det ≠ 0 ∧
    (deltaSec3 (n := 2) γ₁).det = 0 ∧
    (¬ ∀ j : Fin 2, ∃ x : Fin 2 → (ZMod 5)[T;T⁻¹],
      SolvesS1WithEval 2 (fun i ↦ genLaurent (γ₁ i)) j x) ∧
    (∀ U : Matrix (Fin 2) (Fin 2) ((ZMod 5)[T;T⁻¹]),
      (∀ i j, IsPolyDegLe 2 (U i j)) →
      (∀ i j, IsLaurentNonneg
        ((genMatrix (n := 2) (fun i ↦ genLaurent (γ₁ i)) *
          (diagShiftMatrix 2 2 (R := ZMod 5) * U)) i j)) →
      evalMatrixOne U = 1 → IsParaunitary U → U.det = LaurentPolynomial.T (2 : ℤ) → False) ∧
    (deltaThm1 (n := 2) γ₂).det = 0 ∧
    (deltaSec3 (n := 2) γ₂).det ≠ 0 := by
  have hp5 : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have h1_thm : (deltaThm1 (n := 2) errataGamma1).det ≠ 0 := det_deltaThm1_errataGamma1_ne
  have h1_sec : (deltaSec3 (n := 2) errataGamma1).det = 0 := det_deltaSec3_errataGamma1_eq
  have hnoS1 : ¬ ∀ j : Fin 2, ∃ x : Fin 2 → (ZMod 5)[T;T⁻¹],
      SolvesS1WithEval 2 (fun i ↦ genLaurent (errataGamma1 i)) j x := by
    intro h
    have hne : (deltaSec3 (n := 2) errataGamma1).det ≠ 0 :=
      (exists_solvesS1WithEval_iff_det_deltaSec3_ne_zero (n := 2) errataGamma1).mp h
    exact hne h1_sec
  have hnoU : ∀ U : Matrix (Fin 2) (Fin 2) ((ZMod 5)[T;T⁻¹]),
      (∀ i j, IsPolyDegLe 2 (U i j)) →
      (∀ i j, IsLaurentNonneg
        ((genMatrix (n := 2) (fun i ↦ genLaurent (errataGamma1 i)) *
          (diagShiftMatrix 2 2 (R := ZMod 5) * U)) i j)) →
      evalMatrixOne U = 1 → IsParaunitary U → U.det = LaurentPolynomial.T (2 : ℤ) → False := by
    intro U hdeg hpos hev hpara hdet
    exact hnoS1 fun j ↦
      ⟨colsFromMat 2 U j, solvesS1WithEval_colsFromMat_of_poly_criterion hdeg hpos hev hpara hdet j⟩
  exact ⟨h1_thm, h1_sec, hnoS1, hnoU, det_deltaThm1_errataGamma2_eq, det_deltaSec3_errataGamma2_ne⟩

/-- **Theorem 1 non-uniqueness without paraunitarity and `det U = t^N`**:
Over `ZMod 3` with `n = 2`, `N = 1`, and `γ = 0`:
- `U₁ = sec3MatrixPoly γ = diag(1, t)` satisfies all Theorem 1 conditions.
- `U₂ = [[t, 1 - t], [0, t]]` satisfies `U₂ ∈ P⁺_1`, `G D_1 U₂ ∈ P⁺`, and `U₂(1) = I₂`, yet
  `U₂ ≠ sec3MatrixPoly γ` and `¬ IsParaunitary U₂`.
- `U₃ = diag(t, t)` satisfies `U₃ ∈ P⁺_1`, `G D_1 U₃ ∈ P⁺`, `U₃(1) = I₂`, and `IsParaunitary U₃`,
  yet `U₃ ≠ sec3MatrixPoly γ` and `U₃.det ≠ T 1`. -/
theorem errata_thm1_nonuniqueness_without_paraunitary :
    let γ : Fin 1 → Fin 1 → ZMod 3 := 0
    let t1 : (ZMod 3)[T;T⁻¹] := LaurentPolynomial.T 1
    let U₂ : Matrix (Fin 2) (Fin 2) ((ZMod 3)[T;T⁻¹]) :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 - t1 else if i = j then t1 else 0
    let U₃ : Matrix (Fin 2) (Fin 2) ((ZMod 3)[T;T⁻¹]) := Matrix.diagonal fun _ ↦ t1
    (deltaSec3 (n := 2) γ).det ≠ 0 ∧
    (∀ i j, IsPolyDegLe 1 (U₂ i j)) ∧
    (∀ i j, IsLaurentNonneg
      ((genMatrix (n := 2) (fun i ↦ genLaurent (γ i)) *
        (diagShiftMatrix 2 1 (R := ZMod 3) * U₂)) i j)) ∧
    evalMatrixOne U₂ = 1 ∧
    ¬ IsParaunitary U₂ ∧
    U₂ ≠ sec3MatrixPoly (n := 2) γ ∧
    (∀ i j, IsPolyDegLe 1 (U₃ i j)) ∧
    (∀ i j, IsLaurentNonneg
      ((genMatrix (n := 2) (fun i ↦ genLaurent (γ i)) *
        (diagShiftMatrix 2 1 (R := ZMod 3) * U₃)) i j)) ∧
    evalMatrixOne U₃ = 1 ∧
    IsParaunitary U₃ ∧
    U₃.det ≠ LaurentPolynomial.T (1 : ℤ) ∧
    U₃ ≠ sec3MatrixPoly (n := 2) γ := by
  let γ : Fin 1 → Fin 1 → ZMod 3 := 0
  let t1 : (ZMod 3)[T;T⁻¹] := LaurentPolynomial.T 1
  let U₂ : Matrix (Fin 2) (Fin 2) ((ZMod 3)[T;T⁻¹]) :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 - t1 else if i = j then t1 else 0
  let U₃ : Matrix (Fin 2) (Fin 2) ((ZMod 3)[T;T⁻¹]) := Matrix.diagonal fun _ ↦ t1
  have hdet0 : (deltaSec3 (n := 2) γ).det ≠ 0 := by
    rw [det_deltaSec3_degOne (n := 2) γ, dotProduct_sec3DegOneVec]
    simp [γ]
  have hsec3 : sec3MatrixPoly (n := 2) γ =
      householderLaurent (sec3DegOneVec (n := 2) γ) 1 := by
    apply sec3MatrixPoly_degOne_eq
    rw [dotProduct_sec3DegOneVec]
    simp [γ]
  have hU1_00 : sec3MatrixPoly (n := 2) γ 0 0 = 1 := by
    rw [hsec3, householderLaurent_apply]
    have hv0 : sec3DegOneVec (n := 2) γ 0 = 0 := by
      change sec3DegOneVec (n := 2) γ (castPredFin 0) = 0
      rw [sec3DegOneVec_castPred]
      rfl
    simp [hv0]
  have hG1 : genMatrix (n := 2) (fun i ↦ genLaurent (γ i)) = 1 := by
    refine Matrix.ext fun i j ↦ ?_
    have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by fin_cases x <;> simp
    rcases hfin2 i with rfl | rfl <;> rcases hfin2 j with rfl | rfl
    · simp
    · rw [genMatrix_apply_of_ne_last_of_ne _ (by decide) (by decide),
        Matrix.one_apply_ne (by decide)]
    · change genMatrix (n := 2) (fun i ↦ genLaurent (γ i)) (lastIdx 2) (castPredFin 0) = _
      rw [genMatrix_apply_last_castPred, genLaurent_def, Fin.sum_univ_one]
      simp [γ]
    · simp
  have ht1deg : IsPolyDegLe 1 t1 := isPolyDegLe_T_natCast (le_refl 1)
  have hU2deg : ∀ i j, IsPolyDegLe 1 (U₂ i j) := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> dsimp only [U₂, Matrix.of_apply]
    · simpa using ht1deg
    · simpa using (isPolyDegLe_one 1).sub ht1deg
    · simp
    · simpa using ht1deg
  have hU3deg : ∀ i j, IsPolyDegLe 1 (U₃ i j) := fun i j ↦ by
    by_cases hij : i = j <;> simp [U₃, hij, ht1deg]
  have h1last : (1 : Fin 2) = lastIdx 2 := rfl
  have hU2pos : ∀ i j, IsLaurentNonneg
      ((genMatrix (n := 2) (fun i ↦ genLaurent (γ i)) *
        (diagShiftMatrix 2 1 (R := ZMod 3) * U₂)) i j) := fun i j ↦ by
    rw [hG1, Matrix.one_mul, diagShiftMatrix_def, Matrix.diagonal_mul]
    have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by fin_cases x <;> simp
    rcases hfin2 i with rfl | rfl <;> rcases hfin2 j with rfl | rfl
    · rw [ite_eq_right (by decide), one_mul]
      exact (hU2deg 0 0).isLaurentNonneg
    · rw [ite_eq_right (by decide), one_mul]
      exact (hU2deg 0 1).isLaurentNonneg
    · rw [ite_eq_left h1last]
      have h10 : U₂ 1 0 = 0 := by simp [U₂]
      rw [h10, mul_zero]
      exact isLaurentNonneg_zero
    · rw [ite_eq_left h1last]
      have h11 : U₂ 1 1 = t1 := by simp [U₂]
      rw [h11]
      dsimp only [t1]
      rw [← LaurentPolynomial.T_add, show (-(1 : ℕ) : ℤ) + 1 = 0 by omega, LaurentPolynomial.T_zero]
      exact isLaurentNonneg_one
  have hU3pos : ∀ i j, IsLaurentNonneg
      ((genMatrix (n := 2) (fun i ↦ genLaurent (γ i)) *
        (diagShiftMatrix 2 1 (R := ZMod 3) * U₃)) i j) := fun i j ↦ by
    rw [hG1, Matrix.one_mul, diagShiftMatrix_def, Matrix.diagonal_mul]
    have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by fin_cases x <;> simp
    rcases hfin2 i with rfl | rfl <;> rcases hfin2 j with rfl | rfl
    · rw [ite_eq_right (by decide), one_mul]
      exact (hU3deg 0 0).isLaurentNonneg
    · rw [ite_eq_right (by decide), one_mul]
      have h01 : U₃ 0 1 = 0 := by simp [U₃]
      rw [h01]
      exact isLaurentNonneg_zero
    · rw [ite_eq_left h1last]
      have h10 : U₃ 1 0 = 0 := by simp [U₃]
      rw [h10, mul_zero]
      exact isLaurentNonneg_zero
    · rw [ite_eq_left h1last]
      have h11 : U₃ 1 1 = t1 := by simp [U₃]
      rw [h11]
      dsimp only [t1]
      rw [← LaurentPolynomial.T_add, show (-(1 : ℕ) : ℤ) + 1 = 0 by omega, LaurentPolynomial.T_zero]
      exact isLaurentNonneg_one
  have hU2ev : evalMatrixOne U₂ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U₂, t1, evalMatrixOne_apply]
  have hU3ev : evalMatrixOne U₃ = 1 := by
    ext i j
    by_cases hij : i = j <;> simp [U₃, t1, hij, evalMatrixOne_apply, Matrix.one_apply]
  have hU2npara : ¬ IsParaunitary U₂ := by
    intro hpara
    have h01 := congrFun (congrFun (isParaunitary_iff.mp hpara) 0) 1
    rw [Matrix.mul_apply, Fin.sum_univ_two, paraConj_apply, paraConj_apply] at h01
    have hA00 : U₂ 0 0 = t1 := by simp [U₂]
    have hA01 : U₂ 0 1 = 1 - t1 := by simp [U₂]
    have hA10 : U₂ 1 0 = 0 := by simp [U₂]
    have hA11 : U₂ 1 1 = t1 := by simp [U₂]
    rw [hA00, hA01, hA10, hA11, map_zero, mul_zero, zero_add, Matrix.one_apply_ne (by decide)]
      at h01
    dsimp only [t1] at h01
    rw [LaurentPolynomial.invert_T] at h01
    have hcoeff := congrArg (fun p : (ZMod 3)[T;T⁻¹] ↦ p.coeff (-1 : ℤ)) h01
    simp only [sub_mul, one_mul, ← LaurentPolynomial.T_add, add_neg_cancel,
      LaurentPolynomial.T_zero, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
      LaurentPolynomial.coeff_one, LaurentPolynomial.T_apply, AddMonoidAlgebra.coeff_zero]
      at hcoeff
    revert hcoeff
    decide
  have hU3para : IsParaunitary U₃ := by
    rw [isParaunitary_iff]
    refine Matrix.ext fun i j ↦ ?_
    dsimp only [U₃]
    rw [paraConj_diagonal, Matrix.diagonal_mul_diagonal]
    have ht1_inv : t1 * LaurentPolynomial.invert t1 = 1 := by
      dsimp only [t1]
      rw [LaurentPolynomial.invert_T, ← LaurentPolynomial.T_add, add_neg_cancel,
        LaurentPolynomial.T_zero]
    by_cases hij : i = j <;> simp [hij, ht1_inv, Matrix.one_apply]
  have hU3det : U₃.det ≠ LaurentPolynomial.T (1 : ℤ) := by
    rw [Matrix.det_diagonal, Fin.prod_univ_two]
    intro hEq
    have hcoeff := congrArg (fun p : (ZMod 3)[T;T⁻¹] ↦ p.coeff (2 : ℤ)) hEq
    have hmul : t1 * t1 = LaurentPolynomial.T (2 : ℤ) := by
      dsimp only [t1]
      rw [← LaurentPolynomial.T_add]
      rfl
    rw [hmul, LaurentPolynomial.T_apply, LaurentPolynomial.T_apply] at hcoeff
    revert hcoeff
    decide
  have hU2ne : U₂ ≠ sec3MatrixPoly (n := 2) γ := by
    intro hEq
    have h00 := congrFun (congrFun hEq 0) 0
    rw [hU1_00] at h00
    have hA00 : U₂ 0 0 = t1 := by simp [U₂]
    rw [hA00] at h00
    have hcoeff := congrArg (fun p : (ZMod 3)[T;T⁻¹] ↦ p.coeff (1 : ℤ)) h00
    simp only [t1, LaurentPolynomial.T_apply, LaurentPolynomial.coeff_one] at hcoeff
    revert hcoeff
    decide
  have hU3ne : U₃ ≠ sec3MatrixPoly (n := 2) γ := by
    intro hEq
    have h00 := congrFun (congrFun hEq 0) 0
    rw [hU1_00] at h00
    have hA00 : U₃ 0 0 = t1 := by simp [U₃]
    rw [hA00] at h00
    have hcoeff := congrArg (fun p : (ZMod 3)[T;T⁻¹] ↦ p.coeff (1 : ℤ)) h00
    simp only [t1, LaurentPolynomial.T_apply, LaurentPolynomial.coeff_one] at hcoeff
    revert hcoeff
    decide
  exact ⟨hdet0, hU2deg, hU2pos, hU2ev, hU2npara, hU2ne, hU3deg, hU3pos, hU3ev, hU3para,
    hU3det, hU3ne⟩

/-- Closed-form extraction of `reconstructCoeff` at degree `N = 1`:
`γ_{i, 1} = (U_1)_{i, j} * (U_1)_{n, j}⁻¹`. -/
theorem reconstructCoeff_degOne_eq {n : ℕ} [NeZero n] {F : Type*} [Field F]
    (U : Matrix (Fin n) (Fin n) (F[T;T⁻¹])) {j : Fin n}
    (hj : coeffMatrix U 1 (lastIdx n) j ≠ 0) (i : Fin (n - 1)) :
    reconstructCoeff 1 U j i 0 =
      coeffMatrix U 1 (castPredFin i) j * (coeffMatrix U 1 (lastIdx n) j)⁻¹ := by
  let q : PowerSeries F := (revPoly 1 (U (lastIdx n) j) : Polynomial F)
  have hq0 : PowerSeries.constantCoeff q ≠ 0 := by
    rw [Polynomial.constantCoeff_coe, coeff_revPoly_zero]
    simpa [coeffMatrix_apply] using hj
  have hinv : PowerSeries.constantCoeff q⁻¹ = (PowerSeries.constantCoeff q)⁻¹ := by
    have h1 := congrArg PowerSeries.constantCoeff (PowerSeries.mul_inv_cancel q hq0)
    rw [map_mul, map_one] at h1
    exact eq_inv_of_mul_eq_one_right h1
  rw [reconstructCoeff_def, show (1 - 1 - (0 : Fin 1).1 : ℕ) = 0 from rfl,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul]
  change PowerSeries.constantCoeff
      ((revPoly 1 (U (castPredFin i) j) : Polynomial F) : PowerSeries F) *
      PowerSeries.constantCoeff q⁻¹ = _
  rw [hinv, Polynomial.constantCoeff_coe, Polynomial.constantCoeff_coe, coeff_revPoly_zero,
    coeff_revPoly_zero, coeffMatrix_apply, coeffMatrix_apply, Nat.cast_one]

private def errataQ : Matrix (Fin 3) (Fin 3) (ZMod 5) :=
  Matrix.of fun i j ↦ if i = j then 4 else 3

private lemma errataQ_symm : errataQᵀ = errataQ := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private lemma errataP0_symm : ((1 : Matrix (Fin 3) (Fin 3) (ZMod 5)) - errataQ)ᵀ =
    1 - errataQ := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private lemma errataQ_mul_self : errataQ * errataQ = errataQ := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> decide

private lemma errataP0_mul_self :
    ((1 : Matrix (Fin 3) (Fin 3) (ZMod 5)) - errataQ) * (1 - errataQ) = 1 - errataQ := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> decide

private lemma errataP0_mul_Q :
    ((1 : Matrix (Fin 3) (Fin 3) (ZMod 5)) - errataQ) * errataQ = 0 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> decide

private lemma errataQ_mul_P0 :
    errataQ * ((1 : Matrix (Fin 3) (Fin 3) (ZMod 5)) - errataQ) = 0 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> decide

private lemma errataQ_last_ne_zero : ∀ j : Fin 3, errataQ (lastIdx 3) j ≠ 0 := fun j ↦ by
  fin_cases j <;> decide

private lemma errata_evalNegOne_entry (i j : Fin 3) :
    (1 : Matrix (Fin 3) (Fin 3) (ZMod 5)) i j - errataQ i j + (-1) * errataQ i j =
      if i = j then (3 : ZMod 5) else 4 := by
  fin_cases i <;> fin_cases j <;> decide

private lemma errata_evalNegOne_det :
    (Matrix.of fun i j : Fin 3 ↦ if i = j then (3 : ZMod 5) else 4).det = (1 : ZMod 5) := by
  rw [Matrix.det_fin_three]
  decide

private lemma zmod5_one_ne_neg_one_pow_one : (1 : ZMod 5) ≠ (-1 : ZMod 5) ^ 1 := by
  decide

private lemma errataQ_entries :
    errataQ 0 0 = 4 ∧ errataQ 2 0 = 3 ∧ errataQ 0 2 = 3 ∧ errataQ 2 2 = 4 := by
  decide

private lemma zmod5_three_mul_two : (3 : ZMod 5) * 2 = 1 := by
  decide

private lemma zmod5_four_mul_four : (4 : ZMod 5) * 4 = 1 := by
  decide

private lemma zmod5_four_mul_two_ne_three_mul_four : (4 : ZMod 5) * 2 ≠ 3 * 4 := by
  decide

/-- **Section 4 converse counterexample when `det U = t^N` is omitted**:
Over `ZMod 5` with `n = 3, N = 1`, `U(t) = (I_3 - Q) + t Q` (for `Q = I_3 - 2 v vᵀ`,
`v = (1, 1, 1)`) is in `P⁺_1`, is paraunitary, satisfies `U(1) = I_3`, and has every entry of
the last row of `U_1` nonzero, yet `U.det ≠ t^1`, `\eqref{zeta}` produces distinct generators
on column `0` vs column `2`, and `U` is not constructible by Section 3. -/
theorem errata_sec4_converse_counterexample_det :
    let _hp5 : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    let Q : Matrix (Fin 3) (Fin 3) (ZMod 5) := Matrix.of fun i j ↦ if i = j then 4 else 3
    let U : Matrix (Fin 3) (Fin 3) ((ZMod 5)[T;T⁻¹]) :=
      ((1 : Matrix (Fin 3) (Fin 3) (ZMod 5)) - Q).map LaurentPolynomial.C +
        (LaurentPolynomial.T (1 : ℤ) : (ZMod 5)[T;T⁻¹]) • Q.map LaurentPolynomial.C
    (∀ i j, IsPolyDegLe 1 (U i j)) ∧
    IsParaunitary U ∧
    evalMatrixOne U = 1 ∧
    (∀ j : Fin 3, coeffMatrix U 1 (lastIdx 3) j ≠ 0) ∧
    U.det ≠ LaurentPolynomial.T (1 : ℤ) ∧
    reconstructCoeff 1 U 0 ≠ reconstructCoeff 1 U 2 ∧
    (∀ γ : Fin 2 → Fin 1 → ZMod 5, IsUnit (deltaSec3 (n := 3) γ).det →
      sec3MatrixPoly (n := 3) γ ≠ U) := by
  have _hp5 : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let P0 : Matrix (Fin 3) (Fin 3) (ZMod 5) := (1 : Matrix (Fin 3) (Fin 3) (ZMod 5)) - errataQ
  let U : Matrix (Fin 3) (Fin 3) ((ZMod 5)[T;T⁻¹]) :=
    P0.map LaurentPolynomial.C +
      (LaurentPolynomial.T (1 : ℤ) : (ZMod 5)[T;T⁻¹]) • errataQ.map LaurentPolynomial.C
  have hUdeg : ∀ i j, IsPolyDegLe 1 (U i j) := fun i j ↦ by
    dsimp only [U]
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.map_apply, smul_eq_mul,
      mul_comm (LaurentPolynomial.T (1 : ℤ))]
    exact (isPolyDegLe_C 1 _).add (isPolyDegLe_C_mul_T_natCast (le_refl 1) _)
  have hUpara : IsParaunitary U := by
    have hP0_map : (P0.map LaurentPolynomial.C) * (P0.map LaurentPolynomial.C) =
        P0.map LaurentPolynomial.C := by
      rw [← Matrix.map_mul, errataP0_mul_self]
    have hQ_map : (errataQ.map LaurentPolynomial.C) * (errataQ.map LaurentPolynomial.C) =
        errataQ.map LaurentPolynomial.C := by
      rw [← Matrix.map_mul, errataQ_mul_self]
    have hP0Q_map : (P0.map LaurentPolynomial.C) * (errataQ.map LaurentPolynomial.C) = 0 := by
      rw [← Matrix.map_mul, errataP0_mul_Q]
      refine Matrix.ext fun i j ↦ ?_
      simp
    have hQP0_map : (errataQ.map LaurentPolynomial.C) * (P0.map LaurentPolynomial.C) = 0 := by
      rw [← Matrix.map_mul, errataQ_mul_P0]
      refine Matrix.ext fun i j ↦ ?_
      simp
    have hTmul : (LaurentPolynomial.T (1 : ℤ) : (ZMod 5)[T;T⁻¹]) *
        LaurentPolynomial.T (-1 : ℤ) = 1 := by
      rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
    have hUpc : paraConj U = P0.map LaurentPolynomial.C +
        (LaurentPolynomial.T (-1 : ℤ) : (ZMod 5)[T;T⁻¹]) •
          errataQ.map LaurentPolynomial.C := by
      dsimp only [U]
      rw [paraConj_add, paraConj_C, errataP0_symm]
      congr 1
      refine Matrix.ext fun i j ↦ ?_
      have hQji : errataQ j i = errataQ i j := congrFun (congrFun errataQ_symm i) j
      simp [paraConj_apply, LaurentPolynomial.invert_T, hQji]
    rw [isParaunitary_iff, hUpc]
    dsimp only [U]
    rw [add_mul, mul_add, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, hP0_map, hP0Q_map, hQP0_map, hQ_map, smul_zero, smul_zero, add_zero,
      zero_add, smul_smul, hTmul, one_smul]
    refine Matrix.ext fun i j ↦ ?_
    simp only [Matrix.add_apply, Matrix.map_apply, P0, Matrix.sub_apply, map_sub,
      sub_add_cancel]
    by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
  have hUev : evalMatrixOne U = 1 := by
    ext i j
    dsimp only [U, P0]
    rw [evalMatrixOne_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
      Matrix.map_apply, smul_eq_mul, map_add, map_mul, LaurentPolynomial.evalOne_C,
      LaurentPolynomial.evalOne_C, LaurentPolynomial.evalOne_T, one_mul, Matrix.sub_apply,
      sub_add_cancel]
  have hU1entry : ∀ i j : Fin 3, coeffMatrix U 1 i j = errataQ i j := fun i j ↦ by
    rw [coeffMatrix_apply]
    dsimp only [U]
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.map_apply, smul_eq_mul,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply, LaurentPolynomial.C_apply,
      ite_eq_right (by omega), zero_add, LaurentPolynomial.coeff_T_mul,
      show (1 : ℤ) - 1 = 0 by omega, LaurentPolynomial.C_apply, ite_eq_left rfl]
  have hlast_ne : ∀ j : Fin 3, coeffMatrix U 1 (lastIdx 3) j ≠ 0 := fun j ↦ by
    rw [hU1entry]
    exact errataQ_last_ne_zero j
  have hUdet_ne : U.det ≠ LaurentPolynomial.T (1 : ℤ) := by
    intro hdet
    have hneg := det_evalMatrixNegOne_eq_neg_one_pow (n := 3) (N := 1) hdet
    have hT1 : evalNegOne (LaurentPolynomial.T (1 : ℤ) : (ZMod 5)[T;T⁻¹]) = -1 := by
      simpa using evalNegOne_T_natCast (R := ZMod 5) 1
    have hW0_det : (evalMatrixNegOne U).det = (1 : ZMod 5) := by
      have hevNeg : evalMatrixNegOne U = Matrix.of fun i j : Fin 3 ↦
          if i = j then (3 : ZMod 5) else 4 := by
        ext i j
        rw [evalMatrixNegOne_apply]
        dsimp only [U, P0]
        rw [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.map_apply, smul_eq_mul,
          map_add, map_mul, evalNegOne_C, evalNegOne_C, hT1, Matrix.sub_apply]
        exact errata_evalNegOne_entry i j
      rw [hevNeg]
      exact errata_evalNegOne_det
    rw [hW0_det] at hneg
    exact zmod5_one_ne_neg_one_pow_one hneg
  have hcol_diff : reconstructCoeff 1 U 0 ≠ reconstructCoeff 1 U 2 := by
    intro hEq
    have h00 := congrArg (fun f : Fin 2 → Fin 1 → ZMod 5 ↦ f 0 0) hEq
    rw [reconstructCoeff_degOne_eq U (hlast_ne 0) 0,
      reconstructCoeff_degOne_eq U (hlast_ne 2) 0, hU1entry, hU1entry, hU1entry, hU1entry] at h00
    have h3inv : (3 : ZMod 5)⁻¹ = 2 := inv_eq_of_mul_eq_one_right zmod5_three_mul_two
    have h4inv : (4 : ZMod 5)⁻¹ = 4 := inv_eq_of_mul_eq_one_right zmod5_four_mul_four
    have h00' : errataQ 0 0 * (errataQ 2 0)⁻¹ = errataQ 0 2 * (errataQ 2 2)⁻¹ := h00
    rw [errataQ_entries.1, errataQ_entries.2.1, errataQ_entries.2.2.1, errataQ_entries.2.2.2,
      h3inv, h4inv] at h00'
    exact zmod5_four_mul_two_ne_three_mul_four h00'
  have hno_sec3 : ∀ γ : Fin 2 → Fin 1 → ZMod 5,
      IsUnit (deltaSec3 (n := 3) γ).det → sec3MatrixPoly (n := 3) γ ≠ U := by
    intro γ hunit hEq
    have hdet := (sec3MatrixPoly_theorem hunit).2.2.2.2.1
    rw [hEq] at hdet
    exact hUdet_ne hdet
  exact ⟨hUdeg, hUpara, hUev, hlast_ne, hUdet_ne, hcol_diff, hno_sec3⟩

/-- **Section 4 converse counterexample when `U(1) = I_n` is omitted**:
Over `ZMod 3` with `n = 2, N = 1`, `U = diag(-1, -t)` is in `P⁺_1`, is paraunitary, has
`det U = t^1`, and has `(U_1)_{1,1} = 2 ≠ 0`, yet `U(1) ≠ I_2` and `U` does not equal
`sec3MatrixPoly γ` for any generator `γ : Fin 1 → Fin 1 → ZMod 3`. -/
theorem errata_sec4_converse_counterexample_evalOne :
    let U : Matrix (Fin 2) (Fin 2) ((ZMod 3)[T;T⁻¹]) :=
      Matrix.diagonal ![(-1 : (ZMod 3)[T;T⁻¹]), -LaurentPolynomial.T (1 : ℤ)]
    (∀ i j, IsPolyDegLe 1 (U i j)) ∧
    IsParaunitary U ∧
    U.det = LaurentPolynomial.T (1 : ℤ) ∧
    coeffMatrix U 1 (lastIdx 2) 1 ≠ 0 ∧
    evalMatrixOne U ≠ 1 ∧
    (∀ γ : Fin 1 → Fin 1 → ZMod 3, sec3MatrixPoly (n := 2) γ ≠ U) := by
  let U : Matrix (Fin 2) (Fin 2) ((ZMod 3)[T;T⁻¹]) :=
    Matrix.diagonal ![(-1 : (ZMod 3)[T;T⁻¹]), -LaurentPolynomial.T (1 : ℤ)]
  have hdeg : ∀ i j, IsPolyDegLe 1 (U i j) := fun i j ↦ by
    fin_cases i <;> fin_cases j
    · simpa [U] using (isPolyDegLe_one 1).neg
    · simp [U]
    · simp [U]
    · simpa [U] using (isPolyDegLe_T_natCast (le_refl 1)).neg
  have hpara : IsParaunitary U := by
    rw [isParaunitary_iff]
    refine Matrix.ext fun i j ↦ ?_
    have hT : (LaurentPolynomial.T (1 : ℤ) : (ZMod 3)[T;T⁻¹]) *
        LaurentPolynomial.invert (LaurentPolynomial.T (1 : ℤ)) = 1 := by
      rw [LaurentPolynomial.invert_T, ← LaurentPolynomial.T_add, add_neg_cancel,
        LaurentPolynomial.T_zero]
    dsimp only [U]
    rw [paraConj_diagonal, Matrix.diagonal_mul_diagonal]
    fin_cases i <;> fin_cases j
    · simp
    · simp
    · simp
    · rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      change (-LaurentPolynomial.T (1 : ℤ) : (ZMod 3)[T;T⁻¹]) *
          LaurentPolynomial.invert (-LaurentPolynomial.T (1 : ℤ)) = 1
      rw [map_neg, neg_mul_neg, hT]
  have hdet : U.det = LaurentPolynomial.T (1 : ℤ) := by
    rw [Matrix.det_diagonal, Fin.prod_univ_two]
    simp
  have hlast : coeffMatrix U 1 (lastIdx 2) 1 ≠ 0 := by
    rw [coeffMatrix_apply]
    have h11 : U (lastIdx 2) 1 = -LaurentPolynomial.T (1 : ℤ) := by
      change U 1 1 = _
      simp [U]
    rw [h11, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, LaurentPolynomial.T_apply,
      ite_eq_left rfl]
    decide
  have hev_ne : evalMatrixOne U ≠ 1 := by
    intro hEq
    have h00 := congrFun (congrFun hEq 0) 0
    simp only [evalMatrixOne_apply, U, Matrix.diagonal_apply_eq, Matrix.cons_val_zero, map_neg,
      map_one, Matrix.one_apply_eq] at h00
    revert h00
    decide
  have hno_sec3 : ∀ γ : Fin 1 → Fin 1 → ZMod 3, sec3MatrixPoly (n := 2) γ ≠ U := by
    intro γ hEq
    have hdelta_ne : (deltaSec3 (n := 2) γ).det ≠ 0 := by
      rw [det_deltaSec3_degOne (n := 2) γ, dotProduct_sec3DegOneVec, Fin.sum_univ_one]
      have hx : ∀ x : ZMod 3, x ^ 2 + 1 ≠ 0 := by decide
      exact hx (γ 0 0)
    have h1 := (sec3MatrixPoly_theorem (IsUnit.mk0 _ hdelta_ne)).2.2.1
    rw [hEq] at h1
    exact hev_ne h1
  exact ⟨hdeg, hpara, hdet, hlast, hev_ne, hno_sec3⟩

end ErrataCounterexamples

end Papers.arxiv_2305_08167
