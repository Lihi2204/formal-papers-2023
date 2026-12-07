module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Naoki Marumo, Takeru Matsuda, and Yuto Miyatake, "Modelling the discretization error of initial
value problems using the Wishart distribution", arXiv:2306.04084 (v2),
https://arxiv.org/abs/2306.04084v2. Original paper copyright (c) 2023 Naoki Marumo, Takeru Matsuda,
and Yuto Miyatake, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.Matrix.PosSemidefProjection

import PaperLib.Analysis.Matrix.Loewner.Basic
import PaperLib.Analysis.Matrix.LogDet
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Interior-Edge Block-Coordinate Subproblem and Optimality (`arXiv:2306.04084v2`)

This module formalizes the square-root congruence and unitary diagonalization infrastructure
together with the interior-edge block-coordinate ascent subproblem and
Proposition 1 from Section 3.2 of Naoki Marumo, Takeru
Matsuda, and Yuto Miyatake, *Modelling the discretization error of initial value problems using the
Wishart distribution* (`arXiv:2306.04084v2`).

For an interior edge `e = (i, j)` between two non-root vertices (`i ≠ 0`, `j ≠ 0`) with weights
`k_i, k_j > 0` and symmetric matrices `A, B ∈ 𝕊^p`, the feasible region is
`{Y ∈ 𝕊_+^p | -k_j B ≺ Y ≺ k_i A}` (`subproblemOneFeasible`), which forces `A ≻ O` whenever
nonempty (`posDef_left_of_subproblemOneFeasible`). Maximizing
`k_i log det(A - k_i⁻¹ Y) + k_j log det(B + k_j⁻¹ Y)` (`subproblemOneObj`) has the unique global
maximizer
`Y* = (k_i k_j / (k_i + k_j)) A^{1/2} proj_{𝕊_+^p}(I - A^{-1/2} B A^{-1/2}) A^{1/2}`
(`subproblemOneSol`), where `proj_{𝕊_+^p}` is certified as the unique Euclidean (Frobenius)
nearest positive semidefinite matrix via Higham's projection theorem
(`subproblemOneSol_higham_projection`, `subproblemOneSol_isBestApprox`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2306_04084`.

* **Square-root congruence and unitary diagonalization helpers**:
  `posSemidef_cfcSqrt`, `isHermitian_cfcSqrt`, `transpose_cfcSqrt`, `isHermitian_inv_cfcSqrt`,
  `isHermitian_symmPart_inv_cfcSqrt`, `inv_cfcSqrt_mul_symm_eq`,
  `isHermitian_inv_cfcSqrt_mul_of_isSymm`, `posDef_cfcSqrt`, `isUnit_cfcSqrt`,
  `isUnit_inv_cfcSqrt`, `cfcSqrt_mul_inv_mul_cfcSqrt`, `inv_cfcSqrt_mul_cfcSqrt_mul`,
  `inv_cfcSqrt_mul_self_mul_inv_cfcSqrt`, `inv_cfcSqrt_mul_mul_cfcSqrt`,
  `det_cfcSqrt_mul_mul_cfcSqrt`,
  `log_det_cfcSqrt_mul_mul_cfcSqrt`, `trace_cfcSqrt_mul_mul_cfcSqrt_mul_inv`,
  `trace_mul_nonneg_of_posSemidef`, `conjStarAlgAut_diagonal_add`,
  `conjStarAlgAut_diagonal_sub`, `conjStarAlgAut_diagonal_smul`,
  `conjStarAlgAut_diagonal_neg`, `conjStarAlgAut_diagonal_mul`,
  `conjStarAlgAut_diagonal_one`, `posDef_conjStarAlgAut_diagonal_iff`,
  `posSemidef_conjStarAlgAut_diagonal_iff`, `trace_conjStarAlgAut_diagonal`,
  `inv_conjStarAlgAut_diagonal`, `isHermitian_diagonal_real`, `cfc_diagonal_real`,
  `cfc_conjStarAlgAut_diagonal`, `spectral_theorem_real`,
  `posSemidefPart_one_sub_eq_conjStarAlgAut`, `posDef_smul_sub_iff`, `posDef_smul_add_iff`.
* **Interior-edge subproblem & Proposition 1**:
  `subproblemOneFeasible`, `subproblemOneFeasible_def`, `subproblemOneFeasible_iff`,
  `subproblemOneFeasible_iff_scaled`, `posDef_left_of_subproblemOneFeasible`,
  `subproblemOneObj`, `subproblemOneObj_def`, `subproblemOneSol`, `subproblemOneSol_def`,
  `subproblemOneSol_eq_of_isSymm`, `subproblemOneSol_feasible`, `subproblemOneSol_isMaxOn`,
  `eq_subproblemOneSol_of_isMaxOn`, `subproblemOneSol_kkt`,
  `subproblemOneSol_higham_projection`, `subproblemOneSol_isBestApprox`.

## Source correspondence

* `arxiv_v2.tex` (`arXiv:2306.04084v2`, Section 3.2):
  * Equation `\eqref{sub_opt_problem}` and line 476: `subproblemOneFeasible`, `subproblemOneObj`,
    `posDef_left_of_subproblemOneFeasible`.
  * Proposition 1 (, lines 478–526): `subproblemOneSol`,
    `subproblemOneSol_feasible`, `subproblemOneSol_isMaxOn`, `eq_subproblemOneSol_of_isMaxOn`,
    `subproblemOneSol_kkt`, `subproblemOneSol_higham_projection`, `subproblemOneSol_isBestApprox`.

## Formalization Notes

See `Papers/arxiv_2306_04084/RootSubproblem.lean` and `README.md#formalization-notes` for
concrete `Fin 2` counterexamples to the intermediate strict Loewner step in the proof of
Proposition 1 (lines 501–503) and the cross-reference in Proposition 2 (line 540).
-/

public section

namespace Papers.arxiv_2306_04084

noncomputable section

open scoped Matrix MatrixOrder Matrix.Norms.Frobenius

/-! ### 1. Square-Root Congruence and Unitary Diagonalization Helpers -/

section Helpers

/-- The real matrix square root `CFC.sqrt A` is positive semidefinite. -/
theorem posSemidef_cfcSqrt {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) :
    (CFC.sqrt A).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)

/-- The real matrix square root `CFC.sqrt A` is Hermitian. -/
theorem isHermitian_cfcSqrt {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) :
    (CFC.sqrt A).IsHermitian :=
  (posSemidef_cfcSqrt A).isHermitian

/-- The real matrix square root `CFC.sqrt A` is symmetric (`(CFC.sqrt A)ᵀ = CFC.sqrt A`). -/
theorem transpose_cfcSqrt {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) :
    (CFC.sqrt A)ᵀ = CFC.sqrt A := by
  simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
    isHermitian_cfcSqrt A

/-- The inverse of `CFC.sqrt A` is Hermitian. -/
theorem isHermitian_inv_cfcSqrt {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) :
    ((CFC.sqrt A)⁻¹).IsHermitian :=
  (isHermitian_cfcSqrt A).inv

/-- The symmetric part of `(CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹` is Hermitian. -/
theorem isHermitian_symmPart_inv_cfcSqrt {p : ℕ} (A B : Matrix (Fin p) (Fin p) ℝ) :
    ((1 / 2 : ℝ) • ((CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹ +
      ((CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹)ᵀ)).IsHermitian := by
  simp [Matrix.IsHermitian, add_comm]

/-- For symmetric `B`, the symmetric part of `(CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹` equals
`(CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹`. -/
theorem inv_cfcSqrt_mul_symm_eq {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ)
    {B : Matrix (Fin p) (Fin p) ℝ} (hB : B.IsSymm) :
    (1 / 2 : ℝ) • ((CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹ +
      ((CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹)ᵀ) =
      (CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹ := by
  have hRinv : ((CFC.sqrt A)⁻¹)ᵀ = (CFC.sqrt A)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, transpose_cfcSqrt]
  have hsymm : ((CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹)ᵀ =
      (CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹ := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hRinv, hB.eq, mul_assoc]
  rw [hsymm, ← two_smul ℝ, smul_smul]
  norm_num

/-- If `B` is symmetric, then `(CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹` is Hermitian. -/
theorem isHermitian_inv_cfcSqrt_mul_of_isSymm {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ)
    {B : Matrix (Fin p) (Fin p) ℝ} (hB : B.IsSymm) :
    ((CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹).IsHermitian := by
  rw [← inv_cfcSqrt_mul_symm_eq A hB]
  exact isHermitian_symmPart_inv_cfcSqrt A B

/-- If `A` is positive definite, then `CFC.sqrt A` is positive definite. -/
theorem posDef_cfcSqrt {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosDef) :
    (CFC.sqrt A).PosDef := by
  have hsq : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hdet : (CFC.sqrt A).det ≠ 0 := by
    intro h0
    have hpos := hA.det_pos
    rw [← hsq, Matrix.det_mul, h0, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  exact (posSemidef_cfcSqrt A).posDef_iff_det_ne_zero.mpr hdet

/-- If `A` is positive definite, then `CFC.sqrt A` is a unit. -/
theorem isUnit_cfcSqrt {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosDef) :
    IsUnit (CFC.sqrt A) :=
  (posDef_cfcSqrt hA).isUnit

/-- If `A` is positive definite, then `(CFC.sqrt A)⁻¹` is a unit. -/
theorem isUnit_inv_cfcSqrt {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosDef) :
    IsUnit ((CFC.sqrt A)⁻¹) :=
  Matrix.isUnit_nonsing_inv_iff.mpr (isUnit_cfcSqrt hA)

/-- Cancellation of congruence by `CFC.sqrt A` and `(CFC.sqrt A)⁻¹` for positive definite `A`. -/
theorem cfcSqrt_mul_inv_mul_cfcSqrt {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosDef)
    (M : Matrix (Fin p) (Fin p) ℝ) :
    CFC.sqrt A * ((CFC.sqrt A)⁻¹ * M * (CFC.sqrt A)⁻¹) * CFC.sqrt A = M := by
  have hu : IsUnit (CFC.sqrt A).det := (posDef_cfcSqrt hA).det_pos.ne'.isUnit
  calc CFC.sqrt A * ((CFC.sqrt A)⁻¹ * M * (CFC.sqrt A)⁻¹) * CFC.sqrt A
      = (CFC.sqrt A * (CFC.sqrt A)⁻¹) * M * ((CFC.sqrt A)⁻¹ * CFC.sqrt A) := by
        simp only [mul_assoc]
    _ = M := by
        rw [Matrix.mul_nonsing_inv _ hu, Matrix.nonsing_inv_mul _ hu, one_mul, mul_one]

/-- Inverse congruence cancellation `(CFC.sqrt A)⁻¹ * (CFC.sqrt A * X * CFC.sqrt A) * (CFC.sqrt A)⁻¹
= X` for positive definite `A`. -/
theorem inv_cfcSqrt_mul_cfcSqrt_mul {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosDef)
    (X : Matrix (Fin p) (Fin p) ℝ) :
    (CFC.sqrt A)⁻¹ * (CFC.sqrt A * X * CFC.sqrt A) * (CFC.sqrt A)⁻¹ = X := by
  have hu : IsUnit (CFC.sqrt A).det := (posDef_cfcSqrt hA).det_pos.ne'.isUnit
  calc (CFC.sqrt A)⁻¹ * (CFC.sqrt A * X * CFC.sqrt A) * (CFC.sqrt A)⁻¹
      = ((CFC.sqrt A)⁻¹ * CFC.sqrt A) * X * (CFC.sqrt A * (CFC.sqrt A)⁻¹) := by
        simp only [mul_assoc]
    _ = X := by
        rw [Matrix.nonsing_inv_mul _ hu, Matrix.mul_nonsing_inv _ hu, one_mul, mul_one]

/-- Normalization identity `(CFC.sqrt A)⁻¹ * A * (CFC.sqrt A)⁻¹ = 1` for positive definite `A`. -/
theorem inv_cfcSqrt_mul_self_mul_inv_cfcSqrt {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.PosDef) :
    (CFC.sqrt A)⁻¹ * A * (CFC.sqrt A)⁻¹ = 1 := by
  nth_rw 2 [← CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg]
  simpa only [mul_one] using inv_cfcSqrt_mul_cfcSqrt_mul hA 1

/-- Inverse congruence identity `(CFC.sqrt A * M * CFC.sqrt A)⁻¹ = (CFC.sqrt A)⁻¹ * M⁻¹ *
(CFC.sqrt A)⁻¹` for positive definite `A` and `M`. -/
theorem inv_cfcSqrt_mul_mul_cfcSqrt {p : ℕ} {A M : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.PosDef) (hM : M.PosDef) :
    (CFC.sqrt A * M * CFC.sqrt A)⁻¹ = (CFC.sqrt A)⁻¹ * M⁻¹ * (CFC.sqrt A)⁻¹ := by
  set R := CFC.sqrt A
  have hR : IsUnit R.det := (posDef_cfcSqrt hA).det_pos.ne'.isUnit
  have hMd : IsUnit M.det := hM.det_pos.ne'.isUnit
  refine Matrix.inv_eq_right_inv ?_
  calc (R * M * R) * (R⁻¹ * M⁻¹ * R⁻¹)
      = (R * M) * ((R * R⁻¹) * M⁻¹) * R⁻¹ := by simp only [mul_assoc]
    _ = R * ((M * M⁻¹) * R⁻¹) := by
        rw [Matrix.mul_nonsing_inv _ hR, one_mul]
        simp only [mul_assoc]
    _ = R * R⁻¹ := by rw [Matrix.mul_nonsing_inv _ hMd, one_mul]
    _ = 1 := Matrix.mul_nonsing_inv _ hR

/-- Determinant factorization `(CFC.sqrt A * X * CFC.sqrt A).det = A.det * X.det` for positive
definite `A`. -/
theorem det_cfcSqrt_mul_mul_cfcSqrt {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosDef)
    (X : Matrix (Fin p) (Fin p) ℝ) :
    (CFC.sqrt A * X * CFC.sqrt A).det = A.det * X.det := by
  have hsq : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  calc (CFC.sqrt A * X * CFC.sqrt A).det
      = (CFC.sqrt A).det * X.det * (CFC.sqrt A).det := by simp only [Matrix.det_mul]
    _ = (CFC.sqrt A * CFC.sqrt A).det * X.det := by rw [Matrix.det_mul]; ring
    _ = A.det * X.det := by rw [hsq]

/-- Log-determinant congruence identity for positive definite `A` and `X`. -/
theorem log_det_cfcSqrt_mul_mul_cfcSqrt {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.PosDef) {X : Matrix (Fin p) (Fin p) ℝ} (hX : X.PosDef) :
    Real.log (CFC.sqrt A * X * CFC.sqrt A).det = Real.log A.det + Real.log X.det := by
  rw [det_cfcSqrt_mul_mul_cfcSqrt hA, Real.log_mul hA.det_pos.ne' hX.det_pos.ne']

/-- Trace invariance `((CFC.sqrt A * X * CFC.sqrt A) * A⁻¹).trace = X.trace` for positive definite
`A`. -/
theorem trace_cfcSqrt_mul_mul_cfcSqrt_mul_inv {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.PosDef) (X : Matrix (Fin p) (Fin p) ℝ) :
    ((CFC.sqrt A * X * CFC.sqrt A) * A⁻¹).trace = X.trace := by
  set R := CFC.sqrt A
  have hu : IsUnit R.det := (posDef_cfcSqrt hA).det_pos.ne'.isUnit
  have hA_det : IsUnit A.det := hA.det_pos.ne'.isUnit
  have hRAR : R * A⁻¹ * R = 1 := by
    have hmul : (R * A⁻¹ * R) * R = 1 * R := by
      calc (R * A⁻¹ * R) * R = R * (A⁻¹ * (R * R)) := by simp only [mul_assoc]
        _ = R * (A⁻¹ * A) := by rw [CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg]
        _ = R * 1 := by rw [Matrix.nonsing_inv_mul _ hA_det]
        _ = 1 * R := by rw [mul_one, one_mul]
    calc R * A⁻¹ * R = (R * A⁻¹ * R) * (R * R⁻¹) := by rw [Matrix.mul_nonsing_inv _ hu, mul_one]
      _ = ((R * A⁻¹ * R) * R) * R⁻¹ := by simp only [mul_assoc]
      _ = (1 * R) * R⁻¹ := by rw [hmul]
      _ = 1 := by rw [one_mul, Matrix.mul_nonsing_inv _ hu]
  calc ((R * X * R) * A⁻¹).trace
      = ((R * X) * (R * A⁻¹)).trace := by simp only [mul_assoc]
    _ = ((R * A⁻¹) * (R * X)).trace := Matrix.trace_mul_comm _ _
    _ = ((R * A⁻¹ * R) * X).trace := by simp only [mul_assoc]
    _ = X.trace := by rw [hRAR, one_mul]

/-- Nonnegativity of `(P * Q).trace` for positive semidefinite real matrices `P` and `Q`. -/
theorem trace_mul_nonneg_of_posSemidef {p : ℕ} {P Q : Matrix (Fin p) (Fin p) ℝ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    0 ≤ (P * Q).trace := by
  have h := hP.re_frobenius_inner_nonneg hQ
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, hP.isHermitian.eq] at h
  simpa only [RCLike.re_to_real] using h

/-- Addition of unitarily conjugated diagonal matrices. -/
theorem conjStarAlgAut_diagonal_add {p : ℕ} (U : Matrix.unitaryGroup (Fin p) ℝ)
    (d₁ d₂ : Fin p → ℝ) :
    Unitary.conjStarAlgAut ℝ (Matrix (Fin p) (Fin p) ℝ) U (Matrix.diagonal d₁) +
      Unitary.conjStarAlgAut ℝ (Matrix (Fin p) (Fin p) ℝ) U (Matrix.diagonal d₂) =
      Unitary.conjStarAlgAut ℝ (Matrix (Fin p) (Fin p) ℝ) U (Matrix.diagonal (d₁ + d₂)) := by
  rw [← map_add, Matrix.diagonal_add]
  rfl

/-- Subtraction of unitarily conjugated diagonal matrices. -/
theorem conjStarAlgAut_diagonal_sub {p : ℕ} (U : Matrix.unitaryGroup (Fin p) ℝ)
    (d₁ d₂ : Fin p → ℝ) :
    Unitary.conjStarAlgAut ℝ (Matrix (Fin p) (Fin p) ℝ) U (Matrix.diagonal d₁) -
      Unitary.conjStarAlgAut ℝ (Matrix (Fin p) (Fin p) ℝ) U (Matrix.diagonal d₂) =
      Unitary.conjStarAlgAut ℝ (Matrix (Fin p) (Fin p) ℝ) U (Matrix.diagonal (d₁ - d₂)) := by
  rw [← map_sub, Matrix.diagonal_sub]
  rfl

/-- Scalar multiplication of a unitarily conjugated diagonal matrix. -/
theorem conjStarAlgAut_diagonal_smul {p : ℕ} (U : Matrix.unitaryGroup (Fin p) ℝ)
    (c : ℝ) (d : Fin p → ℝ) :
    c • Unitary.conjStarAlgAut ℝ (Matrix (Fin p) (Fin p) ℝ) U (Matrix.diagonal d) =
      Unitary.conjStarAlgAut ℝ (Matrix (Fin p) (Fin p) ℝ) U (Matrix.diagonal (c • d)) := by
  rw [← map_smul, Matrix.diagonal_smul]

/-- Negation of a unitarily conjugated diagonal matrix. -/
theorem conjStarAlgAut_diagonal_neg {p : ℕ} (U : Matrix.unitaryGroup (Fin p) ℝ)
    (d : Fin p → ℝ) :
    -Unitary.conjStarAlgAut ℝ (Matrix (Fin p) (Fin p) ℝ) U (Matrix.diagonal d) =
      Unitary.conjStarAlgAut ℝ (Matrix (Fin p) (Fin p) ℝ) U (Matrix.diagonal (-d)) := by
  rw [← map_neg, Matrix.diagonal_neg]
  rfl

/-- Product of unitarily conjugated diagonal matrices. -/
theorem conjStarAlgAut_diagonal_mul {p : ℕ} (U : Matrix.unitaryGroup (Fin p) ℝ)
    (d₁ d₂ : Fin p → ℝ) :
    Unitary.conjStarAlgAut ℝ (Matrix (Fin p) (Fin p) ℝ) U (Matrix.diagonal d₁) *
      Unitary.conjStarAlgAut ℝ (Matrix (Fin p) (Fin p) ℝ) U (Matrix.diagonal d₂) =
      Unitary.conjStarAlgAut ℝ (Matrix (Fin p) (Fin p) ℝ) U
        (Matrix.diagonal fun m ↦ d₁ m * d₂ m) := by
  rw [← map_mul, Matrix.diagonal_mul_diagonal]

/-- Unitary conjugation fixes the identity diagonal matrix. -/
theorem conjStarAlgAut_diagonal_one {p : ℕ} (U : Matrix.unitaryGroup (Fin p) ℝ) :
    Unitary.conjStarAlgAut ℝ (Matrix (Fin p) (Fin p) ℝ) U
      (Matrix.diagonal fun _ ↦ (1 : ℝ)) = 1 := by
  rw [Matrix.diagonal_one, map_one]

/-- Positive definiteness of a unitarily conjugated diagonal matrix. -/
theorem posDef_conjStarAlgAut_diagonal_iff {p : ℕ} (U : Matrix.unitaryGroup (Fin p) ℝ)
    (d : Fin p → ℝ) :
    (Unitary.conjStarAlgAut ℝ (Matrix (Fin p) (Fin p) ℝ) U (Matrix.diagonal d)).PosDef ↔
      ∀ m, 0 < d m := by
  rw [Unitary.conjStarAlgAut_apply,
    Matrix.IsUnit.posDef_star_right_conjugate_iff Unitary.isUnit_coe, Matrix.posDef_diagonal_iff]

/-- Positive semidefiniteness of a unitarily conjugated diagonal matrix. -/
theorem posSemidef_conjStarAlgAut_diagonal_iff {p : ℕ} (U : Matrix.unitaryGroup (Fin p) ℝ)
    (d : Fin p → ℝ) :
    (Unitary.conjStarAlgAut ℝ (Matrix (Fin p) (Fin p) ℝ) U (Matrix.diagonal d)).PosSemidef ↔
      ∀ m, 0 ≤ d m := by
  rw [Unitary.conjStarAlgAut_apply,
    Matrix.IsUnit.posSemidef_star_right_conjugate_iff Unitary.isUnit_coe,
    Matrix.posSemidef_diagonal_iff]

/-- Trace of a unitarily conjugated diagonal matrix equals the sum of diagonal entries. -/
theorem trace_conjStarAlgAut_diagonal {p : ℕ} (U : Matrix.unitaryGroup (Fin p) ℝ)
    (d : Fin p → ℝ) :
    (Unitary.conjStarAlgAut ℝ (Matrix (Fin p) (Fin p) ℝ) U (Matrix.diagonal d)).trace =
      ∑ m, d m := by
  rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self,
    one_mul, Matrix.trace_diagonal]

/-- Inverse of a unitarily conjugated invertible diagonal matrix. -/
theorem inv_conjStarAlgAut_diagonal {p : ℕ} (U : Matrix.unitaryGroup (Fin p) ℝ)
    {d : Fin p → ℝ} (hd : ∀ m, d m ≠ 0) :
    (Unitary.conjStarAlgAut ℝ (Matrix (Fin p) (Fin p) ℝ) U (Matrix.diagonal d))⁻¹ =
      Unitary.conjStarAlgAut ℝ (Matrix (Fin p) (Fin p) ℝ) U
        (Matrix.diagonal fun m ↦ (d m)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [conjStarAlgAut_diagonal_mul]
  have h1 : (fun m ↦ d m * (d m)⁻¹) = fun _ ↦ (1 : ℝ) := funext fun m ↦ mul_inv_cancel₀ (hd m)
  rw [h1, conjStarAlgAut_diagonal_one]

private lemma isHermitian_diagonal_real {p : ℕ} (d : Fin p → ℝ) :
    (Matrix.diagonal d).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.diagonal_transpose]

private lemma cfc_diagonal_real {p : ℕ} (d : Fin p → ℝ) (f : ℝ → ℝ) :
    cfc f (Matrix.diagonal d) = Matrix.diagonal (fun k ↦ f (d k)) := by
  refine Matrix.toEuclideanLin.injective
      ((EuclideanSpace.basisFun (Fin p) ℝ).toBasis.ext fun k ↦ ?_)
  have heig :
      Matrix.toEuclideanLin (Matrix.diagonal d) (EuclideanSpace.basisFun (Fin p) ℝ k) =
        d k • EuclideanSpace.basisFun (Fin p) ℝ k := by
    ext j
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal,
      PiLp.smul_apply, smul_eq_mul, EuclideanSpace.basisFun_apply, PiLp.ofLp_single,
      Pi.single_apply, mul_ite, mul_one, mul_zero]
    by_cases hjk : j = k <;> simp [hjk]
  simp only [OrthonormalBasis.coe_toBasis]
  rw [(isHermitian_diagonal_real d).toEuclideanLin_cfc_apply_of_apply_eq_smul f heig]
  ext j
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal,
    PiLp.smul_apply, smul_eq_mul, EuclideanSpace.basisFun_apply, PiLp.ofLp_single,
    Pi.single_apply, mul_ite, mul_one, mul_zero]
  by_cases hjk : j = k <;> simp [hjk]

private lemma cfc_conjStarAlgAut_diagonal {p : ℕ} (U : Matrix.unitaryGroup (Fin p) ℝ)
    (d : Fin p → ℝ) (f : ℝ → ℝ) :
    cfc f (Unitary.conjStarAlgAut ℝ (Matrix (Fin p) (Fin p) ℝ) U (Matrix.diagonal d)) =
      Unitary.conjStarAlgAut ℝ (Matrix (Fin p) (Fin p) ℝ) U
        (Matrix.diagonal fun m ↦ f (d m)) := by
  let M := Unitary.conjStarAlgAut ℝ (Matrix (Fin p) (Fin p) ℝ) U (Matrix.diagonal d)
  have hM : M.IsHermitian := by
    dsimp only [M]
    rw [Unitary.conjStarAlgAut_apply]
    exact Matrix.isHermitian_mul_mul_conjTranspose _ (isHermitian_diagonal_real d)
  have hMU : M * (U : Matrix (Fin p) (Fin p) ℝ) =
      (U : Matrix (Fin p) (Fin p) ℝ) * Matrix.diagonal d := by
    dsimp only [M]
    rw [Unitary.conjStarAlgAut_apply, mul_assoc, mul_assoc, Unitary.coe_star_mul_self, mul_one]
  have hcfc := hM.cfc_mul_eq_mul_cfc (isHermitian_diagonal_real d) hMU f
  rw [cfc_diagonal_real] at hcfc
  rw [Unitary.conjStarAlgAut_apply]
  calc cfc f M
      = cfc f M * ((U : Matrix (Fin p) (Fin p) ℝ) *
          ((star U : Matrix.unitaryGroup (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ)) := by
        rw [Unitary.coe_mul_star_self, mul_one]
    _ = (cfc f M * (U : Matrix (Fin p) (Fin p) ℝ)) *
          ((star U : Matrix.unitaryGroup (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ) := by
        rw [mul_assoc]
    _ = (U : Matrix (Fin p) (Fin p) ℝ) * Matrix.diagonal (fun m ↦ f (d m)) *
          star (U : Matrix (Fin p) (Fin p) ℝ) := by
        rw [hcfc, Unitary.coe_star]

/-- Real spectral decomposition `C = U * diag(eigenvalues) * Uᵀ` for Hermitian real matrices. -/
theorem spectral_theorem_real {p : ℕ} {C : Matrix (Fin p) (Fin p) ℝ} (hC : C.IsHermitian) :
    C = Unitary.conjStarAlgAut ℝ (Matrix (Fin p) (Fin p) ℝ) hC.eigenvectorUnitary
      (Matrix.diagonal hC.eigenvalues) := by
  have h := hC.spectral_theorem
  rwa [RCLike.ofReal_real_eq_id, Function.id_comp] at h

/-- Spectral diagonalization of `(1 - C)_+` in the eigenbasis of `C`. -/
theorem posSemidefPart_one_sub_eq_conjStarAlgAut {p : ℕ}
    {C : Matrix (Fin p) (Fin p) ℝ} (hC : C.IsHermitian)
    (h1C : (1 - C).IsHermitian) :
    h1C.posSemidefPart =
      Unitary.conjStarAlgAut ℝ (Matrix (Fin p) (Fin p) ℝ) hC.eigenvectorUnitary
        (Matrix.diagonal fun m ↦ max (1 - hC.eigenvalues m) 0) := by
  have hC_eq := spectral_theorem_real hC
  have h1C_eq : 1 - C =
      Unitary.conjStarAlgAut ℝ (Matrix (Fin p) (Fin p) ℝ) hC.eigenvectorUnitary
        (Matrix.diagonal fun m ↦ 1 - hC.eigenvalues m) := by
    conv_lhs => rw [hC_eq, ← conjStarAlgAut_diagonal_one hC.eigenvectorUnitary]
    rw [conjStarAlgAut_diagonal_sub]
    rfl
  rw [h1C.posSemidefPart_eq_cfc, h1C_eq, cfc_conjStarAlgAut_diagonal]

/-- Scaling equivalence `(k • M - Y).PosDef ↔ (M - (1 / k) • Y).PosDef` for `0 < k`. -/
theorem posDef_smul_sub_iff {p : ℕ} {k : ℝ} (hk : 0 < k)
    (M Y : Matrix (Fin p) (Fin p) ℝ) :
    (k • M - Y).PosDef ↔ (M - (1 / k) • Y).PosDef := by
  have h1 : k • (M - (1 / k) • Y) = k • M - Y := by
    rw [smul_sub, smul_smul, mul_one_div_cancel hk.ne', one_smul]
  have h2 : (1 / k) • (k • M - Y) = M - (1 / k) • Y := by
    rw [smul_sub, smul_smul, one_div_mul_cancel hk.ne', one_smul]
  exact ⟨fun h ↦ h2 ▸ h.smul (one_div_pos.mpr hk), fun h ↦ h1 ▸ h.smul hk⟩

/-- Scaling equivalence `(k • M + Y).PosDef ↔ (M + (1 / k) • Y).PosDef` for `0 < k`. -/
theorem posDef_smul_add_iff {p : ℕ} {k : ℝ} (hk : 0 < k)
    (M Y : Matrix (Fin p) (Fin p) ℝ) :
    (k • M + Y).PosDef ↔ (M + (1 / k) • Y).PosDef := by
  have h1 : k • (M + (1 / k) • Y) = k • M + Y := by
    rw [smul_add, smul_smul, mul_one_div_cancel hk.ne', one_smul]
  have h2 : (1 / k) • (k • M + Y) = M + (1 / k) • Y := by
    rw [smul_add, smul_smul, one_div_mul_cancel hk.ne', one_smul]
  exact ⟨fun h ↦ h2 ▸ h.smul (one_div_pos.mpr hk), fun h ↦ h1 ▸ h.smul hk⟩

end Helpers

/-! ### 2. Interior-Edge Block-Coordinate Subproblem and Optimality -/

section SubproblemOne

/-- Feasibility predicate for the interior-edge block-coordinate subproblem: `Y` is positive
semidefinite and satisfies `-k_j • B ≺ Y ≺ k_i • A` in the strict Loewner order. -/
def subproblemOneFeasible {p : ℕ} (k_i k_j : ℝ) (A B Y : Matrix (Fin p) (Fin p) ℝ) : Prop :=
  Y.PosSemidef ∧ (k_i • A - Y).PosDef ∧ (k_j • B + Y).PosDef

/-- Definitional expansion of `subproblemOneFeasible`. -/
theorem subproblemOneFeasible_def {p : ℕ} (k_i k_j : ℝ) (A B Y : Matrix (Fin p) (Fin p) ℝ) :
    subproblemOneFeasible k_i k_j A B Y =
      (Y.PosSemidef ∧ (k_i • A - Y).PosDef ∧ (k_j • B + Y).PosDef) :=
  (rfl)

/-- Equivalence characterization of `subproblemOneFeasible`. -/
@[simp, grind =]
theorem subproblemOneFeasible_iff {p : ℕ} (k_i k_j : ℝ) (A B Y : Matrix (Fin p) (Fin p) ℝ) :
    subproblemOneFeasible k_i k_j A B Y ↔
      Y.PosSemidef ∧ (k_i • A - Y).PosDef ∧ (k_j • B + Y).PosDef :=
  Iff.rfl

/-- Scaled form of `subproblemOneFeasible` when `0 < k_i` and `0 < k_j`, expressing strict
Loewner feasibility via `(A - (1 / k_i) • Y).PosDef` and `(B + (1 / k_j) • Y).PosDef`. -/
theorem subproblemOneFeasible_iff_scaled {p : ℕ} {k_i k_j : ℝ} (hk_i : 0 < k_i)
    (hk_j : 0 < k_j) (A B Y : Matrix (Fin p) (Fin p) ℝ) :
    subproblemOneFeasible k_i k_j A B Y ↔
      Y.PosSemidef ∧ (A - (1 / k_i) • Y).PosDef ∧ (B + (1 / k_j) • Y).PosDef := by
  rw [subproblemOneFeasible_iff, posDef_smul_sub_iff hk_i, posDef_smul_add_iff hk_j]

/-- If the interior-edge block-coordinate subproblem is feasible with `0 < k_i`, then `A` is
positive definite. -/
theorem posDef_left_of_subproblemOneFeasible {p : ℕ} {k_i k_j : ℝ} (hk_i : 0 < k_i)
    {A B : Matrix (Fin p) (Fin p) ℝ} (hfeas : ∃ Y, subproblemOneFeasible k_i k_j A B Y) :
    A.PosDef := by
  obtain ⟨Y, hY_psd, hAY_pd, _⟩ := hfeas
  have hkA : (k_i • A).PosDef := by
    simpa only [sub_add_cancel] using hAY_pd.add_posSemidef hY_psd
  simpa only [smul_smul, one_div_mul_cancel hk_i.ne', one_smul] using
    hkA.smul (one_div_pos.mpr hk_i)

/-- Objective function of the interior-edge block-coordinate subproblem:
`k_i * Real.log (A - (1 / k_i) • Y).det + k_j * Real.log (B + (1 / k_j) • Y).det`. -/
def subproblemOneObj {p : ℕ} (k_i k_j : ℝ) (A B Y : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  k_i * Real.log (A - (1 / k_i) • Y).det + k_j * Real.log (B + (1 / k_j) • Y).det

/-- Definitional expansion of `subproblemOneObj`. -/
theorem subproblemOneObj_def {p : ℕ} (k_i k_j : ℝ) (A B Y : Matrix (Fin p) (Fin p) ℝ) :
    subproblemOneObj k_i k_j A B Y =
      k_i * Real.log (A - (1 / k_i) • Y).det +
        k_j * Real.log (B + (1 / k_j) • Y).det :=
  (rfl)

/-- Closed-form maximizer for the interior-edge block-coordinate subproblem:
`((k_i * k_j) / (k_i + k_j)) • (R * (1 - C)_+ * R)` where `R = CFC.sqrt A` and `C` is the
symmetrization of `R⁻¹ * B * R⁻¹` (agreeing with `R⁻¹ * B * R⁻¹` when `B` is symmetric). -/
def subproblemOneSol {p : ℕ} (k_i k_j : ℝ)
    (A B : Matrix (Fin p) (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  let R := CFC.sqrt A
  let M := R⁻¹ * B * R⁻¹
  let C := (1 / 2 : ℝ) • (M + Mᵀ)
  have hC : (1 - C).IsHermitian :=
    Matrix.isHermitian_one.sub (by simp [C, Matrix.IsHermitian, add_comm])
  ((k_i * k_j) / (k_i + k_j)) • (R * hC.posSemidefPart * R)

/-- Definitional expansion of `subproblemOneSol`. -/
theorem subproblemOneSol_def {p : ℕ} (k_i k_j : ℝ) (A B : Matrix (Fin p) (Fin p) ℝ)
    (hC : (1 - (1 / 2 : ℝ) • ((CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹ +
      ((CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹)ᵀ)).IsHermitian) :
    subproblemOneSol k_i k_j A B =
      ((k_i * k_j) / (k_i + k_j)) • (CFC.sqrt A * hC.posSemidefPart * CFC.sqrt A) :=
  (rfl)

/-- When `B` is symmetric, `subproblemOneSol` simplifies to
`((k_i * k_j) / (k_i + k_j)) • (R * (1 - R⁻¹ * B * R⁻¹)_+ * R)` with `R = CFC.sqrt A`. -/
theorem subproblemOneSol_eq_of_isSymm {p : ℕ} (k_i k_j : ℝ) (A : Matrix (Fin p) (Fin p) ℝ)
    {B : Matrix (Fin p) (Fin p) ℝ} (hB : B.IsSymm)
    (hC : (1 - (CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹).IsHermitian) :
    subproblemOneSol k_i k_j A B =
      ((k_i * k_j) / (k_i + k_j)) • (CFC.sqrt A * hC.posSemidefPart * CFC.sqrt A) := by
  have heq : (1 / 2 : ℝ) • ((CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹ +
      ((CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹)ᵀ) = (CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹ :=
    inv_cfcSqrt_mul_symm_eq A hB
  have hC' : (1 - (1 / 2 : ℝ) • ((CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹ +
      ((CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹)ᵀ)).IsHermitian :=
    Matrix.isHermitian_one.sub (isHermitian_symmPart_inv_cfcSqrt A B)
  rw [subproblemOneSol_def k_i k_j A B hC']
  congr 2
  rw [hC'.posSemidefPart_eq_cfc, hC.posSemidefPart_eq_cfc, heq]

/-- **Higham PSD projection certification for `subproblemOneSol`**: when `B.IsSymm`, the projection
factor `(1 - (CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹)_+` is the unique Euclidean (Frobenius) nearest
positive semidefinite matrix to `1 - (CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹`. -/
theorem subproblemOneSol_higham_projection {p : ℕ} (k_i k_j : ℝ)
    (A : Matrix (Fin p) (Fin p) ℝ) {B : Matrix (Fin p) (Fin p) ℝ} (hB : B.IsSymm) :
    let C := (CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹
    have h1C : (1 - C).IsHermitian :=
      Matrix.isHermitian_one.sub (isHermitian_inv_cfcSqrt_mul_of_isSymm A hB)
    h1C.posSemidefPart.PosSemidef ∧
      (∀ Z : Matrix (Fin p) (Fin p) ℝ, Z.PosSemidef →
        ‖(1 - C) - h1C.posSemidefPart‖ ≤ ‖(1 - C) - Z‖ ∧
        (‖(1 - C) - Z‖ = ‖(1 - C) - h1C.posSemidefPart‖ ↔ Z = h1C.posSemidefPart)) ∧
      subproblemOneSol k_i k_j A B =
        ((k_i * k_j) / (k_i + k_j)) • (CFC.sqrt A * h1C.posSemidefPart * CFC.sqrt A) := by
  intro C h1C
  refine ⟨h1C.posSemidef_posSemidefPart, fun Z hZ ↦ ?_,
    subproblemOneSol_eq_of_isSymm k_i k_j A hB h1C⟩
  exact ⟨h1C.frobenius_norm_sub_posSemidefPart_le hZ,
    h1C.frobenius_norm_sub_posSemidefPart_eq_iff hZ⟩

/-- **Weighted-congruence Frobenius projection optimality of `subproblemOneSol`**: when `A.PosDef`,
`B.IsSymm`, and `0 < k_i, k_j`, `subproblemOneSol k_i k_j A B` is the unique positive semidefinite
matrix `Y` minimizing the Frobenius distance
`‖(1 - A^{-1/2} B A^{-1/2}) - ((k_i + k_j)/(k_i k_j)) A^{-1/2} Y A^{-1/2}‖`. -/
theorem subproblemOneSol_isBestApprox {p : ℕ} {k_i k_j : ℝ} (hk_i : 0 < k_i) (hk_j : 0 < k_j)
    {A B : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosDef) (hB : B.IsSymm) :
    let R := CFC.sqrt A
    let C := R⁻¹ * B * R⁻¹
    let α := (k_i * k_j) / (k_i + k_j)
    let normalize : Matrix (Fin p) (Fin p) ℝ → Matrix (Fin p) (Fin p) ℝ :=
      fun Y ↦ α⁻¹ • (R⁻¹ * Y * R⁻¹)
    let YStar := subproblemOneSol k_i k_j A B
    YStar.PosSemidef ∧
      ∀ Y : Matrix (Fin p) (Fin p) ℝ, Y.PosSemidef →
        ‖(1 - C) - normalize YStar‖ ≤ ‖(1 - C) - normalize Y‖ ∧
        (‖(1 - C) - normalize Y‖ = ‖(1 - C) - normalize YStar‖ ↔ Y = YStar) := by
  intro R C α normalize YStar
  have h1C : (1 - C).IsHermitian :=
    Matrix.isHermitian_one.sub (isHermitian_inv_cfcSqrt_mul_of_isSymm A hB)
  have hα : 0 < α := div_pos (mul_pos hk_i hk_j) (add_pos hk_i hk_j)
  have hR_unit : IsUnit R⁻¹ := isUnit_inv_cfcSqrt hA
  have hR_star : star R⁻¹ = R⁻¹ := (isHermitian_inv_cfcSqrt A).eq
  have hsol : YStar = α • (R * h1C.posSemidefPart * R) :=
    subproblemOneSol_eq_of_isSymm k_i k_j A hB h1C
  have hnorm_star : normalize YStar = h1C.posSemidefPart := by
    dsimp only [normalize]
    rw [hsol, mul_smul_comm, smul_mul_assoc, smul_smul,
      inv_mul_cancel₀ hα.ne', one_smul, inv_cfcSqrt_mul_cfcSqrt_mul hA]
  have hYStar_psd : YStar.PosSemidef := by
    rw [hsol]
    have hR_star' : star R = R := (isHermitian_cfcSqrt A).eq
    have hcongr : (R * h1C.posSemidefPart * R).PosSemidef := by
      have h := (Matrix.IsUnit.posSemidef_star_right_conjugate_iff (isUnit_cfcSqrt hA)
        (x := h1C.posSemidefPart)).mpr h1C.posSemidef_posSemidefPart
      rwa [hR_star'] at h
    exact hcongr.smul hα.le
  refine ⟨hYStar_psd, fun Y hY ↦ ?_⟩
  have hnorm_psd : (normalize Y).PosSemidef := by
    dsimp only [normalize]
    have hcongr : (R⁻¹ * Y * R⁻¹).PosSemidef := by
      have h := (Matrix.IsUnit.posSemidef_star_right_conjugate_iff hR_unit (x := Y)).mpr hY
      rwa [hR_star] at h
    exact hcongr.smul (inv_pos.mpr hα).le
  rw [hnorm_star]
  refine ⟨h1C.frobenius_norm_sub_posSemidefPart_le hnorm_psd, ?_⟩
  rw [h1C.frobenius_norm_sub_posSemidefPart_eq_iff hnorm_psd]
  constructor
  · intro heq
    rw [← hnorm_star] at heq
    have hcongr_eq : R⁻¹ * Y * R⁻¹ = R⁻¹ * YStar * R⁻¹ := by
      have h := congrArg (fun M ↦ α • M) heq
      simpa only [normalize, smul_smul, mul_inv_cancel₀ hα.ne', one_smul] using h
    calc Y = R * (R⁻¹ * Y * R⁻¹) * R := (cfcSqrt_mul_inv_mul_cfcSqrt hA Y).symm
      _ = R * (R⁻¹ * YStar * R⁻¹) * R := by rw [hcongr_eq]
      _ = YStar := cfcSqrt_mul_inv_mul_cfcSqrt hA YStar
  · rintro rfl; exact hnorm_star

private lemma subproblemOne_congruence_feasible {p : ℕ} {k_i k_j : ℝ} (hk_i : 0 < k_i)
    (hk_j : 0 < k_j) {A B Y : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosDef) :
    subproblemOneFeasible k_i k_j A B Y ↔
      let R := CFC.sqrt A
      let X := R⁻¹ * Y * R⁻¹
      let C := R⁻¹ * B * R⁻¹
      X.PosSemidef ∧ (1 - (1 / k_i) • X).PosDef ∧ (C + (1 / k_j) • X).PosDef := by
  dsimp only
  set R := CFC.sqrt A
  set X := R⁻¹ * Y * R⁻¹
  set C := R⁻¹ * B * R⁻¹
  have hR_unit : IsUnit R⁻¹ := isUnit_inv_cfcSqrt hA
  have hR_star : star R⁻¹ = R⁻¹ := (isHermitian_inv_cfcSqrt A).eq
  have h1 : R⁻¹ * (A - (1 / k_i) • Y) * R⁻¹ = 1 - (1 / k_i) • X := by
    rw [mul_sub, sub_mul, inv_cfcSqrt_mul_self_mul_inv_cfcSqrt hA, mul_smul_comm, smul_mul_assoc]
  have h2 : R⁻¹ * (B + (1 / k_j) • Y) * R⁻¹ = C + (1 / k_j) • X := by
    rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  rw [subproblemOneFeasible_iff_scaled hk_i hk_j]
  have hX_psd : X.PosSemidef ↔ Y.PosSemidef := by
    have h := Matrix.IsUnit.posSemidef_star_right_conjugate_iff hR_unit (x := Y)
    rwa [hR_star] at h
  have h1_pd : (1 - (1 / k_i) • X).PosDef ↔ (A - (1 / k_i) • Y).PosDef := by
    rw [← h1]
    have h := Matrix.IsUnit.posDef_star_right_conjugate_iff hR_unit (x := A - (1 / k_i) • Y)
    rwa [hR_star] at h
  have h2_pd : (C + (1 / k_j) • X).PosDef ↔ (B + (1 / k_j) • Y).PosDef := by
    rw [← h2]
    have h := Matrix.IsUnit.posDef_star_right_conjugate_iff hR_unit (x := B + (1 / k_j) • Y)
    rwa [hR_star] at h
  exact ⟨fun ⟨ha, hb, hc⟩ ↦ ⟨hX_psd.mpr ha, h1_pd.mpr hb, h2_pd.mpr hc⟩,
    fun ⟨ha, hb, hc⟩ ↦ ⟨hX_psd.mp ha, h1_pd.mp hb, h2_pd.mp hc⟩⟩

private lemma subproblemOne_neg_div_lt_eigenvalue {p : ℕ} {k_i k_j : ℝ} (hk_i : 0 < k_i)
    (hk_j : 0 < k_j) {A B : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosDef)
    (hB : B.IsSymm) (hfeas : ∃ Y₀, subproblemOneFeasible k_i k_j A B Y₀) :
    let C := (CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹
    have hC : C.IsHermitian := isHermitian_inv_cfcSqrt_mul_of_isSymm A hB
    ∀ m, -(k_i / k_j) < hC.eigenvalues m := by
  intro C hC m
  obtain ⟨Y₀, hY₀⟩ := hfeas
  obtain ⟨_, h1, h2⟩ := (subproblemOne_congruence_feasible hk_i hk_j hA).mp hY₀
  set X₀ := (CFC.sqrt A)⁻¹ * Y₀ * (CFC.sqrt A)⁻¹
  have hsum : (k_i • (1 - (1 / k_i) • X₀) + k_j • (C + (1 / k_j) • X₀)).PosDef :=
    (h1.smul hk_i).add (h2.smul hk_j)
  have hlin : k_i • (1 - (1 / k_i) • X₀) + k_j • (C + (1 / k_j) • X₀) =
      k_i • (1 : Matrix (Fin p) (Fin p) ℝ) + k_j • C := by
    simp only [smul_sub, smul_add, smul_smul, mul_one_div_cancel hk_i.ne',
      mul_one_div_cancel hk_j.ne', one_smul]
    abel
  rw [hlin] at hsum
  have hdiv : ((k_i / k_j) • (1 : Matrix (Fin p) (Fin p) ℝ) + C).PosDef := by
    have hsmul := hsum.smul (one_div_pos.mpr hk_j)
    have heq : (1 / k_j) • (k_i • (1 : Matrix (Fin p) (Fin p) ℝ) + k_j • C) =
        (k_i / k_j) • (1 : Matrix (Fin p) (Fin p) ℝ) + C := by
      rw [smul_add, smul_smul, smul_smul, one_div_mul_cancel hk_j.ne', one_smul,
        one_div_mul_eq_div]
    rwa [heq] at hsmul
  have hC_eq := spectral_theorem_real hC
  have hdiag : (k_i / k_j) • (1 : Matrix (Fin p) (Fin p) ℝ) + C =
      Unitary.conjStarAlgAut ℝ (Matrix (Fin p) (Fin p) ℝ) hC.eigenvectorUnitary
        (Matrix.diagonal fun j ↦ k_i / k_j + hC.eigenvalues j) := by
    conv_lhs =>
      rw [hC_eq, ← conjStarAlgAut_diagonal_one hC.eigenvectorUnitary,
        conjStarAlgAut_diagonal_smul, conjStarAlgAut_diagonal_add]
    congr 1; ext a b; simp [Matrix.diagonal]
  rw [hdiag, posDef_conjStarAlgAut_diagonal_iff] at hdiv
  linarith [hdiv m]

private lemma subproblemOne_obj_eq_congruence {p : ℕ} {k_i k_j : ℝ} (hk_i : 0 < k_i)
    (hk_j : 0 < k_j) {A B Y : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosDef)
    (hY : subproblemOneFeasible k_i k_j A B Y) :
    let X := (CFC.sqrt A)⁻¹ * Y * (CFC.sqrt A)⁻¹
    let C := (CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹
    subproblemOneObj k_i k_j A B Y =
      (k_i + k_j) * Real.log A.det +
        (k_i * Real.log (1 - (1 / k_i) • X).det + k_j * Real.log (C + (1 / k_j) • X).det) := by
  dsimp only
  set R := CFC.sqrt A
  set X := R⁻¹ * Y * R⁻¹
  set C := R⁻¹ * B * R⁻¹
  obtain ⟨_, h1, h2⟩ := (subproblemOne_congruence_feasible hk_i hk_j hA).mp hY
  have hY_eq : Y = R * X * R := cfcSqrt_mul_inv_mul_cfcSqrt hA Y |>.symm
  have hAY : A - (1 / k_i) • Y = R * (1 - (1 / k_i) • X) * R := by
    calc A - (1 / k_i) • Y
        = R * 1 * R - (1 / k_i) • (R * X * R) := by
          rw [mul_one, CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg, hY_eq]
      _ = R * (1 - (1 / k_i) • X) * R := by
          rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
  have hBY : B + (1 / k_j) • Y = R * (C + (1 / k_j) • X) * R := by
    calc B + (1 / k_j) • Y
        = R * C * R + (1 / k_j) • (R * X * R) := by
          rw [cfcSqrt_mul_inv_mul_cfcSqrt hA B, hY_eq]
      _ = R * (C + (1 / k_j) • X) * R := by
          rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  rw [subproblemOneObj_def, hAY, hBY, log_det_cfcSqrt_mul_mul_cfcSqrt hA h1,
    log_det_cfcSqrt_mul_mul_cfcSqrt hA h2]
  ring

private lemma subproblemOne_XStar_specs {p : ℕ} {k_i k_j : ℝ} (hk_i : 0 < k_i)
    (hk_j : 0 < k_j) {A B : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosDef)
    (hB : B.IsSymm) (hfeas : ∃ Y₀, subproblemOneFeasible k_i k_j A B Y₀) :
    let C := (CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹
    have hC : C.IsHermitian := isHermitian_inv_cfcSqrt_mul_of_isSymm A hB
    let XStar := ((k_i * k_j) / (k_i + k_j)) • (Matrix.isHermitian_one.sub hC).posSemidefPart
    XStar.PosSemidef ∧
      (1 - (1 / k_i) • XStar).PosDef ∧
      (C + (1 / k_j) • XStar).PosDef ∧
      (-((C + (1 / k_j) • XStar)⁻¹ - (1 - (1 / k_i) • XStar)⁻¹)).PosSemidef ∧
      (((C + (1 / k_j) • XStar)⁻¹ - (1 - (1 / k_i) • XStar)⁻¹) * XStar).trace = 0 := by
  intro C hC XStar
  have heig_gt := subproblemOne_neg_div_lt_eigenvalue hk_i hk_j hA hB hfeas
  set U := hC.eigenvectorUnitary
  set Φ := Unitary.conjStarAlgAut ℝ (Matrix (Fin p) (Fin p) ℝ) U
  set lam : Fin p → ℝ := hC.eigenvalues
  set α : ℝ := (k_i * k_j) / (k_i + k_j)
  have hα : 0 < α := div_pos (mul_pos hk_i hk_j) (add_pos hk_i hk_j)
  have hk_sum : 0 < k_i + k_j := add_pos hk_i hk_j
  have hC_eq : C = Φ (Matrix.diagonal lam) := spectral_theorem_real hC
  have hposPart_eq : (Matrix.isHermitian_one.sub hC).posSemidefPart =
      Φ (Matrix.diagonal fun m ↦ max (1 - lam m) 0) :=
    posSemidefPart_one_sub_eq_conjStarAlgAut hC (Matrix.isHermitian_one.sub hC)
  set x : Fin p → ℝ := fun m ↦ α * max (1 - lam m) 0
  set a : Fin p → ℝ := fun m ↦ 1 - (1 / k_i) * x m
  set b : Fin p → ℝ := fun m ↦ lam m + (1 / k_j) * x m
  have hXStar_eq : XStar = Φ (Matrix.diagonal x) := by
    change α • (Matrix.isHermitian_one.sub hC).posSemidefPart = Φ (Matrix.diagonal x)
    rw [hposPart_eq, conjStarAlgAut_diagonal_smul]
    rfl
  have h1_eq : 1 - (1 / k_i) • XStar = Φ (Matrix.diagonal a) := by
    rw [hXStar_eq, ← conjStarAlgAut_diagonal_one U, conjStarAlgAut_diagonal_smul,
      conjStarAlgAut_diagonal_sub]
    rfl
  have h2_eq : C + (1 / k_j) • XStar = Φ (Matrix.diagonal b) := by
    rw [hC_eq, hXStar_eq, conjStarAlgAut_diagonal_smul, conjStarAlgAut_diagonal_add]
    rfl
  have hx_nonneg : ∀ m, 0 ≤ x m := fun m ↦ mul_nonneg hα.le (le_max_right _ _)
  have hlam_bound : ∀ m, -k_i < k_j * lam m := by
    intro m
    have hlt : -(k_i / k_j) < lam m := heig_gt m
    rw [← neg_div, div_lt_iff₀ hk_j] at hlt
    linarith
  have ha_pos : ∀ m, 0 < a m := by
    intro m
    rcases le_total (1 - lam m) 0 with hm | hm
    · simp only [a, x, max_eq_right hm, mul_zero, sub_zero, zero_lt_one]
    · have hmax : max (1 - lam m) 0 = 1 - lam m := max_eq_left hm
      have hprod : (1 / k_i) * (α * (1 - lam m)) < 1 := by
        have hcoef : (1 / k_i) * α = k_j / (k_i + k_j) := by
          dsimp only [α]
          field_simp
        rw [← mul_assoc, hcoef, div_mul_eq_mul_div, div_lt_one hk_sum, mul_sub, mul_one]
        linarith [hlam_bound m]
      dsimp only [a, x]
      rw [hmax]
      linarith
  have hb_pos : ∀ m, 0 < b m := by
    intro m
    rcases le_total (1 - lam m) 0 with hm | hm
    · have hmax : max (1 - lam m) 0 = 0 := max_eq_right hm
      dsimp only [b, x]
      rw [hmax, mul_zero, mul_zero, add_zero]
      linarith
    · have hmax : max (1 - lam m) 0 = 1 - lam m := max_eq_left hm
      have hcoef : (1 / k_j) * α = k_i / (k_i + k_j) := by
        dsimp only [α]
        field_simp
      have hval : b m = (k_i + k_j * lam m) / (k_i + k_j) := by
        dsimp only [b, x]
        rw [hmax, ← mul_assoc, hcoef]
        field_simp
        ring
      rw [hval]
      exact div_pos (by linarith [hlam_bound m]) hk_sum
  have hinv1 : (1 - (1 / k_i) • XStar)⁻¹ = Φ (Matrix.diagonal fun m ↦ (a m)⁻¹) := by
    rw [h1_eq]
    exact inv_conjStarAlgAut_diagonal U fun m ↦ (ha_pos m).ne'
  have hinv2 : (C + (1 / k_j) • XStar)⁻¹ = Φ (Matrix.diagonal fun m ↦ (b m)⁻¹) := by
    rw [h2_eq]
    exact inv_conjStarAlgAut_diagonal U fun m ↦ (hb_pos m).ne'
  have hdiff_eq : (C + (1 / k_j) • XStar)⁻¹ - (1 - (1 / k_i) • XStar)⁻¹ =
      Φ (Matrix.diagonal fun m ↦ (b m)⁻¹ - (a m)⁻¹) := by
    rw [hinv2, hinv1, conjStarAlgAut_diagonal_sub]
    rfl
  have hcomp : ∀ m, ((b m)⁻¹ - (a m)⁻¹) * x m = 0 ∧ 0 ≤ -((b m)⁻¹ - (a m)⁻¹) := by
    intro m
    rcases le_total (1 - lam m) 0 with hm | hm
    · have hmax : max (1 - lam m) 0 = 0 := max_eq_right hm
      have hx0 : x m = 0 := by simp [x, hmax]
      have ha1 : a m = 1 := by simp [a, hx0]
      have hb1 : 1 ≤ b m := by simp [b, hx0]; linarith
      have hbinv : (b m)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hb1
      refine ⟨by rw [hx0, mul_zero], ?_⟩
      rw [ha1, inv_one]
      linarith
    · have hmax : max (1 - lam m) 0 = 1 - lam m := max_eq_left hm
      have hab : a m = b m := by
        dsimp only [a, b, x, α]
        rw [hmax]
        field_simp
        ring
      rw [hab, sub_self, zero_mul, neg_zero]
      exact ⟨rfl, le_rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hXStar_eq, posSemidef_conjStarAlgAut_diagonal_iff]
    exact hx_nonneg
  · rw [h1_eq, posDef_conjStarAlgAut_diagonal_iff]
    exact ha_pos
  · rw [h2_eq, posDef_conjStarAlgAut_diagonal_iff]
    exact hb_pos
  · rw [hdiff_eq, conjStarAlgAut_diagonal_neg, posSemidef_conjStarAlgAut_diagonal_iff]
    intro m
    exact (hcomp m).2
  · rw [hdiff_eq, hXStar_eq, conjStarAlgAut_diagonal_mul, trace_conjStarAlgAut_diagonal]
    exact Finset.sum_eq_zero fun m _ ↦ (hcomp m).1

private lemma posDef_of_isSymm_of_subproblemOneFeasible {p : ℕ} {k_i k_j : ℝ}
    (hk_i : 0 < k_i) {A B : Matrix (Fin p) (Fin p) ℝ} (hA : A.IsSymm)
    (hfeas : ∃ Y, subproblemOneFeasible k_i k_j A B Y) : A.PosDef := by
  obtain ⟨Y, hY_psd, hAY_pd, _⟩ := hfeas
  have hAherm : A.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hA
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hAherm fun x hx ↦ ?_
  have h1 : 0 < star x ⬝ᵥ (k_i • A - Y) *ᵥ x := hAY_pd.dotProduct_mulVec_pos hx
  have h2 : 0 ≤ star x ⬝ᵥ Y *ᵥ x := hY_psd.dotProduct_mulVec_nonneg x
  have hsum : star x ⬝ᵥ (k_i • A - Y) *ᵥ x + star x ⬝ᵥ Y *ᵥ x =
      k_i * (star x ⬝ᵥ A *ᵥ x) := by
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    ring
  have hpos : 0 < k_i * (star x ⬝ᵥ A *ᵥ x) := by linarith
  exact pos_of_mul_pos_right hpos hk_i.le

/-- Feasibility of `subproblemOneSol` whenever `0 < k_i`, `0 < k_j`, `A` and `B` are symmetric,
and the interior-edge block-coordinate subproblem is feasible. -/
theorem subproblemOneSol_feasible {p : ℕ} {k_i k_j : ℝ} (hk_i : 0 < k_i) (hk_j : 0 < k_j)
    {A B : Matrix (Fin p) (Fin p) ℝ} (hA : A.IsSymm) (hB : B.IsSymm)
    (hfeas : ∃ Y₀, subproblemOneFeasible k_i k_j A B Y₀) :
    subproblemOneFeasible k_i k_j A B (subproblemOneSol k_i k_j A B) := by
  have hApd : A.PosDef := posDef_of_isSymm_of_subproblemOneFeasible hk_i hA hfeas
  set R := CFC.sqrt A
  set C := R⁻¹ * B * R⁻¹
  have hC : C.IsHermitian := isHermitian_inv_cfcSqrt_mul_of_isSymm A hB
  set XStar := ((k_i * k_j) / (k_i + k_j)) • (Matrix.isHermitian_one.sub hC).posSemidefPart
  have hsol : subproblemOneSol k_i k_j A B = R * XStar * R := by
    dsimp only [R, XStar]
    rw [subproblemOneSol_eq_of_isSymm k_i k_j A hB (Matrix.isHermitian_one.sub hC),
      mul_smul_comm, smul_mul_assoc]
  obtain ⟨hX_psd, h1_pd, h2_pd, _, _⟩ := subproblemOne_XStar_specs hk_i hk_j hApd hB hfeas
  rw [hsol, subproblemOne_congruence_feasible hk_i hk_j hApd]
  dsimp only
  rw [inv_cfcSqrt_mul_cfcSqrt_mul hApd XStar]
  exact ⟨hX_psd, h1_pd, h2_pd⟩

private lemma subproblemOne_obj_gap {p : ℕ} {k_i k_j : ℝ} (hk_i : 0 < k_i) (hk_j : 0 < k_j)
    {A B : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosDef) (hAsymm : A.IsSymm) (hB : B.IsSymm)
    (hfeas : ∃ Y₀, subproblemOneFeasible k_i k_j A B Y₀)
    {Y : Matrix (Fin p) (Fin p) ℝ} (hY : subproblemOneFeasible k_i k_j A B Y) :
    let R := CFC.sqrt A
    let X := R⁻¹ * Y * R⁻¹
    let C := R⁻¹ * B * R⁻¹
    have hC : C.IsHermitian := isHermitian_inv_cfcSqrt_mul_of_isSymm A hB
    let XStar := ((k_i * k_j) / (k_i + k_j)) • (Matrix.isHermitian_one.sub hC).posSemidefPart
    subproblemOneObj k_i k_j A B Y ≤ subproblemOneObj k_i k_j A B (subproblemOneSol k_i k_j A B) ∧
      (subproblemOneObj k_i k_j A B (subproblemOneSol k_i k_j A B) ≤
        subproblemOneObj k_i k_j A B Y →
        1 - (1 / k_i) • X = 1 - (1 / k_i) • XStar) := by
  intro R X C hC XStar
  have hYStar_feas : subproblemOneFeasible k_i k_j A B (subproblemOneSol k_i k_j A B) :=
    subproblemOneSol_feasible hk_i hk_j hAsymm hB hfeas
  have hsol : subproblemOneSol k_i k_j A B = R * XStar * R := by
    dsimp only [R, XStar]
    rw [subproblemOneSol_eq_of_isSymm k_i k_j A hB (Matrix.isHermitian_one.sub hC),
      mul_smul_comm, smul_mul_assoc]
  have hXStar_eq : R⁻¹ * subproblemOneSol k_i k_j A B * R⁻¹ = XStar := by
    rw [hsol]
    exact inv_cfcSqrt_mul_cfcSqrt_mul hA XStar
  obtain ⟨hX_psd, h1_pd, h2_pd⟩ := (subproblemOne_congruence_feasible hk_i hk_j hA).mp hY
  obtain ⟨_, h1Star_pd, h2Star_pd, hG_psd, hGX_tr⟩ :=
    subproblemOne_XStar_specs hk_i hk_j hA hB hfeas
  set M₁ := 1 - (1 / k_i) • X
  set M₂ := C + (1 / k_j) • X
  set M₁Star := 1 - (1 / k_i) • XStar
  set M₂Star := C + (1 / k_j) • XStar
  have hM₁_diff : M₁ - M₁Star = -(1 / k_i) • (X - XStar) := by
    dsimp only [M₁, M₁Star]
    module
  have hM₂_diff : M₂ - M₂Star = (1 / k_j) • (X - XStar) := by
    dsimp only [M₂, M₂Star]
    module
  have hlog1 := Matrix.log_det_le_add_trace_mul_sub h1Star_pd h1_pd
  have hlog2 := Matrix.log_det_le_add_trace_mul_sub h2Star_pd h2_pd
  have htr1 : k_i * (M₁Star⁻¹ * (M₁ - M₁Star)).trace = -(M₁Star⁻¹ * (X - XStar)).trace := by
    rw [hM₁_diff]
    simp only [mul_smul_comm, Matrix.trace_smul, smul_eq_mul]
    field_simp
  have htr2 : k_j * (M₂Star⁻¹ * (M₂ - M₂Star)).trace = (M₂Star⁻¹ * (X - XStar)).trace := by
    rw [hM₂_diff]
    simp only [mul_smul_comm, Matrix.trace_smul, smul_eq_mul]
    field_simp
  have hG_nonpos : ((M₂Star⁻¹ - M₁Star⁻¹) * (X - XStar)).trace ≤ 0 := by
    have hsplit : ((M₂Star⁻¹ - M₁Star⁻¹) * (X - XStar)).trace =
        -((-(M₂Star⁻¹ - M₁Star⁻¹)) * X).trace - ((M₂Star⁻¹ - M₁Star⁻¹) * XStar).trace := by
      simp only [sub_mul, mul_sub, neg_mul, Matrix.trace_sub, Matrix.trace_neg]
      ring
    rw [hsplit, hGX_tr, sub_zero, neg_nonpos]
    exact trace_mul_nonneg_of_posSemidef hG_psd hX_psd
  have hobjY := subproblemOne_obj_eq_congruence hk_i hk_j hA hY
  have hobjStar := subproblemOne_obj_eq_congruence hk_i hk_j hA hYStar_feas
  dsimp only at hobjY hobjStar
  rw [hXStar_eq] at hobjStar
  have hle1 : k_i * Real.log M₁.det ≤
      k_i * Real.log M₁Star.det + k_i * (M₁Star⁻¹ * (M₁ - M₁Star)).trace := by
    have h := mul_le_mul_of_nonneg_left hlog1 hk_i.le
    linarith
  have hle2 : k_j * Real.log M₂.det ≤
      k_j * Real.log M₂Star.det + k_j * (M₂Star⁻¹ * (M₂ - M₂Star)).trace := by
    have h := mul_le_mul_of_nonneg_left hlog2 hk_j.le
    linarith
  have hsum_tr : k_i * (M₁Star⁻¹ * (M₁ - M₁Star)).trace +
      k_j * (M₂Star⁻¹ * (M₂ - M₂Star)).trace =
      ((M₂Star⁻¹ - M₁Star⁻¹) * (X - XStar)).trace := by
    rw [htr1, htr2]
    simp only [sub_mul, Matrix.trace_sub]
    ring
  have hmain : k_i * Real.log M₁.det + k_j * Real.log M₂.det ≤
      k_i * Real.log M₁Star.det + k_j * Real.log M₂Star.det +
        ((M₂Star⁻¹ - M₁Star⁻¹) * (X - XStar)).trace := by
    linarith
  refine ⟨by linarith, fun hmax ↦ ?_⟩
  have heq1 : k_i * Real.log M₁.det =
      k_i * Real.log M₁Star.det + k_i * (M₁Star⁻¹ * (M₁ - M₁Star)).trace := by
    linarith
  have hlog1_eq : Real.log M₁.det = Real.log M₁Star.det + (M₁Star⁻¹ * (M₁ - M₁Star)).trace :=
    mul_left_cancel₀ hk_i.ne' (by linarith)
  exact ((Matrix.log_det_eq_add_trace_mul_sub_iff h1Star_pd h1_pd).mp hlog1_eq).symm

/-- Global optimality of `subproblemOneSol` for the interior-edge block-coordinate subproblem
over all feasible matrices `{Y | subproblemOneFeasible k_i k_j A B Y}`. -/
theorem subproblemOneSol_isMaxOn {p : ℕ} {k_i k_j : ℝ} (hk_i : 0 < k_i) (hk_j : 0 < k_j)
    {A B : Matrix (Fin p) (Fin p) ℝ} (hA : A.IsSymm) (hB : B.IsSymm)
    (hfeas : ∃ Y₀, subproblemOneFeasible k_i k_j A B Y₀) :
    IsMaxOn (subproblemOneObj k_i k_j A B) {Y | subproblemOneFeasible k_i k_j A B Y}
      (subproblemOneSol k_i k_j A B) := by
  intro Y hY
  have hApd : A.PosDef := posDef_of_isSymm_of_subproblemOneFeasible hk_i hA hfeas
  exact (subproblemOne_obj_gap hk_i hk_j hApd hA hB hfeas hY).1

/-- Uniqueness of the maximizer for the interior-edge block-coordinate subproblem: any feasible
`Y` achieving at least the objective value of `subproblemOneSol` equals
`subproblemOneSol k_i k_j A B`. -/
theorem eq_subproblemOneSol_of_isMaxOn {p : ℕ} {k_i k_j : ℝ} (hk_i : 0 < k_i)
    (hk_j : 0 < k_j) {A B : Matrix (Fin p) (Fin p) ℝ} (hA : A.IsSymm) (hB : B.IsSymm)
    (hfeas : ∃ Y₀, subproblemOneFeasible k_i k_j A B Y₀)
    {Y : Matrix (Fin p) (Fin p) ℝ} (hY : subproblemOneFeasible k_i k_j A B Y)
    (hmax : subproblemOneObj k_i k_j A B (subproblemOneSol k_i k_j A B) ≤
      subproblemOneObj k_i k_j A B Y) :
    Y = subproblemOneSol k_i k_j A B := by
  have hApd : A.PosDef := posDef_of_isSymm_of_subproblemOneFeasible hk_i hA hfeas
  set R := CFC.sqrt A
  set C := R⁻¹ * B * R⁻¹
  have hC : C.IsHermitian := isHermitian_inv_cfcSqrt_mul_of_isSymm A hB
  set X := R⁻¹ * Y * R⁻¹
  set XStar := ((k_i * k_j) / (k_i + k_j)) • (Matrix.isHermitian_one.sub hC).posSemidefPart
  have hM₁_eq := (subproblemOne_obj_gap hk_i hk_j hApd hA hB hfeas hY).2 hmax
  have hsmul_eq : (1 / k_i) • X = (1 / k_i) • XStar := by
    have h1 := congrArg (fun M ↦ 1 - M) hM₁_eq
    simpa only [sub_sub_cancel] using h1
  have hX_eq : X = XStar := by
    have h1 := congrArg (fun M ↦ k_i • M) hsmul_eq
    simpa only [smul_smul, mul_one_div_cancel hk_i.ne', one_smul] using h1
  have hsol : subproblemOneSol k_i k_j A B = R * XStar * R := by
    dsimp only [R, XStar]
    rw [subproblemOneSol_eq_of_isSymm k_i k_j A hB (Matrix.isHermitian_one.sub hC),
      mul_smul_comm, smul_mul_assoc]
  calc Y = R * X * R := (cfcSqrt_mul_inv_mul_cfcSqrt hApd Y).symm
    _ = R * XStar * R := by rw [hX_eq]
    _ = subproblemOneSol k_i k_j A B := hsol.symm

/-- Complementary-slackness and Loewner-order KKT optimality conditions for `subproblemOneSol`:
setting `YStar = subproblemOneSol k_i k_j A B`, `Q_i = A - (1 / k_i) • YStar`, and
`Q_j = B + (1 / k_j) • YStar`, both `Q_i` and `Q_j` are positive definite, `Q_i ≤ Q_j`,
`(Q_i⁻¹ - Q_j⁻¹).PosSemidef`, and `(YStar * (Q_i⁻¹ - Q_j⁻¹)).trace = 0`. -/
theorem subproblemOneSol_kkt {p : ℕ} {k_i k_j : ℝ} (hk_i : 0 < k_i) (hk_j : 0 < k_j)
    {A B : Matrix (Fin p) (Fin p) ℝ} (hA : A.IsSymm) (hB : B.IsSymm)
    (hfeas : ∃ Y₀, subproblemOneFeasible k_i k_j A B Y₀) :
    let YStar := subproblemOneSol k_i k_j A B
    let Q_i := A - (1 / k_i) • YStar
    let Q_j := B + (1 / k_j) • YStar
    Q_i.PosDef ∧ Q_j.PosDef ∧ Q_i ≤ Q_j ∧ (Q_i⁻¹ - Q_j⁻¹).PosSemidef ∧
      (YStar * (Q_i⁻¹ - Q_j⁻¹)).trace = 0 := by
  intro YStar Q_i Q_j
  have hApd : A.PosDef := posDef_of_isSymm_of_subproblemOneFeasible hk_i hA hfeas
  have hYStar_feas := subproblemOneSol_feasible hk_i hk_j hA hB hfeas
  obtain ⟨_, hQi_pd, hQj_pd⟩ :=
    (subproblemOneFeasible_iff_scaled hk_i hk_j A B YStar).mp hYStar_feas
  set R := CFC.sqrt A
  set C := R⁻¹ * B * R⁻¹
  have hC : C.IsHermitian := isHermitian_inv_cfcSqrt_mul_of_isSymm A hB
  set XStar := ((k_i * k_j) / (k_i + k_j)) • (Matrix.isHermitian_one.sub hC).posSemidefPart
  have hsol : YStar = R * XStar * R := by
    dsimp only [YStar, R, XStar]
    rw [subproblemOneSol_eq_of_isSymm k_i k_j A hB (Matrix.isHermitian_one.sub hC),
      mul_smul_comm, smul_mul_assoc]
  obtain ⟨_, h1_pd, h2_pd, hG_psd, htr0⟩ := subproblemOne_XStar_specs hk_i hk_j hApd hB hfeas
  set M₁ := 1 - (1 / k_i) • XStar
  set M₂ := C + (1 / k_j) • XStar
  have hQi_eq : Q_i = R * M₁ * R := by
    calc Q_i = R * 1 * R - (1 / k_i) • (R * XStar * R) := by
          change A - (1 / k_i) • YStar = _
          rw [mul_one, CFC.sqrt_mul_sqrt_self A hApd.posSemidef.nonneg, hsol]
      _ = R * M₁ * R := by
          dsimp only [M₁]
          conv_rhs => rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
  have hQj_eq : Q_j = R * M₂ * R := by
    calc Q_j = R * C * R + (1 / k_j) • (R * XStar * R) := by
          change B + (1 / k_j) • YStar = _
          rw [cfcSqrt_mul_inv_mul_cfcSqrt hApd B, hsol]
      _ = R * M₂ * R := by
          dsimp only [M₂]
          conv_rhs => rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  have hQi_inv : Q_i⁻¹ = R⁻¹ * M₁⁻¹ * R⁻¹ := by
    rw [hQi_eq]
    exact inv_cfcSqrt_mul_mul_cfcSqrt hApd h1_pd
  have hQj_inv : Q_j⁻¹ = R⁻¹ * M₂⁻¹ * R⁻¹ := by
    rw [hQj_eq]
    exact inv_cfcSqrt_mul_mul_cfcSqrt hApd h2_pd
  have hdiff_inv : Q_i⁻¹ - Q_j⁻¹ = R⁻¹ * (-(M₂⁻¹ - M₁⁻¹)) * R⁻¹ := by
    rw [hQi_inv, hQj_inv, neg_sub]
    simp only [mul_sub, sub_mul]
  have hR_unit : IsUnit R⁻¹ := isUnit_inv_cfcSqrt hApd
  have hR_star : star R⁻¹ = R⁻¹ := (isHermitian_inv_cfcSqrt A).eq
  have hdiff_psd : (Q_i⁻¹ - Q_j⁻¹).PosSemidef := by
    rw [hdiff_inv]
    have h := (Matrix.IsUnit.posSemidef_star_right_conjugate_iff hR_unit
      (x := -(M₂⁻¹ - M₁⁻¹))).mpr hG_psd
    rwa [hR_star] at h
  have hQi_le_Qj : Q_i ≤ Q_j := by
    have hinv_le : Q_j⁻¹ ≤ Q_i⁻¹ := Matrix.le_iff.mpr hdiff_psd
    have hQj_inv_pd : Q_j⁻¹.PosDef := hQj_pd.inv
    have hle := Matrix.PosDef.inv_le_inv hQj_inv_pd hinv_le
    let _ : Invertible Q_i := hQi_pd.isUnit.invertible
    let _ : Invertible Q_j := hQj_pd.isUnit.invertible
    rwa [Matrix.inv_inv_of_invertible, Matrix.inv_inv_of_invertible] at hle
  have htr : (YStar * (Q_i⁻¹ - Q_j⁻¹)).trace = 0 := by
    have hRu : IsUnit R.det := (posDef_cfcSqrt hApd).det_pos.ne'.isUnit
    have hmul_eq : YStar * (Q_i⁻¹ - Q_j⁻¹) = R * (-(XStar * (M₂⁻¹ - M₁⁻¹))) * R⁻¹ := by
      rw [hsol, hdiff_inv]
      calc (R * XStar * R) * (R⁻¹ * (-(M₂⁻¹ - M₁⁻¹)) * R⁻¹)
          = R * (XStar * ((R * R⁻¹) * (-(M₂⁻¹ - M₁⁻¹)))) * R⁻¹ := by simp only [mul_assoc]
        _ = R * (-(XStar * (M₂⁻¹ - M₁⁻¹))) * R⁻¹ := by
            rw [Matrix.mul_nonsing_inv _ hRu, one_mul, mul_neg]
    rw [hmul_eq, Matrix.trace_mul_cycle, Matrix.nonsing_inv_mul _ hRu, one_mul,
      Matrix.trace_neg, Matrix.trace_mul_comm, htr0, neg_zero]
  exact ⟨hQi_pd, hQj_pd, hQi_le_Qj, hdiff_psd, htr⟩

end SubproblemOne

end

end Papers.arxiv_2306_04084
