module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Kogelbauer, Ilya Karlin, "Spectral
   Analysis and Hydrodynamic Manifolds for the Linearized Shakhov Model", arXiv:2305.06612 (v1),
   https://arxiv.org/abs/2305.06612. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.PlasmaDispersion
public import Papers.arxiv_2305_06612.MatrixN

import Mathlib.Analysis.Analytic.Composition

/-!
# Algebraic Block Factorization, Analytic Spectral Sheets, and Plasma Dispersion Errata

This module establishes the algebraic block-diagonalization and determinant factorization of
$\mathbf{D}_r \mathbf{N}(\zeta) - (\mathrm{i}\kappa)\mathrm{Id}$ into the squared shear factor
$\Sigma_{\mathrm{shear}}(\zeta)^2$ and the diffusive-acoustic factor
$\Sigma_{\mathrm{diff,ac}}(\zeta)$, proves entire analyticity of the upper and lower sheet
extensions, and provides the counterexample witnessing the printed typo in the third derivative of
$Z(\zeta)$ under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2305_06612.sigmaPoly0` through `Papers.arxiv_2305_06612.sigmaPoly5`,
  `Papers.arxiv_2305_06612.shearBlockOf`, `Papers.arxiv_2305_06612.diffAcBlockOf`,
  `Papers.arxiv_2305_06612.det_shearBlockOf`, `Papers.arxiv_2305_06612.det_diffAcBlockOf`,
  `Papers.arxiv_2305_06612.det_diagDrC_mul_matrixNOf_sub_smul_one`:
  explicit coefficient polynomials and pure algebraic block-diagonal determinant factorization.
- `Papers.arxiv_2305_06612.sigmaShearOf`, `Papers.arxiv_2305_06612.sigmaDiffAcOf`,
  `Papers.arxiv_2305_06612.sigmaShear`, `Papers.arxiv_2305_06612.sigmaShearPos`,
  `Papers.arxiv_2305_06612.sigmaShearNeg`, `Papers.arxiv_2305_06612.sigmaDiffAc`,
  `Papers.arxiv_2305_06612.sigmaDiffAcPos`, `Papers.arxiv_2305_06612.sigmaDiffAcNeg`,
  `Papers.arxiv_2305_06612.spectralZeta`, `Papers.arxiv_2305_06612.spectralFunctionPos`,
  `Papers.arxiv_2305_06612.spectralFunctionNeg`,
  `Papers.arxiv_2305_06612.det_diagDr_mul_greenIntegralMatrix_sub_one_eq_factorization`:
  normalized spectral factors, sheet-specific entire extensions, and spectral determinant
  factorization.
- `Papers.arxiv_2305_06612.thirdDeriv_plasmaDispersion_paper_typo_counterexample`:
  witness refuting the printed coefficient of $Z(\zeta)$ in the third derivative of $Z$.

## Source correspondence

Formalizes the polynomial coefficient formulas, block factorization, analytic continuations, and
third-derivative check in Subsection 4.2 of Florian Kogelbauer and Ilya
Karlin, *Spectral Analysis and Hydrodynamic Manifolds for the Linearized Shakhov Model*,
`arXiv:2305.06612v1`.

## Formalization Notes

- In `\label{diffI0}` of `arXiv:2305.06612v1`, the third derivative of the plasma dispersion
  function is printed with $(3\zeta - \zeta^2)Z(\zeta)$ in place of $(3\zeta - \zeta^3)Z(\zeta)$;
  this is refuted at $\zeta = 2$ by `thirdDeriv_plasmaDispersion_paper_typo_counterexample`.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_06612

open Complex Filter MeasureTheory Real WithLp
open scoped Matrix Topology

private lemma sqrt_six_mul_sqrt_ten : Real.sqrt 6 * Real.sqrt 10 = 2 * Real.sqrt 15 := by
  rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6),
    show (6 : ℝ) * 10 = 2 ^ 2 * 15 by norm_num,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 ^ 2), Real.sqrt_sq zero_le_two]

/-! ### 2. Coefficient Polynomials and Algebraic Block Factorization -/

/-- Coefficient polynomial $\Sigma_0(\zeta)$ of the shear spectral factor. -/
def sigmaPoly0 (κ r ζ : ℂ) : ℂ :=
  10 * κ ^ 2 + ζ * r * (Complex.I * ζ ^ 2 * κ + ζ - Complex.I * κ)

/-- Defining formula for `sigmaPoly0`. -/
theorem sigmaPoly0_def (κ r ζ : ℂ) :
    sigmaPoly0 κ r ζ = 10 * κ ^ 2 + ζ * r * (Complex.I * ζ ^ 2 * κ + ζ - Complex.I * κ) := by
  unfold sigmaPoly0; rfl

/-- Coefficient polynomial $\Sigma_1(\zeta)$ of the shear spectral factor. -/
def sigmaPoly1 (κ r ζ : ℂ) : ℂ :=
  10 * Complex.I * κ +
    r * (Complex.I * ζ ^ 4 * κ + ζ ^ 3 - 2 * Complex.I * ζ ^ 2 * κ - ζ + 9 * Complex.I * κ)

/-- Defining formula for `sigmaPoly1`. -/
theorem sigmaPoly1_def (κ r ζ : ℂ) :
    sigmaPoly1 κ r ζ =
      10 * Complex.I * κ +
        r * (Complex.I * ζ ^ 4 * κ + ζ ^ 3 - 2 * Complex.I * ζ ^ 2 * κ - ζ +
          9 * Complex.I * κ) := by
  unfold sigmaPoly1; rfl

/-- Coefficient polynomial $\Sigma_2(\zeta) = -8r$ of the shear spectral factor. -/
def sigmaPoly2 (_κ r _ζ : ℂ) : ℂ :=
  -8 * r

/-- Defining formula for `sigmaPoly2`. -/
theorem sigmaPoly2_def (κ r ζ : ℂ) : sigmaPoly2 κ r ζ = -8 * r := by
  unfold sigmaPoly2; rfl

/-- Coefficient polynomial $\Sigma_3(\zeta)$ of the diffusive-acoustic spectral factor. -/
def sigmaPoly3 (κ r ζ : ℂ) : ℂ :=
  5 * κ *
      (Complex.I * ζ ^ 3 * κ ^ 2 + 2 * ζ ^ 2 * κ + Complex.I * ζ * (5 * κ ^ 2 - 1) +
        6 * (κ ^ 3 + κ)) +
    r *
      (3 * Complex.I * ζ ^ 5 * κ ^ 3 + 9 * ζ ^ 4 * κ ^ 2 -
        3 * Complex.I * ζ ^ 3 * κ * (5 * κ ^ 2 + 3) - ζ ^ 2 * (43 * κ ^ 2 + 3) +
        2 * Complex.I * ζ * κ * (15 * κ ^ 2 + 23) + 6 * (5 * κ ^ 2 + 3))

/-- Defining formula for `sigmaPoly3`. -/
theorem sigmaPoly3_def (κ r ζ : ℂ) :
    sigmaPoly3 κ r ζ =
      5 * κ *
          (Complex.I * ζ ^ 3 * κ ^ 2 + 2 * ζ ^ 2 * κ + Complex.I * ζ * (5 * κ ^ 2 - 1) +
            6 * (κ ^ 3 + κ)) +
        r *
          (3 * Complex.I * ζ ^ 5 * κ ^ 3 + 9 * ζ ^ 4 * κ ^ 2 -
            3 * Complex.I * ζ ^ 3 * κ * (5 * κ ^ 2 + 3) - ζ ^ 2 * (43 * κ ^ 2 + 3) +
            2 * Complex.I * ζ * κ * (15 * κ ^ 2 + 23) + 6 * (5 * κ ^ 2 + 3)) := by
  unfold sigmaPoly3; rfl

/-- Coefficient polynomial $\Sigma_4(\zeta)$ of the diffusive-acoustic spectral factor. -/
def sigmaPoly4 (κ r ζ : ℂ) : ℂ :=
  Complex.I *
    (5 * κ * (ζ ^ 4 * κ ^ 2 - 2 * Complex.I * ζ ^ 3 * κ + ζ ^ 2 * (4 * κ ^ 2 - 1) +
        11 * κ ^ 2 + 5) +
      r * (3 * ζ ^ 6 * κ ^ 3 - 9 * Complex.I * ζ ^ 5 * κ ^ 2 -
        9 * ζ ^ 4 * (2 * κ ^ 3 + κ) + Complex.I * ζ ^ 3 * (64 * κ ^ 2 + 3) +
        ζ ^ 2 * κ * (39 * κ ^ 2 + 79) - Complex.I * ζ * (23 * κ ^ 2 + 33) + 16 * κ))

/-- Defining formula for `sigmaPoly4`. -/
theorem sigmaPoly4_def (κ r ζ : ℂ) :
    sigmaPoly4 κ r ζ =
      Complex.I *
        (5 * κ * (ζ ^ 4 * κ ^ 2 - 2 * Complex.I * ζ ^ 3 * κ + ζ ^ 2 * (4 * κ ^ 2 - 1) +
            11 * κ ^ 2 + 5) +
          r * (3 * ζ ^ 6 * κ ^ 3 - 9 * Complex.I * ζ ^ 5 * κ ^ 2 -
            9 * ζ ^ 4 * (2 * κ ^ 3 + κ) + Complex.I * ζ ^ 3 * (64 * κ ^ 2 + 3) +
            ζ ^ 2 * κ * (39 * κ ^ 2 + 79) - Complex.I * ζ * (23 * κ ^ 2 + 33) + 16 * κ)) := by
  unfold sigmaPoly4; rfl

/-- Coefficient polynomial $\Sigma_5(\zeta)$ of the diffusive-acoustic spectral factor. -/
def sigmaPoly5 (κ r ζ : ℂ) : ℂ :=
  -4 *
    (5 * κ * (ζ ^ 2 * κ - Complex.I * ζ + κ) +
      ζ * r * (3 * ζ ^ 3 * κ ^ 2 - 6 * Complex.I * ζ ^ 2 * κ + 5 * ζ * κ ^ 2 - 3 * ζ -
        5 * Complex.I * κ))

/-- Defining formula for `sigmaPoly5`. -/
theorem sigmaPoly5_def (κ r ζ : ℂ) :
    sigmaPoly5 κ r ζ =
      -4 *
        (5 * κ * (ζ ^ 2 * κ - Complex.I * ζ + κ) +
          ζ * r * (3 * ζ ^ 3 * κ ^ 2 - 6 * Complex.I * ζ ^ 2 * κ + 5 * ζ * κ ^ 2 - 3 * ζ -
            5 * Complex.I * κ)) := by
  unfold sigmaPoly5; rfl

/-- The $2 \times 2$ shear subblock of $\mathbf{D}_r \mathbf{N}(\zeta) - (\mathrm{i}\kappa)
\mathrm{Id}$ on indices `(1, 5)` (identical to the block on indices `(2, 6)`). -/
def shearBlockOf (κ r Zval ζ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (diagDrC r * matrixNOf Zval ζ - (Complex.I * κ) • 1).submatrix ![1, 5] ![1, 5]

/-- Defining formula for `shearBlockOf`. -/
theorem shearBlockOf_def (κ r Zval ζ : ℂ) :
    shearBlockOf κ r Zval ζ =
      (diagDrC r * matrixNOf Zval ζ - (Complex.I * κ) • 1).submatrix ![1, 5] ![1, 5] := by
  unfold shearBlockOf; rfl

/-- The $4 \times 4$ diffusive-acoustic subblock of $\mathbf{D}_r \mathbf{N}(\zeta) -
(\mathrm{i}\kappa)\mathrm{Id}$ on indices `(0, 3, 4, 7)`. -/
def diffAcBlockOf (κ r Zval ζ : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (diagDrC r * matrixNOf Zval ζ - (Complex.I * κ) • 1).submatrix ![0, 3, 4, 7] ![0, 3, 4, 7]

/-- Defining formula for `diffAcBlockOf`. -/
theorem diffAcBlockOf_def (κ r Zval ζ : ℂ) :
    diffAcBlockOf κ r Zval ζ =
      (diagDrC r * matrixNOf Zval ζ - (Complex.I * κ) • 1).submatrix
        ![0, 3, 4, 7] ![0, 3, 4, 7] := by
  unfold diffAcBlockOf; rfl

/-- Exact determinant of the $2 \times 2$ shear block:
$\det(\mathrm{shearBlockOf}(\kappa, r, Z, \zeta)) =
-\frac{1}{10}(\Sigma_0 + \Sigma_1 Z + \Sigma_2 Z^2)$. -/
theorem det_shearBlockOf (κ r Zval ζ : ℂ) :
    (shearBlockOf κ r Zval ζ).det =
      -(1 / 10 : ℂ) *
        (sigmaPoly0 κ r ζ + sigmaPoly1 κ r ζ * Zval + sigmaPoly2 κ r ζ * Zval ^ 2) := by
  have hs10 : (Real.sqrt 10 : ℂ) * (Real.sqrt 10 : ℂ) = 10 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hs10_ne : (Real.sqrt 10 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  rw [shearBlockOf_def, Matrix.det_fin_two, sigmaPoly0_def, sigmaPoly1_def, sigmaPoly2_def]
  simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, Fin.sum_univ_eight, diagDrC_def, matrixNOf_def,
    Matrix.diagonal_apply, Matrix.of_apply, Fin.isValue, Fin.val_one, Fin.reduceEq, ↓reduceIte,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val]
  norm_num
  field_simp [hs10_ne]
  rw [show (Real.sqrt 10 : ℂ) ^ 2 = 10 by rw [sq, hs10]]
  ring_nf
  simp only [Complex.I_sq]
  ring

private def diffAcB (κ r Zval ζ : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of
    ![![Zval - Complex.I * κ, ζ * Zval + 1, ζ + (ζ ^ 2 - 1) * Zval,
        (ζ ^ 2 - 2) + ζ * (ζ ^ 2 - 3) * Zval],
      ![ζ * Zval + 1, ζ + ζ ^ 2 * Zval - Complex.I * κ, ζ ^ 2 + (ζ ^ 2 - 1) * ζ * Zval,
        (ζ ^ 2 - 2) * ζ + (ζ ^ 2 - 3) * ζ ^ 2 * Zval],
      ![ζ + (ζ ^ 2 - 1) * Zval, ζ ^ 2 + (ζ ^ 2 - 1) * ζ * Zval,
        ζ * (ζ ^ 2 - 1) + (ζ ^ 4 - 2 * ζ ^ 2 + 5) * Zval - 6 * Complex.I * κ,
        (ζ ^ 4 - 3 * ζ ^ 2 + 6) + ζ * (ζ ^ 4 - 4 * ζ ^ 2 + 7) * Zval],
      ![r * ((ζ ^ 2 - 2) + ζ * (ζ ^ 2 - 3) * Zval),
        r * ((ζ ^ 2 - 2) * ζ + (ζ ^ 2 - 3) * ζ ^ 2 * Zval),
        r * ((ζ ^ 4 - 3 * ζ ^ 2 + 6) + ζ * (ζ ^ 4 - 4 * ζ ^ 2 + 7) * Zval),
        r * ((ζ ^ 4 - 5 * ζ ^ 2 + 10) * ζ + (ζ ^ 4 - 6 * ζ ^ 2 + 13) * ζ ^ 2 * Zval) -
          10 * Complex.I * κ]]

private def diffAcL (r ζ : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of
    ![![1, 0, 0, 0], ![-ζ, 1, 0, 0], ![-(ζ ^ 2 - 1), 0, 1, 0],
      ![-r * (ζ ^ 3 - 3 * ζ), 0, 0, 1]]

private def diffAcR (ζ : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, -ζ], ![0, 0, 0, 1]]

private def diffAcLB (κ r Zval ζ : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of
    ![![Zval - Complex.I * κ, ζ * Zval + 1, ζ + (ζ ^ 2 - 1) * Zval,
        (ζ ^ 2 - 2) + ζ * (ζ ^ 2 - 3) * Zval],
      ![1 + Complex.I * κ * ζ, -Complex.I * κ, 0, 0],
      ![ζ + Complex.I * κ * (ζ ^ 2 - 1), 1, 4 * Zval - 6 * Complex.I * κ, 4 + 4 * ζ * Zval],
      ![r * (ζ ^ 2 - 2 + Complex.I * κ * (ζ ^ 3 - 3 * ζ)), r * ζ, r * (6 + 4 * ζ * Zval),
        r * (4 * ζ + 4 * ζ ^ 2 * Zval) - 10 * Complex.I * κ]]

private def diffAcN (κ r Zval ζ : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of
    ![![Zval - Complex.I * κ, ζ * Zval + 1, ζ + (ζ ^ 2 - 1) * Zval, -2 - 2 * ζ * Zval],
      ![1 + Complex.I * κ * ζ, -Complex.I * κ, 0, 0],
      ![ζ + Complex.I * κ * (ζ ^ 2 - 1), 1, 4 * Zval - 6 * Complex.I * κ,
        4 + 6 * Complex.I * κ * ζ],
      ![r * (ζ ^ 2 - 2 + Complex.I * κ * (ζ ^ 3 - 3 * ζ)), r * ζ, r * (6 + 4 * ζ * Zval),
        -2 * r * ζ - 10 * Complex.I * κ]]

private lemma diffAcL_mul_diffAcB (κ r Zval ζ : ℂ) :
    diffAcL r ζ * diffAcB κ r Zval ζ = diffAcLB κ r Zval ζ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    · rw [Matrix.mul_apply, Fin.sum_univ_four]
      simp only [diffAcL, diffAcB, diffAcLB, Matrix.of_apply,
        Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring

private lemma diffAcLB_mul_diffAcR (κ r Zval ζ : ℂ) :
    diffAcLB κ r Zval ζ * diffAcR ζ = diffAcN κ r Zval ζ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    · rw [Matrix.mul_apply, Fin.sum_univ_four]
      simp only [diffAcLB, diffAcR, diffAcN, Matrix.of_apply,
        Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring

/-- Exact determinant of the $4 \times 4$ diffusive-acoustic block:
$\det(\mathrm{diffAcBlockOf}(\kappa, r, Z, \zeta)) =
\frac{1}{30}(\Sigma_3 + \Sigma_4 Z + \Sigma_5 Z^2)$. -/
theorem det_diffAcBlockOf (κ r Zval ζ : ℂ) :
    (diffAcBlockOf κ r Zval ζ).det =
      (1 / 30 : ℂ) *
        (sigmaPoly3 κ r ζ + sigmaPoly4 κ r ζ * Zval + sigmaPoly5 κ r ζ * Zval ^ 2) := by
  have hs6_ne : (Real.sqrt 6 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hs10_ne : (Real.sqrt 10 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hs6_sq : (Real.sqrt 6 : ℂ) * (Real.sqrt 6 : ℂ) = 6 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hs10_sq : (Real.sqrt 10 : ℂ) * (Real.sqrt 10 : ℂ) = 10 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hs610 : (Real.sqrt 6 : ℂ) * (Real.sqrt 10 : ℂ) = 2 * (Real.sqrt 15 : ℂ) := by
    rw [← Complex.ofReal_mul, sqrt_six_mul_sqrt_ten]; push_cast; rfl
  have hs15_eq : (Real.sqrt 15 : ℂ) = (Real.sqrt 6 : ℂ) * (Real.sqrt 10 : ℂ) / 2 := by
    rw [hs610]; ring
  let D : Matrix (Fin 4) (Fin 4) ℂ :=
    Matrix.diagonal ![1, 1, (Real.sqrt 6 : ℂ), (Real.sqrt 10 : ℂ)]
  have hDBD : D * diffAcBlockOf κ r Zval ζ * D = diffAcB κ r Zval ζ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [D, diffAcB, diffAcBlockOf_def,
        Matrix.submatrix_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, Fin.sum_univ_eight, diagDrC_def, matrixNOf_def,
        Matrix.diagonal_apply, Matrix.of_apply, Fin.isValue, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val]
    all_goals norm_num
    all_goals try rw [hs15_eq]
    all_goals field_simp [hs6_ne, hs10_ne]
    · rw [show (Real.sqrt 6 : ℂ) ^ 2 = 6 by rw [sq, hs6_sq]]
    · rw [show (Real.sqrt 10 : ℂ) ^ 2 = 10 by rw [sq, hs10_sq]]
  have hdetD : D.det * D.det = 60 := by
    simp only [D, Matrix.det_diagonal, Fin.prod_univ_four, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, one_mul]
    calc ((Real.sqrt 6 : ℂ) * (Real.sqrt 10 : ℂ)) * ((Real.sqrt 6 : ℂ) * (Real.sqrt 10 : ℂ))
        = ((Real.sqrt 6 : ℂ) * (Real.sqrt 6 : ℂ)) *
            ((Real.sqrt 10 : ℂ) * (Real.sqrt 10 : ℂ)) := by ring
      _ = 60 := by rw [hs6_sq, hs10_sq]; norm_num
  have hdetB : (diffAcB κ r Zval ζ).det =
      2 * (sigmaPoly3 κ r ζ + sigmaPoly4 κ r ζ * Zval + sigmaPoly5 κ r ζ * Zval ^ 2) := by
    have hLBR : diffAcL r ζ * diffAcB κ r Zval ζ * diffAcR ζ = diffAcN κ r Zval ζ := by
      rw [diffAcL_mul_diffAcB, diffAcLB_mul_diffAcR]
    have hdetL : (diffAcL r ζ).det = 1 := by
      have hlt : (diffAcL r ζ).IsLowerTriangular := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | rfl
      rw [Matrix.det_of_isLowerTriangular (diffAcL r ζ) hlt, Fin.prod_univ_four]
      have h0 : diffAcL r ζ 0 0 = 1 := rfl
      have h1 : diffAcL r ζ 1 1 = 1 := rfl
      have h2 : diffAcL r ζ 2 2 = 1 := rfl
      have h3 : diffAcL r ζ 3 3 = 1 := rfl
      rw [h0, h1, h2, h3]
      norm_num
    have hdetR : (diffAcR ζ).det = 1 := by
      have hut : (diffAcR ζ).IsUpperTriangular := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | rfl
      rw [Matrix.det_of_isUpperTriangular hut, Fin.prod_univ_four]
      have h0 : diffAcR ζ 0 0 = 1 := rfl
      have h1 : diffAcR ζ 1 1 = 1 := rfl
      have h2 : diffAcR ζ 2 2 = 1 := rfl
      have h3 : diffAcR ζ 3 3 = 1 := rfl
      rw [h0, h1, h2, h3]
      norm_num
    have hBN : (diffAcB κ r Zval ζ).det = (diffAcN κ r Zval ζ).det := by
      rw [← hLBR, Matrix.det_mul, Matrix.det_mul, hdetL, hdetR, one_mul, mul_one]
    let d0 : Matrix (Fin 3) (Fin 3) ℂ :=
      Matrix.of
        ![![ζ * Zval + 1, ζ + (ζ ^ 2 - 1) * Zval, -2 - 2 * ζ * Zval],
          ![1, 4 * Zval - 6 * Complex.I * κ, 4 + 6 * Complex.I * κ * ζ],
          ![r * ζ, r * (6 + 4 * ζ * Zval), -2 * r * ζ - 10 * Complex.I * κ]]
    let d1 : Matrix (Fin 3) (Fin 3) ℂ :=
      Matrix.of
        ![![Zval - Complex.I * κ, ζ + (ζ ^ 2 - 1) * Zval, -2 - 2 * ζ * Zval],
          ![ζ + Complex.I * κ * (ζ ^ 2 - 1), 4 * Zval - 6 * Complex.I * κ,
            4 + 6 * Complex.I * κ * ζ],
          ![r * (ζ ^ 2 - 2 + Complex.I * κ * (ζ ^ 3 - 3 * ζ)), r * (6 + 4 * ζ * Zval),
            -2 * r * ζ - 10 * Complex.I * κ]]
    have hd0 :
        (diffAcN κ r Zval ζ).submatrix (1 : Fin 4).succAbove (0 : Fin 4).succAbove = d0 := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    have hd1 :
        (diffAcN κ r Zval ζ).submatrix (1 : Fin 4).succAbove (1 : Fin 4).succAbove = d1 := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    have hdetN : (diffAcN κ r Zval ζ).det =
        -(1 + Complex.I * κ * ζ) * d0.det - (Complex.I * κ) * d1.det := by
      rw [Matrix.det_succ_row (diffAcN κ r Zval ζ) (1 : Fin 4), Fin.sum_univ_four]
      have hN10 : diffAcN κ r Zval ζ 1 0 = 1 + Complex.I * κ * ζ := rfl
      have hN11 : diffAcN κ r Zval ζ 1 1 = -Complex.I * κ := rfl
      have hN12 : diffAcN κ r Zval ζ 1 2 = 0 := rfl
      have hN13 : diffAcN κ r Zval ζ 1 3 = 0 := rfl
      rw [hd0, hd1]
      change (-1) ^ (1 + 0) * diffAcN κ r Zval ζ 1 0 * d0.det +
          (-1) ^ (1 + 1) * diffAcN κ r Zval ζ 1 1 * d1.det +
          (-1) ^ (1 + 2) * diffAcN κ r Zval ζ 1 2 *
            ((diffAcN κ r Zval ζ).submatrix _ _).det +
          (-1) ^ (1 + 3) * diffAcN κ r Zval ζ 1 3 *
            ((diffAcN κ r Zval ζ).submatrix _ _).det = _
      rw [hN10, hN11, hN12, hN13]
      ring
    have hI3 : Complex.I ^ 3 = -Complex.I := by
      calc Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
        _ = -Complex.I := by rw [Complex.I_sq]; ring
    have hI4 : Complex.I ^ 4 = 1 := by
      calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
        _ = 1 := by rw [Complex.I_sq]; norm_num
    rw [hBN, hdetN, Matrix.det_fin_three d0, Matrix.det_fin_three d1,
      sigmaPoly3_def, sigmaPoly4_def, sigmaPoly5_def]
    simp only [d0, d1, Matrix.of_apply, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring_nf
    simp only [Complex.I_sq, hI3, hI4]
    ring
  have hmul : 60 * (diffAcBlockOf κ r Zval ζ).det = (diffAcB κ r Zval ζ).det := by
    calc 60 * (diffAcBlockOf κ r Zval ζ).det
        = D.det * (diffAcBlockOf κ r Zval ζ).det * D.det := by
          rw [mul_comm (D.det * _), ← mul_assoc, hdetD]
      _ = (D * diffAcBlockOf κ r Zval ζ * D).det := by rw [Matrix.det_mul, Matrix.det_mul]
      _ = (diffAcB κ r Zval ζ).det := by rw [hDBD]
  rw [hdetB] at hmul
  linear_combination hmul / 60

private def blockPerm : (Fin 2 ⊕ Fin 2) ⊕ Fin 4 ≃ Fin 8 where
  toFun
    | Sum.inl (Sum.inl 0) => 1
    | Sum.inl (Sum.inl 1) => 5
    | Sum.inl (Sum.inr 0) => 2
    | Sum.inl (Sum.inr 1) => 6
    | Sum.inr 0 => 0
    | Sum.inr 1 => 3
    | Sum.inr 2 => 4
    | Sum.inr 3 => 7
  invFun
    | 0 => Sum.inr 0
    | 1 => Sum.inl (Sum.inl 0)
    | 2 => Sum.inl (Sum.inr 0)
    | 3 => Sum.inr 1
    | 4 => Sum.inr 2
    | 5 => Sum.inl (Sum.inl 1)
    | 6 => Sum.inl (Sum.inr 1)
    | 7 => Sum.inr 3
  left_inv x := by
    rcases x with (i | i) | i <;> fin_cases i <;> rfl
  right_inv j := by
    fin_cases j <;> rfl

/-- Pure algebraic $8 \times 8$ determinant factorization of
$\mathbf{D}_r \mathbf{N}(Z, \zeta) - (\mathrm{i}\kappa)\mathrm{Id}$ for arbitrary
$\kappa, r, Z, \zeta \in \mathbb{C}$. -/
theorem det_diagDrC_mul_matrixNOf_sub_smul_one (κ r Zval ζ : ℂ) :
    (diagDrC r * matrixNOf Zval ζ - (Complex.I * κ) • 1).det =
      (1 / 3000 : ℂ) *
        (sigmaPoly0 κ r ζ + sigmaPoly1 κ r ζ * Zval + sigmaPoly2 κ r ζ * Zval ^ 2) ^ 2 *
        (sigmaPoly3 κ r ζ + sigmaPoly4 κ r ζ * Zval + sigmaPoly5 κ r ζ * Zval ^ 2) := by
  let A : Matrix (Fin 8) (Fin 8) ℂ := diagDrC r * matrixNOf Zval ζ - (Complex.I * κ) • 1
  have hblock : A.submatrix blockPerm blockPerm =
      Matrix.fromBlocks
        (Matrix.fromBlocks (shearBlockOf κ r Zval ζ) 0 0 (shearBlockOf κ r Zval ζ))
        0 0 (diffAcBlockOf κ r Zval ζ) := by
    ext i j
    rcases i with (i | i) | i <;> rcases j with (j | j) | j <;> fin_cases i <;> fin_cases j <;>
      simp only [A, blockPerm, shearBlockOf_def, diffAcBlockOf_def, Equiv.coe_fn_mk,
        Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
        Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        Fin.sum_univ_eight, diagDrC_def, matrixNOf_def, Matrix.diagonal_apply, Matrix.of_apply,
        Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.reduceFinMk, Fin.reduceEq,
        ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val] <;>
      norm_num
  change A.det = _
  rw [← Matrix.det_submatrix_equiv_self blockPerm A, hblock,
    Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₁₂,
    det_shearBlockOf, det_diffAcBlockOf]
  ring

/-! ### 3. Normalized Spectral Factors, Analytic Sheets, and Errata Witness -/

/-- Normalized shear spectral factor $\Sigma_{\mathrm{shear}}(\kappa, r, Z, \zeta) =
\frac{1}{10\kappa^2}(\Sigma_0 + \Sigma_1 Z + \Sigma_2 Z^2)$. -/
def sigmaShearOf (κ r Zval ζ : ℂ) : ℂ :=
  (1 / (10 * κ ^ 2)) *
    (sigmaPoly0 κ r ζ + sigmaPoly1 κ r ζ * Zval + sigmaPoly2 κ r ζ * Zval ^ 2)

/-- Defining formula for `sigmaShearOf`. -/
theorem sigmaShearOf_def (κ r Zval ζ : ℂ) :
    sigmaShearOf κ r Zval ζ =
      (1 / (10 * κ ^ 2)) *
        (sigmaPoly0 κ r ζ + sigmaPoly1 κ r ζ * Zval + sigmaPoly2 κ r ζ * Zval ^ 2) := by
  unfold sigmaShearOf; rfl

/-- Normalized diffusive-acoustic spectral factor $\Sigma_{\mathrm{diff,ac}}(\kappa, r, Z, \zeta)
= \frac{1}{30\kappa^4}(\Sigma_3 + \Sigma_4 Z + \Sigma_5 Z^2)$. -/
def sigmaDiffAcOf (κ r Zval ζ : ℂ) : ℂ :=
  (1 / (30 * κ ^ 4)) *
    (sigmaPoly3 κ r ζ + sigmaPoly4 κ r ζ * Zval + sigmaPoly5 κ r ζ * Zval ^ 2)

/-- Defining formula for `sigmaDiffAcOf`. -/
theorem sigmaDiffAcOf_def (κ r Zval ζ : ℂ) :
    sigmaDiffAcOf κ r Zval ζ =
      (1 / (30 * κ ^ 4)) *
        (sigmaPoly3 κ r ζ + sigmaPoly4 κ r ζ * Zval + sigmaPoly5 κ r ζ * Zval ^ 2) := by
  unfold sigmaDiffAcOf; rfl

/-- Shear spectral factor $\Sigma_{\mathrm{shear}}(\zeta)$ using `Complex.plasmaDispersion`. -/
def sigmaShear (κ r ζ : ℂ) : ℂ :=
  sigmaShearOf κ r (Complex.plasmaDispersion ζ) ζ

/-- Defining formula for `sigmaShear`. -/
theorem sigmaShear_def (κ r ζ : ℂ) :
    sigmaShear κ r ζ = sigmaShearOf κ r (Complex.plasmaDispersion ζ) ζ := by
  unfold sigmaShear; rfl

/-- Entire upper-sheet shear spectral factor $\Sigma_{\mathrm{shear}}^+(\zeta)$. -/
def sigmaShearPos (κ r ζ : ℂ) : ℂ :=
  sigmaShearOf κ r (Complex.plasmaDispersionPos ζ) ζ

/-- Defining formula for `sigmaShearPos`. -/
theorem sigmaShearPos_def (κ r ζ : ℂ) :
    sigmaShearPos κ r ζ = sigmaShearOf κ r (Complex.plasmaDispersionPos ζ) ζ := by
  unfold sigmaShearPos; rfl

/-- Entire lower-sheet shear spectral factor $\Sigma_{\mathrm{shear}}^-(\zeta)$. -/
def sigmaShearNeg (κ r ζ : ℂ) : ℂ :=
  sigmaShearOf κ r (Complex.plasmaDispersionNeg ζ) ζ

/-- Defining formula for `sigmaShearNeg`. -/
theorem sigmaShearNeg_def (κ r ζ : ℂ) :
    sigmaShearNeg κ r ζ = sigmaShearOf κ r (Complex.plasmaDispersionNeg ζ) ζ := by
  unfold sigmaShearNeg; rfl

/-- Diffusive-acoustic spectral factor $\Sigma_{\mathrm{diff,ac}}(\zeta)$ using
`Complex.plasmaDispersion`. -/
def sigmaDiffAc (κ r ζ : ℂ) : ℂ :=
  sigmaDiffAcOf κ r (Complex.plasmaDispersion ζ) ζ

/-- Defining formula for `sigmaDiffAc`. -/
theorem sigmaDiffAc_def (κ r ζ : ℂ) :
    sigmaDiffAc κ r ζ = sigmaDiffAcOf κ r (Complex.plasmaDispersion ζ) ζ := by
  unfold sigmaDiffAc; rfl

/-- Entire upper-sheet diffusive-acoustic spectral factor $\Sigma_{\mathrm{diff,ac}}^+(\zeta)$. -/
def sigmaDiffAcPos (κ r ζ : ℂ) : ℂ :=
  sigmaDiffAcOf κ r (Complex.plasmaDispersionPos ζ) ζ

/-- Defining formula for `sigmaDiffAcPos`. -/
theorem sigmaDiffAcPos_def (κ r ζ : ℂ) :
    sigmaDiffAcPos κ r ζ = sigmaDiffAcOf κ r (Complex.plasmaDispersionPos ζ) ζ := by
  unfold sigmaDiffAcPos; rfl

/-- Entire lower-sheet diffusive-acoustic spectral factor $\Sigma_{\mathrm{diff,ac}}^-(\zeta)$. -/
def sigmaDiffAcNeg (κ r ζ : ℂ) : ℂ :=
  sigmaDiffAcOf κ r (Complex.plasmaDispersionNeg ζ) ζ

/-- Defining formula for `sigmaDiffAcNeg`. -/
theorem sigmaDiffAcNeg_def (κ r ζ : ℂ) :
    sigmaDiffAcNeg κ r ζ = sigmaDiffAcOf κ r (Complex.plasmaDispersionNeg ζ) ζ := by
  unfold sigmaDiffAcNeg; rfl

/-- Upper-half-plane identification `sigmaShear = sigmaShearPos`. -/
theorem sigmaShear_eq_pos_of_im_pos (κ r : ℂ) {ζ : ℂ} (hζ : 0 < ζ.im) :
    sigmaShear κ r ζ = sigmaShearPos κ r ζ := by
  rw [sigmaShear_def, sigmaShearPos_def, Complex.plasmaDispersion_eq_pos_of_im_pos hζ]

/-- Lower-half-plane identification `sigmaShear = sigmaShearNeg`. -/
theorem sigmaShear_eq_neg_of_im_neg (κ r : ℂ) {ζ : ℂ} (hζ : ζ.im < 0) :
    sigmaShear κ r ζ = sigmaShearNeg κ r ζ := by
  rw [sigmaShear_def, sigmaShearNeg_def, Complex.plasmaDispersion_eq_neg_of_im_neg hζ]

/-- Upper-half-plane identification `sigmaDiffAc = sigmaDiffAcPos`. -/
theorem sigmaDiffAc_eq_pos_of_im_pos (κ r : ℂ) {ζ : ℂ} (hζ : 0 < ζ.im) :
    sigmaDiffAc κ r ζ = sigmaDiffAcPos κ r ζ := by
  rw [sigmaDiffAc_def, sigmaDiffAcPos_def, Complex.plasmaDispersion_eq_pos_of_im_pos hζ]

/-- Lower-half-plane identification `sigmaDiffAc = sigmaDiffAcNeg`. -/
theorem sigmaDiffAc_eq_neg_of_im_neg (κ r : ℂ) {ζ : ℂ} (hζ : ζ.im < 0) :
    sigmaDiffAc κ r ζ = sigmaDiffAcNeg κ r ζ := by
  rw [sigmaDiffAc_def, sigmaDiffAcNeg_def, Complex.plasmaDispersion_eq_neg_of_im_neg hζ]

/-- Spectral coordinate transformation
$\zeta(\lambda) = \mathrm{i}\frac{\tau\lambda + 1}{\tau |\mathbf{k}|}$. -/
def spectralZeta (k : WaveVec) (τ : ℝ) (lam : ℂ) : ℂ :=
  Complex.I * ((τ : ℂ) * lam + 1) / ((τ * waveNumber k : ℝ) : ℂ)

/-- Defining formula for `spectralZeta`. -/
theorem spectralZeta_def (k : WaveVec) (τ : ℝ) (lam : ℂ) :
    spectralZeta k τ lam = Complex.I * ((τ : ℂ) * lam + 1) / ((τ * waveNumber k : ℝ) : ℂ) := by
  unfold spectralZeta; rfl

/-- Equivalence of `spectralZeta` with the quotient $(-\tau\lambda - 1)/(\mathrm{i}\kappa)$. -/
theorem spectralZeta_eq_div_I_mul (k : WaveVec) (τ : ℝ) (lam : ℂ) :
    (-(τ : ℂ) * lam - 1) / (Complex.I * ((τ * waveNumber k : ℝ) : ℂ)) =
      spectralZeta k τ lam := by
  rw [spectralZeta_def]
  by_cases hκ : (τ * waveNumber k : ℝ) = 0
  · simp [hκ]
  · have hκC : ((τ * waveNumber k : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ
    field_simp [Complex.I_ne_zero, hκC]
    ring_nf
    simp only [Complex.I_sq]
    ring

/-- Imaginary part of `spectralZeta k τ lam`:
$\mathrm{Im}\,\zeta(\lambda) = (\tau\,\mathrm{Re}\,\lambda + 1) / (\tau |\mathbf{k}|)$. -/
theorem im_spectralZeta (k : WaveVec) (τ : ℝ) (lam : ℂ) :
    (spectralZeta k τ lam).im = (τ * lam.re + 1) / (τ * waveNumber k) := by
  rw [spectralZeta_def, Complex.div_ofReal_im]
  simp

/-- Entire upper-sheet shear factor in the spectral variable $\lambda$. -/
def sigmaShearLamPos (k : WaveVec) (τ r : ℝ) (lam : ℂ) : ℂ :=
  sigmaShearPos ((τ * waveNumber k : ℝ) : ℂ) (r : ℂ) (spectralZeta k τ lam)

/-- Defining formula for `sigmaShearLamPos`. -/
theorem sigmaShearLamPos_def (k : WaveVec) (τ r : ℝ) (lam : ℂ) :
    sigmaShearLamPos k τ r lam =
      sigmaShearPos ((τ * waveNumber k : ℝ) : ℂ) (r : ℂ) (spectralZeta k τ lam) := by
  unfold sigmaShearLamPos; rfl

/-- Entire lower-sheet shear factor in the spectral variable $\lambda$. -/
def sigmaShearLamNeg (k : WaveVec) (τ r : ℝ) (lam : ℂ) : ℂ :=
  sigmaShearNeg ((τ * waveNumber k : ℝ) : ℂ) (r : ℂ) (spectralZeta k τ lam)

/-- Defining formula for `sigmaShearLamNeg`. -/
theorem sigmaShearLamNeg_def (k : WaveVec) (τ r : ℝ) (lam : ℂ) :
    sigmaShearLamNeg k τ r lam =
      sigmaShearNeg ((τ * waveNumber k : ℝ) : ℂ) (r : ℂ) (spectralZeta k τ lam) := by
  unfold sigmaShearLamNeg; rfl

/-- Entire upper-sheet diffusive-acoustic factor in the spectral variable $\lambda$. -/
def sigmaDiffAcLamPos (k : WaveVec) (τ r : ℝ) (lam : ℂ) : ℂ :=
  sigmaDiffAcPos ((τ * waveNumber k : ℝ) : ℂ) (r : ℂ) (spectralZeta k τ lam)

/-- Defining formula for `sigmaDiffAcLamPos`. -/
theorem sigmaDiffAcLamPos_def (k : WaveVec) (τ r : ℝ) (lam : ℂ) :
    sigmaDiffAcLamPos k τ r lam =
      sigmaDiffAcPos ((τ * waveNumber k : ℝ) : ℂ) (r : ℂ) (spectralZeta k τ lam) := by
  unfold sigmaDiffAcLamPos; rfl

/-- Entire lower-sheet diffusive-acoustic factor in the spectral variable $\lambda$. -/
def sigmaDiffAcLamNeg (k : WaveVec) (τ r : ℝ) (lam : ℂ) : ℂ :=
  sigmaDiffAcNeg ((τ * waveNumber k : ℝ) : ℂ) (r : ℂ) (spectralZeta k τ lam)

/-- Defining formula for `sigmaDiffAcLamNeg`. -/
theorem sigmaDiffAcLamNeg_def (k : WaveVec) (τ r : ℝ) (lam : ℂ) :
    sigmaDiffAcLamNeg k τ r lam =
      sigmaDiffAcNeg ((τ * waveNumber k : ℝ) : ℂ) (r : ℂ) (spectralZeta k τ lam) := by
  unfold sigmaDiffAcLamNeg; rfl

/-- Entire upper-sheet spectral function
$\Sigma_{\mathbf{k},\tau}^+(\lambda) = \Sigma_{\mathrm{shear}}^+(\zeta)^2
\Sigma_{\mathrm{diff,ac}}^+(\zeta)$. -/
def spectralFunctionPos (k : WaveVec) (τ r : ℝ) (lam : ℂ) : ℂ :=
  (sigmaShearLamPos k τ r lam) ^ 2 * sigmaDiffAcLamPos k τ r lam

/-- Defining formula for `spectralFunctionPos`. -/
theorem spectralFunctionPos_def (k : WaveVec) (τ r : ℝ) (lam : ℂ) :
    spectralFunctionPos k τ r lam =
      (sigmaShearLamPos k τ r lam) ^ 2 * sigmaDiffAcLamPos k τ r lam := by
  unfold spectralFunctionPos; rfl

/-- Entire lower-sheet spectral function
$\Sigma_{\mathbf{k},\tau}^-(\lambda) = \Sigma_{\mathrm{shear}}^-(\zeta)^2
\Sigma_{\mathrm{diff,ac}}^-(\zeta)$. -/
def spectralFunctionNeg (k : WaveVec) (τ r : ℝ) (lam : ℂ) : ℂ :=
  (sigmaShearLamNeg k τ r lam) ^ 2 * sigmaDiffAcLamNeg k τ r lam

/-- Defining formula for `spectralFunctionNeg`. -/
theorem spectralFunctionNeg_def (k : WaveVec) (τ r : ℝ) (lam : ℂ) :
    spectralFunctionNeg k τ r lam =
      (sigmaShearLamNeg k τ r lam) ^ 2 * sigmaDiffAcLamNeg k τ r lam := by
  unfold spectralFunctionNeg; rfl

/-- Main spectral determinant factorization off the essential-spectrum line
$\mathrm{Re}\,\lambda = -1/\tau$: for $\mathbf{k} \neq 0$, $\tau \neq 0$, and
$\mathrm{Re}\,\lambda \neq -1/\tau$,
$\det(\mathbf{D}_r G_S(-\tau\lambda - 1) - \mathrm{Id}) =
\Sigma_{\mathrm{shear}}(\zeta)^2\,\Sigma_{\mathrm{diff,ac}}(\zeta)$. -/
theorem det_diagDr_mul_greenIntegralMatrix_sub_one_eq_factorization {k : WaveVec} (hk : k ≠ 0)
    {τ : ℝ} (hτ : τ ≠ 0) (r : ℝ) {lam : ℂ} (hlam : lam.re ≠ -(1 / τ)) :
    (diagDr r * greenIntegralMatrix k τ (-(τ : ℂ) * lam - 1) - 1).det =
      (sigmaShear ((τ * waveNumber k : ℝ) : ℂ) (r : ℂ) (spectralZeta k τ lam)) ^ 2 *
        sigmaDiffAc ((τ * waveNumber k : ℝ) : ℂ) (r : ℂ) (spectralZeta k τ lam) := by
  have hz : (-(τ : ℂ) * lam - 1).re ≠ 0 := by
    intro hre
    simp only [Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
      Complex.neg_im, Complex.ofReal_im, neg_zero, zero_mul, sub_zero, Complex.one_re] at hre
    apply hlam
    field_simp [hτ]
    linarith
  set κ : ℝ := τ * waveNumber k
  have hκ : κ ≠ 0 := mul_ne_zero hτ ((waveNumber_pos_iff k).mpr hk).ne'
  have hκC : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ
  rw [det_diagDr_mul_greenIntegralMatrix_sub_one_eq_matrixN hk hτ r hz,
    spectralZeta_eq_div_I_mul, matrixN_def, det_diagDrC_mul_matrixNOf_sub_smul_one,
    sigmaShear_def, sigmaShearOf_def, sigmaDiffAc_def, sigmaDiffAcOf_def]
  have hI8 : (Complex.I * (κ : ℂ))⁻¹ ^ 8 = ((κ : ℂ) ^ 8)⁻¹ := by
    rw [inv_pow, mul_pow, show (Complex.I : ℂ) ^ 8 = ((Complex.I : ℂ) ^ 2) ^ 4 by ring,
      Complex.I_sq]
    norm_num
  rw [hI8]
  field_simp [hκC]
  ring

/-- On the right half-plane $\tau\,\mathrm{Re}\,\lambda + 1 > 0$ (for $\tau > 0$ and
$\mathbf{k} \neq 0$), the spectral determinant coincides with the entire upper-sheet extension
`spectralFunctionPos`. -/
theorem det_diagDr_mul_greenIntegralMatrix_sub_one_eq_pos {k : WaveVec} (hk : k ≠ 0)
    {τ : ℝ} (hτ : 0 < τ) (r : ℝ) {lam : ℂ} (hlam : 0 < τ * lam.re + 1) :
    (diagDr r * greenIntegralMatrix k τ (-(τ : ℂ) * lam - 1) - 1).det =
      spectralFunctionPos k τ r lam := by
  have hne : lam.re ≠ -(1 / τ) := by
    intro h
    have : τ * lam.re + 1 = 0 := by
      rw [h]; field_simp [hτ.ne']; ring
    linarith
  have hκpos : 0 < τ * waveNumber k := mul_pos hτ ((waveNumber_pos_iff k).mpr hk)
  have him : 0 < (spectralZeta k τ lam).im := by
    rw [im_spectralZeta]
    exact div_pos hlam hκpos
  rw [det_diagDr_mul_greenIntegralMatrix_sub_one_eq_factorization hk hτ.ne' r hne,
    sigmaShear_eq_pos_of_im_pos _ _ him, sigmaDiffAc_eq_pos_of_im_pos _ _ him,
    spectralFunctionPos_def, sigmaShearLamPos_def, sigmaDiffAcLamPos_def]

/-- On the left half-plane $\tau\,\mathrm{Re}\,\lambda + 1 < 0$ (for $\tau > 0$ and
$\mathbf{k} \neq 0$), the spectral determinant coincides with the entire lower-sheet extension
`spectralFunctionNeg`. -/
theorem det_diagDr_mul_greenIntegralMatrix_sub_one_eq_neg {k : WaveVec} (hk : k ≠ 0)
    {τ : ℝ} (hτ : 0 < τ) (r : ℝ) {lam : ℂ} (hlam : τ * lam.re + 1 < 0) :
    (diagDr r * greenIntegralMatrix k τ (-(τ : ℂ) * lam - 1) - 1).det =
      spectralFunctionNeg k τ r lam := by
  have hne : lam.re ≠ -(1 / τ) := by
    intro h
    have : τ * lam.re + 1 = 0 := by
      rw [h]; field_simp [hτ.ne']; ring
    linarith
  have hκpos : 0 < τ * waveNumber k := mul_pos hτ ((waveNumber_pos_iff k).mpr hk)
  have him : (spectralZeta k τ lam).im < 0 := by
    rw [im_spectralZeta]
    exact div_neg_of_neg_of_pos hlam hκpos
  rw [det_diagDr_mul_greenIntegralMatrix_sub_one_eq_factorization hk hτ.ne' r hne,
    sigmaShear_eq_neg_of_im_neg _ _ him, sigmaDiffAc_eq_neg_of_im_neg _ _ him,
    spectralFunctionNeg_def, sigmaShearLamNeg_def, sigmaDiffAcLamNeg_def]

private lemma analyticOnNhd_sigmaPoly0 (κ r : ℂ) :
    AnalyticOnNhd ℂ (fun ζ ↦ sigmaPoly0 κ r ζ) Set.univ := by
  simp only [sigmaPoly0_def]
  fun_prop

private lemma analyticOnNhd_sigmaPoly1 (κ r : ℂ) :
    AnalyticOnNhd ℂ (fun ζ ↦ sigmaPoly1 κ r ζ) Set.univ := by
  simp only [sigmaPoly1_def]
  fun_prop

private lemma analyticOnNhd_sigmaPoly2 (κ r : ℂ) :
    AnalyticOnNhd ℂ (fun ζ ↦ sigmaPoly2 κ r ζ) Set.univ := by
  simp only [sigmaPoly2_def]
  fun_prop

private lemma analyticOnNhd_sigmaPoly3 (κ r : ℂ) :
    AnalyticOnNhd ℂ (fun ζ ↦ sigmaPoly3 κ r ζ) Set.univ := by
  simp only [sigmaPoly3_def]
  fun_prop

private lemma analyticOnNhd_sigmaPoly4 (κ r : ℂ) :
    AnalyticOnNhd ℂ (fun ζ ↦ sigmaPoly4 κ r ζ) Set.univ := by
  simp only [sigmaPoly4_def]
  fun_prop

private lemma analyticOnNhd_sigmaPoly5 (κ r : ℂ) :
    AnalyticOnNhd ℂ (fun ζ ↦ sigmaPoly5 κ r ζ) Set.univ := by
  simp only [sigmaPoly5_def]
  fun_prop

private lemma analyticOnNhd_spectralZeta (k : WaveVec) (τ : ℝ) :
    AnalyticOnNhd ℂ (spectralZeta k τ) Set.univ := by
  have heq : spectralZeta k τ =
      fun lam ↦ (Complex.I / ((τ * waveNumber k : ℝ) : ℂ)) * ((τ : ℂ) * lam + 1) := by
    ext lam
    rw [spectralZeta_def]
    ring
  rw [heq]
  fun_prop

/-- Entire analyticity of `sigmaShearPos κ r` in $\zeta \in \mathbb{C}$. -/
theorem analyticOnNhd_sigmaShearPos (κ r : ℂ) :
    AnalyticOnNhd ℂ (fun ζ ↦ sigmaShearPos κ r ζ) Set.univ := by
  simp only [sigmaShearPos_def, sigmaShearOf_def]
  exact analyticOnNhd_const.mul
    (((analyticOnNhd_sigmaPoly0 κ r).add
      ((analyticOnNhd_sigmaPoly1 κ r).mul Complex.analyticOnNhd_plasmaDispersionPos)).add
      ((analyticOnNhd_sigmaPoly2 κ r).mul (Complex.analyticOnNhd_plasmaDispersionPos.pow 2)))

/-- Entire analyticity of `sigmaShearNeg κ r` in $\zeta \in \mathbb{C}$. -/
theorem analyticOnNhd_sigmaShearNeg (κ r : ℂ) :
    AnalyticOnNhd ℂ (fun ζ ↦ sigmaShearNeg κ r ζ) Set.univ := by
  simp only [sigmaShearNeg_def, sigmaShearOf_def]
  exact analyticOnNhd_const.mul
    (((analyticOnNhd_sigmaPoly0 κ r).add
      ((analyticOnNhd_sigmaPoly1 κ r).mul Complex.analyticOnNhd_plasmaDispersionNeg)).add
      ((analyticOnNhd_sigmaPoly2 κ r).mul (Complex.analyticOnNhd_plasmaDispersionNeg.pow 2)))

/-- Entire analyticity of `sigmaDiffAcPos κ r` in $\zeta \in \mathbb{C}$. -/
theorem analyticOnNhd_sigmaDiffAcPos (κ r : ℂ) :
    AnalyticOnNhd ℂ (fun ζ ↦ sigmaDiffAcPos κ r ζ) Set.univ := by
  simp only [sigmaDiffAcPos_def, sigmaDiffAcOf_def]
  exact analyticOnNhd_const.mul
    (((analyticOnNhd_sigmaPoly3 κ r).add
      ((analyticOnNhd_sigmaPoly4 κ r).mul Complex.analyticOnNhd_plasmaDispersionPos)).add
      ((analyticOnNhd_sigmaPoly5 κ r).mul (Complex.analyticOnNhd_plasmaDispersionPos.pow 2)))

/-- Entire analyticity of `sigmaDiffAcNeg κ r` in $\zeta \in \mathbb{C}$. -/
theorem analyticOnNhd_sigmaDiffAcNeg (κ r : ℂ) :
    AnalyticOnNhd ℂ (fun ζ ↦ sigmaDiffAcNeg κ r ζ) Set.univ := by
  simp only [sigmaDiffAcNeg_def, sigmaDiffAcOf_def]
  exact analyticOnNhd_const.mul
    (((analyticOnNhd_sigmaPoly3 κ r).add
      ((analyticOnNhd_sigmaPoly4 κ r).mul Complex.analyticOnNhd_plasmaDispersionNeg)).add
      ((analyticOnNhd_sigmaPoly5 κ r).mul (Complex.analyticOnNhd_plasmaDispersionNeg.pow 2)))

/-- Entire analyticity of `sigmaShearLamPos k τ r` in $\lambda \in \mathbb{C}$. -/
theorem analyticOnNhd_sigmaShearLamPos (k : WaveVec) (τ r : ℝ) :
    AnalyticOnNhd ℂ (sigmaShearLamPos k τ r) Set.univ := by
  have heq : sigmaShearLamPos k τ r =
      (fun ζ ↦ sigmaShearPos ((τ * waveNumber k : ℝ) : ℂ) (r : ℂ) ζ) ∘ spectralZeta k τ := by
    ext lam; exact sigmaShearLamPos_def k τ r lam
  rw [heq]
  exact (analyticOnNhd_sigmaShearPos _ _).comp (analyticOnNhd_spectralZeta k τ)
    (Set.mapsTo_univ _ _)

/-- Entire analyticity of `sigmaShearLamNeg k τ r` in $\lambda \in \mathbb{C}$. -/
theorem analyticOnNhd_sigmaShearLamNeg (k : WaveVec) (τ r : ℝ) :
    AnalyticOnNhd ℂ (sigmaShearLamNeg k τ r) Set.univ := by
  have heq : sigmaShearLamNeg k τ r =
      (fun ζ ↦ sigmaShearNeg ((τ * waveNumber k : ℝ) : ℂ) (r : ℂ) ζ) ∘ spectralZeta k τ := by
    ext lam; exact sigmaShearLamNeg_def k τ r lam
  rw [heq]
  exact (analyticOnNhd_sigmaShearNeg _ _).comp (analyticOnNhd_spectralZeta k τ)
    (Set.mapsTo_univ _ _)

/-- Entire analyticity of `sigmaDiffAcLamPos k τ r` in $\lambda \in \mathbb{C}$. -/
theorem analyticOnNhd_sigmaDiffAcLamPos (k : WaveVec) (τ r : ℝ) :
    AnalyticOnNhd ℂ (sigmaDiffAcLamPos k τ r) Set.univ := by
  have heq : sigmaDiffAcLamPos k τ r =
      (fun ζ ↦ sigmaDiffAcPos ((τ * waveNumber k : ℝ) : ℂ) (r : ℂ) ζ) ∘ spectralZeta k τ := by
    ext lam; exact sigmaDiffAcLamPos_def k τ r lam
  rw [heq]
  exact (analyticOnNhd_sigmaDiffAcPos _ _).comp (analyticOnNhd_spectralZeta k τ)
    (Set.mapsTo_univ _ _)

/-- Entire analyticity of `sigmaDiffAcLamNeg k τ r` in $\lambda \in \mathbb{C}$. -/
theorem analyticOnNhd_sigmaDiffAcLamNeg (k : WaveVec) (τ r : ℝ) :
    AnalyticOnNhd ℂ (sigmaDiffAcLamNeg k τ r) Set.univ := by
  have heq : sigmaDiffAcLamNeg k τ r =
      (fun ζ ↦ sigmaDiffAcNeg ((τ * waveNumber k : ℝ) : ℂ) (r : ℂ) ζ) ∘ spectralZeta k τ := by
    ext lam; exact sigmaDiffAcLamNeg_def k τ r lam
  rw [heq]
  exact (analyticOnNhd_sigmaDiffAcNeg _ _).comp (analyticOnNhd_spectralZeta k τ)
    (Set.mapsTo_univ _ _)

/-- Entire analyticity of `spectralFunctionPos k τ r` in $\lambda \in \mathbb{C}$. -/
theorem analyticOnNhd_spectralFunctionPos (k : WaveVec) (τ r : ℝ) :
    AnalyticOnNhd ℂ (spectralFunctionPos k τ r) Set.univ := by
  have heq : spectralFunctionPos k τ r =
      fun lam ↦ (sigmaShearLamPos k τ r lam) ^ 2 * sigmaDiffAcLamPos k τ r lam := by
    ext lam; exact spectralFunctionPos_def k τ r lam
  rw [heq]
  exact ((analyticOnNhd_sigmaShearLamPos k τ r).pow 2).mul
    (analyticOnNhd_sigmaDiffAcLamPos k τ r)

/-- Entire analyticity of `spectralFunctionNeg k τ r` in $\lambda \in \mathbb{C}$. -/
theorem analyticOnNhd_spectralFunctionNeg (k : WaveVec) (τ r : ℝ) :
    AnalyticOnNhd ℂ (spectralFunctionNeg k τ r) Set.univ := by
  have heq : spectralFunctionNeg k τ r =
      fun lam ↦ (sigmaShearLamNeg k τ r lam) ^ 2 * sigmaDiffAcLamNeg k τ r lam := by
    ext lam; exact spectralFunctionNeg_def k τ r lam
  rw [heq]
  exact ((analyticOnNhd_sigmaShearLamNeg k τ r).pow 2).mul
    (analyticOnNhd_sigmaDiffAcLamNeg k τ r)

/-- Counterexample witnessing the typographical error in the third-derivative formula for the
plasma dispersion function: at $\zeta = 2$, the true coefficient of $Z_+(\zeta)$ is
$3\zeta - \zeta^3 = -2$ rather than $3\zeta - \zeta^2 = 2$. -/
theorem thirdDeriv_plasmaDispersion_paper_typo_counterexample :
    iteratedDeriv 3 Complex.plasmaDispersionPos (2 : ℂ) ≠
      (2 - (2 : ℂ) ^ 2) +
        (3 * (2 : ℂ) - (2 : ℂ) ^ 2) * Complex.plasmaDispersionPos (2 : ℂ) := by
  rw [Complex.iteratedDeriv_three_plasmaDispersionPos]
  intro h
  have hZ : Complex.plasmaDispersionPos (2 : ℂ) = 0 := by
    have h4 : (4 : ℂ) * Complex.plasmaDispersionPos (2 : ℂ) = 0 := by
      linear_combination -h
    exact (mul_eq_zero.mp h4).resolve_left (by norm_num)
  have him : (Complex.plasmaDispersionPos ((2 : ℝ) : ℂ)).im = 0 := by
    simpa using congr_arg Complex.im hZ
  rw [Complex.im_plasmaDispersionPos_ofReal] at him
  have hpos : 0 < Real.sqrt (Real.pi / 2) * Real.exp (-(2 : ℝ) ^ 2 / 2) :=
    mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.exp_pos _)
  linarith

end Papers.arxiv_2305_06612

end
