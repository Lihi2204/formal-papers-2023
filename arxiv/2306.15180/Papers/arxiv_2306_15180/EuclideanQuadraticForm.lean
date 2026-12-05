module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Yalçın Kaya, J. Lyle Noakes, Erchuan
   Zhang, "Multi-objective variational curves", arXiv:2306.15180 (v1),
   https://arxiv.org/abs/2306.15180. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_15180.EuclideanConvexity

import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Coordinate.ModelSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace

/-!
# Exact Quadratic Form, Global Convexity, and Discrepancy Disproof for Euclidean Cubics in Tension

Formalizes Appendix A (`\label{cor_convex_pf}`, lines 654--711), Remark 2
(`\label{cor_convex_eculidean}`, lines 354--356), and Example 1 (lines 360--369) of
*Multi-objective Variational Curves* (`arXiv:2306.15180v1`):
- **Appendix A matrix integrals (lines 662--680)**: `integral_B1_entry` and `integral_B2_entry`.
- **Exact quadratic-form matrix (lines 682--688)**: `euclideanCubicMatrixADeriv`,
  `euclideanCubicB3_exact`, and `integral_inner_deriv2_deriv_w_eq_B3_exact`.
- **Appendix A `B₃` discrepancy disproof (lines 694--700)**: `euclideanCubicB3_exact_symm` and
  `euclideanCubicB3_paper_ne_exact`.
- **Global positivity on `(0, 1)` and positive definiteness of `B₃`**:
  `euclideanCubic_integral_inner_pos_of_mem_Ioo` and `euclideanCubicB3_exact_posDef`.
- **Variational setup & Pareto front convexity bridge (Remark 2 & Example 1)**:
  `euclideanCubicInTension_mem_clampedCurveSet`,
  `euclideanCubicInTension_isCubicInTensionCritical`,
  `exists_convexOn_paretoFront_euclideanCubic`, and
  `example1_euclideanCubic_convexOn_paretoFront`.

## Source correspondence
`main.tex`, Remark 2 (lines 354--356), Example 1 (lines 360--369),
and Appendix A (lines 654--711).

## Formalization notes
In Appendix A (lines 694--700), the expanded entry formulas for `B₃(τ_T)` differ from the exact
matrix `B₁(τ_T) - τ_T B₂(τ_T) A(τ_T)⁻¹ A'(τ_T)` (`euclideanCubicB3_paper_ne_exact`) and produce
an asymmetric matrix at `τ_T = 1`.
-/

@[expose] public section

namespace Papers.arxiv_2306_15180

open Bundle CovariantDerivative Filter Manifold MeasureTheory Set TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

/-! ### Appendix A: Entrywise integrals for `B₁` and `B₂` (lines 662--680) -/

section MatrixIntegrals

private theorem hasDerivAt_sinh_two_mul (u : ℝ) :
    HasDerivAt (fun r ↦ Real.sinh (2 * r)) (2 * Real.cosh (2 * u)) u :=
  ((Real.hasDerivAt_sinh (2 * u)).comp u ((hasDerivAt_id' u).const_mul 2)).congr_deriv (by ring)

private theorem hasDerivAt_cosh_two_mul (u : ℝ) :
    HasDerivAt (fun r ↦ Real.cosh (2 * r)) (2 * Real.sinh (2 * u)) u :=
  ((Real.hasDerivAt_cosh (2 * u)).comp u ((hasDerivAt_id' u).const_mul 2)).congr_deriv (by ring)

private theorem integral_u_B1 (u : ℝ) (i j : Fin 2) :
    ∫ r in (0 : ℝ)..u,
      r * (if i = 0 then Real.sinh r else Real.cosh r) *
        (if j = 0 then Real.cosh r - 1 else Real.sinh r) =
      euclideanCubicB1 u i j := by
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, ↓reduceIte, one_ne_zero, euclideanCubicB1_def,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  · refine (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun r ↦ r / 4 * Real.cosh (2 * r) - Real.sinh (2 * r) / 8 -
        r * Real.cosh r + Real.sinh r)
      (fun r _ ↦ ?_) (Continuous.intervalIntegrable (by fun_prop) 0 u)).trans (by simp)
    refine (((((hasDerivAt_id' r).div_const 4).mul (hasDerivAt_cosh_two_mul r)).sub
      ((hasDerivAt_sinh_two_mul r).div_const 8)).sub
      ((hasDerivAt_id' r).mul (Real.hasDerivAt_cosh r))).add (Real.hasDerivAt_sinh r)
      |>.congr_deriv ?_
    rw [Real.sinh_two_mul]; ring
  · refine (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun r ↦ r / 4 * Real.sinh (2 * r) - Real.sinh r ^ 2 / 4 - r ^ 2 / 4)
      (fun r _ ↦ ?_) (Continuous.intervalIntegrable (by fun_prop) 0 u)).trans (by simp)
    refine ((((hasDerivAt_id' r).div_const 4).mul (hasDerivAt_sinh_two_mul r)).sub
      (((Real.hasDerivAt_sinh r).pow 2).div_const 4)).sub (((hasDerivAt_id' r).pow 2).div_const 4)
      |>.congr_deriv ?_
    rw [Real.cosh_two_mul, Real.sinh_two_mul]
    linear_combination (r / 2) * Real.cosh_sq_sub_sinh_sq r
  · refine (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun r ↦ r ^ 2 / 4 + r / 4 * Real.sinh (2 * r) - r * Real.sinh r -
        Real.cosh (2 * r) / 8 + Real.cosh r)
      (fun r _ ↦ ?_) (Continuous.intervalIntegrable (by fun_prop) 0 u)).trans ?_
    · refine ((((((hasDerivAt_id' r).pow 2).div_const 4).add
        (((hasDerivAt_id' r).div_const 4).mul (hasDerivAt_sinh_two_mul r))).sub
        ((hasDerivAt_id' r).mul (Real.hasDerivAt_sinh r))).sub
        ((hasDerivAt_cosh_two_mul r).div_const 8)).add (Real.hasDerivAt_cosh r)
        |>.congr_deriv ?_
      rw [Real.cosh_two_mul]; linear_combination -(r / 2) * Real.cosh_sq_sub_sinh_sq r
    · simp; ring
  · refine (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun r ↦ r / 4 * Real.cosh (2 * r) - Real.sinh (2 * r) / 8)
      (fun r _ ↦ ?_) (Continuous.intervalIntegrable (by fun_prop) 0 u)).trans (by simp)
    refine ((((hasDerivAt_id' r).div_const 4).mul (hasDerivAt_cosh_two_mul r)).sub
      ((hasDerivAt_sinh_two_mul r).div_const 8)).congr_deriv ?_
    rw [Real.sinh_two_mul]; ring

private theorem integral_u_B2 (u : ℝ) (i j : Fin 2) :
    ∫ r in (0 : ℝ)..u,
      (if i = 0 then Real.sinh r else Real.cosh r) *
        (if j = 0 then Real.sinh r - r else Real.cosh r - 1) =
      euclideanCubicB2 u i j := by
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, ↓reduceIte, one_ne_zero, euclideanCubicB2_def,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  · refine (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun r ↦ Real.sinh (2 * r) / 4 - r / 2 - r * Real.cosh r + Real.sinh r)
      (fun r _ ↦ ?_) (Continuous.intervalIntegrable (by fun_prop) 0 u)).trans (by simp)
    refine (((((hasDerivAt_sinh_two_mul r).div_const 4).sub
      ((hasDerivAt_id' r).div_const 2)).sub
      ((hasDerivAt_id' r).mul (Real.hasDerivAt_cosh r))).add (Real.hasDerivAt_sinh r))
      |>.congr_deriv ?_
    rw [Real.cosh_two_mul]; linear_combination (1 / 2 : ℝ) * Real.cosh_sq_sub_sinh_sq r
  · refine (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun r ↦ (Real.cosh r - 1) ^ 2 / 2)
      (fun r _ ↦ ?_) (Continuous.intervalIntegrable (by fun_prop) 0 u)).trans (by simp)
    refine ((((Real.hasDerivAt_cosh r).sub (hasDerivAt_const r (1 : ℝ))).pow 2).div_const 2)
      |>.congr_deriv (by dsimp; ring)
  · refine (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun r ↦ Real.sinh r ^ 2 / 2 - r * Real.sinh r + Real.cosh r - 1)
      (fun r _ ↦ ?_) (Continuous.intervalIntegrable (by fun_prop) 0 u)).trans (by simp)
    refine ((((((Real.hasDerivAt_sinh r).pow 2).div_const 2).sub
      ((hasDerivAt_id' r).mul (Real.hasDerivAt_sinh r))).add (Real.hasDerivAt_cosh r)).sub
      (hasDerivAt_const r (1 : ℝ))).congr_deriv (by dsimp; ring)
  · refine (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun r ↦ r / 2 + Real.sinh (2 * r) / 4 - Real.sinh r)
      (fun r _ ↦ ?_) (Continuous.intervalIntegrable (by fun_prop) 0 u)).trans (by simp)
    refine ((((hasDerivAt_id' r).div_const 2).add ((hasDerivAt_sinh_two_mul r).div_const 4)).sub
      (Real.hasDerivAt_sinh r)).congr_deriv ?_
    rw [Real.cosh_two_mul]; linear_combination -(1 / 2 : ℝ) * Real.cosh_sq_sub_sinh_sq r

/-- **Appendix A matrix integral for `B₁` (lines 662--671)**: for `τ > 0` and any `T : ℝ`,
`∫₀ᵀ (√τ t) [sinh(√τ t); cosh(√τ t)] [cosh(√τ t) - 1, sinh(√τ t)] dt = (1 / √τ) B₁(√τ T)`. -/
theorem integral_B1_entry {τ : ℝ} (hτ : 0 < τ) (T : ℝ) (i j : Fin 2) :
    ∫ t in (0 : ℝ)..T,
      (Real.sqrt τ * t) *
        (if i = 0 then Real.sinh (Real.sqrt τ * t) else Real.cosh (Real.sqrt τ * t)) *
        (if j = 0 then Real.cosh (Real.sqrt τ * t) - 1 else Real.sinh (Real.sqrt τ * t)) =
      ((1 / Real.sqrt τ) • euclideanCubicB1 (Real.sqrt τ * T)) i j := by
  let s := Real.sqrt τ
  have hs : 0 < s := Real.sqrt_pos.mpr hτ
  have hcomp := intervalIntegral.integral_comp_mul_left
    (f := fun r ↦ r * (if i = 0 then Real.sinh r else Real.cosh r) *
      (if j = 0 then Real.cosh r - 1 else Real.sinh r)) (a := 0) (b := T) hs.ne'
  simp only [mul_zero, smul_eq_mul, integral_u_B1] at hcomp
  rw [Matrix.smul_apply, smul_eq_mul, one_div]
  exact hcomp

/-- **Appendix A matrix integral for `B₂` (lines 672--680)**: for `τ > 0` and any `T : ℝ`,
`∫₀ᵀ [sinh(√τ t); cosh(√τ t)] [sinh(√τ t) - √τ t, cosh(√τ t) - 1] dt = (1 / √τ) B₂(√τ T)`. -/
theorem integral_B2_entry {τ : ℝ} (hτ : 0 < τ) (T : ℝ) (i j : Fin 2) :
    ∫ t in (0 : ℝ)..T,
      (if i = 0 then Real.sinh (Real.sqrt τ * t) else Real.cosh (Real.sqrt τ * t)) *
        (if j = 0 then Real.sinh (Real.sqrt τ * t) - Real.sqrt τ * t
         else Real.cosh (Real.sqrt τ * t) - 1) =
      ((1 / Real.sqrt τ) • euclideanCubicB2 (Real.sqrt τ * T)) i j := by
  let s := Real.sqrt τ
  have hs : 0 < s := Real.sqrt_pos.mpr hτ
  have hcomp := intervalIntegral.integral_comp_mul_left
    (f := fun r ↦ (if i = 0 then Real.sinh r else Real.cosh r) *
      (if j = 0 then Real.sinh r - r else Real.cosh r - 1)) (a := 0) (b := T) hs.ne'
  simp only [mul_zero, smul_eq_mul, integral_u_B2] at hcomp
  rw [Matrix.smul_apply, smul_eq_mul, one_div]
  exact hcomp

end MatrixIntegrals

/-! ### Appendix A: Exact quadratic-form matrix `B₃` and erratum disproof (lines 682--701) -/

section ExactQuadraticForm

/-- Entrywise derivative `A'(τ_T)` of the coefficient matrix `A(τ_T)` (Appendix A, line 654). -/
def euclideanCubicMatrixADeriv (τ_T : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cosh τ_T - 1, Real.sinh τ_T;
    Real.cosh τ_T - 1 + τ_T * Real.sinh τ_T, Real.sinh τ_T + τ_T * Real.cosh τ_T]

theorem euclideanCubicMatrixADeriv_def (τ_T : ℝ) : euclideanCubicMatrixADeriv τ_T =
    !![Real.cosh τ_T - 1, Real.sinh τ_T;
      Real.cosh τ_T - 1 + τ_T * Real.sinh τ_T, Real.sinh τ_T + τ_T * Real.cosh τ_T] := rfl

/-- Exact quadratic-form matrix `B₃(τ_T) = B₁(τ_T) - τ_T B₂(τ_T) A(τ_T)⁻¹ A'(τ_T)`
(Appendix A, lines 684--688, using `(2 τ) / τ' = √τ T = τ_T` for `τ = w / (1 - w)`). -/
def euclideanCubicB3_exact (τ_T : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  euclideanCubicB1 τ_T -
    τ_T • (euclideanCubicB2 τ_T * (euclideanCubicMatrixA τ_T)⁻¹ * euclideanCubicMatrixADeriv τ_T)

theorem euclideanCubicB3_exact_def (τ_T : ℝ) : euclideanCubicB3_exact τ_T =
    euclideanCubicB1 τ_T -
      τ_T • (euclideanCubicB2 τ_T * (euclideanCubicMatrixA τ_T)⁻¹ *
        euclideanCubicMatrixADeriv τ_T) := rfl

private theorem hasDerivAt_euclideanCubicMatrixA_entry (τ_T : ℝ) (i j : Fin 2) :
    HasDerivAt (fun u ↦ euclideanCubicMatrixA u i j) (euclideanCubicMatrixADeriv τ_T i j) τ_T := by
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, euclideanCubicMatrixA_def, euclideanCubicMatrixADeriv,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  · exact (Real.hasDerivAt_sinh τ_T).sub (hasDerivAt_id' τ_T)
  · exact ((Real.hasDerivAt_cosh τ_T).sub (hasDerivAt_const τ_T (1 : ℝ))).congr_deriv (sub_zero _)
  · exact ((hasDerivAt_id' τ_T).mul
      ((Real.hasDerivAt_cosh τ_T).sub (hasDerivAt_const τ_T (1 : ℝ)))).congr_deriv
      (by dsimp; ring)
  · exact ((hasDerivAt_id' τ_T).mul (Real.hasDerivAt_sinh τ_T)).congr_deriv (by ring)

private theorem euclideanCubicMatrixA_inv_eq {u : ℝ} (hu : 0 < u) :
    (euclideanCubicMatrixA u)⁻¹ =
      (euclideanCubicDet u)⁻¹ •
        !![u * Real.sinh u, -(Real.cosh u - 1); -(u * (Real.cosh u - 1)), Real.sinh u - u] := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, euclideanCubicMatrixA_def, Matrix.smul_apply,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.one_apply, ↓reduceIte, zero_ne_one,
      one_ne_zero, smul_eq_mul]
  · have hid : (Real.sinh u - u) * (u * Real.sinh u) +
        (Real.cosh u - 1) * -(u * (Real.cosh u - 1)) = euclideanCubicDet u := by
      rw [euclideanCubicDet_def, euclideanCubicDetTilde_def]
      linear_combination (-u) * Real.cosh_sq_sub_sinh_sq u
    rw [show (Real.sinh u - u) * ((euclideanCubicDet u)⁻¹ * (u * Real.sinh u)) +
        (Real.cosh u - 1) * ((euclideanCubicDet u)⁻¹ * -(u * (Real.cosh u - 1))) =
        (euclideanCubicDet u)⁻¹ * ((Real.sinh u - u) * (u * Real.sinh u) +
        (Real.cosh u - 1) * -(u * (Real.cosh u - 1))) by ring, hid,
      inv_mul_cancel₀ (euclideanCubicDet_neg hu).ne]
  · ring
  · ring
  · have hid : u * (Real.cosh u - 1) * -(Real.cosh u - 1) +
        u * Real.sinh u * (Real.sinh u - u) = euclideanCubicDet u := by
      rw [euclideanCubicDet_def, euclideanCubicDetTilde_def]
      linear_combination (-u) * Real.cosh_sq_sub_sinh_sq u
    rw [show u * (Real.cosh u - 1) * ((euclideanCubicDet u)⁻¹ * -(Real.cosh u - 1)) +
        u * Real.sinh u * ((euclideanCubicDet u)⁻¹ * (Real.sinh u - u)) =
        (euclideanCubicDet u)⁻¹ * (u * (Real.cosh u - 1) * -(Real.cosh u - 1) +
        u * Real.sinh u * (Real.sinh u - u)) by ring, hid,
      inv_mul_cancel₀ (euclideanCubicDet_neg hu).ne]

/-- Symmetry of the exact quadratic-form matrix `B₃(τ_T)` for every `τ_T > 0`. -/
theorem euclideanCubicB3_exact_symm {τ_T : ℝ} (hu : 0 < τ_T) :
    euclideanCubicB3_exact τ_T 0 1 = euclideanCubicB3_exact τ_T 1 0 := by
  rw [euclideanCubicB3_exact_def, euclideanCubicMatrixA_inv_eq hu]
  have hd_ne : euclideanCubicDetTilde τ_T ≠ 0 := (euclideanCubicDetTilde_neg hu).ne
  have hdet_eq : euclideanCubicDet τ_T = τ_T * euclideanCubicDetTilde τ_T :=
    euclideanCubicDet_def τ_T
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_apply, Fin.sum_univ_two, smul_eq_mul, euclideanCubicB1_def, euclideanCubicB2_def,
    euclideanCubicMatrixADeriv, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [hdet_eq, Real.cosh_two_mul, Real.sinh_two_mul]
  field_simp [hu.ne', hd_ne]
  rw [euclideanCubicDetTilde_def]
  linear_combination
    (-32 * Real.cosh τ_T * τ_T ^ 2 - 48 * Real.cosh τ_T + 120 * Real.sinh τ_T * τ_T -
      64 * τ_T ^ 2 + 48) * Real.cosh_sq_sub_sinh_sq τ_T

/-- **Appendix A `B₃` discrepancy disproof (lines 694--700)**: the expanded `B₃(τ_T)` printed in
Appendix A disagrees with the exact quadratic-form matrix `B₁(τ_T) - τ_T B₂(τ_T) A(τ_T)⁻¹ A'(τ_T)`
at `τ_T = 1` and is asymmetric (`b₁₂(1) ≠ b₂₁(1)`). -/
theorem euclideanCubicB3_paper_ne_exact :
    euclideanCubicB3 1 ≠ euclideanCubicB3_exact 1 ∧
      euclideanCubicB3 1 0 1 ≠ euclideanCubicB3 1 1 0 := by
  have hasym : euclideanCubicB3 1 0 1 ≠ euclideanCubicB3 1 1 0 := by
    intro h
    have hd_neg : euclideanCubicDetTilde 1 < 0 := euclideanCubicDetTilde_neg zero_lt_one
    have hd_ne : euclideanCubicDetTilde 1 ≠ 0 := hd_neg.ne
    simp only [euclideanCubicB3_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at h
    have hmul : 2 * euclideanCubicDetTilde 1 *
        (-1 ^ 2 / 4 - Real.sinh 1 ^ 2 / 4 + 1 * Real.sinh (2 * 1) / 4 +
          1 / (2 * euclideanCubicDetTilde 1) * (Real.cosh 1 - 1) ^ 3 * Real.sinh 1) =
        2 * euclideanCubicDetTilde 1 *
        (-7 / 8 + 1 ^ 2 / 4 + Real.cosh 1 - Real.cosh (2 * 1) / 8 -
          1 * Real.sinh 1 + 1 / 4 * Real.sinh (2 * 1) -
          1 / (2 * euclideanCubicDetTilde 1) * (Real.cosh 1 - 1 + 1 * Real.sinh 1) *
            (2 - 2 * Real.cosh 1 + 2 * 1 * Real.sinh 1 - Real.sinh 1 ^ 2)) :=
      congrArg (2 * euclideanCubicDetTilde 1 * ·) h
    field_simp [hd_ne] at hmul
    rw [euclideanCubicDetTilde_def] at hmul
    have hc2 : Real.cosh 2 = Real.cosh 1 ^ 2 + Real.sinh 1 ^ 2 := by
      simpa using Real.cosh_two_mul 1
    have hs2 : Real.sinh 2 = 2 * Real.sinh 1 * Real.cosh 1 := by
      simpa using Real.sinh_two_mul 1
    rw [hc2, hs2] at hmul
    have hpoly : Real.cosh 1 * Real.sinh 1 ^ 3 - Real.cosh 1 * Real.sinh 1 ^ 2 -
        4 * Real.sinh 1 ^ 3 - 5 * Real.sinh 1 ^ 2 + 10 * Real.cosh 1 * Real.sinh 1 +
        10 * Real.cosh 1 - 9 * Real.sinh 1 - 10 = 0 := by
      linear_combination (1 / 32 : ℝ) * hmul -
        (1 / 4 : ℝ) * (4 * Real.cosh 1 * Real.sinh 1 + 2 * Real.cosh 1 - 13 * Real.sinh 1 - 26) *
          Real.cosh_sq_sub_sinh_sq 1
    have he_lo : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
    have he_hi : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
    have hinv_lo : (0.3678794411 : ℝ) < Real.exp (-1) := by
      rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos 1)]
      linarith
    have hinv_hi : Real.exp (-1) < (0.3678794413 : ℝ) := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
      linarith
    have hc_lo : (1.5430806 : ℝ) < Real.cosh 1 := by rw [Real.cosh_eq]; linarith
    have hc_hi : Real.cosh 1 < (1.5430807 : ℝ) := by rw [Real.cosh_eq]; linarith
    have hs_lo : (1.1752011 : ℝ) < Real.sinh 1 := by rw [Real.sinh_eq]; linarith
    have hs_hi : Real.sinh 1 < (1.1752012 : ℝ) := by rw [Real.sinh_eq]; linarith
    have hs2_lo : (1.3810976 : ℝ) < Real.sinh 1 ^ 2 := by nlinarith
    have hs2_hi : Real.sinh 1 ^ 2 < (1.3810979 : ℝ) := by nlinarith
    have hs3_lo : (1.6230673 : ℝ) < Real.sinh 1 ^ 3 := by nlinarith
    have hs3_hi : Real.sinh 1 ^ 3 < (1.6230679 : ℝ) := by nlinarith
    nlinarith
  refine ⟨fun heq ↦ hasym ?_, hasym⟩
  calc euclideanCubicB3 1 0 1
      = euclideanCubicB3_exact 1 0 1 := by rw [heq]
    _ = euclideanCubicB3_exact 1 1 0 := euclideanCubicB3_exact_symm zero_lt_one
    _ = euclideanCubicB3 1 1 0 := by rw [heq]

section QuadraticIdentity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem hasDerivAt_tau_of_mem_Ioo {w : ℝ} (hw : w ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun s : ℝ ↦ s / (1 - s)) (1 / (1 - w) ^ 2) w := by
  have h1w : 1 - w ≠ 0 := (sub_pos.mpr hw.2).ne'
  exact ((hasDerivAt_id' w).div
    ((hasDerivAt_const w (1 : ℝ)).sub (hasDerivAt_id' w)) h1w).congr_deriv
    (by dsimp; field_simp; ring)

private theorem hasDerivAt_u_of_mem_Ioo {T w : ℝ} (hw : w ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun s ↦ Real.sqrt (s / (1 - s)) * T)
      (T / (2 * Real.sqrt (w / (1 - w)) * (1 - w) ^ 2)) w := by
  have h1w : 0 < 1 - w := sub_pos.mpr hw.2
  have hs_pos : 0 < w / (1 - w) := div_pos hw.1 h1w
  refine (((hasDerivAt_tau_of_mem_Ioo hw).sqrt hs_pos.ne').mul_const T).congr_deriv ?_
  field_simp [hs_pos.ne', h1w.ne']

private def coeffByU1 (b₁ b₂ : E) (u : ℝ) : E :=
  (euclideanCubicDet u)⁻¹ • ((u * Real.sinh u) • b₁ + (1 - Real.cosh u) • b₂)

private def coeffByU2 (b₁ b₂ : E) (u : ℝ) : E :=
  (euclideanCubicDet u)⁻¹ • ((u * (1 - Real.cosh u)) • b₁ + (Real.sinh u - u) • b₂)

private theorem coeffByU_system {u : ℝ} (hu : 0 < u) (b₁ b₂ : E) :
    (euclideanCubicMatrixA u 0 0 • coeffByU1 b₁ b₂ u +
        euclideanCubicMatrixA u 0 1 • coeffByU2 b₁ b₂ u = b₁) ∧
      (euclideanCubicMatrixA u 1 0 • coeffByU1 b₁ b₂ u +
        euclideanCubicMatrixA u 1 1 • coeffByU2 b₁ b₂ u = b₂) := by
  have hdet : euclideanCubicDet u ≠ 0 := (euclideanCubicDet_neg hu).ne
  simp only [euclideanCubicMatrixA_def, coeffByU1, coeffByU2, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_comm _ (euclideanCubicDet u)⁻¹, ← smul_add]
  refine ⟨?_, ?_⟩
  · have hc1 : (Real.sinh u - u) * (u * Real.sinh u) +
        (Real.cosh u - 1) * (u * (1 - Real.cosh u)) = euclideanCubicDet u := by
      rw [euclideanCubicDet_def, euclideanCubicDetTilde_def]
      linear_combination (-u) * Real.cosh_sq_sub_sinh_sq u
    rw [show (Real.sinh u - u) • ((u * Real.sinh u) • b₁ + (1 - Real.cosh u) • b₂) +
        (Real.cosh u - 1) • ((u * (1 - Real.cosh u)) • b₁ + (Real.sinh u - u) • b₂) =
        ((Real.sinh u - u) * (u * Real.sinh u) + (Real.cosh u - 1) * (u * (1 - Real.cosh u))) • b₁ +
        ((Real.sinh u - u) * (1 - Real.cosh u) + (Real.cosh u - 1) * (Real.sinh u - u)) • b₂ by
          module,
      hc1, (by ring : (Real.sinh u - u) * (1 - Real.cosh u) +
        (Real.cosh u - 1) * (Real.sinh u - u) = 0), zero_smul, add_zero, inv_smul_smul₀ hdet]
  · have hc2 : u * (Real.cosh u - 1) * (1 - Real.cosh u) +
        u * Real.sinh u * (Real.sinh u - u) = euclideanCubicDet u := by
      rw [euclideanCubicDet_def, euclideanCubicDetTilde_def]
      linear_combination (-u) * Real.cosh_sq_sub_sinh_sq u
    rw [show (u * (Real.cosh u - 1)) • ((u * Real.sinh u) • b₁ + (1 - Real.cosh u) • b₂) +
        (u * Real.sinh u) • ((u * (1 - Real.cosh u)) • b₁ + (Real.sinh u - u) • b₂) =
        (u * (Real.cosh u - 1) * (u * Real.sinh u) +
          u * Real.sinh u * (u * (1 - Real.cosh u))) • b₁ +
        (u * (Real.cosh u - 1) * (1 - Real.cosh u) + u * Real.sinh u * (Real.sinh u - u)) • b₂ by
          module,
      hc2, (by ring : u * (Real.cosh u - 1) * (u * Real.sinh u) +
        u * Real.sinh u * (u * (1 - Real.cosh u)) = 0), zero_smul, zero_add, inv_smul_smul₀ hdet]

private theorem coeffByU_deriv {u : ℝ} (hu : 0 < u) (b₁ b₂ : E) :
    let M := (euclideanCubicMatrixA u)⁻¹ * euclideanCubicMatrixADeriv u
    HasDerivAt (coeffByU1 b₁ b₂) (-(M 0 0 • coeffByU1 b₁ b₂ u + M 0 1 • coeffByU2 b₁ b₂ u)) u ∧
      HasDerivAt (coeffByU2 b₁ b₂) (-(M 1 0 • coeffByU1 b₁ b₂ u +
        M 1 1 • coeffByU2 b₁ b₂ u)) u := by
  have hdet_cd : ContDiffOn ℝ 1 euclideanCubicDet (Ioi 0) := by
    change ContDiffOn ℝ 1 (fun r ↦ euclideanCubicDet r) (Ioi 0)
    simp_rw [euclideanCubicDet_def, euclideanCubicDetTilde_def]
    exact (contDiff_id.mul (((contDiff_const (c := (2 : ℝ))).mul Real.contDiff_cosh).sub
      contDiff_const |>.sub (contDiff_id.mul Real.contDiff_sinh))).contDiffOn
  have hinv_cd : ContDiffOn ℝ 1 (fun r ↦ (euclideanCubicDet r)⁻¹) (Ioi 0) :=
    hdet_cd.inv fun r hr ↦ (euclideanCubicDet_neg hr).ne
  have hc1_d : HasDerivAt (coeffByU1 b₁ b₂) (deriv (coeffByU1 b₁ b₂) u) u :=
    ((hinv_cd.smul (((contDiff_id.mul Real.contDiff_sinh).smul contDiff_const).add
      (((contDiff_const (c :=
        (1 : ℝ))).sub Real.contDiff_cosh).smul contDiff_const)).contDiffOn).differentiableOn
      one_ne_zero).differentiableAt (Ioi_mem_nhds hu) |>.hasDerivAt
  have hc2_d : HasDerivAt (coeffByU2 b₁ b₂) (deriv (coeffByU2 b₁ b₂) u) u :=
    ((hinv_cd.smul (((contDiff_id.mul ((contDiff_const (c := (1 : ℝ))).sub Real.contDiff_cosh)).smul
      contDiff_const).add ((Real.contDiff_sinh.sub contDiff_id).smul
        contDiff_const)).contDiffOn).differentiableOn
      one_ne_zero).differentiableAt (Ioi_mem_nhds hu) |>.hasDerivAt
  have hrow0 : euclideanCubicMatrixADeriv u 0 0 • coeffByU1 b₁ b₂ u +
      euclideanCubicMatrixA u 0 0 • deriv (coeffByU1 b₁ b₂) u +
      (euclideanCubicMatrixADeriv u 0 1 • coeffByU2 b₁ b₂ u +
        euclideanCubicMatrixA u 0 1 • deriv (coeffByU2 b₁ b₂) u) = 0 := by
    have hd := ((hasDerivAt_euclideanCubicMatrixA_entry u 0 0).smul hc1_d).add
      ((hasDerivAt_euclideanCubicMatrixA_entry u 0 1).smul hc2_d)
    have hev : ((fun r ↦ euclideanCubicMatrixA r 0 0) • coeffByU1 b₁ b₂ +
        (fun r ↦ euclideanCubicMatrixA r 0 1) • coeffByU2 b₁ b₂) =ᶠ[𝓝 u] fun _ ↦ b₁ :=
      eventuallyEq_of_mem (Ioi_mem_nhds hu) fun r hr ↦ (coeffByU_system hr b₁ b₂).1
    have h0 := hd.deriv
    rw [hev.deriv_eq, deriv_const] at h0
    rw [h0]; abel
  have hrow1 : euclideanCubicMatrixADeriv u 1 0 • coeffByU1 b₁ b₂ u +
      euclideanCubicMatrixA u 1 0 • deriv (coeffByU1 b₁ b₂) u +
      (euclideanCubicMatrixADeriv u 1 1 • coeffByU2 b₁ b₂ u +
        euclideanCubicMatrixA u 1 1 • deriv (coeffByU2 b₁ b₂) u) = 0 := by
    have hd := ((hasDerivAt_euclideanCubicMatrixA_entry u 1 0).smul hc1_d).add
      ((hasDerivAt_euclideanCubicMatrixA_entry u 1 1).smul hc2_d)
    have hev : ((fun r ↦ euclideanCubicMatrixA r 1 0) • coeffByU1 b₁ b₂ +
        (fun r ↦ euclideanCubicMatrixA r 1 1) • coeffByU2 b₁ b₂) =ᶠ[𝓝 u] fun _ ↦ b₂ :=
      eventuallyEq_of_mem (Ioi_mem_nhds hu) fun r hr ↦ (coeffByU_system hr b₁ b₂).2
    have h0 := hd.deriv
    rw [hev.deriv_eq, deriv_const] at h0
    rw [h0]; abel
  let Ainv := (euclideanCubicMatrixA u)⁻¹
  have hdet_unit : IsUnit (euclideanCubicMatrixA u).det := by
    rw [det_euclideanCubicMatrixA]; exact isUnit_iff_ne_zero.mpr (euclideanCubicDet_neg hu).ne
  have hinv_mul : Ainv * euclideanCubicMatrixA u = 1 :=
    Matrix.nonsing_inv_mul (euclideanCubicMatrixA u) hdet_unit
  have h00 : Ainv 0 0 * euclideanCubicMatrixA u 0 0 +
      Ainv 0 1 * euclideanCubicMatrixA u 1 0 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hinv_mul 0) 0
  have h01 : Ainv 0 0 * euclideanCubicMatrixA u 0 1 +
      Ainv 0 1 * euclideanCubicMatrixA u 1 1 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hinv_mul 0) 1
  have h10 : Ainv 1 0 * euclideanCubicMatrixA u 0 0 +
      Ainv 1 1 * euclideanCubicMatrixA u 1 0 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hinv_mul 1) 0
  have h11 : Ainv 1 0 * euclideanCubicMatrixA u 0 1 +
      Ainv 1 1 * euclideanCubicMatrixA u 1 1 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hinv_mul 1) 1
  refine ⟨?_, ?_⟩
  · have hcomb := congrArg₂ (· + ·) (congrArg (Ainv 0 0 • ·) hrow0) (congrArg (Ainv 0 1 • ·) hrow1)
    simp only [smul_add, smul_smul, smul_zero, add_zero] at hcomb
    have hlin : (Ainv 0 0 * euclideanCubicMatrixA u 0 0 +
          Ainv 0 1 * euclideanCubicMatrixA u 1 0) • deriv (coeffByU1 b₁ b₂) u +
        (Ainv 0 0 * euclideanCubicMatrixA u 0 1 +
          Ainv 0 1 * euclideanCubicMatrixA u 1 1) • deriv (coeffByU2 b₁ b₂) u +
        ((Ainv 0 0 * euclideanCubicMatrixADeriv u 0 0 +
            Ainv 0 1 * euclideanCubicMatrixADeriv u 1 0) • coeffByU1 b₁ b₂ u +
          (Ainv 0 0 * euclideanCubicMatrixADeriv u 0 1 +
            Ainv 0 1 * euclideanCubicMatrixADeriv u 1 1) • coeffByU2 b₁ b₂ u) = 0 := by
      calc _ = _ := by module
        _ = 0 := hcomb
    rw [h00, h01, one_smul, zero_smul, add_zero, add_eq_zero_iff_eq_neg] at hlin
    simpa [Matrix.mul_apply, Fin.sum_univ_two, hlin] using hc1_d
  · have hcomb := congrArg₂ (· + ·) (congrArg (Ainv 1 0 • ·) hrow0) (congrArg (Ainv 1 1 • ·) hrow1)
    simp only [smul_add, smul_smul, smul_zero, add_zero] at hcomb
    have hlin : (Ainv 1 0 * euclideanCubicMatrixA u 0 0 +
          Ainv 1 1 * euclideanCubicMatrixA u 1 0) • deriv (coeffByU1 b₁ b₂) u +
        (Ainv 1 0 * euclideanCubicMatrixA u 0 1 +
          Ainv 1 1 * euclideanCubicMatrixA u 1 1) • deriv (coeffByU2 b₁ b₂) u +
        ((Ainv 1 0 * euclideanCubicMatrixADeriv u 0 0 +
            Ainv 1 1 * euclideanCubicMatrixADeriv u 1 0) • coeffByU1 b₁ b₂ u +
          (Ainv 1 0 * euclideanCubicMatrixADeriv u 0 1 +
            Ainv 1 1 * euclideanCubicMatrixADeriv u 1 1) • coeffByU2 b₁ b₂ u) = 0 := by
      calc _ = _ := by module
        _ = 0 := hcomb
    rw [h10, h11, zero_smul, one_smul, zero_add, add_eq_zero_iff_eq_neg] at hlin
    simpa [Matrix.mul_apply, Fin.sum_univ_two, hlin] using hc2_d

private def variationCurveU (T : ℝ) (b₁ b₂ : E) (u t : ℝ) : E :=
  ((t / T) * (Real.cosh (u * t / T) - 1)) • coeffByU1 b₁ b₂ u +
    ((t / T) * Real.sinh (u * t / T)) • coeffByU2 b₁ b₂ u +
    (Real.sinh (u * t / T) - u * t / T) • deriv (coeffByU1 b₁ b₂) u +
    (Real.cosh (u * t / T) - 1) • deriv (coeffByU2 b₁ b₂) u

private theorem deriv_w_eq_smul_variationCurveU {T : ℝ} (hT : 0 < T)
    {w : ℝ} (hw : w ∈ Ioo (0 : ℝ) 1) (x₀ v₀ xT vT : E) (t : ℝ) :
    deriv (fun s ↦ euclideanCubicInTension (s / (1 - s)) T x₀ v₀ xT vT t) w =
      deriv (fun s ↦ Real.sqrt (s / (1 - s)) * T) w •
        variationCurveU T (xT - x₀ - T • v₀) (T • (vT - v₀)) (Real.sqrt (w / (1 - w)) * T) t := by
  let b₁ := xT - x₀ - T • v₀; let b₂ := T • (vT - v₀)
  let u_fn : ℝ → ℝ := fun s ↦ Real.sqrt (s / (1 - s)) * T
  let u₀ := u_fn w
  have hu₀ : 0 < u₀ := mul_pos (Real.sqrt_pos.mpr (div_pos hw.1 (sub_pos.mpr hw.2))) hT
  have hu_d := hasDerivAt_u_of_mem_Ioo (T := T) hw
  have hc1_d := (coeffByU_deriv hu₀ b₁ b₂).1.deriv ▸ (coeffByU_deriv hu₀ b₁ b₂).1
  have hc2_d := (coeffByU_deriv hu₀ b₁ b₂).2.deriv ▸ (coeffByU_deriv hu₀ b₁ b₂).2
  have harg : HasDerivAt (fun r ↦ r * t / T) (t / T) u₀ :=
    (((hasDerivAt_id' u₀).mul_const t).div_const T).congr_deriv (by simp)
  have hs_u := (Real.hasDerivAt_sinh (u₀ * t / T)).comp u₀ harg
  have hc_u := (Real.hasDerivAt_cosh (u₀ * t / T)).comp u₀ harg
  have hβ_d : HasDerivAt
      (fun r ↦ (Real.sinh (r * t / T) - r * t / T) • coeffByU1 b₁ b₂ r +
        (Real.cosh (r * t / T) - 1) • coeffByU2 b₁ b₂ r)
      (variationCurveU T b₁ b₂ u₀ t) u₀ :=
    (((hs_u.sub harg).smul hc1_d).add
      ((hc_u.sub (hasDerivAt_const u₀ (1 : ℝ))).smul hc2_d)).congr_deriv
      (by dsimp [variationCurveU]; simp only [sub_zero]; module)
  have hev : (fun s ↦ euclideanCubicInTension (s / (1 - s)) T x₀ v₀ xT vT t) =ᶠ[𝓝 w]
      fun s ↦ x₀ + t • v₀ +
        ((Real.sinh (u_fn s * t / T) - u_fn s * t / T) • coeffByU1 b₁ b₂ (u_fn s) +
          (Real.cosh (u_fn s * t / T) - 1) • coeffByU2 b₁ b₂ (u_fn s)) := by
    filter_upwards [Ioo_mem_nhds hw.1 hw.2] with s _
    have hmul : u_fn s * t / T = Real.sqrt (s / (1 - s)) * t := by
      dsimp [u_fn]; rw [mul_assoc, mul_comm T t, ← mul_assoc, mul_div_cancel_right₀ _ hT.ne']
    simp only [euclideanCubicInTension_def, euclideanCubicCoeff1_def, euclideanCubicCoeff2_def,
      coeffByU1, coeffByU2, b₁, b₂, hmul]; abel
  have hcomp : HasDerivAt ((fun _ ↦ x₀ + t • v₀) +
      ((fun r ↦ (Real.sinh (r * t / T) - r * t / T) • coeffByU1 b₁ b₂ r +
        (Real.cosh (r * t / T) - 1) • coeffByU2 b₁ b₂ r) ∘ u_fn))
      (deriv u_fn w • variationCurveU T b₁ b₂ u₀ t) w :=
    ((hasDerivAt_const w (x₀ + t • v₀)).add (hβ_d.scomp w hu_d)).congr_deriv
      (by rw [hu_d.deriv]; simp)
  rw [hev.deriv_eq]; exact hcomp.deriv

private theorem euclideanCubicInTension_deriv2_of_pos {τ : ℝ} (hτ : 0 < τ)
    (T : ℝ) (x₀ v₀ xT vT : E) (t : ℝ) :
    deriv^[2] (euclideanCubicInTension τ T x₀ v₀ xT vT) t =
      (τ * Real.sinh (Real.sqrt τ * t)) • euclideanCubicCoeff1 τ T x₀ v₀ xT vT +
        (τ * Real.cosh (Real.sqrt τ * t)) • euclideanCubicCoeff2 τ T x₀ v₀ xT vT := by
  let s := Real.sqrt τ
  let c₁ := euclideanCubicCoeff1 τ T x₀ v₀ xT vT; let c₂ := euclideanCubicCoeff2 τ T x₀ v₀ xT vT
  have h1 : deriv (euclideanCubicInTension τ T x₀ v₀ xT vT) = fun r ↦
      v₀ + (s * (Real.cosh (s * r) - 1)) • c₁ + (s * Real.sinh (s * r)) • c₂ := by
    funext r
    have hs_r : HasDerivAt (fun q ↦ Real.sinh (s * q)) (s * Real.cosh (s * r)) r :=
      ((Real.hasDerivAt_sinh (s * r)).comp r ((hasDerivAt_id' r).const_mul s)).congr_deriv (by ring)
    have hc_r : HasDerivAt (fun q ↦ Real.cosh (s * q)) (s * Real.sinh (s * r)) r :=
      ((Real.hasDerivAt_cosh (s * r)).comp r ((hasDerivAt_id' r).const_mul s)).congr_deriv (by ring)
    refine ((((hasDerivAt_const r x₀).add ((hasDerivAt_id' r).smul_const v₀)).add
        (((hs_r.sub ((hasDerivAt_id' r).const_mul s)).smul_const c₁))).add
      (((hc_r.sub (hasDerivAt_const r (1 : ℝ))).smul_const c₂))).deriv.trans ?_
    dsimp [c₁, c₂, s]; simp only [zero_add, one_smul, mul_one, sub_zero]; module
  rw [Function.iterate_succ_apply', Function.iterate_one, h1]
  have hs_t : HasDerivAt (fun q ↦ Real.sinh (s * q)) (s * Real.cosh (s * t)) t :=
    ((Real.hasDerivAt_sinh (s * t)).comp t ((hasDerivAt_id' t).const_mul s)).congr_deriv (by ring)
  have hc_t : HasDerivAt (fun q ↦ Real.cosh (s * q)) (s * Real.sinh (s * t)) t :=
    ((Real.hasDerivAt_cosh (s * t)).comp t ((hasDerivAt_id' t).const_mul s)).congr_deriv (by ring)
  refine (((hasDerivAt_const t v₀).add
      ((((hc_t.sub (hasDerivAt_const t (1 : ℝ))).const_mul s).smul_const c₁))).add
    ((hs_t.const_mul s).smul_const c₂)).deriv.trans ?_
  dsimp [c₁, c₂, s]; simp only [zero_add, sub_zero, ← mul_assoc, ← sq]; rw [Real.sq_sqrt hτ.le]

/-- **Appendix A quadratic-form identity (lines 682--688)**: for `T > 0` and `w ∈ (0, 1)` with
`τ = w / (1 - w)` and `τ_T = √τ T`,
`∫₀ᵀ ⟪\ddot{x}(t, w), x'(t, w)⟫ dt = (τ'(w) / (2 √τ)) cᵀ B₃(τ_T) c`. -/
theorem integral_inner_deriv2_deriv_w_eq_B3_exact
    {T : ℝ} (hT : 0 < T) {w : ℝ} (hw : w ∈ Ioo (0 : ℝ) 1) (x₀ v₀ xT vT : E) :
    let τ := w / (1 - w)
    let τ_T := Real.sqrt τ * T
    let c₁ := euclideanCubicCoeff1 τ T x₀ v₀ xT vT
    let c₂ := euclideanCubicCoeff2 τ T x₀ v₀ xT vT
    ∫ t in (0 : ℝ)..T,
        inner ℝ (deriv^[2] (euclideanCubicInTension τ T x₀ v₀ xT vT) t)
          (deriv (fun s ↦ euclideanCubicInTension (s / (1 - s)) T x₀ v₀ xT vT t) w) =
      (deriv (fun s ↦ s / (1 - s)) w / (2 * Real.sqrt τ)) *
        (euclideanCubicB3_exact τ_T 0 0 * inner ℝ c₁ c₁ +
          (euclideanCubicB3_exact τ_T 0 1 + euclideanCubicB3_exact τ_T 1 0) *
            inner ℝ c₁ c₂ +
          euclideanCubicB3_exact τ_T 1 1 * inner ℝ c₂ c₂) := by
  dsimp only
  have h1w : 0 < 1 - w := sub_pos.mpr hw.2
  let τ := w / (1 - w); have hτ : 0 < τ := div_pos hw.1 h1w
  let s := Real.sqrt τ; have hs : 0 < s := Real.sqrt_pos.mpr hτ
  let τ_T := s * T; have hu₀ : 0 < τ_T := mul_pos hs hT
  let b₁ := xT - x₀ - T • v₀; let b₂ := T • (vT - v₀)
  let c₁ := euclideanCubicCoeff1 τ T x₀ v₀ xT vT
  let c₂ := euclideanCubicCoeff2 τ T x₀ v₀ xT vT
  let M := (euclideanCubicMatrixA τ_T)⁻¹ * euclideanCubicMatrixADeriv τ_T
  have hc1_eq : coeffByU1 b₁ b₂ τ_T = c₁ := rfl
  have hc2_eq : coeffByU2 b₁ b₂ τ_T = c₂ := rfl
  have hdc1 : deriv (coeffByU1 b₁ b₂) τ_T = -(M 0 0 • c₁ + M 0 1 • c₂) :=
    (coeffByU_deriv hu₀ b₁ b₂).1.deriv
  have hdc2 : deriv (coeffByU2 b₁ b₂) τ_T = -(M 1 0 • c₁ + M 1 1 • c₂) :=
    (coeffByU_deriv hu₀ b₁ b₂).2.deriv
  have htau'_eq : deriv (fun r : ℝ ↦ r / (1 - r)) w = 1 / (1 - w) ^ 2 :=
    (hasDerivAt_tau_of_mem_Ioo hw).deriv
  have hu'_eq : deriv (fun r ↦ Real.sqrt (r / (1 - r)) * T) w =
      T / (2 * s * (1 - w) ^ 2) :=
    (hasDerivAt_u_of_mem_Ioo (T := T) hw).deriv
  have hcongr : (∫ t in (0 : ℝ)..T,
        inner ℝ (deriv^[2] (euclideanCubicInTension τ T x₀ v₀ xT vT) t)
          (deriv (fun r ↦ euclideanCubicInTension (r / (1 - r)) T x₀ v₀ xT vT t) w)) =
      (deriv (fun r : ℝ ↦ r / (1 - r)) w / 2) *
        ((∫ t in (0 : ℝ)..T, (s * t) * Real.sinh (s * t) * (Real.cosh (s * t) - 1)) *
            inner ℝ c₁ c₁ +
          (∫ t in (0 : ℝ)..T, (s * t) * Real.sinh (s * t) * Real.sinh (s * t)) *
            inner ℝ c₁ c₂ +
          (∫ t in (0 : ℝ)..T, (s * t) * Real.cosh (s * t) * (Real.cosh (s * t) - 1)) *
            inner ℝ c₂ c₁ +
          (∫ t in (0 : ℝ)..T, (s * t) * Real.cosh (s * t) * Real.sinh (s * t)) *
            inner ℝ c₂ c₂ +
          τ_T * (∫ t in (0 : ℝ)..T, Real.sinh (s * t) * (Real.sinh (s * t) - s * t)) *
            inner ℝ c₁ (deriv (coeffByU1 b₁ b₂) τ_T) +
          τ_T * (∫ t in (0 : ℝ)..T, Real.sinh (s * t) * (Real.cosh (s * t) - 1)) *
            inner ℝ c₁ (deriv (coeffByU2 b₁ b₂) τ_T) +
          τ_T * (∫ t in (0 : ℝ)..T, Real.cosh (s * t) * (Real.sinh (s * t) - s * t)) *
            inner ℝ c₂ (deriv (coeffByU1 b₁ b₂) τ_T) +
          τ_T * (∫ t in (0 : ℝ)..T, Real.cosh (s * t) * (Real.cosh (s * t) - 1)) *
            inner ℝ c₂ (deriv (coeffByU2 b₁ b₂) τ_T)) := by
    have hic : ∀ g : ℝ → ℝ, Continuous g → IntervalIntegrable g volume 0 T :=
      fun _ hg ↦ hg.intervalIntegrable 0 T
    simp only [mul_add, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_mul_const]
    repeat rw [← intervalIntegral.integral_add (hic _ (by fun_prop)) (hic _ (by fun_prop))]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [euclideanCubicInTension_deriv2_of_pos hτ, deriv_w_eq_smul_variationCurveU hT hw]
    dsimp [variationCurveU]
    have hst : τ_T * t / T = s * t := by
      dsimp [τ_T]; rw [mul_assoc, mul_comm T t, ← mul_assoc, mul_div_cancel_right₀ _ hT.ne']
    rw [hst, hc1_eq, hc2_eq, hu'_eq, htau'_eq]
    simp only [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, conj_trivial]
    have hs2 : s ^ 2 = τ := Real.sq_sqrt hτ.le
    have hfac1 : τ * (T / (2 * s * (1 - w) ^ 2) * (t / T)) =
        1 / (1 - w) ^ 2 / 2 * (s * t) := by
      rw [← hs2]; field_simp [hs.ne', h1w.ne', hT.ne']
    have hfac2 : τ * (T / (2 * s * (1 - w) ^ 2)) =
        1 / (1 - w) ^ 2 / 2 * τ_T := by
      dsimp [τ_T]; rw [← hs2]; field_simp [hs.ne', h1w.ne']
    calc _ = (τ * (T / (2 * s * (1 - w) ^ 2) * (t / T))) *
            (Real.sinh (s * t) * (Real.cosh (s * t) - 1) * inner ℝ c₁ c₁ +
              Real.sinh (s * t) * Real.sinh (s * t) * inner ℝ c₁ c₂ +
              Real.cosh (s * t) * (Real.cosh (s * t) - 1) * inner ℝ c₂ c₁ +
              Real.cosh (s * t) * Real.sinh (s * t) * inner ℝ c₂ c₂) +
          (τ * (T / (2 * s * (1 - w) ^ 2))) *
            (Real.sinh (s * t) * (Real.sinh (s * t) - s * t) *
                inner ℝ c₁ (deriv (coeffByU1 b₁ b₂) τ_T) +
              Real.sinh (s * t) * (Real.cosh (s * t) - 1) *
                inner ℝ c₁ (deriv (coeffByU2 b₁ b₂) τ_T) +
              Real.cosh (s * t) * (Real.sinh (s * t) - s * t) *
                inner ℝ c₂ (deriv (coeffByU1 b₁ b₂) τ_T) +
              Real.cosh (s * t) * (Real.cosh (s * t) - 1) *
                inner ℝ c₂ (deriv (coeffByU2 b₁ b₂) τ_T)) := by ring
      _ = _ := by rw [hfac1, hfac2]; ring
  rw [hcongr]
  have hb1_00 := integral_B1_entry hτ T 0 0
  have hb1_01 := integral_B1_entry hτ T 0 1
  have hb1_10 := integral_B1_entry hτ T 1 0
  have hb1_11 := integral_B1_entry hτ T 1 1
  have hb2_00 := integral_B2_entry hτ T 0 0
  have hb2_01 := integral_B2_entry hτ T 0 1
  have hb2_10 := integral_B2_entry hτ T 1 0
  have hb2_11 := integral_B2_entry hτ T 1 1
  simp only [↓reduceIte, one_ne_zero, Matrix.smul_apply,
    smul_eq_mul] at hb1_00 hb1_01 hb1_10 hb1_11 hb2_00 hb2_01 hb2_10 hb2_11
  rw [hb1_00, hb1_01, hb1_10, hb1_11, hb2_00, hb2_01, hb2_10, hb2_11, hdc1, hdc2]
  simp only [inner_neg_right, inner_add_right, inner_smul_right, real_inner_comm c₂ c₁]
  simp only [euclideanCubicB3_exact_def, Matrix.mul_assoc, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.mul_apply, Fin.sum_univ_two, smul_eq_mul]
  change (deriv (fun r ↦ r / (1 - r)) w / 2) * _ =
    (deriv (fun r ↦ r / (1 - r)) w / (2 * s)) * _
  have hdiv : deriv (fun r ↦ r / (1 - r)) w / (2 * s) =
      (deriv (fun r ↦ r / (1 - r)) w / 2) * (1 / s) := by
    field_simp [hs.ne']
  rw [hdiv, mul_assoc (deriv (fun r ↦ r / (1 - r)) w / 2)]
  refine congrArg (deriv (fun r ↦ r / (1 - r)) w / 2 * ·) ?_
  dsimp only [M, τ_T, c₁, c₂, s, τ]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, real_inner_comm
    (euclideanCubicCoeff2 (w / (1 - w)) T x₀ v₀ xT vT)
    (euclideanCubicCoeff1 (w / (1 - w)) T x₀ v₀ xT vT)]
  ring

end QuadraticIdentity

end ExactQuadraticForm

/-! ### Global positivity on `(0, 1)` and positive definiteness of `B₃` -/

section GlobalPositivity

section InnerSpacePositivity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem variationCurveU_boundary_and_ode {T : ℝ} (hT : 0 < T)
    {w : ℝ} (hw : w ∈ Ioo (0 : ℝ) 1) (x₀ v₀ xT vT : E) :
    let τ := w / (1 - w)
    let τ_T := Real.sqrt τ * T
    let b₁ := xT - x₀ - T • v₀
    let b₂ := T • (vT - v₀)
    let y : ℝ → E := fun t ↦
      deriv (fun s ↦ Real.sqrt (s / (1 - s)) * T) w • variationCurveU T b₁ b₂ τ_T t
    y 0 = 0 ∧ deriv y 0 = 0 ∧ y T = 0 ∧ deriv y T = 0 ∧
      ∀ t : ℝ, deriv^[4] y t - τ • deriv^[2] y t =
        deriv (fun s : ℝ ↦ s / (1 - s)) w •
          deriv^[2] (euclideanCubicInTension τ T x₀ v₀ xT vT) t := by
  dsimp only
  have h1w : 0 < 1 - w := sub_pos.mpr hw.2
  let τ := w / (1 - w); have hτ : 0 < τ := div_pos hw.1 h1w
  let s := Real.sqrt τ; have hs : 0 < s := Real.sqrt_pos.mpr hτ
  let τ_T := s * T; have hu₀ : 0 < τ_T := mul_pos hs hT
  let b₁ := xT - x₀ - T • v₀; let b₂ := T • (vT - v₀)
  let c₁ := coeffByU1 b₁ b₂ τ_T; let c₂ := coeffByU2 b₁ b₂ τ_T
  let c₁' := deriv (coeffByU1 b₁ b₂) τ_T; let c₂' := deriv (coeffByU2 b₁ b₂) τ_T
  let k := deriv (fun r ↦ Real.sqrt (r / (1 - r)) * T) w
  let y : ℝ → E := fun t ↦ k • variationCurveU T b₁ b₂ τ_T t
  have hy_eq : ∀ t : ℝ, y t =
      (k * (t / T) * (Real.cosh (s * t) - 1)) • c₁ +
      (k * (t / T) * Real.sinh (s * t)) • c₂ +
      (k * (Real.sinh (s * t) - s * t)) • c₁' +
      (k * (Real.cosh (s * t) - 1)) • c₂' := fun t ↦ by
    dsimp [y, variationCurveU, c₁, c₂, c₁', c₂']
    have hst : τ_T * t / T = s * t := by
      dsimp [τ_T]; rw [mul_assoc, mul_comm T t, ← mul_assoc, mul_div_cancel_right₀ _ hT.ne']
    rw [hst]; module
  have hd_t : ∀ t : ℝ, HasDerivAt (fun r ↦ r / T) (1 / T) t := fun t ↦
    ((hasDerivAt_id' t).div_const T).congr_deriv (by simp)
  have hd_sh : ∀ t : ℝ, HasDerivAt (fun r ↦ Real.sinh (s * r)) (s * Real.cosh (s * t)) t := fun t ↦
    ((Real.hasDerivAt_sinh (s * t)).comp t ((hasDerivAt_id' t).const_mul s)).congr_deriv (by ring)
  have hd_ch : ∀ t : ℝ, HasDerivAt (fun r ↦ Real.cosh (s * r)) (s * Real.sinh (s * t)) t := fun t ↦
    ((Real.hasDerivAt_cosh (s * t)).comp t ((hasDerivAt_id' t).const_mul s)).congr_deriv (by ring)
  have hy1 : deriv y = fun t ↦
      (k * ((1 / T) * (Real.cosh (s * t) - 1) + (t / T) * (s * Real.sinh (s * t)))) • c₁ +
      (k * ((1 / T) * Real.sinh (s * t) + (t / T) * (s * Real.cosh (s * t)))) • c₂ +
      (k * (s * (Real.cosh (s * t) - 1))) • c₁' +
      (k * (s * Real.sinh (s * t))) • c₂' := by
    funext t; rw [funext hy_eq]
    have h1 := (((hd_t t).const_mul k).mul ((hd_ch t).sub (hasDerivAt_const t (1 : ℝ)))).smul_const
      c₁
    have h2 := (((hd_t t).const_mul k).mul (hd_sh t)).smul_const c₂
    have h3 := (((hd_sh t).sub ((hasDerivAt_id' t).const_mul s)).const_mul k).smul_const c₁'
    have h4 := (((hd_ch t).sub (hasDerivAt_const t (1 : ℝ))).const_mul k).smul_const c₂'
    refine (((h1.add h2).add h3).add h4).deriv.trans ?_
    simp only [Pi.sub_apply, sub_zero, mul_one]
    module
  have hy2 : deriv^[2] y = fun t ↦
      (k * (2 * (s / T) * Real.sinh (s * t) + τ * (t / T) * Real.cosh (s * t))) • c₁ +
      (k * (2 * (s / T) * Real.cosh (s * t) + τ * (t / T) * Real.sinh (s * t))) • c₂ +
      (k * (τ * Real.sinh (s * t))) • c₁' +
      (k * (τ * Real.cosh (s * t))) • c₂' := by
    funext t; rw [Function.iterate_succ_apply', Function.iterate_one, hy1]
    have hs2 : s ^ 2 = τ := Real.sq_sqrt hτ.le
    have h1 := (((((hd_ch t).sub (hasDerivAt_const t (1 : ℝ))).const_mul (1 / T)).add
      ((hd_t t).mul ((hd_sh t).const_mul s))).const_mul k).smul_const c₁
    have h2 := ((((hd_sh t).const_mul (1 / T)).add
      ((hd_t t).mul ((hd_ch t).const_mul s))).const_mul k).smul_const c₂
    have h3 := ((((hd_ch t).sub (hasDerivAt_const t (1 : ℝ))).const_mul s).const_mul
      k).smul_const c₁'
    have h4 := (((hd_sh t).const_mul s).const_mul k).smul_const c₂'
    refine (((h1.add h2).add h3).add h4).deriv.trans ?_
    simp only [sub_zero]
    have halg1 : k * (1 / T * (s * Real.sinh (s * t)) +
        (1 / T * (s * Real.sinh (s * t)) + t / T * (s * (s * Real.cosh (s * t))))) =
        k * (2 * (s / T) * Real.sinh (s * t) + τ * (t / T) * Real.cosh (s * t)) := by
      rw [← hs2]; ring
    have halg2 : k * (1 / T * (s * Real.cosh (s * t)) +
        (1 / T * (s * Real.cosh (s * t)) + t / T * (s * (s * Real.sinh (s * t))))) =
        k * (2 * (s / T) * Real.cosh (s * t) + τ * (t / T) * Real.sinh (s * t)) := by
      rw [← hs2]; ring
    have halg3 : k * (s * (s * Real.sinh (s * t))) = k * (τ * Real.sinh (s * t)) := by
      rw [← hs2]; ring
    have halg4 : k * (s * (s * Real.cosh (s * t))) = k * (τ * Real.cosh (s * t)) := by
      rw [← hs2]; ring
    rw [halg1, halg2, halg3, halg4]
  have hy3 : deriv^[3] y = fun t ↦
      (k * (3 * (τ / T) * Real.cosh (s * t) + τ * s * (t / T) * Real.sinh (s * t))) • c₁ +
      (k * (3 * (τ / T) * Real.sinh (s * t) + τ * s * (t / T) * Real.cosh (s * t))) • c₂ +
      (k * (τ * s * Real.cosh (s * t))) • c₁' +
      (k * (τ * s * Real.sinh (s * t))) • c₂' := by
    funext t; rw [show (3 : ℕ) = 2 + 1 from rfl, Function.iterate_succ_apply', hy2]
    have hs2 : s ^ 2 = τ := Real.sq_sqrt hτ.le
    have h1 := ((((hd_sh t).const_mul (2 * (s / T))).add
      (((hd_t t).const_mul τ).mul (hd_ch t))).const_mul k).smul_const c₁
    have h2 := ((((hd_ch t).const_mul (2 * (s / T))).add
      (((hd_t t).const_mul τ).mul (hd_sh t))).const_mul k).smul_const c₂
    have h3 := (((hd_sh t).const_mul τ).const_mul k).smul_const c₁'
    have h4 := (((hd_ch t).const_mul τ).const_mul k).smul_const c₂'
    refine (((h1.add h2).add h3).add h4).deriv.trans ?_
    have halg1 : k * (2 * (s / T) * (s * Real.cosh (s * t)) +
        (τ * (1 / T) * Real.cosh (s * t) + τ * (t / T) * (s * Real.sinh (s * t)))) =
        k * (3 * (τ / T) * Real.cosh (s * t) + τ * s * (t / T) * Real.sinh (s * t)) := by
      rw [← hs2]; ring
    have halg2 : k * (2 * (s / T) * (s * Real.sinh (s * t)) +
        (τ * (1 / T) * Real.sinh (s * t) + τ * (t / T) * (s * Real.cosh (s * t)))) =
        k * (3 * (τ / T) * Real.sinh (s * t) + τ * s * (t / T) * Real.cosh (s * t)) := by
      rw [← hs2]; ring
    rw [halg1, halg2]; module
  have hy4 : deriv^[4] y = fun t ↦
      (k * (4 * (τ * s / T) * Real.sinh (s * t) + τ ^ 2 * (t / T) * Real.cosh (s * t))) • c₁ +
      (k * (4 * (τ * s / T) * Real.cosh (s * t) + τ ^ 2 * (t / T) * Real.sinh (s * t))) • c₂ +
      (k * (τ ^ 2 * Real.sinh (s * t))) • c₁' +
      (k * (τ ^ 2 * Real.cosh (s * t))) • c₂' := by
    funext t; rw [show (4 : ℕ) = 3 + 1 from rfl, Function.iterate_succ_apply', hy3]
    have hs2 : s ^ 2 = τ := Real.sq_sqrt hτ.le
    have h1 := ((((hd_ch t).const_mul (3 * (τ / T))).add
      (((hd_t t).const_mul (τ * s)).mul (hd_sh t))).const_mul k).smul_const c₁
    have h2 := ((((hd_sh t).const_mul (3 * (τ / T))).add
      (((hd_t t).const_mul (τ * s)).mul (hd_ch t))).const_mul k).smul_const c₂
    have h3 := (((hd_ch t).const_mul (τ * s)).const_mul k).smul_const c₁'
    have h4 := (((hd_sh t).const_mul (τ * s)).const_mul k).smul_const c₂'
    refine (((h1.add h2).add h3).add h4).deriv.trans ?_
    have halg1 : k * (3 * (τ / T) * (s * Real.sinh (s * t)) +
        (τ * s * (1 / T) * Real.sinh (s * t) + τ * s * (t / T) * (s * Real.cosh (s * t)))) =
        k * (4 * (τ * s / T) * Real.sinh (s * t) + τ ^ 2 * (t / T) * Real.cosh (s * t)) := by
      rw [← hs2]; ring
    have halg2 : k * (3 * (τ / T) * (s * Real.cosh (s * t)) +
        (τ * s * (1 / T) * Real.cosh (s * t) + τ * s * (t / T) * (s * Real.sinh (s * t)))) =
        k * (4 * (τ * s / T) * Real.cosh (s * t) + τ ^ 2 * (t / T) * Real.sinh (s * t)) := by
      rw [← hs2]; ring
    have halg3 : k * (τ * s * (s * Real.sinh (s * t))) = k * (τ ^ 2 * Real.sinh (s * t)) := by
      rw [← hs2]; ring
    have halg4 : k * (τ * s * (s * Real.cosh (s * t))) = k * (τ ^ 2 * Real.cosh (s * t)) := by
      rw [← hs2]; ring
    rw [halg1, halg2, halg3, halg4]
  have hy0 : y 0 = 0 := by simp [hy_eq]
  have hdy0 : deriv y 0 = 0 := by simp [hy1]
  have hrow0 : (Real.cosh τ_T - 1) • c₁ + Real.sinh τ_T • c₂ +
      (Real.sinh τ_T - τ_T) • c₁' + (Real.cosh τ_T - 1) • c₂' = 0 := by
    have hd := ((hasDerivAt_euclideanCubicMatrixA_entry τ_T 0 0).smul
      (coeffByU_deriv hu₀ b₁ b₂).1.differentiableAt.hasDerivAt).add
      ((hasDerivAt_euclideanCubicMatrixA_entry τ_T 0 1).smul
        (coeffByU_deriv hu₀ b₁ b₂).2.differentiableAt.hasDerivAt)
    have hev : ((fun u ↦ euclideanCubicMatrixA u 0 0) • coeffByU1 b₁ b₂ +
        (fun u ↦ euclideanCubicMatrixA u 0 1) • coeffByU2 b₁ b₂) =ᶠ[𝓝 τ_T] fun _ ↦ b₁ :=
      eventuallyEq_of_mem (Ioi_mem_nhds hu₀) fun r hr ↦ (coeffByU_system hr b₁ b₂).1
    have h0 := hd.deriv
    rw [hev.deriv_eq, deriv_const] at h0
    simp only [euclideanCubicMatrixA_def, euclideanCubicMatrixADeriv, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0
    dsimp only [c₁, c₂, c₁', c₂']
    rw [h0]
    abel
  have hrow1 : (Real.cosh τ_T - 1 + τ_T * Real.sinh τ_T) • c₁ +
      (Real.sinh τ_T + τ_T * Real.cosh τ_T) • c₂ +
      (τ_T * (Real.cosh τ_T - 1)) • c₁' + (τ_T * Real.sinh τ_T) • c₂' = 0 := by
    have hd := ((hasDerivAt_euclideanCubicMatrixA_entry τ_T 1 0).smul
      (coeffByU_deriv hu₀ b₁ b₂).1.differentiableAt.hasDerivAt).add
      ((hasDerivAt_euclideanCubicMatrixA_entry τ_T 1 1).smul
        (coeffByU_deriv hu₀ b₁ b₂).2.differentiableAt.hasDerivAt)
    have hev : ((fun u ↦ euclideanCubicMatrixA u 1 0) • coeffByU1 b₁ b₂ +
        (fun u ↦ euclideanCubicMatrixA u 1 1) • coeffByU2 b₁ b₂) =ᶠ[𝓝 τ_T] fun _ ↦ b₂ :=
      eventuallyEq_of_mem (Ioi_mem_nhds hu₀) fun r hr ↦ (coeffByU_system hr b₁ b₂).2
    have h0 := hd.deriv
    rw [hev.deriv_eq, deriv_const] at h0
    simp only [euclideanCubicMatrixA_def, euclideanCubicMatrixADeriv, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0
    dsimp only [c₁, c₂, c₁', c₂']
    rw [h0]
    abel
  have hyT : y T = 0 := by
    rw [hy_eq, div_self hT.ne', show s * T = τ_T from rfl]
    calc _ = k • ((Real.cosh τ_T - 1) • c₁ + Real.sinh τ_T • c₂ +
          (Real.sinh τ_T - τ_T) • c₁' + (Real.cosh τ_T - 1) • c₂') := by module
      _ = 0 := by rw [hrow0, smul_zero]
  have hdyT : deriv y T = 0 := by
    rw [hy1]
    dsimp only
    rw [div_self hT.ne', show s * T = τ_T from rfl]
    have hsT : s = τ_T / T := by dsimp [τ_T]; field_simp [hT.ne']
    calc _ = (k / T) • ((Real.cosh τ_T - 1 + τ_T * Real.sinh τ_T) • c₁ +
          (Real.sinh τ_T + τ_T * Real.cosh τ_T) • c₂ +
          (τ_T * (Real.cosh τ_T - 1)) • c₁' + (τ_T * Real.sinh τ_T) • c₂') := by
          rw [hsT]; module
      _ = 0 := by rw [hrow1, smul_zero]
  refine ⟨hy0, hdy0, hyT, hdyT, fun t ↦ ?_⟩
  rw [hy4, hy2, euclideanCubicInTension_deriv2_of_pos hτ]
  have hk_eq : 2 * k * (τ * s / T) = deriv (fun r : ℝ ↦ r / (1 - r)) w * τ := by
    dsimp [k]; rw [(hasDerivAt_u_of_mem_Ioo (T := T) hw).deriv,
      (hasDerivAt_tau_of_mem_Ioo hw).deriv]
    have hs_eq : Real.sqrt (w / (1 - w)) = s := rfl
    have hs2 : s ^ 2 = τ := Real.sq_sqrt hτ.le
    rw [hs_eq, ← hs2]; field_simp [hs.ne', h1w.ne', hT.ne']
  calc _ = ((2 * k * (τ * s / T)) * Real.sinh (s * t)) • c₁ +
        ((2 * k * (τ * s / T)) * Real.cosh (s * t)) • c₂ := by module
    _ = deriv (fun r : ℝ ↦ r / (1 - r)) w •
        ((τ * Real.sinh (s * t)) • euclideanCubicCoeff1 τ T x₀ v₀ xT vT +
          (τ * Real.cosh (s * t)) • euclideanCubicCoeff2 τ T x₀ v₀ xT vT) := by
        rw [hk_eq]
        have hc1_def : c₁ = euclideanCubicCoeff1 τ T x₀ v₀ xT vT := rfl
        have hc2_def : c₂ = euclideanCubicCoeff2 τ T x₀ v₀ xT vT := rfl
        rw [hc1_def, hc2_def]
        module

/-- **Global positivity on all `w ∈ (0, 1)`**: for ANY time horizon `T > 0`, ANY weight
`w ∈ (0, 1)`, and ANY non-degenerate clamped boundary data
`(xT - x₀ - T • v₀, T • (vT - v₀)) ≠ (0, 0)`, the weighted-sum convexity integral
`∫₀ᵀ ⟪\ddot{x}(t, w), x'(t, w)⟫ dt` is strictly positive. -/
theorem euclideanCubic_integral_inner_pos_of_mem_Ioo
    {T : ℝ} (hT : 0 < T) {w : ℝ} (hw : w ∈ Ioo (0 : ℝ) 1)
    {x₀ v₀ xT vT : E} (hb : (xT - x₀ - T • v₀, T • (vT - v₀)) ≠ (0, 0)) :
    0 < ∫ t in (0 : ℝ)..T,
      inner ℝ (deriv^[2] (euclideanCubicInTension (w / (1 - w)) T x₀ v₀ xT vT) t)
        (deriv (fun s ↦ euclideanCubicInTension (s / (1 - s)) T x₀ v₀ xT vT t) w) := by
  have h1w : 0 < 1 - w := sub_pos.mpr hw.2
  let τ := w / (1 - w); have hτ : 0 < τ := div_pos hw.1 h1w
  let τ' := deriv (fun s : ℝ ↦ s / (1 - s)) w
  have hτ' : 0 < τ' := by
    dsimp [τ']; rw [(hasDerivAt_tau_of_mem_Ioo hw).deriv]; positivity
  let b₁ := xT - x₀ - T • v₀; let b₂ := T • (vT - v₀)
  let τ_T := Real.sqrt τ * T
  let y : ℝ → E := fun t ↦
    deriv (fun s ↦ Real.sqrt (s / (1 - s)) * T) w • variationCurveU T b₁ b₂ τ_T t
  have hy_congr : (∫ t in (0 : ℝ)..T,
        inner ℝ (deriv^[2] (euclideanCubicInTension τ T x₀ v₀ xT vT) t)
          (deriv (fun s ↦ euclideanCubicInTension (s / (1 - s)) T x₀ v₀ xT vT t) w)) =
      ∫ t in (0 : ℝ)..T,
        inner ℝ (deriv^[2] (euclideanCubicInTension τ T x₀ v₀ xT vT) t) (y t) :=
    intervalIntegral.integral_congr fun t _ ↦ by
      rw [deriv_w_eq_smul_variationCurveU hT hw x₀ v₀ xT vT t]
  rw [hy_congr]
  obtain ⟨hy0, hdy0, hyT, hdyT, hode⟩ := variationCurveU_boundary_and_ode hT hw x₀ v₀ xT vT
  change y 0 = 0 at hy0; change deriv y 0 = 0 at hdy0
  change y T = 0 at hyT; change deriv y T = 0 at hdyT
  change ∀ t, deriv^[4] y t - τ • deriv^[2] y t =
    τ' • deriv^[2] (euclideanCubicInTension τ T x₀ v₀ xT vT) t at hode
  have hy_cd : ContDiff ℝ ∞ y := by
    dsimp [y, variationCurveU]; fun_prop
  have hy_d : ∀ k : ℕ, Differentiable ℝ (deriv^[k] y) := fun k ↦
    (hy_cd.iterate_deriv k).differentiable (by simp)
  have hy_c : ∀ k : ℕ, Continuous (deriv^[k] y) := fun k ↦ (hy_d k).continuous
  have hc0 : Continuous y := hy_c 0
  have hc1 : Continuous (deriv y) := by simpa [Function.iterate_one] using hy_c 1
  have hc2 : Continuous (deriv^[2] y) := hy_c 2
  have hc3 : Continuous (deriv^[3] y) := hy_c 3
  have hc4 : Continuous (deriv^[4] y) := hy_c 4
  have h_ibp1 : (∫ t in (0 : ℝ)..T, inner ℝ (deriv^[2] y t) (y t)) =
      -∫ t in (0 : ℝ)..T, ‖deriv y t‖ ^ 2 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t ↦ inner ℝ (deriv y t) (y t))
      (f' := fun t ↦ inner ℝ (deriv^[2] y t) (y t) + ‖deriv y t‖ ^ 2)
      (fun t _ ↦ by
        have hd1 : HasDerivAt (deriv y) (deriv^[2] y t) t := by
          simpa [Function.iterate_succ_apply', Function.iterate_one] using (hy_d 1 t).hasDerivAt
        have hd2 : HasDerivAt y (deriv y t) t := (hy_d 0 t).hasDerivAt
        exact (hd1.inner (𝕜 := ℝ) hd2).congr_deriv (by
          rw [real_inner_self_eq_norm_sq, add_comm]))
      (((hc2.inner hc0).add (hc1.norm.pow 2)).intervalIntegrable 0 T)
    rw [hyT, hy0, inner_zero_right, inner_zero_right, sub_self] at hftc
    have hi1 : IntervalIntegrable (fun t ↦ inner ℝ (deriv^[2] y t) (y t)) volume 0 T :=
      (hc2.inner hc0).intervalIntegrable 0 T
    have hi2 : IntervalIntegrable (fun t ↦ ‖deriv y t‖ ^ 2) volume 0 T :=
      (hc1.norm.pow 2).intervalIntegrable 0 T
    rw [intervalIntegral.integral_add hi1 hi2] at hftc
    linarith
  have h_ibp2 : (∫ t in (0 : ℝ)..T, inner ℝ (deriv^[4] y t) (y t)) =
      ∫ t in (0 : ℝ)..T, ‖deriv^[2] y t‖ ^ 2 := by
    have hftc1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t ↦ inner ℝ (deriv^[3] y t) (y t))
      (f' := fun t ↦ inner ℝ (deriv^[4] y t) (y t) + inner ℝ (deriv^[3] y t) (deriv y t))
      (fun t _ ↦ by
        have hd1 : HasDerivAt (deriv^[3] y) (deriv^[4] y t) t := by
          simpa [show (4 : ℕ) = 3 + 1 from rfl, Function.iterate_succ_apply'] using
            (hy_d 3 t).hasDerivAt
        have hd2 : HasDerivAt y (deriv y t) t := (hy_d 0 t).hasDerivAt
        exact (hd1.inner (𝕜 := ℝ) hd2).congr_deriv (add_comm _ _))
      (((hc4.inner hc0).add (hc3.inner hc1)).intervalIntegrable 0 T)
    rw [hyT, hy0, inner_zero_right, inner_zero_right, sub_self] at hftc1
    have hi40 : IntervalIntegrable (fun t ↦ inner ℝ (deriv^[4] y t) (y t)) volume 0 T :=
      (hc4.inner hc0).intervalIntegrable 0 T
    have hi31 : IntervalIntegrable (fun t ↦ inner ℝ (deriv^[3] y t) (deriv y t)) volume 0 T :=
      (hc3.inner hc1).intervalIntegrable 0 T
    rw [intervalIntegral.integral_add hi40 hi31] at hftc1
    have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t ↦ inner ℝ (deriv^[2] y t) (deriv y t))
      (f' := fun t ↦ inner ℝ (deriv^[3] y t) (deriv y t) + ‖deriv^[2] y t‖ ^ 2)
      (fun t _ ↦ by
        have hd1 : HasDerivAt (deriv^[2] y) (deriv^[3] y t) t := by
          simpa [show (3 : ℕ) = 2 + 1 from rfl, Function.iterate_succ_apply'] using
            (hy_d 2 t).hasDerivAt
        have hd2 : HasDerivAt (deriv y) (deriv^[2] y t) t := by
          simpa [Function.iterate_succ_apply', Function.iterate_one] using (hy_d 1 t).hasDerivAt
        exact (hd1.inner (𝕜 := ℝ) hd2).congr_deriv (by
          rw [real_inner_self_eq_norm_sq, add_comm]))
      (((hc3.inner hc1).add (hc2.norm.pow 2)).intervalIntegrable 0 T)
    rw [hdyT, hdy0, inner_zero_right, inner_zero_right, sub_self] at hftc2
    have hi22 : IntervalIntegrable (fun t ↦ ‖deriv^[2] y t‖ ^ 2) volume 0 T :=
      (hc2.norm.pow 2).intervalIntegrable 0 T
    rw [intervalIntegral.integral_add hi31 hi22] at hftc2
    linarith
  have h_energy_id :
      τ' * ∫ t in (0 : ℝ)..T,
        inner ℝ (deriv^[2] (euclideanCubicInTension τ T x₀ v₀ xT vT) t) (y t) =
        (∫ t in (0 : ℝ)..T, ‖deriv^[2] y t‖ ^ 2) + τ * ∫ t in (0 : ℝ)..T, ‖deriv y t‖ ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    have hcongr : (∫ t in (0 : ℝ)..T,
          τ' * inner ℝ (deriv^[2] (euclideanCubicInTension τ T x₀ v₀ xT vT) t) (y t)) =
        ∫ t in (0 : ℝ)..T, (inner ℝ (deriv^[4] y t) (y t) - τ * inner ℝ (deriv^[2] y t) (y t)) :=
      intervalIntegral.integral_congr fun t _ ↦ by
        rw [← real_inner_smul_left, ← hode t, inner_sub_left, real_inner_smul_left]
    have hi40 : IntervalIntegrable (fun t ↦ inner ℝ (deriv^[4] y t) (y t)) volume 0 T :=
      (hc4.inner hc0).intervalIntegrable 0 T
    have hi20 : IntervalIntegrable (fun t ↦ inner ℝ (deriv^[2] y t) (y t)) volume 0 T :=
      (hc2.inner hc0).intervalIntegrable 0 T
    rw [hcongr, intervalIntegral.integral_sub hi40 (hi20.const_mul τ),
      intervalIntegral.integral_const_mul, h_ibp2, h_ibp1]
    ring
  have hnn1 : 0 ≤ ∫ t in (0 : ℝ)..T, ‖deriv^[2] y t‖ ^ 2 :=
    intervalIntegral.integral_nonneg hT.le fun _ _ ↦ sq_nonneg _
  have hnn2 : 0 ≤ ∫ t in (0 : ℝ)..T, ‖deriv y t‖ ^ 2 :=
    intervalIntegral.integral_nonneg hT.le fun _ _ ↦ sq_nonneg _
  by_contra hle; push Not at hle
  have hprod_le :
      τ' * ∫ t in (0 : ℝ)..T,
        inner ℝ (deriv^[2] (euclideanCubicInTension τ T x₀ v₀ xT vT) t) (y t) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hτ'.le hle
  have hdy_int_zero : ∫ t in (0 : ℝ)..T, ‖deriv y t‖ ^ 2 = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right (by linarith [h_energy_id, hnn1, hprod_le]) hτ) hnn2
  have hdy_zero_on : ∀ t ∈ Icc (0 : ℝ) T, deriv y t = 0 := by
    have hcont : ContinuousOn (fun t ↦ ‖deriv y t‖ ^ 2) (Icc 0 T) := (hc1.norm.pow 2).continuousOn
    rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo] at hdy_int_zero
    have hae := (setIntegral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self)).mp hdy_int_zero
    intro t ht
    have heq := Measure.eqOn_open_of_ae_eq hae isOpen_Ioo (hcont.mono Ioo_subset_Icc_self)
      continuousOn_const
    have hsq : ‖deriv y t‖ ^ 2 = 0 := by
      by_cases ht0 : t = 0
      · subst ht0; rw [hdy0]; simp
      · by_cases htT : t = T
        · subst htT; rw [hdyT]; simp
        · exact heq ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 htT⟩
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have hy_zero_on : ∀ t ∈ Icc (0 : ℝ) T, y t = 0 := by
    have hy_d0 : Differentiable ℝ y := hy_d 0
    intro t ht
    have hconst := (convex_Icc (0 : ℝ) T).is_const_of_fderivWithin_eq_zero (f := y)
      (fun r _ ↦ (hy_d0 r).differentiableWithinAt)
      (fun r hr ↦ by
        rw [(hy_d0 r).hasFDerivAt.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc hT r hr)]
        have hd0 : HasDerivAt y 0 r := hdy_zero_on r hr ▸ (hy_d0 r).hasDerivAt
        rw [hd0.hasFDerivAt.fderiv]; ext; simp)
      ht ⟨le_rfl, hT.le⟩
    rw [hconst, hy0]
  let tmid : ℝ := T / 2
  have htmid_mem : tmid ∈ Ioo (0 : ℝ) T := ⟨half_pos hT, half_lt_self hT⟩
  have hiter_zero : ∀ k : ℕ, ∀ t ∈ Ioo (0 : ℝ) T, deriv^[k] y t = 0 := by
    intro k
    induction k with
    | zero => exact fun t ht ↦ hy_zero_on t (Ioo_subset_Icc_self ht)
    | succ k ih =>
      intro t ht
      rw [Function.iterate_succ_apply']
      exact (eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) ih).deriv_eq.trans (deriv_const t 0)
  have hx2_ev : deriv^[2] (euclideanCubicInTension τ T x₀ v₀ xT vT) =ᶠ[𝓝 tmid] fun _ ↦ (0 : E) := by
    filter_upwards [isOpen_Ioo.mem_nhds htmid_mem] with t ht
    have h2 : deriv^[2] y t = 0 := hiter_zero 2 t ht
    have h4 : deriv^[4] y t = 0 := hiter_zero 4 t ht
    have hode_t := hode t
    rw [h4, h2, smul_zero, sub_self] at hode_t
    exact smul_right_injective E hτ'.ne' (hode_t.symm.trans (smul_zero τ').symm)
  let s := Real.sqrt τ; have hs : 0 < s := Real.sqrt_pos.mpr hτ
  let c₁ := euclideanCubicCoeff1 τ T x₀ v₀ xT vT; let c₂ := euclideanCubicCoeff2 τ T x₀ v₀ xT vT
  have hx2_tmid : (τ * Real.sinh (s * tmid)) • c₁ + (τ * Real.cosh (s * tmid)) • c₂ = 0 := by
    rw [← euclideanCubicInTension_deriv2_of_pos hτ]
    exact hx2_ev.self_of_nhds
  have hx3_tmid : (τ * s * Real.cosh (s * tmid)) • c₁ + (τ * s * Real.sinh (s * tmid)) • c₂ =
    0 := by
    have hd_sh : HasDerivAt (fun r ↦ Real.sinh (s * r)) (s * Real.cosh (s * tmid)) tmid :=
      ((Real.hasDerivAt_sinh (s * tmid)).comp tmid
        ((hasDerivAt_id' tmid).const_mul s)).congr_deriv (by ring)
    have hd_ch : HasDerivAt (fun r ↦ Real.cosh (s * r)) (s * Real.sinh (s * tmid)) tmid :=
      ((Real.hasDerivAt_cosh (s * tmid)).comp tmid
        ((hasDerivAt_id' tmid).const_mul s)).congr_deriv (by ring)
    have hd3 := (((hd_sh.const_mul τ).smul_const c₁).add
      ((hd_ch.const_mul τ).smul_const c₂)).deriv
    change deriv (fun r ↦ (τ * Real.sinh (s * r)) • c₁ + (τ * Real.cosh (s * r)) • c₂) tmid =
      (τ * (s * Real.cosh (s * tmid))) • c₁ + (τ * (s * Real.sinh (s * tmid))) • c₂ at hd3
    have hev3 : (fun r ↦ (τ * Real.sinh (s * r)) • c₁ + (τ * Real.cosh (s * r)) • c₂) =ᶠ[𝓝 tmid]
        fun _ ↦ (0 : E) := by
      filter_upwards [hx2_ev] with r hr
      rw [← euclideanCubicInTension_deriv2_of_pos hτ]; exact hr
    rw [hev3.deriv_eq, deriv_const] at hd3
    have h3eq : (τ * s * Real.cosh (s * tmid)) • c₁ + (τ * s * Real.sinh (s * tmid)) • c₂ =
        (τ * (s * Real.cosh (s * tmid))) • c₁ + (τ * (s * Real.sinh (s * tmid))) • c₂ := by
      simp only [mul_assoc]
    rw [h3eq, ← hd3]
  have hc1_zero : c₁ = 0 := by
    have hcomb := congrArg₂ (· - ·)
      (congrArg (Real.sinh (s * tmid) • ·) hx3_tmid)
      (congrArg ((s * Real.cosh (s * tmid)) • ·) hx2_tmid)
    simp only [smul_add, smul_smul, smul_zero, sub_self] at hcomb
    have hcoef1 : Real.sinh (s * tmid) * (τ * s * Real.cosh (s * tmid)) -
        s * Real.cosh (s * tmid) * (τ * Real.sinh (s * tmid)) = 0 := by ring
    have hcoef2 : Real.sinh (s * tmid) * (τ * s * Real.sinh (s * tmid)) -
        s * Real.cosh (s * tmid) * (τ * Real.cosh (s * tmid)) = -(τ * s) := by
      linear_combination -(τ * s) * Real.cosh_sq_sub_sinh_sq (s * tmid)
    have hlin : (-(τ * s)) • c₂ = 0 := by
      calc (-(τ * s)) • c₂
          = (Real.sinh (s * tmid) * (τ * s * Real.cosh (s * tmid)) -
              s * Real.cosh (s * tmid) * (τ * Real.sinh (s * tmid))) • c₁ +
            (Real.sinh (s * tmid) * (τ * s * Real.sinh (s * tmid)) -
              s * Real.cosh (s * tmid) * (τ * Real.cosh (s * tmid))) • c₂ := by
            rw [hcoef1, hcoef2, zero_smul, zero_add]
        _ = _ := by module
        _ = 0 := hcomb
    have hc2_zero : c₂ = 0 :=
      smul_right_injective E (neg_ne_zero.mpr (mul_ne_zero hτ.ne' hs.ne'))
        (hlin.trans (smul_zero _).symm)
    rw [hc2_zero, smul_zero, add_zero] at hx2_tmid
    exact smul_right_injective E
      (mul_ne_zero hτ.ne' (Real.sinh_ne_zero.mpr (mul_pos hs htmid_mem.1).ne'))
      (hx2_tmid.trans (smul_zero _).symm)
  have hc2_zero : c₂ = 0 := by
    rw [hc1_zero, smul_zero, zero_add] at hx2_tmid
    exact smul_right_injective E (mul_ne_zero hτ.ne' (Real.cosh_pos _).ne')
      (hx2_tmid.trans (smul_zero _).symm)
  have hu₀ : 0 < s * T := mul_pos hs hT
  have hsys := coeffByU_system hu₀ b₁ b₂
  have hc1_u : coeffByU1 b₁ b₂ (s * T) = 0 := hc1_zero
  have hc2_u : coeffByU2 b₁ b₂ (s * T) = 0 := hc2_zero
  simp only [hc1_u, hc2_u, smul_zero, add_zero] at hsys
  exact hb (Prod.ext hsys.1.symm hsys.2.symm)

end InnerSpacePositivity

/-- **Positive definiteness of `B₃(τ_T)`**: for every `τ_T > 0` and every nonzero vector
`c : Fin 2 → ℝ`, the quadratic form `cᵀ B₃(τ_T) c` is strictly positive. -/
theorem euclideanCubicB3_exact_posDef {τ_T : ℝ} (hu : 0 < τ_T)
    {c : Fin 2 → ℝ} (hc : c ≠ 0) :
    0 < ∑ i : Fin 2, ∑ j : Fin 2, c i * euclideanCubicB3_exact τ_T i j * c j := by
  let w : ℝ := τ_T ^ 2 / (τ_T ^ 2 + 1)
  have h1w_eq : 1 - w = 1 / (τ_T ^ 2 + 1) := by dsimp [w]; field_simp; ring
  have hw : w ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos (sq_pos_of_pos hu) (by positivity), sub_pos.mp (by rw [h1w_eq]; positivity)⟩
  have htau_eq : w / (1 - w) = τ_T ^ 2 := by rw [h1w_eq]; dsimp [w]; field_simp
  have hs_eq : Real.sqrt (w / (1 - w)) = τ_T := by rw [htau_eq, Real.sqrt_sq hu.le]
  have hu_eq : Real.sqrt (w / (1 - w)) * 1 = τ_T := by rw [hs_eq, mul_one]
  let xT : ℝ := euclideanCubicMatrixA τ_T 0 0 * c 0 + euclideanCubicMatrixA τ_T 0 1 * c 1
  let vT : ℝ := euclideanCubicMatrixA τ_T 1 0 * c 0 + euclideanCubicMatrixA τ_T 1 1 * c 1
  have hc1_eq : euclideanCubicCoeff1 (w / (1 - w)) 1 0 0 xT vT = c 0 := by
    rw [euclideanCubicCoeff1_def]
    dsimp only [xT, vT]
    rw [euclideanCubicMatrixA_def, hu_eq, smul_eq_mul,
      inv_mul_eq_iff_eq_mul₀ (euclideanCubicDet_neg hu).ne]
    simp only [sub_zero, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [euclideanCubicDet_def, euclideanCubicDetTilde_def]
    linear_combination (-τ_T * c 0) * Real.cosh_sq_sub_sinh_sq τ_T
  have hc2_eq : euclideanCubicCoeff2 (w / (1 - w)) 1 0 0 xT vT = c 1 := by
    rw [euclideanCubicCoeff2_def]
    dsimp only [xT, vT]
    rw [euclideanCubicMatrixA_def, hu_eq, smul_eq_mul,
      inv_mul_eq_iff_eq_mul₀ (euclideanCubicDet_neg hu).ne]
    simp only [sub_zero, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [euclideanCubicDet_def, euclideanCubicDetTilde_def]
    linear_combination (-τ_T * c 1) * Real.cosh_sq_sub_sinh_sq τ_T
  have hb : (xT - (0 : ℝ) - (1 : ℝ) • (0 : ℝ), (1 : ℝ) • (vT - (0 : ℝ))) ≠ (0, 0) := by
    intro h
    have hxT0 : xT = 0 := by simpa using (Prod.mk.inj h).1
    have hvT0 : vT = 0 := by simpa using (Prod.mk.inj h).2
    have hc0 : c 0 = 0 := by rw [← hc1_eq]; simp [euclideanCubicCoeff1_def, hxT0, hvT0]
    have hc1 : c 1 = 0 := by rw [← hc2_eq]; simp [euclideanCubicCoeff2_def, hxT0, hvT0]
    exact hc (funext fun i ↦ by fin_cases i <;> assumption)
  have hpos := euclideanCubic_integral_inner_pos_of_mem_Ioo (E := ℝ) zero_lt_one hw hb
  rw [integral_inner_deriv2_deriv_w_eq_B3_exact zero_lt_one hw (0 : ℝ) 0 xT vT] at hpos
  rw [hu_eq, hs_eq, hc1_eq, hc2_eq] at hpos
  have hτ'_pos : 0 < deriv (fun s : ℝ ↦ s / (1 - s)) w / (2 * τ_T) := by
    have h1w : 0 < 1 - w := sub_pos.mpr hw.2
    rw [(hasDerivAt_tau_of_mem_Ioo hw).deriv]; positivity
  have hquad_pos : 0 < euclideanCubicB3_exact τ_T 0 0 * inner ℝ (c 0) (c 0) +
      (euclideanCubicB3_exact τ_T 0 1 + euclideanCubicB3_exact τ_T 1 0) * inner ℝ (c 0) (c 1) +
      euclideanCubicB3_exact τ_T 1 1 * inner ℝ (c 1) (c 1) :=
    (mul_pos_iff_of_pos_left hτ'_pos).mp hpos
  simp only [Fin.sum_univ_two, RCLike.inner_apply, conj_trivial] at hquad_pos ⊢
  linarith

end GlobalPositivity

/-! ### Variational setup and global Pareto front convexity (Remark 2 & Example 1) -/

section VariationalBridge

section GeneralEuclidean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private theorem contDiff_euclideanCubicInTension {τ T : ℝ} (x₀ v₀ xT vT : E) :
    ContDiff ℝ ∞ (euclideanCubicInTension τ T x₀ v₀ xT vT) := by
  change ContDiff ℝ ∞ (fun t ↦ euclideanCubicInTension τ T x₀ v₀ xT vT t)
  simp_rw [euclideanCubicInTension_def]
  fun_prop

omit [FiniteDimensional ℝ E] in
/-- **Admissibility in `clampedCurveSet`**: for `T > 0` and `τ > 0`, the closed-form Euclidean
cubic in tension lies in `clampedCurveSet 𝓘(ℝ, E) x₀ xT v₀ vT 0 T`. -/
theorem euclideanCubicInTension_mem_clampedCurveSet
    {τ T : ℝ} (hT : 0 < T) (hτ : 0 < τ) (x₀ v₀ xT vT : E) :
    euclideanCubicInTension τ T x₀ v₀ xT vT ∈ clampedCurveSet 𝓘(ℝ, E) x₀ xT v₀ vT 0 T := by
  obtain ⟨hx0, hv0, hxT, hvT⟩ := euclideanCubicInTension_boundary hT hτ x₀ v₀ xT vT
  refine (mem_clampedCurveSet_iff (I := 𝓘(ℝ, E))).mpr
    ⟨fun t _ ↦ (contDiff_euclideanCubicInTension x₀ v₀ xT vT).contMDiff.contMDiffAt, ?_, ?_⟩
  · exact TotalSpace.ext hx0 (heq_of_eq (curveVelocity_eq_deriv.trans hv0))
  · exact TotalSpace.ext hxT (heq_of_eq (curveVelocity_eq_deriv.trans hvT))

private theorem alongCurve_leviCivita_model_space
    {γ V : ℝ → E} (t : ℝ) :
    alongCurve (leviCivitaConnection 𝓘(ℝ, E) E) γ V t = deriv V t := by
  let cov := leviCivitaConnection 𝓘(ℝ, E) E
  let V' : (r : ℝ) → TangentSpace 𝓘(ℝ, E) (γ r) := V
  change cov.alongCurve γ V' t = deriv V t
  rw [CovariantDerivative.alongCurve_apply, TangentBundle.symmL_model_space,
    CovariantDerivative.alongCurveInChartWithin_apply]
  have hsec : sectionCoord ℝ γ V' (γ t) = V := by
    funext r
    rw [sectionCoord_apply, TangentBundle.continuousLinearMapAt_model_space]
    rfl
  rw [hsec, derivWithin_univ,
    christoffelMap_model_space (Module.finBasis ℝ E)
      (cov.isCovariantDerivativeOn
        (s := (trivializationAt E (TangentSpace 𝓘(ℝ, E)) (γ t)).baseSet))]
  have hconst_d : DifferentiableAt ℝ (fun _ : E ↦ V t) (γ t) := differentiableAt_const (V t)
  have hzero := leviCivitaConnection_eq_fderiv_model_space hconst_d
    (derivWithin (extChartAt 𝓘(ℝ, E) (γ t) ∘ γ) univ t)
  rw [fderiv_const_apply, zero_apply] at hzero
  exact (congrArg (fun z : E ↦ deriv V t + z) hzero).trans (add_zero _)

private theorem acceleration_leviCivita_model_space
    {γ : ℝ → E} (t : ℝ) :
    acceleration (leviCivitaConnection 𝓘(ℝ, E) E) γ t = deriv^[2] γ t := by
  rw [acceleration_def, Function.iterate_succ_apply', Function.iterate_one]
  have hvel : curveVelocity 𝓘(ℝ, E) γ = deriv γ := funext fun _ ↦ curveVelocity_eq_deriv
  rw [hvel]
  exact alongCurve_leviCivita_model_space t

/-- **Variational criticality (`\eqref{cubELeq}`)**: for `T > 0` and `τ > 0`, the closed-form
Euclidean cubic in tension is a `C^∞` clamped-critical curve of `cubicsInTensionFunctional` on
`[0, T]`. -/
theorem euclideanCubicInTension_isCubicInTensionCritical
    {τ T : ℝ} (hT : 0 < T) (hτ : 0 < τ) (x₀ v₀ xT vT : E) :
    IsCubicInTensionCritical 𝓘(ℝ, E) ∞ τ (euclideanCubicInTension τ T x₀ v₀ xT vT) 0 T := by
  let x := euclideanCubicInTension τ T x₀ v₀ xT vT
  have hx_cd : ContDiff ℝ ∞ x := contDiff_euclideanCubicInTension x₀ v₀ xT vT
  refine (isCubicInTensionCritical_iff 𝓘(ℝ, E) le_top hT τ
    fun t _ ↦ hx_cd.contMDiff.contMDiffAt).mpr fun t _ ↦ ?_
  have hcurv : (leviCivitaConnection 𝓘(ℝ, E) E).curvatureTensor (x t) = 0 :=
    curvatureTensor_leviCivitaConnection_model_space (x t)
  have hacc : acceleration (leviCivitaConnection 𝓘(ℝ, E) E) x = deriv^[2] x :=
    funext acceleration_leviCivita_model_space
  have hd3 : alongCurve (leviCivitaConnection 𝓘(ℝ, E) E) x (deriv^[2] x) = deriv^[3] x := by
    funext r
    rw [show (3 : ℕ) = 2 + 1 from rfl, Function.iterate_succ_apply']
    exact alongCurve_leviCivita_model_space r
  have hd4 : alongCurve (leviCivitaConnection 𝓘(ℝ, E) E) x (deriv^[3] x) = deriv^[4] x := by
    funext r
    rw [show (4 : ℕ) = 3 + 1 from rfl, Function.iterate_succ_apply']
    exact alongCurve_leviCivita_model_space r
  rw [hcurv]
  simp only [LinearMap.zero_apply, add_zero]
  rw [hacc, hd3, hd4]
  exact euclideanCubicInTension_eulerLagrange hτ.le T x₀ v₀ xT vT t

omit [FiniteDimensional ℝ E] in
private theorem contDiffOn_euclideanCubicInTension_param
    {T : ℝ} (hT : 0 < T) (x₀ v₀ xT vT : E)
    {a b : ℝ} (ha : 0 ≤ a) (hb1 : b ≤ 1) :
    ContDiffOn ℝ ∞
      (fun p : ℝ × ℝ ↦ euclideanCubicInTension (p.1 / (1 - p.1)) T x₀ v₀ xT vT p.2)
      (Ioo a b ×ˢ univ) := by
  have hw_Ioo01 : ∀ w ∈ Ioo a b, w ∈ Ioo (0 : ℝ) 1 := fun w hw ↦
    ⟨lt_of_le_of_lt ha hw.1, lt_of_lt_of_le hw.2 hb1⟩
  have htau_pos : ∀ w ∈ Ioo a b, 0 < w / (1 - w) := fun w hw ↦
    div_pos (hw_Ioo01 w hw).1 (sub_pos.mpr (hw_Ioo01 w hw).2)
  have htau_cd : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ p.1 / (1 - p.1)) (Ioo a b ×ˢ univ) :=
    contDiffOn_fst.div (contDiffOn_const.sub contDiffOn_fst) fun p hp ↦
      (sub_pos.mpr (hw_Ioo01 p.1 hp.1).2).ne'
  have hs_cd : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ Real.sqrt (p.1 / (1 - p.1))) (Ioo a b ×ˢ univ) :=
    htau_cd.sqrt fun p hp ↦ (htau_pos p.1 hp.1).ne'
  have hu_cd : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ Real.sqrt (p.1 / (1 - p.1)) * T)
      (Ioo a b ×ˢ univ) := hs_cd.mul contDiffOn_const
  have hdet_cd : ContDiffOn ℝ ∞
      (fun p : ℝ × ℝ ↦ euclideanCubicDet (Real.sqrt (p.1 / (1 - p.1)) * T))
      (Ioo a b ×ˢ univ) := by
    simp_rw [euclideanCubicDet_def, euclideanCubicDetTilde_def]
    exact hu_cd.mul (((contDiffOn_const (c := (2 : ℝ))).mul
      (Real.contDiff_cosh.comp_contDiffOn hu_cd)).sub contDiffOn_const |>.sub
      (hu_cd.mul (Real.contDiff_sinh.comp_contDiffOn hu_cd)))
  have hinv_cd : ContDiffOn ℝ ∞
      (fun p : ℝ × ℝ ↦ (euclideanCubicDet (Real.sqrt (p.1 / (1 - p.1)) * T))⁻¹)
      (Ioo a b ×ˢ univ) :=
    hdet_cd.inv fun p hp ↦
      (euclideanCubicDet_neg (mul_pos (Real.sqrt_pos.mpr (htau_pos p.1 hp.1)) hT)).ne
  have hc1_cd : ContDiffOn ℝ ∞
      (fun p : ℝ × ℝ ↦ euclideanCubicCoeff1 (p.1 / (1 - p.1)) T x₀ v₀ xT vT)
      (Ioo a b ×ˢ univ) :=
    hinv_cd.smul (((hu_cd.mul (Real.contDiff_sinh.comp_contDiffOn hu_cd)).smul
      contDiffOn_const).add (((contDiffOn_const (c := (1 : ℝ))).sub
        (Real.contDiff_cosh.comp_contDiffOn hu_cd)).smul contDiffOn_const))
  have hc2_cd : ContDiffOn ℝ ∞
      (fun p : ℝ × ℝ ↦ euclideanCubicCoeff2 (p.1 / (1 - p.1)) T x₀ v₀ xT vT)
      (Ioo a b ×ˢ univ) :=
    hinv_cd.smul (((hu_cd.mul ((contDiffOn_const (c := (1 : ℝ))).sub
        (Real.contDiff_cosh.comp_contDiffOn hu_cd))).smul contDiffOn_const).add
      (((Real.contDiff_sinh.comp_contDiffOn hu_cd).sub hu_cd).smul contDiffOn_const))
  have hst_cd : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ Real.sqrt (p.1 / (1 - p.1)) * p.2)
      (Ioo a b ×ˢ univ) := hs_cd.mul contDiffOn_snd
  simp_rw [euclideanCubicInTension_def]
  exact ((contDiffOn_const.add (contDiffOn_snd.smul contDiffOn_const)).add
    (((Real.contDiff_sinh.comp_contDiffOn hst_cd).sub hst_cd).smul hc1_cd)).add
    (((Real.contDiff_cosh.comp_contDiffOn hst_cd).sub contDiffOn_const).smul hc2_cd)

omit [FiniteDimensional ℝ E] in
private theorem velocityEnergyObj_model_space_eq (γ : ℝ → E) (T : ℝ) :
    velocityEnergyObj 𝓘(ℝ, E) γ 0 T =
      ∫ t in (0 : ℝ)..T, inner ℝ (deriv γ t) (deriv γ t) := by
  rw [velocityEnergyObj_eq_integral]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [norm_tangentSpace_vectorSpace, NormedSpace.fromTangentSpace_apply,
    curveVelocity_eq_deriv, real_inner_self_eq_norm_sq]

omit [FiniteDimensional ℝ E] in
private theorem differentiableOn_deriv_integral_inner_deriv
    {a b T : ℝ} {F : ℝ → ℝ → E}
    (hF : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ F p.2 p.1) (Ioo a b ×ˢ univ)) :
    DifferentiableOn ℝ
      (deriv fun w ↦ ∫ t in (0 : ℝ)..T,
        inner ℝ (deriv (fun r ↦ F r w) t) (deriv (fun r ↦ F r w) t)) (Ioo a b) := by
  have hopen : IsOpen (Ioo a b ×ˢ (univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
  have hswap : ContDiffOn ℝ ((2 : WithTop ℕ∞) + 1)
      (fun q : ℝ × ℝ ↦ F q.1 q.2) (univ ×ˢ Ioo a b) :=
    (hF.of_le (by norm_num)).comp (contDiff_snd.prodMk contDiff_fst).contDiffOn
      fun q hq ↦ ⟨hq.2, trivial⟩
  have hpartial : ContDiffOn ℝ 2
      (fun q : ℝ × ℝ ↦ fderiv ℝ (fun r ↦ F r q.2) q.1 (1 : ℝ)) (univ ×ˢ Ioo a b) :=
    (hswap.fderiv_partial_of_isOpen (isOpen_univ.prod isOpen_Ioo)).clm_apply contDiffOn_const
  have hvel : ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ deriv (fun r ↦ F r p.1) p.2)
      (Ioo a b ×ˢ univ) :=
    hpartial.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn fun p hp ↦ ⟨trivial, hp.1⟩
  let G : ℝ × ℝ → ℝ := fun p ↦ inner ℝ (deriv (fun r ↦ F r p.1) p.2) (deriv (fun r ↦ F r p.1) p.2)
  have hG : ContDiffOn ℝ 2 G (Ioo a b ×ˢ univ) := ContDiffOn.inner (𝕜 := ℝ) hvel hvel
  have hd1 : ∀ w ∈ Ioo a b, HasDerivAt
      (fun s ↦ ∫ t in (0 : ℝ)..T, G (s, t))
      (∫ t in (0 : ℝ)..T, fderiv ℝ G (w, t) (1, 0)) w := fun w hw ↦
    (TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn hopen (hG.of_le one_le_two)
      (fun p hp ↦ ⟨(mem_singleton_iff.mp hp.1) ▸ hw, trivial⟩)).2
  have hG1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ fderiv ℝ G p (1, 0)) (Ioo a b ×ˢ univ) :=
    (hG.fderiv_of_isOpen hopen (by norm_num)).clm_apply contDiffOn_const
  intro w hw
  have hev : deriv (fun s ↦ ∫ t in (0 : ℝ)..T, G (s, t)) =ᶠ[𝓝 w]
      fun s ↦ ∫ t in (0 : ℝ)..T, fderiv ℝ G (s, t) (1, 0) :=
    eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hw) fun s hs ↦ (hd1 s hs).deriv
  have hd2 := (TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn (a := 0) (b := T) hopen hG1
    (fun p hp ↦ ⟨(mem_singleton_iff.mp hp.1) ▸ hw, trivial⟩)).2
  exact (hd2.differentiableAt.congr_of_eventuallyEq hev).differentiableWithinAt

/-- **Global Remark 2 (`\label{cor_convex_eculidean}`)**: on any finite-dimensional real inner
product space `E`, for any `T > 0`, any non-degenerate clamped boundary data
`(xT - x₀ - T • v₀, T • (vT - v₀)) ≠ (0, 0)`, and any subinterval `(a, b) ⊆ (0, 1)`, the
Pareto front `PF` generated by weighted-sum scalarization on `F₁ '' Ioo a b` is twice
differentiable and globally convex. -/
theorem exists_convexOn_paretoFront_euclideanCubic
    {T : ℝ} (hT : 0 < T) {x₀ v₀ xT vT : E}
    (hb : (xT - x₀ - T • v₀, T • (vT - v₀)) ≠ (0, 0))
    {a b : ℝ} (ha : 0 ≤ a) (hb1 : b ≤ 1) :
    let x : ℝ → ℝ → E :=
      fun t w ↦ euclideanCubicInTension (w / (1 - w)) T x₀ v₀ xT vT t
    ∃ PF : ℝ → ℝ,
      (∀ w ∈ Ioo a b, accelerationEnergyObj 𝓘(ℝ, E) (fun t ↦ x t w) 0 T =
        PF (velocityEnergyObj 𝓘(ℝ, E) (fun t ↦ x t w) 0 T)) ∧
      DifferentiableOn ℝ PF
        ((fun w ↦ velocityEnergyObj 𝓘(ℝ, E) (fun t ↦ x t w) 0 T) '' Ioo a b) ∧
      DifferentiableOn ℝ (deriv PF)
        ((fun w ↦ velocityEnergyObj 𝓘(ℝ, E) (fun t ↦ x t w) 0 T) '' Ioo a b) ∧
      ConvexOn ℝ
        ((fun w ↦ velocityEnergyObj 𝓘(ℝ, E) (fun t ↦ x t w) 0 T) '' Ioo a b) PF := by
  dsimp only
  let x : ℝ → ℝ → E := fun t w ↦ euclideanCubicInTension (w / (1 - w)) T x₀ v₀ xT vT t
  have hw_Ioo01 : ∀ w ∈ Ioo a b, w ∈ Ioo (0 : ℝ) 1 := fun w hw ↦
    ⟨lt_of_le_of_lt ha hw.1, lt_of_lt_of_le hw.2 hb1⟩
  have htau_pos : ∀ w ∈ Ioo a b, 0 < w / (1 - w) := fun w hw ↦
    div_pos (hw_Ioo01 w hw).1 (sub_pos.mpr (hw_Ioo01 w hw).2)
  have hx_cdOn : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ x p.2 p.1) (Ioo a b ×ˢ univ) :=
    contDiffOn_euclideanCubicInTension_param hT x₀ v₀ xT vT ha hb1
  have hopen_prod : IsOpen (Ioo a b ×ˢ (univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
  have hx_smooth : ∀ w ∈ Ioo a b, ∀ t ∈ uIcc (0 : ℝ) T,
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ (fun z : ℝ × ℝ ↦ x z.1 z.2) (t, w) := fun w hw t _ ↦
    ((hx_cdOn.contDiffAt (hopen_prod.mem_nhds ⟨hw, trivial⟩)).comp (t, w)
      (contDiff_snd.prodMk contDiff_fst).contDiffAt).contMDiffAt
  have hF₁'_on : DifferentiableOn ℝ
      (deriv (fun w ↦ velocityEnergyObj 𝓘(ℝ, E) (fun t ↦ x t w) 0 T)) (Ioo a b) := by
    have hF₁_eq : (fun w ↦ velocityEnergyObj 𝓘(ℝ, E) (fun t ↦ x t w) 0 T) =
        fun w ↦ ∫ t in (0 : ℝ)..T, inner ℝ (deriv (fun r ↦ x r w) t) (deriv (fun r ↦ x r w) t) :=
      funext fun w ↦ velocityEnergyObj_model_space_eq (fun t ↦ x t w) T
    rw [hF₁_eq]
    exact differentiableOn_deriv_integral_inner_deriv hx_cdOn
  refine exists_convexOn_paretoFront_of_weightedSum_integral_pos 𝓘(ℝ, E)
    (fun w hw ↦ (hw_Ioo01 w hw).2.ne) hx_smooth
    (fun w hw ↦ euclideanCubicInTension_mem_clampedCurveSet hT (htau_pos w hw) x₀ v₀ xT vT)
    (fun w hw t ht ↦ (isCubicInTensionCritical_iff 𝓘(ℝ, E) (n := ⊤) le_top hT (w / (1 - w))
      (fun r _ ↦ (contDiff_euclideanCubicInTension x₀ v₀ xT vT).contMDiff.contMDiffAt)).mp
      (euclideanCubicInTension_isCubicInTensionCritical hT (htau_pos w hw) x₀ v₀ xT vT)
      t (uIcc_of_le hT.le ▸ ht))
    hF₁'_on ?_
  intro w hw
  have hcongr : (∫ t in (0 : ℝ)..T,
        inner ℝ (acceleration (leviCivitaConnection 𝓘(ℝ, E) E) (fun t ↦ x t w) t)
          (variationField 𝓘(ℝ, E) (fun s t ↦ x t (w + s)) t)) =
      ∫ t in (0 : ℝ)..T,
        inner ℝ (deriv^[2] (euclideanCubicInTension (w / (1 - w)) T x₀ v₀ xT vT) t)
          (deriv (fun s ↦ euclideanCubicInTension (s / (1 - s)) T x₀ v₀ xT vT t) w) :=
    intervalIntegral.integral_congr fun t _ ↦ by
      refine (inner_tangentSpace_vectorSpace (x := x t w)
        (acceleration (leviCivitaConnection 𝓘(ℝ, E) E) (fun t ↦ x t w) t)
        (variationField 𝓘(ℝ, E) (fun s t ↦ x t (w + s)) t)).trans ?_
      refine congrArg₂ (inner ℝ) ?_ ?_
      · exact (NormedSpace.fromTangentSpace_apply _ _).trans (acceleration_leviCivita_model_space t)
      · exact (NormedSpace.fromTangentSpace_apply _ _).trans (by
          rw [variationField_apply, curveVelocity_eq_deriv, deriv_comp_const_add, add_zero])
  rw [hcongr]
  exact euclideanCubic_integral_inner_pos_of_mem_Ioo hT (hw_Ioo01 w hw) hb

end GeneralEuclidean

/-- **Example 1 (lines 360--369)** in $\mathbb{E}^3$: with $T = 1$, $x_0 = (0, 0, 0)^T$,
$v_0 = (1, 0, 0)^T$, $x_T = (2, 2, 1)^T$, and $v_T = (0, 1, -1)^T$, there exists a
twice-differentiable globally convex Pareto front function `PF` on `F₁ '' Ioo 0 1`. -/
theorem example1_euclideanCubic_convexOn_paretoFront :
    let x₀ : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 0]
    let v₀ : EuclideanSpace ℝ (Fin 3) := !₂[1, 0, 0]
    let xT : EuclideanSpace ℝ (Fin 3) := !₂[2, 2, 1]
    let vT : EuclideanSpace ℝ (Fin 3) := !₂[0, 1, -1]
    let x : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) :=
      fun t w ↦ euclideanCubicInTension (w / (1 - w)) 1 x₀ v₀ xT vT t
    ∃ PF : ℝ → ℝ,
      (∀ w ∈ Ioo (0 : ℝ) 1, accelerationEnergyObj 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (fun t ↦ x t w) 0 1 =
        PF (velocityEnergyObj 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (fun t ↦ x t w) 0 1)) ∧
      DifferentiableOn ℝ PF
        ((fun w ↦ velocityEnergyObj 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          (fun t ↦ x t w) 0 1) '' Ioo (0 : ℝ) 1) ∧
      DifferentiableOn ℝ (deriv PF)
        ((fun w ↦ velocityEnergyObj 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          (fun t ↦ x t w) 0 1) '' Ioo (0 : ℝ) 1) ∧
      ConvexOn ℝ
        ((fun w ↦ velocityEnergyObj 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          (fun t ↦ x t w) 0 1) '' Ioo (0 : ℝ) 1) PF := by
  dsimp only
  refine exists_convexOn_paretoFront_euclideanCubic zero_lt_one ?_ le_rfl le_rfl
  intro h
  have h0 := congrFun (congrArg WithLp.ofLp (Prod.mk.inj h).1) 0
  norm_num at h0

end VariationalBridge

end

end Papers.arxiv_2306_15180
