/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Colangeli, M. H. Duong, A. Muntean,
   "Model reduction of Brownian oscillators: quantification of errors and long-time behaviour",
   arXiv:2304.00307, https://arxiv.org/abs/2304.00307, DOI:
   https://doi.org/10.1088/1751-8121/ace948. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import PaperLib.Probability.Diffusion.OrnsteinUhlenbeck
public import Mathlib.Probability.Distributions.Cauchy
public import Papers.arxiv_2304_00307.LinearFokkerPlanck
public import Papers.arxiv_2304_00307.LinearFokkerPlanckPDE
public import Papers.arxiv_2304_00307.MatrixExpTwo
public import Papers.arxiv_2304_00307.WassersteinGaussian

import PaperLib.Analysis.ODE.RouthHurwitz
import PaperLib.Optimization.Control.Controllability.Gramian
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Cauchy
import TauCeti.Probability.Distributions.Cauchy.Affine

/-!
# Model Reduction of the Underdamped Brownian Harmonic Oscillator

Formalization of Section 3 (Theorem 3.1 `(i)` and kinetic Fokker–Planck setup) of Colangeli, Duong,
and Muntean, *Model reduction of Brownian oscillators: quantification of errors and long-time
behaviour* (`error.tex`, `arXiv:2304.00307`), in the regime `0 < ω`,
`2 * ω < γ`, `0 < β`. Parts `(ii)`–`(vi)` continue in
`Papers.arxiv_2304_00307.BrownianOscillatorBounds`.

## Main declarations

- **Eigenvalues, matrices, stability, controllability, PDE**: `oscillatorLambda₁`,
  `oscillatorLambda₁_def`, `oscillatorLambda₂`, `oscillatorLambda₂_def`,
  `oscillatorLambda_disc_pos`, `oscillatorLambda₁_pos`, `oscillatorLambda_add`,
  `oscillatorLambda_mul`, `oscillatorLambda_sub`,
  `oscillatorLambda₂_eq_div`, `oscillatorLambda₂_pos`, `oscillatorLambda₂_lt_omega`,
  `oscillatorLambda₂_lt_oscillatorLambda₁`, `half_gamma_lt_oscillatorLambda₁`,
  `gamma_div_oscillatorLambda₁_le_two`, `oscillatorDriftMatrix`, `oscillatorDiffMatrix`,
  `isHurwitzStable_oscillatorDriftMatrix`, `posSemidef_oscillatorDiffMatrix`,
  `isControllable_oscillator`, `posDef_linearDiffusionCov_oscillator`,
  `linearDiffusionDensity_oscillator_solves_fokkerPlanck`.
- **Exact solutions & reduced OU (`Theorem 3.1 (i)`)**: `oscillatorPosCoeff`,
  `oscillatorVelCoeff`, `oscillatorMean`, `oscillatorVelMean`, `oscillatorVar`,
  `oscillatorCrossVar`, `oscillatorVelVar`, `oscillatorReducedMean`, `oscillatorReducedVar`,
  `oscillatorEquilibriumMeasure`, `reducedOUKernel`, `reducedOUKernel_eq_gaussianReal`,
  `oscillatorPosMarginal`, `oscillatorPosMarginal_eq_gaussianReal`,
  `linearDiffusionMean_oscillator_eq`, `linearDiffusionCov_oscillator_eq`, `oscillatorVar_nonneg`,
  `oscillatorReducedVar_nonneg`, `theorem_3_1_i`.

## Source correspondence

- `error.tex` (`arXiv:2304.00307`), Section 3 (lines 210–445): Eq. (13) (lines 307–314), kinetic
  Fokker–Planck PDE (lines 283–288), Theorem 3.1 `(i)`–`(vi)` (lines 231–279, 289–444). See
  `Papers/arxiv_2304_00307/README.md` (`## Formalization Notes`) for formalization notes on
  Theorem 3.1.
-/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2304_00307

/-! ### 1. Eigenvalues, Drift/Diffusion Matrices, Stability, and Fokker–Planck PDE -/

section EigenvaluesAndMatrices

/-- Larger characteristic decay rate `\lambda_1 = (\gamma + \sqrt{\gamma^2 - 4\omega^2}) / 2`. -/
def oscillatorLambda₁ (ω γ : ℝ) : ℝ := (γ + Real.sqrt (γ ^ 2 - 4 * ω ^ 2)) / 2

/-- Definitional expansion of `oscillatorLambda₁`. -/
theorem oscillatorLambda₁_def (ω γ : ℝ) :
    oscillatorLambda₁ ω γ = (γ + Real.sqrt (γ ^ 2 - 4 * ω ^ 2)) / 2 := rfl

/-- Smaller characteristic decay rate `\lambda_2 = (\gamma - \sqrt{\gamma^2 - 4\omega^2}) / 2`. -/
def oscillatorLambda₂ (ω γ : ℝ) : ℝ := (γ - Real.sqrt (γ ^ 2 - 4 * ω ^ 2)) / 2

/-- Definitional expansion of `oscillatorLambda₂`. -/
theorem oscillatorLambda₂_def (ω γ : ℝ) :
    oscillatorLambda₂ ω γ = (γ - Real.sqrt (γ ^ 2 - 4 * ω ^ 2)) / 2 := rfl

/-- Sum of the oscillator characteristic rates: `\lambda_1 + \lambda_2 = \gamma`. -/
theorem oscillatorLambda_add (ω γ : ℝ) : oscillatorLambda₁ ω γ + oscillatorLambda₂ ω γ = γ := by
  rw [oscillatorLambda₁_def, oscillatorLambda₂_def]; ring

/-- Difference `\lambda_1 - \lambda_2 = \sqrt{\gamma^2 - 4\omega^2}`. -/
theorem oscillatorLambda_sub (ω γ : ℝ) :
    oscillatorLambda₁ ω γ - oscillatorLambda₂ ω γ = Real.sqrt (γ ^ 2 - 4 * ω ^ 2) := by
  rw [oscillatorLambda₁_def, oscillatorLambda₂_def]; ring

/-- Positivity of the overdamped discriminant `\gamma^2 - 4\omega^2` for `0 < \omega` and `2\omega <
\gamma`. -/
lemma oscillatorLambda_disc_pos {ω γ : ℝ} (hω : 0 < ω) (hγ : 2 * ω < γ) :
    0 < γ ^ 2 - 4 * ω ^ 2 := by
  rw [show γ ^ 2 - 4 * ω ^ 2 = (γ - 2 * ω) * (γ + 2 * ω) by ring]
  exact mul_pos (by linarith) (by linarith)

/-- Product of the oscillator characteristic rates: `\lambda_1 \lambda_2 = \omega^2`. -/
theorem oscillatorLambda_mul {ω γ : ℝ} (hω : 0 < ω) (hγ : 2 * ω < γ) :
    oscillatorLambda₁ ω γ * oscillatorLambda₂ ω γ = ω ^ 2 := by
  have hsq := Real.sq_sqrt (oscillatorLambda_disc_pos hω hγ).le
  rw [oscillatorLambda₁_def, oscillatorLambda₂_def]; linear_combination -hsq / 4

/-- Rationalized form `\lambda_2 = 2\omega^2 / (\gamma + \sqrt{\gamma^2 - 4\omega^2})`. -/
theorem oscillatorLambda₂_eq_div {ω γ : ℝ} (hω : 0 < ω) (hγ : 2 * ω < γ) :
    oscillatorLambda₂ ω γ = 2 * ω ^ 2 / (γ + Real.sqrt (γ ^ 2 - 4 * ω ^ 2)) := by
  have hden : 0 < γ + Real.sqrt (γ ^ 2 - 4 * ω ^ 2) := by
    linarith [Real.sqrt_nonneg (γ ^ 2 - 4 * ω ^ 2)]
  have hsq := Real.sq_sqrt (oscillatorLambda_disc_pos hω hγ).le
  rw [oscillatorLambda₂_def, eq_div_iff hden.ne']; linear_combination -hsq / 2

/-- Strict positivity of `\lambda_2` in the overdamped regime `0 < \omega`, `2\omega < \gamma`. -/
theorem oscillatorLambda₂_pos {ω γ : ℝ} (hω : 0 < ω) (hγ : 2 * ω < γ) : 0 < oscillatorLambda₂ ω γ :=
  (oscillatorLambda₂_eq_div hω hγ).symm ▸
    div_pos (by positivity) (by linarith [Real.sqrt_nonneg (γ ^ 2 - 4 * ω ^ 2)])

/-- Strict bound `\lambda_2 < \omega` in the overdamped regime `0 < \omega`, `2\omega < \gamma`. -/
theorem oscillatorLambda₂_lt_omega {ω γ : ℝ} (hω : 0 < ω) (hγ : 2 * ω < γ) :
    oscillatorLambda₂ ω γ < ω := by
  have hden : 0 < γ + Real.sqrt (γ ^ 2 - 4 * ω ^ 2) := by
    linarith [Real.sqrt_nonneg (γ ^ 2 - 4 * ω ^ 2)]
  rw [oscillatorLambda₂_eq_div hω hγ, div_lt_iff₀ hden]
  nlinarith [Real.sqrt_nonneg (γ ^ 2 - 4 * ω ^ 2)]

/-- Strict spectral gap `\lambda_2 < \lambda_1` for `0 < \omega`, `2\omega < \gamma`. -/
theorem oscillatorLambda₂_lt_oscillatorLambda₁ {ω γ : ℝ} (hω : 0 < ω) (hγ : 2 * ω < γ) :
    oscillatorLambda₂ ω γ < oscillatorLambda₁ ω γ := by
  linarith [oscillatorLambda_sub ω γ, Real.sqrt_pos.mpr (oscillatorLambda_disc_pos hω hγ)]

/-- Strict lower bound `\gamma / 2 < \lambda_1` for `0 < \omega`, `2\omega < \gamma`. -/
theorem half_gamma_lt_oscillatorLambda₁ {ω γ : ℝ} (hω : 0 < ω) (hγ : 2 * ω < γ) :
    γ / 2 < oscillatorLambda₁ ω γ := by
  have hpos := Real.sqrt_pos.mpr (oscillatorLambda_disc_pos hω hγ)
  rw [oscillatorLambda₁_def]; linarith

/-- Positivity of the larger decay rate `\lambda_1` for `0 < \omega` and `2\omega < \gamma`. -/
lemma oscillatorLambda₁_pos {ω γ : ℝ} (hω : 0 < ω) (hγ : 2 * ω < γ) :
    0 < oscillatorLambda₁ ω γ := by linarith [half_gamma_lt_oscillatorLambda₁ hω hγ]

/-- Ratio bound `\gamma / \lambda_1 \le 2` in the overdamped regime. -/
theorem gamma_div_oscillatorLambda₁_le_two {ω γ : ℝ} (hω : 0 < ω) (hγ : 2 * ω < γ) :
    γ / oscillatorLambda₁ ω γ ≤ 2 := by
  rw [div_le_iff₀ (oscillatorLambda₁_pos hω hγ)]; linarith [half_gamma_lt_oscillatorLambda₁ hω hγ]

/-- `2 × 2` drift matrix `C = [[0, 1], [-ω², -γ]]` of the underdamped Brownian oscillator. -/
def oscillatorDriftMatrix (ω γ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  twoByTwo 0 1 (-(ω ^ 2)) (-γ)

/-- Definitional expansion of `oscillatorDriftMatrix`. -/
theorem oscillatorDriftMatrix_def (ω γ : ℝ) :
    oscillatorDriftMatrix ω γ = twoByTwo 0 1 (-(ω ^ 2)) (-γ) := rfl

/-- Entrywise evaluation of `oscillatorDriftMatrix`. -/
@[simp, grind =]
theorem oscillatorDriftMatrix_apply (ω γ : ℝ) (i j : Fin 2) :
    oscillatorDriftMatrix ω γ i j = twoByTwo 0 1 (-(ω ^ 2)) (-γ) i j := rfl

/-- `2 × 2` diffusion matrix `D = [[0, 0], [0, γ β⁻¹]]` of the underdamped Brownian oscillator. -/
def oscillatorDiffMatrix (γ β : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := twoByTwo 0 0 0 (γ * β⁻¹)

/-- Definitional expansion of `oscillatorDiffMatrix`. -/
theorem oscillatorDiffMatrix_def (γ β : ℝ) :
    oscillatorDiffMatrix γ β = twoByTwo 0 0 0 (γ * β⁻¹) := rfl

/-- Entrywise evaluation of `oscillatorDiffMatrix`. -/
@[simp, grind =]
theorem oscillatorDiffMatrix_apply (γ β : ℝ) (i j : Fin 2) :
    oscillatorDiffMatrix γ β i j = twoByTwo 0 0 0 (γ * β⁻¹) i j := rfl

/-- The oscillator drift matrix `oscillatorDriftMatrix \omega \gamma` is Hurwitz stable. -/
theorem isHurwitzStable_oscillatorDriftMatrix {ω γ : ℝ} (hω : 0 < ω) (hγ : 2 * ω < γ) :
    (oscillatorDriftMatrix ω γ).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_fin_two_iff, oscillatorDriftMatrix_def, twoByTwo_trace,
    twoByTwo_det]; exact ⟨by linarith, by ring_nf; positivity⟩

private lemma posSemidef_twoByTwo_bottomRight {c : ℝ} (hc : 0 ≤ c) :
    (twoByTwo 0 0 0 c).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp, fun v ↦ ?_⟩
  simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
    twoByTwo_apply_zero_zero, twoByTwo_apply_zero_one,
    twoByTwo_apply_one_zero, twoByTwo_apply_one_one]
  nlinarith [sq_nonneg (v 1)]

/-- The oscillator diffusion matrix `oscillatorDiffMatrix \gamma \beta` is positive semidefinite. -/
theorem posSemidef_oscillatorDiffMatrix {γ β : ℝ} (hγ : 0 ≤ γ) (hβ : 0 ≤ β) :
    (oscillatorDiffMatrix γ β).PosSemidef := by
  rw [oscillatorDiffMatrix_def]
  exact posSemidef_twoByTwo_bottomRight (mul_nonneg hγ (inv_nonneg.mpr hβ))

private lemma diffSqrt_oscillatorDiffMatrix_eq {γ β : ℝ} (hγ : 0 ≤ γ) (hβ : 0 ≤ β) :
    diffSqrt (oscillatorDiffMatrix γ β) = twoByTwo 0 0 0 (Real.sqrt (2 * γ * β⁻¹)) := by
  open scoped MatrixOrder in rw [diffSqrt_def]
  open scoped MatrixOrder in
  refine CFC.sqrt_unique ?_ (posSemidef_twoByTwo_bottomRight (Real.sqrt_nonneg _)).nonneg
  have h11 : Real.sqrt (2 * γ * β⁻¹) * Real.sqrt (2 * γ * β⁻¹) = 2 * (γ * β⁻¹) := by
    rw [Real.mul_self_sqrt (by positivity), mul_assoc]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, oscillatorDiffMatrix_apply, h11]

/-- The underdamped oscillator pair `(C, \sqrt{2 D})` is Kalman controllable. -/
theorem isControllable_oscillator {ω γ β : ℝ} (hω : 0 < ω) (hγ : 2 * ω < γ) (hβ : 0 < β) :
    (oscillatorDriftMatrix ω γ).IsControllable (diffSqrt (oscillatorDiffMatrix γ β)) := by
  rw [Matrix.isControllable_iff_isObservable_transpose, Matrix.isObservable_iff_forall_eq_zero]
  intro v hv; have hγ0 : 0 < γ := by linarith
  have hB : (diffSqrt (oscillatorDiffMatrix γ β))ᵀ =
      twoByTwo 0 0 0 (Real.sqrt (2 * γ * β⁻¹)) := by
    rw [(diffSqrt_isSymm _).eq, diffSqrt_oscillatorDiffMatrix_eq hγ0.le hβ.le]
  have hs_ne : Real.sqrt (2 * γ * β⁻¹) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have h0 := congrFun (hv 0) 1; have h1 := congrFun (hv 1) 1
  rw [pow_zero, Matrix.mul_one, hB] at h0; rw [pow_one, hB] at h1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply,
    Matrix.transpose_apply, oscillatorDriftMatrix_apply, twoByTwo_apply_zero_one,
    twoByTwo_apply_one_zero, twoByTwo_apply_one_one, zero_mul, zero_add,
    Pi.zero_apply] at h0 h1
  have hv1 : v 1 = 0 := (mul_eq_zero.mp h0).resolve_left hs_ne
  rw [hv1, mul_zero, add_zero, mul_one] at h1
  have hv0 : v 0 = 0 := (mul_eq_zero.mp h1).resolve_left hs_ne
  ext i; fin_cases i <;> assumption

/-- Hypoelliptic Kalman controllability implies `(linearDiffusionCov C D 0 t).PosDef` for `t > 0`.
-/
theorem posDef_linearDiffusionCov_oscillator {ω γ β t : ℝ} (hω : 0 < ω) (hγ : 2 * ω < γ)
    (hβ : 0 < β) (ht : 0 < t) :
    (linearDiffusionCov (oscillatorDriftMatrix ω γ) (oscillatorDiffMatrix γ β) 0 t).PosDef :=
  posDef_linearDiffusionCov_of_isControllable (oscillatorDriftMatrix ω γ) Matrix.PosSemidef.zero
    (posSemidef_oscillatorDiffMatrix (by linarith) hβ.le) (isControllable_oscillator hω hγ hβ) ht

/-- **Kinetic Fokker–Planck PDE**: for `t > 0`, the joint Gaussian density `p = \rho_t` of the
underdamped Brownian oscillator solves `\partial_t \rho_t = \mathscr{L}^* \rho_t` in expanded
kinetic coordinates. -/
theorem linearDiffusionDensity_oscillator_solves_fokkerPlanck {ω γ β t : ℝ} (hω : 0 < ω)
    (hγ : 2 * ω < γ) (hβ : 0 < β) (ht : 0 < t) (z₀ x : EuclideanSpace ℝ (Fin 2)) :
    let C := oscillatorDriftMatrix ω γ; let D := oscillatorDiffMatrix γ β
    let p := linearDiffusionDensity C D z₀ 0
    HasDerivAt (fun s ↦ p s x)
      (-(x 1) * spatialPartial (p t) 0 x + ω ^ 2 * x 0 * spatialPartial (p t) 1 x +
        γ * (spatialPartial (fun y ↦ y 1 * p t y) 1 x +
          β⁻¹ * spatialPartial (spatialPartial (p t) 1) 1 x)) t := by
  intro C D p
  have hCov := posDef_linearDiffusionCov_oscillator hω hγ hβ ht
  refine (linearDiffusionDensity_solves_fokkerPlanck hCov z₀ x).congr_deriv ?_
  set e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  set e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  have hC0 : ∀ y : EuclideanSpace ℝ (Fin 2), C.toEuclideanLin y 0 = y 1 := fun y ↦ by
    simp [C, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, oscillatorDriftMatrix_apply]
  have hC1 : ∀ y : EuclideanSpace ℝ (Fin 2), C.toEuclideanLin y 1 = -(ω ^ 2) * y 0 - γ * y 1 :=
    fun y ↦ by simp [C, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, oscillatorDriftMatrix_apply]; ring
  have hsp : ∀ j : Fin 2, HasDerivAt (fun s : ℝ ↦ p t (x + s • EuclideanSpace.single j (1 : ℝ)))
      (spatialPartial (p t) j x) 0 := fun j ↦ by
    have hs := hasDerivAt_linearDiffusionDensity_space hCov z₀ x j
    rwa [← spatialPartial_linearDiffusionDensity hCov z₀ x j] at hs
  have hy1_1 : HasDerivAt (fun s : ℝ ↦ (x + s • e₁) 1) 1 0 := by
    rw [show (fun s : ℝ ↦ (x + s • e₁) 1) = fun s : ℝ ↦ x 1 + 1 * s from
      funext fun s ↦ by simp [e₁]]
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 1).const_add (x 1)
  have hp1_prod := hy1_1.mul (hsp 1); simp only [zero_smul, add_zero] at hp1_prod
  have hp_v : spatialPartial (fun y ↦ y 1 * p t y) 1 x = p t x + x 1 * spatialPartial (p t) 1 x :=
    by rw [spatialPartial_eq_of_hasDerivAt hp1_prod]; ring
  have hdrift0 : spatialPartial (fun y ↦ C.toEuclideanLin y 0 * p t y) 0 x =
      x 1 * spatialPartial (p t) 0 x := spatialPartial_eq_of_hasDerivAt <| by
    rw [show (fun s : ℝ ↦ C.toEuclideanLin (x + s • e₀) 0 * p t (x + s • e₀)) =
      fun s : ℝ ↦ x 1 * p t (x + s • e₀) from funext fun s ↦ by rw [hC0]; simp [e₀]]
    exact (hsp 0).const_mul (x 1)
  have hdrift1 : spatialPartial (fun y ↦ C.toEuclideanLin y 1 * p t y) 1 x = -(ω ^ 2) * x 0 *
      spatialPartial (p t) 1 x - γ * spatialPartial (fun y ↦ y 1 * p t y) 1 x :=
    spatialPartial_eq_of_hasDerivAt <| by
      rw [show (fun s : ℝ ↦ C.toEuclideanLin (x + s • e₁) 1 * p t (x + s • e₁)) =
        fun s : ℝ ↦ (-(ω ^ 2) * x 0) * p t (x + s • e₁) -
          γ * ((x + s • e₁) 1 * p t (x + s • e₁)) from funext fun s ↦ by
        rw [hC1, show (x + s • e₁) 0 = x 0 by simp [e₁]]; ring, hp_v]
      exact (((hsp 1).const_mul (-(ω ^ 2) * x 0)).sub (hp1_prod.const_mul γ)).congr_deriv (by ring)
  have hdiff0 : spatialPartial (fun y ↦ ∑ j : Fin 2, D 0 j * spatialPartial (p t) j y) 0 x = 0 :=
    spatialPartial_eq_of_hasDerivAt <| by
      simp_rw [show ∀ y, ∑ j : Fin 2, D 0 j * spatialPartial (p t) j y = 0 from
        fun y ↦ by simp [D, Fin.sum_univ_two, oscillatorDiffMatrix_apply]]
      exact hasDerivAt_const 0 0
  have hdiff1 : spatialPartial (fun y ↦ ∑ j : Fin 2, D 1 j * spatialPartial (p t) j y) 1 x =
      γ * β⁻¹ * spatialPartial (spatialPartial (p t) 1) 1 x := by
    simp_rw [show ∀ y, ∑ j : Fin 2, D 1 j * spatialPartial (p t) j y =
      γ * β⁻¹ * spatialPartial (p t) 1 y from
      fun y ↦ by simp [D, Fin.sum_univ_two, oscillatorDiffMatrix_apply]]
    set V := (linearDiffusionCov C D 0 t)⁻¹; set m := linearDiffusionMean C z₀ t
    have hV1 : HasDerivAt (fun s : ℝ ↦ -(V.toEuclideanLin (x + s • e₁ - m) 1)) (-(V 1 1)) 0 := by
      rw [show (fun s : ℝ ↦ -(V.toEuclideanLin (x + s • e₁ - m) 1)) =
        fun s : ℝ ↦ -(V.toEuclideanLin (x - m) 1) + (-(V 1 1)) * s from funext fun s ↦ by
        rw [add_sub_right_comm, map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          show V.toEuclideanLin e₁ 1 = V 1 1 by
            simp [e₁, Matrix.toEuclideanLin, Matrix.toLpLin_apply]]; ring]
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (-(V 1 1))).const_add
        (-(V.toEuclideanLin (x - m) 1))
    have hsp1_line : HasDerivAt (fun s : ℝ ↦ spatialPartial (p t) 1 (x + s • e₁))
        (-(V 1 1) * p t x - V.toEuclideanLin (x - m) 1 * spatialPartial (p t) 1 x) 0 := by
      rw [show (fun s : ℝ ↦ spatialPartial (p t) 1 (x + s • e₁)) =
        fun s : ℝ ↦ -(V.toEuclideanLin (x + s • e₁ - m) 1) * p t (x + s • e₁) from
        funext fun s ↦ spatialPartial_linearDiffusionDensity hCov z₀ (x + s • e₁) 1]
      exact (hV1.mul (hsp 1)).congr_deriv (by simp only [zero_smul, add_zero]; ring)
    rw [spatialPartial_eq_of_hasDerivAt hsp1_line]
    exact spatialPartial_eq_of_hasDerivAt (hsp1_line.const_mul (γ * β⁻¹))
  rw [spatialDiv_def, spatialDiv_def, Fin.sum_univ_two, Fin.sum_univ_two,
    hdrift0, hdrift1, hdiff0, hdiff1]; ring

end EigenvaluesAndMatrices

/-! ### 2. Exact Solutions, Coordinate Marginal, and Reduced OU Process (`Theorem 3.1 (i)`) -/

section ExactSolutions

/-- Position-to-position response coefficient `a(t)` of the oscillator mean. -/
def oscillatorPosCoeff (ω γ t : ℝ) : ℝ :=
  (oscillatorLambda₁ ω γ * Real.exp (-oscillatorLambda₂ ω γ * t) -
    oscillatorLambda₂ ω γ * Real.exp (-oscillatorLambda₁ ω γ * t)) /
    (oscillatorLambda₁ ω γ - oscillatorLambda₂ ω γ)

/-- Definitional expansion of `oscillatorPosCoeff`. -/
theorem oscillatorPosCoeff_def (ω γ t : ℝ) : oscillatorPosCoeff ω γ t =
    (oscillatorLambda₁ ω γ * Real.exp (-oscillatorLambda₂ ω γ * t) - oscillatorLambda₂ ω γ *
      Real.exp (-oscillatorLambda₁ ω γ * t)) / (oscillatorLambda₁ ω γ - oscillatorLambda₂ ω γ) :=
  rfl

/-- Velocity-to-position response coefficient `b(t)` of the oscillator mean. -/
def oscillatorVelCoeff (ω γ t : ℝ) : ℝ := (Real.exp (-oscillatorLambda₂ ω γ * t) -
    Real.exp (-oscillatorLambda₁ ω γ * t)) / (oscillatorLambda₁ ω γ - oscillatorLambda₂ ω γ)

/-- Definitional expansion of `oscillatorVelCoeff`. -/
theorem oscillatorVelCoeff_def (ω γ t : ℝ) : oscillatorVelCoeff ω γ t =
    (Real.exp (-oscillatorLambda₂ ω γ * t) - Real.exp (-oscillatorLambda₁ ω γ * t)) /
      (oscillatorLambda₁ ω γ - oscillatorLambda₂ ω γ) := rfl

/-- Exact mean position `m(t) = a(t) x_0 + b(t) v_0` of the underdamped Brownian oscillator. -/
def oscillatorMean (ω γ x₀ v₀ t : ℝ) : ℝ :=
  oscillatorPosCoeff ω γ t * x₀ + oscillatorVelCoeff ω γ t * v₀

/-- Definitional expansion of `oscillatorMean`. -/
theorem oscillatorMean_def (ω γ x₀ v₀ t : ℝ) : oscillatorMean ω γ x₀ v₀ t =
    oscillatorPosCoeff ω γ t * x₀ + oscillatorVelCoeff ω γ t * v₀ := rfl

/-- Exact mean velocity `m_v(t)` of the underdamped Brownian oscillator. -/
def oscillatorVelMean (ω γ x₀ v₀ t : ℝ) : ℝ :=
  ω ^ 2 * (Real.exp (-oscillatorLambda₁ ω γ * t) - Real.exp (-oscillatorLambda₂ ω γ * t)) /
      (oscillatorLambda₁ ω γ - oscillatorLambda₂ ω γ) * x₀ +
    (oscillatorLambda₁ ω γ * Real.exp (-oscillatorLambda₁ ω γ * t) -
      oscillatorLambda₂ ω γ * Real.exp (-oscillatorLambda₂ ω γ * t)) /
      (oscillatorLambda₁ ω γ - oscillatorLambda₂ ω γ) * v₀

/-- Definitional expansion of `oscillatorVelMean`. -/
theorem oscillatorVelMean_def (ω γ x₀ v₀ t : ℝ) : oscillatorVelMean ω γ x₀ v₀ t =
    ω ^ 2 * (Real.exp (-oscillatorLambda₁ ω γ * t) - Real.exp (-oscillatorLambda₂ ω γ * t)) /
        (oscillatorLambda₁ ω γ - oscillatorLambda₂ ω γ) * x₀ +
      (oscillatorLambda₁ ω γ * Real.exp (-oscillatorLambda₁ ω γ * t) -
        oscillatorLambda₂ ω γ * Real.exp (-oscillatorLambda₂ ω γ * t)) /
        (oscillatorLambda₁ ω γ - oscillatorLambda₂ ω γ) * v₀ := rfl

/-- Exact position variance `\sigma(t) = \sigma_{xx}(t)` of the underdamped Brownian oscillator.
-/
def oscillatorVar (ω γ β t : ℝ) : ℝ :=
  (γ * β⁻¹ / (oscillatorLambda₁ ω γ - oscillatorLambda₂ ω γ) ^ 2) *
    ((oscillatorLambda₁ ω γ + oscillatorLambda₂ ω γ) / (oscillatorLambda₁ ω γ *
        oscillatorLambda₂ ω γ) + 4 / (oscillatorLambda₁ ω γ + oscillatorLambda₂ ω γ) *
        (Real.exp (-(oscillatorLambda₁ ω γ + oscillatorLambda₂ ω γ) * t) - 1) -
      (oscillatorLambda₁ ω γ)⁻¹ * Real.exp (-2 * oscillatorLambda₁ ω γ * t) -
      (oscillatorLambda₂ ω γ)⁻¹ * Real.exp (-2 * oscillatorLambda₂ ω γ * t))

/-- Definitional expansion of `oscillatorVar`. -/
theorem oscillatorVar_def (ω γ β t : ℝ) : oscillatorVar ω γ β t =
    (γ * β⁻¹ / (oscillatorLambda₁ ω γ - oscillatorLambda₂ ω γ) ^ 2) *
      ((oscillatorLambda₁ ω γ + oscillatorLambda₂ ω γ) / (oscillatorLambda₁ ω γ *
          oscillatorLambda₂ ω γ) + 4 / (oscillatorLambda₁ ω γ + oscillatorLambda₂ ω γ) *
          (Real.exp (-(oscillatorLambda₁ ω γ + oscillatorLambda₂ ω γ) * t) - 1) -
        (oscillatorLambda₁ ω γ)⁻¹ * Real.exp (-2 * oscillatorLambda₁ ω γ * t) -
        (oscillatorLambda₂ ω γ)⁻¹ * Real.exp (-2 * oscillatorLambda₂ ω γ * t)) := rfl

/-- Exact position-velocity cross-covariance `\sigma_{xv}(t)`. -/
def oscillatorCrossVar (ω γ β t : ℝ) : ℝ :=
  (γ * β⁻¹ / (oscillatorLambda₁ ω γ - oscillatorLambda₂ ω γ) ^ 2) *
    (Real.exp (-oscillatorLambda₁ ω γ * t) - Real.exp (-oscillatorLambda₂ ω γ * t)) ^ 2

/-- Definitional expansion of `oscillatorCrossVar`. -/
theorem oscillatorCrossVar_def (ω γ β t : ℝ) : oscillatorCrossVar ω γ β t =
    (γ * β⁻¹ / (oscillatorLambda₁ ω γ - oscillatorLambda₂ ω γ) ^ 2) *
      (Real.exp (-oscillatorLambda₁ ω γ * t) - Real.exp (-oscillatorLambda₂ ω γ * t)) ^ 2 := rfl

/-- Exact velocity variance `\sigma_{vv}(t)` of the underdamped Brownian oscillator. -/
def oscillatorVelVar (ω γ β t : ℝ) : ℝ :=
  (γ * β⁻¹ / (oscillatorLambda₁ ω γ - oscillatorLambda₂ ω γ) ^ 2) *
    ((oscillatorLambda₁ ω γ + oscillatorLambda₂ ω γ) + 4 * oscillatorLambda₁ ω γ *
        oscillatorLambda₂ ω γ / (oscillatorLambda₁ ω γ + oscillatorLambda₂ ω γ) *
        (Real.exp (-(oscillatorLambda₁ ω γ + oscillatorLambda₂ ω γ) * t) - 1) -
      oscillatorLambda₁ ω γ * Real.exp (-2 * oscillatorLambda₁ ω γ * t) -
      oscillatorLambda₂ ω γ * Real.exp (-2 * oscillatorLambda₂ ω γ * t))

/-- Definitional expansion of `oscillatorVelVar`. -/
theorem oscillatorVelVar_def (ω γ β t : ℝ) : oscillatorVelVar ω γ β t =
    (γ * β⁻¹ / (oscillatorLambda₁ ω γ - oscillatorLambda₂ ω γ) ^ 2) *
      ((oscillatorLambda₁ ω γ + oscillatorLambda₂ ω γ) + 4 * oscillatorLambda₁ ω γ *
          oscillatorLambda₂ ω γ / (oscillatorLambda₁ ω γ + oscillatorLambda₂ ω γ) *
          (Real.exp (-(oscillatorLambda₁ ω γ + oscillatorLambda₂ ω γ) * t) - 1) -
        oscillatorLambda₁ ω γ * Real.exp (-2 * oscillatorLambda₁ ω γ * t) -
        oscillatorLambda₂ ω γ * Real.exp (-2 * oscillatorLambda₂ ω γ * t)) := rfl

/-- Exact mean `\bar{m}(t) = e^{-\lambda_2 t} x_0` of the reduced Ornstein–Uhlenbeck process. -/
def oscillatorReducedMean (ω γ x₀ t : ℝ) : ℝ := Real.exp (-oscillatorLambda₂ ω γ * t) * x₀

/-- Definitional expansion of `oscillatorReducedMean`. -/
theorem oscillatorReducedMean_def (ω γ x₀ t : ℝ) :
    oscillatorReducedMean ω γ x₀ t = Real.exp (-oscillatorLambda₂ ω γ * t) * x₀ := rfl

/-- Exact variance `\bar{\sigma}(t) = (\omega^2 \beta)^{-1} (1 - e^{-2\lambda_2 t})` of the
reduced Ornstein–Uhlenbeck process. -/
def oscillatorReducedVar (ω γ β t : ℝ) : ℝ :=
  (ω ^ 2 * β)⁻¹ * (1 - Real.exp (-2 * oscillatorLambda₂ ω γ * t))

/-- Definitional expansion of `oscillatorReducedVar`. -/
theorem oscillatorReducedVar_def (ω γ β t : ℝ) : oscillatorReducedVar ω γ β t =
    (ω ^ 2 * β)⁻¹ * (1 - Real.exp (-2 * oscillatorLambda₂ ω γ * t)) := rfl

/-- Common equilibrium Gaussian measure `\mu_\infty = \mathcal{N}(0, (\beta \omega^2)^{-1})`. -/
def oscillatorEquilibriumMeasure (ω β : ℝ) : Measure ℝ :=
  gaussianReal 0 (Real.toNNReal (β * ω ^ 2)⁻¹)

/-- Definitional expansion of `oscillatorEquilibriumMeasure`. -/
theorem oscillatorEquilibriumMeasure_def (ω β : ℝ) :
    oscillatorEquilibriumMeasure ω β = gaussianReal 0 (Real.toNNReal (β * ω ^ 2)⁻¹) := rfl

/-- `oscillatorEquilibriumMeasure \omega \beta` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureOscillatorEquilibriumMeasure (ω β : ℝ) :
    IsProbabilityMeasure (oscillatorEquilibriumMeasure ω β) := by
  rw [oscillatorEquilibriumMeasure_def]; infer_instance

/-- When `0 ≤ \beta`, `oscillatorEquilibriumMeasure \omega \beta` has variance
`NNReal.mk (\beta \omega^2)⁻¹ _`. -/
theorem oscillatorEquilibriumMeasure_eq_gaussianReal (ω : ℝ) {β : ℝ} (hβ : 0 ≤ β) :
    oscillatorEquilibriumMeasure ω β =
      gaussianReal 0 (NNReal.mk (β * ω ^ 2)⁻¹ (inv_nonneg.mpr (mul_nonneg hβ (sq_nonneg ω)))) := by
  rw [oscillatorEquilibriumMeasure_def]; congr 1; apply NNReal.coe_injective
  exact Real.coe_toNNReal _ (inv_nonneg.mpr (mul_nonneg hβ (sq_nonneg ω)))

/-- Reduced Ornstein–Uhlenbeck Markov transition kernel. -/
def reducedOUKernel (ω γ β t : ℝ) : Kernel ℝ ℝ := ornsteinUhlenbeckKernel (oscillatorLambda₂ ω γ)
  0 (Real.sqrt (2 * (oscillatorLambda₂ ω γ / (ω ^ 2 * β)))) t

/-- Definitional expansion of `reducedOUKernel`. -/
theorem reducedOUKernel_def (ω γ β t : ℝ) : reducedOUKernel ω γ β t =
    ornsteinUhlenbeckKernel (oscillatorLambda₂ ω γ) 0
      (Real.sqrt (2 * (oscillatorLambda₂ ω γ / (ω ^ 2 * β)))) t := rfl

/-- Every `reducedOUKernel` is a Markov kernel on `ℝ`. -/
instance instIsMarkovKernelReducedOUKernel (ω γ β t : ℝ) :
    IsMarkovKernel (reducedOUKernel ω γ β t) := by rw [reducedOUKernel_def]; infer_instance

/-- Pointwise evaluation of `reducedOUKernel`. -/
@[simp, grind =]
theorem reducedOUKernel_apply (ω γ β t x₀ : ℝ) : reducedOUKernel ω γ β t x₀ = gaussianReal
    (ornsteinUhlenbeckMean (oscillatorLambda₂ ω γ) 0 t x₀) (ornsteinUhlenbeckVar
      (oscillatorLambda₂ ω γ) (Real.sqrt (2 * (oscillatorLambda₂ ω γ / (ω ^ 2 * β)))) t) := by
  rw [reducedOUKernel_def, ornsteinUhlenbeckKernel_apply]

/-- First-coordinate position marginal `\mu_t` of the 2D Brownian oscillator law. -/
def oscillatorPosMarginal (ω γ β x₀ v₀ t : ℝ) : Measure ℝ :=
  (linearDiffusionLaw (oscillatorDriftMatrix ω γ) (oscillatorDiffMatrix γ β)
    (WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then x₀ else v₀)) 0 t).map (fun z ↦ z 0)

/-- Definitional expansion of `oscillatorPosMarginal`. -/
theorem oscillatorPosMarginal_def (ω γ β x₀ v₀ t : ℝ) : oscillatorPosMarginal ω γ β x₀ v₀ t =
    (linearDiffusionLaw (oscillatorDriftMatrix ω γ) (oscillatorDiffMatrix γ β)
      (WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then x₀ else v₀)) 0 t).map (fun z ↦ z 0) := rfl

/-- Every `oscillatorPosMarginal` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureOscillatorPosMarginal (ω γ β x₀ v₀ t : ℝ) :
    IsProbabilityMeasure (oscillatorPosMarginal ω γ β x₀ v₀ t) := by
  rw [oscillatorPosMarginal_def]; infer_instance

private lemma exp_smul_oscillatorDriftMatrix {ω γ : ℝ} (hω : 0 < ω) (hγ : 2 * ω < γ) (t : ℝ) :
    NormedSpace.exp (t • oscillatorDriftMatrix ω γ) =
      twoByTwo (oscillatorPosCoeff ω γ t) (oscillatorVelCoeff ω γ t)
        (ω ^ 2 * (Real.exp (-oscillatorLambda₁ ω γ * t) -
            Real.exp (-oscillatorLambda₂ ω γ * t)) /
          (oscillatorLambda₁ ω γ - oscillatorLambda₂ ω γ))
        ((oscillatorLambda₁ ω γ * Real.exp (-oscillatorLambda₁ ω γ * t) -
            oscillatorLambda₂ ω γ * Real.exp (-oscillatorLambda₂ ω γ * t)) /
          (oscillatorLambda₁ ω γ - oscillatorLambda₂ ω γ)) := by
  have hdisc_eq : (0 - (-γ)) ^ 2 + 4 * 1 * (-(ω ^ 2)) = γ ^ 2 - 4 * ω ^ 2 := by ring
  have hdisc : 0 < (0 - (-γ)) ^ 2 + 4 * 1 * (-(ω ^ 2)) := by
    rw [hdisc_eq]; exact oscillatorLambda_disc_pos hω hγ
  rw [oscillatorDriftMatrix_def]
  have hexp := exp_smul_twoByTwo_eq_of_disc_pos hdisc t
  set Δ : ℝ := Real.sqrt (γ ^ 2 - 4 * ω ^ 2)
  set lam₁ := oscillatorLambda₁ ω γ with hlam₁; set lam₂ := oscillatorLambda₂ ω γ with hlam₂
  have hΔ_eq : Δ = lam₁ - lam₂ := (oscillatorLambda_sub ω γ).symm
  have hΔ_ne : Δ ≠ 0 := (Real.sqrt_pos.mpr (oscillatorLambda_disc_pos hω hγ)).ne'
  have hadd : lam₁ + lam₂ = γ := oscillatorLambda_add ω γ
  have hl2 : t * (0 + -γ) / 2 + t * Δ / 2 = -lam₂ * t := by
    rw [hΔ_eq]; linear_combination t / 2 * hadd
  have hl1 : t * (0 + -γ) / 2 + -(t * Δ / 2) = -lam₁ * t := by
    rw [hΔ_eq]; linear_combination t / 2 * hadd
  have hcosh : Real.exp (t * (0 + -γ) / 2) * Real.cosh (t * Δ / 2) =
      (Real.exp (-lam₂ * t) + Real.exp (-lam₁ * t)) / 2 := by
    rw [Real.cosh_eq, ← mul_div_assoc, mul_add, ← Real.exp_add, ← Real.exp_add, hl2, hl1]
  have hsinh : Real.exp (t * (0 + -γ) / 2) * Real.sinh (t * Δ / 2) =
      (Real.exp (-lam₂ * t) - Real.exp (-lam₁ * t)) / 2 := by
    rw [Real.sinh_eq, ← mul_div_assoc, mul_sub, ← Real.exp_add, ← Real.exp_add, hl2, hl1]
  rw [hexp]; simp only [hdisc_eq]; change Δ⁻¹ • twoByTwo _ _ _ _ = _
  rw [twoByTwo_smul]; ext i j
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl <;>
    rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl
  · simp only [twoByTwo_apply_zero_zero, oscillatorPosCoeff_def]
    rw [mul_add, mul_left_comm (Real.exp _), mul_left_comm (Real.exp _), hcosh, hsinh,
      ← oscillatorLambda_sub ω γ, ← hlam₁, ← hlam₂, ← hΔ_eq]
    field_simp [hΔ_ne]; rw [hΔ_eq, ← hadd]; ring
  · simp only [twoByTwo_apply_zero_one, oscillatorVelCoeff_def]
    rw [mul_assoc (2 * 1), hsinh, ← hΔ_eq, hlam₁, hlam₂]; field_simp [hΔ_ne]
  · simp only [twoByTwo_apply_one_zero]
    rw [mul_assoc (2 * -(ω ^ 2)), hsinh, ← hΔ_eq, hlam₁, hlam₂]; field_simp [hΔ_ne]; ring
  · simp only [twoByTwo_apply_one_one]
    rw [mul_add, mul_left_comm (Real.exp _), mul_left_comm (Real.exp _), hcosh, hsinh,
      ← oscillatorLambda_sub ω γ, ← hlam₁, ← hlam₂, ← hΔ_eq]
    field_simp [hΔ_ne]; rw [hΔ_eq, ← hadd]; ring

/-- Exact mean vector `linearDiffusionMean C (x_0, v_0) t = (m(t), m_v(t))`. -/
theorem linearDiffusionMean_oscillator_eq {ω γ : ℝ} (hω : 0 < ω) (hγ : 2 * ω < γ) (x₀ v₀ t : ℝ) :
    linearDiffusionMean (oscillatorDriftMatrix ω γ)
        (WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then x₀ else v₀)) t =
      WithLp.toLp 2 (fun i : Fin 2 ↦
        if i = 0 then oscillatorMean ω γ x₀ v₀ t else oscillatorVelMean ω γ x₀ v₀ t) := by
  rw [linearDiffusionMean_def, exp_smul_oscillatorDriftMatrix hω hγ t]; ext i
  fin_cases i <;> simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, oscillatorMean_def, oscillatorVelMean_def]

private lemma hasDerivAt_exp_const_mul (c s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ Real.exp (c * r)) (c * Real.exp (c * s)) s :=
  (((hasDerivAt_id s).const_mul c).exp).congr_deriv (by simp [mul_comm])

private lemma exp_neg_add_mul (a b s : ℝ) :
    Real.exp (-(a + b) * s) = Real.exp (-a * s) * Real.exp (-b * s) ∧
      Real.exp (-2 * a * s) = Real.exp (-a * s) ^ 2 :=
  ⟨by rw [← Real.exp_add]; congr 1; ring, by rw [sq, ← Real.exp_add]; congr 1; ring⟩

private lemma hasDerivAt_oscillatorVar {ω γ β : ℝ} (hω : 0 < ω) (hγ : 2 * ω < γ) (s : ℝ) :
    HasDerivAt (oscillatorVar ω γ β)
      (2 * (γ * β⁻¹) * oscillatorVelCoeff ω γ s * oscillatorVelCoeff ω γ s) s := by
  have hadd := oscillatorLambda_add ω γ
  have hsum_ne : oscillatorLambda₁ ω γ + oscillatorLambda₂ ω γ ≠ 0 := by rw [hadd]; linarith
  have hbr := ((((hasDerivAt_const s ((oscillatorLambda₁ ω γ + oscillatorLambda₂ ω γ) /
      (oscillatorLambda₁ ω γ * oscillatorLambda₂ ω γ))).add
    (((hasDerivAt_exp_const_mul (-(oscillatorLambda₁ ω γ + oscillatorLambda₂ ω γ))
      s).sub_const 1).const_mul (4 / (oscillatorLambda₁ ω γ + oscillatorLambda₂ ω γ)))).sub
    ((hasDerivAt_exp_const_mul (-2 * oscillatorLambda₁ ω γ) s).const_mul
      (oscillatorLambda₁ ω γ)⁻¹)).sub ((hasDerivAt_exp_const_mul (-2 * oscillatorLambda₂ ω γ)
      s).const_mul (oscillatorLambda₂ ω γ)⁻¹)).const_mul
    (γ * β⁻¹ / (oscillatorLambda₁ ω γ - oscillatorLambda₂ ω γ) ^ 2)
  refine hbr.congr_deriv ?_
  obtain ⟨hp, h1s⟩ := exp_neg_add_mul (oscillatorLambda₁ ω γ) (oscillatorLambda₂ ω γ) s
  rw [oscillatorVelCoeff_def, hp, h1s, (exp_neg_add_mul (oscillatorLambda₂ ω γ) 0 s).2]
  field_simp [hsum_ne, (oscillatorLambda₁_pos hω hγ).ne', (oscillatorLambda₂_pos hω hγ).ne',
    (oscillatorLambda₂_lt_oscillatorLambda₁ hω hγ).ne']; ring

private lemma hasDerivAt_oscillatorCrossVar (ω γ β s : ℝ) :
    HasDerivAt (oscillatorCrossVar ω γ β)
      (2 * (γ * β⁻¹) * oscillatorVelCoeff ω γ s *
        ((oscillatorLambda₁ ω γ * Real.exp (-oscillatorLambda₁ ω γ * s) -
            oscillatorLambda₂ ω γ * Real.exp (-oscillatorLambda₂ ω γ * s)) /
          (oscillatorLambda₁ ω γ - oscillatorLambda₂ ω γ))) s := by
  have hfun : oscillatorCrossVar ω γ β = fun r ↦
      (γ * β⁻¹ / (oscillatorLambda₁ ω γ - oscillatorLambda₂ ω γ) ^ 2) *
        (Real.exp (-2 * oscillatorLambda₁ ω γ * r) -
          2 * Real.exp (-(oscillatorLambda₁ ω γ + oscillatorLambda₂ ω γ) * r) +
          Real.exp (-2 * oscillatorLambda₂ ω γ * r)) := funext fun r ↦ by
    obtain ⟨hp, h1s⟩ := exp_neg_add_mul (oscillatorLambda₁ ω γ) (oscillatorLambda₂ ω γ) r
    rw [oscillatorCrossVar_def, sub_sq, hp, h1s, (exp_neg_add_mul (oscillatorLambda₂ ω γ) 0 r).2]
    ring
  rw [hfun]; refine ((((hasDerivAt_exp_const_mul (-2 * oscillatorLambda₁ ω γ) s).sub
    ((hasDerivAt_exp_const_mul (-(oscillatorLambda₁ ω γ + oscillatorLambda₂ ω γ)) s).const_mul
      2)).add (hasDerivAt_exp_const_mul (-2 * oscillatorLambda₂ ω γ) s)).const_mul _).congr_deriv ?_
  obtain ⟨hp, h1s⟩ := exp_neg_add_mul (oscillatorLambda₁ ω γ) (oscillatorLambda₂ ω γ) s
  rw [oscillatorVelCoeff_def, hp, h1s, (exp_neg_add_mul (oscillatorLambda₂ ω γ) 0 s).2]
  field_simp; ring

private lemma hasDerivAt_oscillatorVelVar {ω γ β : ℝ} (hω : 0 < ω) (hγ : 2 * ω < γ) (s : ℝ) :
    HasDerivAt (oscillatorVelVar ω γ β)
      (2 * (γ * β⁻¹) * ((oscillatorLambda₁ ω γ * Real.exp (-oscillatorLambda₁ ω γ * s) -
            oscillatorLambda₂ ω γ * Real.exp (-oscillatorLambda₂ ω γ * s)) /
          (oscillatorLambda₁ ω γ - oscillatorLambda₂ ω γ)) *
        ((oscillatorLambda₁ ω γ * Real.exp (-oscillatorLambda₁ ω γ * s) -
            oscillatorLambda₂ ω γ * Real.exp (-oscillatorLambda₂ ω γ * s)) /
          (oscillatorLambda₁ ω γ - oscillatorLambda₂ ω γ))) s := by
  have hadd := oscillatorLambda_add ω γ
  have hsum_ne : oscillatorLambda₁ ω γ + oscillatorLambda₂ ω γ ≠ 0 := by rw [hadd]; linarith
  have hbr := ((((hasDerivAt_const s (oscillatorLambda₁ ω γ + oscillatorLambda₂ ω γ)).add
    (((hasDerivAt_exp_const_mul (-(oscillatorLambda₁ ω γ + oscillatorLambda₂ ω γ))
      s).sub_const 1).const_mul (4 * oscillatorLambda₁ ω γ * oscillatorLambda₂ ω γ /
        (oscillatorLambda₁ ω γ + oscillatorLambda₂ ω γ)))).sub
    ((hasDerivAt_exp_const_mul (-2 * oscillatorLambda₁ ω γ) s).const_mul
      (oscillatorLambda₁ ω γ))).sub ((hasDerivAt_exp_const_mul (-2 * oscillatorLambda₂ ω γ)
      s).const_mul (oscillatorLambda₂ ω γ))).const_mul
    (γ * β⁻¹ / (oscillatorLambda₁ ω γ - oscillatorLambda₂ ω γ) ^ 2)
  refine hbr.congr_deriv ?_
  obtain ⟨hp, h1s⟩ := exp_neg_add_mul (oscillatorLambda₁ ω γ) (oscillatorLambda₂ ω γ) s
  rw [hp, h1s, (exp_neg_add_mul (oscillatorLambda₂ ω γ) 0 s).2]
  field_simp [hsum_ne, (oscillatorLambda₂_lt_oscillatorLambda₁ hω hγ).ne']; ring

private lemma oscillatorVar_zero {ω γ β : ℝ} (hω : 0 < ω) (hγ : 2 * ω < γ) :
    oscillatorVar ω γ β 0 = 0 := by
  rw [oscillatorVar_def]; simp only [mul_zero, Real.exp_zero, sub_self, mul_one]
  field_simp [(oscillatorLambda₁_pos hω hγ).ne', (oscillatorLambda₂_pos hω hγ).ne']; ring

section CovL2

open scoped Matrix.Norms.L2Operator

private lemma continuous_exp_smul_oscillator {ω γ β : ℝ} : Continuous fun s : ℝ ↦
    NormedSpace.exp (s • oscillatorDriftMatrix ω γ) * oscillatorDiffMatrix γ β *
      NormedSpace.exp (s • (oscillatorDriftMatrix ω γ)ᵀ) := by
  let : NormedAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℝ) := .restrictScalars ℚ ℝ _
  exact ((NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)).mul
    continuous_const).mul (NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const))

/-- Exact `2 × 2` transient covariance matrix `linearDiffusionCov C D 0 t` of the underdamped
Brownian oscillator. -/
theorem linearDiffusionCov_oscillator_eq {ω γ : ℝ} (hω : 0 < ω) (hγ : 2 * ω < γ) (β t : ℝ) :
    linearDiffusionCov (oscillatorDriftMatrix ω γ) (oscillatorDiffMatrix γ β) 0 t =
      twoByTwo (oscillatorVar ω γ β t) (oscillatorCrossVar ω γ β t)
        (oscillatorCrossVar ω γ β t) (oscillatorVelVar ω γ β t) := by
  rw [linearDiffusionCov_def, Matrix.mul_zero, Matrix.zero_mul, zero_add]
  have hint : IntervalIntegrable (fun s : ℝ ↦
      NormedSpace.exp (s • oscillatorDriftMatrix ω γ) * oscillatorDiffMatrix γ β *
        NormedSpace.exp (s • (oscillatorDriftMatrix ω γ)ᵀ)) volume 0 t :=
    (continuous_exp_smul_oscillator (ω := ω) (γ := γ) (β := β)).intervalIntegrable 0 t
  ext i j; rw [Matrix.smul_apply, smul_eq_mul]
  let e : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ := (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap
  change 2 * e (∫ s in (0 : ℝ)..t, _) = _; rw [← e.intervalIntegral_comp_comm hint]
  have hintegrand : ∀ s : ℝ,
      2 * e (NormedSpace.exp (s • oscillatorDriftMatrix ω γ) * oscillatorDiffMatrix γ β *
        NormedSpace.exp (s • (oscillatorDriftMatrix ω γ)ᵀ)) =
      2 * (γ * β⁻¹) * (if i = 0 then oscillatorVelCoeff ω γ s else
          (oscillatorLambda₁ ω γ * Real.exp (-oscillatorLambda₁ ω γ * s) -
            oscillatorLambda₂ ω γ * Real.exp (-oscillatorLambda₂ ω γ * s)) /
            (oscillatorLambda₁ ω γ - oscillatorLambda₂ ω γ)) *
        (if j = 0 then oscillatorVelCoeff ω γ s else
          (oscillatorLambda₁ ω γ * Real.exp (-oscillatorLambda₁ ω γ * s) -
            oscillatorLambda₂ ω γ * Real.exp (-oscillatorLambda₂ ω γ * s)) /
            (oscillatorLambda₁ ω γ - oscillatorLambda₂ ω γ)) := fun s ↦ by
    change 2 * (NormedSpace.exp (s • oscillatorDriftMatrix ω γ) * oscillatorDiffMatrix γ β *
      NormedSpace.exp (s • (oscillatorDriftMatrix ω γ)ᵀ)) i j = _
    rw [show NormedSpace.exp (s • (oscillatorDriftMatrix ω γ)ᵀ) =
        (NormedSpace.exp (s • oscillatorDriftMatrix ω γ))ᵀ from
      by rw [← Matrix.transpose_smul, Matrix.exp_transpose],
      exp_smul_oscillatorDriftMatrix hω hγ s]
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, oscillatorDiffMatrix_apply,
        oscillatorVelCoeff_def] <;> ring
  rw [← intervalIntegral.integral_const_mul]; simp_rw [hintegrand]
  have hcont_b : Continuous (oscillatorVelCoeff ω γ) := by
    rw [show oscillatorVelCoeff ω γ = fun s ↦
      (Real.exp (-oscillatorLambda₂ ω γ * s) - Real.exp (-oscillatorLambda₁ ω γ * s)) /
        (oscillatorLambda₁ ω γ - oscillatorLambda₂ ω γ) from funext (oscillatorVelCoeff_def ω γ)]
    fun_prop
  have hc0 : oscillatorCrossVar ω γ β 0 = 0 := by simp [oscillatorCrossVar_def]
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl <;>
    rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl
  · simp only [↓reduceIte, twoByTwo_apply_zero_zero]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hasDerivAt_oscillatorVar hω hγ s (β := β))
      (((continuous_const.mul hcont_b).mul hcont_b).intervalIntegrable 0 t)
    rwa [oscillatorVar_zero hω hγ, sub_zero] at hftc
  · simp only [↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, twoByTwo_apply_zero_one]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦
      hasDerivAt_oscillatorCrossVar ω γ β s) (((continuous_const.mul hcont_b).mul
      (by fun_prop)).intervalIntegrable 0 t)
    rwa [hc0, sub_zero] at hftc
  · simp only [↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, twoByTwo_apply_one_zero]
    rw [show (fun s : ℝ ↦ 2 * (γ * β⁻¹) * ((oscillatorLambda₁ ω γ * Real.exp
          (-oscillatorLambda₁ ω γ * s) - oscillatorLambda₂ ω γ * Real.exp
          (-oscillatorLambda₂ ω γ * s)) / (oscillatorLambda₁ ω γ - oscillatorLambda₂ ω γ)) *
          oscillatorVelCoeff ω γ s) = fun s : ℝ ↦ 2 * (γ * β⁻¹) * oscillatorVelCoeff ω γ s *
          ((oscillatorLambda₁ ω γ * Real.exp (-oscillatorLambda₁ ω γ * s) - oscillatorLambda₂ ω γ *
            Real.exp (-oscillatorLambda₂ ω γ * s)) / (oscillatorLambda₁ ω γ -
            oscillatorLambda₂ ω γ)) from funext fun s ↦ by ring]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦
      hasDerivAt_oscillatorCrossVar ω γ β s) (((continuous_const.mul hcont_b).mul
      (by fun_prop)).intervalIntegrable 0 t)
    rwa [hc0, sub_zero] at hftc
  · simp only [Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte, twoByTwo_apply_one_one]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦
      hasDerivAt_oscillatorVelVar hω hγ s (β := β)) ((by fun_prop : Continuous _).intervalIntegrable
      0 t)
    rwa [show oscillatorVelVar ω γ β 0 = 0 by simp [oscillatorVelVar_def], sub_zero] at hftc

end CovL2

/-- Nonnegativity of `oscillatorVar \omega \gamma \beta t` for `t \ge 0`. -/
theorem oscillatorVar_nonneg {ω γ β t : ℝ} (hω : 0 < ω) (hγ : 2 * ω < γ) (hβ : 0 < β)
    (ht : 0 ≤ t) : 0 ≤ oscillatorVar ω γ β t := by
  have hpsd := posSemidef_linearDiffusionCov (oscillatorDriftMatrix ω γ) Matrix.PosSemidef.zero
    (posSemidef_oscillatorDiffMatrix (γ := γ) (by linarith) hβ.le) ht
  have hdiag : 0 ≤ (linearDiffusionCov (oscillatorDriftMatrix ω γ)
      (oscillatorDiffMatrix γ β) 0 t) 0 0 := hpsd.diag_nonneg
  rwa [linearDiffusionCov_oscillator_eq hω hγ β t, twoByTwo_apply_zero_zero] at hdiag

/-- Nonnegativity of `oscillatorReducedVar \omega \gamma \beta t` for `t \ge 0`. -/
theorem oscillatorReducedVar_nonneg {ω γ β t : ℝ} (hω : 0 < ω) (hγ : 2 * ω < γ) (hβ : 0 < β)
    (ht : 0 ≤ t) : 0 ≤ oscillatorReducedVar ω γ β t := by
  rw [oscillatorReducedVar_def]
  have hexp : Real.exp (-2 * oscillatorLambda₂ ω γ * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [oscillatorLambda₂_pos hω hγ])
  exact mul_nonneg (inv_nonneg.mpr (by positivity)) (by linarith)

/-- Evaluation of `reducedOUKernel` as a `1`-dimensional Gaussian law for `t \ge 0`. -/
theorem reducedOUKernel_eq_gaussianReal {ω γ β t : ℝ} (hω : 0 < ω) (hγ : 2 * ω < γ)
    (hβ : 0 < β) (ht : 0 ≤ t) (x₀ : ℝ) :
    reducedOUKernel ω γ β t x₀ = gaussianReal (oscillatorReducedMean ω γ x₀ t)
      (NNReal.mk (oscillatorReducedVar ω γ β t) (oscillatorReducedVar_nonneg hω hγ hβ ht)) := by
  have h2 := oscillatorLambda₂_pos hω hγ
  rw [reducedOUKernel_apply, ornsteinUhlenbeckMean_apply]
  congr 1
  · rw [oscillatorReducedMean_def]; ring
  · apply NNReal.coe_injective
    rw [coe_ornsteinUhlenbeckVar h2 ht, NNReal.coe_mk, oscillatorReducedVar_def,
      Real.sq_sqrt (by positivity)]; field_simp [h2.ne']

/-- Evaluation of `oscillatorPosMarginal` as a `1`-dimensional Gaussian law for `t \ge 0`. -/
theorem oscillatorPosMarginal_eq_gaussianReal {ω γ β t : ℝ} (hω : 0 < ω) (hγ : 2 * ω < γ)
    (hβ : 0 < β) (ht : 0 ≤ t) (x₀ v₀ : ℝ) :
    oscillatorPosMarginal ω γ β x₀ v₀ t = gaussianReal (oscillatorMean ω γ x₀ v₀ t)
      (NNReal.mk (oscillatorVar ω γ β t) (oscillatorVar_nonneg hω hγ hβ ht)) := by
  have hpsd := posSemidef_linearDiffusionCov (oscillatorDriftMatrix ω γ) Matrix.PosSemidef.zero
    (posSemidef_oscillatorDiffMatrix (γ := γ) (by linarith) hβ.le) ht
  have hmp := (measurePreserving_eval_multivariateGaussian (μ := linearDiffusionMean
    (oscillatorDriftMatrix ω γ)
    (WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then x₀ else v₀)) t) hpsd (i := 0)).map_eq
  rw [oscillatorPosMarginal_def, linearDiffusionLaw_def, hmp,
    linearDiffusionMean_oscillator_eq hω hγ x₀ v₀ t,
    linearDiffusionCov_oscillator_eq hω hγ β t]
  simp only [↓reduceIte, twoByTwo_apply_zero_zero]
  congr 1; exact NNReal.coe_injective (Real.coe_toNNReal _ (oscillatorVar_nonneg hω hγ hβ ht))

/-- Position marginal, reduced Ornstein–Uhlenbeck kernel, and equilibrium invariance: position
marginal of `linearDiffusionLaw`, `reducedOUKernel` evaluation,
and invariance of `oscillatorEquilibriumMeasure \omega \beta`. -/
theorem theorem_3_1_i {ω γ β t : ℝ} (hω : 0 < ω) (hγ : 2 * ω < γ) (hβ : 0 < β)
    (ht : 0 ≤ t) (x₀ v₀ : ℝ) :
    (linearDiffusionLaw (oscillatorDriftMatrix ω γ) (oscillatorDiffMatrix γ β)
        (WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then x₀ else v₀)) 0 t).map (fun z ↦ z 0) =
        gaussianReal (oscillatorMean ω γ x₀ v₀ t)
          (NNReal.mk (oscillatorVar ω γ β t) (oscillatorVar_nonneg hω hγ hβ ht)) ∧
      reducedOUKernel ω γ β t x₀ = gaussianReal (oscillatorReducedMean ω γ x₀ t)
        (NNReal.mk (oscillatorReducedVar ω γ β t)
          (oscillatorReducedVar_nonneg hω hγ hβ ht)) ∧
      (reducedOUKernel ω γ β t).Invariant (oscillatorEquilibriumMeasure ω β) := by
  refine ⟨oscillatorPosMarginal_eq_gaussianReal hω hγ hβ ht x₀ v₀,
    reducedOUKernel_eq_gaussianReal hω hγ hβ ht x₀, ?_⟩
  have h2 := oscillatorLambda₂_pos hω hγ
  have hstat : ornsteinUhlenbeckStationaryMeasure (oscillatorLambda₂ ω γ) 0
      (Real.sqrt (2 * (oscillatorLambda₂ ω γ / (ω ^ 2 * β)))) =
      oscillatorEquilibriumMeasure ω β := by
    rw [ornsteinUhlenbeckStationaryMeasure_def, oscillatorEquilibriumMeasure_def]
    congr 1; apply NNReal.coe_injective
    rw [Real.sq_sqrt (by positivity)]; congr 1; field_simp [h2.ne']
  rw [reducedOUKernel_def, ← hstat]
  exact invariant_ornsteinUhlenbeckKernel h2 ht 0
    (Real.sqrt (2 * (oscillatorLambda₂ ω γ / (ω ^ 2 * β))))

end ExactSolutions


end Papers.arxiv_2304_00307

end
