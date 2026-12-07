/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malong Ke, Zhen Gao, Mingyu Zhou, Dezhi
   Zheng, Derrick Wing Kwan Ng, H. Vincent Poor, "Next-Generation URLLC with Massive Devices: A
   Unified Semi-Blind Detection Framework for Sourced and Unsourced Random Access",
   arXiv:2303.04414 (v2), https://arxiv.org/abs/2303.04414. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.GaussianMixture.ProperComplex
public import Papers.arxiv_2303_04414.SystemModel
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.PDF

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Bayesian JCSE Updates, Conjugate Posteriors, and Constellation Inference

Formalization of Section V-B of arXiv:2303.04414v2 (`manuscript.tex:581–759`): factorized complex
AWGN likelihood (`Eq_likelihood`), scalar complex Gaussian conjugacy (`Eq_postVarRx`,
`Eq_postMeanRx`), spike-and-slab channel prior (`Eq_chPri`) and posterior moments
(`Eq_varD`–`Eq_postVarCh`), and discrete constellation Bayes updates (`Eq_sigPri`,
`Eq_postMeanSig`, `Eq_postVarSig`).

## Main mathematical identities

* **Spike-and-slab log-likelihood ratio**: The exact log-likelihood ratio between the Gaussian slab
  marginal `CN(q̂; μ, τ + v_q)` and the spike marginal `CN(q̂; 0, v_q)` is
  `ln(v_q / (τ + v_q)) + |q̂|² / v_q - |q̂ - μ|² / (τ + v_q)` (`spikeSlabTrueLLR`, verified in
  `spikeSlabPostRatio_trueLLR_eq_bayes` and contrasted with `spikeSlabPaperLLR` in
  `disproof_eq_interVarL`).
* **Discrete constellation posterior moments**: Completing the square in `-|r̂ - s_m|² / v_r`
  yields the exponent `(-|s_m|² + 2 Re(r̂* s_m)) / v_r` (`discreteBayes_exponent_identity`), and the
  posterior variance equals `E[|x|² | r̂] - |E[x | r̂]|²`
  (`discreteBayesVar_eq_secondMoment_sub_normSq`, contrasted with `paperConstellationMean` and
  `paperConstellationVar` in `disproof_eq_postMeanSig` and `disproof_eq_postVarSig`).
-/

public section

noncomputable section

open MeasureTheory Real TauCeti TauCeti.Probability ProbabilityTheory
open scoped BigOperators ComplexConjugate ComplexOrder ENNReal Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2303_04414

/-! ### Private Helpers -/

private theorem unit_dot_smul_one_mulVec (c : ℂ) (x y : Unit → ℂ) :
    star x ⬝ᵥ ((c • (1 : Matrix Unit Unit ℂ)) *ᵥ y) = c * (star (x ()) * y ()) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte,
    smul_eq_mul, mul_one, Fintype.sum_unique]
  change star (x ()) * (c * y ()) = _; ring

private theorem posDef_smul_one_unit {v : ℝ} (hv : 0 < v) :
    ((v : ℂ) • (1 : Matrix Unit Unit ℂ)).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]; refine ⟨by ext ⟨⟩ ⟨⟩; simp, fun x hx ↦ ?_⟩
  have hx0 : x () ≠ 0 := fun h ↦ hx (funext fun ⟨⟩ ↦ h)
  rw [unit_dot_smul_one_mulVec, Complex.star_def, mul_comm (conj (x ())), Complex.mul_conj,
    Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul]
  exact Complex.pos_iff.mpr ⟨mul_pos hv (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx0)), rfl⟩

private theorem not_posDef_smul_one_unit_of_nonpos {v : ℝ} (hv : v ≤ 0) :
    ¬ ((v : ℂ) • (1 : Matrix Unit Unit ℂ)).PosDef := fun hPos ↦ by
  have h0 := hPos.dotProduct_mulVec_pos (x := fun _ : Unit ↦ (1 : ℂ))
    (fun h ↦ one_ne_zero (congrFun h ()))
  rw [unit_dot_smul_one_mulVec, star_one, mul_one, mul_one] at h0
  exact absurd (Complex.pos_iff.mp h0).1 (not_lt.mpr hv)

private theorem smul_one_unit_inv {v : ℝ} (hv : v ≠ 0) :
    ((v : ℂ) • (1 : Matrix Unit Unit ℂ))⁻¹ = ((v⁻¹ : ℝ) : ℂ) • (1 : Matrix Unit Unit ℂ) :=
  Matrix.inv_eq_right_inv <| by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, ← Complex.ofReal_mul,
      mul_inv_cancel₀ hv, Complex.ofReal_one, one_smul]

private theorem smul_one_unit_det (v : ℝ) :
    ((v : ℂ) • (1 : Matrix Unit Unit ℂ)).det = (v : ℂ) := by rw [Matrix.det_unique]; simp

private def evalUnitCLM : (Unit → ℂ) →L[ℝ] ℂ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Unit ↦ ℂ) ()

@[simp] private theorem evalUnitCLM_apply (z : Unit → ℂ) : evalUnitCLM z = z () := rfl

private def twoDotCLM (m : ℂ) : ℂ →L[ℝ] ℝ :=
  (2 * m.re) • Complex.reCLM + (2 * m.im) • Complex.imCLM

@[simp] private theorem twoDotCLM_apply (m z : ℂ) :
    twoDotCLM m z = 2 * m.re * z.re + 2 * m.im * z.im := by simp [twoDotCLM, mul_assoc]

private theorem twoDotCLM_self (m : ℂ) : twoDotCLM m m = 2 * ‖m‖ ^ 2 := by
  rw [twoDotCLM_apply, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

private theorem norm_sq_eq_sub_add_twoDot (z m : ℂ) :
    ‖z‖ ^ 2 = ‖z - m‖ ^ 2 + twoDotCLM m z - ‖m‖ ^ 2 := by
  rw [twoDotCLM_apply, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im]; ring

/-! ### Factorized Likelihood and Scalar AWGN Gaussian Conjugacy -/

/-- Scalar proper complex Gaussian density `CN(z; μ, v)` on `Unit → ℂ`. -/
def scalarComplexGaussianPDF (μ : ℂ) (v : ℝ) (z : ℂ) : ℝ :=
  properComplexGaussianPDFReal (fun _ : Unit ↦ μ) ((v : ℂ) • 1) (fun _ ↦ z)

/-- Defining equation for `scalarComplexGaussianPDF`. -/
theorem scalarComplexGaussianPDF_def (μ : ℂ) (v : ℝ) (z : ℂ) :
    scalarComplexGaussianPDF μ v z =
      properComplexGaussianPDFReal (fun _ : Unit ↦ μ) ((v : ℂ) • 1) (fun _ ↦ z) := by rfl

/-- `scalarComplexGaussianPDF` is everywhere nonnegative. -/
theorem scalarComplexGaussianPDF_nonneg (μ : ℂ) (v : ℝ) (z : ℂ) :
    0 ≤ scalarComplexGaussianPDF μ v z :=
  properComplexGaussianPDFReal_nonneg (fun _ : Unit ↦ μ) ((v : ℂ) • 1) (fun _ ↦ z)

/-- `scalarComplexGaussianPDF` is strictly positive whenever `0 < v`. -/
theorem scalarComplexGaussianPDF_pos (μ : ℂ) {v : ℝ} (hv : 0 < v) (z : ℂ) :
    0 < scalarComplexGaussianPDF μ v z :=
  properComplexGaussianPDFReal_pos (fun _ : Unit ↦ μ) (fun _ ↦ z) (posDef_smul_one_unit hv)

/-- Closed-form scalar proper complex Gaussian density `exp(-‖z - μ‖² / v) / (π * v)`. -/
theorem scalarComplexGaussianPDF_eq_of_pos (μ : ℂ) {v : ℝ} (hv : 0 < v) (z : ℂ) :
    scalarComplexGaussianPDF μ v z = Real.exp (-‖z - μ‖ ^ 2 / v) / (Real.pi * v) := by
  rw [scalarComplexGaussianPDF_def,
    properComplexGaussianPDFReal_of_posDef _ _ (posDef_smul_one_unit hv), smul_one_unit_inv hv.ne',
    smul_one_unit_det, Fintype.card_unit, pow_one, Complex.ofReal_re, unit_dot_smul_one_mulVec]
  change Real.exp (-(↑v⁻¹ * (star (z - μ) * (z - μ))).re) / (Real.pi * v) = _
  rw [Complex.star_def, mul_comm (conj (z - μ)), Complex.mul_conj, Complex.normSq_eq_norm_sq,
    ← Complex.ofReal_mul, Complex.ofReal_re, div_eq_mul_inv, mul_comm v⁻¹]
  simp [div_eq_mul_inv]

private theorem scalarComplexGaussianPDF_eq_zero_of_nonpos (μ : ℂ) {v : ℝ} (hv : v ≤ 0) (z : ℂ) :
    scalarComplexGaussianPDF μ v z = 0 := by
  rw [scalarComplexGaussianPDF_def,
    properComplexGaussianPDFReal_of_not_posDef _ _ (not_posDef_smul_one_unit_of_nonpos hv)]

/-- Symmetry of `scalarComplexGaussianPDF` in its mean and evaluation point. -/
theorem scalarComplexGaussianPDF_symm (μ : ℂ) (v : ℝ) (z : ℂ) :
    scalarComplexGaussianPDF μ v z = scalarComplexGaussianPDF z v μ := by
  by_cases hv : 0 < v
  · rw [scalarComplexGaussianPDF_eq_of_pos μ hv z, scalarComplexGaussianPDF_eq_of_pos z hv μ,
      norm_sub_rev]
  · rw [scalarComplexGaussianPDF_eq_zero_of_nonpos _ (not_lt.mp hv),
      scalarComplexGaussianPDF_eq_zero_of_nonpos _ (not_lt.mp hv)]

private theorem scalarComplexGaussianPDF_eval_unit (μ : ℂ) (v : ℝ) (z : Unit → ℂ) :
    scalarComplexGaussianPDF μ v (z ()) =
      properComplexGaussianPDFReal (fun _ : Unit ↦ μ) ((v : ℂ) • 1) z := by
  rw [scalarComplexGaussianPDF_def]

private theorem scalarComplexGaussianPDF_zero_sub_unit (v : ℝ) (y : ℂ) (z : Unit → ℂ) :
    scalarComplexGaussianPDF (z ()) v y =
      properComplexGaussianPDFReal 0 ((v : ℂ) • 1) ((fun _ : Unit ↦ y) - z) := by
  by_cases hv : 0 < v
  · rw [scalarComplexGaussianPDF_eq_of_pos _ hv, show ‖y - z ()‖ = ‖(y - z ()) - 0‖ by simp,
      ← scalarComplexGaussianPDF_eq_of_pos 0 hv, scalarComplexGaussianPDF_def,
      show (fun _ : Unit ↦ (0 : ℂ)) = 0 by ext ⟨⟩; simp,
      show (fun _ : Unit ↦ y - z ()) = (fun _ : Unit ↦ y) - z by ext ⟨⟩; simp]
  · rw [scalarComplexGaussianPDF_eq_zero_of_nonpos _ (not_lt.mp hv),
      properComplexGaussianPDFReal_of_not_posDef _ _
        (not_posDef_smul_one_unit_of_nonpos (not_lt.mp hv))]

/-- Factorized matrix AWGN likelihood `∏_{n,l} CN(Y_{n,l}; Z_{n,l}, σ²)` (`Eq_likelihood`). -/
def matrixAWGNLikelihood {N L : ℕ} (Y Z : Matrix (Fin N) (Fin L) ℂ) (σSq : ℝ) : ℝ :=
  ∏ n : Fin N, ∏ l : Fin L, scalarComplexGaussianPDF (Z n l) σSq (Y n l)

/-- Defining equation for `matrixAWGNLikelihood`. -/
theorem matrixAWGNLikelihood_def {N L : ℕ} (Y Z : Matrix (Fin N) (Fin L) ℂ) (σSq : ℝ) :
    matrixAWGNLikelihood Y Z σSq =
      ∏ n : Fin N, ∏ l : Fin L, scalarComplexGaussianPDF (Z n l) σSq (Y n l) := by rfl

/-- Closed-form matrix AWGN likelihood in terms of `‖Y - Z‖²` (`Eq_likelihood`). -/
theorem matrixAWGNLikelihood_eq {N L : ℕ} (Y Z : Matrix (Fin N) (Fin L) ℂ) {σSq : ℝ}
    (hσ : 0 < σSq) :
    matrixAWGNLikelihood Y Z σSq =
      (Real.pi * σSq)⁻¹ ^ (N * L) * Real.exp (-‖Y - Z‖ ^ 2 / σSq) := by
  rw [matrixAWGNLikelihood_def]
  simp_rw [scalarComplexGaussianPDF_eq_of_pos _ hσ, div_eq_inv_mul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm L N, ← Real.exp_sum]
  congr 2; rw [Matrix.frobenius_norm_sq_eq_sum_normSq]
  simp_rw [Matrix.sub_apply, Complex.normSq_eq_norm_sq, mul_neg]
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.mul_sum, ← Finset.sum_neg_distrib]

/-- Frame-signal specialization of `matrixAWGNLikelihood` for `R = G X + W`. -/
theorem matrixAWGNLikelihood_rxFrameSignal {N K L : ℕ} (G : Matrix (Fin N) (Fin K) ℂ)
    (X : Matrix (Fin K) (Fin L) ℂ) (W : Matrix (Fin N) (Fin L) ℂ) {σSq : ℝ} (hσ : 0 < σSq) :
    matrixAWGNLikelihood (rxFrameSignal G X W) (G * X) σSq =
      (Real.pi * σSq)⁻¹ ^ (N * L) * Real.exp (-‖W‖ ^ 2 / σSq) := by
  rw [matrixAWGNLikelihood_eq _ _ hσ, rxFrameSignal_def, add_sub_cancel_left]

/-- Angular-domain transformation by `dftMatrix N` preserves `matrixAWGNLikelihood`. -/
theorem matrixAWGNLikelihood_angular_eq_spatial {N K L : ℕ} [NeZero N]
    (R : Matrix (Fin N) (Fin L) ℂ) (Ghat : Matrix (Fin N) (Fin K) ℂ)
    (Xhat : Matrix (Fin K) (Fin L) ℂ) (σSq : ℝ) :
    matrixAWGNLikelihood (dftMatrix N * R) ((dftMatrix N * Ghat) * Xhat) σSq =
      matrixAWGNLikelihood R (Ghat * Xhat) σSq := by
  by_cases hσ : 0 < σSq
  · rw [matrixAWGNLikelihood_eq _ _ hσ, matrixAWGNLikelihood_eq _ _ hσ,
      frobenius_angular_eq_spatial]
  · simp [matrixAWGNLikelihood_def, scalarComplexGaussianPDF_eq_zero_of_nonpos _ (not_lt.mp hσ)]

/-- Scalar MMSE posterior variance `v^z = σ² v^p / (σ² + v^p)` (`Eq_postVarRx`). -/
def rxPosteriorVar (σSq vp : ℝ) : ℝ := σSq * vp / (σSq + vp)

/-- Defining equation for `rxPosteriorVar`. -/
theorem rxPosteriorVar_def (σSq vp : ℝ) : rxPosteriorVar σSq vp = σSq * vp / (σSq + vp) := by rfl

/-- Scalar MMSE posterior mean `ẑ = (y v^p + σ² p̂) / (σ² + v^p)` (`Eq_postMeanRx`). -/
def rxPosteriorMean (σSq vp : ℝ) (y phat : ℂ) : ℂ :=
  (y * (vp : ℂ) + (σSq : ℂ) * phat) / ((σSq + vp : ℝ) : ℂ)

/-- Defining equation for `rxPosteriorMean`. -/
theorem rxPosteriorMean_def (σSq vp : ℝ) (y phat : ℂ) :
    rxPosteriorMean σSq vp y phat =
      (y * (vp : ℂ) + (σSq : ℂ) * phat) / ((σSq + vp : ℝ) : ℂ) := by rfl

/-- `properComplexGaussianPosteriorCov` on `Unit` matches `(rxPosteriorVar σSq vp) • 1`. -/
theorem properComplexGaussianPosteriorCov_unit_eq {σSq vp : ℝ} (hsum : σSq + vp ≠ 0) :
    properComplexGaussianPosteriorCov ((vp : ℂ) • (1 : Matrix Unit Unit ℂ)) ((σSq : ℂ) • 1) =
      (rxPosteriorVar σSq vp : ℂ) • 1 := by
  rw [properComplexGaussianPosteriorCov_def, ← add_smul, ← Complex.ofReal_add, add_comm vp σSq,
    smul_one_unit_inv hsum, rxPosteriorVar_def]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]; congr 1; push_cast; ring

/-- `properComplexGaussianPosteriorMean` on `Unit` matches `fun _ ↦ rxPosteriorMean σSq vp y
phat`. -/
theorem properComplexGaussianPosteriorMean_unit_eq {σSq vp : ℝ} (hsum : σSq + vp ≠ 0)
    (y phat : ℂ) :
    properComplexGaussianPosteriorMean ((vp : ℂ) • (1 : Matrix Unit Unit ℂ)) ((σSq : ℂ) • 1)
        (fun _ ↦ phat) (fun _ ↦ y) =
      fun _ ↦ rxPosteriorMean σSq vp y phat := by
  ext ⟨⟩
  rw [properComplexGaussianPosteriorMean_def, rxPosteriorMean_def, ← add_smul,
    ← Complex.ofReal_add, add_comm vp σSq, smul_one_unit_inv hsum, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.one_mul, smul_smul, Pi.add_apply, Matrix.smul_mulVec,
    Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Complex.ofReal_inv]
  field_simp [Complex.ofReal_ne_zero.mpr hsum]; push_cast; ring

/-- Pointwise conjugate product factorization for scalar complex Gaussian updates. -/
theorem rxPosterior_conjugate_product {σSq vp : ℝ} (hσ : 0 < σSq) (hvp : 0 < vp)
    (y phat : ℂ) (z : Unit → ℂ) :
    scalarComplexGaussianPDF (z ()) σSq y *
        properComplexGaussianPDFReal (fun _ : Unit ↦ phat) ((vp : ℂ) • 1) z =
      scalarComplexGaussianPDF phat (σSq + vp) y *
        properComplexGaussianPDFReal (fun _ : Unit ↦ rxPosteriorMean σSq vp y phat)
          ((rxPosteriorVar σSq vp : ℂ) • 1) z := by
  have hsum := (add_pos hσ hvp).ne'
  have hCS : ((vp : ℂ) • (1 : Matrix Unit Unit ℂ)) + (σSq : ℂ) • 1 =
      (((σSq + vp : ℝ) : ℂ) • 1) := by rw [← add_smul, ← Complex.ofReal_add, add_comm vp σSq]
  have hfact := properComplexGaussianPDFReal_zero_sub_mul_eq (posDef_smul_one_unit hvp)
    (posDef_smul_one_unit hσ) (fun _ : Unit ↦ phat) (fun _ : Unit ↦ y) z
  rw [scalarComplexGaussianPDF_zero_sub_unit, hfact, hCS,
    properComplexGaussianPosteriorMean_unit_eq hsum y phat,
    properComplexGaussianPosteriorCov_unit_eq hsum, scalarComplexGaussianPDF_def]

/-- Marginal complex Gaussian convolution integrating `z` (`Eq_postVarRx`, `Eq_postMeanRx`). -/
theorem rxPosterior_convolution {σSq vp : ℝ} (hσ : 0 < σSq) (hvp : 0 < vp) (y phat : ℂ) :
    ∫ z : Unit → ℂ,
        scalarComplexGaussianPDF (z ()) σSq y * scalarComplexGaussianPDF phat vp (z ()) =
      scalarComplexGaussianPDF phat (σSq + vp) y := by
  have hpost : 0 < rxPosteriorVar σSq vp := div_pos (mul_pos hσ hvp) (add_pos hσ hvp)
  have heq : (fun z : Unit → ℂ ↦
        scalarComplexGaussianPDF (z ()) σSq y * scalarComplexGaussianPDF phat vp (z ())) =
      fun z : Unit → ℂ ↦ scalarComplexGaussianPDF phat (σSq + vp) y *
        properComplexGaussianPDFReal (fun _ : Unit ↦ rxPosteriorMean σSq vp y phat)
          ((rxPosteriorVar σSq vp : ℂ) • 1) z := by
    ext z; rw [scalarComplexGaussianPDF_eval_unit, rxPosterior_conjugate_product hσ hvp y phat z]
  rw [heq, integral_const_mul,
    integral_properComplexGaussianPDFReal_eq_one _ (posDef_smul_one_unit hpost), mul_one]

private theorem properComplexGaussianPDFReal_unit_integrals (m : ℂ) {v : ℝ} (hv : 0 < v) :
    Integrable (fun h : Unit → ℂ ↦
        properComplexGaussianPDFReal (fun _ : Unit ↦ m) ((v : ℂ) • 1) h • h ()) volume ∧
      (∫ h : Unit → ℂ,
        properComplexGaussianPDFReal (fun _ : Unit ↦ m) ((v : ℂ) • 1) h • h () = m) ∧
      Integrable (fun h : Unit → ℂ ↦
        properComplexGaussianPDFReal (fun _ : Unit ↦ m) ((v : ℂ) • 1) h * ‖h () - m‖ ^ 2) volume ∧
      (∫ h : Unit → ℂ,
        properComplexGaussianPDFReal (fun _ : Unit ↦ m) ((v : ℂ) • 1) h * ‖h () - m‖ ^ 2 = v) := by
  have hmeas := properComplexGaussianMeasure_eq_withDensity (fun _ : Unit ↦ m)
    (posDef_smul_one_unit hv)
  have hae : ∀ᵐ x ∂volume,
      0 ≤ properComplexGaussianPDFReal (fun _ : Unit ↦ m) ((v : ℂ) • 1) x :=
    Filter.Eventually.of_forall (properComplexGaussianPDFReal_nonneg _ _)
  have hm : AEMeasurable (properComplexGaussianPDFReal (fun _ : Unit ↦ m) ((v : ℂ) • 1)) volume :=
    (measurable_properComplexGaussianPDFReal _ _).aemeasurable
  have hid1 : Integrable (fun h : Unit → ℂ ↦ h ())
      (properComplexGaussianMeasure (fun _ : Unit ↦ m) ((v : ℂ) • 1)) :=
    (memLp_apply_properComplexGaussianMeasure _ _ () 1 ENNReal.one_ne_top).integrable le_rfl
  have hid2 : ∫ h : Unit → ℂ, h ()
      ∂properComplexGaussianMeasure (fun _ : Unit ↦ m) ((v : ℂ) • 1) = m := by
    simpa [evalUnitCLM_apply, integral_id_properComplexGaussianMeasure] using
      evalUnitCLM.integral_comp_comm (integrable_pi_iff.mpr fun ⟨⟩ ↦ hid1)
  have hsub1 := integrable_norm_sq_sub_eval_properComplexGaussianMeasure
    (fun _ : Unit ↦ m) ((v : ℂ) • 1) ()
  have hsub2 := integral_norm_sq_sub_eval_properComplexGaussianMeasure
    (fun _ : Unit ↦ m) (posDef_smul_one_unit hv).posSemidef ()
  simp only [Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one,
    Complex.ofReal_re] at hsub2
  rw [hmeas, properComplexGaussianPDF_eq_ofReal,
    integrable_withDensity_ofReal_iff hm hae] at hid1 hsub1
  rw [hmeas, properComplexGaussianPDF_eq_ofReal, integral_withDensity_ofReal hm hae] at hid2 hsub2
  exact ⟨hid1, hid2, by simpa only [smul_eq_mul, mul_comm] using hsub1,
    by simpa only [smul_eq_mul, mul_comm] using hsub2⟩

/-- Normalized scalar Gaussian posterior expectation equals `rxPosteriorMean` (`Eq_postMeanRx`). -/
theorem rxPosterior_condMean_eq {σSq vp : ℝ} (hσ : 0 < σSq) (hvp : 0 < vp) (y phat : ℂ) :
    ∫ z : Unit → ℂ,
        (scalarComplexGaussianPDF (z ()) σSq y * scalarComplexGaussianPDF phat vp (z ()) /
          scalarComplexGaussianPDF phat (σSq + vp) y) • z () =
      rxPosteriorMean σSq vp y phat := by
  have hpost : 0 < rxPosteriorVar σSq vp := div_pos (mul_pos hσ hvp) (add_pos hσ hvp)
  have hp_ne := (scalarComplexGaussianPDF_pos phat (add_pos hσ hvp) y).ne'
  have heq : (fun z : Unit → ℂ ↦
        (scalarComplexGaussianPDF (z ()) σSq y * scalarComplexGaussianPDF phat vp (z ()) /
          scalarComplexGaussianPDF phat (σSq + vp) y) • z ()) =
      fun z : Unit → ℂ ↦
        properComplexGaussianPDFReal (fun _ : Unit ↦ rxPosteriorMean σSq vp y phat)
          ((rxPosteriorVar σSq vp : ℂ) • 1) z • z () := by
    ext z; rw [scalarComplexGaussianPDF_eval_unit, rxPosterior_conjugate_product hσ hvp y phat z,
      mul_div_cancel_left₀ _ hp_ne]
  rw [heq, (properComplexGaussianPDFReal_unit_integrals _ hpost).2.1]

/-- Normalized scalar Gaussian posterior variance equals `rxPosteriorVar` (`Eq_postVarRx`). -/
theorem rxPosterior_condVar_eq {σSq vp : ℝ} (hσ : 0 < σSq) (hvp : 0 < vp) (y phat : ℂ) :
    ∫ z : Unit → ℂ,
        (scalarComplexGaussianPDF (z ()) σSq y * scalarComplexGaussianPDF phat vp (z ()) /
          scalarComplexGaussianPDF phat (σSq + vp) y) *
          ‖z () - rxPosteriorMean σSq vp y phat‖ ^ 2 =
      rxPosteriorVar σSq vp := by
  have hpost : 0 < rxPosteriorVar σSq vp := div_pos (mul_pos hσ hvp) (add_pos hσ hvp)
  have hp_ne := (scalarComplexGaussianPDF_pos phat (add_pos hσ hvp) y).ne'
  have heq : (fun z : Unit → ℂ ↦
        (scalarComplexGaussianPDF (z ()) σSq y * scalarComplexGaussianPDF phat vp (z ()) /
          scalarComplexGaussianPDF phat (σSq + vp) y) *
          ‖z () - rxPosteriorMean σSq vp y phat‖ ^ 2) =
      fun z : Unit → ℂ ↦
        properComplexGaussianPDFReal (fun _ : Unit ↦ rxPosteriorMean σSq vp y phat)
          ((rxPosteriorVar σSq vp : ℂ) • 1) z *
          ‖z () - rxPosteriorMean σSq vp y phat‖ ^ 2 := by
    ext z; rw [scalarComplexGaussianPDF_eval_unit, rxPosterior_conjugate_product hσ hvp y phat z,
      mul_div_cancel_left₀ _ hp_ne]
  rw [heq, (properComplexGaussianPDFReal_unit_integrals _ hpost).2.2.2]

/-! ### Spike-and-Slab Complex Gaussian Posterior and Log-Likelihood Ratio (`Eq_interVarL`) -/

/-- Conditional variance `v^d = τ v^q / (τ + v^q)` of the nonzero slab component (`Eq_varD`). -/
def slabPostVar (τ vq : ℝ) : ℝ := τ * vq / (τ + vq)

/-- Defining equation for `slabPostVar`. -/
theorem slabPostVar_def (τ vq : ℝ) : slabPostVar τ vq = τ * vq / (τ + vq) := by rfl

/-- Conditional mean `d̂ = (μ v^q + τ q̂) / (τ + v^q)` of the nonzero slab (`Eq_meanD`). -/
def slabPostMean (τ vq : ℝ) (μ qhat : ℂ) : ℂ :=
  (μ * (vq : ℂ) + (τ : ℂ) * qhat) / ((τ + vq : ℝ) : ℂ)

/-- Defining equation for `slabPostMean`. -/
theorem slabPostMean_def (τ vq : ℝ) (μ qhat : ℂ) :
    slabPostMean τ vq μ qhat = (μ * (vq : ℂ) + (τ : ℂ) * qhat) / ((τ + vq : ℝ) : ℂ) := by rfl

/-- `slabPostVar` coincides with `rxPosteriorVar`. -/
theorem slabPostVar_eq_rxPosteriorVar (τ vq : ℝ) : slabPostVar τ vq = rxPosteriorVar τ vq := by rfl

/-- `slabPostMean` coincides with `rxPosteriorMean vq τ qhat μ`. -/
theorem slabPostMean_eq_rxPosteriorMean (τ vq : ℝ) (μ qhat : ℂ) :
    slabPostMean τ vq μ qhat = rxPosteriorMean vq τ qhat μ := by
  rw [slabPostMean_def, rxPosteriorMean_def, add_comm vq τ, add_comm (qhat * (τ : ℂ))]
  simp [mul_comm]

/-- Spike-and-slab channel prior `(1 - γ) δ₀ + γ CN(μ, τ)` on `Unit → ℂ` (`Eq_chPri`). -/
def spikeSlabPriorMeasure (γ τ : ℝ) (μ : ℂ) : Measure (Unit → ℂ) :=
  ENNReal.ofReal (1 - γ) • Measure.dirac 0 +
    ENNReal.ofReal γ • properComplexGaussianMeasure (fun _ : Unit ↦ μ) ((τ : ℂ) • 1)

/-- Defining equation for `spikeSlabPriorMeasure`. -/
theorem spikeSlabPriorMeasure_def (γ τ : ℝ) (μ : ℂ) :
    spikeSlabPriorMeasure γ τ μ = ENNReal.ofReal (1 - γ) • Measure.dirac 0 +
      ENNReal.ofReal γ • properComplexGaussianMeasure (fun _ : Unit ↦ μ) ((τ : ℂ) • 1) := by rfl

/-- For `0 ≤ γ ≤ 1`, `spikeSlabPriorMeasure γ τ μ` is a probability measure. -/
theorem isProbabilityMeasure_spikeSlabPriorMeasure {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (τ : ℝ) (μ : ℂ) : IsProbabilityMeasure (spikeSlabPriorMeasure γ τ μ) := by
  refine ⟨?_⟩; rw [spikeSlabPriorMeasure_def]
  simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr hγ1) hγ0, sub_add_cancel, ENNReal.ofReal_one]

/-- Marginal observation evidence `(1 - γ) CN(q̂; 0, v^q) + γ CN(q̂; μ, τ + v^q)`. -/
def spikeSlabEvidence (γ τ vq : ℝ) (μ qhat : ℂ) : ℝ :=
  (1 - γ) * scalarComplexGaussianPDF 0 vq qhat + γ * scalarComplexGaussianPDF μ (τ + vq) qhat

/-- Defining equation for `spikeSlabEvidence`. -/
theorem spikeSlabEvidence_def (γ τ vq : ℝ) (μ qhat : ℂ) :
    spikeSlabEvidence γ τ vq μ qhat = (1 - γ) * scalarComplexGaussianPDF 0 vq qhat +
      γ * scalarComplexGaussianPDF μ (τ + vq) qhat := by rfl

/-- `spikeSlabEvidence` is strictly positive for `0 ≤ γ ≤ 1`, `0 < τ`, and `0 < vq`. -/
theorem spikeSlabEvidence_pos {γ τ vq : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hτ : 0 < τ)
    (hvq : 0 < vq) (μ qhat : ℂ) : 0 < spikeSlabEvidence γ τ vq μ qhat := by
  rw [spikeSlabEvidence_def]
  have hp0 := scalarComplexGaussianPDF_pos 0 hvq qhat
  have hp1 := scalarComplexGaussianPDF_pos μ (add_pos hτ hvq) qhat
  by_cases h : γ = 0
  · subst h; simpa using hp0
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hγ1) hp0.le)
      (mul_pos (lt_of_le_of_ne hγ0 (Ne.symm h)) hp1)

/-- Integrating `CN(q̂; h, v^q)` against `spikeSlabPriorMeasure γ τ μ` equals
`spikeSlabEvidence γ τ vq μ qhat`. -/
theorem spikeSlabEvidence_eq_integral_prior {γ τ vq : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hτ : 0 < τ) (hvq : 0 < vq) (μ qhat : ℂ) :
    ∫ h : Unit → ℂ, scalarComplexGaussianPDF (h ()) vq qhat ∂spikeSlabPriorMeasure γ τ μ =
      spikeSlabEvidence γ τ vq μ qhat := by
  let f : (Unit → ℂ) → ℝ := fun h ↦ scalarComplexGaussianPDF (h ()) vq qhat
  have hgauss : Integrable f (properComplexGaussianMeasure (fun _ : Unit ↦ μ) ((τ : ℂ) • 1)) := by
    refine (integrable_const (Real.pi * vq)⁻¹).mono' (Continuous.aestronglyMeasurable (by
        simp only [f, scalarComplexGaussianPDF_eq_of_pos _ hvq]; fun_prop))
      (Filter.Eventually.of_forall fun h ↦ ?_)
    rw [Real.norm_of_nonneg (scalarComplexGaussianPDF_nonneg _ _ _),
      scalarComplexGaussianPDF_eq_of_pos _ hvq, div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.mpr (mul_pos Real.pi_pos hvq).le)
      (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
        hvq.le))
  have h1 := (integrable_dirac (f := f) (by simp) : Integrable f (Measure.dirac 0)).smul_measure
    (c := ENNReal.ofReal (1 - γ)) ENNReal.ofReal_ne_top
  have h2 := hgauss.smul_measure (c := ENNReal.ofReal γ) ENNReal.ofReal_ne_top
  rw [spikeSlabPriorMeasure_def, integral_add_measure h1 h2, integral_smul_measure,
    integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (sub_nonneg.mpr hγ1),
    ENNReal.toReal_ofReal hγ0, smul_eq_mul, smul_eq_mul,
    properComplexGaussianMeasure_eq_withDensity _ (posDef_smul_one_unit hτ),
    properComplexGaussianPDF_eq_ofReal,
    integral_withDensity_ofReal (measurable_properComplexGaussianPDFReal _ _).aemeasurable
      (Filter.Eventually.of_forall (properComplexGaussianPDFReal_nonneg _ _)),
    show (fun h : Unit → ℂ ↦ properComplexGaussianPDFReal (fun _ : Unit ↦ μ) ((τ : ℂ) • 1) h •
        f h) = fun h ↦ f h * scalarComplexGaussianPDF μ τ (h ()) from
      funext fun h ↦ by rw [smul_eq_mul, mul_comm, scalarComplexGaussianPDF_eval_unit],
    rxPosterior_convolution hvq hτ qhat μ, add_comm vq τ]
  simp only [f, Pi.zero_apply, spikeSlabEvidence_def]

/-- Repaired log-likelihood ratio `ln(v^q / (τ + v^q)) + |q̂|² / v^q - |q̂ - μ|² / (τ + v^q)`
replacing the `+` sign in `Eq_interVarL` (`manuscript.tex:735`). -/
def spikeSlabTrueLLR (τ vq : ℝ) (μ qhat : ℂ) : ℝ :=
  Real.log (vq / (τ + vq)) + ‖qhat‖ ^ 2 / vq - ‖qhat - μ‖ ^ 2 / (τ + vq)

/-- Defining equation for `spikeSlabTrueLLR`. -/
theorem spikeSlabTrueLLR_def (τ vq : ℝ) (μ qhat : ℂ) :
    spikeSlabTrueLLR τ vq μ qhat =
      Real.log (vq / (τ + vq)) + ‖qhat‖ ^ 2 / vq - ‖qhat - μ‖ ^ 2 / (τ + vq) := by rfl

/-- Compiled log-likelihood ratio from `Eq_interVarL` (`manuscript.tex:735`). -/
def spikeSlabPaperLLR (τ vq : ℝ) (μ qhat : ℂ) : ℝ :=
  Real.log (vq / (τ + vq)) + ‖qhat‖ ^ 2 / vq + ‖qhat - μ‖ ^ 2 / (τ + vq)

/-- Defining equation for `spikeSlabPaperLLR`. -/
theorem spikeSlabPaperLLR_def (τ vq : ℝ) (μ qhat : ℂ) :
    spikeSlabPaperLLR τ vq μ qhat =
      Real.log (vq / (τ + vq)) + ‖qhat‖ ^ 2 / vq + ‖qhat - μ‖ ^ 2 / (τ + vq) := by rfl

/-- Posterior nonzero sparsity ratio `π = γ / (γ + (1 - γ) exp(-L))` (`Eq_postSparseRatio`). -/
def spikeSlabPostRatio (γ L : ℝ) : ℝ := γ / (γ + (1 - γ) * Real.exp (-L))

/-- Defining equation for `spikeSlabPostRatio`. -/
theorem spikeSlabPostRatio_def (γ L : ℝ) :
    spikeSlabPostRatio γ L = γ / (γ + (1 - γ) * Real.exp (-L)) := by rfl

/-- Posterior mean `ĥ = π d̂` of the spike-and-slab channel entry (`Eq_postMeanCh`). -/
def spikeSlabPostMean (γ τ vq : ℝ) (μ qhat : ℂ) : ℂ :=
  (spikeSlabPostRatio γ (spikeSlabTrueLLR τ vq μ qhat) : ℂ) * slabPostMean τ vq μ qhat

/-- Defining equation for `spikeSlabPostMean`. -/
theorem spikeSlabPostMean_def (γ τ vq : ℝ) (μ qhat : ℂ) : spikeSlabPostMean γ τ vq μ qhat =
    (spikeSlabPostRatio γ (spikeSlabTrueLLR τ vq μ qhat) : ℂ) * slabPostMean τ vq μ qhat := by rfl

/-- Posterior variance `v^h = π (|d̂|² + v^d) - |ĥ|²` (`Eq_postVarCh`). -/
def spikeSlabPostVar (γ τ vq : ℝ) (μ qhat : ℂ) : ℝ :=
  spikeSlabPostRatio γ (spikeSlabTrueLLR τ vq μ qhat) *
      (‖slabPostMean τ vq μ qhat‖ ^ 2 + slabPostVar τ vq) -
    ‖spikeSlabPostMean γ τ vq μ qhat‖ ^ 2

/-- Defining equation for `spikeSlabPostVar`. -/
theorem spikeSlabPostVar_def (γ τ vq : ℝ) (μ qhat : ℂ) : spikeSlabPostVar γ τ vq μ qhat =
    spikeSlabPostRatio γ (spikeSlabTrueLLR τ vq μ qhat) *
      (‖slabPostMean τ vq μ qhat‖ ^ 2 + slabPostVar τ vq) -
    ‖spikeSlabPostMean γ τ vq μ qhat‖ ^ 2 := by rfl

/-- Exact Bayes posterior sparsity ratio identity: with `spikeSlabTrueLLR`, `spikeSlabPostRatio`
equals the normalized posterior weight of the Gaussian slab component (`Eq_chPri`). -/
theorem spikeSlabPostRatio_trueLLR_eq_bayes {γ τ vq : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hτ : 0 < τ) (hvq : 0 < vq) (μ qhat : ℂ) :
    γ * scalarComplexGaussianPDF μ (τ + vq) qhat / spikeSlabEvidence γ τ vq μ qhat =
      spikeSlabPostRatio γ (spikeSlabTrueLLR τ vq μ qhat) := by
  have hsum := add_pos hτ hvq; have hp1 := (scalarComplexGaussianPDF_pos μ hsum qhat).ne'
  have hexp : Real.exp (-spikeSlabTrueLLR τ vq μ qhat) =
      scalarComplexGaussianPDF 0 vq qhat / scalarComplexGaussianPDF μ (τ + vq) qhat := by
    rw [spikeSlabTrueLLR_def, scalarComplexGaussianPDF_eq_of_pos 0 hvq qhat,
      scalarComplexGaussianPDF_eq_of_pos μ hsum qhat, sub_zero,
      show -(Real.log (vq / (τ + vq)) + ‖qhat‖ ^ 2 / vq - ‖qhat - μ‖ ^ 2 / (τ + vq)) =
          Real.log ((τ + vq) / vq) + (-‖qhat‖ ^ 2 / vq - -‖qhat - μ‖ ^ 2 / (τ + vq)) by
        rw [← inv_div, Real.log_inv]; simp only [neg_div]; ring,
      Real.exp_add, Real.exp_sub, Real.exp_log (div_pos hsum hvq)]
    field_simp [Real.pi_ne_zero, hvq.ne', hsum.ne', (Real.exp_pos _).ne']
  have hev := (spikeSlabEvidence_pos hγ0 hγ1 hτ hvq μ qhat).ne'
  have hden : γ + (1 - γ) * Real.exp (-spikeSlabTrueLLR τ vq μ qhat) ≠ 0 := by
    by_cases h : γ = 0
    · subst h; simp
    · exact (add_pos_of_pos_of_nonneg (lt_of_le_of_ne hγ0 (Ne.symm h))
        (mul_nonneg (sub_nonneg.mpr hγ1) (Real.exp_pos _).le)).ne'
  rw [spikeSlabPostRatio_def, div_eq_div_iff hev hden, hexp, spikeSlabEvidence_def]
  field_simp [hp1]; ring

/-- Explicit spike-and-slab Lebesgue integral identity for the conditional mean
(`Eq_postMeanCh`). -/
theorem spikeSlab_bayes_condMean {γ τ vq : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hτ : 0 < τ) (hvq : 0 < vq) (μ qhat : ℂ) :
    (1 - γ) • ((scalarComplexGaussianPDF 0 vq qhat / spikeSlabEvidence γ τ vq μ qhat) • (0 : ℂ)) +
        γ • ∫ h : Unit → ℂ,
          (scalarComplexGaussianPDF (h ()) vq qhat * scalarComplexGaussianPDF μ τ (h ()) /
            spikeSlabEvidence γ τ vq μ qhat) • h () =
      spikeSlabPostMean γ τ vq μ qhat := by
  have hev_ne := (spikeSlabEvidence_pos hγ0 hγ1 hτ hvq μ qhat).ne'
  have hp1_ne := (scalarComplexGaussianPDF_pos μ (add_pos hτ hvq) qhat).ne'
  rw [smul_zero, smul_zero, zero_add, show (fun h : Unit → ℂ ↦
        (scalarComplexGaussianPDF (h ()) vq qhat * scalarComplexGaussianPDF μ τ (h ()) /
          spikeSlabEvidence γ τ vq μ qhat) • h ()) = fun h ↦
        (scalarComplexGaussianPDF μ (τ + vq) qhat / spikeSlabEvidence γ τ vq μ qhat) •
          ((scalarComplexGaussianPDF (h ()) vq qhat * scalarComplexGaussianPDF μ τ (h ()) /
            scalarComplexGaussianPDF μ (vq + τ) qhat) • h ()) from
      funext fun h ↦ by rw [smul_smul, add_comm vq τ]; congr 1; field_simp [hp1_ne, hev_ne],
    integral_smul, rxPosterior_condMean_eq hvq hτ qhat μ, ← slabPostMean_eq_rxPosteriorMean,
    smul_smul, Complex.real_smul, Complex.ofReal_mul, ← Complex.ofReal_mul, ← mul_div_assoc,
    spikeSlabPostRatio_trueLLR_eq_bayes hγ0 hγ1 hτ hvq μ qhat, spikeSlabPostMean_def]

/-- Explicit spike-and-slab Lebesgue integral identity for the posterior conditional variance
(`Eq_postVarCh`). -/
theorem spikeSlab_bayes_condVar {γ τ vq : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hτ : 0 < τ) (hvq : 0 < vq) (μ qhat : ℂ) :
    (1 - γ) * (scalarComplexGaussianPDF 0 vq qhat / spikeSlabEvidence γ τ vq μ qhat) *
          ‖(0 : ℂ) - spikeSlabPostMean γ τ vq μ qhat‖ ^ 2 +
        γ * ∫ h : Unit → ℂ,
          (scalarComplexGaussianPDF (h ()) vq qhat * scalarComplexGaussianPDF μ τ (h ()) /
            spikeSlabEvidence γ τ vq μ qhat) *
            ‖h () - spikeSlabPostMean γ τ vq μ qhat‖ ^ 2 =
      spikeSlabPostVar γ τ vq μ qhat := by
  let m := spikeSlabPostMean γ τ vq μ qhat; let mD := slabPostMean τ vq μ qhat
  let vD := slabPostVar τ vq; let cD := scalarComplexGaussianPDF μ (τ + vq) qhat /
    spikeSlabEvidence γ τ vq μ qhat
  let pdfD := properComplexGaussianPDFReal (fun _ : Unit ↦ mD) ((vD : ℂ) • 1)
  let u : (Unit → ℂ) → ℝ := fun h ↦ scalarComplexGaussianPDF (h ()) vq qhat *
    scalarComplexGaussianPDF μ τ (h ()) / spikeSlabEvidence γ τ vq μ qhat
  have hpost : 0 < vD := div_pos (mul_pos hτ hvq) (add_pos hτ hvq)
  have hu_eq : u = fun h ↦ cD * pdfD h := by
    ext h; have hprod := rxPosterior_conjugate_product hvq hτ qhat μ h
    have hvar : rxPosteriorVar vq τ = vD := by
      dsimp only [vD]; rw [rxPosteriorVar_def, slabPostVar_def, mul_comm, add_comm]
    rw [add_comm vq τ, ← slabPostMean_eq_rxPosteriorMean, hvar] at hprod
    simp only [u, cD, pdfD]; rw [scalarComplexGaussianPDF_eval_unit, hprod, mul_div_right_comm]
  obtain ⟨hid_int, hid_val, hcent_int, hcent_val⟩ :=
    properComplexGaussianPDFReal_unit_integrals mD hpost
  have hpdf_int : Integrable pdfD volume := integrable_properComplexGaussianPDFReal _ _
  have hdiff_int : Integrable (fun h : Unit → ℂ ↦ pdfD h • (h () - mD)) volume :=
    (hid_int.sub (hpdf_int.smul_const mD)).congr
      (Filter.Eventually.of_forall fun _ ↦ by dsimp only [pdfD]; rw [Pi.sub_apply, smul_sub])
  have hdiff_val : ∫ h : Unit → ℂ, pdfD h • (h () - mD) = 0 := by
    simp_rw [smul_sub]; rw [integral_sub hid_int (hpdf_int.smul_const mD), hid_val,
      integral_smul_const, integral_properComplexGaussianPDFReal_eq_one _
        (posDef_smul_one_unit hpost), one_smul, sub_self]
  have hL_int := (twoDotCLM (m - mD)).integrable_comp hdiff_int
  have h1_int :=
    (hcent_int.sub hL_int).congr (Filter.Eventually.of_forall fun _ ↦ Pi.sub_apply _ _ _)
  have hexp : (fun h : Unit → ℂ ↦ pdfD h * ‖h () - m‖ ^ 2) = fun h ↦
      pdfD h * ‖h () - mD‖ ^ 2 - twoDotCLM (m - mD) (pdfD h • (h () - mD)) +
        pdfD h * ‖m - mD‖ ^ 2 := by
    ext h; have hsq := norm_sq_eq_sub_add_twoDot (h () - mD) (m - mD)
    rw [sub_sub_sub_cancel_right] at hsq; rw [(twoDotCLM (m - mD)).map_smul, smul_eq_mul, hsq]
    ring
  have hint_pdf : ∫ h : Unit → ℂ, pdfD h * ‖h () - m‖ ^ 2 = vD + ‖m - mD‖ ^ 2 := by
    rw [hexp, integral_add h1_int (hpdf_int.mul_const _), integral_sub hcent_int hL_int,
      (twoDotCLM (m - mD)).integral_comp_comm hdiff_int, hdiff_val, map_zero, sub_zero,
      hcent_val, integral_mul_const,
      integral_properComplexGaussianPDFReal_eq_one _ (posDef_smul_one_unit hpost), one_mul]
  let piVal := spikeSlabPostRatio γ (spikeSlabTrueLLR τ vq μ qhat)
  have hpi : γ * cD = piVal :=
    (mul_div_assoc _ _ _).symm.trans (spikeSlabPostRatio_trueLLR_eq_bayes hγ0 hγ1 hτ hvq μ qhat)
  have hpi' : (1 - γ) * (scalarComplexGaussianPDF 0 vq qhat / spikeSlabEvidence γ τ vq μ qhat) =
      1 - piVal := eq_sub_of_add_eq <| by
    rw [← hpi]; dsimp only [cD]
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, ← spikeSlabEvidence_def,
      div_self (spikeSlabEvidence_pos hγ0 hγ1 hτ hvq μ qhat).ne']
  have hnorm_diff : ‖m - mD‖ ^ 2 = (1 - piVal) ^ 2 * ‖mD‖ ^ 2 := by
    have hm : m - mD = ((piVal - 1 : ℝ) : ℂ) * mD := by
      dsimp only [m, mD, piVal]; rw [spikeSlabPostMean_def]; push_cast; ring
    rw [hm, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  have hm_norm : ‖m‖ ^ 2 = piVal ^ 2 * ‖mD‖ ^ 2 := by
    dsimp only [m, mD, piVal]; rw [spikeSlabPostMean_def, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, mul_pow, sq_abs]
  rw [show (fun h : Unit → ℂ ↦ (scalarComplexGaussianPDF (h ()) vq qhat *
        scalarComplexGaussianPDF μ τ (h ()) / spikeSlabEvidence γ τ vq μ qhat) *
        ‖h () - m‖ ^ 2) = fun h ↦ cD * (pdfD h * ‖h () - m‖ ^ 2) from
      funext fun h ↦ by rw [← mul_assoc]; exact congrArg (· * _) (congrFun hu_eq h),
    integral_const_mul, hint_pdf, ← mul_assoc, hpi, hpi', zero_sub, norm_neg,
    spikeSlabPostVar_def, hnorm_diff, hm_norm]; ring

/-- **Disproof of `Eq_interVarL` (`manuscript.tex:735`)**: at `(τ, v_q, μ, q̂, γ) =
(1, 1, 2, 0, 1/2)`, the manuscript's `+ |q̂ - μ|² / (τ + v_q)` sign disagrees with
`spikeSlabTrueLLR` and flips the posterior sparsity decision `π` across `1 / 2`. -/
theorem disproof_eq_interVarL :
    spikeSlabPaperLLR 1 1 2 0 ≠ spikeSlabTrueLLR 1 1 2 0 ∧
      1 / 2 < spikeSlabPostRatio (1 / 2) (spikeSlabPaperLLR 1 1 2 0) ∧
      spikeSlabPostRatio (1 / 2) (spikeSlabTrueLLR 1 1 2 0) < 1 / 2 := by
  have hlog_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_lt : Real.log 2 < 2 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num), show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    have := Real.add_one_le_exp (1 : ℝ); nlinarith
  have hp : spikeSlabPaperLLR 1 1 2 0 = 2 - Real.log 2 := by
    rw [spikeSlabPaperLLR_def, show (1 : ℝ) / (1 + 1) = 2⁻¹ by norm_num, Real.log_inv]; norm_num
    ring
  have ht : spikeSlabTrueLLR 1 1 2 0 = -Real.log 2 - 2 := by
    rw [spikeSlabTrueLLR_def, show (1 : ℝ) / (1 + 1) = 2⁻¹ by norm_num, Real.log_inv]; norm_num
  refine ⟨by linarith, ?_, ?_⟩
  · rw [spikeSlabPostRatio_def, lt_div_iff₀ (by positivity)]
    linarith [Real.exp_lt_one_iff.mpr (by linarith : -spikeSlabPaperLLR 1 1 2 0 < 0)]
  · rw [spikeSlabPostRatio_def, div_lt_iff₀ (by positivity)]
    linarith [Real.one_lt_exp_iff.mpr (by linarith : 0 < -spikeSlabTrueLLR 1 1 2 0)]

/-! ### Discrete Constellation Posterior Moments (`Eq_postMeanSig` and `Eq_postVarSig`) -/

/-- Normalized discrete Bayesian posterior weight `w_m = p(x = s_m | r̂, v^r)` (`Eq_sigPri`). -/
def discreteBayesWeight (M : ℕ) (s : Fin M → ℂ) (vr : ℝ) (rhat : ℂ) (m : Fin M) : ℝ :=
  Real.exp (-‖rhat - s m‖ ^ 2 / vr) / ∑ j : Fin M, Real.exp (-‖rhat - s j‖ ^ 2 / vr)

/-- Defining equation for `discreteBayesWeight`. -/
theorem discreteBayesWeight_def (M : ℕ) (s : Fin M → ℂ) (vr : ℝ) (rhat : ℂ) (m : Fin M) :
    discreteBayesWeight M s vr rhat m = Real.exp (-‖rhat - s m‖ ^ 2 / vr) /
      ∑ j : Fin M, Real.exp (-‖rhat - s j‖ ^ 2 / vr) := by rfl

/-- Every discrete Bayesian posterior weight is nonnegative. -/
theorem discreteBayesWeight_nonneg (M : ℕ) (s : Fin M → ℂ) (vr : ℝ) (rhat : ℂ) (m : Fin M) :
    0 ≤ discreteBayesWeight M s vr rhat m :=
  div_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)

/-- Discrete Bayesian posterior weights sum to `1` over any nonempty constellation (`0 < M`). -/
theorem sum_discreteBayesWeight_eq_one {M : ℕ} (hM : 0 < M) (s : Fin M → ℂ) (vr : ℝ)
    (rhat : ℂ) : ∑ m : Fin M, discreteBayesWeight M s vr rhat m = 1 := by
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  simp only [discreteBayesWeight_def, ← Finset.sum_div]
  exact div_self (Finset.sum_pos (fun j _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne'

/-- Equivalence between `discreteBayesWeight` and Bayes normalization of the uniform prior
`(1 / M) ∑_m δ(x - s_m)` (`Eq_sigPri`) against `scalarComplexGaussianPDF (s m) vr rhat`. -/
theorem discreteBayesWeight_eq_prior_bayes {M : ℕ} (hM : 0 < M) (s : Fin M → ℂ) {vr : ℝ}
    (hvr : 0 < vr) (rhat : ℂ) (m : Fin M) :
    discreteBayesWeight M s vr rhat m =
      ((M : ℝ)⁻¹ * scalarComplexGaussianPDF (s m) vr rhat) /
        ∑ j : Fin M, ((M : ℝ)⁻¹ * scalarComplexGaussianPDF (s j) vr rhat) := by
  have hc_ne : ((M : ℝ)⁻¹ / (Real.pi * vr)) ≠ 0 :=
    div_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr hM.ne')) (mul_ne_zero Real.pi_ne_zero hvr.ne')
  simp_rw [scalarComplexGaussianPDF_eq_of_pos _ hvr,
    show ∀ x : ℝ, (M : ℝ)⁻¹ * (x / (Real.pi * vr)) = ((M : ℝ)⁻¹ / (Real.pi * vr)) * x from
      fun x ↦ by ring,
    ← Finset.mul_sum, mul_div_mul_left _ _ hc_ne, discreteBayesWeight_def]

/-- Exact discrete Bayesian posterior mean `E[x | r̂, v^r] = ∑_m w_m s_m`. -/
def discreteBayesMean (M : ℕ) (s : Fin M → ℂ) (vr : ℝ) (rhat : ℂ) : ℂ :=
  ∑ m : Fin M, (discreteBayesWeight M s vr rhat m : ℂ) * s m

/-- Defining equation for `discreteBayesMean`. -/
theorem discreteBayesMean_def (M : ℕ) (s : Fin M → ℂ) (vr : ℝ) (rhat : ℂ) :
    discreteBayesMean M s vr rhat =
      ∑ m : Fin M, (discreteBayesWeight M s vr rhat m : ℂ) * s m := by rfl

/-- Exact discrete Bayesian posterior variance `V[x | r̂, v^r] = ∑_m w_m |s_m - E[x]|²`. -/
def discreteBayesVar (M : ℕ) (s : Fin M → ℂ) (vr : ℝ) (rhat : ℂ) : ℝ :=
  ∑ m : Fin M, discreteBayesWeight M s vr rhat m * ‖s m - discreteBayesMean M s vr rhat‖ ^ 2

/-- Defining equation for `discreteBayesVar`. -/
theorem discreteBayesVar_def (M : ℕ) (s : Fin M → ℂ) (vr : ℝ) (rhat : ℂ) :
    discreteBayesVar M s vr rhat = ∑ m : Fin M,
      discreteBayesWeight M s vr rhat m * ‖s m - discreteBayesMean M s vr rhat‖ ^ 2 := by rfl

/-- Compiled constellation mean formula from `Eq_postMeanSig` (`manuscript.tex:753`). -/
def paperConstellationMean (M : ℕ) (s : Fin M → ℂ) (vr : ℝ) (rhat : ℂ) : ℂ :=
  (∑ m : Fin M, (Real.exp (-‖s m‖ ^ 2 - 2 * (star rhat * s m).re / vr) : ℂ) * s m) /
    ((∑ m : Fin M, Real.exp (-‖s m‖ ^ 2 - 2 * (star rhat * s m).re / vr) : ℝ) : ℂ)

/-- Defining equation for `paperConstellationMean`. -/
theorem paperConstellationMean_def (M : ℕ) (s : Fin M → ℂ) (vr : ℝ) (rhat : ℂ) :
    paperConstellationMean M s vr rhat =
      (∑ m : Fin M, (Real.exp (-‖s m‖ ^ 2 - 2 * (star rhat * s m).re / vr) : ℂ) * s m) /
        ((∑ m : Fin M, Real.exp (-‖s m‖ ^ 2 - 2 * (star rhat * s m).re / vr) : ℝ) : ℂ) := by rfl

/-- Compiled constellation variance formula from `Eq_postVarSig` (`manuscript.tex:754`),
reporting an uncentered second moment with the mis-scaled/sign-flipped exponent. -/
def paperConstellationVar (M : ℕ) (s : Fin M → ℂ) (vr : ℝ) (rhat : ℂ) : ℝ :=
  (∑ m : Fin M, ‖s m‖ ^ 2 * Real.exp (-‖s m‖ ^ 2 - 2 * (star rhat * s m).re / vr)) /
    ∑ m : Fin M, Real.exp (-‖s m‖ ^ 2 - 2 * (star rhat * s m).re / vr)

/-- Defining equation for `paperConstellationVar`. -/
theorem paperConstellationVar_def (M : ℕ) (s : Fin M → ℂ) (vr : ℝ) (rhat : ℂ) :
    paperConstellationVar M s vr rhat =
      (∑ m : Fin M, ‖s m‖ ^ 2 * Real.exp (-‖s m‖ ^ 2 - 2 * (star rhat * s m).re / vr)) /
        ∑ m : Fin M, Real.exp (-‖s m‖ ^ 2 - 2 * (star rhat * s m).re / vr) := by rfl

/-- Exact discrete Bayes exponent completion identity: cancelling `exp(-‖r̂‖² / v^r)` turns
`-‖r̂ - s_m‖² / v^r` into `(-‖s_m‖² + 2 Re(r̂* s_m)) / v^r`, exposing the missing `/ v^r` on
`-‖s_m‖²` and the wrong sign on `2 Re(r̂* s_m)` in `Eq_postMeanSig` and `Eq_postVarSig`. -/
theorem discreteBayes_exponent_identity (M : ℕ) (s : Fin M → ℂ) (vr : ℝ) (rhat : ℂ) (m : Fin M) :
    discreteBayesWeight M s vr rhat m =
      Real.exp ((-‖s m‖ ^ 2 + 2 * (star rhat * s m).re) / vr) /
        ∑ j : Fin M, Real.exp ((-‖s j‖ ^ 2 + 2 * (star rhat * s j).re) / vr) := by
  have hsq : ∀ j : Fin M, -‖rhat - s j‖ ^ 2 / vr =
      -‖rhat‖ ^ 2 / vr + (-‖s j‖ ^ 2 + 2 * (star rhat * s j).re) / vr := fun j ↦ by
    have hnorm := norm_sq_eq_sub_add_twoDot rhat (s j)
    rw [twoDotCLM_apply] at hnorm
    have hre : 2 * (star rhat * s j).re = 2 * (s j).re * rhat.re + 2 * (s j).im * rhat.im := by
      simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
    linarith [show -‖rhat - s j‖ ^ 2 / vr = (-‖rhat‖ ^ 2 +
      (2 * (s j).re * rhat.re + 2 * (s j).im * rhat.im) - ‖s j‖ ^ 2) / vr by
      congr 1; linarith, show (-‖rhat‖ ^ 2 + (2 * (s j).re * rhat.re + 2 * (s j).im * rhat.im) -
      ‖s j‖ ^ 2) / vr = -‖rhat‖ ^ 2 / vr + (-‖s j‖ ^ 2 + 2 * (star rhat * s j).re) / vr by
      rw [hre]; ring]
  rw [discreteBayesWeight_def]; simp_rw [hsq, Real.exp_add, ← Finset.mul_sum]
  exact mul_div_mul_left _ _ (Real.exp_ne_zero _)

/-- Discrete posterior variance equals the second moment minus the squared norm of the posterior
mean: `∑ w_m |s_m - E[x]|² = (∑ w_m |s_m|²) - |E[x]|²`. -/
theorem discreteBayesVar_eq_secondMoment_sub_normSq {M : ℕ} (hM : 0 < M) (s : Fin M → ℂ)
    (vr : ℝ) (rhat : ℂ) :
    discreteBayesVar M s vr rhat =
      (∑ m : Fin M, discreteBayesWeight M s vr rhat m * ‖s m‖ ^ 2) -
        ‖discreteBayesMean M s vr rhat‖ ^ 2 := by
  let m0 := discreteBayesMean M s vr rhat
  have hexp : ∀ m : Fin M, discreteBayesWeight M s vr rhat m * ‖s m - m0‖ ^ 2 =
      discreteBayesWeight M s vr rhat m * ‖s m‖ ^ 2 -
        twoDotCLM m0 (discreteBayesWeight M s vr rhat m • s m) +
        discreteBayesWeight M s vr rhat m * ‖m0‖ ^ 2 := fun m ↦ by
    rw [(twoDotCLM m0).map_smul, smul_eq_mul, norm_sq_eq_sub_add_twoDot (s m) m0]; ring
  dsimp only [m0] at hexp; rw [discreteBayesVar_def]; simp_rw [hexp]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← map_sum, ← Finset.sum_mul,
    sum_discreteBayesWeight_eq_one hM s vr rhat, one_mul,
    show ∑ m : Fin M, discreteBayesWeight M s vr rhat m • s m = discreteBayesMean M s vr rhat by
      simp [discreteBayesMean_def, Complex.real_smul], twoDotCLM_self]; ring
/-- **Disproof of `Eq_postMeanSig` (`manuscript.tex:753`)**: for BPSK `s = ![1, -1]` with
`r̂ = 1` and `v^r = 1`, the exact Bayes posterior mean has positive real part whereas
`paperConstellationMean` has negative real part. -/
theorem disproof_eq_postMeanSig :
    0 < (discreteBayesMean 2 ![1, -1] 1 1).re ∧
      (paperConstellationMean 2 ![1, -1] 1 1).re < 0 := by
  have hb : (discreteBayesMean 2 ![1, -1] 1 1).re = (1 - Real.exp (-4)) / (1 + Real.exp (-4)) := by
    rw [discreteBayesMean_def, Fin.sum_univ_two]
    simp only [discreteBayesWeight_def, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, neg_zero, Real.exp_zero, sub_neg_eq_add, div_one, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.neg_re,
      Complex.neg_im, show ‖(1 : ℂ) + 1‖ ^ 2 = 4 by
        rw [show (1 : ℂ) + 1 = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_real]; norm_num]; ring
  have hp : (paperConstellationMean 2 ![1, -1] 1 1).re =
      (Real.exp (-3) - Real.exp 1) / (Real.exp (-3) + Real.exp 1) := by
    rw [paperConstellationMean_def, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, norm_one, one_pow, star_one,
      Complex.one_re, mul_one, div_one, norm_neg, mul_neg, Complex.neg_re]
    rw [show (-1 : ℝ) - 2 = -3 by norm_num, show (-1 : ℝ) - -2 = 1 by norm_num,
      Complex.div_ofReal_re, Complex.add_re, Complex.neg_re]
    simp only [Complex.ofReal_re]; ring
  exact ⟨hb ▸ div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num)))
      (add_pos one_pos (Real.exp_pos _)),
    hp ▸ div_neg_of_neg_of_pos (sub_neg.mpr (Real.exp_lt_exp.mpr (by norm_num)))
      (add_pos (Real.exp_pos _) (Real.exp_pos _))⟩

/-- **Disproof of `Eq_postVarSig` (`manuscript.tex:754`)**: for BPSK `s = ![1, -1]` (`M = 2 ≥ 2`)
with `r̂ = 1` and `v^r = 1`, the exact Bayes posterior variance is strictly less than `1` whereas
`paperConstellationVar` outputs `1` (because `|s_m|² = 1` for every `m` and `Eq_postVarSig` omits
`-|x̂|²`). -/
theorem disproof_eq_postVarSig :
    discreteBayesVar 2 ![1, -1] 1 1 < 1 ∧
      paperConstellationVar 2 ![1, -1] 1 1 = 1 ∧
      discreteBayesVar 2 ![1, -1] 1 1 ≠ paperConstellationVar 2 ![1, -1] 1 1 := by
  have hnorm : ∀ m : Fin 2, ‖(![1, -1] : Fin 2 → ℂ) m‖ ^ 2 = 1 := fun m ↦ by fin_cases m <;> simp
  have hvar : discreteBayesVar 2 ![1, -1] 1 1 = 1 - ‖discreteBayesMean 2 ![1, -1] 1 1‖ ^ 2 := by
    rw [discreteBayesVar_eq_secondMoment_sub_normSq (by decide)]; simp_rw [hnorm, mul_one]
    exact congrArg (· - _) (sum_discreteBayesWeight_eq_one (by decide) ![1, -1] 1 1)
  have hne : discreteBayesMean 2 ![1, -1] 1 1 ≠ 0 :=
    fun h ↦ by have := disproof_eq_postMeanSig.1; simp [h] at this
  have hlt : discreteBayesVar 2 ![1, -1] 1 1 < 1 :=
    by linarith [sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hne)]
  have hp : paperConstellationVar 2 ![1, -1] 1 1 = 1 := by
    rw [paperConstellationVar_def]; simp_rw [hnorm, one_mul]
    exact div_self (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne'
  exact ⟨hlt, hp, (hlt.trans_eq hp.symm).ne⟩

end Papers.arxiv_2303_04414
