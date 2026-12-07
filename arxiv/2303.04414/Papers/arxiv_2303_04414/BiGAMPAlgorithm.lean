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

public import Papers.arxiv_2303_04414.BayesianJCSE

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# BiG-AMP-Based JCSE Algorithm and EM Hyper-Parameter Learning

Formalization of Algorithm 1 (`Alg_BiG-AMP`, `manuscript.tex:634–708`) and Section V-B-1
(`Eq_EM1`, `manuscript.tex:762–778`) of `arXiv:2303.04414v2`:

* Plug-in noiseless signal variance and mean updates (`Step_varP1`, `Step_meanP1`, `Step_varP2`,
  `Step_meanP2`) and the independent-product variance factorization identity
  `bigampPlugInVar_eq_prod_moment_sub`.
* Scaled residual inverse variance and mean (`Step_varG`, `Step_meanG`) and their exact algebraic
  simplifications `bigampResidualInvVar_eq_inv_add` and `bigampResidualMean_eq_sub_div`.
* Channel and signal pseudo-observation variances and means (`Step_varQ`, `Step_meanQ`,
  `Step_varR`, `Step_meanR`, using the consistent `(n, l)` index on `ĝ_{n,l}` and `v_{n,l}^g`).
* EM hyper-parameter updates (`Step_varChGain`, `Step_meanChGain`, `Step_varN`), proving the
  `π_{n,k}` cancellations for `τ_{n,k}(u+1)` and `μ_{n,k}(u+1)`, the exact scalar Gaussian
  conditional second moment `rxPosterior_condSqErr_eq`, and the counterexample `disproof_step_varN`
  showing that `Step_varN` omits the square on the denominator `(1 + v^p / σ²)`.
-/

public section

noncomputable section

open MeasureTheory Real TauCeti TauCeti.Probability ProbabilityTheory
open scoped BigOperators ComplexConjugate ComplexOrder Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2303_04414

/-! ### Private Helpers -/

private theorem unit_dot_smul_one_mulVec_alg (c : ℂ) (x y : Unit → ℂ) :
    star x ⬝ᵥ ((c • (1 : Matrix Unit Unit ℂ)) *ᵥ y) = c * (star (x ()) * y ()) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte,
    smul_eq_mul, mul_one, Fintype.sum_unique]
  change star (x ()) * (c * y ()) = _; ring

private theorem posDef_smul_one_unit_alg {v : ℝ} (hv : 0 < v) :
    ((v : ℂ) • (1 : Matrix Unit Unit ℂ)).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]; refine ⟨by ext ⟨⟩ ⟨⟩; simp, fun x hx ↦ ?_⟩
  have hx0 : x () ≠ 0 := fun h ↦ hx (funext fun ⟨⟩ ↦ h)
  rw [unit_dot_smul_one_mulVec_alg, Complex.star_def, mul_comm (conj (x ())), Complex.mul_conj,
    Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul]
  exact Complex.pos_iff.mpr ⟨mul_pos hv (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx0)), rfl⟩

private def twoDotCLMAlg (m : ℂ) : ℂ →L[ℝ] ℝ :=
  (2 * m.re) • Complex.reCLM + (2 * m.im) • Complex.imCLM

@[simp] private theorem twoDotCLMAlg_apply (m z : ℂ) :
    twoDotCLMAlg m z = 2 * m.re * z.re + 2 * m.im * z.im := by simp [twoDotCLMAlg, mul_assoc]

private theorem norm_sub_sq_eq_sub_twoDot_add (a b : ℂ) :
    ‖a - b‖ ^ 2 = ‖a‖ ^ 2 - twoDotCLMAlg b a + ‖b‖ ^ 2 := by
  rw [twoDotCLMAlg_apply, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im]; ring

private theorem properComplexGaussianPDFReal_unit_integrable (m : ℂ) {v : ℝ} (hv : 0 < v) :
    Integrable (fun z : Unit → ℂ ↦
        properComplexGaussianPDFReal (fun _ : Unit ↦ m) ((v : ℂ) • 1) z • z ()) volume ∧
      Integrable (fun z : Unit → ℂ ↦
        properComplexGaussianPDFReal (fun _ : Unit ↦ m) ((v : ℂ) • 1) z *
          ‖z () - m‖ ^ 2) volume := by
  have hmeas := properComplexGaussianMeasure_eq_withDensity (fun _ : Unit ↦ m)
    (posDef_smul_one_unit_alg hv)
  have hae : ∀ᵐ x ∂volume,
      0 ≤ properComplexGaussianPDFReal (fun _ : Unit ↦ m) ((v : ℂ) • 1) x :=
    Filter.Eventually.of_forall (properComplexGaussianPDFReal_nonneg _ _)
  have hm : AEMeasurable (properComplexGaussianPDFReal (fun _ : Unit ↦ m) ((v : ℂ) • 1)) volume :=
    (measurable_properComplexGaussianPDFReal _ _).aemeasurable
  have hid := (memLp_apply_properComplexGaussianMeasure
    (fun _ : Unit ↦ m) ((v : ℂ) • 1) () 1 ENNReal.one_ne_top).integrable le_rfl
  have hsub := integrable_norm_sq_sub_eval_properComplexGaussianMeasure
    (fun _ : Unit ↦ m) ((v : ℂ) • 1) ()
  rw [hmeas, properComplexGaussianPDF_eq_ofReal,
    integrable_withDensity_ofReal_iff hm hae] at hid hsub
  exact ⟨hid, by simpa only [smul_eq_mul, mul_comm] using hsub⟩

/-! ### Plug-in Signal Mean, Variance, and Onsager Reaction (`Step_varP1`–`Step_meanP2`) -/

/-- First-stage plug-in noiseless signal variance `v̄^p_{n,l} = ∑_k (|ĥ_{n,k}|² v^x_{k,l} +
v^h_{n,k} |x̂_{k,l}|²)` (`Step_varP1`, `manuscript.tex:648`). -/
def bigampPlugInVarBar {N K L : ℕ} (hhat : Matrix (Fin N) (Fin K) ℂ)
    (vh : Matrix (Fin N) (Fin K) ℝ) (xhat : Matrix (Fin K) (Fin L) ℂ)
    (vx : Matrix (Fin K) (Fin L) ℝ) : Matrix (Fin N) (Fin L) ℝ :=
  Matrix.of fun n l ↦ ∑ k : Fin K, (‖hhat n k‖ ^ 2 * vx k l + vh n k * ‖xhat k l‖ ^ 2)

/-- Entrywise evaluation of `bigampPlugInVarBar`. -/
@[simp] theorem bigampPlugInVarBar_apply {N K L : ℕ} (hhat : Matrix (Fin N) (Fin K) ℂ)
    (vh : Matrix (Fin N) (Fin K) ℝ) (xhat : Matrix (Fin K) (Fin L) ℂ)
    (vx : Matrix (Fin K) (Fin L) ℝ) (n : Fin N) (l : Fin L) :
    bigampPlugInVarBar hhat vh xhat vx n l =
      ∑ k : Fin K, (‖hhat n k‖ ^ 2 * vx k l + vh n k * ‖xhat k l‖ ^ 2) := by rfl

/-- Plug-in noiseless signal mean `p̄ = ĥ * x̂` (`Step_meanP1`, `manuscript.tex:650`). -/
def bigampPlugInMean {N K L : ℕ} (hhat : Matrix (Fin N) (Fin K) ℂ)
    (xhat : Matrix (Fin K) (Fin L) ℂ) : Matrix (Fin N) (Fin L) ℂ :=
  hhat * xhat

/-- Entrywise evaluation of `bigampPlugInMean`. -/
@[simp] theorem bigampPlugInMean_apply {N K L : ℕ} (hhat : Matrix (Fin N) (Fin K) ℂ)
    (xhat : Matrix (Fin K) (Fin L) ℂ) (n : Fin N) (l : Fin L) :
    bigampPlugInMean hhat xhat n l = ∑ k : Fin K, hhat n k * xhat k l := by rfl

/-- Total plug-in noiseless signal variance `v^p_{n,l} = v̄^p_{n,l} + ∑_k v^h_{n,k} v^x_{k,l}`
(`Step_varP2`, `manuscript.tex:652`). -/
def bigampPlugInVar {N K L : ℕ} (hhat : Matrix (Fin N) (Fin K) ℂ)
    (vh : Matrix (Fin N) (Fin K) ℝ) (xhat : Matrix (Fin K) (Fin L) ℂ)
    (vx : Matrix (Fin K) (Fin L) ℝ) : Matrix (Fin N) (Fin L) ℝ :=
  Matrix.of fun n l ↦ bigampPlugInVarBar hhat vh xhat vx n l + ∑ k : Fin K, vh n k * vx k l

/-- Entrywise evaluation of `bigampPlugInVar`. -/
@[simp] theorem bigampPlugInVar_apply {N K L : ℕ} (hhat : Matrix (Fin N) (Fin K) ℂ)
    (vh : Matrix (Fin N) (Fin K) ℝ) (xhat : Matrix (Fin K) (Fin L) ℂ)
    (vx : Matrix (Fin K) (Fin L) ℝ) (n : Fin N) (l : Fin L) :
    bigampPlugInVar hhat vh xhat vx n l =
      bigampPlugInVarBar hhat vh xhat vx n l + ∑ k : Fin K, vh n k * vx k l := by rfl

/-- Exact independent-product variance factorization identity: `v^p_{n,l}` equals the sum over
`k` of `(E[|h_{n,k}|²] E[|x_{k,l}|²] - |E[h_{n,k}] E[x_{k,l}]|²)`. -/
theorem bigampPlugInVar_eq_prod_moment_sub {N K L : ℕ}
    (hhat : Matrix (Fin N) (Fin K) ℂ) (vh : Matrix (Fin N) (Fin K) ℝ)
    (xhat : Matrix (Fin K) (Fin L) ℂ) (vx : Matrix (Fin K) (Fin L) ℝ)
    (n : Fin N) (l : Fin L) :
    bigampPlugInVar hhat vh xhat vx n l =
      ∑ k : Fin K,
        ((‖hhat n k‖ ^ 2 + vh n k) * (‖xhat k l‖ ^ 2 + vx k l) - ‖hhat n k * xhat k l‖ ^ 2) := by
  simp only [bigampPlugInVar_apply, bigampPlugInVarBar_apply, ← Finset.sum_add_distrib, norm_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Nonnegativity of `bigampPlugInVar` whenever component posterior variances are nonnegative. -/
theorem bigampPlugInVar_nonneg {N K L : ℕ} (hhat : Matrix (Fin N) (Fin K) ℂ)
    {vh : Matrix (Fin N) (Fin K) ℝ} (hvh : ∀ n k, 0 ≤ vh n k)
    (xhat : Matrix (Fin K) (Fin L) ℂ) {vx : Matrix (Fin K) (Fin L) ℝ} (hvx : ∀ k l, 0 ≤ vx k l)
    (n : Fin N) (l : Fin L) : 0 ≤ bigampPlugInVar hhat vh xhat vx n l := by
  rw [bigampPlugInVar_apply, bigampPlugInVarBar_apply]
  exact add_nonneg
    (Finset.sum_nonneg fun k _ ↦ add_nonneg (mul_nonneg (sq_nonneg _) (hvx k l))
      (mul_nonneg (hvh n k) (sq_nonneg _)))
    (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hvh n k) (hvx k l))

/-- Onsager-corrected signal mean update (`Step_meanP2`, `manuscript.tex:655`). -/
def bigampOnsagerMean {N L : ℕ} (pbar : Matrix (Fin N) (Fin L) ℂ)
    (ghatPrev : Matrix (Fin N) (Fin L) ℂ) : Matrix (Fin N) (Fin L) ℂ :=
  Matrix.of fun n l ↦ pbar n l - ghatPrev n l * pbar n l

/-- Entrywise evaluation of `bigampOnsagerMean`. -/
@[simp] theorem bigampOnsagerMean_apply {N L : ℕ} (pbar : Matrix (Fin N) (Fin L) ℂ)
    (ghatPrev : Matrix (Fin N) (Fin L) ℂ) (n : Fin N) (l : Fin L) :
    bigampOnsagerMean pbar ghatPrev n l = pbar n l - ghatPrev n l * pbar n l := by rfl

/-! ### Scaled Residual and Inverse Variance (`Step_varG`, `Step_meanG`) -/

/-- Scaled residual inverse variance `v^g = (1 - v^z / v^p) / v^p` (`Step_varG`,
`manuscript.tex:664`). -/
def bigampResidualInvVar (σSq vp : ℝ) : ℝ :=
  (1 - rxPosteriorVar σSq vp / vp) / vp

/-- Defining equation for `bigampResidualInvVar`. -/
theorem bigampResidualInvVar_def (σSq vp : ℝ) :
    bigampResidualInvVar σSq vp = (1 - rxPosteriorVar σSq vp / vp) / vp := by rfl

/-- Exact algebraic simplification `v^g = (σ² + v^p)⁻¹`. -/
theorem bigampResidualInvVar_eq_inv_add {σSq vp : ℝ} (hvp : vp ≠ 0) (hsum : σSq + vp ≠ 0) :
    bigampResidualInvVar σSq vp = (σSq + vp)⁻¹ := by
  rw [bigampResidualInvVar_def, rxPosteriorVar_def]; field_simp [hvp, hsum]; ring

/-- Scaled residual mean `ĝ = (ẑ - p̂) / v^p` (`Step_meanG`, `manuscript.tex:667`). -/
def bigampResidualMean (σSq vp : ℝ) (y phat : ℂ) : ℂ :=
  (rxPosteriorMean σSq vp y phat - phat) / (vp : ℂ)

/-- Defining equation for `bigampResidualMean`. -/
theorem bigampResidualMean_def (σSq vp : ℝ) (y phat : ℂ) :
    bigampResidualMean σSq vp y phat = (rxPosteriorMean σSq vp y phat - phat) / (vp : ℂ) := by rfl

/-- Exact algebraic simplification `ĝ = (y - p̂) / (σ² + v^p)`. -/
theorem bigampResidualMean_eq_sub_div {σSq vp : ℝ} (hvp : vp ≠ 0) (hsum : σSq + vp ≠ 0)
    (y phat : ℂ) :
    bigampResidualMean σSq vp y phat = (y - phat) / ((σSq + vp : ℝ) : ℂ) := by
  have hvpC : (vp : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hvp
  have hsumC : ((σSq + vp : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsum
  rw [bigampResidualMean_def, rxPosteriorMean_def]; field_simp [hvpC, hsumC]; push_cast; ring

/-- Relation `ĝ = v^g * (y - p̂)` linking `Step_meanG` and `Step_varG`. -/
theorem bigampResidualMean_eq_invVar_mul_sub {σSq vp : ℝ} (hvp : vp ≠ 0) (hsum : σSq + vp ≠ 0)
    (y phat : ℂ) :
    bigampResidualMean σSq vp y phat = (bigampResidualInvVar σSq vp : ℂ) * (y - phat) := by
  rw [bigampResidualMean_eq_sub_div hvp hsum, bigampResidualInvVar_eq_inv_add hvp hsum,
    Complex.ofReal_inv, div_eq_inv_mul]

/-! ### Channel and Signal Pseudo-Observation Updates (`Step_varQ`–`Step_meanR`) -/

/-- Channel pseudo-observation noise variance `v^q_{n,k} = (∑_l |x̂_{k,l}|² v^g_{n,l})⁻¹`
(`Step_varQ`, `manuscript.tex:669`). -/
def bigampChannelPseudoVar {N K L : ℕ} (xhat : Matrix (Fin K) (Fin L) ℂ)
    (vg : Matrix (Fin N) (Fin L) ℝ) : Matrix (Fin N) (Fin K) ℝ :=
  Matrix.of fun n k ↦ (∑ l : Fin L, ‖xhat k l‖ ^ 2 * vg n l)⁻¹

/-- Entrywise evaluation of `bigampChannelPseudoVar`. -/
@[simp] theorem bigampChannelPseudoVar_apply {N K L : ℕ} (xhat : Matrix (Fin K) (Fin L) ℂ)
    (vg : Matrix (Fin N) (Fin L) ℝ) (n : Fin N) (k : Fin K) :
    bigampChannelPseudoVar xhat vg n k = (∑ l : Fin L, ‖xhat k l‖ ^ 2 * vg n l)⁻¹ := by rfl

/-- Channel pseudo-observation mean `q̂_{n,k}` (`Step_meanQ`, `manuscript.tex:671`). -/
def bigampChannelPseudoMean {N K L : ℕ} (hhat : Matrix (Fin N) (Fin K) ℂ)
    (xhat : Matrix (Fin K) (Fin L) ℂ) (vx : Matrix (Fin K) (Fin L) ℝ)
    (ghat : Matrix (Fin N) (Fin L) ℂ) (vg : Matrix (Fin N) (Fin L) ℝ) :
    Matrix (Fin N) (Fin K) ℂ :=
  Matrix.of fun n k ↦
    ((bigampChannelPseudoVar xhat vg n k : ℝ) : ℂ) *
        (∑ l : Fin L, star (xhat k l) * ghat n l) +
      hhat n k * (1 - ((bigampChannelPseudoVar xhat vg n k : ℝ) : ℂ) *
        ((∑ l : Fin L, vx k l * vg n l : ℝ) : ℂ))

/-- Entrywise evaluation of `bigampChannelPseudoMean`. -/
@[simp] theorem bigampChannelPseudoMean_apply {N K L : ℕ} (hhat : Matrix (Fin N) (Fin K) ℂ)
    (xhat : Matrix (Fin K) (Fin L) ℂ) (vx : Matrix (Fin K) (Fin L) ℝ)
    (ghat : Matrix (Fin N) (Fin L) ℂ) (vg : Matrix (Fin N) (Fin L) ℝ)
    (n : Fin N) (k : Fin K) :
    bigampChannelPseudoMean hhat xhat vx ghat vg n k =
      ((bigampChannelPseudoVar xhat vg n k : ℝ) : ℂ) *
          (∑ l : Fin L, star (xhat k l) * ghat n l) +
        hhat n k * (1 - ((bigampChannelPseudoVar xhat vg n k : ℝ) : ℂ) *
          ((∑ l : Fin L, vx k l * vg n l : ℝ) : ℂ)) := by rfl

/-- Signal pseudo-observation noise variance `v^r_{k,l} = (∑_n |ĥ_{n,k}|² v^g_{n,l})⁻¹`
(`Step_varR`, `manuscript.tex:679`). -/
def bigampSignalPseudoVar {N K L : ℕ} (hhat : Matrix (Fin N) (Fin K) ℂ)
    (vg : Matrix (Fin N) (Fin L) ℝ) : Matrix (Fin K) (Fin L) ℝ :=
  Matrix.of fun k l ↦ (∑ n : Fin N, ‖hhat n k‖ ^ 2 * vg n l)⁻¹

/-- Entrywise evaluation of `bigampSignalPseudoVar`. -/
@[simp] theorem bigampSignalPseudoVar_apply {N K L : ℕ} (hhat : Matrix (Fin N) (Fin K) ℂ)
    (vg : Matrix (Fin N) (Fin L) ℝ) (k : Fin K) (l : Fin L) :
    bigampSignalPseudoVar hhat vg k l = (∑ n : Fin N, ‖hhat n k‖ ^ 2 * vg n l)⁻¹ := by rfl

/-- Signal pseudo-observation mean `r̂_{k,l}` (`Step_meanR`, `manuscript.tex:681`, with the
consistent `(n, l)` index on `ĝ_{n,l}` and `v_{n,l}^g`). -/
def bigampSignalPseudoMean {N K L : ℕ} (hhat : Matrix (Fin N) (Fin K) ℂ)
    (vh : Matrix (Fin N) (Fin K) ℝ) (xhat : Matrix (Fin K) (Fin L) ℂ)
    (ghat : Matrix (Fin N) (Fin L) ℂ) (vg : Matrix (Fin N) (Fin L) ℝ) :
    Matrix (Fin K) (Fin L) ℂ :=
  Matrix.of fun k l ↦
    ((bigampSignalPseudoVar hhat vg k l : ℝ) : ℂ) *
        (∑ n : Fin N, star (hhat n k) * ghat n l) +
      xhat k l * (1 - ((bigampSignalPseudoVar hhat vg k l : ℝ) : ℂ) *
        ((∑ n : Fin N, vh n k * vg n l : ℝ) : ℂ))

/-- Entrywise evaluation of `bigampSignalPseudoMean`. -/
@[simp] theorem bigampSignalPseudoMean_apply {N K L : ℕ} (hhat : Matrix (Fin N) (Fin K) ℂ)
    (vh : Matrix (Fin N) (Fin K) ℝ) (xhat : Matrix (Fin K) (Fin L) ℂ)
    (ghat : Matrix (Fin N) (Fin L) ℂ) (vg : Matrix (Fin N) (Fin L) ℝ)
    (k : Fin K) (l : Fin L) :
    bigampSignalPseudoMean hhat vh xhat ghat vg k l =
      ((bigampSignalPseudoVar hhat vg k l : ℝ) : ℂ) *
          (∑ n : Fin N, star (hhat n k) * ghat n l) +
        xhat k l * (1 - ((bigampSignalPseudoVar hhat vg k l : ℝ) : ℂ) *
          ((∑ n : Fin N, vh n k * vg n l : ℝ) : ℂ)) := by rfl

/-- Incremental form `q̂_{n,k} - ĥ_{n,k}` of the channel pseudo-observation mean. -/
theorem bigampChannelPseudoMean_sub_eq {N K L : ℕ} (hhat : Matrix (Fin N) (Fin K) ℂ)
    (xhat : Matrix (Fin K) (Fin L) ℂ) (vx : Matrix (Fin K) (Fin L) ℝ)
    (ghat : Matrix (Fin N) (Fin L) ℂ) (vg : Matrix (Fin N) (Fin L) ℝ)
    (n : Fin N) (k : Fin K) :
    bigampChannelPseudoMean hhat xhat vx ghat vg n k - hhat n k =
      ((bigampChannelPseudoVar xhat vg n k : ℝ) : ℂ) *
        (∑ l : Fin L, (star (xhat k l) * ghat n l -
          hhat n k * ((vx k l * vg n l : ℝ) : ℂ))) := by
  simp only [bigampChannelPseudoMean_apply, Complex.ofReal_sum, Finset.mul_sum,
    Finset.sum_sub_distrib, mul_sub, mul_left_comm]; ring

/-- Incremental form `r̂_{k,l} - x̂_{k,l}` of the signal pseudo-observation mean. -/
theorem bigampSignalPseudoMean_sub_eq {N K L : ℕ} (hhat : Matrix (Fin N) (Fin K) ℂ)
    (vh : Matrix (Fin N) (Fin K) ℝ) (xhat : Matrix (Fin K) (Fin L) ℂ)
    (ghat : Matrix (Fin N) (Fin L) ℂ) (vg : Matrix (Fin N) (Fin L) ℝ)
    (k : Fin K) (l : Fin L) :
    bigampSignalPseudoMean hhat vh xhat ghat vg k l - xhat k l =
      ((bigampSignalPseudoVar hhat vg k l : ℝ) : ℂ) *
        (∑ n : Fin N, (star (hhat n k) * ghat n l -
          xhat k l * ((vh n k * vg n l : ℝ) : ℂ))) := by
  simp only [bigampSignalPseudoMean_apply, Complex.ofReal_sum, Finset.mul_sum,
    Finset.sum_sub_distrib, mul_sub, mul_left_comm]; ring

/-- Relative Frobenius-norm-squared stopping criterion (`tolStart1`, `manuscript.tex:699`). -/
def bigampStoppingCriterion {N L : ℕ} (phat phatPrev : Matrix (Fin N) (Fin L) ℂ)
    (epsAmp : ℝ) : Prop :=
  ‖phat - phatPrev‖ ^ 2 / ‖phat‖ ^ 2 ≤ epsAmp

/-! ### EM Hyper-Parameter Learning and Erratum on `Step_varN` (`manuscript.tex:690–697, 768`) -/

/-- EM update expression for the active channel variance `τ_{n,k}(u+1)` (`Step_varChGain`,
`manuscript.tex:693`). -/
def emChannelGainVarUpdate (pi vd : ℝ) (μ dhat : ℂ) : ℝ :=
  pi * (‖μ - dhat‖ ^ 2 + vd) / pi

/-- Defining equation for `emChannelGainVarUpdate`. -/
theorem emChannelGainVarUpdate_def (pi vd : ℝ) (μ dhat : ℂ) :
    emChannelGainVarUpdate pi vd μ dhat = pi * (‖μ - dhat‖ ^ 2 + vd) / pi := by rfl

/-- Cancellation of `π_{n,k}` in `Step_varChGain` whenever `π_{n,k} ≠ 0`. -/
theorem emChannelGainVarUpdate_eq_of_ne_zero {pi : ℝ} (hpi : pi ≠ 0) (vd : ℝ) (μ dhat : ℂ) :
    emChannelGainVarUpdate pi vd μ dhat = ‖μ - dhat‖ ^ 2 + vd :=
  mul_div_cancel_left₀ _ hpi

/-- EM update expression for the active channel mean `μ_{n,k}(u+1)` (`Step_meanChGain`,
`manuscript.tex:696`). -/
def emChannelGainMeanUpdate (pi : ℝ) (dhat : ℂ) : ℂ :=
  ((pi : ℂ) * dhat) / (pi : ℂ)

/-- Defining equation for `emChannelGainMeanUpdate`. -/
theorem emChannelGainMeanUpdate_def (pi : ℝ) (dhat : ℂ) :
    emChannelGainMeanUpdate pi dhat = ((pi : ℂ) * dhat) / (pi : ℂ) := by rfl

/-- Cancellation of `π_{n,k}` in `Step_meanChGain` whenever `π_{n,k} ≠ 0`. -/
theorem emChannelGainMeanUpdate_eq_of_ne_zero {pi : ℝ} (hpi : pi ≠ 0) (dhat : ℂ) :
    emChannelGainMeanUpdate pi dhat = dhat :=
  mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hpi)

/-- Exact scalar EM posterior conditional second moment `E[|y - z|² | y] = |y - p̂|² /
(1 + v^p / σ²)² + v^z` under the decoupled scalar Gaussian model (`Eq_EM1`). -/
def trueEmNoiseVarTerm (σSq vp : ℝ) (y phat : ℂ) : ℝ :=
  ‖y - phat‖ ^ 2 / (1 + vp / σSq) ^ 2 + rxPosteriorVar σSq vp

/-- Defining equation for `trueEmNoiseVarTerm`. -/
theorem trueEmNoiseVarTerm_def (σSq vp : ℝ) (y phat : ℂ) :
    trueEmNoiseVarTerm σSq vp y phat =
      ‖y - phat‖ ^ 2 / (1 + vp / σSq) ^ 2 + rxPosteriorVar σSq vp := by rfl

/-- Compiled per-entry summand in `Step_varN` (`manuscript.tex:690`), which omits the square on
`1 + v^p / σ²`. -/
def paperEmNoiseVarTerm (σSq vp : ℝ) (y phat : ℂ) : ℝ :=
  ‖y - phat‖ ^ 2 / (1 + vp / σSq) + rxPosteriorVar σSq vp

/-- Defining equation for `paperEmNoiseVarTerm`. -/
theorem paperEmNoiseVarTerm_def (σSq vp : ℝ) (y phat : ℂ) :
    paperEmNoiseVarTerm σSq vp y phat =
      ‖y - phat‖ ^ 2 / (1 + vp / σSq) + rxPosteriorVar σSq vp := by rfl

/-- Repaired matrix-level EM noise variance update `(NL)⁻¹ ∑_{n,l} trueEmNoiseVarTerm`. -/
def trueEmNoiseVarUpdate {N L : ℕ} (σSq : ℝ) (Y Phat : Matrix (Fin N) (Fin L) ℂ)
    (Vp : Matrix (Fin N) (Fin L) ℝ) : ℝ :=
  ((N * L : ℕ) : ℝ)⁻¹ *
    ∑ n : Fin N, ∑ l : Fin L, trueEmNoiseVarTerm σSq (Vp n l) (Y n l) (Phat n l)

/-- Compiled matrix-level EM noise variance update `σ²(u+1)` from `Step_varN`
(`manuscript.tex:690`). -/
def paperEmNoiseVarUpdate {N L : ℕ} (σSq : ℝ) (Y Phat : Matrix (Fin N) (Fin L) ℂ)
    (Vp : Matrix (Fin N) (Fin L) ℝ) : ℝ :=
  ((N * L : ℕ) : ℝ)⁻¹ *
    ∑ n : Fin N, ∑ l : Fin L, paperEmNoiseVarTerm σSq (Vp n l) (Y n l) (Phat n l)

/-- Exact scalar Gaussian posterior conditional second moment `E[|y - z|² | y; p̂, v^p, σ²]`
equals `trueEmNoiseVarTerm σSq vp y phat`. -/
theorem rxPosterior_condSqErr_eq {σSq vp : ℝ} (hσ : 0 < σSq) (hvp : 0 < vp) (y phat : ℂ) :
    ∫ z : Unit → ℂ,
        (scalarComplexGaussianPDF (z ()) σSq y * scalarComplexGaussianPDF phat vp (z ()) /
          scalarComplexGaussianPDF phat (σSq + vp) y) * ‖y - z ()‖ ^ 2 =
      trueEmNoiseVarTerm σSq vp y phat := by
  let zhat := rxPosteriorMean σSq vp y phat; let vz := rxPosteriorVar σSq vp
  let pdfZ := properComplexGaussianPDFReal (fun _ : Unit ↦ zhat) ((vz : ℂ) • 1)
  let w : (Unit → ℂ) → ℝ := fun z ↦
    scalarComplexGaussianPDF (z ()) σSq y * scalarComplexGaussianPDF phat vp (z ()) /
      scalarComplexGaussianPDF phat (σSq + vp) y
  have hpost : 0 < vz := by
    dsimp only [vz]; rw [rxPosteriorVar_def]; exact div_pos (mul_pos hσ hvp) (add_pos hσ hvp)
  have hp_ne := (scalarComplexGaussianPDF_pos phat (add_pos hσ hvp) y).ne'
  have hw_eq : w = pdfZ := by
    ext z; dsimp only [w, pdfZ, zhat, vz]
    rw [scalarComplexGaussianPDF_def phat vp (z ()),
      show (fun _ : Unit ↦ z ()) = z from funext fun ⟨⟩ ↦ rfl,
      rxPosterior_conjugate_product hσ hvp y phat z, mul_div_cancel_left₀ _ hp_ne]
  obtain ⟨hid_int, hcent_int⟩ := properComplexGaussianPDFReal_unit_integrable zhat hpost
  have hw_eq' : w = fun z ↦ properComplexGaussianPDFReal (fun _ : Unit ↦ zhat) ((vz : ℂ) • 1) z :=
    hw_eq
  simp_rw [← congrFun hw_eq'] at hid_int hcent_int
  have hw_int : Integrable w volume := hw_eq ▸ integrable_properComplexGaussianPDFReal _ _
  have hdiff_int : Integrable (fun z : Unit → ℂ ↦ w z • (z () - zhat)) volume :=
    (hid_int.sub (hw_int.smul_const zhat)).congr
      (Filter.Eventually.of_forall fun _ ↦ by dsimp only; rw [Pi.sub_apply, smul_sub])
  have hw_sum : ∫ z : Unit → ℂ, w z = 1 := by
    rw [hw_eq]
    exact integral_properComplexGaussianPDFReal_eq_one _ (posDef_smul_one_unit_alg hpost)
  have hdiff_val : ∫ z : Unit → ℂ, w z • (z () - zhat) = 0 := by
    simp_rw [smul_sub]; rw [integral_sub hid_int (hw_int.smul_const zhat),
      rxPosterior_condMean_eq hσ hvp y phat, integral_smul_const, hw_sum, one_smul, sub_self]
  have hL_int := (twoDotCLMAlg (y - zhat)).integrable_comp hdiff_int
  have h1_int :=
    (hcent_int.sub hL_int).congr (Filter.Eventually.of_forall fun _ ↦ Pi.sub_apply _ _ _)
  have hexp : (fun z : Unit → ℂ ↦ w z * ‖y - z ()‖ ^ 2) = fun z ↦
      w z * ‖z () - zhat‖ ^ 2 - twoDotCLMAlg (y - zhat) (w z • (z () - zhat)) +
        w z * ‖y - zhat‖ ^ 2 := by
    ext z; have hsq := norm_sub_sq_eq_sub_twoDot_add (z () - zhat) (y - zhat)
    rw [sub_sub_sub_cancel_right, norm_sub_rev (z ()) y] at hsq
    rw [(twoDotCLMAlg (y - zhat)).map_smul, smul_eq_mul, hsq]; ring
  have hbias : ‖y - zhat‖ ^ 2 = ‖y - phat‖ ^ 2 / (1 + vp / σSq) ^ 2 := by
    have hsub : y - zhat = ((σSq / (σSq + vp) : ℝ) : ℂ) * (y - phat) := by
      dsimp only [zhat]; rw [rxPosteriorMean_def]; push_cast
      field_simp [Complex.ofReal_ne_zero.mpr (add_pos hσ hvp).ne']; ring
    rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    field_simp [hσ.ne', (add_pos hσ hvp).ne']
  change ∫ z : Unit → ℂ, w z * ‖y - z ()‖ ^ 2 = trueEmNoiseVarTerm σSq vp y phat
  rw [hexp, integral_add h1_int (hw_int.mul_const _), integral_sub hcent_int hL_int,
    (twoDotCLMAlg (y - zhat)).integral_comp_comm hdiff_int, hdiff_val, map_zero, sub_zero,
    rxPosterior_condVar_eq hσ hvp y phat, integral_mul_const, hw_sum, one_mul, hbias,
    trueEmNoiseVarTerm_def]; ring

/-- **Disproof of `Step_varN` (`manuscript.tex:690`)**: at `y = 2`, `p̂ = 0`, `σ² = 1`, `v^p = 1`,
the exact EM conditional second moment `trueEmNoiseVarTerm` evaluates to `3 / 2` whereas the
compiled `paperEmNoiseVarTerm` (with first-power denominator `1 + v^p / σ²`) evaluates to
`5 / 2`. -/
theorem disproof_step_varN :
    trueEmNoiseVarTerm 1 1 2 0 = 3 / 2 ∧
      paperEmNoiseVarTerm 1 1 2 0 = 5 / 2 ∧
      trueEmNoiseVarTerm 1 1 2 0 ≠ paperEmNoiseVarTerm 1 1 2 0 := by
  have hnorm : ‖(2 : ℂ) - 0‖ ^ 2 = 4 := by
    rw [sub_zero, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_real]; norm_num
  have ht : trueEmNoiseVarTerm 1 1 2 0 = 3 / 2 := by
    rw [trueEmNoiseVarTerm_def, rxPosteriorVar_def, hnorm]; norm_num
  have hp : paperEmNoiseVarTerm 1 1 2 0 = 5 / 2 := by
    rw [paperEmNoiseVarTerm_def, rxPosteriorVar_def, hnorm]; norm_num
  exact ⟨ht, hp, by rw [ht, hp]; norm_num⟩

end Papers.arxiv_2303_04414
