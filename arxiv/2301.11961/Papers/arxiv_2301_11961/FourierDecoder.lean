module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuming Chen, Daniel Sanz-Alonso, Rebecca
   Willett, "Reduced-order autodifferentiable ensemble Kalman filters", arXiv:2301.11961v1,
   https://arxiv.org/abs/2301.11961, DOI: https://doi.org/10.1088/1361-6420/acff14. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import Papers.arxiv_2301_11961.SpatialDFT

import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# Fourier Layers, Fourier Neural Decoder, and Fourier Dynamics Surrogates

Complete, `sorry`-free formalization under standard Lean axioms of the Fourier operator-learning
architectures in Yuming Chen, Daniel Sanz-Alonso, and Rebecca Willett, *Reduced-Order
Autodifferentiable Ensemble Kalman Filters* (`ROAD-EnKF.tex`,
Section 4.1 and Appendix A), covering `specConvLayer` circular-shift equivariance, `FourierLayer`
stacks, one-sided Hermitian latent lifting, `FourierNeuralDecoder` ($\mathcal{D}_\gamma$),
Appendix A `FourierDynamicsNet` ($F_\alpha$), pointwise & global $\mathbb{R}$-differentiability,
Table 2 `relu` local differentiability & continuity, and intended-domain multi-layer witnesses.

## Main declarations

- `Papers.arxiv_2301_11961.specConvLayer_spatialCircularShift`,
  `Papers.arxiv_2301_11961.oneByOneConv`, `Papers.arxiv_2301_11961.channelLayerNorm`,
  `Papers.arxiv_2301_11961.relu`, `Papers.arxiv_2301_11961.FourierLayerParams`,
  `Papers.arxiv_2301_11961.fourierLayerPreAct`,
  `Papers.arxiv_2301_11961.fourierLayer`, `Papers.arxiv_2301_11961.fourierLayerStack`.
- `Papers.arxiv_2301_11961.hermitianSpectrumFromLatent`,
  `Papers.arxiv_2301_11961.FourierNeuralDecoderParams`,
  `Papers.arxiv_2301_11961.fourierNeuralDecoder`,
  `Papers.arxiv_2301_11961.FourierDynamicsNetParams`,
  `Papers.arxiv_2301_11961.fourierDynamicsNet`,
  `Papers.arxiv_2301_11961.differentiableAt_fourierNeuralDecoder_param`,
  `Papers.arxiv_2301_11961.differentiableAt_fourierNeuralDecoder`,
  `Papers.arxiv_2301_11961.differentiableAt_fourierNeuralDecoder_relu`,
  `Papers.arxiv_2301_11961.differentiable_fourierNeuralDecoder`,
  `Papers.arxiv_2301_11961.differentiableAt_fourierDynamicsNet_param`,
  `Papers.arxiv_2301_11961.differentiableAt_fourierDynamicsNet`,
  `Papers.arxiv_2301_11961.differentiableAt_fourierDynamicsNet_relu`,
  `Papers.arxiv_2301_11961.differentiable_fourierDynamicsNet`,
  `Papers.arxiv_2301_11961.fourierDynamicsNet_euclideanCircularShift`,
  `Papers.arxiv_2301_11961.exists_nonconstant_differentiable_fourierNeuralDecoder`,
  `Papers.arxiv_2301_11961.exists_nonconstant_differentiableAt_fourierNeuralDecoder_relu`.

## Source correspondence

Corresponds to `ROAD-EnKF.tex`:
- Section 4.1 (lines 388–405, Footnote 2, Table 2 hyperparameter specification):
  `oneByOneConv`, `channelLayerNorm`, `relu`, `fourierLayer`,
  `fourierLayerStack`, `complexLinearLift`, `truncateOrZeroPad`, `hermitianSpectrumFromLatent`,
  `channelTwoLayerMLP`, `fourierNeuralDecoder`.
- Appendix A (lines 875–879): `fourierDynamicsNet`,
  `fourierNeuralDecoder_eq_fourierDynamicsNet`, `fourierDynamicsNet_euclideanCircularShift`.

## Formalization Notes

None (see `SpatialDFT.lean` for Section 4.1 Footnote 1).
-/

public section

open scoped Matrix ComplexConjugate

namespace Papers.arxiv_2301_11961

/-- **Spatial circular-shift equivariance of `specConvLayer`**. -/
theorem specConvLayer_spatialCircularShift {nout nin du : ℕ}
    (W : Fin nout → Fin nin → Fin du → ℂ) (s : ℕ) (v : Fin nin → Fin du → ℝ) :
    specConvLayer W (fun j ↦ spatialCircularShift s (v j)) =
      fun i ↦ spatialCircularShift s (specConvLayer W v i) := by
  ext i x
  have hrc : realToComplexChannels (fun j ↦ spatialCircularShift s (v j)) =
      fun j ↦ spatialCircularShift s (realToComplexChannels v j) := by
    ext j x; simp only [realToComplexChannels_apply, spatialCircularShift_apply]
  have hmix : specChannelMix W
        (channelDFT (fun j ↦ spatialCircularShift s (realToComplexChannels v j))) i =
      fun k ↦ Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) * (s : ℂ) / (du : ℂ)) *
        specChannelMix W (channelDFT (realToComplexChannels v)) i k := by
    ext k; simp only [specChannelMix_apply, channelDFT_apply, spatialDFT_spatialCircularShift,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp only [specConvLayer_apply, spatialCircularShift_apply, hrc, hmix, spatialIDFT_phase_mul]

/-! ### Section 4: Fourier Layers, `FourierNeuralDecoder`, and `FourierDynamicsNet` -/

/-- Pointwise `1 × 1` convolutional layer (`1x1Conv`, Section 4.1, line 392). -/
def oneByOneConv {nout nin du : ℕ} (A : Matrix (Fin nout) (Fin nin) ℝ) (b : Fin nout → ℝ)
    (v : Fin nin → Fin du → ℝ) : Fin nout → Fin du → ℝ :=
  fun i x ↦ (A.mulVec (fun j ↦ v j x)) i + b i
theorem oneByOneConv_def {nout nin du : ℕ} (A : Matrix (Fin nout) (Fin nin) ℝ)
    (b : Fin nout → ℝ) (v : Fin nin → Fin du → ℝ) :
    oneByOneConv A b v = fun i x ↦ (A.mulVec (fun j ↦ v j x)) i + b i := by rfl
@[simp, grind =] theorem oneByOneConv_apply {nout nin du : ℕ} (A : Matrix (Fin nout) (Fin nin) ℝ)
    (b : Fin nout → ℝ) (v : Fin nin → Fin du → ℝ) (i : Fin nout) (x : Fin du) :
    oneByOneConv A b v i x = (A.mulVec (fun j ↦ v j x)) i + b i := by rfl

/-- Identity residual connection specialization (`nout = nin`, `A = 1`, `b = 0`). -/
@[simp] theorem oneByOneConv_one_zero {n du : ℕ} (v : Fin n → Fin du → ℝ) :
    oneByOneConv (1 : Matrix (Fin n) (Fin n) ℝ) 0 v = v := by ext i x; simp

/-- `oneByOneConv` commutes with spatial circular shifts. -/
theorem oneByOneConv_spatialCircularShift {nout nin du : ℕ}
    (A : Matrix (Fin nout) (Fin nin) ℝ) (b : Fin nout → ℝ) (s : ℕ) (v : Fin nin → Fin du → ℝ) :
    oneByOneConv A b (fun j ↦ spatialCircularShift s (v j)) =
      fun i ↦ spatialCircularShift s (oneByOneConv A b v i) := by
  ext i x; simp only [oneByOneConv_apply, spatialCircularShift_apply]

/-- Per-grid-point empirical mean across `nc` channels. -/
noncomputable def channelMean {nc du : ℕ} (v : Fin nc → Fin du → ℝ) (x : Fin du) : ℝ :=
  (nc : ℝ)⁻¹ * ∑ i : Fin nc, v i x
theorem channelMean_def {nc du : ℕ} (v : Fin nc → Fin du → ℝ) :
    channelMean v = fun x ↦ (nc : ℝ)⁻¹ * ∑ i : Fin nc, v i x := by rfl
@[simp, grind =] theorem channelMean_apply {nc du : ℕ} (v : Fin nc → Fin du → ℝ) (x : Fin du) :
    channelMean v x = (nc : ℝ)⁻¹ * ∑ i : Fin nc, v i x := by rfl

/-- Per-grid-point empirical variance across `nc` channels. -/
noncomputable def channelVar {nc du : ℕ} (v : Fin nc → Fin du → ℝ) (x : Fin du) : ℝ :=
  (nc : ℝ)⁻¹ * ∑ i : Fin nc, (v i x - channelMean v x) ^ 2
theorem channelVar_def {nc du : ℕ} (v : Fin nc → Fin du → ℝ) :
    channelVar v = fun x ↦ (nc : ℝ)⁻¹ * ∑ i : Fin nc, (v i x - channelMean v x) ^ 2 := by rfl
@[simp, grind =] theorem channelVar_apply {nc du : ℕ} (v : Fin nc → Fin du → ℝ) (x : Fin du) :
    channelVar v x = (nc : ℝ)⁻¹ * ∑ i : Fin nc, (v i x - channelMean v x) ^ 2 := by rfl

/-- Empirical channel variance is non-negative. -/
theorem channelVar_nonneg {nc du : ℕ} (v : Fin nc → Fin du → ℝ) (x : Fin du) :
    0 ≤ channelVar v x :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg nc)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Channelwise LayerNorm (`Norm = LayerNorm` in Table 2, `ROAD-EnKF.tex`, line 568). -/
noncomputable def channelLayerNorm {nc du : ℕ} (eps : ℝ) (scale shift : Fin nc → ℝ)
    (v : Fin nc → Fin du → ℝ) : Fin nc → Fin du → ℝ :=
  fun i x ↦ scale i * ((v i x - channelMean v x) / Real.sqrt (channelVar v x + eps)) + shift i
theorem channelLayerNorm_def {nc du : ℕ} (eps : ℝ) (scale shift : Fin nc → ℝ)
    (v : Fin nc → Fin du → ℝ) : channelLayerNorm eps scale shift v = fun i x ↦
      scale i * ((v i x - channelMean v x) / Real.sqrt (channelVar v x + eps)) + shift i := by rfl
@[simp, grind =] theorem channelLayerNorm_apply {nc du : ℕ} (eps : ℝ) (scale shift : Fin nc → ℝ)
    (v : Fin nc → Fin du → ℝ) (i : Fin nc) (x : Fin du) :
    channelLayerNorm eps scale shift v i x =
      scale i * ((v i x - channelMean v x) / Real.sqrt (channelVar v x + eps)) + shift i := by rfl

/-- With unit scale `1` and zero shift `0`, `channelLayerNorm` has zero sum across channels. -/
theorem sum_channelLayerNorm_one_zero {nc du : ℕ} (eps : ℝ) (v : Fin nc → Fin du → ℝ)
    (x : Fin du) : ∑ i : Fin nc, channelLayerNorm eps 1 0 v i x = 0 := by
  rcases Nat.eq_zero_or_pos nc with rfl | hnc
  · simp
  · have hne : (nc : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hnc.ne'
    simp only [channelLayerNorm_apply, Pi.one_apply, Pi.zero_apply, one_mul, add_zero,
      ← Finset.sum_div]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, channelMean_apply, mul_inv_cancel_left₀ hne, sub_self, zero_div]

/-- With unit scale `1` and zero shift `0`, `channelLayerNorm` produces zero channel mean. -/
theorem channelMean_channelLayerNorm_one_zero {nc du : ℕ} (eps : ℝ)
    (v : Fin nc → Fin du → ℝ) (x : Fin du) :
    channelMean (channelLayerNorm eps 1 0 v) x = 0 := by
  rw [channelMean_apply, sum_channelLayerNorm_one_zero, mul_zero]

/-- `channelLayerNorm` commutes with spatial circular shifts. -/
theorem channelLayerNorm_spatialCircularShift {nc du : ℕ} (eps : ℝ) (scale shift : Fin nc → ℝ)
    (s : ℕ) (v : Fin nc → Fin du → ℝ) :
    channelLayerNorm eps scale shift (fun j ↦ spatialCircularShift s (v j)) =
      fun i ↦ spatialCircularShift s (channelLayerNorm eps scale shift v i) := by
  ext i x; simp only [channelLayerNorm_apply, channelMean_apply, channelVar_apply,
    spatialCircularShift_apply]

/-- Scalar Rectified Linear Unit `relu x = max x 0` (`ROAD-EnKF.tex`, Table 2, line 569),
recalled from `NeuralNetwork.relu`. -/
abbrev relu : ℝ → ℝ := NeuralNetwork.relu
theorem relu_def (x : ℝ) : relu x = max x 0 := NeuralNetwork.relu_def x
@[simp, grind =] theorem relu_apply (x : ℝ) : relu x = max x 0 := by rfl
theorem relu_nonneg (x : ℝ) : 0 ≤ relu x := NeuralNetwork.relu_nonneg x
theorem relu_of_nonneg {x : ℝ} (hx : 0 ≤ x) : relu x = x := NeuralNetwork.relu_eq_self_of_nonneg hx
theorem relu_of_nonpos {x : ℝ} (hx : x ≤ 0) : relu x = 0 := NeuralNetwork.relu_eq_zero_of_nonpos hx

/-- Global continuity of `relu`. -/
theorem continuous_relu : Continuous relu := NeuralNetwork.continuous_relu

/-- Right/positive derivative of `relu`: `HasDerivAt relu 1 x` for `0 < x`. -/
theorem hasDerivAt_relu_of_pos {x : ℝ} (hx : 0 < x) : HasDerivAt relu 1 x :=
  (hasDerivAt_id x).congr_of_eventuallyEq
    ((eventually_gt_nhds hx).mono fun _ hy ↦ relu_of_nonneg hy.le)

/-- Left/negative derivative of `relu`: `HasDerivAt relu 0 x` for `x < 0`. -/
theorem hasDerivAt_relu_of_neg {x : ℝ} (hx : x < 0) : HasDerivAt relu 0 x :=
  (hasDerivAt_const x 0).congr_of_eventuallyEq
    ((eventually_lt_nhds hx).mono fun _ hy ↦ relu_of_nonpos hy.le)

/-- Pointwise `ℝ`-differentiability of `relu` at every nonzero input `x ≠ 0`. -/
theorem differentiableAt_relu_of_ne_zero {x : ℝ} (hx : x ≠ 0) : DifferentiableAt ℝ relu x :=
  hx.lt_or_gt.elim (fun h ↦ (hasDerivAt_relu_of_neg h).differentiableAt)
    (fun h ↦ (hasDerivAt_relu_of_pos h).differentiableAt)

/-- Learned parameters of a single 1D Fourier layer (`ROAD-EnKF.tex`). -/
@[ext] structure FourierLayerParams (nin nout du : ℕ) where
  /-- Complex spectral mixing weights `W ∈ ℂ^{nout × nin × du}` of `specConvLayer`. -/
  specWeight : Fin nout → Fin nin → Fin du → ℂ
  /-- Channel mixing matrix `A ∈ ℝ^{nout × nin}` of `oneByOneConv`. -/
  convWeight : Matrix (Fin nout) (Fin nin) ℝ
  /-- Channel bias vector `b ∈ ℝ^{nout}` of `oneByOneConv`. -/
  convBias : Fin nout → ℝ
  /-- Affine scale vector `γ ∈ ℝ^{nout}` of `channelLayerNorm`. -/
  normScale : Fin nout → ℝ
  /-- Affine shift vector `β ∈ ℝ^{nout}` of `channelLayerNorm`. -/
  normShift : Fin nout → ℝ
  /-- Variance floor `ε` of `channelLayerNorm`. -/
  normEps : ℝ

/-- Pre-activation `Norm(SpecConv(v) + 1x1Conv(v))` inside a Fourier layer. -/
noncomputable def fourierLayerPreAct {nin nout du : ℕ}
    (params : FourierLayerParams nin nout du) (v : Fin nin → Fin du → ℝ) :
    Fin nout → Fin du → ℝ :=
  channelLayerNorm params.normEps params.normScale params.normShift
    (specConvLayer params.specWeight v + oneByOneConv params.convWeight params.convBias v)
theorem fourierLayerPreAct_def {nin nout du : ℕ} (params : FourierLayerParams nin nout du)
    (v : Fin nin → Fin du → ℝ) : fourierLayerPreAct params v =
      channelLayerNorm params.normEps params.normScale params.normShift
        (specConvLayer params.specWeight v +
          oneByOneConv params.convWeight params.convBias v) := by rfl
@[simp, grind =] theorem fourierLayerPreAct_apply {nin nout du : ℕ}
    (params : FourierLayerParams nin nout du) (v : Fin nin → Fin du → ℝ)
    (i : Fin nout) (x : Fin du) : fourierLayerPreAct params v i x =
      channelLayerNorm params.normEps params.normScale params.normShift
        (specConvLayer params.specWeight v +
          oneByOneConv params.convWeight params.convBias v) i x := by rfl

/-- Single Fourier layer `v ↦ Act(Norm(SpecConv(v) + 1x1Conv(v)))`. -/
noncomputable def fourierLayer {nin nout du : ℕ} (act : ℝ → ℝ)
    (params : FourierLayerParams nin nout du) (v : Fin nin → Fin du → ℝ) : Fin nout → Fin du → ℝ :=
  fun i x ↦ act (channelLayerNorm params.normEps params.normScale params.normShift
    (specConvLayer params.specWeight v + oneByOneConv params.convWeight params.convBias v) i x)
theorem fourierLayer_def {nin nout du : ℕ} (act : ℝ → ℝ)
    (params : FourierLayerParams nin nout du) (v : Fin nin → Fin du → ℝ) :
    fourierLayer act params v = fun i x ↦
      act (channelLayerNorm params.normEps params.normScale params.normShift
        (specConvLayer params.specWeight v +
          oneByOneConv params.convWeight params.convBias v) i x) := by rfl
@[simp, grind =] theorem fourierLayer_apply {nin nout du : ℕ} (act : ℝ → ℝ)
    (params : FourierLayerParams nin nout du) (v : Fin nin → Fin du → ℝ)
    (i : Fin nout) (x : Fin du) : fourierLayer act params v i x =
      act (channelLayerNorm params.normEps params.normScale params.normShift
        (specConvLayer params.specWeight v +
          oneByOneConv params.convWeight params.convBias v) i x) := by rfl

/-- Every Fourier layer commutes with spatial circular shifts. -/
theorem fourierLayer_spatialCircularShift {nin nout du : ℕ} (act : ℝ → ℝ)
    (params : FourierLayerParams nin nout du) (s : ℕ) (v : Fin nin → Fin du → ℝ) :
    fourierLayer act params (fun j ↦ spatialCircularShift s (v j)) =
      fun i ↦ spatialCircularShift s (fourierLayer act params v i) := by
  have hsum : specConvLayer params.specWeight (fun j ↦ spatialCircularShift s (v j)) +
        oneByOneConv params.convWeight params.convBias (fun j ↦ spatialCircularShift s (v j)) =
      fun i ↦ spatialCircularShift s
        ((specConvLayer params.specWeight v +
          oneByOneConv params.convWeight params.convBias v) i) := by
    rw [specConvLayer_spatialCircularShift, oneByOneConv_spatialCircularShift]
    ext i x; simp only [Pi.add_apply, spatialCircularShift_apply]
  ext i x; simp only [fourierLayer_apply, hsum, channelLayerNorm_spatialCircularShift,
    spatialCircularShift_apply]

/-- Sequential composition of `L` Fourier layers across widths `channels : Fin (L + 1) → ℕ`. -/
noncomputable def fourierLayerStack :
    {L : ℕ} → {channels : Fin (L + 1) → ℕ} → {du : ℕ} → (act : ℝ → ℝ) →
    ((l : Fin L) → FourierLayerParams (channels l.castSucc) (channels l.succ) du) →
    (Fin (channels 0) → Fin du → ℝ) → (Fin (channels (Fin.last L)) → Fin du → ℝ)
  | 0, _, _, _, _, v => v
  | L + 1, channels, _, act, layers, v =>
      fourierLayerStack (L := L) (channels := fun l ↦ channels l.succ) act
        (fun l ↦ layers l.succ) (fourierLayer act (layers 0) v)
@[simp] theorem fourierLayerStack_zero {channels : Fin 1 → ℕ} {du : ℕ} (act : ℝ → ℝ)
    (layers : (l : Fin 0) → FourierLayerParams (channels l.castSucc) (channels l.succ) du)
    (v : Fin (channels 0) → Fin du → ℝ) : fourierLayerStack act layers v = v := by rfl
@[simp] theorem fourierLayerStack_succ {L : ℕ} {channels : Fin (L + 2) → ℕ} {du : ℕ} (act : ℝ → ℝ)
    (layers : (l : Fin (L + 1)) → FourierLayerParams (channels l.castSucc) (channels l.succ) du)
    (v : Fin (channels 0) → Fin du → ℝ) : fourierLayerStack act layers v =
      fourierLayerStack (L := L) (channels := fun l ↦ channels l.succ) act
        (fun l ↦ layers l.succ) (fourierLayer act (layers 0) v) := by rfl

/-- Multi-layer Fourier stacks commute with spatial circular shifts. -/
theorem fourierLayerStack_spatialCircularShift :
    ∀ {L : ℕ} {channels : Fin (L + 1) → ℕ} {du : ℕ} (act : ℝ → ℝ)
      (layers : (l : Fin L) → FourierLayerParams (channels l.castSucc) (channels l.succ) du)
      (s : ℕ) (v : Fin (channels 0) → Fin du → ℝ),
      fourierLayerStack act layers (fun j ↦ spatialCircularShift s (v j)) =
        fun i ↦ spatialCircularShift s (fourierLayerStack act layers v i)
  | 0, _, _, _, _, _, _ => rfl
  | L + 1, channels, du, act, layers, s, v => by
      let p0 : FourierLayerParams (channels 0) (channels (0 : Fin (L + 1)).succ) du := layers 0
      exact (congrArg (fourierLayerStack (L := L) (channels := fun l ↦ channels l.succ) act
        fun l ↦ layers l.succ) (fourierLayer_spatialCircularShift act p0 s v)).trans
        (fourierLayerStack_spatialCircularShift (L := L) (channels := fun l ↦ channels l.succ)
          act (fun l ↦ layers l.succ) s (fourierLayer act p0 v))

/-- Channel width schedule `(1, n_1, ..., n_L)` starting at `n_0 = 1`. -/
abbrev channelSchedule {L : ℕ} (channels : Fin L → ℕ) : Fin (L + 1) → ℕ :=
  Fin.cons (α := fun _ ↦ ℕ) 1 channels

/-- Initial complex affine lifting `f₀(z) = W₀ z + b₀ ∈ ℂ^h` (`ROAD-EnKF.tex`, line 388). -/
def complexLinearLift {dz h : ℕ} (W0 : Matrix (Fin h) (Fin dz) ℂ) (b0 : Fin h → ℂ)
    (z : EuclideanSpace ℝ (Fin dz)) : Fin h → ℂ := fun m ↦ (∑ j : Fin dz, W0 m j * (z j : ℂ)) + b0 m
theorem complexLinearLift_def {dz h : ℕ} (W0 : Matrix (Fin h) (Fin dz) ℂ) (b0 : Fin h → ℂ)
    (z : EuclideanSpace ℝ (Fin dz)) :
    complexLinearLift W0 b0 z = fun m ↦ (∑ j : Fin dz, W0 m j * (z j : ℂ)) + b0 m := by rfl
@[simp, grind =] theorem complexLinearLift_apply {dz h : ℕ} (W0 : Matrix (Fin h) (Fin dz) ℂ)
    (b0 : Fin h → ℂ) (z : EuclideanSpace ℝ (Fin dz)) (m : Fin h) :
    complexLinearLift W0 b0 z m = (∑ j : Fin dz, W0 m j * (z j : ℂ)) + b0 m := by rfl

/-- Truncation (`m ≤ h`) or zero-padding (`h < m`) of `z0 : Fin h → ℂ` (Footnote 2, line 388). -/
def truncateOrZeroPad {h : ℕ} (m : ℕ) (z0 : Fin h → ℂ) (k : Fin m) : ℂ :=
  if hk : k.val < h then z0 ⟨k.val, hk⟩ else 0
theorem truncateOrZeroPad_def {h : ℕ} (m : ℕ) (z0 : Fin h → ℂ) :
    truncateOrZeroPad m z0 = fun k : Fin m ↦ if hk : k.val < h then z0 ⟨k.val, hk⟩ else 0 := by rfl
@[simp, grind =] theorem truncateOrZeroPad_apply {h : ℕ} (m : ℕ) (z0 : Fin h → ℂ) (k : Fin m) :
    truncateOrZeroPad m z0 k = if hk : k.val < h then z0 ⟨k.val, hk⟩ else 0 := by rfl

/-- Real-part projection at self-conjugate Fourier modes (`k = 0`, and Nyquist `k = du / 2` when
`du % 2 = 0`). -/
def realProjectSelfConjModes {du : ℕ} (c : Fin (du / 2 + 1) → ℂ) (k : Fin (du / 2 + 1)) : ℂ :=
  if k.val = 0 ∨ (du % 2 = 0 ∧ k.val = du / 2) then ((c k).re : ℂ) else c k
@[simp, grind =] theorem realProjectSelfConjModes_apply {du : ℕ} (c : Fin (du / 2 + 1) → ℂ)
    (k : Fin (du / 2 + 1)) : realProjectSelfConjModes c k =
      if k.val = 0 ∨ (du % 2 = 0 ∧ k.val = du / 2) then ((c k).re : ℂ) else c k := by rfl

/-- Full latent-to-spectrum map combining `complexLinearLift`, Footnote 2 truncation/zero-padding,
and one-sided Hermitian extension (`ROAD-EnKF.tex`, Section 4.1, line 388 & Footnote 2). -/
def hermitianSpectrumFromLatent {dz h : ℕ} (du : ℕ) (W0 : Matrix (Fin h) (Fin dz) ℂ)
    (b0 : Fin h → ℂ) (z : EuclideanSpace ℝ (Fin dz)) : Fin du → ℂ :=
  extendHalfSpectrum1D (realProjectSelfConjModes
    (truncateOrZeroPad (du / 2 + 1) (complexLinearLift W0 b0 z)))
theorem hermitianSpectrumFromLatent_def {dz h : ℕ} (du : ℕ) (W0 : Matrix (Fin h) (Fin dz) ℂ)
    (b0 : Fin h → ℂ) (z : EuclideanSpace ℝ (Fin dz)) : hermitianSpectrumFromLatent du W0 b0 z =
      extendHalfSpectrum1D (realProjectSelfConjModes
        (truncateOrZeroPad (du / 2 + 1) (complexLinearLift W0 b0 z))) := by rfl
@[simp, grind =] theorem hermitianSpectrumFromLatent_apply {dz h : ℕ} (du : ℕ)
    (W0 : Matrix (Fin h) (Fin dz) ℂ) (b0 : Fin h → ℂ) (z : EuclideanSpace ℝ (Fin dz)) (k : Fin du) :
    hermitianSpectrumFromLatent du W0 b0 z k =
      extendHalfSpectrum1D (realProjectSelfConjModes
        (truncateOrZeroPad (du / 2 + 1) (complexLinearLift W0 b0 z))) k := by rfl

/-- `hermitianSpectrumFromLatent du W0 b0 z` is unconditionally conjugate-symmetric. -/
theorem isConjugateSymmetric_hermitianSpectrumFromLatent {dz h : ℕ} (du : ℕ)
    (W0 : Matrix (Fin h) (Fin dz) ℂ) (b0 : Fin h → ℂ) (z : EuclideanSpace ℝ (Fin dz)) :
    IsConjugateSymmetric (hermitianSpectrumFromLatent du W0 b0 z) :=
  isConjugateSymmetric_extendHalfSpectrum1D (by simp) fun heven ↦ by simp [Nat.even_iff.mp heven]

/-- The spatial inverse DFT of `hermitianSpectrumFromLatent du W0 b0 z` is strictly real-valued. -/
theorem im_spatialIDFT_hermitianSpectrumFromLatent {dz h : ℕ} (du : ℕ)
    (W0 : Matrix (Fin h) (Fin dz) ℂ) (b0 : Fin h → ℂ) (z : EuclideanSpace ℝ (Fin dz))
    (x : Fin du) : (spatialIDFT (hermitianSpectrumFromLatent du W0 b0 z) x).im = 0 :=
  im_spatialIDFT_eq_zero_of_isConjugateSymmetric
    (isConjugateSymmetric_hermitianSpectrumFromLatent du W0 b0 z) x

/-- Initial single-channel spatial representation `v₀ ∈ ℝ^{1 × du}` (`n₀ = 1`, line 392). -/
noncomputable def latentToInitialChannel {dz h : ℕ} (du : ℕ) (W0 : Matrix (Fin h) (Fin dz) ℂ)
    (b0 : Fin h → ℂ) (z : EuclideanSpace ℝ (Fin dz)) : Fin 1 → Fin du → ℝ :=
  fun _ x ↦ (spatialIDFT (hermitianSpectrumFromLatent du W0 b0 z) x).re
theorem latentToInitialChannel_def {dz h : ℕ} (du : ℕ) (W0 : Matrix (Fin h) (Fin dz) ℂ)
    (b0 : Fin h → ℂ) (z : EuclideanSpace ℝ (Fin dz)) : latentToInitialChannel du W0 b0 z =
      fun _ x ↦ (spatialIDFT (hermitianSpectrumFromLatent du W0 b0 z) x).re := by rfl
@[simp, grind =] theorem latentToInitialChannel_apply {dz h : ℕ} (du : ℕ)
    (W0 : Matrix (Fin h) (Fin dz) ℂ) (b0 : Fin h → ℂ) (z : EuclideanSpace ℝ (Fin dz))
    (c : Fin 1) (x : Fin du) : latentToInitialChannel du W0 b0 z c x =
      (spatialIDFT (hermitianSpectrumFromLatent du W0 b0 z) x).re := by rfl

/-- Complex-lifting `latentToInitialChannel` recovers `spatialIDFT` identically. -/
theorem ofReal_latentToInitialChannel {dz h : ℕ} (du : ℕ) (W0 : Matrix (Fin h) (Fin dz) ℂ)
    (b0 : Fin h → ℂ) (z : EuclideanSpace ℝ (Fin dz)) (c : Fin 1) (x : Fin du) :
    (latentToInitialChannel du W0 b0 z c x : ℂ) =
      spatialIDFT (hermitianSpectrumFromLatent du W0 b0 z) x :=
  Complex.ext (Complex.ofReal_re _)
    ((Complex.ofReal_im _).trans (im_spatialIDFT_hermitianSpectrumFromLatent du W0 b0 z x).symm)

/-- Parameters of the channelwise two-layer fully-connected readout (`ROAD-EnKF.tex`, line 392). -/
@[ext] structure ChannelReadoutParams (nL hidden : ℕ) where
  /-- First-layer weight matrix `W₁ ∈ ℝ^{hidden × nL}`. -/
  weight1 : Matrix (Fin hidden) (Fin nL) ℝ
  /-- First-layer hidden bias `b₁ ∈ ℝ^{hidden}`. -/
  bias1 : Fin hidden → ℝ
  /-- Second-layer output weight vector `w₂ ∈ ℝ^{hidden}`. -/
  weight2 : Fin hidden → ℝ
  /-- Second-layer scalar output bias `b₂ ∈ ℝ`. -/
  bias2 : ℝ

/-- Channelwise two-layer fully-connected readout to `EuclideanSpace ℝ (Fin du)`. -/
noncomputable def channelTwoLayerMLP {nL hidden du : ℕ} (act : ℝ → ℝ)
    (params : ChannelReadoutParams nL hidden) (v : Fin nL → Fin du → ℝ) :
    EuclideanSpace ℝ (Fin du) :=
  WithLp.toLp 2 fun x ↦ (∑ r : Fin hidden,
    params.weight2 r * act ((params.weight1.mulVec (fun c ↦ v c x)) r + params.bias1 r)) +
    params.bias2
theorem channelTwoLayerMLP_def {nL hidden du : ℕ} (act : ℝ → ℝ)
    (params : ChannelReadoutParams nL hidden) (v : Fin nL → Fin du → ℝ) :
    channelTwoLayerMLP act params v = WithLp.toLp 2 fun x ↦ (∑ r : Fin hidden,
      params.weight2 r * act ((params.weight1.mulVec (fun c ↦ v c x)) r + params.bias1 r)) +
      params.bias2 := by rfl
@[simp, grind =] theorem channelTwoLayerMLP_apply {nL hidden du : ℕ} (act : ℝ → ℝ)
    (params : ChannelReadoutParams nL hidden) (v : Fin nL → Fin du → ℝ) (x : Fin du) :
    channelTwoLayerMLP act params v x = (∑ r : Fin hidden,
      params.weight2 r * act ((params.weight1.mulVec (fun c ↦ v c x)) r + params.bias1 r)) +
      params.bias2 := by rfl

/-- Parameter bundle `γ` of the Fourier Neural Decoder $\mathcal{D}_\gamma$ (`ROAD-EnKF.tex`,
Section 4.1, Figure 3a, Table 2) with `n₀ = 1` and layer channel widths `channels`. -/
@[ext] structure FourierNeuralDecoderParams (dz h du L : ℕ)
    (channels : Fin L → ℕ) (hidden : ℕ) where
  /-- Initial complex weight matrix `W₀ ∈ ℂ^{h × dz}` of `f₀(z) = W₀ z + b₀`. -/
  liftWeight : Matrix (Fin h) (Fin dz) ℂ
  /-- Initial complex bias vector `b₀ ∈ ℂ^h` of `f₀(z) = W₀ z + b₀`. -/
  liftBias : Fin h → ℂ
  /-- Parameters of the `L` sequential Fourier layers. -/
  layers : (l : Fin L) →
    FourierLayerParams (channelSchedule channels l.castSucc) (channelSchedule channels l.succ) du
  /-- Parameters of the channelwise two-layer fully-connected readout network. -/
  readout : ChannelReadoutParams (channelSchedule channels (Fin.last L)) hidden

/-- **Fourier Neural Decoder** $\mathcal{D}_\gamma : \mathbb{R}^{d_z} \to \mathbb{R}^{d_u}$
(`ROAD-EnKF.tex`, Section 4.1 & Figure 3a). -/
noncomputable def fourierNeuralDecoder {dz h du L : ℕ} {channels : Fin L → ℕ} {hidden : ℕ}
    (act : ℝ → ℝ) (params : FourierNeuralDecoderParams dz h du L channels hidden)
    (z : EuclideanSpace ℝ (Fin dz)) : EuclideanSpace ℝ (Fin du) :=
  channelTwoLayerMLP act params.readout
    (fourierLayerStack act params.layers
      (latentToInitialChannel du params.liftWeight params.liftBias z))
theorem fourierNeuralDecoder_def {dz h du L : ℕ} {channels : Fin L → ℕ} {hidden : ℕ}
    (act : ℝ → ℝ) (params : FourierNeuralDecoderParams dz h du L channels hidden)
    (z : EuclideanSpace ℝ (Fin dz)) : fourierNeuralDecoder act params z =
      channelTwoLayerMLP act params.readout (fourierLayerStack act params.layers
        (latentToInitialChannel du params.liftWeight params.liftBias z)) := by rfl

/-- Single-channel embedding `v₀(0, x) = u'(x)` of `u' : EuclideanSpace ℝ (Fin du)`. -/
def stateToInitialChannel {du : ℕ} (u : EuclideanSpace ℝ (Fin du)) : Fin 1 → Fin du → ℝ :=
  fun _ x ↦ u x
theorem stateToInitialChannel_def {du : ℕ} (u : EuclideanSpace ℝ (Fin du)) :
    stateToInitialChannel u = fun _ x ↦ u x := by rfl
@[simp, grind =] theorem stateToInitialChannel_apply {du : ℕ} (u : EuclideanSpace ℝ (Fin du))
    (c : Fin 1) (x : Fin du) : stateToInitialChannel u c x = u x := by rfl

/-- Parameter bundle `α` of the Appendix A Fourier state-dynamics surrogate
$F_\alpha / f_\alpha$. -/
@[ext] structure FourierDynamicsNetParams (du L : ℕ) (channels : Fin L → ℕ) (hidden : ℕ) where
  /-- Parameters of the `L` sequential Fourier layers. -/
  layers : (l : Fin L) →
    FourierLayerParams (channelSchedule channels l.castSucc) (channelSchedule channels l.succ) du
  /-- Parameters of the channelwise two-layer fully-connected readout network. -/
  readout : ChannelReadoutParams (channelSchedule channels (Fin.last L)) hidden

/-- **Appendix A Fourier State-Dynamics Surrogate** $F_\alpha / f_\alpha : \mathbb{R}^{d_u} \to
\mathbb{R}^{d_u}$ (`ROAD-EnKF.tex`, lines 875–879). -/
noncomputable def fourierDynamicsNet {du L : ℕ} {channels : Fin L → ℕ} {hidden : ℕ}
    (act : ℝ → ℝ) (params : FourierDynamicsNetParams du L channels hidden)
    (u : EuclideanSpace ℝ (Fin du)) : EuclideanSpace ℝ (Fin du) :=
  channelTwoLayerMLP act params.readout
    (fourierLayerStack act params.layers (stateToInitialChannel u))
theorem fourierDynamicsNet_def {du L : ℕ} {channels : Fin L → ℕ} {hidden : ℕ}
    (act : ℝ → ℝ) (params : FourierDynamicsNetParams du L channels hidden)
    (u : EuclideanSpace ℝ (Fin du)) : fourierDynamicsNet act params u =
      channelTwoLayerMLP act params.readout
        (fourierLayerStack act params.layers (stateToInitialChannel u)) := by rfl

/-- Post-`v₀` `FourierDynamicsNetParams` trunk extracted from `FourierNeuralDecoderParams`. -/
def FourierNeuralDecoderParams.toDynamicsNetParams {dz h du L : ℕ} {channels : Fin L → ℕ}
    {hidden : ℕ} (params : FourierNeuralDecoderParams dz h du L channels hidden) :
    FourierDynamicsNetParams du L channels hidden := ⟨params.layers, params.readout⟩

/-- Structural factorization of Section 4.1 & Appendix A (`ROAD-EnKF.tex`, line 878):
`fourierNeuralDecoder` equals `fourierDynamicsNet` applied to `v₀`. -/
theorem fourierNeuralDecoder_eq_fourierDynamicsNet {dz h du L : ℕ} {channels : Fin L → ℕ}
    {hidden : ℕ} (act : ℝ → ℝ) (params : FourierNeuralDecoderParams dz h du L channels hidden)
    (z : EuclideanSpace ℝ (Fin dz)) :
    fourierNeuralDecoder act params z =
      fourierDynamicsNet act params.toDynamicsNetParams
        (WithLp.toLp 2 (latentToInitialChannel du params.liftWeight params.liftBias z 0)) := by rfl

/-- Spatial circular shift on `EuclideanSpace ℝ (Fin du)`. -/
def euclideanCircularShift {du : ℕ} (s : ℕ) (u : EuclideanSpace ℝ (Fin du)) :
    EuclideanSpace ℝ (Fin du) := WithLp.toLp 2 (spatialCircularShift s (WithLp.ofLp u))
theorem euclideanCircularShift_def {du : ℕ} (s : ℕ) (u : EuclideanSpace ℝ (Fin du)) :
    euclideanCircularShift s u = WithLp.toLp 2 (spatialCircularShift s (WithLp.ofLp u)) := by rfl
@[simp, grind =] theorem euclideanCircularShift_apply {du : ℕ} (s : ℕ)
    (u : EuclideanSpace ℝ (Fin du)) (x : Fin du) :
    euclideanCircularShift s u x = u (circularShiftIndex s x) := by
  simp only [euclideanCircularShift_def, spatialCircularShift_apply]

/-- **Spatial circular-shift equivariance of `fourierDynamicsNet`**. -/
theorem fourierDynamicsNet_euclideanCircularShift {du L : ℕ} {channels : Fin L → ℕ} {hidden : ℕ}
    (act : ℝ → ℝ) (params : FourierDynamicsNetParams du L channels hidden)
    (s : ℕ) (u : EuclideanSpace ℝ (Fin du)) :
    fourierDynamicsNet act params (euclideanCircularShift s u) =
      euclideanCircularShift s (fourierDynamicsNet act params u) := by
  have hinit : stateToInitialChannel (euclideanCircularShift s u) =
      fun j ↦ spatialCircularShift s (stateToInitialChannel u j) := by
    ext c x; simp only [stateToInitialChannel_apply, euclideanCircularShift_apply,
      spatialCircularShift_apply]
  have hmlp := congrArg (channelTwoLayerMLP act params.readout)
    (fourierLayerStack_spatialCircularShift act params.layers s (stateToInitialChannel u))
  ext x
  calc (fourierDynamicsNet act params (euclideanCircularShift s u)).ofLp x
      = (channelTwoLayerMLP act params.readout
          (fourierLayerStack act params.layers
            (stateToInitialChannel (euclideanCircularShift s u)))).ofLp x := rfl
    _ = (channelTwoLayerMLP act params.readout fun i ↦
          spatialCircularShift s
            (fourierLayerStack act params.layers (stateToInitialChannel u) i)).ofLp x := by
        rw [hinit]; exact congrArg (fun w : EuclideanSpace ℝ (Fin du) ↦ w.ofLp x) hmlp
    _ = (euclideanCircularShift s (fourierDynamicsNet act params u)).ofLp x := by
        simp only [euclideanCircularShift_apply, fourierDynamicsNet_def, channelTwoLayerMLP_apply,
          spatialCircularShift_apply]

/-! ### Section 5: Continuity, Autodifferentiability (`Differentiable ℝ`), and Non-Vacuity -/

private lemma differentiable_euclid_coord {d : ℕ} (j : Fin d) :
    Differentiable ℝ (fun z : EuclideanSpace ℝ (Fin d) ↦ z j) :=
  ((differentiable_apply j).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).differentiable :)
private lemma differentiableAt_pi2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n : ℕ} {f : E → Fin m → Fin n → ℝ} {v : E} (hf : DifferentiableAt ℝ f v)
    (i : Fin m) (x : Fin n) : DifferentiableAt ℝ (fun w ↦ f w i x) v :=
  (differentiableAt_pi.mp ((differentiableAt_pi.mp hf) i)) x
private lemma differentiableAt_toLp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} {f : E → Fin d → ℝ} {θ₀ : E}
    (hf : ∀ x : Fin d, DifferentiableAt ℝ (fun θ ↦ f θ x) θ₀) :
    DifferentiableAt ℝ (fun θ ↦ (WithLp.toLp 2 (f θ) : EuclideanSpace ℝ (Fin d))) θ₀ :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.differentiableAt.comp θ₀
    (differentiableAt_pi.mpr hf)
private lemma continuous_toLp {α : Type*} [TopologicalSpace α] {d : ℕ}
    {f : α → Fin d → ℝ} (hf : ∀ x : Fin d, Continuous (fun a ↦ f a x)) :
    Continuous (fun a ↦ (WithLp.toLp 2 (f a) : EuclideanSpace ℝ (Fin d))) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.continuous.comp (continuous_pi hf)
private lemma continuous_sum_finset {α ι : Type*} [TopologicalSpace α] {s : Finset ι}
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma differentiableAt_specConvLayer_param {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {nout nin du : ℕ} {W : E → Fin nout → Fin nin → Fin du → ℂ}
    {v : E → Fin nin → Fin du → ℝ} {θ₀ : E}
    (hW : ∀ i j k, DifferentiableAt ℝ (fun θ ↦ W θ i j k) θ₀)
    (hv : DifferentiableAt ℝ v θ₀) :
    DifferentiableAt ℝ (fun θ ↦ specConvLayer (W θ) (v θ)) θ₀ := by
  have hre : Differentiable ℝ (Complex.reCLM : ℂ →L[ℝ] ℝ) :=
    (Complex.reCLM : ℂ →L[ℝ] ℝ).differentiable
  have hofReal : Differentiable ℝ (Complex.ofRealCLM : ℝ →L[ℝ] ℂ) :=
    (Complex.ofRealCLM : ℝ →L[ℝ] ℂ).differentiable
  refine differentiableAt_pi.mpr fun i ↦ differentiableAt_pi.mpr fun x ↦ ?_
  simp only [specConvLayer_apply, spatialIDFT_apply, specChannelMix_apply, channelDFT_apply,
    spatialDFT_apply, realToComplexChannels_apply]
  refine (hre _).comp θ₀ ((DifferentiableAt.fun_sum fun k _ ↦ ?_).const_mul _)
  refine (DifferentiableAt.fun_sum fun j _ ↦ ?_).mul_const _
  refine (hW i j k).mul (DifferentiableAt.fun_sum fun y _ ↦ ?_)
  exact ((hofReal _).comp θ₀ (differentiableAt_pi2 hv j y)).mul_const _

private lemma differentiable_specConvLayer {nout nin : ℕ} (du : ℕ)
    (W : Fin nout → Fin nin → Fin du → ℂ) : Differentiable ℝ (specConvLayer W) := fun _ ↦
  differentiableAt_specConvLayer_param (fun _ _ _ ↦ differentiableAt_const _) differentiableAt_id

private lemma differentiableAt_oneByOneConv_param {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {nout nin du : ℕ} {A : E → Matrix (Fin nout) (Fin nin) ℝ}
    {b : E → Fin nout → ℝ} {v : E → Fin nin → Fin du → ℝ} {θ₀ : E}
    (hA : ∀ i j, DifferentiableAt ℝ (fun θ ↦ A θ i j) θ₀)
    (hb : ∀ i, DifferentiableAt ℝ (fun θ ↦ b θ i) θ₀)
    (hv : DifferentiableAt ℝ v θ₀) :
    DifferentiableAt ℝ (fun θ ↦ oneByOneConv (du := du) (A θ) (b θ) (v θ)) θ₀ := by
  refine differentiableAt_pi.mpr fun i ↦ differentiableAt_pi.mpr fun x ↦ ?_
  simp only [oneByOneConv_apply, Matrix.mulVec, dotProduct]
  exact (DifferentiableAt.fun_sum fun j _ ↦
    (hA i j).mul (differentiableAt_pi2 hv j x)).add (hb i)

private lemma differentiable_oneByOneConv {nout nin : ℕ} (du : ℕ)
    (A : Matrix (Fin nout) (Fin nin) ℝ) (b : Fin nout → ℝ) :
    Differentiable ℝ (oneByOneConv (du := du) A b) := fun _ ↦
  differentiableAt_oneByOneConv_param (fun _ _ ↦ differentiableAt_const _)
    (fun _ ↦ differentiableAt_const _) differentiableAt_id

private lemma differentiableAt_channelLayerNorm_param {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {nc du : ℕ} {eps : E → ℝ} {scale shift : E → Fin nc → ℝ}
    {v : E → Fin nc → Fin du → ℝ} {θ₀ : E}
    (heps : DifferentiableAt ℝ eps θ₀) (heps_pos : 0 < eps θ₀)
    (hscale : ∀ i, DifferentiableAt ℝ (fun θ ↦ scale θ i) θ₀)
    (hshift : ∀ i, DifferentiableAt ℝ (fun θ ↦ shift θ i) θ₀)
    (hv : DifferentiableAt ℝ v θ₀) :
    DifferentiableAt ℝ
      (fun θ ↦ channelLayerNorm (du := du) (eps θ) (scale θ) (shift θ) (v θ)) θ₀ := by
  have hmean (x : Fin du) :
      DifferentiableAt ℝ (fun θ ↦ channelMean (v θ) x) θ₀ := by
    simp only [channelMean_apply]
    exact (DifferentiableAt.fun_sum fun j _ ↦ differentiableAt_pi2 hv j x).const_mul _
  have hvar (x : Fin du) :
      DifferentiableAt ℝ (fun θ ↦ channelVar (v θ) x) θ₀ := by
    simp only [channelVar_apply]
    exact (DifferentiableAt.fun_sum fun j _ ↦
      ((differentiableAt_pi2 hv j x).sub (hmean x)).pow 2).const_mul _
  refine differentiableAt_pi.mpr fun i ↦ differentiableAt_pi.mpr fun x ↦ ?_
  simp only [channelLayerNorm_apply, div_eq_mul_inv]
  have hpos : 0 < channelVar (v θ₀) x + eps θ₀ :=
    add_pos_of_nonneg_of_pos (channelVar_nonneg (v θ₀) x) heps_pos
  have hsqrt : DifferentiableAt ℝ (fun θ ↦ Real.sqrt (channelVar (v θ) x + eps θ)) θ₀ :=
    ((hvar x).add heps).sqrt hpos.ne'
  have hnum : DifferentiableAt ℝ (fun θ ↦ v θ i x - channelMean (v θ) x) θ₀ :=
    (differentiableAt_pi2 hv i x).sub (hmean x)
  exact (((hnum.mul (hsqrt.inv (Real.sqrt_ne_zero'.mpr hpos))).mul (hscale i)).add
    (hshift i)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun θ ↦ by
        simp only [Pi.add_apply, Pi.mul_apply, Pi.inv_apply]; ring)

/-- For positive variance floor `0 < eps`, `channelLayerNorm eps scale shift` is globally
`ℝ`-differentiable. -/
theorem differentiable_channelLayerNorm {nc : ℕ} (du : ℕ) {eps : ℝ} (heps : 0 < eps)
    (scale shift : Fin nc → ℝ) :
    Differentiable ℝ (channelLayerNorm (du := du) eps scale shift) := fun _ ↦
  differentiableAt_channelLayerNorm_param (differentiableAt_const eps) heps
    (fun _ ↦ differentiableAt_const _) (fun _ ↦ differentiableAt_const _) differentiableAt_id

private lemma differentiableAt_latentToInitialChannel_param {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {dz h : ℕ} (du : ℕ) {W0 : E → Matrix (Fin h) (Fin dz) ℂ}
    {b0 : E → Fin h → ℂ} {z : E → EuclideanSpace ℝ (Fin dz)} {θ₀ : E}
    (hW0 : ∀ m j, DifferentiableAt ℝ (fun θ ↦ W0 θ m j) θ₀)
    (hb0 : ∀ m, DifferentiableAt ℝ (fun θ ↦ b0 θ m) θ₀)
    (hz : DifferentiableAt ℝ z θ₀) :
    DifferentiableAt ℝ (fun θ ↦ latentToInitialChannel du (W0 θ) (b0 θ) (z θ)) θ₀ := by
  have hre : Differentiable ℝ (Complex.reCLM : ℂ →L[ℝ] ℝ) :=
    (Complex.reCLM : ℂ →L[ℝ] ℝ).differentiable
  have hofReal : Differentiable ℝ (Complex.ofRealCLM : ℝ →L[ℝ] ℂ) :=
    (Complex.ofRealCLM : ℝ →L[ℝ] ℂ).differentiable
  have hconj : Differentiable ℝ (Complex.conjCLE : ℂ ≃L[ℝ] ℂ) :=
    (Complex.conjCLE : ℂ ≃L[ℝ] ℂ).differentiable
  have hz_coord (j : Fin dz) : DifferentiableAt ℝ (fun θ ↦ z θ j) θ₀ :=
    (differentiable_euclid_coord j (z θ₀)).comp θ₀ hz
  have hlift (m : Fin h) :
      DifferentiableAt ℝ (fun θ ↦ complexLinearLift (W0 θ) (b0 θ) (z θ) m) θ₀ := by
    simp only [complexLinearLift_apply]
    exact (DifferentiableAt.fun_sum fun j _ ↦
      (hW0 m j).mul ((hofReal _).comp θ₀ (hz_coord j))).add (hb0 m)
  have htrunc (k : Fin (du / 2 + 1)) : DifferentiableAt ℝ
      (fun θ ↦ truncateOrZeroPad (du / 2 + 1) (complexLinearLift (W0 θ) (b0 θ) (z θ)) k) θ₀ := by
    simp only [truncateOrZeroPad_apply]; split_ifs with hk
    · exact hlift ⟨k.val, hk⟩
    · exact differentiableAt_const 0
  have hproj (k : Fin (du / 2 + 1)) : DifferentiableAt ℝ (fun θ ↦
      realProjectSelfConjModes
        (truncateOrZeroPad (du / 2 + 1) (complexLinearLift (W0 θ) (b0 θ) (z θ))) k) θ₀ := by
    simp only [realProjectSelfConjModes_apply]; split_ifs
    · exact (hofReal _).comp θ₀ ((hre _).comp θ₀ (htrunc k))
    · exact htrunc k
  have hspec (k : Fin du) :
      DifferentiableAt ℝ (fun θ ↦ hermitianSpectrumFromLatent du (W0 θ) (b0 θ) (z θ) k) θ₀ := by
    simp only [hermitianSpectrumFromLatent_apply, extendHalfSpectrum1D_apply]; split_ifs with hk
    · exact hproj ⟨k.val, Nat.lt_succ_of_le hk⟩
    · exact (hconj _).comp θ₀ (hproj ⟨du - k.val, by omega⟩)
  refine differentiableAt_pi.mpr fun _ ↦ differentiableAt_pi.mpr fun x ↦ ?_
  simp only [latentToInitialChannel_apply, spatialIDFT_apply]
  exact (hre _).comp θ₀
    ((DifferentiableAt.fun_sum fun k _ ↦ (hspec k).mul_const _).const_mul _)

/-- Pointwise parameter-differentiability predicate at `θ₀` for `FourierLayerParams`. -/
@[expose] def FourierLayerParamsDiffAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {nin nout du : ℕ} (params : E → FourierLayerParams nin nout du) (θ₀ : E) : Prop :=
  (∀ i j k, DifferentiableAt ℝ (fun θ ↦ (params θ).specWeight i j k) θ₀) ∧
  (∀ i j, DifferentiableAt ℝ (fun θ ↦ (params θ).convWeight i j) θ₀) ∧
  (∀ i, DifferentiableAt ℝ (fun θ ↦ (params θ).convBias i) θ₀) ∧
  (∀ i, DifferentiableAt ℝ (fun θ ↦ (params θ).normScale i) θ₀) ∧
  (∀ i, DifferentiableAt ℝ (fun θ ↦ (params θ).normShift i) θ₀) ∧
  DifferentiableAt ℝ (fun θ ↦ (params θ).normEps) θ₀

theorem fourierLayerParamsDiffAt_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {nin nout du : ℕ} (params : FourierLayerParams nin nout du) (θ₀ : E) :
    FourierLayerParamsDiffAt (fun _ : E ↦ params) θ₀ :=
  ⟨fun _ _ _ ↦ differentiableAt_const _, fun _ _ ↦ differentiableAt_const _,
   fun _ ↦ differentiableAt_const _, fun _ ↦ differentiableAt_const _,
   fun _ ↦ differentiableAt_const _, differentiableAt_const _⟩

/-- Pointwise parameter-differentiability predicate at `θ₀` for `ChannelReadoutParams`. -/
@[expose] def ChannelReadoutParamsDiffAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {nL hidden : ℕ} (params : E → ChannelReadoutParams nL hidden) (θ₀ : E) : Prop :=
  (∀ r c, DifferentiableAt ℝ (fun θ ↦ (params θ).weight1 r c) θ₀) ∧
  (∀ r, DifferentiableAt ℝ (fun θ ↦ (params θ).bias1 r) θ₀) ∧
  (∀ r, DifferentiableAt ℝ (fun θ ↦ (params θ).weight2 r) θ₀) ∧
  DifferentiableAt ℝ (fun θ ↦ (params θ).bias2) θ₀

theorem channelReadoutParamsDiffAt_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {nL hidden : ℕ} (params : ChannelReadoutParams nL hidden) (θ₀ : E) :
    ChannelReadoutParamsDiffAt (fun _ : E ↦ params) θ₀ :=
  ⟨fun _ _ ↦ differentiableAt_const _, fun _ ↦ differentiableAt_const _,
   fun _ ↦ differentiableAt_const _, differentiableAt_const _⟩

/-- Layerwise pre-activation differentiability condition at input `v` for `fourierLayerStack`. -/
@[expose] def FourierLayerStackDiffAt :
    {L : ℕ} → {channels : Fin (L + 1) → ℕ} → {du : ℕ} → (act : ℝ → ℝ) →
    ((l : Fin L) → FourierLayerParams (channels l.castSucc) (channels l.succ) du) →
    (Fin (channels 0) → Fin du → ℝ) → Prop
  | 0, _, _, _, _, _ => True
  | L + 1, channels, du, act, layers, v =>
      let p0 : FourierLayerParams (channels 0) (channels (0 : Fin (L + 1)).succ) du := layers 0
      (∀ i x, DifferentiableAt ℝ act (fourierLayerPreAct p0 v i x)) ∧
      FourierLayerStackDiffAt (L := L) (channels := fun l ↦ channels l.succ) act
        (fun l ↦ layers l.succ) (fourierLayer act p0 v)

/-- Layerwise non-vanishing pre-activation condition at input `v` for a `relu` Fourier stack. -/
@[expose] def FourierLayerStackPreActNonzero :
    {L : ℕ} → {channels : Fin (L + 1) → ℕ} → {du : ℕ} →
    ((l : Fin L) → FourierLayerParams (channels l.castSucc) (channels l.succ) du) →
    (Fin (channels 0) → Fin du → ℝ) → Prop
  | 0, _, _, _, _ => True
  | L + 1, channels, du, layers, v =>
      let p0 : FourierLayerParams (channels 0) (channels (0 : Fin (L + 1)).succ) du := layers 0
      (∀ i x, fourierLayerPreAct p0 v i x ≠ 0) ∧
      FourierLayerStackPreActNonzero (L := L) (channels := fun l ↦ channels l.succ)
        (fun l ↦ layers l.succ) (fourierLayer relu p0 v)

theorem fourierLayerStackDiffAt_of_differentiable :
    ∀ {L : ℕ} {channels : Fin (L + 1) → ℕ} {du : ℕ} {act : ℝ → ℝ},
      Differentiable ℝ act →
      ∀ (layers : (l : Fin L) → FourierLayerParams (channels l.castSucc) (channels l.succ) du)
        (v : Fin (channels 0) → Fin du → ℝ),
      FourierLayerStackDiffAt act layers v
  | 0, _, _, _, _, _, _ => trivial
  | L + 1, channels, _, _, hact, layers, _ =>
      ⟨fun _ _ ↦ hact _, fourierLayerStackDiffAt_of_differentiable (L := L)
        (channels := fun l ↦ channels l.succ) hact (fun l ↦ layers l.succ) _⟩

theorem fourierLayerStackDiffAt_relu_of_nonzero :
    ∀ {L : ℕ} {channels : Fin (L + 1) → ℕ} {du : ℕ}
      {layers : (l : Fin L) → FourierLayerParams (channels l.castSucc) (channels l.succ) du}
      {v : Fin (channels 0) → Fin du → ℝ},
      FourierLayerStackPreActNonzero layers v → FourierLayerStackDiffAt relu layers v
  | 0, _, _, _, _, _ => trivial
  | L + 1, channels, _, layers, _, h =>
      ⟨fun i x ↦ differentiableAt_relu_of_ne_zero (h.1 i x),
       fourierLayerStackDiffAt_relu_of_nonzero (L := L)
         (channels := fun l ↦ channels l.succ) (layers := fun l ↦ layers l.succ) h.2⟩

/-- Parameter- and input-dependent Fréchet differentiability of `fourierLayer` at `θ₀` without
requiring global `Differentiable ℝ act`. -/
theorem differentiableAt_fourierLayer_param {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {nin nout du : ℕ} {act : ℝ → ℝ} {params : E → FourierLayerParams nin nout du}
    {v : E → Fin nin → Fin du → ℝ} {θ₀ : E}
    (hparams : FourierLayerParamsDiffAt params θ₀)
    (heps : 0 < (params θ₀).normEps) (hv : DifferentiableAt ℝ v θ₀)
    (hact : ∀ i x, DifferentiableAt ℝ act (fourierLayerPreAct (params θ₀) (v θ₀) i x)) :
    DifferentiableAt ℝ (fun θ ↦ fourierLayer act (params θ) (v θ)) θ₀ := by
  have hpre : DifferentiableAt ℝ (fun θ ↦ fourierLayerPreAct (params θ) (v θ)) θ₀ :=
    differentiableAt_channelLayerNorm_param hparams.2.2.2.2.2 heps
      hparams.2.2.2.1 hparams.2.2.2.2.1
      ((differentiableAt_specConvLayer_param hparams.1 hv).add
        (differentiableAt_oneByOneConv_param hparams.2.1 hparams.2.2.1 hv))
  refine differentiableAt_pi.mpr fun i ↦ differentiableAt_pi.mpr fun x ↦ ?_
  exact (hact i x).comp θ₀ (differentiableAt_pi2 hpre i x)

/-- Pointwise `ℝ`-differentiability of `fourierLayer act params` at `v₀` under local
differentiability of `act` at the layer pre-activations. -/
theorem differentiableAt_fourierLayer {nin nout du : ℕ} {act : ℝ → ℝ}
    {params : FourierLayerParams nin nout du} {v₀ : Fin nin → Fin du → ℝ}
    (heps : 0 < params.normEps)
    (hact : ∀ i x, DifferentiableAt ℝ act (fourierLayerPreAct params v₀ i x)) :
    DifferentiableAt ℝ (fourierLayer act params) v₀ :=
  differentiableAt_fourierLayer_param (fourierLayerParamsDiffAt_const params v₀)
    heps differentiableAt_id hact

/-- Parameter- and input-dependent Fréchet differentiability of `fourierLayerStack` at `θ₀`. -/
theorem differentiableAt_fourierLayerStack_param :
    ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {L : ℕ} {channels : Fin (L + 1) → ℕ} {du : ℕ} {act : ℝ → ℝ}
      {layers : E → (l : Fin L) → FourierLayerParams (channels l.castSucc) (channels l.succ) du}
      {v : E → Fin (channels 0) → Fin du → ℝ} {θ₀ : E},
      (∀ l : Fin L, FourierLayerParamsDiffAt (fun θ ↦ layers θ l) θ₀) →
      (∀ l : Fin L, 0 < (layers θ₀ l).normEps) →
      DifferentiableAt ℝ v θ₀ →
      FourierLayerStackDiffAt act (layers θ₀) (v θ₀) →
      DifferentiableAt ℝ (fun θ ↦ fourierLayerStack act (layers θ) (v θ)) θ₀
  | _, _, _, 0, _, _, _, _, _, _, _, _, hv, _ => hv
  | _, _, _, L + 1, channels, _, _, layers, _, _, hlayers, heps, hv, hstack =>
      differentiableAt_fourierLayerStack_param (L := L) (channels := fun l ↦ channels l.succ)
        (layers := fun θ l ↦ layers θ l.succ)
        (fun l ↦ hlayers l.succ) (fun l ↦ heps l.succ)
        (differentiableAt_fourierLayer_param (hlayers 0) (heps 0) hv hstack.1)
        hstack.2

/-- Pointwise `ℝ`-differentiability of `fourierLayerStack act layers` at `v₀`. -/
theorem differentiableAt_fourierLayerStack {L : ℕ} {channels : Fin (L + 1) → ℕ} {du : ℕ}
    {act : ℝ → ℝ}
    {layers : (l : Fin L) → FourierLayerParams (channels l.castSucc) (channels l.succ) du}
    {v₀ : Fin (channels 0) → Fin du → ℝ}
    (heps : ∀ l : Fin L, 0 < (layers l).normEps)
    (hstack : FourierLayerStackDiffAt act layers v₀) :
    DifferentiableAt ℝ (fourierLayerStack act layers) v₀ :=
  differentiableAt_fourierLayerStack_param
    (fun l ↦ fourierLayerParamsDiffAt_const (layers l) v₀) heps differentiableAt_id hstack

private lemma differentiableAt_channelTwoLayerMLP_param {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {nL hidden du : ℕ} {act : ℝ → ℝ}
    {params : E → ChannelReadoutParams nL hidden} {v : E → Fin nL → Fin du → ℝ} {θ₀ : E}
    (hparams : ChannelReadoutParamsDiffAt params θ₀) (hv : DifferentiableAt ℝ v θ₀)
    (hact : ∀ x r, DifferentiableAt ℝ act
      (((params θ₀).weight1.mulVec (fun c ↦ v θ₀ c x)) r + (params θ₀).bias1 r)) :
    DifferentiableAt ℝ (fun θ ↦ channelTwoLayerMLP (du := du) act (params θ) (v θ)) θ₀ := by
  refine differentiableAt_toLp fun x ↦ ?_
  refine (DifferentiableAt.fun_sum fun r _ ↦ ?_).add hparams.2.2.2
  have hlin : DifferentiableAt ℝ (fun θ ↦
      ((params θ).weight1.mulVec (fun c ↦ v θ c x)) r + (params θ).bias1 r) θ₀ := by
    simp only [Matrix.mulVec, dotProduct]
    exact (DifferentiableAt.fun_sum fun c _ ↦
      (hparams.1 r c).mul (differentiableAt_pi2 hv c x)).add (hparams.2.1 r)
  exact (hparams.2.2.1 r).mul ((hact x r).comp θ₀ hlin)

/-- Smoothness of `fourierLayer` when `Differentiable ℝ act` and `0 < params.normEps`. -/
theorem differentiable_fourierLayer {nin nout du : ℕ} {act : ℝ → ℝ} (hact : Differentiable ℝ act)
    {params : FourierLayerParams nin nout du} (heps : 0 < params.normEps) :
    Differentiable ℝ (fourierLayer act params) := fun _ ↦
  differentiableAt_fourierLayer heps fun _ _ ↦ hact _

private lemma continuous_fourierLayer {nin nout du : ℕ} {act : ℝ → ℝ} (hact : Continuous act)
    {params : FourierLayerParams nin nout du} (heps : 0 < params.normEps) :
    Continuous (fourierLayer act params) := by
  have hinner : Continuous (fun v ↦
      channelLayerNorm params.normEps params.normScale params.normShift
        (specConvLayer params.specWeight v + oneByOneConv params.convWeight params.convBias v)) :=
    ((differentiable_channelLayerNorm du heps params.normScale params.normShift).comp
      ((differentiable_specConvLayer du params.specWeight).add
        (differentiable_oneByOneConv du params.convWeight params.convBias))).continuous
  exact continuous_pi fun i ↦ continuous_pi fun x ↦
    hact.comp ((continuous_apply x).comp ((continuous_apply i).comp hinner))

/-- Smoothness of `fourierLayerStack` when `Differentiable ℝ act` and `0 < (layers l).normEps`. -/
theorem differentiable_fourierLayerStack :
    ∀ {L : ℕ} {channels : Fin (L + 1) → ℕ} {du : ℕ} {act : ℝ → ℝ}, Differentiable ℝ act →
      ∀ {layers : (l : Fin L) → FourierLayerParams (channels l.castSucc) (channels l.succ) du},
      (∀ l : Fin L, 0 < (layers l).normEps) → Differentiable ℝ (fourierLayerStack act layers)
  | 0, _, _, _, _, _, _ => differentiable_id
  | _ + 1, _, _, _, hact, _, heps =>
      (differentiable_fourierLayerStack hact fun l ↦ heps l.succ).comp
        (differentiable_fourierLayer hact (heps 0))

private lemma continuous_fourierLayerStack :
    ∀ {L : ℕ} {channels : Fin (L + 1) → ℕ} {du : ℕ} {act : ℝ → ℝ}, Continuous act →
      ∀ {layers : (l : Fin L) → FourierLayerParams (channels l.castSucc) (channels l.succ) du},
      (∀ l : Fin L, 0 < (layers l).normEps) → Continuous (fourierLayerStack act layers)
  | 0, _, _, _, _, _, _ => continuous_id
  | _ + 1, _, _, _, hact, _, heps =>
      (continuous_fourierLayerStack hact fun l ↦ heps l.succ).comp
        (continuous_fourierLayer hact (heps 0))

private lemma differentiable_latentToInitialChannel {dz h : ℕ} (du : ℕ)
    (W0 : Matrix (Fin h) (Fin dz) ℂ) (b0 : Fin h → ℂ) :
    Differentiable ℝ (latentToInitialChannel du W0 b0) := fun _ ↦
  differentiableAt_latentToInitialChannel_param du
    (fun _ _ ↦ differentiableAt_const _) (fun _ ↦ differentiableAt_const _) differentiableAt_id

private lemma differentiable_channelTwoLayerMLP {nL hidden : ℕ} (du : ℕ) {act : ℝ → ℝ}
    (hact : Differentiable ℝ act) (params : ChannelReadoutParams nL hidden) :
    Differentiable ℝ (channelTwoLayerMLP (du := du) act params) := fun _ ↦
  differentiableAt_channelTwoLayerMLP_param
    (channelReadoutParamsDiffAt_const params _) differentiableAt_id fun _ _ ↦ hact _

private lemma continuous_channelTwoLayerMLP {nL hidden : ℕ} (du : ℕ) {act : ℝ → ℝ}
    (hact : Continuous act) (params : ChannelReadoutParams nL hidden) :
    Continuous (channelTwoLayerMLP (du := du) act params) := by
  refine continuous_toLp fun x ↦ (continuous_sum_finset fun r _ ↦ ?_).add continuous_const
  refine continuous_const.mul (hact.comp ?_)
  simp only [Matrix.mulVec, dotProduct]
  exact (continuous_sum_finset fun c _ ↦
    continuous_const.mul ((continuous_apply x).comp (continuous_apply c))).add continuous_const

/-- **Pointwise Parameter-and-Input Fréchet Differentiability of `fourierNeuralDecoder`**
at `θ₀` when `act` is differentiable at all pre-activations along the forward pass at `θ₀`. -/
theorem differentiableAt_fourierNeuralDecoder_param {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {dz h du L : ℕ} {channels : Fin L → ℕ} {hidden : ℕ} {act : ℝ → ℝ}
    {params : E → FourierNeuralDecoderParams dz h du L channels hidden}
    {z : E → EuclideanSpace ℝ (Fin dz)} {θ₀ : E}
    (hW0 : ∀ m j, DifferentiableAt ℝ (fun θ ↦ (params θ).liftWeight m j) θ₀)
    (hb0 : ∀ m, DifferentiableAt ℝ (fun θ ↦ (params θ).liftBias m) θ₀)
    (hlayers : ∀ l : Fin L, FourierLayerParamsDiffAt (fun θ ↦ (params θ).layers l) θ₀)
    (hreadout : ChannelReadoutParamsDiffAt (fun θ ↦ (params θ).readout) θ₀)
    (heps : ∀ l : Fin L, 0 < ((params θ₀).layers l).normEps)
    (hz : DifferentiableAt ℝ z θ₀)
    (hstack : FourierLayerStackDiffAt act (params θ₀).layers
      (latentToInitialChannel du (params θ₀).liftWeight (params θ₀).liftBias (z θ₀)))
    (hmlp : ∀ x r, DifferentiableAt ℝ act
      (((params θ₀).readout.weight1.mulVec (fun c ↦
        fourierLayerStack act (params θ₀).layers
          (latentToInitialChannel du (params θ₀).liftWeight (params θ₀).liftBias (z θ₀)) c x)) r +
        (params θ₀).readout.bias1 r)) :
    DifferentiableAt ℝ (fun θ ↦ fourierNeuralDecoder act (params θ) (z θ)) θ₀ :=
  differentiableAt_channelTwoLayerMLP_param hreadout
    (differentiableAt_fourierLayerStack_param hlayers heps
      (differentiableAt_latentToInitialChannel_param du hW0 hb0 hz) hstack)
    hmlp

/-- **Pointwise `ℝ`-differentiability of `fourierNeuralDecoder`** ($\mathcal{D}_\gamma$) at `z₀`
under local differentiability of `act` at the layer and readout pre-activations. -/
theorem differentiableAt_fourierNeuralDecoder {dz h du L : ℕ} {channels : Fin L → ℕ} {hidden : ℕ}
    {act : ℝ → ℝ} {params : FourierNeuralDecoderParams dz h du L channels hidden}
    {z₀ : EuclideanSpace ℝ (Fin dz)} (heps : ∀ l : Fin L, 0 < (params.layers l).normEps)
    (hstack : FourierLayerStackDiffAt act params.layers
      (latentToInitialChannel du params.liftWeight params.liftBias z₀))
    (hmlp : ∀ x r, DifferentiableAt ℝ act
      ((params.readout.weight1.mulVec (fun c ↦
        fourierLayerStack act params.layers
          (latentToInitialChannel du params.liftWeight params.liftBias z₀) c x)) r +
        params.readout.bias1 r)) :
    DifferentiableAt ℝ (fourierNeuralDecoder act params) z₀ :=
  differentiableAt_fourierNeuralDecoder_param
    (fun _ _ ↦ differentiableAt_const _) (fun _ ↦ differentiableAt_const _)
    (fun l ↦ fourierLayerParamsDiffAt_const (params.layers l) z₀)
    (channelReadoutParamsDiffAt_const params.readout z₀)
    heps differentiableAt_id hstack hmlp

/-- **Pointwise `ℝ`-differentiability of the Table 2 ReLU `fourierNeuralDecoder`** at any `z₀`
where all Fourier-layer and readout pre-activations are nonzero. -/
theorem differentiableAt_fourierNeuralDecoder_relu {dz h du L : ℕ} {channels : Fin L → ℕ}
    {hidden : ℕ} {params : FourierNeuralDecoderParams dz h du L channels hidden}
    {z₀ : EuclideanSpace ℝ (Fin dz)} (heps : ∀ l : Fin L, 0 < (params.layers l).normEps)
    (hstack : FourierLayerStackPreActNonzero params.layers
      (latentToInitialChannel du params.liftWeight params.liftBias z₀))
    (hmlp : ∀ x r,
      (params.readout.weight1.mulVec (fun c ↦
        fourierLayerStack relu params.layers
          (latentToInitialChannel du params.liftWeight params.liftBias z₀) c x)) r +
        params.readout.bias1 r ≠ 0) :
    DifferentiableAt ℝ (fourierNeuralDecoder relu params) z₀ :=
  differentiableAt_fourierNeuralDecoder heps
    (fourierLayerStackDiffAt_relu_of_nonzero hstack)
    fun x r ↦ differentiableAt_relu_of_ne_zero (hmlp x r)

/-- **Global `ℝ`-differentiability of `fourierNeuralDecoder`** ($\mathcal{D}_\gamma$). -/
theorem differentiable_fourierNeuralDecoder {dz h du L : ℕ} {channels : Fin L → ℕ} {hidden : ℕ}
    {act : ℝ → ℝ} (hact : Differentiable ℝ act)
    {params : FourierNeuralDecoderParams dz h du L channels hidden}
    (heps : ∀ l : Fin L, 0 < (params.layers l).normEps) :
    Differentiable ℝ (fourierNeuralDecoder act params) := fun _ ↦
  differentiableAt_fourierNeuralDecoder heps
    (fourierLayerStackDiffAt_of_differentiable hact _ _) fun _ _ ↦ hact _

/-- **Global continuity of `fourierNeuralDecoder`** ($\mathcal{D}_\gamma$). -/
theorem continuous_fourierNeuralDecoder {dz h du L : ℕ} {channels : Fin L → ℕ} {hidden : ℕ}
    {act : ℝ → ℝ} (hact : Continuous act)
    {params : FourierNeuralDecoderParams dz h du L channels hidden}
    (heps : ∀ l : Fin L, 0 < (params.layers l).normEps) :
    Continuous (fourierNeuralDecoder act params) :=
  (continuous_channelTwoLayerMLP du hact params.readout).comp
    ((continuous_fourierLayerStack hact heps).comp
      (differentiable_latentToInitialChannel du params.liftWeight params.liftBias).continuous)

/-- Global continuity of the Table 2 ReLU `fourierNeuralDecoder` (`act = relu`). -/
theorem continuous_fourierNeuralDecoder_relu {dz h du L : ℕ} {channels : Fin L → ℕ} {hidden : ℕ}
    {params : FourierNeuralDecoderParams dz h du L channels hidden}
    (heps : ∀ l : Fin L, 0 < (params.layers l).normEps) :
    Continuous (fourierNeuralDecoder relu params) :=
  continuous_fourierNeuralDecoder continuous_relu heps

/-- **Pointwise Parameter-and-Input Fréchet Differentiability of Appendix A `fourierDynamicsNet`**
at `θ₀` when `act` is differentiable at all pre-activations along the forward pass at `θ₀`. -/
theorem differentiableAt_fourierDynamicsNet_param {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {du L : ℕ} {channels : Fin L → ℕ} {hidden : ℕ} {act : ℝ → ℝ}
    {params : E → FourierDynamicsNetParams du L channels hidden}
    {u : E → EuclideanSpace ℝ (Fin du)} {θ₀ : E}
    (hlayers : ∀ l : Fin L, FourierLayerParamsDiffAt (fun θ ↦ (params θ).layers l) θ₀)
    (hreadout : ChannelReadoutParamsDiffAt (fun θ ↦ (params θ).readout) θ₀)
    (heps : ∀ l : Fin L, 0 < ((params θ₀).layers l).normEps)
    (hu : DifferentiableAt ℝ u θ₀)
    (hstack : FourierLayerStackDiffAt act (params θ₀).layers (stateToInitialChannel (u θ₀)))
    (hmlp : ∀ x r, DifferentiableAt ℝ act
      (((params θ₀).readout.weight1.mulVec (fun c ↦
        fourierLayerStack act (params θ₀).layers (stateToInitialChannel (u θ₀)) c x)) r +
        (params θ₀).readout.bias1 r)) :
    DifferentiableAt ℝ (fun θ ↦ fourierDynamicsNet act (params θ) (u θ)) θ₀ := by
  have hinit : DifferentiableAt ℝ (fun θ ↦ stateToInitialChannel (u θ)) θ₀ :=
    differentiableAt_pi.mpr fun _ ↦ differentiableAt_pi.mpr fun x ↦
      (differentiable_euclid_coord x (u θ₀)).comp θ₀ hu
  exact differentiableAt_channelTwoLayerMLP_param hreadout
    (differentiableAt_fourierLayerStack_param hlayers heps hinit hstack) hmlp

/-- **Pointwise `ℝ`-differentiability of Appendix A `fourierDynamicsNet`** ($F_\alpha / f_\alpha$)
at `u₀` under local differentiability of `act` at the layer and readout pre-activations. -/
theorem differentiableAt_fourierDynamicsNet {du L : ℕ} {channels : Fin L → ℕ} {hidden : ℕ}
    {act : ℝ → ℝ} {params : FourierDynamicsNetParams du L channels hidden}
    {u₀ : EuclideanSpace ℝ (Fin du)} (heps : ∀ l : Fin L, 0 < (params.layers l).normEps)
    (hstack : FourierLayerStackDiffAt act params.layers (stateToInitialChannel u₀))
    (hmlp : ∀ x r, DifferentiableAt ℝ act
      ((params.readout.weight1.mulVec (fun c ↦
        fourierLayerStack act params.layers (stateToInitialChannel u₀) c x)) r +
        params.readout.bias1 r)) :
    DifferentiableAt ℝ (fourierDynamicsNet act params) u₀ :=
  differentiableAt_fourierDynamicsNet_param
    (fun l ↦ fourierLayerParamsDiffAt_const (params.layers l) u₀)
    (channelReadoutParamsDiffAt_const params.readout u₀)
    heps differentiableAt_id hstack hmlp

/-- **Pointwise `ℝ`-differentiability of the ReLU Appendix A `fourierDynamicsNet`** at any `u₀`
where all Fourier-layer and readout pre-activations are nonzero. -/
theorem differentiableAt_fourierDynamicsNet_relu {du L : ℕ} {channels : Fin L → ℕ} {hidden : ℕ}
    {params : FourierDynamicsNetParams du L channels hidden}
    {u₀ : EuclideanSpace ℝ (Fin du)} (heps : ∀ l : Fin L, 0 < (params.layers l).normEps)
    (hstack : FourierLayerStackPreActNonzero params.layers (stateToInitialChannel u₀))
    (hmlp : ∀ x r,
      (params.readout.weight1.mulVec (fun c ↦
        fourierLayerStack relu params.layers (stateToInitialChannel u₀) c x)) r +
        params.readout.bias1 r ≠ 0) :
    DifferentiableAt ℝ (fourierDynamicsNet relu params) u₀ :=
  differentiableAt_fourierDynamicsNet heps
    (fourierLayerStackDiffAt_relu_of_nonzero hstack)
    fun x r ↦ differentiableAt_relu_of_ne_zero (hmlp x r)

/-- **Global `ℝ`-differentiability of Appendix A `fourierDynamicsNet`** ($F_\alpha / f_\alpha$). -/
theorem differentiable_fourierDynamicsNet {du L : ℕ} {channels : Fin L → ℕ} {hidden : ℕ}
    {act : ℝ → ℝ} (hact : Differentiable ℝ act)
    {params : FourierDynamicsNetParams du L channels hidden}
    (heps : ∀ l : Fin L, 0 < (params.layers l).normEps) :
    Differentiable ℝ (fourierDynamicsNet act params) := fun _ ↦
  differentiableAt_fourierDynamicsNet heps
    (fourierLayerStackDiffAt_of_differentiable hact _ _) fun _ _ ↦ hact _

/-- **Global continuity of Appendix A `fourierDynamicsNet`** ($F_\alpha / f_\alpha$). -/
theorem continuous_fourierDynamicsNet {du L : ℕ} {channels : Fin L → ℕ} {hidden : ℕ}
    {act : ℝ → ℝ} (hact : Continuous act)
    {params : FourierDynamicsNetParams du L channels hidden}
    (heps : ∀ l : Fin L, 0 < (params.layers l).normEps) :
    Continuous (fourierDynamicsNet act params) :=
  (continuous_channelTwoLayerMLP du hact params.readout).comp
    ((continuous_fourierLayerStack hact heps).comp
      (continuous_pi fun _ ↦ continuous_pi fun x ↦ (differentiable_euclid_coord x).continuous))

/-- Global continuity of the ReLU Appendix A `fourierDynamicsNet` (`act = relu`). -/
theorem continuous_fourierDynamicsNet_relu {du L : ℕ} {channels : Fin L → ℕ} {hidden : ℕ}
    {params : FourierDynamicsNetParams du L channels hidden}
    (heps : ∀ l : Fin L, 0 < (params.layers l).normEps) :
    Continuous (fourierDynamicsNet relu params) :=
  continuous_fourierDynamicsNet continuous_relu heps

/-- **Intended-domain joint non-vacuity witness**: multi-layer, multi-channel reduced-order decoder
parameters (`dz = 3`, `h = 6`, `du = 4`, `L = 2`, channel schedule `(1, 2, 2)`, hidden width `2`)
with conjugate-symmetric spectral weights, positive variance floors, global `ℝ`-differentiability,
`relu` continuity, and non-constancy on `EuclideanSpace ℝ (Fin 3)`. -/
theorem exists_nonconstant_differentiable_fourierNeuralDecoder :
    ∃ (params : FourierNeuralDecoderParams 3 6 4 2 (fun _ ↦ 2) 2)
      (z₁ z₂ : EuclideanSpace ℝ (Fin 3)),
      (∀ l : Fin 2, IsWeightConjugateSymmetric (params.layers l).specWeight) ∧
      (∀ l : Fin 2, 0 < (params.layers l).normEps) ∧
      Differentiable ℝ (fourierNeuralDecoder id params) ∧
      Continuous (fourierNeuralDecoder relu params) ∧
      fourierNeuralDecoder id params z₁ ≠ fourierNeuralDecoder id params z₂ := by
  let W0 : Matrix (Fin 6) (Fin 3) ℂ := Matrix.of fun m j ↦ if m.val = 0 ∧ j.val = 0 then 4 else 0
  let layer0 : FourierLayerParams 1 2 4 :=
    { specWeight := extendHalfSpectrum (fun i _ _ ↦ if i.val = 0 then 1 else 0), convWeight := 0,
      convBias := 0, normScale := fun i ↦ if i.val = 0 then 1 else 0, normShift := 0, normEps := 1 }
  let layer1 : FourierLayerParams 2 2 4 :=
    { specWeight := 0, convWeight := 1, convBias := 0,
      normScale := fun i ↦ if i.val = 0 then 1 else 0, normShift := 0, normEps := 1 }
  let layers : (l : Fin 2) → FourierLayerParams
      (channelSchedule (fun _ : Fin 2 ↦ 2) l.castSucc)
      (channelSchedule (fun _ : Fin 2 ↦ 2) l.succ) 4 :=
    Fin.cases layer0 (Fin.cases layer1 fun i ↦ Fin.elim0 i)
  let readout : ChannelReadoutParams 2 2 :=
    { weight1 := Matrix.of fun r c ↦ if r.val = 0 ∧ c.val = 0 then 1 else 0, bias1 := 0,
      weight2 := fun r ↦ if r.val = 0 then 1 else 0, bias2 := 0 }
  let params : FourierNeuralDecoderParams 3 6 4 2 (fun _ ↦ 2) 2 := ⟨W0, 0, layers, readout⟩
  have hsym : ∀ l : Fin 2, IsWeightConjugateSymmetric (params.layers l).specWeight := by
    intro l; fin_cases l
    · simp only [params, layers]
      exact isWeightConjugateSymmetric_extendHalfSpectrum
        (Whalf := fun i _ _ ↦ if i.val = 0 then (1 : ℂ) else 0)
        (fun i _ ↦ by split_ifs <;> simp) (fun _ i _ ↦ by split_ifs <;> simp)
    · change IsWeightConjugateSymmetric layer1.specWeight
      rw [isWeightConjugateSymmetric_def]; intro _ _ _; simp [layer1]
  have heps : ∀ l : Fin 2, 0 < (params.layers l).normEps := fun l ↦ by
    fin_cases l <;> exact zero_lt_one
  let z₁ : EuclideanSpace ℝ (Fin 3) := 0
  let z₂ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun j ↦ if j.val = 0 then 1 else 0
  refine ⟨params, z₁, z₂, hsym, heps, differentiable_fourierNeuralDecoder differentiable_id heps,
    continuous_fourierNeuralDecoder_relu heps, fun heq ↦ ?_⟩
  have hcoord := congrArg (fun u : EuclideanSpace ℝ (Fin 4) ↦ u 0) heq
  have hz1_lift : latentToInitialChannel 4 W0 0 z₁ = 0 := by
    ext c x
    have hcl : complexLinearLift W0 0 z₁ = 0 := by ext m; simp [complexLinearLift_apply, z₁]
    have hex : hermitianSpectrumFromLatent 4 W0 0 z₁ = 0 := by
      ext k; simp [hermitianSpectrumFromLatent_apply, extendHalfSpectrum1D_apply,
        realProjectSelfConjModes_apply, truncateOrZeroPad_apply, hcl]
    simp [latentToInitialChannel_apply, hex]
  have hz1_val : fourierNeuralDecoder id params z₁ 0 = 0 := by
    have hl0 : fourierLayer id layer0 0 = 0 := by
      ext i x; simp [fourierLayer_apply, channelLayerNorm_apply, channelMean_apply,
        oneByOneConv_apply, layer0]
    have hl1 : fourierLayer id layer1 0 = 0 := by
      ext i x; simp [fourierLayer_apply, channelLayerNorm_apply, channelMean_apply, layer1]
    change channelTwoLayerMLP id readout
      (fourierLayer id layer1 (fourierLayer id layer0 (latentToInitialChannel 4 W0 0 z₁))) 0 = 0
    rw [hz1_lift, hl0, hl1]; simp [channelTwoLayerMLP_apply, readout, Matrix.mulVec, dotProduct]
  have hz2_spec : hermitianSpectrumFromLatent 4 W0 0 z₂ =
      fun k : Fin 4 ↦ if k.val = 0 then (4 : ℂ) else 0 := by
    ext k; fin_cases k <;> simp [hermitianSpectrumFromLatent_apply, extendHalfSpectrum1D_apply,
      realProjectSelfConjModes_apply, truncateOrZeroPad_apply, W0, z₂]
  have hz2_init0 : latentToInitialChannel 4 W0 0 z₂ 0 0 = 1 := by
    rw [latentToInitialChannel_apply, hz2_spec, spatialIDFT_apply, Fin.sum_univ_four]; norm_num
  have hz2_l0_pos : 0 < fourierLayer id layer0 (latentToInitialChannel 4 W0 0 z₂) 0 0 := by
    have hmix_eq : specChannelMix layer0.specWeight
        (channelDFT (realToComplexChannels (latentToInitialChannel 4 W0 0 z₂))) =
        fun i : Fin 2 ↦ if i.val = 0 then
          spatialDFT (realToComplexChannels (latentToInitialChannel 4 W0 0 z₂) 0) else 0 := by
      ext i k; rw [specChannelMix_apply, Fin.sum_univ_one]
      fin_cases i <;> simp [layer0, extendHalfSpectrum_apply, extendHalfSpectrum1D_apply,
        channelDFT_apply]
    have hsc0 : specConvLayer layer0.specWeight (latentToInitialChannel 4 W0 0 z₂) 0 0 = 1 := by
      rw [specConvLayer_apply, hmix_eq]; simp only [Fin.val_zero, ↓reduceIte]
      rw [congrFun (spatialIDFT_spatialDFT (by decide : 0 < 4)
        (realToComplexChannels (latentToInitialChannel 4 W0 0 z₂) 0)) 0,
        realToComplexChannels_apply, Complex.ofReal_re, hz2_init0]
    have hsc1 : specConvLayer layer0.specWeight (latentToInitialChannel 4 W0 0 z₂) 1 0 = 0 := by
      rw [specConvLayer_apply, hmix_eq]; simp
    have hob : oneByOneConv layer0.convWeight layer0.convBias
        (latentToInitialChannel 4 W0 0 z₂) = 0 := by ext i x; simp [layer0, oneByOneConv_apply]
    have hmean0 : channelMean (specConvLayer layer0.specWeight
        (latentToInitialChannel 4 W0 0 z₂)) 0 = 1 / 2 := by
      rw [channelMean_apply, Fin.sum_univ_two, hsc0, hsc1]; norm_num
    rw [fourierLayer_apply, hob, add_zero, channelLayerNorm_apply]
    simp only [id_eq, layer0, Fin.val_zero, ↓reduceIte, Pi.zero_apply, one_mul, add_zero,
      hsc0, hmean0]
    exact div_pos (by norm_num)
      (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (channelVar_nonneg _ 0) zero_lt_one))
  have hz2_l0_1 : fourierLayer id layer0 (latentToInitialChannel 4 W0 0 z₂) 1 0 = 0 := by
    simp [fourierLayer_apply, channelLayerNorm_apply, layer0]
  have hz2_val_pos : 0 < fourierNeuralDecoder id params z₂ 0 := by
    set v1 := fourierLayer id layer0 (latentToInitialChannel 4 W0 0 z₂)
    have hv1_sum : specConvLayer layer1.specWeight v1 +
        oneByOneConv layer1.convWeight layer1.convBias v1 = v1 := by
      have hsc_z : specConvLayer layer1.specWeight v1 = 0 := by
        ext i x; simp [specConvLayer_apply, specChannelMix_apply, layer1]
      rw [hsc_z, zero_add]; exact oneByOneConv_one_zero v1
    have hl1_pos : 0 < fourierLayer id layer1 v1 0 0 := by
      have hmean1 : channelMean v1 0 = v1 0 0 / 2 := by
        rw [channelMean_apply, Fin.sum_univ_two, hz2_l0_1]; ring
      rw [fourierLayer_apply, hv1_sum, channelLayerNorm_apply]
      simp only [id_eq, layer1, Fin.val_zero, ↓reduceIte, Pi.zero_apply, one_mul, add_zero, hmean1]
      exact div_pos (by linarith [hz2_l0_pos])
        (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (channelVar_nonneg _ 0) zero_lt_one))
    set v2 := fourierLayer id layer1 v1
    have hv2 : 0 < v2 0 0 := hl1_pos
    change 0 < channelTwoLayerMLP id readout v2 0
    clear_value v2
    rw [channelTwoLayerMLP_apply, Fin.sum_univ_two]
    simpa [readout, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hv2
  linarith [hcoord, hz1_val, hz2_val_pos]

/-- **Intended-domain Table 2 ReLU differentiability witness**: multi-layer, multi-channel
`fourierNeuralDecoder relu params` (`dz = 3`, `h = 6`, `du = 4`, `L = 2`) with
conjugate-symmetric spectral weights and positive variance floors that is globally continuous,
Fréchet differentiable (`DifferentiableAt ℝ`) at `z₁` and `z₂`, and non-constant. -/
theorem exists_nonconstant_differentiableAt_fourierNeuralDecoder_relu :
    ∃ (params : FourierNeuralDecoderParams 3 6 4 2 (fun _ ↦ 2) 2)
      (z₁ z₂ : EuclideanSpace ℝ (Fin 3)),
      (∀ l : Fin 2, IsWeightConjugateSymmetric (params.layers l).specWeight) ∧
      (∀ l : Fin 2, 0 < (params.layers l).normEps) ∧
      Continuous (fourierNeuralDecoder relu params) ∧
      DifferentiableAt ℝ (fourierNeuralDecoder relu params) z₁ ∧
      DifferentiableAt ℝ (fourierNeuralDecoder relu params) z₂ ∧
      fourierNeuralDecoder relu params z₁ ≠ fourierNeuralDecoder relu params z₂ := by
  let W0 : Matrix (Fin 6) (Fin 3) ℂ := Matrix.of fun m j ↦ if m.val = 0 ∧ j.val = 0 then 4 else 0
  let layer0 : FourierLayerParams 1 2 4 :=
    { specWeight := extendHalfSpectrum (fun i _ _ ↦ if i.val = 0 then 1 else 0), convWeight := 0,
      convBias := 0, normScale := fun i ↦ if i.val = 0 then 1 else 0, normShift := fun _ ↦ 1,
      normEps := 1 }
  let layer1 : FourierLayerParams 2 2 4 :=
    { specWeight := 0, convWeight := 1, convBias := 0,
      normScale := fun i ↦ if i.val = 0 then 1 else 0, normShift := fun _ ↦ 1, normEps := 1 }
  let layers : (l : Fin 2) → FourierLayerParams
      (channelSchedule (fun _ : Fin 2 ↦ 2) l.castSucc)
      (channelSchedule (fun _ : Fin 2 ↦ 2) l.succ) 4 :=
    Fin.cases layer0 (Fin.cases layer1 fun i ↦ Fin.elim0 i)
  let readout : ChannelReadoutParams 2 2 :=
    { weight1 := Matrix.of fun r c ↦ if r.val = 0 ∧ c.val = 0 then 1 else 0,
      bias1 := fun r ↦ if r.val = 0 then 0 else 1,
      weight2 := fun r ↦ if r.val = 0 then 1 else 0, bias2 := 0 }
  let params : FourierNeuralDecoderParams 3 6 4 2 (fun _ ↦ 2) 2 := ⟨W0, 0, layers, readout⟩
  have hsym : ∀ l : Fin 2, IsWeightConjugateSymmetric (params.layers l).specWeight := by
    intro l; fin_cases l
    · simp only [params, layers]
      exact isWeightConjugateSymmetric_extendHalfSpectrum
        (Whalf := fun i _ _ ↦ if i.val = 0 then (1 : ℂ) else 0)
        (fun i _ ↦ by split_ifs <;> simp) (fun _ i _ ↦ by split_ifs <;> simp)
    · change IsWeightConjugateSymmetric layer1.specWeight
      rw [isWeightConjugateSymmetric_def]; intro _ _ _; simp [layer1]
  have heps : ∀ l : Fin 2, 0 < (params.layers l).normEps := fun l ↦ by
    fin_cases l <;> exact zero_lt_one
  let z₁ : EuclideanSpace ℝ (Fin 3) := 0
  let z₂ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun j ↦ if j.val = 0 then 1 else 0
  have hz1_lift : latentToInitialChannel 4 W0 0 z₁ = 0 := by
    ext c x
    have hcl : complexLinearLift W0 0 z₁ = 0 := by ext m; simp [complexLinearLift_apply, z₁]
    have hex : hermitianSpectrumFromLatent 4 W0 0 z₁ = 0 := by
      ext k; simp [hermitianSpectrumFromLatent_apply, extendHalfSpectrum1D_apply,
        realProjectSelfConjModes_apply, truncateOrZeroPad_apply, hcl]
    simp [latentToInitialChannel_apply, hex]
  have hz1_l0_pre (i : Fin 2) (x : Fin 4) : fourierLayerPreAct layer0 0 i x = 1 := by
    simp [fourierLayerPreAct_apply, channelLayerNorm_apply, channelMean_apply,
      oneByOneConv_apply, layer0]
  have hz1_l0 : fourierLayer relu layer0 0 = fun _ _ ↦ 1 := by
    ext i x
    rw [fourierLayer_apply, ← fourierLayerPreAct_apply, hz1_l0_pre i x, relu_of_nonneg zero_le_one]
  have hz1_l1_pre (i : Fin 2) (x : Fin 4) :
      fourierLayerPreAct layer1 (fun _ _ ↦ 1) i x = 1 := by
    have hsc : specConvLayer layer1.specWeight (fun (_ : Fin 2) (_ : Fin 4) ↦ (1 : ℝ)) = 0 := by
      ext a b; simp [specConvLayer_apply, specChannelMix_apply, layer1]
    have hob : oneByOneConv layer1.convWeight layer1.convBias
        (fun (_ : Fin 2) (_ : Fin 4) ↦ (1 : ℝ)) = fun _ _ ↦ 1 := by
      ext a b; simp [oneByOneConv_apply, layer1]
    simp [fourierLayerPreAct_apply, hsc, hob, channelLayerNorm_apply, layer1]
  have hz1_l1 : fourierLayer relu layer1 (fun _ _ ↦ 1) = fun _ _ ↦ 1 := by
    ext i x
    rw [fourierLayer_apply, ← fourierLayerPreAct_apply, hz1_l1_pre i x, relu_of_nonneg zero_le_one]
  have hz1_diff : DifferentiableAt ℝ (fourierNeuralDecoder relu params) z₁ := by
    refine differentiableAt_fourierNeuralDecoder_relu heps ?_ fun x r ↦ ?_
    · refine ⟨fun i x ↦ ?_, fun i x ↦ ?_, trivial⟩
      · change fourierLayerPreAct layer0 (latentToInitialChannel 4 W0 0 z₁) i x ≠ 0
        rw [hz1_lift, hz1_l0_pre i x]; exact one_ne_zero
      · change fourierLayerPreAct layer1
          (fourierLayer relu layer0 (latentToInitialChannel 4 W0 0 z₁)) i x ≠ 0
        rw [hz1_lift, hz1_l0, hz1_l1_pre i x]; exact one_ne_zero
    · change (readout.weight1.mulVec (fun c ↦
        fourierLayer relu layer1 (fourierLayer relu layer0 (latentToInitialChannel 4 W0 0 z₁)) c x))
        r + readout.bias1 r ≠ 0
      rw [hz1_lift, hz1_l0, hz1_l1]
      fin_cases r <;>
        · simp only [readout, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
            Fin.isValue, Fin.val_zero, Fin.val_one]
          norm_num
  have hz1_val : fourierNeuralDecoder relu params z₁ 0 = 1 := by
    change channelTwoLayerMLP relu readout
      (fourierLayer relu layer1 (fourierLayer relu layer0 (latentToInitialChannel 4 W0 0 z₁))) 0 = 1
    rw [hz1_lift, hz1_l0, hz1_l1]
    simp only [channelTwoLayerMLP_apply, readout, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Fin.isValue, Fin.val_zero, Fin.val_one, relu_def]
    norm_num
  have hz2_spec : hermitianSpectrumFromLatent 4 W0 0 z₂ =
      fun k : Fin 4 ↦ if k.val = 0 then (4 : ℂ) else 0 := by
    ext k; fin_cases k <;> simp [hermitianSpectrumFromLatent_apply, extendHalfSpectrum1D_apply,
      realProjectSelfConjModes_apply, truncateOrZeroPad_apply, W0, z₂]
  have hz2_init (x : Fin 4) : latentToInitialChannel 4 W0 0 z₂ 0 x = 1 := by
    rw [latentToInitialChannel_apply, hz2_spec, spatialIDFT_apply, Fin.sum_univ_four]
    fin_cases x <;> norm_num
  have hz2_l0_pre_gt (x : Fin 4) :
      1 < fourierLayerPreAct layer0 (latentToInitialChannel 4 W0 0 z₂) 0 x := by
    have hmix_eq : specChannelMix layer0.specWeight
        (channelDFT (realToComplexChannels (latentToInitialChannel 4 W0 0 z₂))) =
        fun i : Fin 2 ↦ if i.val = 0 then
          spatialDFT (realToComplexChannels (latentToInitialChannel 4 W0 0 z₂) 0) else 0 := by
      ext i k; rw [specChannelMix_apply, Fin.sum_univ_one]
      fin_cases i <;> simp [layer0, extendHalfSpectrum_apply, extendHalfSpectrum1D_apply,
        channelDFT_apply]
    have hsc0 : specConvLayer layer0.specWeight (latentToInitialChannel 4 W0 0 z₂) 0 x = 1 := by
      rw [specConvLayer_apply, hmix_eq]; simp only [Fin.val_zero, ↓reduceIte]
      rw [congrFun (spatialIDFT_spatialDFT (by decide : 0 < 4)
        (realToComplexChannels (latentToInitialChannel 4 W0 0 z₂) 0)) x,
        realToComplexChannels_apply, Complex.ofReal_re, hz2_init x]
    have hsc1 : specConvLayer layer0.specWeight (latentToInitialChannel 4 W0 0 z₂) 1 x = 0 := by
      rw [specConvLayer_apply, hmix_eq]; simp
    have hob : oneByOneConv layer0.convWeight layer0.convBias
        (latentToInitialChannel 4 W0 0 z₂) = 0 := by ext i y; simp [layer0, oneByOneConv_apply]
    have hmean0 : channelMean (specConvLayer layer0.specWeight
        (latentToInitialChannel 4 W0 0 z₂)) x = 1 / 2 := by
      rw [channelMean_apply, Fin.sum_univ_two, hsc0, hsc1]; norm_num
    rw [fourierLayerPreAct_apply, hob, add_zero, channelLayerNorm_apply]
    simp only [layer0, Fin.val_zero, ↓reduceIte, one_mul, hsc0, hmean0]
    have hpos : 0 < (1 - 1 / 2 : ℝ) / Real.sqrt
        (channelVar (specConvLayer layer0.specWeight (latentToInitialChannel 4 W0 0 z₂)) x + 1) :=
      div_pos (by norm_num)
        (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (channelVar_nonneg _ x) zero_lt_one))
    linarith
  have hz2_l0_pre_1 (x : Fin 4) :
      fourierLayerPreAct layer0 (latentToInitialChannel 4 W0 0 z₂) 1 x = 1 := by
    simp [fourierLayerPreAct_apply, channelLayerNorm_apply, layer0]
  have hz2_l0_gt (x : Fin 4) :
      1 < fourierLayer relu layer0 (latentToInitialChannel 4 W0 0 z₂) 0 x := by
    have hp := hz2_l0_pre_gt x
    rw [fourierLayer_apply, ← fourierLayerPreAct_apply, relu_of_nonneg (by linarith)]
    exact hp
  have hz2_l0_1 (x : Fin 4) :
      fourierLayer relu layer0 (latentToInitialChannel 4 W0 0 z₂) 1 x = 1 := by
    rw [fourierLayer_apply, ← fourierLayerPreAct_apply, hz2_l0_pre_1 x, relu_of_nonneg zero_le_one]
  set v1 := fourierLayer relu layer0 (latentToInitialChannel 4 W0 0 z₂)
  have hz2_l1_pre_gt (x : Fin 4) : 1 < fourierLayerPreAct layer1 v1 0 x := by
    have hv1_sum : specConvLayer layer1.specWeight v1 +
        oneByOneConv layer1.convWeight layer1.convBias v1 = v1 := by
      have hsc_z : specConvLayer layer1.specWeight v1 = 0 := by
        ext i y; simp [specConvLayer_apply, specChannelMix_apply, layer1]
      rw [hsc_z, zero_add]; exact oneByOneConv_one_zero v1
    have hmean1 : channelMean v1 x = (v1 0 x + 1) / 2 := by
      rw [channelMean_apply, Fin.sum_univ_two, hz2_l0_1 x]; ring
    rw [fourierLayerPreAct_apply, hv1_sum, channelLayerNorm_apply]
    simp only [layer1, Fin.val_zero, ↓reduceIte, one_mul, hmean1]
    have hnum : 0 < v1 0 x - (v1 0 x + 1) / 2 := by linarith [hz2_l0_gt x]
    have hdiv : 0 < (v1 0 x - (v1 0 x + 1) / 2) / Real.sqrt (channelVar v1 x + 1) :=
      div_pos hnum
        (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (channelVar_nonneg v1 x) zero_lt_one))
    linarith
  have hz2_l1_pre_1 (x : Fin 4) : fourierLayerPreAct layer1 v1 1 x = 1 := by
    simp [fourierLayerPreAct_apply, channelLayerNorm_apply, layer1]
  have hz2_diff : DifferentiableAt ℝ (fourierNeuralDecoder relu params) z₂ := by
    refine differentiableAt_fourierNeuralDecoder_relu heps ?_ fun x r ↦ ?_
    · refine ⟨fun i x ↦ ?_, fun i x ↦ ?_, trivial⟩
      · have hne : ∀ j : Fin 2,
            fourierLayerPreAct layer0 (latentToInitialChannel 4 W0 0 z₂) j x ≠ 0 := by
          intro j; rcases j with ⟨_ | _ | _, hj⟩
          · exact ne_of_gt (lt_trans zero_lt_one (hz2_l0_pre_gt x))
          · exact ne_of_eq_of_ne (hz2_l0_pre_1 x) one_ne_zero
          · omega
        exact hne ⟨i.val, i.isLt⟩
      · have hne : ∀ j : Fin 2, fourierLayerPreAct layer1 v1 j x ≠ 0 := by
          intro j; rcases j with ⟨_ | _ | _, hj⟩
          · exact ne_of_gt (lt_trans zero_lt_one (hz2_l1_pre_gt x))
          · exact ne_of_eq_of_ne (hz2_l1_pre_1 x) one_ne_zero
          · omega
        exact hne ⟨i.val, i.isLt⟩
    · change (readout.weight1.mulVec (fun c ↦ fourierLayer relu layer1 v1 c x)) r +
        readout.bias1 r ≠ 0
      fin_cases r
      · have hp0 : 1 < fourierLayer relu layer1 v1 0 x := by
          have hp := hz2_l1_pre_gt x
          rw [fourierLayer_apply, ← fourierLayerPreAct_apply, relu_of_nonneg (by linarith)]
          exact hp
        simp only [readout, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
          Fin.isValue, Fin.val_zero, ↓reduceIte, and_self, one_mul, Fin.val_one, Nat.one_ne_zero,
          and_false, zero_mul, add_zero]
        linarith
      · simp only [readout, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
          Nat.one_ne_zero, false_and, ↓reduceIte, zero_mul, add_zero, zero_add]
        exact one_ne_zero
  have hz2_val_gt : 1 < fourierNeuralDecoder relu params z₂ 0 := by
    set v2 := fourierLayer relu layer1 v1
    have hv2_gt : 1 < v2 0 0 := by
      have hp := hz2_l1_pre_gt 0
      dsimp only [v2]
      rw [fourierLayer_apply, ← fourierLayerPreAct_apply, relu_of_nonneg (by linarith)]
      exact hp
    change 1 < channelTwoLayerMLP relu readout v2 0
    clear_value v2
    rw [channelTwoLayerMLP_apply, Fin.sum_univ_two]
    simp only [readout, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Fin.isValue, Fin.val_zero, ↓reduceIte, and_self, one_mul, Fin.val_one, Nat.one_ne_zero,
      and_false, zero_mul, add_zero]
    rw [relu_of_nonneg (by linarith)]
    linarith
  refine ⟨params, z₁, z₂, hsym, heps, continuous_fourierNeuralDecoder_relu heps,
    hz1_diff, hz2_diff, fun heq ↦ ?_⟩
  have hcoord := congrArg (fun u : EuclideanSpace ℝ (Fin 4) ↦ u 0) heq
  linarith [hcoord, hz1_val, hz2_val_gt]

end Papers.arxiv_2301_11961
