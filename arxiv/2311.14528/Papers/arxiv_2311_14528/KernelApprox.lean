module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Colombo, Gianluca Crippa, Elio
   Marconi, Laura V. Spinolo, "An overview on the local limit of non-local conservation laws,
   and a new proof of a compactness estimate", arXiv:2311.14528,
   https://arxiv.org/abs/2311.14528. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convolution.HolderMollifier
public import Papers.arxiv_2311_14528.BVLimits
public import Papers.arxiv_2311_14528.KernelBounds
public import Papers.arxiv_2311_14528.NonlocalConvTV

import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Convolution.Basic
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Regularization of Admissible Kernels and Initial Data (`\S\ref{ss:app}`)

This module constructs the smooth one-sided kernel approximations `ηApprox η n` and the
right-clamped smooth initial-datum approximations `u₀Approx u₀ uPlus n` from `\S\ref{ss:app}` of
`arXiv:2311.14528v1`, and proves:

* `tendsto_integral_abs_convolution_sub`: general `L¹` approximate-identity convergence for
  nonnegative `L¹` kernels of integral `1` with shrinking support.
* `ηApprox`, `isAdmissibleKernel_ηApprox`, `isConvexKernel_ηApprox`, `isRegularKernel_ηApprox`,
  `kernelBound_ηApprox_le`, `tendsto_integral_abs_ηApprox_sub`: regularity (`\eqref{e:hpkernel}`),
  convexity, uniform `L^∞` bound, and `L¹` convergence of `ηApprox η n`.
* `u₀Approx`, `u₀Approx_bounds`, `isRegularDatum_u₀Approx`, `totalVariationOn_u₀Approx_le`,
  `isAdmissibleDatum_u₀Approx`, `tendsto_setIntegral_abs_u₀Approx_sub`,
  `exists_tail_close_u₀Approx`: regularity (`\eqref{e:hpdato}`), `[0, 1]` bounds, TV monotonicity,
  `L¹_loc` convergence, and uniform tail approximation.
* `limsup_totalVariationOn_nonlocalConv_approx_le`: `t = 0` total-variation upper semicontinuity
  `\limsup_n TotVar(u₀Approx * ηApprox_\varepsilon) \le TotVar(u₀ * \eta_\varepsilon)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_14528

open Filter Function MeasureTheory Set
open scoped ContDiff Convolution ENNReal NNReal Topology

/-! ### General `L¹` Convolution Approximation -/

section ConvolutionApprox

/-- An approximate-identity sequence of nonnegative `L¹` kernels of integral `1` with shrinking
supports converges to the identity operator on `L¹(ℝ)`. -/
theorem tendsto_integral_abs_convolution_sub {f : ℝ → ℝ} (hf : Integrable f volume)
    {κ : ℕ → ℝ → ℝ} (hκ_nn : ∀ n y, 0 ≤ κ n y) (hκ_int : ∀ n, ∫ y, κ n y = 1)
    (hκ_meas : ∀ n, Integrable (κ n) volume)
    (hκ_supp : ∀ r > 0, ∀ᶠ n in atTop, ∀ y, r ≤ |y| → κ n y = 0) :
    Tendsto (fun n ↦ ∫ x : ℝ, |(κ n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x - f x|)
      atTop (𝓝 0) := by
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  rw [Metric.tendsto_atTop]
  intro ε hε
  have htr : Tendsto (fun y : ℝ ↦ ∫ x : ℝ, ‖f (x - y) - f (x - 0)‖) (𝓝 0) (𝓝 0) :=
    hf.tendsto_integral_norm_translate_sub tendsto_id
  obtain ⟨r, hr, hr_bd⟩ := Metric.tendsto_nhds_nhds.mp htr (ε / 2) (by positivity)
  have hsmall : ∀ y : ℝ, |y| < r → ∫ x : ℝ, |f (x - y) - f x| ≤ ε / 2 := fun y hy ↦ by
    have h0 := hr_bd (by simpa [Real.dist_eq] using hy)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)] at h0
    simpa [Real.norm_eq_abs, sub_zero] using h0.le
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hκ_supp r hr)
  refine ⟨N, fun n hnN ↦ ?_⟩
  have hn := hN n hnN
  have h_conv_int :
      Integrable (fun p : ℝ × ℝ ↦ κ n p.2 * f (p.1 - p.2)) (volume.prod volume) := by
    simpa [L, ContinuousLinearMap.lsmul_apply, smul_eq_mul] using
      (hκ_meas n).convolution_integrand L hf
  have h_const_int : Integrable (fun p : ℝ × ℝ ↦ κ n p.2 * f p.1) (volume.prod volume) := by
    simpa [mul_comm] using hf.mul_prod (hκ_meas n)
  have h_prod_int :
      Integrable (fun p : ℝ × ℝ ↦ κ n p.2 * |f (p.1 - p.2) - f p.1|) (volume.prod volume) := by
    have hsub := (h_conv_int.sub h_const_int).norm
    refine hsub.congr (Eventually.of_forall fun p ↦ ?_)
    dsimp only
    simp only [Pi.sub_apply]
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (hκ_nn n p.2)]
  have hae_ex : ∀ᵐ x ∂volume, ConvolutionExistsAt (κ n) f x L volume :=
    (hκ_meas n).ae_convolution_exists L hf
  have hpt_ae : ∀ᵐ x ∂volume, |(κ n ⋆[L, volume] f) x - f x| ≤
      ∫ y : ℝ, κ n y * |f (x - y) - f x| := by
    filter_upwards [hae_ex] with x hx
    have h1 : Integrable (fun y ↦ κ n y * f (x - y)) volume := by
      simpa [ConvolutionExistsAt, L, ContinuousLinearMap.lsmul_apply, smul_eq_mul] using hx
    have h2 : Integrable (fun y ↦ κ n y * f x) volume := (hκ_meas n).mul_const (f x)
    have h_eq : (κ n ⋆[L, volume] f) x - f x = ∫ y : ℝ, κ n y * (f (x - y) - f x) := by
      rw [convolution_lsmul]
      simp only [smul_eq_mul]
      have hfx : f x = ∫ y : ℝ, κ n y * f x := by
        rw [integral_mul_const, hκ_int n, one_mul]
      conv_lhs => rhs; rw [hfx]
      rw [← integral_sub h1 h2]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      ring
    rw [h_eq, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans (le_of_eq (integral_congr_ae ?_))
    refine Eventually.of_forall fun y ↦ ?_
    dsimp only
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hκ_nn n y)]
  have hint_lhs : Integrable (fun x : ℝ ↦ |(κ n ⋆[L, volume] f) x - f x|) volume :=
    (((hκ_meas n).integrable_convolution L hf).sub hf).abs
  have hint_rhs : Integrable (fun x : ℝ ↦ ∫ y : ℝ, κ n y * |f (x - y) - f x|) volume :=
    h_prod_int.integral_prod_left
  have hint_y : Integrable (fun y : ℝ ↦ κ n y * ∫ x : ℝ, |f (x - y) - f x|) volume := by
    refine h_prod_int.integral_prod_right.congr (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [integral_const_mul]
  have h_le : ∫ x : ℝ, |(κ n ⋆[L, volume] f) x - f x| ≤ ε / 2 := by
    calc ∫ x : ℝ, |(κ n ⋆[L, volume] f) x - f x|
        ≤ ∫ x : ℝ, ∫ y : ℝ, κ n y * |f (x - y) - f x| :=
          integral_mono_ae hint_lhs hint_rhs hpt_ae
      _ = ∫ y : ℝ, ∫ x : ℝ, κ n y * |f (x - y) - f x| := integral_integral_swap h_prod_int
      _ = ∫ y : ℝ, κ n y * ∫ x : ℝ, |f (x - y) - f x| := by
          refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
          dsimp only
          rw [integral_const_mul]
      _ ≤ ∫ y : ℝ, κ n y * (ε / 2) := by
          refine integral_mono hint_y ((hκ_meas n).mul_const (ε / 2)) fun y ↦ ?_
          by_cases hy : r ≤ |y|
          · rw [hn y hy, zero_mul, zero_mul]
          · push Not at hy
            exact mul_le_mul_of_nonneg_left (hsmall y hy) (hκ_nn n y)
      _ = ε / 2 := by rw [integral_mul_const, hκ_int n, one_mul]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
  linarith

end ConvolutionApprox

/-! ### One-Sided Kernel Regularization (`\S\ref{ss:app}`) -/

section KernelApprox

/-- Shifted one-sided smooth bump supported in `(0, 1 / (k + 1))` with integral `1`. -/
def oneSidedBump (k : ℕ) (y : ℝ) : ℝ :=
  rescaledMollifier (normalizedRadialBump : ℝ → ℝ) (1 / (2 * ((k : ℝ) + 1)))
    (y - 1 / (2 * ((k : ℝ) + 1)))

/-- Definitional unfolding of `oneSidedBump`. -/
theorem oneSidedBump_def (k : ℕ) :
    oneSidedBump k = fun y ↦
      rescaledMollifier (normalizedRadialBump : ℝ → ℝ) (1 / (2 * ((k : ℝ) + 1)))
        (y - 1 / (2 * ((k : ℝ) + 1))) := by rfl

/-- Evaluation formula for `oneSidedBump`. -/
@[simp]
theorem oneSidedBump_apply (k : ℕ) (y : ℝ) :
    oneSidedBump k y =
      rescaledMollifier (normalizedRadialBump : ℝ → ℝ) (1 / (2 * ((k : ℝ) + 1)))
        (y - 1 / (2 * ((k : ℝ) + 1))) := by rfl

private lemma oneSidedBump_delta_pos (k : ℕ) : (0 : ℝ) < 1 / (2 * ((k : ℝ) + 1)) := by
  positivity

private lemma oneSidedBump_nonneg (k : ℕ) (y : ℝ) : 0 ≤ oneSidedBump k y :=
  rescaledMollifier_nonneg (oneSidedBump_delta_pos k).le normalizedRadialBump_nonneg _

private lemma oneSidedBump_eq_zero_of_nonpos (k : ℕ) {y : ℝ} (hy : y ≤ 0) :
    oneSidedBump k y = 0 := by
  refine rescaledMollifier_eq_zero_of_le_norm (oneSidedBump_delta_pos k)
    (fun _ ↦ normalizedRadialBump_eq_zero_of_one_le_norm) ?_
  rw [Real.norm_eq_abs]
  have hneg : 1 / (2 * ((k : ℝ) + 1)) ≤ -(y - 1 / (2 * ((k : ℝ) + 1))) := by linarith
  exact hneg.trans (neg_le_abs _)

private lemma oneSidedBump_eq_zero_of_le (k : ℕ) {y : ℝ} (hy : 1 / ((k : ℝ) + 1) ≤ y) :
    oneSidedBump k y = 0 := by
  refine rescaledMollifier_eq_zero_of_le_norm (oneSidedBump_delta_pos k)
    (fun _ ↦ normalizedRadialBump_eq_zero_of_one_le_norm) ?_
  rw [Real.norm_eq_abs]
  have h2 : 1 / ((k : ℝ) + 1) = 1 / (2 * ((k : ℝ) + 1)) + 1 / (2 * ((k : ℝ) + 1)) := by
    field_simp; ring
  have hpos : 1 / (2 * ((k : ℝ) + 1)) ≤ y - 1 / (2 * ((k : ℝ) + 1)) := by linarith
  exact hpos.trans (le_abs_self _)

private lemma support_oneSidedBump_subset (k : ℕ) :
    Function.support (oneSidedBump k) ⊆ Ioo 0 (1 / ((k : ℝ) + 1)) := by
  intro y hy
  rw [Function.mem_support] at hy
  constructor
  · by_contra! hle
    exact hy (oneSidedBump_eq_zero_of_nonpos k hle)
  · by_contra! hge
    exact hy (oneSidedBump_eq_zero_of_le k hge)

private lemma hasCompactSupport_oneSidedBump (k : ℕ) :
    HasCompactSupport (oneSidedBump k) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    ((support_oneSidedBump_subset k).trans Ioo_subset_Icc_self)

private lemma contDiff_oneSidedBump (k : ℕ) :
    ContDiff ℝ ∞ (oneSidedBump k) := by
  rw [oneSidedBump_def]
  exact (contDiff_rescaledMollifier _ contDiff_normalizedRadialBump).comp
    (contDiff_id.sub contDiff_const)

private lemma integrable_oneSidedBump (k : ℕ) :
    Integrable (oneSidedBump k) volume :=
  (contDiff_oneSidedBump k).continuous.integrable_of_hasCompactSupport
    (hasCompactSupport_oneSidedBump k)

private lemma integral_oneSidedBump (k : ℕ) :
    ∫ y : ℝ, oneSidedBump k y = 1 := by
  simp_rw [oneSidedBump_apply]
  rw [integral_sub_right_eq_self _ (1 / (2 * ((k : ℝ) + 1))),
    integral_rescaledMollifier (oneSidedBump_delta_pos k), integral_normalizedRadialBump]

/-- Smooth mollification `oneSidedBump k ⋆ η` of the kernel `η`. -/
def smoothedKernel (η : ℝ → ℝ) (k : ℕ) : ℝ → ℝ :=
  oneSidedBump k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] η

/-- Definitional unfolding of `smoothedKernel`. -/
theorem smoothedKernel_def (η : ℝ → ℝ) (k : ℕ) :
    smoothedKernel η k = oneSidedBump k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] η := by rfl

/-- Evaluation formula for `smoothedKernel`. -/
@[simp]
theorem smoothedKernel_apply (η : ℝ → ℝ) (k : ℕ) (x : ℝ) :
    smoothedKernel η k x =
      (oneSidedBump k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] η) x := by rfl

/-- Mass of `smoothedKernel η k` on `(-∞, 0)`. -/
def smoothedKernelMass (η : ℝ → ℝ) (k : ℕ) : ℝ :=
  ∫ x in Iio (0 : ℝ), smoothedKernel η k x

/-- Definitional unfolding of `smoothedKernelMass`. -/
theorem smoothedKernelMass_def (η : ℝ → ℝ) (k : ℕ) :
    smoothedKernelMass η k = ∫ x in Iio (0 : ℝ), smoothedKernel η k x := by rfl

/-- Evaluation formula for `smoothedKernelMass`. -/
@[simp]
theorem smoothedKernelMass_apply (η : ℝ → ℝ) (k : ℕ) :
    smoothedKernelMass η k = ∫ x in Iio (0 : ℝ), smoothedKernel η k x := by rfl

private lemma integrable_smoothedKernel {η : ℝ → ℝ} (hη : IsAdmissibleKernel η) (k : ℕ) :
    Integrable (smoothedKernel η k) volume :=
  (integrable_oneSidedBump k).integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ)
    hη.integrable

private lemma integral_smoothedKernel {η : ℝ → ℝ} (hη : IsAdmissibleKernel η) (k : ℕ) :
    ∫ x : ℝ, smoothedKernel η k x = 1 := by
  rw [smoothedKernel_def,
    MeasureTheory.integral_convolution (ContinuousLinearMap.lsmul ℝ ℝ)
      (integrable_oneSidedBump k) hη.integrable,
    integral_oneSidedBump k, hη.integral_eq_one, ContinuousLinearMap.lsmul_apply, smul_eq_mul,
    one_mul]

private lemma smoothedKernel_nonneg {η : ℝ → ℝ} (hη : IsAdmissibleKernel η) (k : ℕ) (x : ℝ) :
    0 ≤ smoothedKernel η k x := by
  rw [smoothedKernel_apply, convolution_lsmul]
  exact integral_nonneg fun y ↦ mul_nonneg (oneSidedBump_nonneg k y) (hη.nonneg (x - y))

private lemma convolutionExistsAt_oneSidedBump {η : ℝ → ℝ} (hη : IsAdmissibleKernel η) (k : ℕ)
    (x : ℝ) :
    Integrable (fun y : ℝ ↦ oneSidedBump k y * η (x - y)) volume := by
  have hex := (hasCompactSupport_oneSidedBump k).convolutionExists_left
    (ContinuousLinearMap.lsmul ℝ ℝ) (contDiff_oneSidedBump k).continuous
    (hη.integrable.locallyIntegrable) x
  simpa [ConvolutionExistsAt, ContinuousLinearMap.lsmul_apply, smul_eq_mul] using hex

private lemma smoothedKernel_le_kernelBound {η : ℝ → ℝ} (hη : IsAdmissibleKernel η) (k : ℕ)
    (x : ℝ) :
    smoothedKernel η k x ≤ kernelBound η := by
  rw [smoothedKernel_apply, convolution_lsmul]
  simp only [smul_eq_mul]
  have hqmp := (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving
  have hae : ∀ᵐ y : ℝ ∂volume, oneSidedBump k y * η (x - y) ≤ oneSidedBump k y * kernelBound η :=
    (hqmp.ae hη.ae_le_kernelBound).mono fun y hy ↦
      mul_le_mul_of_nonneg_left hy (oneSidedBump_nonneg k y)
  calc ∫ y : ℝ, oneSidedBump k y * η (x - y)
      ≤ ∫ y : ℝ, oneSidedBump k y * kernelBound η :=
        integral_mono_ae (convolutionExistsAt_oneSidedBump hη k x)
          ((integrable_oneSidedBump k).mul_const (kernelBound η)) hae
    _ = kernelBound η := by rw [integral_mul_const, integral_oneSidedBump k, one_mul]

private lemma smoothedKernel_monotoneOn_Iio {η : ℝ → ℝ} (hη : IsAdmissibleKernel η) (k : ℕ) :
    MonotoneOn (smoothedKernel η k) (Iio 0) := by
  intro x₁ hx₁ x₂ hx₂ hle
  rw [smoothedKernel_apply, smoothedKernel_apply, convolution_lsmul, convolution_lsmul]
  simp only [smul_eq_mul]
  refine integral_mono (convolutionExistsAt_oneSidedBump hη k x₁)
    (convolutionExistsAt_oneSidedBump hη k x₂) fun y ↦ ?_
  by_cases hy : y ≤ 0
  · rw [oneSidedBump_eq_zero_of_nonpos k hy, zero_mul, zero_mul]
  · push Not at hy
    have h1 : x₁ - y < 0 := by linarith [mem_Iio.mp hx₁]
    have h2 : x₂ - y < 0 := by linarith [mem_Iio.mp hx₂]
    exact mul_le_mul_of_nonneg_left (hη.monotoneOn h1 h2 (sub_le_sub_right hle y))
      (oneSidedBump_nonneg k y)

private lemma smoothedKernel_convexOn_Iio {η : ℝ → ℝ} (hη : IsAdmissibleKernel η)
    (hη_conv : IsConvexKernel η) (k : ℕ) :
    ConvexOn ℝ (Iio 0) (smoothedKernel η k) := by
  refine ⟨convex_Iio 0, fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  rw [smoothedKernel_apply, smoothedKernel_apply, smoothedKernel_apply,
    convolution_lsmul, convolution_lsmul, convolution_lsmul]
  simp only [smul_eq_mul]
  have hi1 := (convolutionExistsAt_oneSidedBump hη k x₁).const_mul a
  have hi2 := (convolutionExistsAt_oneSidedBump hη k x₂).const_mul b
  have hi_comb := convolutionExistsAt_oneSidedBump hη k (a * x₁ + b * x₂)
  calc ∫ y : ℝ, oneSidedBump k y * η (a * x₁ + b * x₂ - y)
      ≤ ∫ y : ℝ, (a * (oneSidedBump k y * η (x₁ - y)) +
          b * (oneSidedBump k y * η (x₂ - y))) := by
        refine integral_mono hi_comb (hi1.add hi2) fun y ↦ ?_
        by_cases hy : y ≤ 0
        · rw [oneSidedBump_eq_zero_of_nonpos k hy]
          simp
        · push Not at hy
          have h1 : x₁ - y < 0 := by linarith [mem_Iio.mp hx₁]
          have h2 : x₂ - y < 0 := by linarith [mem_Iio.mp hx₂]
          have hcomb : a * x₁ + b * x₂ - y = a * (x₁ - y) + b * (x₂ - y) := by
            calc a * x₁ + b * x₂ - y = a * x₁ + b * x₂ - (a + b) * y := by rw [hab, one_mul]
              _ = a * (x₁ - y) + b * (x₂ - y) := by ring
          rw [hcomb]
          have hc := hη_conv.convexOn.2 h1 h2 ha hb hab
          simp only [smul_eq_mul] at hc
          have hm := mul_le_mul_of_nonneg_left hc (oneSidedBump_nonneg k y)
          linarith
    _ = a * (∫ y : ℝ, oneSidedBump k y * η (x₁ - y)) +
          b * (∫ y : ℝ, oneSidedBump k y * η (x₂ - y)) := by
        rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul]

private lemma tendsto_integral_abs_smoothedKernel_sub {η : ℝ → ℝ} (hη : IsAdmissibleKernel η) :
    Tendsto (fun k : ℕ ↦ ∫ x : ℝ, |smoothedKernel η k x - η x|) atTop (𝓝 0) := by
  refine tendsto_integral_abs_convolution_sub hη.integrable oneSidedBump_nonneg
    integral_oneSidedBump integrable_oneSidedBump fun r hr ↦ ?_
  have hlim : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [hlim.eventually (ge_mem_nhds hr)] with k hk y hy
  rcases le_or_gt 0 y with hy0 | hy0
  · rw [abs_of_nonneg hy0] at hy
    exact oneSidedBump_eq_zero_of_le k (hk.trans hy)
  · exact oneSidedBump_eq_zero_of_nonpos k hy0.le

private lemma tendsto_smoothedKernelMass {η : ℝ → ℝ} (hη : IsAdmissibleKernel η) :
    Tendsto (smoothedKernelMass η) atTop (𝓝 1) := by
  have hη_ae : η =ᵐ[volume] (Iio (0 : ℝ)).indicator η := by
    have hne : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := ae_iff.mpr (by simp)
    filter_upwards [hne] with x hx
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · rw [Set.indicator_of_mem hlt]
    · have hnot : x ∉ tsupport η := fun hm ↦ by linarith [mem_Iic.mp (hη.tsupport_subset hm)]
      rw [Set.indicator_of_notMem (notMem_Iio.mpr hgt.le), image_eq_zero_of_notMem_tsupport hnot]
  have hint_Iio : ∫ x in Iio (0 : ℝ), η x = 1 := by
    rw [← integral_indicator measurableSet_Iio, ← integral_congr_ae hη_ae]
    exact hη.integral_eq_one
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    (tendsto_integral_abs_smoothedKernel_sub hη)
  rw [smoothedKernelMass_apply, Real.norm_eq_abs, ← hint_Iio,
    ← integral_sub (integrable_smoothedKernel hη k).integrableOn hη.integrable.integrableOn]
  refine (abs_integral_le_integral_abs).trans ?_
  exact setIntegral_le_integral
    ((integrable_smoothedKernel hη k).sub hη.integrable).abs
    (Eventually.of_forall fun _ ↦ abs_nonneg _)

/-- For any admissible kernel `η`, `smoothedKernelMass η k` is eventually at least `1 / 2`. -/
theorem exists_smoothedKernelMass_ge_half {η : ℝ → ℝ} (hη : IsAdmissibleKernel η) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → (1 / 2 : ℝ) ≤ smoothedKernelMass η k := by
  have hlim := tendsto_smoothedKernelMass hη
  have hlt : (1 / 2 : ℝ) < 1 := by norm_num
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp (hlim.eventually (le_mem_nhds hlt))
  exact ⟨k₀, hk₀⟩

/-- Offset index ensuring `1 / 2 ≤ smoothedKernelMass η (n + ηApproxOffset η)` when
`IsAdmissibleKernel η`. -/
def ηApproxOffset (η : ℝ → ℝ) : ℕ :=
  sInf { k₀ : ℕ | ∀ k : ℕ, k₀ ≤ k → (1 / 2 : ℝ) ≤ smoothedKernelMass η k }

/-- Definitional unfolding of `ηApproxOffset`. -/
theorem ηApproxOffset_def (η : ℝ → ℝ) :
    ηApproxOffset η =
      sInf { k₀ : ℕ | ∀ k : ℕ, k₀ ≤ k → (1 / 2 : ℝ) ≤ smoothedKernelMass η k } := by rfl

private lemma one_half_le_smoothedKernelMass {η : ℝ → ℝ} (hη : IsAdmissibleKernel η) (n : ℕ) :
    (1 / 2 : ℝ) ≤ smoothedKernelMass η (n + ηApproxOffset η) := by
  have hex : ({ k₀ : ℕ | ∀ k : ℕ, k₀ ≤ k → (1 / 2 : ℝ) ≤ smoothedKernelMass η k }).Nonempty :=
    exists_smoothedKernelMass_ge_half hη
  exact Nat.sInf_mem hex (n + ηApproxOffset η) (Nat.le_add_left _ _)

private lemma smoothedKernelMass_le_one {η : ℝ → ℝ} (hη : IsAdmissibleKernel η) (k : ℕ) :
    smoothedKernelMass η k ≤ 1 := by
  rw [smoothedKernelMass_apply]
  calc ∫ x in Iio (0 : ℝ), smoothedKernel η k x
      ≤ ∫ x : ℝ, smoothedKernel η k x :=
        setIntegral_le_integral (integrable_smoothedKernel hη k)
          (Eventually.of_forall (smoothedKernel_nonneg hη k))
    _ = 1 := integral_smoothedKernel hη k

/-- Smooth one-sided regularizing approximation `\eta_n` (`\S\ref{ss:app}`) of an admissible kernel
`\eta`, normalized on `(-∞, 0)` and vanishing on `[0, ∞)`. -/
def ηApprox (η : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  if x < 0 then
    (smoothedKernelMass η (n + ηApproxOffset η))⁻¹ *
      smoothedKernel η (n + ηApproxOffset η) x
  else 0

/-- Definitional unfolding of `ηApprox`. -/
theorem ηApprox_def (η : ℝ → ℝ) (n : ℕ) :
    ηApprox η n = fun x ↦
      if x < 0 then
        (smoothedKernelMass η (n + ηApproxOffset η))⁻¹ *
          smoothedKernel η (n + ηApproxOffset η) x
      else 0 := by rfl

/-- Evaluation formula for `ηApprox`. -/
@[simp]
theorem ηApprox_apply (η : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    ηApprox η n x =
      if x < 0 then
        (smoothedKernelMass η (n + ηApproxOffset η))⁻¹ *
          smoothedKernel η (n + ηApproxOffset η) x
      else 0 := by rfl

private lemma ηApprox_eq_indicator (η : ℝ → ℝ) (n : ℕ) :
    ηApprox η n = (Iio (0 : ℝ)).indicator (fun x ↦
      (smoothedKernelMass η (n + ηApproxOffset η))⁻¹ *
        smoothedKernel η (n + ηApproxOffset η) x) := by
  ext x
  simp only [ηApprox_apply, Set.indicator, mem_Iio]

private lemma ηApprox_bounds {η : ℝ → ℝ} (hη : IsAdmissibleKernel η) (n : ℕ) (x : ℝ) :
    0 ≤ ηApprox η n x ∧ ηApprox η n x ≤ 2 * kernelBound η := by
  have hc : (1 / 2 : ℝ) ≤ smoothedKernelMass η (n + ηApproxOffset η) :=
    one_half_le_smoothedKernelMass hη n
  have hc_pos : 0 < smoothedKernelMass η (n + ηApproxOffset η) := by linarith
  have hc_inv_le : (smoothedKernelMass η (n + ηApproxOffset η))⁻¹ ≤ 2 := by
    rw [inv_le_iff_one_le_mul₀' hc_pos]
    linarith
  rw [ηApprox_apply]
  split_ifs with hx
  · have hnn := smoothedKernel_nonneg hη (n + ηApproxOffset η) x
    have hbd := smoothedKernel_le_kernelBound hη (n + ηApproxOffset η) x
    exact ⟨mul_nonneg (inv_nonneg.mpr hc_pos.le) hnn,
      mul_le_mul hc_inv_le hbd hnn (by norm_num)⟩
  · exact ⟨le_rfl, mul_nonneg zero_le_two (kernelBound_nonneg η)⟩

private lemma integrable_ηApprox {η : ℝ → ℝ} (hη : IsAdmissibleKernel η) (n : ℕ) :
    Integrable (ηApprox η n) volume := by
  rw [ηApprox_eq_indicator]
  exact ((integrable_smoothedKernel hη (n + ηApproxOffset η)).const_mul _).indicator
    measurableSet_Iio

/-- Every `ηApprox η n` is an admissible kernel (`\eqref{e:eta}`). -/
theorem isAdmissibleKernel_ηApprox {η : ℝ → ℝ} (hη : IsAdmissibleKernel η) (n : ℕ) :
    IsAdmissibleKernel (ηApprox η n) := by
  have hint := integrable_ηApprox hη n
  have hc : (1 / 2 : ℝ) ≤ smoothedKernelMass η (n + ηApproxOffset η) :=
    one_half_le_smoothedKernelMass hη n
  have hc_pos : 0 < smoothedKernelMass η (n + ηApproxOffset η) := by linarith
  rw [isAdmissibleKernel_iff]
  refine ⟨hint, ?_, fun x ↦ (ηApprox_bounds hη n x).1, ?_, ?_, ?_⟩
  · refine memLp_top_of_bound hint.aestronglyMeasurable (2 * kernelBound η) ?_
    filter_upwards with x
    have hbd := ηApprox_bounds hη n x
    rw [Real.norm_eq_abs, abs_of_nonneg hbd.1]
    exact hbd.2
  · rw [ηApprox_eq_indicator, integral_indicator measurableSet_Iio, integral_const_mul,
      ← smoothedKernelMass_apply, inv_mul_cancel₀ hc_pos.ne']
  · refine closure_minimal (fun x hx ↦ ?_) isClosed_Iic
    rw [Function.mem_support, ηApprox_apply] at hx
    by_contra hgt
    have hnot : ¬ x < 0 := fun hlt ↦ hgt (mem_Iic.mpr hlt.le)
    simp [hnot] at hx
  · intro x₁ hx₁ x₂ hx₂ hle
    simp only [ηApprox_apply, mem_Iio.mp hx₁, mem_Iio.mp hx₂, ↓reduceIte]
    exact mul_le_mul_of_nonneg_left
      (smoothedKernel_monotoneOn_Iio hη (n + ηApproxOffset η) hx₁ hx₂ hle)
      (inv_nonneg.mpr hc_pos.le)

/-- `ηApprox η n` preserves kernel convexity (`\eqref{eqn:convex}`) on `(-∞, 0)`. -/
theorem isConvexKernel_ηApprox {η : ℝ → ℝ} (hη : IsAdmissibleKernel η)
    (hη_conv : IsConvexKernel η) (n : ℕ) :
    IsConvexKernel (ηApprox η n) := by
  have hc : (1 / 2 : ℝ) ≤ smoothedKernelMass η (n + ηApproxOffset η) :=
    one_half_le_smoothedKernelMass hη n
  have hc_inv_nn : 0 ≤ (smoothedKernelMass η (n + ηApproxOffset η))⁻¹ :=
    inv_nonneg.mpr (by linarith)
  have hconv := (smoothedKernel_convexOn_Iio hη hη_conv (n + ηApproxOffset η)).smul hc_inv_nn
  rw [isConvexKernel_iff]
  refine hconv.congr fun x hx ↦ ?_
  simp only [smul_eq_mul, ηApprox_apply, mem_Iio.mp hx, ↓reduceIte]

/-- Every `ηApprox η n` satisfies the regular-kernel assumption `\eqref{e:hpkernel}`. -/
theorem isRegularKernel_ηApprox {η : ℝ → ℝ} (hη : IsAdmissibleKernel η) (n : ℕ) :
    IsRegularKernel (ηApprox η n) := by
  let k := n + ηApproxOffset η
  let c := smoothedKernelMass η k
  have hsm_smooth : ContDiff ℝ ∞ (smoothedKernel η k) :=
    (hasCompactSupport_oneSidedBump k).contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (contDiff_oneSidedBump k) hη.integrable.locallyIntegrable
  have hc_contDiff : ContDiffOn ℝ 2 (fun x ↦ c⁻¹ * smoothedKernel η k x) (Iio 0) :=
    ((contDiff_const.mul hsm_smooth).contDiffOn).of_le (by norm_num)
  have hreg1 : ContDiffOn ℝ 2 (ηApprox η n) (Iio 0) := by
    refine hc_contDiff.congr fun x hx ↦ ?_
    simp only [ηApprox_apply, k, c, mem_Iio.mp hx, ↓reduceIte]
  have hd1 : deriv (smoothedKernel η k) =
      deriv (oneSidedBump k) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] η := by
    ext x
    exact ((hasCompactSupport_oneSidedBump k).hasDerivAt_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) ((contDiff_oneSidedBump k).of_le (by norm_num))
      hη.integrable.locallyIntegrable x).deriv
  have hd2 : deriv (deriv (smoothedKernel η k)) =
      deriv (deriv (oneSidedBump k)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] η := by
    ext x
    rw [hd1]
    exact (((hasCompactSupport_oneSidedBump k).deriv).hasDerivAt_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ)
      (((contDiff_oneSidedBump k).iterate_deriv 1).of_le (by norm_num))
      hη.integrable.locallyIntegrable x).deriv
  have hd2_bump_int : Integrable (deriv (deriv (oneSidedBump k))) volume :=
    ((contDiff_oneSidedBump k).iterate_deriv 2).continuous.integrable_of_hasCompactSupport
      ((hasCompactSupport_oneSidedBump k).deriv.deriv)
  have hd2_int : Integrable (fun x ↦ c⁻¹ * deriv (deriv (smoothedKernel η k)) x) volume := by
    rw [hd2]
    exact (hd2_bump_int.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ)
      hη.integrable).const_mul c⁻¹
  have hd1_eq : ∀ x ∈ Iio (0 : ℝ), deriv (ηApprox η n) x = c⁻¹ * deriv (smoothedKernel η k) x := by
    intro x hx
    have hev : ηApprox η n =ᶠ[𝓝 x] fun z ↦ c⁻¹ * smoothedKernel η k z := by
      filter_upwards [isOpen_Iio.mem_nhds hx] with z hz
      simp only [ηApprox_apply, k, c, mem_Iio.mp hz, ↓reduceIte]
    rw [hev.deriv_eq, deriv_const_mul _ ((hsm_smooth.differentiable (by norm_num)) x)]
  have hd2_eq : ∀ x ∈ Iio (0 : ℝ),
      deriv (deriv (ηApprox η n)) x = c⁻¹ * deriv (deriv (smoothedKernel η k)) x := by
    intro x hx
    have hev : deriv (ηApprox η n) =ᶠ[𝓝 x] fun z ↦ c⁻¹ * deriv (smoothedKernel η k) z := by
      filter_upwards [isOpen_Iio.mem_nhds hx] with z hz
      exact hd1_eq z hz
    have hdiff1 : DifferentiableAt ℝ (deriv (smoothedKernel η k)) x :=
      ((hsm_smooth.iterate_deriv 1).differentiable (by norm_num)).differentiableAt
    rw [hev.deriv_eq, deriv_const_mul _ hdiff1]
  rw [isRegularKernel_iff]
  refine ⟨hreg1, (hd2_int.integrableOn).congr_fun (fun x hx ↦ (hd2_eq x hx).symm)
    measurableSet_Iio⟩

/-- Uniform `L^∞` bound `kernelBound (ηApprox η n) ≤ 2 * kernelBound η`. -/
theorem kernelBound_ηApprox_le {η : ℝ → ℝ} (hη : IsAdmissibleKernel η) (n : ℕ) :
    kernelBound (ηApprox η n) ≤ 2 * kernelBound η := by
  rw [kernelBound_def]
  have hle : eLpNorm (ηApprox η n) ⊤ volume ≤ ENNReal.ofReal (2 * kernelBound η) := by
    have hb := eLpNorm_le_of_ae_bound (p := ⊤) (μ := volume)
      (integrable_ηApprox hη n).aestronglyMeasurable (Eventually.of_forall fun x ↦ by
        have hbd := ηApprox_bounds hη n x
        rw [Real.norm_eq_abs, abs_of_nonneg hbd.1]
        exact hbd.2)
    simpa [ENNReal.rpow_zero] using hb
  exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg zero_le_two (kernelBound_nonneg η)) hle

/-- `L¹(ℝ)` convergence `ηApprox η n → η` as `n → ∞`. -/
theorem tendsto_integral_abs_ηApprox_sub {η : ℝ → ℝ} (hη : IsAdmissibleKernel η) :
    Tendsto (fun n ↦ ∫ x : ℝ, |ηApprox η n x - η x|) atTop (𝓝 0) := by
  let k (n : ℕ) : ℕ := n + ηApproxOffset η
  let c (n : ℕ) : ℝ := smoothedKernelMass η (k n)
  let g (n : ℕ) : ℝ → ℝ := smoothedKernel η (k n)
  have hc_lim : Tendsto c atTop (𝓝 1) :=
    (tendsto_smoothedKernelMass hη).comp (tendsto_add_atTop_nat (ηApproxOffset η))
  have hg_lim : Tendsto (fun n ↦ ∫ x : ℝ, |g n x - η x|) atTop (𝓝 0) :=
    (tendsto_integral_abs_smoothedKernel_sub hη).comp (tendsto_add_atTop_nat (ηApproxOffset η))
  have hrhs_lim : Tendsto (fun n ↦ |1 - c n| + ∫ x : ℝ, |g n x - η x|) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ |1 - c n|) atTop (𝓝 0) := by
      have hc0 : Continuous (fun x : ℝ ↦ |1 - x|) :=
        continuous_abs.comp (continuous_const.sub continuous_id)
      have h1' : Tendsto (fun n ↦ |1 - c n|) atTop (𝓝 |1 - 1|) :=
        (hc0.tendsto 1).comp hc_lim
      simpa [sub_self, abs_zero] using h1'
    simpa using h1.add hg_lim
  refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) (fun n ↦ ?_) hrhs_lim
  have hc_pos : 0 < c n := by linarith [one_half_le_smoothedKernelMass hη n]
  have hint_ind : Integrable (fun x : ℝ ↦ |((Iio (0 : ℝ)).indicator (g n)) x|) volume :=
    ((integrable_smoothedKernel hη (k n)).indicator measurableSet_Iio).abs
  have hint_diff : Integrable (fun x : ℝ ↦ |g n x - η x|) volume :=
    ((integrable_smoothedKernel hη (k n)).sub hη.integrable).abs
  have hae : ∀ᵐ x ∂volume, |ηApprox η n x - η x| ≤
      |(c n)⁻¹ - 1| * |((Iio (0 : ℝ)).indicator (g n)) x| + |g n x - η x| := by
    have hne : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := ae_iff.mpr (by simp)
    filter_upwards [hne] with x hx
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · have h1 : ηApprox η n x - η x = ((c n)⁻¹ - 1) * g n x + (g n x - η x) := by
        simp only [ηApprox_apply, k, c, g, hlt, ↓reduceIte]; ring
      rw [h1, Set.indicator_of_mem (mem_Iio.mpr hlt),
        abs_of_nonneg (smoothedKernel_nonneg hη (k n) x)]
      calc |((c n)⁻¹ - 1) * g n x + (g n x - η x)|
          ≤ |((c n)⁻¹ - 1) * g n x| + |g n x - η x| := abs_add_le _ _
        _ = |(c n)⁻¹ - 1| * g n x + |g n x - η x| := by
            rw [abs_mul, abs_of_nonneg (smoothedKernel_nonneg hη (k n) x)]
    · have hnot : x ∉ tsupport η := fun hm ↦ by linarith [mem_Iic.mp (hη.tsupport_subset hm)]
      have hη0 : η x = 0 := image_eq_zero_of_notMem_tsupport hnot
      have hηa0 : ηApprox η n x = 0 := by simp [ηApprox_apply, not_lt.mpr hgt.le]
      rw [hηa0, hη0, sub_zero, abs_zero, Set.indicator_of_notMem (notMem_Iio.mpr hgt.le),
        abs_zero, mul_zero, zero_add]
      exact abs_nonneg _
  calc ∫ x : ℝ, |ηApprox η n x - η x|
      ≤ ∫ x : ℝ, (|(c n)⁻¹ - 1| * |((Iio (0 : ℝ)).indicator (g n)) x| + |g n x - η x|) :=
        integral_mono_ae ((integrable_ηApprox hη n).sub hη.integrable).abs
          ((hint_ind.const_mul _).add hint_diff) hae
    _ = |(c n)⁻¹ - 1| * (∫ x : ℝ, |((Iio (0 : ℝ)).indicator (g n)) x|) +
          ∫ x : ℝ, |g n x - η x| := by
        rw [integral_add (hint_ind.const_mul _) hint_diff, integral_const_mul]
    _ = |1 - c n| + ∫ x : ℝ, |g n x - η x| := by
        have hind_eq : ∫ x : ℝ, |((Iio (0 : ℝ)).indicator (g n)) x| = c n := by
          have heq : (fun x : ℝ ↦ |((Iio (0 : ℝ)).indicator (g n)) x|) =
              (Iio (0 : ℝ)).indicator (g n) := by
            ext x
            exact abs_of_nonneg (Set.indicator_nonneg
              (fun _ _ ↦ smoothedKernel_nonneg hη (k n) _) x)
          rw [heq, integral_indicator measurableSet_Iio]
          rfl
        rw [hind_eq, ← abs_of_pos hc_pos, ← abs_mul, abs_of_pos hc_pos]
        congr 2
        field_simp

end KernelApprox

/-! ### Regularized Initial Datum (`\S\ref{ss:app}`, lines 686–696 of `JEDP20.tex`) -/

section DatumApprox

/-- Smooth right-clamped initial datum approximation `u_{0n}` (`\S\ref{ss:app}`). -/
def u₀Approx (u₀ : ℝ → ℝ) (uPlus : ℝ) (n : ℕ) : ℝ → ℝ :=
  MeasureTheory.radialMollification MeasureTheory.normalizedRadialBump (1 / ((n : ℝ) + 2))
    (tailClamp u₀ uPlus ((n : ℝ) + 1))

/-- Definitional unfolding of `u₀Approx`. -/
theorem u₀Approx_def (u₀ : ℝ → ℝ) (uPlus : ℝ) (n : ℕ) :
    u₀Approx u₀ uPlus n =
      MeasureTheory.radialMollification MeasureTheory.normalizedRadialBump (1 / ((n : ℝ) + 2))
        (tailClamp u₀ uPlus ((n : ℝ) + 1)) := by rfl

/-- Evaluation formula for `u₀Approx`. -/
@[simp]
theorem u₀Approx_apply (u₀ : ℝ → ℝ) (uPlus : ℝ) (n : ℕ) (x : ℝ) :
    u₀Approx u₀ uPlus n x =
      MeasureTheory.radialMollification MeasureTheory.normalizedRadialBump (1 / ((n : ℝ) + 2))
        (tailClamp u₀ uPlus ((n : ℝ) + 1)) x := by rfl

private lemma bumpApprox_delta_pos (n : ℕ) : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity

private lemma bumpApprox_supp : ∀ y : ℝ, 1 ≤ ‖y‖ → (normalizedRadialBump : ℝ → ℝ) y = 0 :=
  fun _ ↦ normalizedRadialBump_eq_zero_of_one_le_norm

private lemma integrable_rescaledBumpApprox (n : ℕ) :
    Integrable (rescaledMollifier (normalizedRadialBump : ℝ → ℝ) (1 / ((n : ℝ) + 2))) volume :=
  integrable_rescaledMollifier (bumpApprox_delta_pos n) integrable_normalizedRadialBump

private lemma integral_rescaledBumpApprox (n : ℕ) :
    ∫ y : ℝ, rescaledMollifier (normalizedRadialBump : ℝ → ℝ) (1 / ((n : ℝ) + 2)) y = 1 :=
  (integral_rescaledMollifier (bumpApprox_delta_pos n)).trans integral_normalizedRadialBump

private lemma mem_Icc_of_tendsto_approxContSet_atTop {u₀ : ℝ → ℝ} (hu₀ : IsAdmissibleDatum u₀)
    {uPlus : ℝ} (huPlus_lim : Tendsto u₀ (𝓟 (approxContSet u₀ univ) ⊓ atTop) (𝓝 uPlus)) :
    0 ≤ uPlus ∧ uPlus ≤ 1 := by
  have hnull : volume (univ \ approxContSet u₀ univ) = 0 :=
    hu₀.aestronglyMeasurable.aemeasurable.measure_diff_approxContSet_eq_zero univ
  have hne : (𝓟 (approxContSet u₀ univ) ⊓ atTop).NeBot := by
    refine Filter.inf_neBot_iff.mpr fun s hs t ht ↦ ?_
    rw [Filter.mem_principal] at hs
    rw [Filter.mem_atTop_sets] at ht
    obtain ⟨a, ha⟩ := ht
    have hpos : volume (Ici a) ≠ 0 := by simp [Real.volume_Ici]
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hsub : Ici a ⊆ univ \ approxContSet u₀ univ := fun x hx ↦
      ⟨mem_univ _, fun hmx ↦ (Set.eq_empty_iff_forall_notMem.mp hempty x) ⟨hs hmx, ha x hx⟩⟩
    exact hpos (measure_mono_null hsub hnull)
  refine isClosed_Icc.mem_of_tendsto huPlus_lim ?_
  have hmem : ∀ᶠ x in (𝓟 (approxContSet u₀ univ) ⊓ atTop), x ∈ approxContSet u₀ univ :=
    Filter.mem_inf_of_left (Filter.mem_principal_self _)
  exact hmem.mono fun _ hx ↦ approxContSet_mem_Icc_of_ae_bounds hu₀.ae_bounds hx

private lemma tailClamp_memLp_top {u₀ : ℝ → ℝ} (hu₀ : IsAdmissibleDatum u₀)
    {uPlus : ℝ} (huPlus_bd : 0 ≤ uPlus ∧ uPlus ≤ 1) (R : ℝ) :
    MemLp (tailClamp u₀ uPlus R) ⊤ volume := by
  refine memLp_top_of_bound (tailClamp_aestronglyMeasurable hu₀.aestronglyMeasurable uPlus R) 1 ?_
  filter_upwards [tailClamp_ae_bounds hu₀.ae_bounds huPlus_bd R] with x hx
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith, by linarith⟩

/-- Uniform `[0, 1]` bounds `0 ≤ u₀Approx u₀ uPlus n x ≤ 1` everywhere on `ℝ`. -/
theorem u₀Approx_bounds {u₀ : ℝ → ℝ} (hu₀ : IsAdmissibleDatum u₀)
    {uPlus : ℝ} (huPlus_bd : 0 ≤ uPlus ∧ uPlus ≤ 1) (n : ℕ) :
    ∀ x : ℝ, 0 ≤ u₀Approx u₀ uPlus n x ∧ u₀Approx u₀ uPlus n x ≤ 1 := by
  intro x
  let δ : ℝ := 1 / ((n : ℝ) + 2)
  let uTail : ℝ → ℝ := tailClamp u₀ uPlus ((n : ℝ) + 1)
  let φ : ℝ → ℝ := rescaledMollifier (normalizedRadialBump : ℝ → ℝ) δ
  have hδ : 0 < δ := bumpApprox_delta_pos n
  have hφ_nn : ∀ y : ℝ, 0 ≤ φ y := rescaledMollifier_nonneg hδ.le normalizedRadialBump_nonneg
  have hφ_int : ∫ y : ℝ, φ y = 1 := integral_rescaledBumpApprox n
  have hφ_meas : Integrable φ volume := integrable_rescaledBumpApprox n
  have huTail_loc : LocallyIntegrable uTail volume :=
    (tailClamp_memLp_top hu₀ huPlus_bd ((n : ℝ) + 1)).locallyIntegrable le_top
  have hint_prod : Integrable (fun y : ℝ ↦ uTail (x - y) * φ y) volume :=
    integrable_mul_rescaledMollifier_of_locallyIntegrable hδ
      (contDiff_normalizedRadialBump (n := 0)).continuous bumpApprox_supp huTail_loc x
  have hqmp := (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving
  have hae_bd : ∀ᵐ y : ℝ ∂volume, 0 ≤ uTail (x - y) ∧ uTail (x - y) ≤ 1 :=
    hqmp.ae (tailClamp_ae_bounds hu₀.ae_bounds huPlus_bd ((n : ℝ) + 1))
  rw [u₀Approx_apply, radialMollification_apply]
  change 0 ≤ ∫ y : ℝ, uTail (x - y) * φ y ∧ ∫ y : ℝ, uTail (x - y) * φ y ≤ 1
  constructor
  · exact integral_nonneg_of_ae (hae_bd.mono fun y hy ↦ mul_nonneg hy.1 (hφ_nn y))
  · calc ∫ y : ℝ, uTail (x - y) * φ y
        ≤ ∫ y : ℝ, φ y :=
          integral_mono_ae hint_prod hφ_meas
            (hae_bd.mono fun y hy ↦ mul_le_of_le_one_left (hφ_nn y) hy.2)
      _ = 1 := hφ_int

/-- Every `u₀Approx u₀ uPlus n` satisfies the regular-datum assumption `\eqref{e:hpdato}` with
radius `R = n + 2`. -/
theorem isRegularDatum_u₀Approx {u₀ : ℝ → ℝ} (hu₀ : IsAdmissibleDatum u₀)
    {uPlus : ℝ} (huPlus_bd : 0 ≤ uPlus ∧ uPlus ≤ 1) (n : ℕ) :
    IsRegularDatum (u₀Approx u₀ uPlus n) uPlus ((n : ℝ) + 2) := by
  let δ : ℝ := 1 / ((n : ℝ) + 2)
  let uTail : ℝ → ℝ := tailClamp u₀ uPlus ((n : ℝ) + 1)
  let φ : ℝ → ℝ := rescaledMollifier (normalizedRadialBump : ℝ → ℝ) δ
  have hδ : 0 < δ := bumpApprox_delta_pos n
  have huTail_loc : LocallyIntegrable uTail volume :=
    (tailClamp_memLp_top hu₀ huPlus_bd ((n : ℝ) + 1)).locallyIntegrable le_top
  have hcd : ContDiff ℝ ∞ (u₀Approx u₀ uPlus n) :=
    contDiff_radialMollification hδ bumpApprox_supp contDiff_normalizedRadialBump huTail_loc
  have hdiff : Differentiable ℝ (u₀Approx u₀ uPlus n) := hcd.differentiable (by norm_num)
  let g : ℝ → ℝ →L[ℝ] ℝ := fderiv ℝ φ
  have hg_cont : Continuous g :=
    (contDiff_rescaledMollifier δ (contDiff_normalizedRadialBump (n := 1))).continuous_fderiv
      one_ne_zero
  have hg_cs : HasCompactSupport g :=
    (hasCompactSupport_rescaledMollifier hδ bumpApprox_supp).fderiv ℝ
  have hg_norm_int : Integrable (fun y : ℝ ↦ ‖g y‖) volume :=
    hg_cont.norm.integrable_of_hasCompactSupport hg_cs.norm
  let C : ℝ := ∫ y : ℝ, ‖g y‖
  have hC_nn : 0 ≤ C := integral_nonneg fun _ ↦ norm_nonneg _
  have hbound : ∀ x : ℝ, ‖fderiv ℝ (u₀Approx u₀ uPlus n) x‖₊ ≤ Real.toNNReal C := fun x ↦ by
    have hfderiv_eq : fderiv ℝ (u₀Approx u₀ uPlus n) x = ∫ y : ℝ, uTail (x - y) • g y :=
      fderiv_radialMollification_eq_integral hδ bumpApprox_supp
        (contDiff_normalizedRadialBump (n := 1)) huTail_loc x
    have hqmp := (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving
    have hae_bd : ∀ᵐ y : ℝ ∂volume, 0 ≤ uTail (x - y) ∧ uTail (x - y) ≤ 1 :=
      hqmp.ae (tailClamp_ae_bounds hu₀.ae_bounds huPlus_bd ((n : ℝ) + 1))
    have hmeas : AEStronglyMeasurable (fun y : ℝ ↦ uTail (x - y) • g y) volume :=
      ((tailClamp_aestronglyMeasurable hu₀.aestronglyMeasurable uPlus
        ((n : ℝ) + 1)).comp_quasiMeasurePreserving hqmp).smul hg_cont.aestronglyMeasurable
    have hint : Integrable (fun y : ℝ ↦ uTail (x - y) • g y) volume := by
      refine hg_norm_int.mono' hmeas ?_
      filter_upwards [hae_bd] with y hy
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hy.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hy.2
    have hnorm_le : ‖fderiv ℝ (u₀Approx u₀ uPlus n) x‖ ≤ C := by
      rw [hfderiv_eq]
      refine (norm_integral_le_integral_norm _).trans ?_
      refine integral_mono_ae hint.norm hg_norm_int ?_
      filter_upwards [hae_bd] with y hy
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hy.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hy.2
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal C hC_nn]
    exact hnorm_le
  rw [isRegularDatum_iff]
  refine ⟨by positivity, ⟨Real.toNNReal C, lipschitzWith_of_nnNorm_fderiv_le hdiff hbound⟩, ?_⟩
  intro x hx
  rw [u₀Approx_apply, radialMollification_apply]
  have heq : (fun y : ℝ ↦ uTail (x - y) * φ y) = fun y : ℝ ↦ uPlus * φ y := by
    ext y
    by_cases hy : δ ≤ |y|
    · have h0 : φ y = 0 := rescaledMollifier_eq_zero_of_le_norm hδ bumpApprox_supp
        (by simpa [Real.norm_eq_abs] using hy)
      simp [h0]
    · push Not at hy
      have hδ_lt_one : δ < 1 := by
        dsimp [δ]; rw [div_lt_one (by positivity)]; linarith
      have hy_lt : y < 1 := (le_abs_self y).trans_lt (hy.trans hδ_lt_one)
      have hge : (n : ℝ) + 1 ≤ x - y := by linarith
      simp [uTail, tailClamp_apply, not_lt.mpr hge]
  change ∫ y : ℝ, uTail (x - y) * φ y = uPlus
  rw [heq, integral_const_mul, integral_rescaledBumpApprox n, mul_one]

/-- Whole-line total-variation monotonicity `TotVar(u₀Approx u₀ uPlus n) ≤ TotVar(u₀)`. -/
theorem totalVariationOn_u₀Approx_le {u₀ : ℝ → ℝ} (hu₀ : IsAdmissibleDatum u₀)
    {uPlus : ℝ} (huPlus_lim : Tendsto u₀ (𝓟 (approxContSet u₀ univ) ⊓ atTop) (𝓝 uPlus))
    (n : ℕ) :
    TauCeti.totalVariationOn volume ⊤ (u₀Approx u₀ uPlus n) ≤
      TauCeti.totalVariationOn volume ⊤ u₀ := by
  have huPlus_bd := mem_Icc_of_tendsto_approxContSet_atTop hu₀ huPlus_lim
  let φ : ℝ → ℝ := rescaledMollifier (normalizedRadialBump : ℝ → ℝ) (1 / ((n : ℝ) + 2))
  have hφ_nn : ∀ y : ℝ, 0 ≤ φ y :=
    rescaledMollifier_nonneg (bumpApprox_delta_pos n).le normalizedRadialBump_nonneg
  have hφ_norm : ∫⁻ t : ℝ, ‖φ t‖ₑ ∂volume = 1 := by
    have heq : (fun t : ℝ ↦ ‖φ t‖ₑ) = fun t ↦ ENNReal.ofReal (φ t) := by
      ext t; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hφ_nn t)]
    rw [heq, ← ofReal_integral_eq_lintegral_ofReal (integrable_rescaledBumpApprox n)
      (Eventually.of_forall hφ_nn), integral_rescaledBumpApprox n, ENNReal.ofReal_one]
  rw [u₀Approx_def, radialMollification_eq_convolution]
  have htv := totalVariationOn_convolution_le_of_integrable (integrable_rescaledBumpApprox n)
    (tailClamp_memLp_top hu₀ huPlus_bd ((n : ℝ) + 1))
  rw [hφ_norm, one_mul] at htv
  exact htv.trans (totalVariationOn_tailClamp_le hu₀ huPlus_lim ((n : ℝ) + 1))

/-- Every `u₀Approx u₀ uPlus n` is an admissible initial datum. -/
theorem isAdmissibleDatum_u₀Approx {u₀ : ℝ → ℝ} (hu₀ : IsAdmissibleDatum u₀)
    {uPlus : ℝ} (huPlus_lim : Tendsto u₀ (𝓟 (approxContSet u₀ univ) ⊓ atTop) (𝓝 uPlus))
    (n : ℕ) :
    IsAdmissibleDatum (u₀Approx u₀ uPlus n) := by
  have huPlus_bd := mem_Icc_of_tendsto_approxContSet_atTop hu₀ huPlus_lim
  have huTail_loc : LocallyIntegrable (tailClamp u₀ uPlus ((n : ℝ) + 1)) volume :=
    (tailClamp_memLp_top hu₀ huPlus_bd ((n : ℝ) + 1)).locallyIntegrable le_top
  have hcd : ContDiff ℝ ∞ (u₀Approx u₀ uPlus n) :=
    contDiff_radialMollification (bumpApprox_delta_pos n) bumpApprox_supp
      contDiff_normalizedRadialBump huTail_loc
  rw [isAdmissibleDatum_iff]
  exact ⟨hcd.continuous.aestronglyMeasurable,
    Eventually.of_forall (u₀Approx_bounds hu₀ huPlus_bd n),
    (totalVariationOn_u₀Approx_le hu₀ huPlus_lim n).trans_lt hu₀.totalVariation_lt_top⟩

/-- Local `L¹` convergence `u₀Approx u₀ uPlus n → u₀` on every compact interval `[-B, B]`. -/
theorem tendsto_setIntegral_abs_u₀Approx_sub {u₀ : ℝ → ℝ} (hu₀ : IsAdmissibleDatum u₀)
    (uPlus B : ℝ) :
    Tendsto (fun n ↦ ∫ y in Icc (-B) B, |u₀Approx u₀ uPlus n y - u₀ y|) atTop (𝓝 0) := by
  let u_cut : ℝ → ℝ := (Icc (-B - 1) (B + 1)).indicator u₀
  have hu_cut_int : Integrable u_cut volume :=
    ((hu₀.memLp_top.locallyIntegrable le_top).integrableOn_isCompact
      isCompact_Icc).integrable_indicator measurableSet_Icc
  let κ (n : ℕ) : ℝ → ℝ :=
    rescaledMollifier (normalizedRadialBump : ℝ → ℝ) (1 / ((n : ℝ) + 2))
  have hκ_conv :
      Tendsto (fun n ↦ ∫ y : ℝ, |(κ n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u_cut) y - u_cut y|)
        atTop (𝓝 0) := by
    refine tendsto_integral_abs_convolution_sub hu_cut_int
      (fun n y ↦ rescaledMollifier_nonneg (bumpApprox_delta_pos n).le
        normalizedRadialBump_nonneg y)
      integral_rescaledBumpApprox integrable_rescaledBumpApprox fun r hr ↦ ?_
    have hlim : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have h1 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      have heq : (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) =
          (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) ∘ (· + 1) := by
        ext n
        simp only [Function.comp_apply, one_div]
        congr 1
        push_cast
        ring
      rw [heq]
      exact h1.comp (tendsto_add_atTop_nat 1)
    filter_upwards [hlim.eventually (ge_mem_nhds hr)] with n hn t ht
    exact rescaledMollifier_eq_zero_of_le_norm (bumpApprox_delta_pos n) bumpApprox_supp
      (by simpa [Real.norm_eq_abs] using hn.trans ht)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt B
  have h_ev_le : ∀ᶠ n in atTop,
      ∫ y in Icc (-B) B, |u₀Approx u₀ uPlus n y - u₀ y| ≤
        ∫ y : ℝ, |(κ n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u_cut) y - u_cut y| := by
    rw [eventually_atTop]
    refine ⟨N₀, fun n hn ↦ ?_⟩
    have hn_gt : B < (n : ℝ) := hN₀.trans_le (Nat.cast_le.mpr hn)
    have hint_cut :
        Integrable (fun y : ℝ ↦ |(κ n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u_cut) y - u_cut y|)
          volume :=
      (((integrable_rescaledBumpApprox n).integrable_convolution
        (ContinuousLinearMap.lsmul ℝ ℝ) hu_cut_int).sub hu_cut_int).abs
    have h_eq_on : ∀ y ∈ Icc (-B) B,
        |u₀Approx u₀ uPlus n y - u₀ y| =
          |(κ n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u_cut) y - u_cut y| := by
      intro y hy
      have hy_cut : y ∈ Icc (-B - 1) (B + 1) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have hconv_eq : u₀Approx u₀ uPlus n y =
          (κ n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u_cut) y := by
        rw [u₀Approx_apply, radialMollification_apply, convolution_lsmul]
        simp only [smul_eq_mul]
        refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
        change tailClamp u₀ uPlus ((n : ℝ) + 1) (y - t) * κ n t = κ n t * u_cut (y - t)
        by_cases ht : (1 / ((n : ℝ) + 2)) ≤ |t|
        · have h0 : κ n t = 0 := rescaledMollifier_eq_zero_of_le_norm (bumpApprox_delta_pos n)
            bumpApprox_supp (by simpa [Real.norm_eq_abs] using ht)
          rw [h0, mul_zero, zero_mul]
        · push Not at ht
          have hδ_lt_one : 1 / ((n : ℝ) + 2) < 1 := by
            rw [div_lt_one (by positivity)]; linarith
          have ht_abs : |t| < 1 := ht.trans hδ_lt_one
          have h1 : -B - 1 ≤ y - t := by linarith [hy.1, (abs_lt.mp ht_abs).2]
          have h2 : y - t ≤ B + 1 := by linarith [hy.2, (abs_lt.mp ht_abs).1]
          have h3 : y - t < (n : ℝ) + 1 := by linarith
          rw [tailClamp_apply, ite_eq_left_iff.mpr fun hn ↦ absurd h3 hn, mul_comm]
          congr 1
          dsimp [u_cut]
          exact (Set.indicator_of_mem (show y - t ∈ Icc (-B - 1) (B + 1) from ⟨h1, h2⟩) u₀).symm
      have hu_cut_y : u_cut y = u₀ y := Set.indicator_of_mem hy_cut u₀
      rw [hconv_eq, hu_cut_y]
    calc ∫ y in Icc (-B) B, |u₀Approx u₀ uPlus n y - u₀ y|
        = ∫ y in Icc (-B) B,
            |(κ n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u_cut) y - u_cut y| :=
          setIntegral_congr_fun measurableSet_Icc h_eq_on
      _ ≤ ∫ y : ℝ, |(κ n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u_cut) y - u_cut y| :=
          setIntegral_le_integral hint_cut (Eventually.of_forall fun _ ↦ abs_nonneg _)
  exact squeeze_zero' (Eventually.of_forall fun _ ↦
    integral_nonneg fun _ ↦ abs_nonneg _) h_ev_le hκ_conv

/-- Uniform tail approximation outside a large interval `[-B, B]` when `u₀` has approximate
asymptotic limits `uMinus` at `-∞` and `uPlus` at `+∞`. -/
theorem exists_tail_close_u₀Approx {u₀ : ℝ → ℝ} (hu₀ : IsAdmissibleDatum u₀)
    {uMinus uPlus : ℝ}
    (huMinus_lim : Tendsto u₀ (𝓟 (approxContSet u₀ univ) ⊓ atBot) (𝓝 uMinus))
    (huPlus_lim : Tendsto u₀ (𝓟 (approxContSet u₀ univ) ⊓ atTop) (𝓝 uPlus))
    {γ : ℝ} (hγ : 0 < γ) :
    ∃ B ≥ 0, ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ∀ᵐ y : ℝ ∂volume, y ∉ Icc (-B) B → |u₀Approx u₀ uPlus n y - u₀ y| ≤ γ := by
  have hmem_m := huMinus_lim (Metric.closedBall_mem_nhds uMinus (half_pos hγ))
  rw [inf_comm, Filter.mem_map, Filter.mem_inf_principal, Filter.mem_atBot_sets] at hmem_m
  obtain ⟨M₁, hM₁⟩ := hmem_m
  have hmem_p := huPlus_lim (Metric.closedBall_mem_nhds uPlus (half_pos hγ))
  rw [inf_comm, Filter.mem_map, Filter.mem_inf_principal, Filter.mem_atTop_sets] at hmem_p
  obtain ⟨M₂, hM₂⟩ := hmem_p
  have hnull : volume (univ \ approxContSet u₀ univ) = 0 :=
    hu₀.aestronglyMeasurable.aemeasurable.measure_diff_approxContSet_eq_zero univ
  have hae_S : ∀ᵐ z : ℝ ∂volume, z ∈ approxContSet u₀ univ := by
    rw [ae_iff]
    exact measure_mono_null (show {z : ℝ | z ∉ approxContSet u₀ univ} ⊆
      univ \ approxContSet u₀ univ from fun z hz ↦ ⟨mem_univ _, hz⟩) hnull
  have hae_m : ∀ᵐ z : ℝ ∂volume, z ≤ M₁ → |u₀ z - uMinus| ≤ γ / 2 :=
    hae_S.mono fun z hz hle ↦ by simpa [Metric.mem_closedBall, Real.dist_eq] using hM₁ z hle hz
  have hae_p : ∀ᵐ z : ℝ ∂volume, M₂ ≤ z → |u₀ z - uPlus| ≤ γ / 2 :=
    hae_S.mono fun z hz hge ↦ by simpa [Metric.mem_closedBall, Real.dist_eq] using hM₂ z hge hz
  let M₁' : ℝ := min 0 M₁
  let B : ℝ := max 1 (max (-M₁' + 1) (M₂ + 1))
  have hB_ge_zero : 0 ≤ B := le_trans zero_le_one (le_max_left _ _)
  have hB_m : -B ≤ M₁' - 1 := by
    have h1 : -M₁' + 1 ≤ B := (le_max_left _ _).trans (le_max_right _ _)
    linarith
  have hB_p : M₂ + 1 ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨B, hB_ge_zero, 0, fun n _ ↦ ?_⟩
  let δ : ℝ := 1 / ((n : ℝ) + 2)
  let uTail : ℝ → ℝ := tailClamp u₀ uPlus ((n : ℝ) + 1)
  let φ : ℝ → ℝ := rescaledMollifier (normalizedRadialBump : ℝ → ℝ) δ
  have hδ : 0 < δ := bumpApprox_delta_pos n
  have hδ_lt_one : δ < 1 := by dsimp [δ]; rw [div_lt_one (by positivity)]; linarith
  have hφ_nn : ∀ t : ℝ, 0 ≤ φ t := rescaledMollifier_nonneg hδ.le normalizedRadialBump_nonneg
  have hφ_int : ∫ t : ℝ, φ t = 1 := integral_rescaledBumpApprox n
  have hφ_meas : Integrable φ volume := integrable_rescaledBumpApprox n
  have huPlus_bd := mem_Icc_of_tendsto_approxContSet_atTop hu₀ huPlus_lim
  have huTail_loc : LocallyIntegrable uTail volume :=
    (tailClamp_memLp_top hu₀ huPlus_bd ((n : ℝ) + 1)).locallyIntegrable le_top
  have hleft : ∀ y : ℝ, y < -B → |u₀Approx u₀ uPlus n y - uMinus| ≤ γ / 2 := fun y hy ↦ by
    have hqmp := (Measure.measurePreserving_sub_left volume y).quasiMeasurePreserving
    have hint1 : Integrable (fun t : ℝ ↦ uTail (y - t) * φ t) volume :=
      integrable_mul_rescaledMollifier_of_locallyIntegrable hδ
        (contDiff_normalizedRadialBump (n := 0)).continuous bumpApprox_supp huTail_loc y
    have hint_diff : Integrable (fun t : ℝ ↦ (uTail (y - t) - uMinus) * φ t) volume := by
      have heq : (fun t : ℝ ↦ (uTail (y - t) - uMinus) * φ t) =
          fun t ↦ uTail (y - t) * φ t - uMinus * φ t := by ext t; ring
      rw [heq]; exact hint1.sub (hφ_meas.const_mul uMinus)
    have h_eq : u₀Approx u₀ uPlus n y - uMinus = ∫ t : ℝ, (uTail (y - t) - uMinus) * φ t := by
      rw [u₀Approx_apply, radialMollification_apply]
      change (∫ t : ℝ, uTail (y - t) * φ t) - uMinus = _
      have hm : uMinus = ∫ t : ℝ, uMinus * φ t := by rw [integral_const_mul, hφ_int, mul_one]
      conv_lhs => rhs; rw [hm]
      rw [← integral_sub hint1 (hφ_meas.const_mul uMinus)]
      refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_); ring
    rw [h_eq, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (integral_mono_ae hint_diff.norm (hφ_meas.const_mul (γ / 2)) ?_).trans_eq ?_
    · filter_upwards [hqmp.ae hae_m] with t ht
      by_cases htd : δ ≤ |t|
      · have h0 : φ t = 0 := rescaledMollifier_eq_zero_of_le_norm hδ bumpApprox_supp
          (by simpa [Real.norm_eq_abs] using htd)
        simp [h0]
      · push Not at htd
        have ht_abs : |t| < 1 := htd.trans hδ_lt_one
        have hy_lt : y - t < M₁' := by linarith [(abs_lt.mp ht_abs).1]
        have hy_m1 : y - t ≤ M₁ := hy_lt.le.trans (min_le_right 0 M₁)
        have hy_neg : y - t < (n : ℝ) + 1 :=
          hy_lt.trans_le ((min_le_left 0 M₁).trans (by positivity))
        have huTail_eq : uTail (y - t) = u₀ (y - t) := by
          dsimp [uTail]; rw [tailClamp_apply, ite_eq_left_iff.mpr fun hn ↦ absurd hy_neg hn]
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ_nn t), huTail_eq, mul_comm]
        exact (mul_le_mul_of_nonneg_left (ht hy_m1) (hφ_nn t)).trans_eq (mul_comm _ _)
    · rw [integral_const_mul, hφ_int, mul_one]
  have hright : ∀ y : ℝ, B < y → |u₀Approx u₀ uPlus n y - uPlus| ≤ γ / 2 := fun y hy ↦ by
    have hqmp := (Measure.measurePreserving_sub_left volume y).quasiMeasurePreserving
    have hint1 : Integrable (fun t : ℝ ↦ uTail (y - t) * φ t) volume :=
      integrable_mul_rescaledMollifier_of_locallyIntegrable hδ
        (contDiff_normalizedRadialBump (n := 0)).continuous bumpApprox_supp huTail_loc y
    have hint_diff : Integrable (fun t : ℝ ↦ (uTail (y - t) - uPlus) * φ t) volume := by
      have heq : (fun t : ℝ ↦ (uTail (y - t) - uPlus) * φ t) =
          fun t ↦ uTail (y - t) * φ t - uPlus * φ t := by ext t; ring
      rw [heq]; exact hint1.sub (hφ_meas.const_mul uPlus)
    have h_eq : u₀Approx u₀ uPlus n y - uPlus = ∫ t : ℝ, (uTail (y - t) - uPlus) * φ t := by
      rw [u₀Approx_apply, radialMollification_apply]
      change (∫ t : ℝ, uTail (y - t) * φ t) - uPlus = _
      have hp : uPlus = ∫ t : ℝ, uPlus * φ t := by rw [integral_const_mul, hφ_int, mul_one]
      conv_lhs => rhs; rw [hp]
      rw [← integral_sub hint1 (hφ_meas.const_mul uPlus)]
      refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_); ring
    rw [h_eq, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (integral_mono_ae hint_diff.norm (hφ_meas.const_mul (γ / 2)) ?_).trans_eq ?_
    · filter_upwards [hqmp.ae hae_p] with t ht
      by_cases htd : δ ≤ |t|
      · have h0 : φ t = 0 := rescaledMollifier_eq_zero_of_le_norm hδ bumpApprox_supp
          (by simpa [Real.norm_eq_abs] using htd)
        simp [h0]
      · push Not at htd
        have ht_abs : |t| < 1 := htd.trans hδ_lt_one
        have hy_gt : M₂ ≤ y - t := by linarith [(abs_lt.mp ht_abs).2]
        have hbd : |uTail (y - t) - uPlus| ≤ γ / 2 := by
          dsimp [uTail]; rw [tailClamp_apply]
          split_ifs
          · exact ht hy_gt
          · rw [sub_self, abs_zero]; exact (half_pos hγ).le
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ_nn t), mul_comm]
        exact (mul_le_mul_of_nonneg_left hbd (hφ_nn t)).trans_eq (mul_comm _ _)
    · rw [integral_const_mul, hφ_int, mul_one]
  filter_upwards [hae_m, hae_p] with y hm hp hy_not
  rw [mem_Icc, not_and_or, not_le, not_le] at hy_not
  rcases hy_not with hlt | hgt
  · have hm_y : |u₀ y - uMinus| ≤ γ / 2 := hm (by linarith [hB_m, min_le_right 0 M₁])
    calc |u₀Approx u₀ uPlus n y - u₀ y|
        ≤ |u₀Approx u₀ uPlus n y - uMinus| + |uMinus - u₀ y| := abs_sub_le _ _ _
      _ = |u₀Approx u₀ uPlus n y - uMinus| + |u₀ y - uMinus| := by rw [abs_sub_comm uMinus]
      _ ≤ γ / 2 + γ / 2 := add_le_add (hleft y hlt) hm_y
      _ = γ := add_halves γ
  · have hp_y : |u₀ y - uPlus| ≤ γ / 2 := hp (by linarith [hB_p])
    calc |u₀Approx u₀ uPlus n y - u₀ y|
        ≤ |u₀Approx u₀ uPlus n y - uPlus| + |uPlus - u₀ y| := abs_sub_le _ _ _
      _ = |u₀Approx u₀ uPlus n y - uPlus| + |u₀ y - uPlus| := by rw [abs_sub_comm uPlus]
      _ ≤ γ / 2 + γ / 2 := add_le_add (hright y hgt) hp_y
      _ = γ := add_halves γ

private lemma integrable_nonlocalKernel_of_integrable {ε : ℝ} (hε : 0 < ε) {η : ℝ → ℝ}
    (hη : Integrable η volume) :
    Integrable (nonlocalKernel ε η) volume := by
  have heq : nonlocalKernel ε η = fun x ↦ (1 / ε) * η (ε⁻¹ * x) := by
    ext x; simp [nonlocalKernel_apply, div_eq_inv_mul]
  rw [heq]
  exact (hη.comp_mul_left' (inv_ne_zero hε.ne')).const_mul (1 / ε)

private lemma memLp_top_nonlocalConv {ε : ℝ} (hε : 0 < ε) {η u : ℝ → ℝ}
    (hη_int : Integrable η volume) (hu : MemLp u ⊤ volume) :
    MemLp (nonlocalConv ε η u) ⊤ volume := by
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  have hk_int := integrable_nonlocalKernel_of_integrable hε hη_int
  have heq : nonlocalConv ε η u = nonlocalKernel ε η ⋆[L, volume] u := by
    ext x; exact nonlocalConv_eq_convolution ε η u x
  rw [heq]
  let C : ℝ := (eLpNorm u ⊤ volume).toReal
  have hC_nn : 0 ≤ C := ENNReal.toReal_nonneg
  have hu_bd : ∀ᵐ z : ℝ ∂volume, |u z| ≤ C := by
    filter_upwards [ae_le_eLpNormEssSup (f := u) (μ := volume)] with z hz
    have hle : ‖u z‖ₑ ≤ eLpNorm u ⊤ volume := hz.trans eLpNormEssSup_le_eLpNorm_top
    rw [Real.eNorm_eq_ofReal_abs] at hle
    exact (ENNReal.ofReal_le_iff_le_toReal hu.eLpNorm_lt_top.ne).mp hle
  have hmeas : AEStronglyMeasurable (nonlocalKernel ε η ⋆[L, volume] u) volume :=
    hk_int.aestronglyMeasurable.convolution L hu.aestronglyMeasurable
  refine memLp_top_of_bound hmeas ((∫ t : ℝ, |nonlocalKernel ε η t|) * C) ?_
  filter_upwards with x
  have hqmp := (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving
  have hu_sub_meas : AEStronglyMeasurable (fun y ↦ u (x - y)) volume :=
    hu.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp
  have hint_prod : Integrable (fun y ↦ nonlocalKernel ε η y * u (x - y)) volume := by
    refine (hk_int.norm.const_mul C).mono' (hk_int.aestronglyMeasurable.mul hu_sub_meas) ?_
    filter_upwards [hqmp.ae hu_bd] with y hy
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left hy (abs_nonneg _)).trans_eq (mul_comm _ _)
  rw [convolution_lsmul]
  simp only [smul_eq_mul]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono_ae hint_prod.norm (hk_int.norm.mul_const C) ?_).trans_eq
    (integral_mul_const C _)
  filter_upwards [hqmp.ae hu_bd] with y hy
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left hy (abs_nonneg _)

private lemma nonlocalKernel_smoothedKernel_eq_conv {ε : ℝ} (hε : 0 < ε)
    {η : ℝ → ℝ} (k : ℕ) :
    nonlocalKernel ε (smoothedKernel η k) =
      nonlocalKernel ε (oneSidedBump k) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        nonlocalKernel ε η := by
  ext x
  rw [nonlocalKernel_apply, smoothedKernel_apply, convolution_lsmul, convolution_lsmul]
  simp only [smul_eq_mul, nonlocalKernel_apply]
  have hf_eq : (fun z : ℝ ↦ (1 / ε) * oneSidedBump k (z / ε) * ((1 / ε) * η ((x - z) / ε))) =
      fun z : ℝ ↦ (1 / ε) * (oneSidedBump k (ε⁻¹ * z) * ((1 / ε) * η (x / ε - ε⁻¹ * z))) := by
    ext z
    have hsub : (x - z) / ε = x / ε - ε⁻¹ * z := by ring
    simp only [hsub, div_eq_inv_mul]
    ring
  rw [hf_eq, integral_const_mul,
    MeasureTheory.Measure.integral_comp_mul_left
      (fun y : ℝ ↦ oneSidedBump k y * ((1 / ε) * η (x / ε - y))) ε⁻¹]
  have heq2 : (fun y : ℝ ↦ oneSidedBump k y * ((1 / ε) * η (x / ε - y))) =
      fun y : ℝ ↦ (1 / ε) * (oneSidedBump k y * η (x / ε - y)) := funext fun _ ↦ by ring
  rw [heq2, integral_const_mul, inv_inv, abs_of_pos hε, smul_eq_mul]
  have hcancel : (1 / ε) * (ε * ((1 / ε) * ∫ y : ℝ, oneSidedBump k y * η (x / ε - y))) =
      (1 / ε) * ∫ y : ℝ, oneSidedBump k y * η (x / ε - y) := by
    field_simp
  exact hcancel.symm

private lemma convolution_lsmul_assoc_of_integrable_of_ae_norm_le
    {f g h : ℝ → ℝ} (hf : Integrable f volume) (hg : Integrable g volume)
    (hh : AEStronglyMeasurable h volume) {C : ℝ} (hh_bd : ∀ᵐ z : ℝ ∂volume, ‖h z‖ ≤ C) :
    (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h =
      f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        (g ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h) := by
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  ext x
  simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  have hfg_int : Integrable (fun p : ℝ × ℝ ↦ f p.2 * g (p.1 - p.2)) (volume.prod volume) := by
    simpa [L, ContinuousLinearMap.lsmul_apply, smul_eq_mul] using hf.convolution_integrand L hg
  have hqmp : QuasiMeasurePreserving (fun p : ℝ × ℝ ↦ x - p.1) (volume.prod volume) volume :=
    (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.comp
      (Measure.quasiMeasurePreserving_fst (μ := volume) (ν := volume))
  have h_prod_int : Integrable (fun p : ℝ × ℝ ↦ f p.2 * g (p.1 - p.2) * h (x - p.1))
      (volume.prod volume) := by
    refine (hfg_int.norm.const_mul (max C 0)).mono'
      (hfg_int.aestronglyMeasurable.mul (hh.comp_quasiMeasurePreserving hqmp)) ?_
    filter_upwards [hqmp.ae hh_bd] with p hp
    rw [norm_mul, mul_comm (max C 0)]
    exact mul_le_mul_of_nonneg_left (hp.trans (le_max_left C 0)) (norm_nonneg _)
  have hinner : ∀ s : ℝ,
      ∫ t : ℝ, f s * g (t - s) * h (x - t) = f s * ∫ u : ℝ, g u * h ((x - s) - u) := by
    intro s
    rw [← integral_add_right_eq_self (fun t ↦ f s * g (t - s) * h (x - t)) s]
    have heq : (fun u : ℝ ↦ f s * g (u + s - s) * h (x - (u + s))) =
        fun u : ℝ ↦ f s * (g u * h ((x - s) - u)) := by
      ext u
      rw [add_sub_cancel_right, show x - (u + s) = (x - s) - u by ring, mul_assoc]
    rw [heq, integral_const_mul]
  simp_rw [← integral_mul_const]
  rw [integral_integral_swap h_prod_int]
  exact integral_congr_ae (Eventually.of_forall hinner)

/-- `t = 0` total-variation upper semicontinuity for the double regularization
`(u₀Approx u₀ uPlus n) * (ηApprox η n)_ε` (`\S\ref{ss:app}`):
`\limsup_{n → ∞} TotVar((u₀Approx * (ηApprox)_ε)) ≤ TotVar(u₀ * η_ε)`. -/
theorem limsup_totalVariationOn_nonlocalConv_approx_le {ε : ℝ} (hε : 0 < ε)
    {η : ℝ → ℝ} (hη : IsAdmissibleKernel η)
    {u₀ : ℝ → ℝ} (hu₀ : IsAdmissibleDatum u₀)
    {uPlus : ℝ} (huPlus_bd : 0 ≤ uPlus ∧ uPlus ≤ 1)
    (huPlus_lim : Tendsto u₀ (𝓟 (approxContSet u₀ univ) ⊓ atTop) (𝓝 uPlus)) :
    Filter.limsup (fun n : ℕ ↦
      TauCeti.totalVariationOn volume ⊤
        (nonlocalConv ε (ηApprox η n) (u₀Approx u₀ uPlus n))) atTop ≤
      TauCeti.totalVariationOn volume ⊤ (nonlocalConv ε η u₀) := by
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  let k (n : ℕ) : ℕ := n + ηApproxOffset η
  let c (n : ℕ) : ℝ := smoothedKernelMass η (k n)
  let g (n : ℕ) : ℝ → ℝ := smoothedKernel η (k n)
  let r (n : ℕ) : ℝ → ℝ := (Ici (0 : ℝ)).indicator (fun x ↦ (c n)⁻¹ * g n x)
  have hu₀_bd : ∀ᵐ z : ℝ ∂volume, ‖u₀ z‖ ≤ 1 := hu₀.ae_bounds.mono fun z hz ↦ by
    rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith, by linarith⟩
  have hstep : ∀ n : ℕ,
      TauCeti.totalVariationOn volume ⊤ (nonlocalConv ε (ηApprox η n) (u₀Approx u₀ uPlus n)) ≤
        ENNReal.ofReal (c n)⁻¹ * TauCeti.totalVariationOn volume ⊤ (nonlocalConv ε η u₀) +
          ENNReal.ofReal ((c n)⁻¹ * (1 - c n)) * TauCeti.totalVariationOn volume ⊤ u₀ +
          TauCeti.totalVariationOn volume ⊤
            (fun x ↦ tailClamp u₀ uPlus ((n : ℝ) + 1) x - u₀ x) := by
    intro n
    let φ : ℝ → ℝ := rescaledMollifier (normalizedRadialBump : ℝ → ℝ) (1 / ((n : ℝ) + 2))
    let uTail : ℝ → ℝ := tailClamp u₀ uPlus ((n : ℝ) + 1)
    let ηn : ℝ → ℝ := ηApprox η n
    have hηn : IsAdmissibleKernel ηn := isAdmissibleKernel_ηApprox hη n
    have hφ_int : Integrable φ volume := integrable_rescaledBumpApprox n
    have hk_ηn_int : Integrable (nonlocalKernel ε ηn) volume := hηn.integrable_nonlocalKernel hε
    have huTail_memLp : MemLp uTail ⊤ volume := tailClamp_memLp_top hu₀ huPlus_bd ((n : ℝ) + 1)
    have huTail_bd : ∀ᵐ z : ℝ ∂volume, ‖uTail z‖ ≤ 1 :=
      (tailClamp_ae_bounds hu₀.ae_bounds huPlus_bd ((n : ℝ) + 1)).mono fun z hz ↦ by
        rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith, by linarith⟩
    have h_assoc1 :
        nonlocalConv ε ηn (u₀Approx u₀ uPlus n) =
          φ ⋆[L, volume] (nonlocalConv ε ηn uTail) := by
      have hconv_u : nonlocalConv ε ηn (u₀Approx u₀ uPlus n) =
          nonlocalKernel ε ηn ⋆[L, volume] (φ ⋆[L, volume] uTail) := by
        ext x
        rw [nonlocalConv_eq_convolution, u₀Approx_def, radialMollification_eq_convolution]
      have hconv_rhs : φ ⋆[L, volume] (nonlocalConv ε ηn uTail) =
          φ ⋆[L, volume] (nonlocalKernel ε ηn ⋆[L, volume] uTail) := by
        congr 1; ext x; exact nonlocalConv_eq_convolution ε ηn uTail x
      have hswap : nonlocalKernel ε ηn ⋆[L, volume] φ = φ ⋆[L, volume] nonlocalKernel ε ηn := by
        ext x
        rw [convolution_lsmul_swap, convolution_lsmul]
        simp only [smul_eq_mul]
        exact integral_congr_ae (Eventually.of_forall fun y ↦ mul_comm _ _)
      rw [hconv_u, hconv_rhs,
        ← convolution_lsmul_assoc_of_integrable_of_ae_norm_le hk_ηn_int hφ_int
          huTail_memLp.aestronglyMeasurable huTail_bd,
        hswap,
        convolution_lsmul_assoc_of_integrable_of_ae_norm_le hφ_int hk_ηn_int
          huTail_memLp.aestronglyMeasurable huTail_bd]
    have hφ_enorm : (∫⁻ t : ℝ, ‖φ t‖ₑ ∂volume) = 1 := by
      have hφ_nn : ∀ t, 0 ≤ φ t :=
        rescaledMollifier_nonneg (bumpApprox_delta_pos n).le normalizedRadialBump_nonneg
      have heq : (fun t : ℝ ↦ ‖φ t‖ₑ) = fun t ↦ ENNReal.ofReal (φ t) := by
        ext t; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hφ_nn t)]
      rw [heq, ← ofReal_integral_eq_lintegral_ofReal hφ_int (Eventually.of_forall hφ_nn),
        integral_rescaledBumpApprox n, ENNReal.ofReal_one]
    have h1 : TauCeti.totalVariationOn volume ⊤ (nonlocalConv ε ηn (u₀Approx u₀ uPlus n)) ≤
        TauCeti.totalVariationOn volume ⊤ (nonlocalConv ε ηn uTail) := by
      rw [h_assoc1]
      simpa [hφ_enorm] using totalVariationOn_convolution_le_of_integrable hφ_int
        (memLp_top_nonlocalConv hε hηn.integrable huTail_memLp)
    have hconv_split : nonlocalConv ε ηn uTail =
        nonlocalConv ε ηn u₀ + nonlocalConv ε ηn (fun x ↦ uTail x - u₀ x) := by
      ext x
      have hint_u0 : Integrable (fun y ↦ nonlocalKernel ε ηn (x - y) * u₀ y) volume := by
        refine (hk_ηn_int.comp_sub_left x).norm.mono'
          ((hk_ηn_int.comp_sub_left x).aestronglyMeasurable.mul hu₀.aestronglyMeasurable) ?_
        filter_upwards [hu₀_bd] with y hy
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_of_le_one_right (abs_nonneg _) hy
      have hint_diff :
          Integrable (fun y ↦ nonlocalKernel ε ηn (x - y) * (uTail y - u₀ y)) volume := by
        have hsub_bd : ∀ᵐ y : ℝ ∂volume, |uTail y - u₀ y| ≤ 2 := by
          filter_upwards [huTail_bd, hu₀_bd] with y hy1 hy2
          rw [Real.norm_eq_abs] at hy1 hy2
          exact (abs_sub _ _).trans (by linarith)
        refine ((hk_ηn_int.comp_sub_left x).norm.const_mul 2).mono'
          ((hk_ηn_int.comp_sub_left x).aestronglyMeasurable.mul
            (huTail_memLp.aestronglyMeasurable.sub hu₀.aestronglyMeasurable)) ?_
        filter_upwards [hsub_bd] with y hy
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact (mul_le_mul_of_nonneg_left hy (abs_nonneg _)).trans_eq (mul_comm _ _)
      simp only [Pi.add_apply, nonlocalConv_apply]
      rw [← integral_add hint_u0 hint_diff]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_); ring
    have h2 : TauCeti.totalVariationOn volume ⊤ (nonlocalConv ε ηn uTail) ≤
        TauCeti.totalVariationOn volume ⊤ (nonlocalConv ε ηn u₀) +
          TauCeti.totalVariationOn volume ⊤ (fun x ↦ uTail x - u₀ x) := by
      rw [hconv_split]
      have hloc_u0 :
          LocallyIntegrableOn (nonlocalConv ε ηn u₀) (⊤ : TopologicalSpace.Opens ℝ) volume :=
        ((memLp_top_nonlocalConv hε hηn.integrable hu₀.memLp_top).locallyIntegrable le_top
          ).locallyIntegrableOn _
      exact (TauCeti.totalVariationOn_add_le hloc_u0).trans
        (add_le_add le_rfl (totalVariationOn_nonlocalConv_le_of_admissible hε hηn
          (huTail_memLp.sub hu₀.memLp_top)))
    have hc_pos : 0 < c n := by linarith [one_half_le_smoothedKernelMass hη n]
    have hg_int : Integrable (g n) volume := integrable_smoothedKernel hη (k n)
    have hr_int : Integrable (r n) volume := (hg_int.const_mul (c n)⁻¹).indicator measurableSet_Ici
    have hηn_split : ∀ x : ℝ, ηn x = (c n)⁻¹ * g n x - r n x := fun x ↦ by
      dsimp [ηn, r, c, g, k]
      rw [ηApprox_apply]
      by_cases hx : x < 0
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hx h),
          Set.indicator_of_notMem (notMem_Ici.mpr hx), sub_zero]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx),
          Set.indicator_of_mem (mem_Ici.mpr (not_lt.mp hx)), sub_self]
    have hconv_ηn : nonlocalConv ε ηn u₀ =
        ((c n)⁻¹ • nonlocalConv ε (g n) u₀) + (-nonlocalConv ε (r n) u₀) := by
      ext x
      have hk_g_int := integrable_nonlocalKernel_of_integrable hε (hg_int.const_mul (c n)⁻¹)
      have hk_r_int := integrable_nonlocalKernel_of_integrable hε hr_int
      have hint_g : Integrable (fun y ↦ nonlocalKernel ε (fun z ↦ (c n)⁻¹ * g n z) (x - y) * u₀ y)
          volume := by
        refine (hk_g_int.comp_sub_left x).norm.mono'
          ((hk_g_int.comp_sub_left x).aestronglyMeasurable.mul hu₀.aestronglyMeasurable) ?_
        filter_upwards [hu₀_bd] with y hy
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_of_le_one_right (abs_nonneg _) hy
      have hint_r : Integrable (fun y ↦ nonlocalKernel ε (r n) (x - y) * u₀ y) volume := by
        refine (hk_r_int.comp_sub_left x).norm.mono'
          ((hk_r_int.comp_sub_left x).aestronglyMeasurable.mul hu₀.aestronglyMeasurable) ?_
        filter_upwards [hu₀_bd] with y hy
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_of_le_one_right (abs_nonneg _) hy
      simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, nonlocalConv_apply]
      have h_integrand :
          (fun y : ℝ ↦ nonlocalKernel ε ηn (x - y) * u₀ y) =
            fun y : ℝ ↦ nonlocalKernel ε (fun z ↦ (c n)⁻¹ * g n z) (x - y) * u₀ y -
              nonlocalKernel ε (r n) (x - y) * u₀ y := by
        ext y; simp only [nonlocalKernel_apply, hηn_split]; ring
      rw [h_integrand, integral_sub hint_g hint_r]
      have h_scale :
          (∫ y : ℝ, nonlocalKernel ε (fun z ↦ (c n)⁻¹ * g n z) (x - y) * u₀ y) =
            (c n)⁻¹ * ∫ y : ℝ, nonlocalKernel ε (g n) (x - y) * u₀ y := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
        simp only [nonlocalKernel_apply]; ring
      rw [h_scale, sub_eq_add_neg]
    have hg_conv_assoc : nonlocalConv ε (g n) u₀ =
        nonlocalKernel ε (oneSidedBump (k n)) ⋆[L, volume] (nonlocalConv ε η u₀) := by
      have h1 : nonlocalConv ε (g n) u₀ = nonlocalKernel ε (g n) ⋆[L, volume] u₀ := by
        ext x; exact nonlocalConv_eq_convolution ε (g n) u₀ x
      have h2 : nonlocalConv ε η u₀ = nonlocalKernel ε η ⋆[L, volume] u₀ := by
        ext x; exact nonlocalConv_eq_convolution ε η u₀ x
      rw [h1, h2, nonlocalKernel_smoothedKernel_eq_conv hε (k n)]
      exact convolution_lsmul_assoc_of_integrable_of_ae_norm_le
        (integrable_nonlocalKernel_of_integrable hε (integrable_oneSidedBump (k n)))
        (hη.integrable_nonlocalKernel hε) hu₀.aestronglyMeasurable hu₀_bd
    have hbump_enorm : (∫⁻ t : ℝ, ‖nonlocalKernel ε (oneSidedBump (k n)) t‖ₑ ∂volume) = 1 := by
      have hnn : ∀ t : ℝ, 0 ≤ nonlocalKernel ε (oneSidedBump (k n)) t := fun t ↦ by
        rw [nonlocalKernel_apply]
        exact mul_nonneg (one_div_nonneg.mpr hε.le) (oneSidedBump_nonneg (k n) (t / ε))
      have hk_int := integrable_nonlocalKernel_of_integrable hε (integrable_oneSidedBump (k n))
      have hint1 : ∫ t : ℝ, nonlocalKernel ε (oneSidedBump (k n)) t = 1 := by
        have heq : nonlocalKernel ε (oneSidedBump (k n)) =
            fun t ↦ (1 / ε) * oneSidedBump (k n) (ε⁻¹ * t) := by
          ext t; simp [nonlocalKernel_apply, div_eq_inv_mul]
        rw [heq, integral_const_mul,
          MeasureTheory.Measure.integral_comp_mul_left (oneSidedBump (k n)) ε⁻¹,
          inv_inv, abs_of_pos hε, smul_eq_mul, one_div, ← mul_assoc, inv_mul_cancel₀ hε.ne',
          one_mul, integral_oneSidedBump (k n)]
      have heq : (fun t : ℝ ↦ ‖nonlocalKernel ε (oneSidedBump (k n)) t‖ₑ) =
          fun t ↦ ENNReal.ofReal (nonlocalKernel ε (oneSidedBump (k n)) t) := by
        ext t; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hnn t)]
      rw [heq, ← ofReal_integral_eq_lintegral_ofReal hk_int (Eventually.of_forall hnn),
        hint1, ENNReal.ofReal_one]
    have htv_g : TauCeti.totalVariationOn volume ⊤ (nonlocalConv ε (g n) u₀) ≤
        TauCeti.totalVariationOn volume ⊤ (nonlocalConv ε η u₀) := by
      rw [hg_conv_assoc]
      have htv0 := totalVariationOn_convolution_le_of_integrable
        (integrable_nonlocalKernel_of_integrable hε (integrable_oneSidedBump (k n)))
        (memLp_top_nonlocalConv hε hη.integrable hu₀.memLp_top)
      rw [hbump_enorm, one_mul] at htv0
      exact htv0
    have hr_enorm :
        (∫⁻ t : ℝ, ‖r n t‖ₑ ∂volume) = ENNReal.ofReal ((c n)⁻¹ * (1 - c n)) := by
      have hr_nn : ∀ t : ℝ, 0 ≤ r n t := fun t ↦
        Set.indicator_nonneg (fun _ _ ↦ mul_nonneg (inv_nonneg.mpr hc_pos.le)
          (smoothedKernel_nonneg hη (k n) _)) t
      have heq : (fun t : ℝ ↦ ‖r n t‖ₑ) = fun t ↦ ENNReal.ofReal (r n t) := by
        ext t; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hr_nn t)]
      rw [heq, ← ofReal_integral_eq_lintegral_ofReal hr_int (Eventually.of_forall hr_nn)]
      congr 1
      have hsplit_int :
          (∫ x in Iio (0 : ℝ), g n x) + (∫ x in Ici (0 : ℝ), g n x) = ∫ x : ℝ, g n x := by
        have hcomp : (Iio (0 : ℝ))ᶜ = Ici (0 : ℝ) := by ext x; simp
        rw [← hcomp]
        exact integral_add_compl (measurableSet_Iio : MeasurableSet (Iio (0 : ℝ))) hg_int
      have hIci : ∫ x in Ici (0 : ℝ), g n x = 1 - c n := by
        have h1 : ∫ x : ℝ, g n x = 1 := integral_smoothedKernel hη (k n)
        have h2 : ∫ x in Iio (0 : ℝ), g n x = c n := rfl
        rw [h1, h2] at hsplit_int
        linarith
      dsimp [r]
      rw [integral_indicator measurableSet_Ici, integral_const_mul, hIci]
    have h3 : TauCeti.totalVariationOn volume ⊤ (nonlocalConv ε ηn u₀) ≤
        ENNReal.ofReal (c n)⁻¹ * TauCeti.totalVariationOn volume ⊤ (nonlocalConv ε η u₀) +
          ENNReal.ofReal ((c n)⁻¹ * (1 - c n)) * TauCeti.totalVariationOn volume ⊤ u₀ := by
      rw [hconv_ηn]
      have hloc_cg : LocallyIntegrableOn ((c n)⁻¹ • nonlocalConv ε (g n) u₀)
          (⊤ : TopologicalSpace.Opens ℝ) volume :=
        (((memLp_top_nonlocalConv hε hg_int hu₀.memLp_top).const_smul (c n)⁻¹).locallyIntegrable
          le_top).locallyIntegrableOn _
      refine (TauCeti.totalVariationOn_add_le hloc_cg).trans ?_
      rw [TauCeti.totalVariationOn_smul_of_nonneg (inv_nonneg.mpr hc_pos.le),
        TauCeti.totalVariationOn_neg]
      refine add_le_add ?_ ?_
      · exact mul_le_mul_of_nonneg_left htv_g zero_le
      · rw [← hr_enorm]
        exact totalVariationOn_nonlocalConv_le hε hr_int hu₀.memLp_top
    calc TauCeti.totalVariationOn volume ⊤ (nonlocalConv ε ηn (u₀Approx u₀ uPlus n))
        ≤ TauCeti.totalVariationOn volume ⊤ (nonlocalConv ε ηn uTail) := h1
      _ ≤ TauCeti.totalVariationOn volume ⊤ (nonlocalConv ε ηn u₀) +
            TauCeti.totalVariationOn volume ⊤ (fun x ↦ uTail x - u₀ x) := h2
      _ ≤ (ENNReal.ofReal (c n)⁻¹ * TauCeti.totalVariationOn volume ⊤ (nonlocalConv ε η u₀) +
            ENNReal.ofReal ((c n)⁻¹ * (1 - c n)) * TauCeti.totalVariationOn volume ⊤ u₀) +
            TauCeti.totalVariationOn volume ⊤ (fun x ↦ uTail x - u₀ x) := add_le_add h3 le_rfl
  have hc_lim : Tendsto c atTop (𝓝 1) :=
    (tendsto_smoothedKernelMass hη).comp (tendsto_add_atTop_nat (ηApproxOffset η))
  have hc_inv_lim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (c n)⁻¹) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ (c n)⁻¹) atTop (𝓝 1) := by
      simpa using hc_lim.inv₀ one_ne_zero
    simpa [ENNReal.ofReal_one] using ENNReal.tendsto_ofReal h1
  have htv_conv_lt : TauCeti.totalVariationOn volume ⊤ (nonlocalConv ε η u₀) < ⊤ :=
    (totalVariationOn_nonlocalConv_le_of_admissible hε hη hu₀.memLp_top).trans_lt
      hu₀.totalVariation_lt_top
  have ht1 : Tendsto (fun n : ℕ ↦
      ENNReal.ofReal (c n)⁻¹ * TauCeti.totalVariationOn volume ⊤ (nonlocalConv ε η u₀))
      atTop (𝓝 (TauCeti.totalVariationOn volume ⊤ (nonlocalConv ε η u₀))) := by
    simpa using ENNReal.Tendsto.mul_const hc_inv_lim (Or.inr htv_conv_lt.ne)
  have ht2 : Tendsto (fun n : ℕ ↦
      ENNReal.ofReal ((c n)⁻¹ * (1 - c n)) * TauCeti.totalVariationOn volume ⊤ u₀)
      atTop (𝓝 0) := by
    have hr1 : Tendsto (fun n : ℕ ↦ (c n)⁻¹ * (1 - c n)) atTop (𝓝 0) := by
      simpa using (hc_lim.inv₀ one_ne_zero).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hc_lim)
    simpa [ENNReal.ofReal_zero] using
      ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal hr1)
        (Or.inr hu₀.totalVariation_lt_top.ne)
  have ht3 : Tendsto (fun n : ℕ ↦
      TauCeti.totalVariationOn volume ⊤ (fun x ↦ tailClamp u₀ uPlus ((n : ℝ) + 1) x - u₀ x))
      atTop (𝓝 0) := by
    have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact (tendsto_totalVariationOn_tailClamp_sub hu₀ huPlus_lim).comp hnat
  have hrhs_lim : Tendsto (fun n : ℕ ↦
      ENNReal.ofReal (c n)⁻¹ * TauCeti.totalVariationOn volume ⊤ (nonlocalConv ε η u₀) +
        ENNReal.ofReal ((c n)⁻¹ * (1 - c n)) * TauCeti.totalVariationOn volume ⊤ u₀ +
        TauCeti.totalVariationOn volume ⊤ (fun x ↦ tailClamp u₀ uPlus ((n : ℝ) + 1) x - u₀ x))
      atTop (𝓝 (TauCeti.totalVariationOn volume ⊤ (nonlocalConv ε η u₀))) := by
    simpa only [add_zero] using (ht1.add ht2).add ht3
  exact (Filter.limsup_le_limsup (Eventually.of_forall hstep)).trans_eq hrhs_lim.limsup_eq

end DatumApprox

end Papers.arxiv_2311_14528
