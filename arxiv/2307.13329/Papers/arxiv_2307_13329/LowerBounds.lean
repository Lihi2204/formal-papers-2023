module

/- Source paper attribution (adapted work):
   Creators/Authors: Ryo Ikehata, Xiaoyan Li.
   Title: L^2-growth property for wave equations with higher derivative terms.
   Source: arXiv:2307.13329 (2023-07-25), https://arxiv.org/abs/2307.13329.
   Copyright (c) 2023 Ryo Ikehata and Xiaoyan Li (retained under the license).
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
   https://creativecommons.org/licenses/by/4.0/
   (legalcode: https://creativecommons.org/licenses/by/4.0/legalcode).
   Distributed without warranties (Section 5 of CC BY 4.0).
   Modifications: This Lean 4 file is an AI-generated formalization adapted
   from the source preprint; no endorsement by the original authors is implied. -/

public import Papers.arxiv_2307_13329.Preliminaries

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# $L^2$-Lower Bound Estimates for Wave Equations with Higher Derivative Terms

Lower bound estimates in dimensions `n = 1` and `n = 2` for the Fourier wave amplitude
`w(t, ξ) = (sin (t f(‖ξ‖)) / f(‖ξ‖)) \hat{u}_1(ξ)` of `u_tt - Δu - Δu_tt = 0` with zero initial
displacement `u₀ = 0` and weighted `L^{1,γ}` initial velocity `u₁`.

## Main declarations

* `Papers.arxiv_2307_13329.wWave`, `Papers.arxiv_2307_13329.wWave_def`,
  `Papers.arxiv_2307_13329.wWave_apply`, `Papers.arxiv_2307_13329.continuous_wWave`,
  `Papers.arxiv_2307_13329.memLp_wWave_two`, `Papers.arxiv_2307_13329.integrable_norm_sq_wWave`.
* `Papers.arxiv_2307_13329.lowFreqKernelIntegral`,
  `Papers.arxiv_2307_13329.lowFreqKernelIntegral_dim1_ge`,
  `Papers.arxiv_2307_13329.lowFreqRemIntegral`,
  `Papers.arxiv_2307_13329.lowFreqRemIntegral_dim1_le`.
* `Papers.arxiv_2307_13329.lemma_3_1_lowerBound_dim1`,
  `Papers.arxiv_2307_13329.lemma_3_1_lowerBound_dim1_of_memLp`.
* `Papers.arxiv_2307_13329.gaussianWeightedKernelIntegral`,
  `Papers.arxiv_2307_13329.gaussianWeightedRemIntegral`,
  `Papers.arxiv_2307_13329.integrable_gaussianWeightedRem_dim2`,
  `Papers.arxiv_2307_13329.gaussianWeightedKernelIntegral_ge`.
* `Papers.arxiv_2307_13329.lemma_3_2_lowerBound_dim2`,
  `Papers.arxiv_2307_13329.lemma_3_2_lowerBound_dim2_of_memLp`.

## Source correspondence

`main.tex` (`arXiv:2307.13329`, 2023-07-25): Section 3,
lines 376–525, including `\eqref{9}` (`lowFreqKernelIntegral_dim1_ge`), `\eqref{i-9}`,
`\eqref{10}` (`lowFreqRemIntegral_dim1_le`), `\label{lem1}` (`lemma_3_1_lowerBound_dim1`,
`lemma_3_1_lowerBound_dim1_of_memLp`), `\eqref{ike-51}`–`\eqref{ike-52}`
(`integrable_gaussianWeightedRem_dim2`), `\eqref{ike-53}`–`\eqref{ike-63}`
(`gaussianWeightedKernelIntegral_ge`), and `\label{lem2}` (`lemma_3_2_lowerBound_dim2`,
`lemma_3_2_lowerBound_dim2_of_memLp`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2307_13329

open MeasureTheory Filter Topology Real
open scoped ENNReal FourierTransform InnerProductSpace

/-! ### The Fourier Wave Amplitude `wWave` -/

section WaveAmplitude

/-- The Fourier-side wave amplitude `w(t, ξ) = waveFreqMultiplier n t ξ * \hat{u}_1(ξ)` for
initial displacement `0` and initial velocity `u₁`. -/
def wWave (n : ℕ) (t : ℝ) (u₁ : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  waveFreqMultiplier n t ξ * paperFourier (fun x ↦ (u₁ x : ℂ)) ξ

/-- Definitional unfolding of `wWave`. -/
theorem wWave_def (n : ℕ) (t : ℝ) (u₁ : EuclideanSpace ℝ (Fin n) → ℝ) :
    wWave n t u₁ =
      fun ξ ↦ waveFreqMultiplier n t ξ * paperFourier (fun x ↦ (u₁ x : ℂ)) ξ := rfl

@[simp, grind =]
theorem wWave_apply (n : ℕ) (t : ℝ) (u₁ : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    wWave n t u₁ ξ = waveFreqMultiplier n t ξ * paperFourier (fun x ↦ (u₁ x : ℂ)) ξ := rfl

/-- When `u₁` is Lebesgue integrable on `ℝⁿ`, the Fourier wave amplitude `ξ ↦ wWave n t u₁ ξ`
is continuous on `ℝⁿ`. -/
theorem continuous_wWave {n : ℕ} (t : ℝ) {u₁ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu₁ : Integrable u₁ volume) : Continuous (wWave n t u₁) := by
  rw [wWave_def]
  exact (continuous_waveFreqMultiplier n t).mul (continuous_paperFourier hu₁.ofReal)

/-- When `u₁ ∈ L¹(ℝⁿ) ∩ L²(ℝⁿ)`, the Fourier wave amplitude `wWave n t u₁` belongs to
`L²(ℝⁿ)`. -/
theorem memLp_wWave_two {n : ℕ} (t : ℝ) {u₁ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu₁ : Integrable u₁ volume) (hu₁₂ : MemLp u₁ 2 volume) :
    MemLp (wWave n t u₁) 2 volume := by
  have hc_int : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ (u₁ x : ℂ)) volume := hu₁.ofReal
  have hc₂ : MemLp (fun x : EuclideanSpace ℝ (Fin n) ↦ (u₁ x : ℂ)) 2 volume :=
    hu₁₂.mono (Complex.continuous_ofReal.comp_aestronglyMeasurable hu₁₂.aestronglyMeasurable)
      (.of_forall fun x ↦ by rw [Complex.norm_real])
  have hF₂ : MemLp (paperFourier (fun x ↦ (u₁ x : ℂ))) 2 volume :=
    (Lp.memLp (paperFourierL2 n (hc₂.toLp _))).ae_eq (coeFn_paperFourierL2_toLp_ae hc_int hc₂)
  refine (hF₂.const_smul |t|).mono (continuous_wWave t hu₁).aestronglyMeasurable
    (.of_forall fun ξ ↦ ?_)
  rw [wWave_apply, Pi.smul_apply, norm_smul, norm_mul, Real.norm_of_nonneg (abs_nonneg t)]
  exact mul_le_mul_of_nonneg_right (norm_waveFreqMultiplier_le n t ξ) (norm_nonneg _)

/-- When `u₁ ∈ L¹(ℝⁿ) ∩ L²(ℝⁿ)`, `ξ ↦ ‖wWave n t u₁ ξ‖ ^ 2` is Lebesgue integrable on
`ℝⁿ`. -/
theorem integrable_norm_sq_wWave {n : ℕ} (t : ℝ) {u₁ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu₁ : Integrable u₁ volume) (hu₁₂ : MemLp u₁ 2 volume) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ‖wWave n t u₁ ξ‖ ^ 2) volume :=
  (memLp_two_iff_integrable_sq_norm (continuous_wWave t hu₁).aestronglyMeasurable).mp
    (memLp_wWave_two t hu₁ hu₁₂)

private lemma sq_norm_wWave_ge {n : ℕ} {γ : ℝ} (hγ : γ ∈ Set.Ioc (0 : ℝ) 1)
    {u₁ : EuclideanSpace ℝ (Fin n) → ℝ} (hu₁ : MemWeightedL1Gamma n γ u₁) (t : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    (1 / 2 : ℝ) * (∫ x : EuclideanSpace ℝ (Fin n), u₁ x) ^ 2 * (waveKernel t ‖ξ‖) ^ 2 -
        (2 * ‖ξ‖ ^ γ * weightedL1GammaNorm n γ u₁) ^ 2 * (waveKernel t ‖ξ‖) ^ 2 ≤
      ‖wWave n t u₁ ξ‖ ^ 2 := by
  have hsplit := paperFourier_real_eq_split hu₁.integrable ξ
  have hrem := norm_fourierRemainder_le hγ hu₁ ξ
  have hsq : (1 / 2 : ℝ) * (∫ x : EuclideanSpace ℝ (Fin n), u₁ x) ^ 2 -
        (2 * ‖ξ‖ ^ γ * weightedL1GammaNorm n γ u₁) ^ 2 ≤
      ‖paperFourier (fun x ↦ (u₁ x : ℂ)) ξ‖ ^ 2 := by
    have h1 := sq_norm_add_ge_half_sub ((∫ x : EuclideanSpace ℝ (Fin n), u₁ x : ℝ) : ℂ)
      ((fourierCosPart u₁ ξ : ℂ) - Complex.I * (fourierSinPart u₁ ξ : ℂ))
    rw [← hsplit, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h1
    have hrem_sq : ‖(fourierCosPart u₁ ξ : ℂ) - Complex.I * (fourierSinPart u₁ ξ : ℂ)‖ ^ 2 ≤
        (2 * ‖ξ‖ ^ γ * weightedL1GammaNorm n γ u₁) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hrem 2
    linarith
  calc (1 / 2 : ℝ) * (∫ x : EuclideanSpace ℝ (Fin n), u₁ x) ^ 2 * (waveKernel t ‖ξ‖) ^ 2 -
        (2 * ‖ξ‖ ^ γ * weightedL1GammaNorm n γ u₁) ^ 2 * (waveKernel t ‖ξ‖) ^ 2
      = ((1 / 2 : ℝ) * (∫ x : EuclideanSpace ℝ (Fin n), u₁ x) ^ 2 -
          (2 * ‖ξ‖ ^ γ * weightedL1GammaNorm n γ u₁) ^ 2) * (waveKernel t ‖ξ‖) ^ 2 := by ring
    _ ≤ ‖paperFourier (fun x ↦ (u₁ x : ℂ)) ξ‖ ^ 2 * (waveKernel t ‖ξ‖) ^ 2 :=
        mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    _ = ‖wWave n t u₁ ξ‖ ^ 2 := by
        rw [wWave_apply, waveFreqMultiplier_def, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          mul_pow, sq_abs, mul_comm]

private lemma ofReal_integral_le_lintegral {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {f : E → ℝ} (hf : Integrable f μ) {F : E → ℝ≥0∞}
    (hF : ∀ᵐ x ∂μ, ENNReal.ofReal (f x) ≤ F x) :
    ENNReal.ofReal (∫ x, f x ∂μ) ≤ ∫⁻ x, F x ∂μ := by
  have hpos : Integrable (fun x ↦ max (f x) 0) μ := hf.pos_part
  calc ENNReal.ofReal (∫ x, f x ∂μ)
      ≤ ENNReal.ofReal (∫ x, max (f x) 0 ∂μ) :=
        ENNReal.ofReal_le_ofReal (integral_mono hf hpos fun x ↦ le_max_left _ _)
    _ = ∫⁻ x, ENNReal.ofReal (max (f x) 0) ∂μ :=
        ofReal_integral_eq_lintegral_ofReal hpos (.of_forall fun x ↦ le_max_right _ _)
    _ = ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
        refine lintegral_congr fun x ↦ ?_
        by_cases hx : 0 ≤ f x
        · simp [max_eq_left hx]
        · have hx' : f x ≤ 0 := le_of_not_ge hx
          simp [max_eq_right hx', ENNReal.ofReal_eq_zero.mpr hx']
    _ ≤ ∫⁻ x, F x ∂μ := lintegral_mono_ae hF

private lemma integral_norm_sq_wWave_ge_of_lintegral {n : ℕ} (t : ℝ)
    {u₁ : EuclideanSpace ℝ (Fin n) → ℝ} (hu₁ : Integrable u₁ volume) (hu₁₂ : MemLp u₁ 2 volume)
    {r : ℝ} (hr : ENNReal.ofReal r ≤ ∫⁻ ξ : EuclideanSpace ℝ (Fin n), ‖wWave n t u₁ ξ‖ₑ ^ 2) :
    r ≤ ∫ ξ : EuclideanSpace ℝ (Fin n), ‖wWave n t u₁ ξ‖ ^ 2 := by
  have hint := integrable_norm_sq_wWave t hu₁ hu₁₂
  have heq : ∫⁻ ξ : EuclideanSpace ℝ (Fin n), ‖wWave n t u₁ ξ‖ₑ ^ 2 =
      ENNReal.ofReal (∫ ξ : EuclideanSpace ℝ (Fin n), ‖wWave n t u₁ ξ‖ ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _)]
    refine lintegral_congr fun ξ ↦ ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [heq] at hr
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ sq_nonneg _)).mp hr

private lemma waveKernel_sq_le_inv_dispersionSymbol_sq {t r : ℝ} (hr : r ≠ 0) :
    (waveKernel t r) ^ 2 ≤ (dispersionSymbol r ^ 2)⁻¹ := by
  rw [waveKernel_eq_sin_div hr, div_pow, ← one_div]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_one _) 2

private lemma rpow_sq_eq {x γ : ℝ} (hx : 0 ≤ x) : (x ^ γ) ^ 2 = x ^ (2 * γ) := by
  rw [← Real.rpow_natCast (x ^ γ) 2, ← Real.rpow_mul hx, Nat.cast_ofNat, mul_comm γ 2]

end WaveAmplitude

/-! ### One-Dimensional Lower Bound (`n = 1`) -/

section DimOne

/-- The low-frequency kernel integral `∫_{L₀(t)} (waveKernel t ‖ξ‖)² dξ`. -/
def lowFreqKernelIntegral (n : ℕ) (t : ℝ) : ℝ :=
  ∫ ξ in lowFreqSet n t, (waveKernel t ‖ξ‖) ^ 2

/-- Definitional unfolding of `lowFreqKernelIntegral`. -/
theorem lowFreqKernelIntegral_def (n : ℕ) (t : ℝ) :
    lowFreqKernelIntegral n t = ∫ ξ in lowFreqSet n t, (waveKernel t ‖ξ‖) ^ 2 := rfl

private lemma lowFreqSet_eq_closedBall (n : ℕ) (t : ℝ) :
    lowFreqSet n t = Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (lowFreqRadius t) := by
  ext ξ; simp [mem_lowFreqSet_iff, Metric.mem_closedBall, dist_zero_right]

/-- In dimension `n = 1`, for `t ≥ 1`, the low-frequency kernel integral satisfies
`lowFreqKernelIntegral 1 t ≥ (1 / 4) * t`. -/
theorem lowFreqKernelIntegral_dim1_ge {t : ℝ} (ht : 1 ≤ t) :
    (1 / 4 : ℝ) * t ≤ lowFreqKernelIntegral 1 t := by
  have ht_pos : 0 < t := zero_lt_one.trans_le ht
  have ht_delta : deltaZero < t := by rw [deltaZero_def]; linarith
  have hpt : ∀ ξ ∈ lowFreqSet 1 t, (1 / 4 : ℝ) * t ^ 2 ≤ (waveKernel t ‖ξ‖) ^ 2 := by
    intro ξ hξ
    by_cases hξ0 : ξ = 0
    · subst hξ0; rw [norm_zero, waveKernel_zero_right]; nlinarith
    · have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ0
      have hf_pos : 0 < dispersionSymbol ‖ξ‖ := by
        rw [dispersionSymbol_def]
        exact div_pos hξ_pos (Real.sqrt_pos.mpr (by positivity))
      have hmem := (mem_lowFreqSet_iff_mul_dispersionSymbol_mem_Icc ht_delta ξ).mp hξ
      have hioc : t * dispersionSymbol ‖ξ‖ ∈ Set.Ioc 0 deltaZero :=
        ⟨mul_pos ht_pos hf_pos, hmem.2⟩
      have hsinc := abs_sin_div_ge_half_of_mem_Ioc hioc
      rw [← Real.sinc_of_ne_zero hioc.1.ne'] at hsinc
      have habs : t / 2 ≤ |waveKernel t ‖ξ‖| := by
        rw [waveKernel_def, abs_mul, abs_of_pos ht_pos]
        calc t / 2 = t * (1 / 2) := by ring
          _ ≤ t * |Real.sinc (t * dispersionSymbol ‖ξ‖)| :=
              mul_le_mul_of_nonneg_left hsinc ht_pos.le
      calc (1 / 4 : ℝ) * t ^ 2 = (t / 2) ^ 2 := by ring
        _ ≤ |waveKernel t ‖ξ‖| ^ 2 := pow_le_pow_left₀ (by positivity) habs 2
        _ = (waveKernel t ‖ξ‖) ^ 2 := sq_abs _
  have hint_const : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (1 / 4 : ℝ) * t ^ 2)
      (lowFreqSet 1 t) volume := by
    rw [lowFreqSet_eq_closedBall]; exact integrableOn_const measure_closedBall_lt_top.ne
  have hint_wk : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin 1) ↦ (waveKernel t ‖ξ‖) ^ 2)
      (lowFreqSet 1 t) volume :=
    (((continuous_waveKernel_snd t).comp continuous_norm).pow 2).continuousOn.integrableOn_compact
      (isCompact_lowFreqSet 1 t)
  have hmono : ((1 / 4 : ℝ) * t ^ 2) * volume.real (lowFreqSet 1 t) ≤
      lowFreqKernelIntegral 1 t := by
    rw [lowFreqKernelIntegral_def]
    calc ((1 / 4 : ℝ) * t ^ 2) * volume.real (lowFreqSet 1 t)
        = ∫ _ in lowFreqSet 1 t, (1 / 4 : ℝ) * t ^ 2 := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ ξ in lowFreqSet 1 t, (waveKernel t ‖ξ‖) ^ 2 :=
          setIntegral_mono_on hint_const hint_wk (measurableSet_lowFreqSet 1 t) hpt
  have hvol : volume.real (lowFreqSet 1 t) = 2 * lowFreqRadius t := by
    have hR_nn : 0 ≤ lowFreqRadius t := (lowFreqRadius_pos ht_delta).le
    rw [lowFreqSet_eq_closedBall, Measure.real,
      InnerProductSpace.volume_closedBall_of_dim_odd (k := 0) (by simp) 0 (lowFreqRadius t)]
    norm_num [finrank_euclideanSpace_fin]
    rw [ENNReal.toReal_ofReal hR_nn, mul_comm]
  have hrad : 1 / t ≤ 2 * lowFreqRadius t := by
    rw [lowFreqRadius_def, deltaZero_def]
    have hsqrt_pos : 0 < Real.sqrt (t ^ 2 - (1 / 2) ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
    have hsqrt_le : Real.sqrt (t ^ 2 - (1 / 2) ^ 2) ≤ t :=
      (Real.sqrt_le_sqrt (by linarith)).trans_eq (Real.sqrt_sq ht_pos.le)
    calc 1 / t ≤ 1 / Real.sqrt (t ^ 2 - (1 / 2) ^ 2) :=
          one_div_le_one_div_of_le hsqrt_pos hsqrt_le
      _ = 2 * ((1 / 2) / Real.sqrt (t ^ 2 - (1 / 2) ^ 2)) := by ring
  calc (1 / 4 : ℝ) * t = ((1 / 4 : ℝ) * t ^ 2) * (1 / t) := by field_simp [ht_pos.ne']
    _ ≤ ((1 / 4 : ℝ) * t ^ 2) * volume.real (lowFreqSet 1 t) := by
        rw [hvol]; exact mul_le_mul_of_nonneg_left hrad (by positivity)
    _ ≤ lowFreqKernelIntegral 1 t := hmono

/-- The low-frequency weighted remainder integral
`∫_{L₀(t)} (2 ‖ξ‖^γ ‖u₁‖_{1,γ})² (waveKernel t ‖ξ‖)² dξ`. -/
def lowFreqRemIntegral (n : ℕ) (γ : ℝ) (u₁ : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) : ℝ :=
  ∫ ξ in lowFreqSet n t,
    (2 * ‖ξ‖ ^ γ * weightedL1GammaNorm n γ u₁) ^ 2 * (waveKernel t ‖ξ‖) ^ 2

/-- Definitional unfolding of `lowFreqRemIntegral`. -/
theorem lowFreqRemIntegral_def (n : ℕ) (γ : ℝ) (u₁ : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) :
    lowFreqRemIntegral n γ u₁ t =
      ∫ ξ in lowFreqSet n t,
        (2 * ‖ξ‖ ^ γ * weightedL1GammaNorm n γ u₁) ^ 2 * (waveKernel t ‖ξ‖) ^ 2 := rfl

/-- In dimension `n = 1`, for `γ ∈ (1 / 2, 1]` and `t ≥ 1`, the low-frequency remainder integral
is bounded by `(16 / (2 * γ - 1)) * (weightedL1GammaNorm 1 γ u₁)² * t^{-(2γ - 1)}`. -/
theorem lowFreqRemIntegral_dim1_le {γ : ℝ} (hγ : γ ∈ Set.Ioc (1 / 2 : ℝ) 1)
    (u₁ : EuclideanSpace ℝ (Fin 1) → ℝ) {t : ℝ} (ht : 1 ≤ t) :
    lowFreqRemIntegral 1 γ u₁ t ≤
      (16 / (2 * γ - 1)) * (weightedL1GammaNorm 1 γ u₁) ^ 2 * t ^ (-(2 * γ - 1)) := by
  have ht_pos : 0 < t := zero_lt_one.trans_le ht
  have ht_delta : deltaZero < t := by rw [deltaZero_def]; linarith
  have hγ_pos : 0 < γ := by linarith [hγ.1]
  have h2γ_sub : 0 < 2 * γ - 1 := by linarith [hγ.1]
  set R : ℝ := lowFreqRadius t
  set M : ℝ := weightedL1GammaNorm 1 γ u₁
  have hR_pos : 0 < R := lowFreqRadius_pos ht_delta
  have hR_le_inv : R ≤ 1 / t := by
    rw [show R = lowFreqRadius t from rfl, lowFreqRadius_def, deltaZero_def]
    have hsqrt_pos : 0 < Real.sqrt (t ^ 2 - (1 / 2) ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
    rw [div_le_div_iff₀ hsqrt_pos ht_pos, one_mul]
    have hsq : (1 / 2 * t) ^ 2 ≤ (Real.sqrt (t ^ 2 - (1 / 2) ^ 2)) ^ 2 := by
      rw [Real.sq_sqrt (by nlinarith)]; nlinarith
    exact le_of_pow_le_pow_left₀ two_ne_zero (Real.sqrt_nonneg _) hsq
  have hR_le_one : R ≤ 1 := hR_le_inv.trans ((div_le_one ht_pos).mpr ht)
  have hball1 : (volume : Measure (EuclideanSpace ℝ (Fin 1))).real
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1) = 2 := by
    rw [Measure.real, InnerProductSpace.volume_ball_of_dim_odd (k := 0) (by simp) 0 1]
    norm_num [finrank_euclideanSpace_fin]
  have hrad : ∫ ξ in lowFreqSet 1 t, ‖ξ‖ ^ (2 * γ) * (waveKernel t ‖ξ‖) ^ 2 =
      2 * ∫ r in (0 : ℝ)..R, r ^ (2 * γ) * (waveKernel t r) ^ 2 := by
    have hind : ∫ ξ in lowFreqSet 1 t, ‖ξ‖ ^ (2 * γ) * (waveKernel t ‖ξ‖) ^ 2 =
        ∫ ξ : EuclideanSpace ℝ (Fin 1), (Set.Iic R).indicator
          (fun r : ℝ ↦ r ^ (2 * γ) * (waveKernel t r) ^ 2) ‖ξ‖ := by
      rw [← integral_indicator (measurableSet_lowFreqSet 1 t)]
      refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
      dsimp only
      by_cases hξ : ξ ∈ lowFreqSet 1 t
      · rw [Set.indicator_of_mem hξ,
          Set.indicator_of_mem (show ‖ξ‖ ∈ Set.Iic R from (mem_lowFreqSet_iff 1 t ξ).mp hξ)]
      · rw [Set.indicator_of_notMem hξ,
          Set.indicator_of_notMem (fun h ↦ hξ ((mem_lowFreqSet_iff 1 t ξ).mpr h))]
    rw [hind, integral_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin 1)))
      (fun r ↦ (Set.Iic R).indicator (fun r : ℝ ↦ r ^ (2 * γ) * (waveKernel t r) ^ 2) r)]
    simp only [finrank_euclideanSpace_fin, Nat.sub_self, pow_zero, one_smul, smul_eq_mul, hball1,
      one_mul]
    rw [setIntegral_indicator measurableSet_Iic, Set.Ioi_inter_Iic,
      intervalIntegral.integral_of_le hR_pos.le]
  have hrewrite : lowFreqRemIntegral 1 γ u₁ t =
      4 * M ^ 2 * ∫ ξ in lowFreqSet 1 t, ‖ξ‖ ^ (2 * γ) * (waveKernel t ‖ξ‖) ^ 2 := by
    rw [lowFreqRemIntegral_def, ← integral_const_mul]
    refine setIntegral_congr_fun (measurableSet_lowFreqSet 1 t) fun ξ _ ↦ ?_
    rw [← rpow_sq_eq (norm_nonneg ξ)]; ring
  have hint_lhs : IntervalIntegrable (fun r : ℝ ↦ r ^ (2 * γ) * (waveKernel t r) ^ 2)
      volume 0 R :=
    ((continuous_id.rpow_const fun _ ↦ Or.inr (by positivity)).mul
      ((continuous_waveKernel_snd t).comp continuous_id |>.pow 2)).continuousOn.intervalIntegrable
  have hint_rhs : IntervalIntegrable (fun r : ℝ ↦ 2 * r ^ (2 * γ - 2)) volume 0 R :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < 2 * γ - 2)).const_mul 2
  have hpt_r : ∀ r ∈ Set.Icc (0 : ℝ) R,
      r ^ (2 * γ) * (waveKernel t r) ^ 2 ≤ 2 * r ^ (2 * γ - 2) := by
    intro r hr
    rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
    · rw [Real.zero_rpow (by positivity), zero_mul]
      exact mul_nonneg (by norm_num) (Real.rpow_nonneg le_rfl _)
    · have hwk_sq : (waveKernel t r) ^ 2 ≤ (1 + r ^ 2) / r ^ 2 := by
        rw [one_add_sq_div_sq_eq_inv_dispersionSymbol_sq]
        exact waveKernel_sq_le_inv_dispersionSymbol_sq hr_pos.ne'
      have hnum : 1 + r ^ 2 ≤ 2 := by nlinarith [hr.2.trans hR_le_one]
      have hwk_le : (waveKernel t r) ^ 2 ≤ 2 / r ^ 2 :=
        hwk_sq.trans (div_le_div_of_nonneg_right hnum (sq_nonneg r))
      have hpow_eq : r ^ (2 * γ) * (2 / r ^ 2) = 2 * r ^ (2 * γ - 2) := by
        calc r ^ (2 * γ) * (2 / r ^ 2)
            = 2 * (r ^ (2 * γ) * (r ^ (2 : ℝ))⁻¹) := by rw [Real.rpow_two]; ring
          _ = 2 * r ^ (2 * γ - 2) := by
            rw [← Real.rpow_neg hr_pos.le, ← Real.rpow_add hr_pos, sub_eq_add_neg]
      exact (mul_le_mul_of_nonneg_left hwk_le (Real.rpow_nonneg hr_pos.le _)).trans_eq hpow_eq
  have hint_bound : ∫ r in (0 : ℝ)..R, r ^ (2 * γ) * (waveKernel t r) ^ 2 ≤
      2 * (R ^ (2 * γ - 1) / (2 * γ - 1)) := by
    have hmono := intervalIntegral.integral_mono_on hR_pos.le hint_lhs hint_rhs hpt_r
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
      Real.zero_rpow (by linarith), sub_zero, show 2 * γ - 2 + 1 = 2 * γ - 1 by ring] at hmono
    exact hmono
  have hR_rpow : R ^ (2 * γ - 1) ≤ t ^ (-(2 * γ - 1)) :=
    (Real.rpow_le_rpow hR_pos.le hR_le_inv h2γ_sub.le).trans_eq
      (by rw [one_div, Real.inv_rpow ht_pos.le, Real.rpow_neg ht_pos.le])
  calc lowFreqRemIntegral 1 γ u₁ t
      = 4 * M ^ 2 * (2 * ∫ r in (0 : ℝ)..R, r ^ (2 * γ) * (waveKernel t r) ^ 2) := by
          rw [hrewrite, hrad]
    _ ≤ 4 * M ^ 2 * (2 * (2 * (R ^ (2 * γ - 1) / (2 * γ - 1)))) := by gcongr
    _ = (16 / (2 * γ - 1)) * M ^ 2 * R ^ (2 * γ - 1) := by ring
    _ ≤ (16 / (2 * γ - 1)) * M ^ 2 * t ^ (-(2 * γ - 1)) := by gcongr

/-- In dimension `n = 1`, for every `γ ∈ (1 / 2, 1]`, there exists a constant `C > 0` such that
for any `u₁ ∈ L^{1,γ}(ℝ)`, `∫⁻ ξ, ‖wWave 1 t u₁ ξ‖ₑ² ≥ ENNReal.ofReal (C * (∫ u₁)² * t)` for all
sufficiently large `t ≥ 1`. -/
theorem lemma_3_1_lowerBound_dim1 :
    ∀ γ ∈ Set.Ioc (1 / 2 : ℝ) 1, ∃ C > 0, ∀ (u₁ : EuclideanSpace ℝ (Fin 1) → ℝ),
      MemWeightedL1Gamma 1 γ u₁ → ∃ T₀ ≥ (1 : ℝ), ∀ t ≥ T₀,
        ENNReal.ofReal (C * (∫ x, u₁ x) ^ 2 * t) ≤ ∫⁻ ξ, ‖wWave 1 t u₁ ξ‖ₑ ^ 2 := by
  intro γ hγ
  refine ⟨1 / 16, by norm_num, fun u₁ hu₁ ↦ ?_⟩
  let P : ℝ := ∫ x : EuclideanSpace ℝ (Fin 1), u₁ x
  let M : ℝ := weightedL1GammaNorm 1 γ u₁
  have hγ₀₁ : γ ∈ Set.Ioc (0 : ℝ) 1 := ⟨by linarith [hγ.1], hγ.2⟩
  have h2γ_sub : 0 < 2 * γ - 1 := by linarith [hγ.1]
  by_cases hP : P = 0
  · refine ⟨1, le_rfl, fun t _ ↦ ?_⟩
    rw [show (∫ x : EuclideanSpace ℝ (Fin 1), u₁ x) = 0 from hP]; simp
  · have hP_sq : 0 < P ^ 2 := sq_pos_of_ne_zero hP
    refine ⟨max 1 (256 * M ^ 2 / ((2 * γ - 1) * P ^ 2)), le_max_left _ _, fun t ht ↦ ?_⟩
    have ht1 : 1 ≤ t := (le_max_left _ _).trans ht
    have ht_tail : 256 * M ^ 2 / ((2 * γ - 1) * P ^ 2) ≤ t := (le_max_right _ _).trans ht
    let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun ξ ↦
      (1 / 2 : ℝ) * P ^ 2 * (waveKernel t ‖ξ‖) ^ 2 -
        (2 * ‖ξ‖ ^ γ * M) ^ 2 * (waveKernel t ‖ξ‖) ^ 2
    have hwk_cont : Continuous (fun ξ : EuclideanSpace ℝ (Fin 1) ↦ (waveKernel t ‖ξ‖) ^ 2) :=
      ((continuous_waveKernel_snd t).comp continuous_norm).pow 2
    have hrem_cont : Continuous (fun ξ : EuclideanSpace ℝ (Fin 1) ↦ (2 * ‖ξ‖ ^ γ * M) ^ 2) :=
      ((continuous_const.mul (continuous_norm.rpow_const fun _ ↦ Or.inr hγ₀₁.1.le)).mul
        continuous_const).pow 2
    have hw1 : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin 1) ↦
        (1 / 2 : ℝ) * P ^ 2 * (waveKernel t ‖ξ‖) ^ 2) (lowFreqSet 1 t) volume :=
      (continuous_const.mul hwk_cont).continuousOn.integrableOn_compact (isCompact_lowFreqSet 1 t)
    have hw2 : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin 1) ↦
        (2 * ‖ξ‖ ^ γ * M) ^ 2 * (waveKernel t ‖ξ‖) ^ 2) (lowFreqSet 1 t) volume :=
      (hrem_cont.mul hwk_cont).continuousOn.integrableOn_compact (isCompact_lowFreqSet 1 t)
    have hg_eq : ∫ ξ in lowFreqSet 1 t, g ξ =
        (1 / 2 : ℝ) * P ^ 2 * lowFreqKernelIntegral 1 t - lowFreqRemIntegral 1 γ u₁ t := by
      rw [integral_sub hw1 hw2, integral_const_mul, lowFreqKernelIntegral_def,
        lowFreqRemIntegral_def]
    have ht_pow : t ≤ t ^ (2 * γ) := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le ht1 (by linarith [hγ.1] : (1 : ℝ) ≤ 2 * γ)
    have hrem_le : (16 / (2 * γ - 1)) * M ^ 2 * t ^ (-(2 * γ - 1)) ≤ (1 / 16 : ℝ) * P ^ 2 * t := by
      have hmul : 256 * M ^ 2 ≤ (2 * γ - 1) * P ^ 2 * t := by
        rw [div_le_iff₀ (mul_pos h2γ_sub hP_sq)] at ht_tail; linarith
      have h1 : (16 / (2 * γ - 1)) * M ^ 2 ≤ (1 / 16 : ℝ) * P ^ 2 * t ^ (2 * γ) := by
        have hmul2 := hmul.trans (mul_le_mul_of_nonneg_left ht_pow (by positivity))
        rw [div_mul_eq_mul_div, div_le_iff₀ h2γ_sub]; linarith
      calc (16 / (2 * γ - 1)) * M ^ 2 * t ^ (-(2 * γ - 1))
          ≤ ((1 / 16 : ℝ) * P ^ 2 * t ^ (2 * γ)) * t ^ (-(2 * γ - 1)) :=
            mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (by linarith) _)
        _ = (1 / 16 : ℝ) * P ^ 2 * t := by
            rw [mul_assoc, ← Real.rpow_add (by linarith), show 2 * γ + -(2 * γ - 1) = 1 by ring,
              Real.rpow_one]
    have hdiff_ge : (1 / 16 : ℝ) * P ^ 2 * t ≤ ∫ ξ in lowFreqSet 1 t, g ξ := by
      rw [hg_eq]
      have hk := lowFreqKernelIntegral_dim1_ge ht1
      have hr := lowFreqRemIntegral_dim1_le hγ u₁ ht1
      linarith [mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ (1 / 2 : ℝ) * P ^ 2)]
    have hlin := ofReal_integral_le_lintegral (hw1.sub hw2) (F := fun ξ ↦ ‖wWave 1 t u₁ ξ‖ₑ ^ 2)
      (.of_forall fun ξ ↦ by
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (sq_norm_wWave_ge hγ₀₁ hu₁ t ξ))
    exact (ENNReal.ofReal_le_ofReal hdiff_ge).trans (hlin.trans (setLIntegral_le_lintegral _ _))

/-- `L²`-integral version in dimension `n = 1`: when `u₁ ∈ L^{1,γ}(ℝ) ∩ L²(ℝ)` with
`γ ∈ (1 / 2, 1]`, `C * (∫ u₁)² * t ≤ ∫ ‖wWave 1 t u₁ ξ‖²` for sufficiently large `t ≥ 1`. -/
theorem lemma_3_1_lowerBound_dim1_of_memLp :
    ∀ γ ∈ Set.Ioc (1 / 2 : ℝ) 1, ∃ C > 0, ∀ (u₁ : EuclideanSpace ℝ (Fin 1) → ℝ),
      MemWeightedL1Gamma 1 γ u₁ → MemLp u₁ 2 volume → ∃ T₀ ≥ (1 : ℝ), ∀ t ≥ T₀,
        C * (∫ x, u₁ x) ^ 2 * t ≤ ∫ ξ, ‖wWave 1 t u₁ ξ‖ ^ 2 := by
  intro γ hγ
  obtain ⟨C, hC_pos, hmain⟩ := lemma_3_1_lowerBound_dim1 γ hγ
  refine ⟨C, hC_pos, fun u₁ hu₁ hu₁₂ ↦ ?_⟩
  obtain ⟨T₀, hT₀, ht_bound⟩ := hmain u₁ hu₁
  exact ⟨T₀, hT₀, fun t ht ↦
    integral_norm_sq_wWave_ge_of_lintegral t hu₁.integrable hu₁₂ (ht_bound t ht)⟩

end DimOne

/-! ### Two-Dimensional Lower Bound (`n = 2`) -/

section DimTwo

/-- The Gaussian-weighted kernel integral `T(t) = ∫_{ℝ²} exp(-‖ξ‖²) (waveKernel t ‖ξ‖)² dξ`. -/
def gaussianWeightedKernelIntegral (t : ℝ) : ℝ :=
  ∫ ξ : EuclideanSpace ℝ (Fin 2), Real.exp (-‖ξ‖ ^ 2) * (waveKernel t ‖ξ‖) ^ 2

/-- Definitional unfolding of `gaussianWeightedKernelIntegral`. -/
theorem gaussianWeightedKernelIntegral_def (t : ℝ) :
    gaussianWeightedKernelIntegral t =
      ∫ ξ : EuclideanSpace ℝ (Fin 2), Real.exp (-‖ξ‖ ^ 2) * (waveKernel t ‖ξ‖) ^ 2 := rfl

/-- The Gaussian-weighted remainder integral
`U(γ) = ∫_{ℝ²} exp(-‖ξ‖²) ‖ξ‖^{2γ} / (dispersionSymbol ‖ξ‖)² dξ`. -/
def gaussianWeightedRemIntegral (γ : ℝ) : ℝ :=
  ∫ ξ : EuclideanSpace ℝ (Fin 2),
    Real.exp (-‖ξ‖ ^ 2) * ‖ξ‖ ^ (2 * γ) / (dispersionSymbol ‖ξ‖) ^ 2

/-- Definitional unfolding of `gaussianWeightedRemIntegral`. -/
theorem gaussianWeightedRemIntegral_def (γ : ℝ) :
    gaussianWeightedRemIntegral γ =
      ∫ ξ : EuclideanSpace ℝ (Fin 2),
        Real.exp (-‖ξ‖ ^ 2) * ‖ξ‖ ^ (2 * γ) / (dispersionSymbol ‖ξ‖) ^ 2 := rfl

private lemma integrable_gaussian_dim2 :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-‖ξ‖ ^ 2)) volume := by
  refine (integrable_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin 2)))
    (f := fun r : ℝ ↦ Real.exp (-r ^ 2))).mpr ?_
  simp only [finrank_euclideanSpace_fin, Nat.add_one_sub_one, pow_one, smul_eq_mul]
  have h1 : IntegrableOn (fun r : ℝ ↦ r ^ (1 : ℝ) * Real.exp (-1 * r ^ 2)) (Set.Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_mul_sq one_pos (by norm_num : (-1 : ℝ) < 1)
  exact h1.congr_fun (fun r _ ↦ by simp) measurableSet_Ioi

private lemma integrable_gaussianWeightedKernel_dim2 (t : ℝ) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
      Real.exp (-‖ξ‖ ^ 2) * (waveKernel t ‖ξ‖) ^ 2) volume := by
  refine (integrable_gaussian_dim2.const_mul (t ^ 2)).mono' ?_ (.of_forall fun ξ ↦ ?_)
  · exact ((Real.continuous_exp.comp (continuous_norm.pow 2).neg).mul
      (((continuous_waveKernel_snd t).comp continuous_norm).pow 2)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le, abs_of_nonneg (sq_nonneg _)]
    have hwk : (waveKernel t ‖ξ‖) ^ 2 ≤ t ^ 2 := by
      calc (waveKernel t ‖ξ‖) ^ 2 = |waveKernel t ‖ξ‖| ^ 2 := (sq_abs _).symm
        _ ≤ |t| ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (abs_waveKernel_le t ‖ξ‖) 2
        _ = t ^ 2 := sq_abs t
    exact (mul_le_mul_of_nonneg_left hwk (Real.exp_pos _).le).trans_eq (mul_comm _ _)

/-- For `γ ∈ (0, 1]`, the Gaussian-weighted remainder integrand
`ξ ↦ exp(-‖ξ‖²) ‖ξ‖^{2γ} / (dispersionSymbol ‖ξ‖)²` is Lebesgue integrable on `ℝ²`. -/
theorem integrable_gaussianWeightedRem_dim2 {γ : ℝ} (hγ : γ ∈ Set.Ioc (0 : ℝ) 1) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
      Real.exp (-‖ξ‖ ^ 2) * ‖ξ‖ ^ (2 * γ) / (dispersionSymbol ‖ξ‖) ^ 2) volume := by
  refine (integrable_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin 2)))
    (f := fun r : ℝ ↦ Real.exp (-r ^ 2) * r ^ (2 * γ) / (dispersionSymbol r) ^ 2)).mpr ?_
  simp only [finrank_euclideanSpace_fin, Nat.add_one_sub_one, pow_one, smul_eq_mul]
  have h1 : IntegrableOn (fun r : ℝ ↦ r ^ (2 * γ - 1) * Real.exp (-1 * r ^ 2)) (Set.Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_mul_sq one_pos (by linarith [hγ.1])
  have h2 : IntegrableOn (fun r : ℝ ↦ r ^ (2 * γ + 1) * Real.exp (-1 * r ^ 2)) (Set.Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_mul_sq one_pos (by linarith [hγ.1])
  refine (h1.add h2).congr_fun (fun r (hr : 0 < r) ↦ ?_) measurableSet_Ioi
  dsimp only [Pi.add_apply]
  have hsub : r ^ (2 * γ - 1) = r ^ (2 * γ) * r⁻¹ := by
    rw [sub_eq_add_neg, Real.rpow_add hr, Real.rpow_neg_one]
  have hadd : r ^ (2 * γ + 1) = r ^ (2 * γ) * r := Real.rpow_add_one hr.ne' (2 * γ)
  rw [neg_one_mul, hsub, hadd, div_eq_mul_inv, ← one_add_sq_div_sq_eq_inv_dispersionSymbol_sq]
  field_simp [hr.ne']

private def radialMainTerm (t : ℝ) : ℝ :=
  ∫ r in (1 / t)..1, Real.exp (-r ^ 2) * (1 + r ^ 2) / r

private def radialOscTerm1 (t : ℝ) : ℝ :=
  ∫ r in (1 / t)..1, Real.exp (-r ^ 2) * r⁻¹ * Real.cos (2 * t * dispersionSymbol r)

private def radialOscTerm2 (t : ℝ) : ℝ :=
  ∫ r in (1 / t)..1, Real.exp (-r ^ 2) * r * Real.cos (2 * t * dispersionSymbol r)

private def gIBP (r : ℝ) : ℝ :=
  Real.exp (-r ^ 2) / r * (1 + r ^ 2) * Real.sqrt (1 + r ^ 2)

private def gIBP' (r : ℝ) : ℝ :=
  -(Real.exp (-r ^ 2) / r ^ 2) * (2 * r ^ 2 + 1) * (1 + r ^ 2) * Real.sqrt (1 + r ^ 2) +
    3 * Real.exp (-r ^ 2) * Real.sqrt (1 + r ^ 2)

private lemma continuousOn_radialMainIntegrand {t : ℝ} (ht : 1 < t) :
    ContinuousOn (fun r : ℝ ↦ Real.exp (-r ^ 2) * (1 + r ^ 2) / r) (Set.uIcc (1 / t) 1) := by
  have hle : 1 / t ≤ 1 := (div_le_one (zero_lt_one.trans ht)).mpr ht.le
  refine ((Real.continuous_exp.comp (continuous_id.pow 2).neg).mul
    (continuous_const.add (continuous_id.pow 2))).continuousOn.div continuousOn_id fun r hr ↦ ?_
  rw [Set.uIcc_of_le hle] at hr
  exact ((div_pos one_pos (zero_lt_one.trans ht)).trans_le hr.1).ne'

private lemma hasDerivAt_gIBP {r : ℝ} (hr : r ≠ 0) : HasDerivAt gIBP (gIBP' r) r := by
  have h1 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x ^ 2)) (Real.exp (-r ^ 2) * (-(2 * r))) r := by
    refine (((hasDerivAt_pow 2 r).neg).exp).congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)
      |>.congr_deriv ?_
    simp only [Pi.neg_apply]; norm_num
  have h2 : HasDerivAt (fun x : ℝ ↦ x⁻¹) (-(r ^ 2)⁻¹) r := hasDerivAt_inv hr
  have h3 : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * r) r := by
    convert (hasDerivAt_const r (1 : ℝ)).add (hasDerivAt_pow 2 r) using 1; simp
  have h4 : HasDerivAt (fun x : ℝ ↦ Real.sqrt (1 + x ^ 2))
      ((2 * r) / (2 * Real.sqrt (1 + r ^ 2))) r := h3.sqrt (by positivity)
  have hprod := (h1.mul h2).mul (h3.mul h4)
  refine (hprod.congr_of_eventuallyEq (.of_forall fun x ↦ ?_)).congr_deriv ?_
  · simp only [gIBP, Pi.mul_apply, div_eq_mul_inv]; ring
  · have hsq : Real.sqrt (1 + r ^ 2) ^ 2 = 1 + r ^ 2 := Real.sq_sqrt (by positivity)
    have hsqrt_ne : Real.sqrt (1 + r ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    simp only [gIBP', Pi.mul_apply]
    field_simp [hr, hsqrt_ne]
    nlinarith [hsq]

private lemma continuousOn_gIBP' {t : ℝ} (ht : 1 < t) :
    ContinuousOn gIBP' (Set.uIcc (1 / t) 1) := by
  have hle : 1 / t ≤ 1 := (div_le_one (zero_lt_one.trans ht)).mpr ht.le
  refine ContinuousOn.add ?_ ?_
  · refine (((ContinuousOn.neg ?_).mul ?_).mul ?_).mul ?_
    · exact ((Real.continuous_exp.comp (continuous_id.pow 2).neg).continuousOn.div
        (continuous_id.pow 2).continuousOn fun r hr ↦ by
          rw [Set.uIcc_of_le hle] at hr
          exact pow_ne_zero 2 ((div_pos one_pos (zero_lt_one.trans ht)).trans_le hr.1).ne')
    · exact ((continuous_const.mul (continuous_id.pow 2)).add continuous_const).continuousOn
    · exact (continuous_const.add (continuous_id.pow 2)).continuousOn
    · exact (Real.continuous_sqrt.comp (continuous_const.add (continuous_id.pow 2))).continuousOn
  · exact ((continuous_const.mul (Real.continuous_exp.comp (continuous_id.pow 2).neg)).mul
      (Real.continuous_sqrt.comp (continuous_const.add (continuous_id.pow 2)))).continuousOn

private lemma abs_radialOscTerm2_le {t : ℝ} (ht : 1 < t) : |radialOscTerm2 t| ≤ 1 / 2 := by
  have ht_pos : 0 < t := zero_lt_one.trans ht
  have hle : 1 / t ≤ 1 := (div_le_one ht_pos).mpr ht.le
  have hint : IntervalIntegrable (fun r : ℝ ↦ Real.exp (-r ^ 2) * r) volume (1 / t) 1 :=
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  have hbound : |radialOscTerm2 t| ≤ ∫ r in (1 / t)..1, Real.exp (-r ^ 2) * r := by
    rw [radialOscTerm2]
    refine (Real.norm_eq_abs _ ▸ intervalIntegral.norm_integral_le_of_norm_le hle ?_ hint)
    filter_upwards with r hr
    have hr_nn : 0 ≤ r := (div_pos one_pos ht_pos).le.trans hr.1.le
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.exp_pos _).le,
      abs_of_nonneg hr_nn]
    exact mul_le_of_le_one_right (mul_nonneg (Real.exp_pos _).le hr_nn) (Real.abs_cos_le_one _)
  have hftc : ∫ r in (1 / t)..1, Real.exp (-r ^ 2) * r =
      (1 / 2 : ℝ) * (Real.exp (-(1 / t) ^ 2) - Real.exp (-1)) := by
    have hderiv : ∀ r ∈ Set.uIcc (1 / t) 1,
        HasDerivAt (fun x : ℝ ↦ -(1 / 2 : ℝ) * Real.exp (-x ^ 2)) (Real.exp (-r ^ 2) * r) r := by
      intro r _
      refine (((((hasDerivAt_pow 2 r).neg).exp).const_mul (-(1 / 2 : ℝ))).congr_of_eventuallyEq
        (.of_forall fun _ ↦ rfl)).congr_deriv ?_
      simp only [Pi.neg_apply]; norm_num; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]; norm_num; ring
  rw [hftc] at hbound
  have hexp1 : Real.exp (-(1 / t) ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
  linarith [Real.exp_pos (-1)]

private lemma abs_gIBP_end_le {t : ℝ} (ht : 1 < t) (sIBP : ℝ → ℝ)
    (hs : ∀ r, |sIBP r| ≤ 1) :
    |gIBP 1 * sIBP 1 - gIBP (1 / t) * sIBP (1 / t)| ≤ 4 * Real.sqrt 2 * t := by
  have ht_pos : 0 < t := zero_lt_one.trans ht
  have hle : 1 / t ≤ 1 := (div_le_one ht_pos).mpr ht.le
  have h1 : |gIBP 1 * sIBP 1| ≤ 2 * Real.sqrt 2 := by
    rw [abs_mul, gIBP, abs_of_nonneg (by positivity)]
    have hexp1 : Real.exp (-(1 : ℝ) ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
    have hg1 : Real.exp (-(1 : ℝ) ^ 2) / 1 * (1 + 1 ^ 2) * Real.sqrt (1 + 1 ^ 2) ≤
        2 * Real.sqrt 2 := by norm_num
    exact (mul_le_mul hg1 (hs 1) (abs_nonneg _) (by positivity)).trans (by norm_num)
  have h2 : |gIBP (1 / t) * sIBP (1 / t)| ≤ 2 * Real.sqrt 2 * t := by
    rw [abs_mul, gIBP, abs_of_nonneg (by positivity), div_div_eq_mul_div, div_one]
    have hexp2 : Real.exp (-(1 / t) ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
    have hsq2 : 1 + (1 / t) ^ 2 ≤ 2 := by nlinarith [pow_le_one₀ (n := 2) (by positivity) hle]
    have hrt2 : Real.sqrt (1 + (1 / t) ^ 2) ≤ Real.sqrt 2 := Real.sqrt_le_sqrt hsq2
    have hg2 : Real.exp (-(1 / t) ^ 2) * t * (1 + (1 / t) ^ 2) * Real.sqrt (1 + (1 / t) ^ 2) ≤
        2 * Real.sqrt 2 * t := by
      calc Real.exp (-(1 / t) ^ 2) * t * (1 + (1 / t) ^ 2) * Real.sqrt (1 + (1 / t) ^ 2)
          ≤ 1 * t * 2 * Real.sqrt 2 := by gcongr
        _ = 2 * Real.sqrt 2 * t := by ring
    exact (mul_le_mul hg2 (hs (1 / t)) (abs_nonneg _) (by positivity)).trans (by norm_num)
  calc |gIBP 1 * sIBP 1 - gIBP (1 / t) * sIBP (1 / t)|
      ≤ |gIBP 1 * sIBP 1| + |gIBP (1 / t) * sIBP (1 / t)| := abs_sub _ _
    _ ≤ 2 * Real.sqrt 2 + 2 * Real.sqrt 2 * t := add_le_add h1 h2
    _ ≤ 4 * Real.sqrt 2 * t := by nlinarith [Real.sqrt_nonneg 2]

private lemma abs_integral_gIBP'_le {t : ℝ} (ht : 1 < t) (sIBP : ℝ → ℝ)
    (hs : ∀ r, |sIBP r| ≤ 1) :
    |∫ r in (1 / t)..1, gIBP' r * sIBP r| ≤ 9 * Real.sqrt 2 * t := by
  have ht_pos : 0 < t := zero_lt_one.trans ht
  have hle : 1 / t ≤ 1 := (div_le_one ht_pos).mpr ht.le
  have hnot0 : (0 : ℝ) ∉ Set.uIcc (1 / t) 1 :=
    Set.notMem_uIcc_of_lt (div_pos one_pos ht_pos) zero_lt_one
  have h_pow : IntervalIntegrable (fun r : ℝ ↦ r ^ (-2 : ℝ)) volume (1 / t) 1 :=
    intervalIntegral.intervalIntegrable_rpow (Or.inr hnot0)
  have hint_dom : IntervalIntegrable (fun r : ℝ ↦ 6 * Real.sqrt 2 * r ^ (-2 : ℝ) + 3 * Real.sqrt 2)
      volume (1 / t) 1 :=
    (h_pow.const_mul (6 * Real.sqrt 2)).add intervalIntegrable_const
  have hnorm : |∫ r in (1 / t)..1, gIBP' r * sIBP r| ≤
      ∫ r in (1 / t)..1, 6 * Real.sqrt 2 * r ^ (-2 : ℝ) + 3 * Real.sqrt 2 := by
    refine (Real.norm_eq_abs _ ▸ intervalIntegral.norm_integral_le_of_norm_le hle ?_ hint_dom)
    filter_upwards with r hr
    have hr_pos : 0 < r := (div_pos one_pos ht_pos).trans hr.1
    have hrt_le : Real.sqrt (1 + r ^ 2) ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by nlinarith [hr.2])
    have hexp_le : Real.exp (-r ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
    have hsq_le : 1 + r ^ 2 ≤ 2 := by nlinarith [hr.2]
    have h2r_le : 2 * r ^ 2 + 1 ≤ 3 := by nlinarith [hr.2]
    have hr2_eq : (r ^ 2)⁻¹ = r ^ (-2 : ℝ) := by
      rw [← Real.rpow_natCast r 2, ← Real.rpow_neg hr_pos.le]; norm_num
    have hg'_abs : |gIBP' r| ≤ 6 * Real.sqrt 2 * r ^ (-2 : ℝ) + 3 * Real.sqrt 2 := by
      rw [gIBP']
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · simp only [neg_mul]
        rw [abs_neg, abs_of_nonneg (by positivity)]
        calc Real.exp (-r ^ 2) / r ^ 2 * (2 * r ^ 2 + 1) * (1 + r ^ 2) * Real.sqrt (1 + r ^ 2)
            ≤ 1 / r ^ 2 * 3 * 2 * Real.sqrt 2 := by gcongr
          _ = 6 * Real.sqrt 2 * r ^ (-2 : ℝ) := by rw [← hr2_eq]; ring
      · rw [abs_of_nonneg (by positivity)]
        calc 3 * Real.exp (-r ^ 2) * Real.sqrt (1 + r ^ 2) ≤ 3 * 1 * Real.sqrt 2 := by gcongr
          _ = 3 * Real.sqrt 2 := by ring
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul hg'_abs (hs r) (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
  have heval : ∫ r in (1 / t)..1, (6 * Real.sqrt 2 * r ^ (-2 : ℝ) + 3 * Real.sqrt 2) =
      6 * Real.sqrt 2 * (t - 1) + 3 * Real.sqrt 2 * (1 - 1 / t) := by
    rw [intervalIntegral.integral_add (h_pow.const_mul _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
      integral_rpow (Or.inr ⟨by norm_num, hnot0⟩), Real.one_rpow, show (1 / t) ^ (-2 + 1 : ℝ) = t
        by rw [show (-2 + 1 : ℝ) = -1 by norm_num, Real.rpow_neg_one, one_div, inv_inv]]
    simp only [smul_eq_mul]; ring
  rw [heval] at hnorm
  have h6 : t - 1 ≤ t := by linarith
  have h3 : 1 - 1 / t ≤ t := by nlinarith [div_pos one_pos ht_pos]
  calc |∫ r in (1 / t)..1, gIBP' r * sIBP r|
      ≤ 6 * Real.sqrt 2 * (t - 1) + 3 * Real.sqrt 2 * (1 - 1 / t) := hnorm
    _ ≤ 6 * Real.sqrt 2 * t + 3 * Real.sqrt 2 * t := by gcongr
    _ = 9 * Real.sqrt 2 * t := by ring

private lemma abs_radialOscTerm1_le {t : ℝ} (ht : 1 < t) :
    |radialOscTerm1 t| ≤ 13 * Real.sqrt 2 / 2 := by
  have ht_pos : 0 < t := zero_lt_one.trans ht
  have hle : 1 / t ≤ 1 := (div_le_one ht_pos).mpr ht.le
  have h0_mem : ∀ r ∈ Set.uIcc (1 / t) 1, 0 < r := fun r hr ↦ by
    rw [Set.uIcc_of_le hle] at hr
    exact (div_pos one_pos ht_pos).trans_le hr.1
  let sIBP : ℝ → ℝ := fun r ↦ Real.sin (2 * t * dispersionSymbol r)
  let sIBP' : ℝ → ℝ := fun r ↦
    2 * t * Real.cos (2 * t * dispersionSymbol r) / ((1 + r ^ 2) * Real.sqrt (1 + r ^ 2))
  have hs_deriv : ∀ r ∈ Set.uIcc (1 / t) 1, HasDerivAt sIBP (sIBP' r) r := fun r _ ↦ by
    refine ((Real.hasDerivAt_sin (2 * t * dispersionSymbol r)).comp r
      ((hasDerivAt_dispersionSymbol r).const_mul (2 * t))).congr_deriv ?_
    simp only [sIBP']; ring
  have hs'_cont : ContinuousOn sIBP' (Set.uIcc (1 / t) 1) := by
    refine Continuous.continuousOn ?_
    refine (continuous_const.mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_dispersionSymbol))).div ?_ ?_
    · exact (continuous_const.add (continuous_id.pow 2)).mul
        (Real.continuous_sqrt.comp (continuous_const.add (continuous_id.pow 2)))
    · intro x; exact (mul_pos (by positivity) (Real.sqrt_pos.mpr (by positivity))).ne'
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun r hr ↦ hasDerivAt_gIBP (h0_mem r hr).ne') hs_deriv
    (continuousOn_gIBP' ht).intervalIntegrable hs'_cont.intervalIntegrable
  have hlhs : ∫ r in (1 / t)..1, gIBP r * sIBP' r = (2 * t) * radialOscTerm1 t := by
    rw [radialOscTerm1, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    have hr_ne : r ≠ 0 := (h0_mem r hr).ne'
    have hsqrt_ne : Real.sqrt (1 + r ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hpoly_ne : 1 + r ^ 2 ≠ 0 := by positivity
    simp only [gIBP, sIBP']
    field_simp [hr_ne, hsqrt_ne, hpoly_ne]
  rw [hlhs] at hibp
  have hs_bd : ∀ r, |sIBP r| ≤ 1 := fun r ↦ Real.abs_sin_le_one _
  have h_end := abs_gIBP_end_le ht sIBP hs_bd
  have h_int := abs_integral_gIBP'_le ht sIBP hs_bd
  have h2t_abs : 2 * t * |radialOscTerm1 t| ≤ 13 * Real.sqrt 2 * t := by
    rw [← abs_of_pos (by positivity : 0 < 2 * t), ← abs_mul, hibp]
    exact (abs_sub _ _).trans (by linarith)
  have hdiv : |radialOscTerm1 t| * (2 * t) ≤ (13 * Real.sqrt 2 / 2) * (2 * t) := by linarith
  exact le_of_mul_le_mul_right hdiv (by positivity)

private lemma radialMainTerm_ge {t : ℝ} (ht : 1 < t) :
    Real.exp (-1) * Real.log t ≤ radialMainTerm t := by
  have ht_pos : 0 < t := zero_lt_one.trans ht
  have hle : 1 / t ≤ 1 := (div_le_one ht_pos).mpr ht.le
  have hcont1 : IntervalIntegrable (fun r : ℝ ↦ Real.exp (-1) * r⁻¹) volume (1 / t) 1 :=
    (ContinuousOn.inv₀ continuousOn_id fun r hr ↦ by
      rw [Set.uIcc_of_le hle] at hr
      exact ((div_pos one_pos ht_pos).trans_le hr.1).ne').const_mul _ |>.intervalIntegrable
  have hmono := intervalIntegral.integral_mono_on hle hcont1
    (continuousOn_radialMainIntegrand ht).intervalIntegrable fun r hr ↦ by
      have hr_pos : 0 < r := (div_pos one_pos ht_pos).trans_le hr.1
      have hexp : Real.exp (-1) ≤ Real.exp (-r ^ 2) := Real.exp_le_exp.mpr (by nlinarith [hr.2])
      have hnum : 1 ≤ 1 + r ^ 2 := le_add_of_nonneg_right (sq_nonneg r)
      calc Real.exp (-1) * r⁻¹ = Real.exp (-1) * 1 / r := by ring
        _ ≤ Real.exp (-r ^ 2) * (1 + r ^ 2) / r := by gcongr
  rw [intervalIntegral.integral_const_mul, integral_inv_of_pos (div_pos one_pos ht_pos) zero_lt_one,
    div_div_eq_mul_div, div_one, one_mul] at hmono
  exact hmono

private lemma radial_integrand_split {t : ℝ} (ht : 1 < t) :
    ∫ r in (1 / t)..1, r * (Real.exp (-r ^ 2) * (waveKernel t r) ^ 2) =
      (1 / 2 : ℝ) * (radialMainTerm t - (radialOscTerm1 t + radialOscTerm2 t)) := by
  have ht_pos : 0 < t := zero_lt_one.trans ht
  have hle : 1 / t ≤ 1 := (div_le_one ht_pos).mpr ht.le
  have hcont2 : IntervalIntegrable
      (fun r : ℝ ↦ Real.exp (-r ^ 2) * r⁻¹ * Real.cos (2 * t * dispersionSymbol r))
      volume (1 / t) 1 := by
    refine ContinuousOn.intervalIntegrable fun r hr ↦ ?_
    rw [Set.uIcc_of_le hle] at hr
    have hr_ne : r ≠ 0 := ((div_pos one_pos ht_pos).trans_le hr.1).ne'
    exact (((Real.continuous_exp.comp (continuous_id.pow 2).neg).continuousAt.mul
      (continuousAt_inv₀ hr_ne)).mul
      ((Real.continuous_cos.comp
        (continuous_const.mul continuous_dispersionSymbol)).continuousAt)).continuousWithinAt
  have hcont3 : IntervalIntegrable
      (fun r : ℝ ↦ Real.exp (-r ^ 2) * r * Real.cos (2 * t * dispersionSymbol r))
      volume (1 / t) 1 :=
    (Continuous.continuousOn (((Real.continuous_exp.comp (continuous_id.pow 2).neg).mul
      continuous_id).mul (Real.continuous_cos.comp
        (continuous_const.mul continuous_dispersionSymbol)))).intervalIntegrable
  have hcomb : radialMainTerm t - (radialOscTerm1 t + radialOscTerm2 t) =
      ∫ r in (1 / t)..1, Real.exp (-r ^ 2) * (1 + r ^ 2) / r -
        (Real.exp (-r ^ 2) * r⁻¹ * Real.cos (2 * t * dispersionSymbol r) +
          Real.exp (-r ^ 2) * r * Real.cos (2 * t * dispersionSymbol r)) := by
    rw [radialMainTerm, radialOscTerm1, radialOscTerm2,
      ← intervalIntegral.integral_add hcont2 hcont3,
      ← intervalIntegral.integral_sub (continuousOn_radialMainIntegrand ht).intervalIntegrable
        (hcont2.add hcont3)]
  rw [hcomb, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun r hr ↦ ?_
  rw [Set.uIcc_of_le hle] at hr
  have hr_ne : r ≠ 0 := ((div_pos one_pos ht_pos).trans_le hr.1).ne'
  have htrig : 2 * Real.sin (t * dispersionSymbol r) ^ 2 =
      1 - Real.cos (2 * t * dispersionSymbol r) := by
    have hc := Real.cos_two_mul (t * dispersionSymbol r)
    have hs := Real.sin_sq_add_cos_sq (t * dispersionSymbol r)
    rw [show 2 * (t * dispersionSymbol r) = 2 * t * dispersionSymbol r by ring] at hc
    linarith
  rw [waveKernel_eq_sin_div hr_ne, div_pow, div_eq_mul_inv (Real.sin _ ^ 2),
    ← one_add_sq_div_sq_eq_inv_dispersionSymbol_sq]
  calc r * (Real.exp (-r ^ 2) * (Real.sin (t * dispersionSymbol r) ^ 2 * ((1 + r ^ 2) / r ^ 2)))
      = (1 / 2 : ℝ) * (Real.exp (-r ^ 2) * ((1 + r ^ 2) / r)) *
          (2 * Real.sin (t * dispersionSymbol r) ^ 2) := by field_simp [hr_ne]
    _ = (1 / 2 : ℝ) * (Real.exp (-r ^ 2) * ((1 + r ^ 2) / r)) *
          (1 - Real.cos (2 * t * dispersionSymbol r)) := by rw [htrig]
    _ = (1 / 2 : ℝ) * (Real.exp (-r ^ 2) * (1 + r ^ 2) / r -
          (Real.exp (-r ^ 2) * r⁻¹ * Real.cos (2 * t * dispersionSymbol r) +
            Real.exp (-r ^ 2) * r * Real.cos (2 * t * dispersionSymbol r))) := by
        field_simp [hr_ne]

/-- For `t ≥ exp (20 * exp 1)`, the Gaussian-weighted kernel integral satisfies
`gaussianWeightedKernelIntegral t ≥ (π * exp (-1) / 2) * log t`. -/
theorem gaussianWeightedKernelIntegral_ge {t : ℝ} (ht : Real.exp (20 * Real.exp 1) ≤ t) :
    (Real.pi * Real.exp (-1) / 2) * Real.log t ≤ gaussianWeightedKernelIntegral t := by
  have hexp_gt : 1 < Real.exp (20 * Real.exp 1) := by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by positivity)
  have ht_gt : 1 < t := hexp_gt.trans_le ht
  have ht_pos : 0 < t := zero_lt_one.trans ht_gt
  have hle : 1 / t ≤ 1 := (div_le_one ht_pos).mpr ht_gt.le
  have hball2 : (volume : Measure (EuclideanSpace ℝ (Fin 2))).real
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) = Real.pi := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_two]
    simp [ENNReal.toReal_ofReal Real.pi_pos.le]
  have hrad_eq : gaussianWeightedKernelIntegral t =
      2 * Real.pi * ∫ r in Set.Ioi (0 : ℝ), r * (Real.exp (-r ^ 2) * (waveKernel t r) ^ 2) := by
    rw [gaussianWeightedKernelIntegral_def,
      integral_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin 2)))
        (fun r ↦ Real.exp (-r ^ 2) * (waveKernel t r) ^ 2)]
    simp only [finrank_euclideanSpace_fin, Nat.add_one_sub_one, pow_one, smul_eq_mul,
      nsmul_eq_mul, Nat.cast_ofNat, hball2, mul_assoc]
  have hint_ioi : IntegrableOn (fun r : ℝ ↦ r * (Real.exp (-r ^ 2) * (waveKernel t r) ^ 2))
      (Set.Ioi 0) := by
    have h := (integrable_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin 2)))
      (f := fun r ↦ Real.exp (-r ^ 2) * (waveKernel t r) ^ 2)).mp
      (integrable_gaussianWeightedKernel_dim2 t)
    simpa only [finrank_euclideanSpace_fin, Nat.add_one_sub_one, pow_one, smul_eq_mul] using h
  have hmono_ioi : ∫ r in (1 / t)..1, r * (Real.exp (-r ^ 2) * (waveKernel t r) ^ 2) ≤
      ∫ r in Set.Ioi (0 : ℝ), r * (Real.exp (-r ^ 2) * (waveKernel t r) ^ 2) := by
    rw [intervalIntegral.integral_of_le hle]
    exact setIntegral_mono_set hint_ioi
      (ae_restrict_of_forall_mem measurableSet_Ioi fun r (hr : 0 < r) ↦
        mul_nonneg hr.le (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)))
      (Eventually.of_forall fun r hr ↦ (div_pos one_pos ht_pos).trans hr.1)
  have hT2 : radialOscTerm1 t + radialOscTerm2 t ≤ 10 := by
    have h1 := abs_radialOscTerm1_le ht_gt
    have h2 := abs_radialOscTerm2_le ht_gt
    have hs : Real.sqrt 2 ≤ 19 / 13 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    linarith [le_abs_self (radialOscTerm1 t), le_abs_self (radialOscTerm2 t)]
  have hlog : 20 * Real.exp 1 ≤ Real.log t :=
    (Real.log_exp (20 * Real.exp 1)).symm.trans_le (Real.log_le_log (Real.exp_pos _) ht)
  have hT_diff : (1 / 2 : ℝ) * Real.exp (-1) * Real.log t ≤
      radialMainTerm t - (radialOscTerm1 t + radialOscTerm2 t) := by
    have hexp_inv : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; norm_num
    have h20 : 10 ≤ (1 / 2 : ℝ) * Real.exp (-1) * Real.log t := by
      have hmul := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ (1 / 2 : ℝ) * Real.exp (-1))
      linarith [hexp_inv]
    linarith [radialMainTerm_ge ht_gt]
  calc (Real.pi * Real.exp (-1) / 2) * Real.log t
      = 2 * Real.pi * ((1 / 2 : ℝ) * ((1 / 2 : ℝ) * Real.exp (-1) * Real.log t)) := by ring
    _ ≤ 2 * Real.pi *
          ((1 / 2 : ℝ) * (radialMainTerm t - (radialOscTerm1 t + radialOscTerm2 t))) := by
        gcongr
    _ = 2 * Real.pi * ∫ r in (1 / t)..1, r * (Real.exp (-r ^ 2) * (waveKernel t r) ^ 2) := by
        rw [radial_integrand_split ht_gt]
    _ ≤ 2 * Real.pi * ∫ r in Set.Ioi (0 : ℝ), r * (Real.exp (-r ^ 2) * (waveKernel t r) ^ 2) := by
        gcongr
    _ = gaussianWeightedKernelIntegral t := hrad_eq.symm

/-- In dimension `n = 2`, for every `γ ∈ (0, 1]`, there exists a constant `C > 0` such that for
any `u₁ ∈ L^{1,γ}(ℝ²)`, `∫⁻ ξ, ‖wWave 2 t u₁ ξ‖ₑ² ≥ ENNReal.ofReal (C * (∫ u₁)² * log t)` for all
sufficiently large `t > 1`. -/
theorem lemma_3_2_lowerBound_dim2 :
    ∀ γ ∈ Set.Ioc (0 : ℝ) 1, ∃ C > 0, ∀ (u₁ : EuclideanSpace ℝ (Fin 2) → ℝ),
      MemWeightedL1Gamma 2 γ u₁ → ∃ T₀ > (1 : ℝ), ∀ t ≥ T₀,
        ENNReal.ofReal (C * (∫ x, u₁ x) ^ 2 * Real.log t) ≤ ∫⁻ ξ, ‖wWave 2 t u₁ ξ‖ₑ ^ 2 := by
  intro γ hγ
  let c₀ : ℝ := Real.pi * Real.exp (-1) / 2
  have hc₀_pos : 0 < c₀ := by positivity
  refine ⟨c₀ / 4, by positivity, fun u₁ hu₁ ↦ ?_⟩
  let P : ℝ := ∫ x : EuclideanSpace ℝ (Fin 2), u₁ x
  let M : ℝ := weightedL1GammaNorm 2 γ u₁
  let U : ℝ := gaussianWeightedRemIntegral γ
  have hexp_gt : 1 < Real.exp (20 * Real.exp 1) := by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by positivity)
  by_cases hP : P = 0
  · refine ⟨2, by norm_num, fun t _ ↦ ?_⟩
    rw [show (∫ x : EuclideanSpace ℝ (Fin 2), u₁ x) = 0 from hP]; simp
  · have hP_sq : 0 < P ^ 2 := sq_pos_of_ne_zero hP
    let T₁ : ℝ := Real.exp (20 * Real.exp 1)
    let T₂ : ℝ := Real.exp (16 * M ^ 2 * U / (c₀ * P ^ 2))
    refine ⟨max T₁ T₂, hexp_gt.trans_le (le_max_left _ _), fun t ht ↦ ?_⟩
    have ht1 : T₁ ≤ t := (le_max_left _ _).trans ht
    have ht2 : T₂ ≤ t := (le_max_right _ _).trans ht
    let g₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun ξ ↦
      Real.exp (-‖ξ‖ ^ 2) * (waveKernel t ‖ξ‖) ^ 2
    let g₂ : EuclideanSpace ℝ (Fin 2) → ℝ := fun ξ ↦
      Real.exp (-‖ξ‖ ^ 2) * ‖ξ‖ ^ (2 * γ) / (dispersionSymbol ‖ξ‖) ^ 2
    let h : EuclideanSpace ℝ (Fin 2) → ℝ := fun ξ ↦
      (1 / 2 : ℝ) * P ^ 2 * g₁ ξ - 4 * M ^ 2 * g₂ ξ
    have hg1_int : Integrable g₁ volume := integrable_gaussianWeightedKernel_dim2 t
    have hg2_int : Integrable g₂ volume := integrable_gaussianWeightedRem_dim2 hγ
    have hh_int : Integrable h volume := (hg1_int.const_mul _).sub (hg2_int.const_mul _)
    have hh_eq : ∫ ξ, h ξ =
        (1 / 2 : ℝ) * P ^ 2 * gaussianWeightedKernelIntegral t - 4 * M ^ 2 * U := by
      rw [integral_sub (hg1_int.const_mul _) (hg2_int.const_mul _),
        integral_const_mul, integral_const_mul]
      rfl
    have hh_pt : ∀ ξ : EuclideanSpace ℝ (Fin 2), h ξ ≤ ‖wWave 2 t u₁ ξ‖ ^ 2 := by
      intro ξ
      have hexp_nn : 0 ≤ Real.exp (-‖ξ‖ ^ 2) := (Real.exp_pos _).le
      have hexp_le : Real.exp (-‖ξ‖ ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
      have hrem_pt : ‖ξ‖ ^ (2 * γ) * (waveKernel t ‖ξ‖) ^ 2 ≤
          ‖ξ‖ ^ (2 * γ) / (dispersionSymbol ‖ξ‖) ^ 2 := by
        by_cases hξ0 : ξ = 0
        · subst hξ0
          rw [norm_zero, Real.zero_rpow (by linarith [hγ.1] : 2 * γ ≠ 0), zero_mul, zero_div]
        · have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ0
          exact (mul_le_mul_of_nonneg_left
            (waveKernel_sq_le_inv_dispersionSymbol_sq hξ_pos.ne')
            (Real.rpow_nonneg hξ_pos.le _)).trans_eq (div_eq_mul_inv _ _).symm
      have hmul := mul_le_mul_of_nonneg_left (sq_norm_wWave_ge hγ hu₁ t ξ) hexp_nn
      have h4 : Real.exp (-‖ξ‖ ^ 2) * ((2 * ‖ξ‖ ^ γ * M) ^ 2 * (waveKernel t ‖ξ‖) ^ 2) ≤
          4 * M ^ 2 * g₂ ξ := by
        calc Real.exp (-‖ξ‖ ^ 2) * ((2 * ‖ξ‖ ^ γ * M) ^ 2 * (waveKernel t ‖ξ‖) ^ 2)
            = 4 * M ^ 2 * (Real.exp (-‖ξ‖ ^ 2) * (‖ξ‖ ^ (2 * γ) * (waveKernel t ‖ξ‖) ^ 2)) := by
              rw [← rpow_sq_eq (norm_nonneg ξ)]; ring
          _ ≤ 4 * M ^ 2 * g₂ ξ := by
              simpa only [g₂, mul_div_assoc] using
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrem_pt hexp_nn)
                  (by positivity)
      have hw_le := mul_le_of_le_one_left (sq_nonneg ‖wWave 2 t u₁ ξ‖) hexp_le
      have hg1_eq : Real.exp (-‖ξ‖ ^ 2) * ((1 / 2 : ℝ) * P ^ 2 * (waveKernel t ‖ξ‖) ^ 2) =
          (1 / 2 : ℝ) * P ^ 2 * g₁ ξ := by simp only [g₁]; ring
      dsimp only [h]; linarith
    have hlog_tail : 16 * M ^ 2 * U / (c₀ * P ^ 2) ≤ Real.log t :=
      (Real.log_exp (16 * M ^ 2 * U / (c₀ * P ^ 2))).symm.trans_le
        (Real.log_le_log (Real.exp_pos _) ht2)
    have hrem_bd : 4 * M ^ 2 * U ≤ (c₀ / 4) * P ^ 2 * Real.log t := by
      have h1 := (div_le_iff₀ (mul_pos hc₀_pos hP_sq)).mp hlog_tail; linarith
    have hmain_bd : (c₀ / 4) * P ^ 2 * Real.log t ≤ ∫ ξ, h ξ := by
      rw [hh_eq]
      have hk_bd : c₀ * Real.log t ≤ gaussianWeightedKernelIntegral t :=
        gaussianWeightedKernelIntegral_ge ht1
      have hk_mul := mul_le_mul_of_nonneg_left hk_bd (by positivity : 0 ≤ (1 / 2 : ℝ) * P ^ 2)
      linarith
    have hlin := ofReal_integral_le_lintegral hh_int (F := fun ξ ↦ ‖wWave 2 t u₁ ξ‖ₑ ^ 2)
      (.of_forall fun ξ ↦ by
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (hh_pt ξ))
    exact (ENNReal.ofReal_le_ofReal hmain_bd).trans hlin

/-- `L²`-integral version in dimension `n = 2`: when `u₁ ∈ L^{1,γ}(ℝ²) ∩ L²(ℝ²)` with
`γ ∈ (0, 1]`, `C * (∫ u₁)² * log t ≤ ∫ ‖wWave 2 t u₁ ξ‖²` for sufficiently large `t > 1`. -/
theorem lemma_3_2_lowerBound_dim2_of_memLp :
    ∀ γ ∈ Set.Ioc (0 : ℝ) 1, ∃ C > 0, ∀ (u₁ : EuclideanSpace ℝ (Fin 2) → ℝ),
      MemWeightedL1Gamma 2 γ u₁ → MemLp u₁ 2 volume → ∃ T₀ > (1 : ℝ), ∀ t ≥ T₀,
        C * (∫ x, u₁ x) ^ 2 * Real.log t ≤ ∫ ξ, ‖wWave 2 t u₁ ξ‖ ^ 2 := by
  intro γ hγ
  obtain ⟨C, hC_pos, hmain⟩ := lemma_3_2_lowerBound_dim2 γ hγ
  refine ⟨C, hC_pos, fun u₁ hu₁ hu₁₂ ↦ ?_⟩
  obtain ⟨T₀, hT₀, ht_bound⟩ := hmain u₁ hu₁
  exact ⟨T₀, hT₀, fun t ht ↦
    integral_norm_sq_wWave_ge_of_lintegral t hu₁.integrable hu₁₂ (ht_bound t ht)⟩

end DimTwo

end Papers.arxiv_2307_13329
