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

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# L²-Upper Bound Estimates for Wave Equations with Higher Derivative Terms

Upper bound estimates in Fourier space for the solution `w(t, ξ) = waveKernel t ‖ξ‖ * w₁(ξ)` of
`u_tt - Δu - Δu_tt = 0` on `ℝⁿ` with `u₀ = 0` and `u₁ ∈ L¹(ℝⁿ) ∩ L²(ℝⁿ)`, covering dimensions
`n = 1`, `n = 2`, and `n ≥ 3`.

## Main declarations

* `Papers.arxiv_2307_13329.integrable_norm_waveFreqMultiplier_mul_paperFourier_sq`:
  integrability of `ξ ↦ ‖waveFreqMultiplier n t ξ * paperFourier (fun x ↦ (u₁ x : ℂ)) ξ‖ ^ 2`.
* `Papers.arxiv_2307_13329.integral_norm_paperFourier_sq_eq`:
  Plancherel identity `∫ ξ, ‖paperFourier (fun x ↦ (u₁ x : ℂ)) ξ‖ ^ 2 = (2π)ⁿ ‖u₁‖_{L²}²`.
* `Papers.arxiv_2307_13329.lemma_4_1_upperBound_dim1`:
  one-dimensional `L²` upper bound `O(‖u₁‖_{L²}² + ‖u₁‖_{L¹}² t)` for `t ≥ 1`.
* `Papers.arxiv_2307_13329.radiusB`, `Papers.arxiv_2307_13329.radiusC`:
  two-dimensional frequency cutoff thresholds `B(t)` and `C(t)`.
* `Papers.arxiv_2307_13329.lowFreqRadius_lt_radiusB_lt_radiusC`:
  strict ordering `0 < A(t) < B(t) < C(t)` for `t ≥ exp 2`.
* `Papers.arxiv_2307_13329.lemma_4_2_upperBound_dim2`:
  two-dimensional `L²` upper bound `O((‖u₁‖_{L²}² + ‖u₁‖_{L¹}²) log t)` for `t ≥ exp 2`.
* `Papers.arxiv_2307_13329.upperBound_wWave_highDim`:
  higher-dimensional (`n ≥ 3`) uniform-in-time upper bound `O(‖u₁‖_{L²}² + ‖u₁‖_{L¹}²)` for `t ≥ 0`.

## Source correspondence

`main.tex` (`arXiv:2307.13329`, 2023-07-25):
* Section 4, `\eqref{i-14}`, `\eqref{15}`, `\eqref{155-1}`, `\eqref{16}`, and `\label{lem3}`:
  `Papers.arxiv_2307_13329.lemma_4_1_upperBound_dim1`.
* Section 4, `\eqref{17}`–`\eqref{22}` and `\label{lem44}`:
  `Papers.arxiv_2307_13329.radiusB`, `Papers.arxiv_2307_13329.radiusC`,
  `Papers.arxiv_2307_13329.lowFreqRadius_lt_radiusB_lt_radiusC`,
  `Papers.arxiv_2307_13329.lemma_4_2_upperBound_dim2`.
* Section 5, `\eqref{i-14-1}`–`\eqref{16-1}` and `\label{lem4}`:
  `Papers.arxiv_2307_13329.upperBound_wWave_highDim`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2307_13329

open MeasureTheory Filter Topology Real
open scoped ENNReal

/-! ### Integrability, Plancherel, and Frequency-Multiplier Helpers -/

section IntegrabilityAndPlancherel

private def wWaveIntegrand {n : ℕ} (t : ℝ) (u₁ : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖waveFreqMultiplier n t ξ * paperFourier (fun x ↦ (u₁ x : ℂ)) ξ‖ ^ 2

private lemma memLp_ofReal_complex {n : ℕ} {u₁ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu₁ : MemLp u₁ 2 volume) :
    MemLp (fun x : EuclideanSpace ℝ (Fin n) ↦ (u₁ x : ℂ)) 2 volume :=
  hu₁.ofReal

private lemma memLp_paperFourier_two {n : ℕ} {u₁ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu₁ : Integrable u₁ volume) (hu₁₂ : MemLp u₁ 2 volume) :
    MemLp (paperFourier (fun x ↦ (u₁ x : ℂ))) 2 volume := by
  have hf₁ : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ (u₁ x : ℂ)) volume := hu₁.ofReal
  exact (Lp.memLp (paperFourierL2 n ((memLp_ofReal_complex hu₁₂).toLp _))).ae_eq
    (coeFn_paperFourierL2_toLp_ae hf₁ (memLp_ofReal_complex hu₁₂))

private lemma integrable_norm_paperFourier_sq {n : ℕ} {u₁ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu₁ : Integrable u₁ volume) (hu₁₂ : MemLp u₁ 2 volume) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      ‖paperFourier (fun x ↦ (u₁ x : ℂ)) ξ‖ ^ 2) volume :=
  (memLp_paperFourier_two hu₁ hu₁₂).integrable_norm_pow two_ne_zero

/-- Global integrability of the frequency-space wave energy integrand
`ξ ↦ ‖waveFreqMultiplier n t ξ * paperFourier (fun x ↦ (u₁ x : ℂ)) ξ‖ ^ 2` for
`u₁ ∈ L¹(ℝⁿ) ∩ L²(ℝⁿ)`. -/
theorem integrable_norm_waveFreqMultiplier_mul_paperFourier_sq {n : ℕ} (t : ℝ)
    {u₁ : EuclideanSpace ℝ (Fin n) → ℝ} (hu₁ : Integrable u₁ volume)
    (hu₁₂ : MemLp u₁ 2 volume) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      ‖waveFreqMultiplier n t ξ * paperFourier (fun x ↦ (u₁ x : ℂ)) ξ‖ ^ 2) volume := by
  have hf₁ : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ (u₁ x : ℂ)) volume := hu₁.ofReal
  have hcont : Continuous (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      ‖waveFreqMultiplier n t ξ * paperFourier (fun x ↦ (u₁ x : ℂ)) ξ‖ ^ 2) :=
    (((continuous_waveFreqMultiplier n t).mul
      (continuous_paperFourier hf₁)).norm).pow 2
  refine ((integrable_norm_paperFourier_sq hu₁ hu₁₂).const_mul (t ^ 2)).mono'
    hcont.aestronglyMeasurable (.of_forall fun ξ ↦ ?_)
  have hmul : ‖waveFreqMultiplier n t ξ‖ ≤ |t| := norm_waveFreqMultiplier_le n t ξ
  have hsq : ‖waveFreqMultiplier n t ξ‖ ^ 2 ≤ t ^ 2 := by
    calc ‖waveFreqMultiplier n t ξ‖ ^ 2 ≤ |t| ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hmul 2
      _ = t ^ 2 := sq_abs t
  rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)

/-- Plancherel squared-norm identity for `paperFourier` applied to a real-valued `L¹ ∩ L²`
function: `∫ ξ, ‖paperFourier (fun x ↦ (u₁ x : ℂ)) ξ‖ ^ 2 = (2π)ⁿ ‖u₁‖_{L²}²`. -/
theorem integral_norm_paperFourier_sq_eq {n : ℕ} {u₁ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu₁ : Integrable u₁ volume) (hu₁₂ : MemLp u₁ 2 volume) :
    ∫ ξ : EuclideanSpace ℝ (Fin n), ‖paperFourier (fun x ↦ (u₁ x : ℂ)) ξ‖ ^ 2 =
      (2 * Real.pi) ^ n * (eLpNorm u₁ 2 volume).toReal ^ 2 := by
  have hf₁ : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ (u₁ x : ℂ)) volume := hu₁.ofReal
  rw [integral_norm_sq_paperFourier_eq hf₁ (memLp_ofReal_complex hu₁₂)]
  have hnorm : ∫ x : EuclideanSpace ℝ (Fin n), ‖(u₁ x : ℂ)‖ ^ 2 =
      ∫ x : EuclideanSpace ℝ (Fin n), ‖u₁ x‖ ^ 2 :=
    integral_congr_ae (.of_forall fun x ↦ by simp)
  rw [hnorm, ← MemLp.norm_toLp_sq hu₁₂, Lp.norm_toLp]

private lemma norm_paperFourier_real_le_integral_abs {n : ℕ}
    (u₁ : EuclideanSpace ℝ (Fin n) → ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    ‖paperFourier (fun x ↦ (u₁ x : ℂ)) ξ‖ ≤ ∫ x : EuclideanSpace ℝ (Fin n), |u₁ x| := by
  refine (norm_paperFourier_le_integral_abs (fun x ↦ (u₁ x : ℂ)) ξ).trans_eq ?_
  exact integral_congr_ae (.of_forall fun x ↦ by simp)

private lemma wWaveIntegrand_le_mul_integral_abs_sq {n : ℕ} (t : ℝ)
    (u₁ : EuclideanSpace ℝ (Fin n) → ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    wWaveIntegrand t u₁ ξ ≤
      ‖waveFreqMultiplier n t ξ‖ ^ 2 * (∫ x : EuclideanSpace ℝ (Fin n), |u₁ x|) ^ 2 := by
  rw [wWaveIntegrand, norm_mul, mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_paperFourier_real_le_integral_abs u₁ ξ) 2

private lemma wWaveIntegrand_le_sq_mul_integral_abs_sq {n : ℕ} (t : ℝ)
    (u₁ : EuclideanSpace ℝ (Fin n) → ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    wWaveIntegrand t u₁ ξ ≤ t ^ 2 * (∫ x : EuclideanSpace ℝ (Fin n), |u₁ x|) ^ 2 := by
  refine (wWaveIntegrand_le_mul_integral_abs_sq t u₁ ξ).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  calc ‖waveFreqMultiplier n t ξ‖ ^ 2 ≤ |t| ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_waveFreqMultiplier_le n t ξ) 2
    _ = t ^ 2 := sq_abs t

private lemma norm_waveFreqMultiplier_sq_le_inv_dispersionSymbol_sq {n : ℕ} (t : ℝ)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : 0 < ‖ξ‖) :
    ‖waveFreqMultiplier n t ξ‖ ^ 2 ≤ (dispersionSymbol ‖ξ‖ ^ 2)⁻¹ := by
  have hd_pos : 0 < dispersionSymbol ‖ξ‖ := by
    rw [dispersionSymbol_def]
    exact div_pos hξ (Real.sqrt_pos.mpr (by positivity))
  have hle : ‖waveFreqMultiplier n t ξ‖ ≤ (dispersionSymbol ‖ξ‖)⁻¹ := by
    rw [waveFreqMultiplier_def, Complex.norm_real, Real.norm_eq_abs,
      waveKernel_eq_sin_div hξ.ne', abs_div, abs_of_pos hd_pos, ← one_div]
    exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hd_pos.le
  calc ‖waveFreqMultiplier n t ξ‖ ^ 2 ≤ ((dispersionSymbol ‖ξ‖)⁻¹) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ = (dispersionSymbol ‖ξ‖ ^ 2)⁻¹ := by rw [inv_pow]

private lemma norm_waveFreqMultiplier_sq_le_one_add_sq_div_sq {n : ℕ} (t : ℝ)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : 0 < ‖ξ‖) :
    ‖waveFreqMultiplier n t ξ‖ ^ 2 ≤ (1 + ‖ξ‖ ^ 2) / ‖ξ‖ ^ 2 :=
  (norm_waveFreqMultiplier_sq_le_inv_dispersionSymbol_sq t hξ).trans_eq
    (one_add_sq_div_sq_eq_inv_dispersionSymbol_sq ‖ξ‖).symm

private lemma integrableOn_radial_iff {n : ℕ} (hn : 1 ≤ n) (g : ℝ → ℝ) {s : Set ℝ}
    (hs_meas : MeasurableSet s) (hs_sub : s ⊆ Set.Ioi 0) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ s.indicator g ‖ξ‖) volume ↔
      IntegrableOn (fun r : ℝ ↦ r ^ (n - 1) * g r) s volume := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  rw [integrable_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin n)))
      (f := s.indicator g), finrank_euclideanSpace_fin]
  have heq : (fun r : ℝ ↦ r ^ (n - 1) • s.indicator g r) =
      s.indicator (fun r : ℝ ↦ r ^ (n - 1) * g r) := by
    ext r
    by_cases hr : r ∈ s <;> simp [hr]
  rw [heq]
  constructor
  · intro h
    rw [MeasureTheory.integrableOn_iff_integrable_of_support_subset] at h
    · exact (integrable_indicator_iff hs_meas).mp h
    · exact Set.support_indicator_subset.trans hs_sub
  · intro h
    exact ((integrable_indicator_iff hs_meas).mpr h).integrableOn

private lemma integral_radial_eq {n : ℕ} (hn : 1 ≤ n) (g : ℝ → ℝ) {s : Set ℝ}
    (hs_meas : MeasurableSet s) (hs_sub : s ⊆ Set.Ioi 0) :
    ∫ ξ : EuclideanSpace ℝ (Fin n), s.indicator g ‖ξ‖ =
      sphereArea n * ∫ r in s, r ^ (n - 1) * g r := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have harea : (n : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) =
      sphereArea n := by
    rw [sphereArea_def, Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin]
  rw [integral_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin n)))
      (f := s.indicator g), finrank_euclideanSpace_fin, nsmul_eq_mul, smul_eq_mul,
      ← mul_assoc, harea]
  congr 1
  have heq : ∀ r ∈ Set.Ioi (0 : ℝ),
      r ^ (n - 1) • s.indicator g r = s.indicator (fun r : ℝ ↦ r ^ (n - 1) * g r) r := by
    intro r _
    by_cases hr : r ∈ s <;> simp [hr]
  rw [setIntegral_congr_fun measurableSet_Ioi heq, setIntegral_indicator hs_meas,
    Set.inter_eq_right.mpr hs_sub]

end IntegrabilityAndPlancherel

/-! ### Dimension `n = 1` Upper Bound -/

section DimOneUpperBound

private lemma lowFreqRadius_le_inv_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    lowFreqRadius t ≤ t⁻¹ := by
  have hδ : deltaZero = (1 / 2 : ℝ) := deltaZero_def
  have hsub : (t / 2) ^ 2 ≤ t ^ 2 - (1 / 2 : ℝ) ^ 2 := by nlinarith
  have hsqrt_pos : 0 < Real.sqrt (t ^ 2 - (1 / 2 : ℝ) ^ 2) :=
    Real.sqrt_pos.mpr (by nlinarith)
  have hsqrt : t / 2 ≤ Real.sqrt (t ^ 2 - (1 / 2 : ℝ) ^ 2) := by
    calc t / 2 = Real.sqrt ((t / 2) ^ 2) := (Real.sqrt_sq (by linarith)).symm
      _ ≤ Real.sqrt (t ^ 2 - (1 / 2 : ℝ) ^ 2) := Real.sqrt_le_sqrt hsub
  rw [lowFreqRadius_def, hδ, div_le_iff₀ hsqrt_pos]
  calc (1 / 2 : ℝ) = t⁻¹ * (t / 2) := by field_simp [show t ≠ 0 by linarith]
    _ ≤ t⁻¹ * Real.sqrt (t ^ 2 - (1 / 2 : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hsqrt (by positivity)

private lemma inv_lowFreqRadius_le_two_mul_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    (lowFreqRadius t)⁻¹ ≤ 2 * t := by
  have hδ : deltaZero = (1 / 2 : ℝ) := deltaZero_def
  have hsqrt : Real.sqrt (t ^ 2 - (1 / 2 : ℝ) ^ 2) ≤ t := by
    calc Real.sqrt (t ^ 2 - (1 / 2 : ℝ) ^ 2) ≤ Real.sqrt (t ^ 2) :=
          Real.sqrt_le_sqrt (by linarith)
      _ = t := Real.sqrt_sq (by linarith)
  rw [lowFreqRadius_def, inv_div, div_le_iff₀ deltaZero_mem_Ioo.1, hδ]
  linarith

private lemma upperBound_dim1_lowFreq {u₁ : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hu₁ : Integrable u₁ volume) (hu₁₂ : MemLp u₁ 2 volume) {t : ℝ} (ht : 1 ≤ t) :
    ∫ ξ in lowFreqSet 1 t, wWaveIntegrand t u₁ ξ ≤
      2 * (∫ x : EuclideanSpace ℝ (Fin 1), |u₁ x|) ^ 2 * t := by
  have ht_pos : 0 < t := by positivity
  have hδt : deltaZero < t := deltaZero_mem_Ioo.2.trans_le ht
  have hr_pos : 0 < lowFreqRadius t := lowFreqRadius_pos hδt
  have hint : IntegrableOn (wWaveIntegrand t u₁) (lowFreqSet 1 t) volume :=
    (integrable_norm_waveFreqMultiplier_mul_paperFourier_sq t hu₁ hu₁₂).integrableOn
  have hconst : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 1) ↦
      t ^ 2 * (∫ x : EuclideanSpace ℝ (Fin 1), |u₁ x|) ^ 2) (lowFreqSet 1 t) volume := by
    refine integrableOn_const (hs := ?_)
    have hset : lowFreqSet 1 t = Metric.closedBall 0 (lowFreqRadius t) := by
      ext ξ; simp [mem_lowFreqSet_iff, Metric.mem_closedBall, dist_zero_right]
    rw [hset]
    exact measure_closedBall_lt_top.ne
  have hmono := setIntegral_mono_on hint hconst (measurableSet_lowFreqSet 1 t) fun ξ _ ↦
    wWaveIntegrand_le_sq_mul_integral_abs_sq t u₁ ξ
  have hvol : volume.real (lowFreqSet 1 t) = 2 * lowFreqRadius t := by
    have hball := InnerProductSpace.volume_closedBall_of_dim_odd
      (E := EuclideanSpace ℝ (Fin 1)) (k := 0) (by simp) 0 (lowFreqRadius t)
    have hset : lowFreqSet 1 t = Metric.closedBall 0 (lowFreqRadius t) := by
      ext ξ; simp [mem_lowFreqSet_iff, Metric.mem_closedBall, dist_zero_right]
    have hdf : (1 : ℕ).doubleFactorial = 1 := rfl
    rw [hset, Measure.real, hball]
    simp only [finrank_euclideanSpace_fin, pow_one, pow_zero, one_mul, hdf]
    norm_num
    rw [ENNReal.toReal_ofReal hr_pos.le, mul_comm]
  rw [setIntegral_const, smul_eq_mul, hvol] at hmono
  calc ∫ ξ in lowFreqSet 1 t, wWaveIntegrand t u₁ ξ
      ≤ 2 * lowFreqRadius t * (t ^ 2 * (∫ x, |u₁ x|) ^ 2) := hmono
    _ ≤ 2 * t⁻¹ * (t ^ 2 * (∫ x, |u₁ x|) ^ 2) := by
        gcongr; exact lowFreqRadius_le_inv_of_one_le ht
    _ = 2 * (∫ x, |u₁ x|) ^ 2 * t := by field_simp [ht_pos.ne']

private lemma upperBound_dim1_highFreq {u₁ : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hu₁ : Integrable u₁ volume) (hu₁₂ : MemLp u₁ 2 volume) {t : ℝ} (ht : 1 ≤ t) :
    ∫ ξ in (lowFreqSet 1 t)ᶜ, wWaveIntegrand t u₁ ξ ≤
      4 * (∫ x : EuclideanSpace ℝ (Fin 1), |u₁ x|) ^ 2 * t +
        2 * Real.pi * (eLpNorm u₁ 2 volume).toReal ^ 2 := by
  have hδt : deltaZero < t := deltaZero_mem_Ioo.2.trans_le ht
  have hr_pos : 0 < lowFreqRadius t := lowFreqRadius_pos hδt
  let s : Set ℝ := Set.Ioi (lowFreqRadius t)
  have hs_sub : s ⊆ Set.Ioi 0 := Set.Ioi_subset_Ioi hr_pos.le
  have hrad_int : Integrable (fun ξ : EuclideanSpace ℝ (Fin 1) ↦
      s.indicator (fun r ↦ r ^ (-2 : ℝ)) ‖ξ‖) volume := by
    rw [integrableOn_radial_iff (le_refl 1) _ measurableSet_Ioi hs_sub]
    have heq : (fun r : ℝ ↦ r ^ (1 - 1) * r ^ (-2 : ℝ)) = fun r ↦ r ^ (-2 : ℝ) := by
      ext r; simp
    rw [heq]
    exact integrableOn_Ioi_rpow_of_lt (by norm_num) hr_pos
  have hrad_val : ∫ ξ : EuclideanSpace ℝ (Fin 1),
      s.indicator (fun r ↦ r ^ (-2 : ℝ)) ‖ξ‖ = 2 * (lowFreqRadius t)⁻¹ := by
    rw [integral_radial_eq (le_refl 1) _ measurableSet_Ioi hs_sub, sphereArea_one,
      setIntegral_congr_fun (g := fun r : ℝ ↦ r ^ (-2 : ℝ)) measurableSet_Ioi
        (fun r _ ↦ by dsimp only; simp),
      integral_Ioi_rpow_of_lt (a := -2) (by norm_num) hr_pos,
      show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
    ring
  let I₁ := (∫ x : EuclideanSpace ℝ (Fin 1), |u₁ x|) ^ 2
  have hdom_int : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin 1) ↦
      s.indicator (fun r ↦ r ^ (-2 : ℝ)) ‖ξ‖ * I₁ +
        ‖paperFourier (fun x ↦ (u₁ x : ℂ)) ξ‖ ^ 2) (lowFreqSet 1 t)ᶜ volume :=
    ((hrad_int.mul_const I₁).add (integrable_norm_paperFourier_sq hu₁ hu₁₂)).integrableOn
  have hint : IntegrableOn (wWaveIntegrand t u₁) (lowFreqSet 1 t)ᶜ volume :=
    (integrable_norm_waveFreqMultiplier_mul_paperFourier_sq t hu₁ hu₁₂).integrableOn
  have hpt : ∀ ξ ∈ (lowFreqSet 1 t)ᶜ, wWaveIntegrand t u₁ ξ ≤
      s.indicator (fun r ↦ r ^ (-2 : ℝ)) ‖ξ‖ * I₁ +
        ‖paperFourier (fun x ↦ (u₁ x : ℂ)) ξ‖ ^ 2 := by
    intro ξ hξ
    have hgt : lowFreqRadius t < ‖ξ‖ := by
      simpa [Set.mem_compl_iff, mem_lowFreqSet_iff] using hξ
    have hξ_pos : 0 < ‖ξ‖ := hr_pos.trans hgt
    have hind : s.indicator (fun r ↦ r ^ (-2 : ℝ)) ‖ξ‖ = ‖ξ‖ ^ (-2 : ℝ) :=
      Set.indicator_of_mem hgt _
    have hsplit : (1 + ‖ξ‖ ^ 2) / ‖ξ‖ ^ 2 = ‖ξ‖ ^ (-2 : ℝ) + 1 := by
      rw [add_div, div_self (pow_ne_zero 2 hξ_pos.ne'), Real.rpow_neg hξ_pos.le,
        Real.rpow_two, one_div]
    calc wWaveIntegrand t u₁ ξ
        = ‖waveFreqMultiplier 1 t ξ‖ ^ 2 *
            ‖paperFourier (fun x ↦ (u₁ x : ℂ)) ξ‖ ^ 2 := by
          rw [wWaveIntegrand, norm_mul, mul_pow]
      _ ≤ ((1 + ‖ξ‖ ^ 2) / ‖ξ‖ ^ 2) *
            ‖paperFourier (fun x ↦ (u₁ x : ℂ)) ξ‖ ^ 2 :=
          mul_le_mul_of_nonneg_right
            (norm_waveFreqMultiplier_sq_le_one_add_sq_div_sq t hξ_pos) (sq_nonneg _)
      _ = ‖ξ‖ ^ (-2 : ℝ) * ‖paperFourier (fun x ↦ (u₁ x : ℂ)) ξ‖ ^ 2 +
            ‖paperFourier (fun x ↦ (u₁ x : ℂ)) ξ‖ ^ 2 := by rw [hsplit]; ring
      _ ≤ s.indicator (fun r ↦ r ^ (-2 : ℝ)) ‖ξ‖ * I₁ +
            ‖paperFourier (fun x ↦ (u₁ x : ℂ)) ξ‖ ^ 2 := by
          rw [hind]
          gcongr
          exact pow_le_pow_left₀ (norm_nonneg _) (norm_paperFourier_real_le_integral_abs u₁ ξ) 2
  have hmono := setIntegral_mono_on hint hdom_int (measurableSet_lowFreqSet 1 t).compl hpt
  rw [integral_add ((hrad_int.mul_const I₁).integrableOn)
      (integrable_norm_paperFourier_sq hu₁ hu₁₂).integrableOn] at hmono
  have hterm1 : ∫ ξ in (lowFreqSet 1 t)ᶜ, s.indicator (fun r ↦ r ^ (-2 : ℝ)) ‖ξ‖ * I₁ ≤
      4 * I₁ * t := by
    rw [integral_mul_const]
    calc (∫ ξ in (lowFreqSet 1 t)ᶜ, s.indicator (fun r ↦ r ^ (-2 : ℝ)) ‖ξ‖) * I₁
        ≤ (∫ ξ : EuclideanSpace ℝ (Fin 1), s.indicator (fun r ↦ r ^ (-2 : ℝ)) ‖ξ‖) * I₁ := by
          refine mul_le_mul_of_nonneg_right
            (setIntegral_le_integral hrad_int (.of_forall fun ξ ↦ ?_)) (sq_nonneg _)
          exact Set.indicator_nonneg (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _
      _ = 2 * (lowFreqRadius t)⁻¹ * I₁ := by rw [hrad_val]
      _ ≤ 2 * (2 * t) * I₁ := by
          gcongr; exact inv_lowFreqRadius_le_two_mul_of_one_le ht
      _ = 4 * I₁ * t := by ring
  have hterm2 : ∫ ξ in (lowFreqSet 1 t)ᶜ, ‖paperFourier (fun x ↦ (u₁ x : ℂ)) ξ‖ ^ 2 ≤
      2 * Real.pi * (eLpNorm u₁ 2 volume).toReal ^ 2 := by
    calc ∫ ξ in (lowFreqSet 1 t)ᶜ, ‖paperFourier (fun x ↦ (u₁ x : ℂ)) ξ‖ ^ 2
        ≤ ∫ ξ : EuclideanSpace ℝ (Fin 1), ‖paperFourier (fun x ↦ (u₁ x : ℂ)) ξ‖ ^ 2 :=
          setIntegral_le_integral (integrable_norm_paperFourier_sq hu₁ hu₁₂)
            (.of_forall fun _ ↦ sq_nonneg _)
      _ = 2 * Real.pi * (eLpNorm u₁ 2 volume).toReal ^ 2 := by
          simpa using integral_norm_paperFourier_sq_eq hu₁ hu₁₂
  linarith

/-- One-dimensional `L²`-upper bound estimate: for `u₁ ∈ L¹(ℝ) ∩ L²(ℝ)` and `t ≥ 1`,
`∫ ξ, ‖waveFreqMultiplier 1 t ξ * paperFourier u₁ ξ‖² ≤ C (‖u₁‖_{L²}² + ‖u₁‖_{L¹}² t)`. -/
theorem lemma_4_1_upperBound_dim1 :
    ∃ C > 0, ∃ T₀ ≥ (1 : ℝ),
      ∀ (u₁ : EuclideanSpace ℝ (Fin 1) → ℝ),
        Integrable u₁ volume → MemLp u₁ 2 volume → ∀ t ≥ T₀,
          ∫ ξ : EuclideanSpace ℝ (Fin 1),
            ‖waveFreqMultiplier 1 t ξ * paperFourier (fun x ↦ (u₁ x : ℂ)) ξ‖ ^ 2 ≤
              C * ((eLpNorm u₁ 2 volume).toReal ^ 2 +
                (∫ x : EuclideanSpace ℝ (Fin 1), |u₁ x|) ^ 2 * t) := by
  refine ⟨2 * Real.pi, by positivity, 1, le_rfl, fun u₁ hu₁ hu₁₂ t ht ↦ ?_⟩
  have hint : Integrable (wWaveIntegrand t u₁) volume :=
    integrable_norm_waveFreqMultiplier_mul_paperFourier_sq t hu₁ hu₁₂
  have hsplit : ∫ ξ : EuclideanSpace ℝ (Fin 1), wWaveIntegrand t u₁ ξ =
      (∫ ξ in lowFreqSet 1 t, wWaveIntegrand t u₁ ξ) +
        (∫ ξ in (lowFreqSet 1 t)ᶜ, wWaveIntegrand t u₁ ξ) :=
    (integral_add_compl (measurableSet_lowFreqSet 1 t) hint).symm
  have h1 := upperBound_dim1_lowFreq hu₁ hu₁₂ ht
  have h2 := upperBound_dim1_highFreq hu₁ hu₁₂ ht
  have hpi : (6 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hnonneg : 0 ≤ (∫ x : EuclideanSpace ℝ (Fin 1), |u₁ x|) ^ 2 * t :=
    mul_nonneg (sq_nonneg _) (by linarith)
  calc ∫ ξ : EuclideanSpace ℝ (Fin 1), wWaveIntegrand t u₁ ξ
      ≤ 2 * Real.pi * (eLpNorm u₁ 2 volume).toReal ^ 2 +
          6 * ((∫ x : EuclideanSpace ℝ (Fin 1), |u₁ x|) ^ 2 * t) := by linarith
    _ ≤ 2 * Real.pi * (eLpNorm u₁ 2 volume).toReal ^ 2 +
          2 * Real.pi * ((∫ x : EuclideanSpace ℝ (Fin 1), |u₁ x|) ^ 2 * t) := by
        gcongr
    _ = 2 * Real.pi * ((eLpNorm u₁ 2 volume).toReal ^ 2 +
          (∫ x : EuclideanSpace ℝ (Fin 1), |u₁ x|) ^ 2 * t) := by ring

end DimOneUpperBound

/-! ### Dimension `n = 2` Upper Bound -/

section DimTwoUpperBound

/-- Intermediate frequency cutoff `B(t) = δ₀ / √(t - δ₀²)`. -/
def radiusB (t : ℝ) : ℝ := deltaZero / Real.sqrt (t - deltaZero ^ 2)

/-- Definitional unfolding of `radiusB`. -/
theorem radiusB_def (t : ℝ) : radiusB t = deltaZero / Real.sqrt (t - deltaZero ^ 2) := rfl

/-- Upper frequency cutoff `C(t) = δ₀ / √(log t - δ₀²)`. -/
def radiusC (t : ℝ) : ℝ := deltaZero / Real.sqrt (Real.log t - deltaZero ^ 2)

/-- Definitional unfolding of `radiusC`. -/
theorem radiusC_def (t : ℝ) : radiusC t = deltaZero / Real.sqrt (Real.log t - deltaZero ^ 2) := rfl

private lemma log_ge_two_of_exp_two_le {t : ℝ} (ht : Real.exp 2 ≤ t) : 2 ≤ Real.log t := by
  calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
    _ ≤ Real.log t := Real.log_le_log (Real.exp_pos 2) ht

private lemma three_le_of_exp_two_le {t : ℝ} (ht : Real.exp 2 ≤ t) : 3 ≤ t :=
  (by linarith [Real.add_one_le_exp (2 : ℝ)] : (3 : ℝ) ≤ Real.exp 2).trans ht

private lemma log_lt_self_of_pos {t : ℝ} (ht : 0 < t) : Real.log t < t := by
  linarith [Real.add_one_le_exp (Real.log t), Real.exp_log ht]

/-- Strict ordering `0 < A(t) < B(t) < C(t)` for `t ≥ exp 2`. -/
theorem lowFreqRadius_lt_radiusB_lt_radiusC {t : ℝ} (ht : Real.exp 2 ≤ t) :
    0 < lowFreqRadius t ∧ lowFreqRadius t < radiusB t ∧ radiusB t < radiusC t := by
  have ht3 : 3 ≤ t := three_le_of_exp_two_le ht
  have hlog2 : 2 ≤ Real.log t := log_ge_two_of_exp_two_le ht
  have hlog_lt : Real.log t < t := log_lt_self_of_pos (by linarith)
  have ht_lt_sq : t < t ^ 2 := by nlinarith
  have hδ : deltaZero = (1 / 2 : ℝ) := deltaZero_def
  have hc_pos : 0 < Real.log t - deltaZero ^ 2 := by rw [hδ]; linarith
  have hc_lt_b : Real.log t - deltaZero ^ 2 < t - deltaZero ^ 2 := by linarith
  have hb_lt_a : t - deltaZero ^ 2 < t ^ 2 - deltaZero ^ 2 := by linarith
  have hsc : 0 < Real.sqrt (Real.log t - deltaZero ^ 2) := Real.sqrt_pos.mpr hc_pos
  have hscb : Real.sqrt (Real.log t - deltaZero ^ 2) < Real.sqrt (t - deltaZero ^ 2) :=
    Real.sqrt_lt_sqrt hc_pos.le hc_lt_b
  have hsba : Real.sqrt (t - deltaZero ^ 2) < Real.sqrt (t ^ 2 - deltaZero ^ 2) :=
    Real.sqrt_lt_sqrt (hc_pos.le.trans hc_lt_b.le) hb_lt_a
  have hδ_pos : 0 < deltaZero := deltaZero_mem_Ioo.1
  refine ⟨lowFreqRadius_pos (deltaZero_mem_Ioo.2.trans_le (by linarith)), ?_, ?_⟩
  · rw [lowFreqRadius_def, radiusB_def]
    exact div_lt_div_of_pos_left hδ_pos (hsc.trans hscb) hsba
  · rw [radiusB_def, radiusC_def]
    exact div_lt_div_of_pos_left hδ_pos hsc hscb

private lemma upperBound_dim2_lowFreq {u₁ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu₁ : Integrable u₁ volume) (hu₁₂ : MemLp u₁ 2 volume) {t : ℝ} (ht : Real.exp 2 ≤ t) :
    ∫ ξ in lowFreqSet 2 t, wWaveIntegrand t u₁ ξ ≤
      (Real.pi / 2) * (∫ x : EuclideanSpace ℝ (Fin 2), |u₁ x|) ^ 2 * Real.log t := by
  have ht3 : 3 ≤ t := three_le_of_exp_two_le ht
  have hlog2 : 2 ≤ Real.log t := log_ge_two_of_exp_two_le ht
  have hr_pos : 0 < lowFreqRadius t := (lowFreqRadius_lt_radiusB_lt_radiusC ht).1
  have hint : IntegrableOn (wWaveIntegrand t u₁) (lowFreqSet 2 t) volume :=
    (integrable_norm_waveFreqMultiplier_mul_paperFourier_sq t hu₁ hu₁₂).integrableOn
  have hconst : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 2) ↦
      t ^ 2 * (∫ x : EuclideanSpace ℝ (Fin 2), |u₁ x|) ^ 2) (lowFreqSet 2 t) volume := by
    refine integrableOn_const (hs := ?_)
    have hset : lowFreqSet 2 t = Metric.closedBall 0 (lowFreqRadius t) := by
      ext ξ; simp [mem_lowFreqSet_iff, Metric.mem_closedBall, dist_zero_right]
    rw [hset]
    exact measure_closedBall_lt_top.ne
  have hmono := setIntegral_mono_on hint hconst (measurableSet_lowFreqSet 2 t) fun ξ _ ↦
    wWaveIntegrand_le_sq_mul_integral_abs_sq t u₁ ξ
  have hvol : volume.real (lowFreqSet 2 t) = lowFreqRadius t ^ 2 * Real.pi := by
    have hset : lowFreqSet 2 t = Metric.closedBall 0 (lowFreqRadius t) := by
      ext ξ; simp [mem_lowFreqSet_iff, Metric.mem_closedBall, dist_zero_right]
    rw [hset, Measure.real, EuclideanSpace.volume_closedBall_fin_two,
      ← ENNReal.ofReal_pow hr_pos.le, ← ENNReal.ofReal_mul (sq_nonneg _),
      ENNReal.toReal_ofReal (by positivity)]
  have hδ : deltaZero = (1 / 2 : ℝ) := deltaZero_def
  have hsub_ge : (1 / 2 : ℝ) * t ^ 2 ≤ t ^ 2 - deltaZero ^ 2 := by rw [hδ]; nlinarith
  have hrad_sq : lowFreqRadius t ^ 2 * t ^ 2 ≤ 1 / 2 := by
    rw [lowFreqRadius_def, div_pow, Real.sq_sqrt (by rw [hδ]; nlinarith), div_mul_eq_mul_div,
      div_le_iff₀ (by rw [hδ]; nlinarith)]
    rw [hδ] at hsub_ge ⊢
    nlinarith
  rw [setIntegral_const, smul_eq_mul, hvol] at hmono
  calc ∫ ξ in lowFreqSet 2 t, wWaveIntegrand t u₁ ξ
      ≤ (lowFreqRadius t ^ 2 * t ^ 2) * Real.pi *
          (∫ x : EuclideanSpace ℝ (Fin 2), |u₁ x|) ^ 2 := by linarith
    _ ≤ (1 / 2 : ℝ) * Real.pi * (∫ x : EuclideanSpace ℝ (Fin 2), |u₁ x|) ^ 2 := by
        gcongr
    _ = (Real.pi / 2) * (∫ x : EuclideanSpace ℝ (Fin 2), |u₁ x|) ^ 2 * 1 := by ring
    _ ≤ (Real.pi / 2) * (∫ x : EuclideanSpace ℝ (Fin 2), |u₁ x|) ^ 2 * Real.log t := by
        gcongr; linarith

private lemma upperBound_dim2_highFreq_tail {u₁ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu₁ : Integrable u₁ volume) (hu₁₂ : MemLp u₁ 2 volume) {t : ℝ} (ht : Real.exp 2 ≤ t) :
    ∫ ξ in {ξ : EuclideanSpace ℝ (Fin 2) | radiusC t ≤ ‖ξ‖}, wWaveIntegrand t u₁ ξ ≤
      16 * Real.pi ^ 2 * (eLpNorm u₁ 2 volume).toReal ^ 2 * Real.log t := by
  have hlog2 : 2 ≤ Real.log t := log_ge_two_of_exp_two_le ht
  have hδ : deltaZero = (1 / 2 : ℝ) := deltaZero_def
  have hlog_sub_pos : 0 < Real.log t - deltaZero ^ 2 := by rw [hδ]; linarith
  have hc_pos : 0 < radiusC t := (lowFreqRadius_lt_radiusB_lt_radiusC ht).1.trans
    ((lowFreqRadius_lt_radiusB_lt_radiusC ht).2.1.trans
      (lowFreqRadius_lt_radiusB_lt_radiusC ht).2.2)
  have hinv_c : (dispersionSymbol (radiusC t) ^ 2)⁻¹ = 4 * Real.log t := by
    rw [← one_add_sq_div_sq_eq_inv_dispersionSymbol_sq, radiusC_def, div_pow,
      Real.sq_sqrt hlog_sub_pos.le, hδ]
    set x : ℝ := Real.log t - (1 / 2 : ℝ) ^ 2
    have hx : x ≠ 0 := by rw [hδ] at hlog_sub_pos; exact hlog_sub_pos.ne'
    have hnum : 1 + (1 / 2 : ℝ) ^ 2 / x = Real.log t / x := by
      rw [one_add_div hx]; congr 1; simp only [x]; ring
    calc (1 + (1 / 2 : ℝ) ^ 2 / x) / ((1 / 2 : ℝ) ^ 2 / x)
        = (Real.log t / x) / ((1 / 2 : ℝ) ^ 2 / x) := by rw [hnum]
      _ = Real.log t * (x⁻¹ * x) * ((1 / 2 : ℝ) ^ 2)⁻¹ := by
          simp only [div_eq_mul_inv, mul_inv, inv_inv]; ring
      _ = 4 * Real.log t := by rw [inv_mul_cancel₀ hx, mul_one]; norm_num; ring
  have hS1_meas : MeasurableSet {ξ : EuclideanSpace ℝ (Fin 2) | radiusC t ≤ ‖ξ‖} :=
    (isClosed_le continuous_const continuous_norm).measurableSet
  have hint : IntegrableOn (wWaveIntegrand t u₁)
      {ξ : EuclideanSpace ℝ (Fin 2) | radiusC t ≤ ‖ξ‖} volume :=
    (integrable_norm_waveFreqMultiplier_mul_paperFourier_sq t hu₁ hu₁₂).integrableOn
  have hdom : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
      4 * Real.log t * ‖paperFourier (fun x ↦ (u₁ x : ℂ)) ξ‖ ^ 2)
      {ξ : EuclideanSpace ℝ (Fin 2) | radiusC t ≤ ‖ξ‖} volume :=
    ((integrable_norm_paperFourier_sq hu₁ hu₁₂).const_mul (4 * Real.log t)).integrableOn
  have hmono := setIntegral_mono_on hint hdom hS1_meas fun ξ (hξ : radiusC t ≤ ‖ξ‖) ↦ by
    have hξ_pos : 0 < ‖ξ‖ := hc_pos.trans_le hξ
    have hd_pos : 0 < dispersionSymbol (radiusC t) := by
      rw [dispersionSymbol_def]; exact div_pos hc_pos (Real.sqrt_pos.mpr (by positivity))
    have hd_le : dispersionSymbol (radiusC t) ≤ dispersionSymbol ‖ξ‖ :=
      strictMonoOn_dispersionSymbol.monotoneOn hc_pos.le hξ_pos.le hξ
    have hinv_le : (dispersionSymbol ‖ξ‖ ^ 2)⁻¹ ≤ (dispersionSymbol (radiusC t) ^ 2)⁻¹ :=
      inv_anti₀ (sq_pos_of_pos hd_pos) (pow_le_pow_left₀ hd_pos.le hd_le 2)
    calc wWaveIntegrand t u₁ ξ
        = ‖waveFreqMultiplier 2 t ξ‖ ^ 2 * ‖paperFourier (fun x ↦ (u₁ x : ℂ)) ξ‖ ^ 2 := by
          rw [wWaveIntegrand, norm_mul, mul_pow]
      _ ≤ (dispersionSymbol ‖ξ‖ ^ 2)⁻¹ * ‖paperFourier (fun x ↦ (u₁ x : ℂ)) ξ‖ ^ 2 :=
          mul_le_mul_of_nonneg_right
            (norm_waveFreqMultiplier_sq_le_inv_dispersionSymbol_sq t hξ_pos) (sq_nonneg _)
      _ ≤ 4 * Real.log t * ‖paperFourier (fun x ↦ (u₁ x : ℂ)) ξ‖ ^ 2 := by
          rw [← hinv_c]; exact mul_le_mul_of_nonneg_right hinv_le (sq_nonneg _)
  rw [integral_const_mul] at hmono
  calc ∫ ξ in {ξ : EuclideanSpace ℝ (Fin 2) | radiusC t ≤ ‖ξ‖}, wWaveIntegrand t u₁ ξ
      ≤ 4 * Real.log t * ∫ ξ in {ξ : EuclideanSpace ℝ (Fin 2) | radiusC t ≤ ‖ξ‖},
          ‖paperFourier (fun x ↦ (u₁ x : ℂ)) ξ‖ ^ 2 := hmono
    _ ≤ 4 * Real.log t * ∫ ξ : EuclideanSpace ℝ (Fin 2),
          ‖paperFourier (fun x ↦ (u₁ x : ℂ)) ξ‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_left (setIntegral_le_integral
          (integrable_norm_paperFourier_sq hu₁ hu₁₂) (.of_forall fun _ ↦ sq_nonneg _))
          (by linarith)
    _ = 16 * Real.pi ^ 2 * (eLpNorm u₁ 2 volume).toReal ^ 2 * Real.log t := by
        rw [integral_norm_paperFourier_sq_eq hu₁ hu₁₂]; ring

private lemma integral_annulus_inv_sq_add_one_dim2 {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂)
    {s : Set ℝ} (hs_meas : MeasurableSet s) (hs_hi : s ⊆ Set.Icc r₁ r₂)
    (hs_ae : s =ᵐ[volume] Set.Ioc r₁ r₂) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
        s.indicator (fun r ↦ (1 + r ^ 2) / r ^ 2) ‖ξ‖) volume ∧
      ∫ ξ : EuclideanSpace ℝ (Fin 2), s.indicator (fun r ↦ (1 + r ^ 2) / r ^ 2) ‖ξ‖ =
        2 * Real.pi * (Real.log (r₂ / r₁) + (r₂ ^ 2 - r₁ ^ 2) / 2) := by
  have hs_sub : s ⊆ Set.Ioi 0 := fun r hr_mem ↦ hr₁.trans_le (hs_hi hr_mem).1
  have hinv_cont : ContinuousOn (fun r : ℝ ↦ r⁻¹) (Set.Icc r₁ r₂) :=
    continuousOn_inv₀.mono fun r hr_mem ↦ (hr₁.trans_le hr_mem.1).ne'
  have hcont : ContinuousOn (fun r : ℝ ↦ r⁻¹ + r) (Set.Icc r₁ r₂) :=
    hinv_cont.add continuousOn_id
  have hint_Icc : IntegrableOn (fun r : ℝ ↦ r⁻¹ + r) (Set.Icc r₁ r₂) volume :=
    hcont.integrableOn_Icc
  have heq_on : ∀ r ∈ Set.Icc r₁ r₂, r ^ (2 - 1) * ((1 + r ^ 2) / r ^ 2) = r⁻¹ + r := by
    intro r hr_mem
    have hr_pos : 0 < r := hr₁.trans_le hr_mem.1
    simp only [Nat.reduceSub, pow_one]
    field_simp [hr_pos.ne']
  have hint_s : IntegrableOn (fun r : ℝ ↦ r ^ (2 - 1) * ((1 + r ^ 2) / r ^ 2)) s volume :=
    (hint_Icc.mono_set hs_hi).congr_fun
      (fun r hr_mem ↦ (heq_on r (hs_hi hr_mem)).symm) hs_meas
  refine ⟨(integrableOn_radial_iff (by norm_num) _ hs_meas hs_sub).mpr hint_s, ?_⟩
  rw [integral_radial_eq (by norm_num) _ hs_meas hs_sub, sphereArea_two,
    setIntegral_congr_fun hs_meas fun r hr_mem ↦ heq_on r (hs_hi hr_mem),
    setIntegral_congr_set hs_ae, ← intervalIntegral.integral_of_le hr.le]
  have hinv_uIcc : ContinuousOn (fun r : ℝ ↦ r⁻¹) (Set.uIcc r₁ r₂) := by
    rw [Set.uIcc_of_le hr.le]; exact hinv_cont
  have hint_inv : IntervalIntegrable (fun r : ℝ ↦ r⁻¹) volume r₁ r₂ :=
    hinv_uIcc.intervalIntegrable
  have hint_id : IntervalIntegrable (fun r : ℝ ↦ r) volume r₁ r₂ :=
    continuous_id.intervalIntegrable r₁ r₂
  rw [intervalIntegral.integral_add hint_inv hint_id,
    integral_inv_of_pos hr₁ (hr₁.trans hr), integral_id]

private lemma upperBound_dim2_annulus {u₁ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu₁ : Integrable u₁ volume) (hu₁₂ : MemLp u₁ 2 volume) {t r₁ r₂ : ℝ}
    (ht : Real.exp 2 ≤ t) (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hr₂ : r₂ ≤ deltaZero)
    (hdiv : r₂ / r₁ ≤ t) {s : Set ℝ} (hs_meas : MeasurableSet s)
    (hs_hi : s ⊆ Set.Icc r₁ r₂) (hs_ae : s =ᵐ[volume] Set.Ioc r₁ r₂) :
    ∫ ξ in {ξ : EuclideanSpace ℝ (Fin 2) | ‖ξ‖ ∈ s}, wWaveIntegrand t u₁ ξ ≤
      4 * Real.pi * (∫ x : EuclideanSpace ℝ (Fin 2), |u₁ x|) ^ 2 * Real.log t := by
  have hlog2 : 2 ≤ Real.log t := log_ge_two_of_exp_two_le ht
  obtain ⟨hrad_int, hrad_val⟩ :=
    integral_annulus_inv_sq_add_one_dim2 hr₁ hr hs_meas hs_hi hs_ae
  let I₁ := (∫ x : EuclideanSpace ℝ (Fin 2), |u₁ x|) ^ 2
  have hS_meas : MeasurableSet {ξ : EuclideanSpace ℝ (Fin 2) | ‖ξ‖ ∈ s} :=
    hs_meas.preimage continuous_norm.measurable
  have hint : IntegrableOn (wWaveIntegrand t u₁)
      {ξ : EuclideanSpace ℝ (Fin 2) | ‖ξ‖ ∈ s} volume :=
    (integrable_norm_waveFreqMultiplier_mul_paperFourier_sq t hu₁ hu₁₂).integrableOn
  have hdom : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
      s.indicator (fun r ↦ (1 + r ^ 2) / r ^ 2) ‖ξ‖ * I₁)
      {ξ : EuclideanSpace ℝ (Fin 2) | ‖ξ‖ ∈ s} volume :=
    (hrad_int.mul_const I₁).integrableOn
  have hmono := setIntegral_mono_on hint hdom hS_meas fun ξ (hξ : ‖ξ‖ ∈ s) ↦ by
    have hξ_pos : 0 < ‖ξ‖ := hr₁.trans_le (hs_hi hξ).1
    have hind : s.indicator (fun r ↦ (1 + r ^ 2) / r ^ 2) ‖ξ‖ = (1 + ‖ξ‖ ^ 2) / ‖ξ‖ ^ 2 :=
      Set.indicator_of_mem hξ _
    calc wWaveIntegrand t u₁ ξ
        ≤ ‖waveFreqMultiplier 2 t ξ‖ ^ 2 * I₁ :=
          wWaveIntegrand_le_mul_integral_abs_sq t u₁ ξ
      _ ≤ s.indicator (fun r ↦ (1 + r ^ 2) / r ^ 2) ‖ξ‖ * I₁ := by
          rw [hind]
          exact mul_le_mul_of_nonneg_right
            (norm_waveFreqMultiplier_sq_le_one_add_sq_div_sq t hξ_pos) (sq_nonneg _)
  rw [integral_mul_const] at hmono
  have hle_global : ∫ ξ in {ξ : EuclideanSpace ℝ (Fin 2) | ‖ξ‖ ∈ s},
        s.indicator (fun r ↦ (1 + r ^ 2) / r ^ 2) ‖ξ‖ ≤
      ∫ ξ : EuclideanSpace ℝ (Fin 2), s.indicator (fun r ↦ (1 + r ^ 2) / r ^ 2) ‖ξ‖ :=
    setIntegral_le_integral hrad_int (.of_forall fun ξ ↦
      Set.indicator_nonneg (fun _ _ ↦ by positivity) _)
  have hlog_le : Real.log (r₂ / r₁) ≤ Real.log t :=
    Real.log_le_log (div_pos (hr₁.trans hr) hr₁) hdiv
  have hsq_le : (r₂ ^ 2 - r₁ ^ 2) / 2 ≤ Real.log t := by
    have hr₂_sq : r₂ ^ 2 ≤ 1 / 4 := by
      have : r₂ ≤ 1 / 2 := hr₂.trans_eq deltaZero_def
      nlinarith [hr₁.trans hr]
    linarith [sq_nonneg r₁]
  calc ∫ ξ in {ξ : EuclideanSpace ℝ (Fin 2) | ‖ξ‖ ∈ s}, wWaveIntegrand t u₁ ξ
      ≤ (∫ ξ : EuclideanSpace ℝ (Fin 2),
          s.indicator (fun r ↦ (1 + r ^ 2) / r ^ 2) ‖ξ‖) * I₁ :=
        hmono.trans (mul_le_mul_of_nonneg_right hle_global (sq_nonneg _))
    _ = 2 * Real.pi * (Real.log (r₂ / r₁) + (r₂ ^ 2 - r₁ ^ 2) / 2) * I₁ := by rw [hrad_val]
    _ ≤ 2 * Real.pi * (Real.log t + Real.log t) * I₁ := by gcongr
    _ = 4 * Real.pi * I₁ * Real.log t := by ring

/-- Two-dimensional `L²`-upper bound estimate: for `u₁ ∈ L¹(ℝ²) ∩ L²(ℝ²)` and `t ≥ exp 2`,
`∫ ξ, ‖waveFreqMultiplier 2 t ξ * paperFourier u₁ ξ‖² ≤ C (‖u₁‖_{L²}² + ‖u₁‖_{L¹}²) log t`. -/
theorem lemma_4_2_upperBound_dim2 :
    ∃ C > 0, ∃ T₀ > (1 : ℝ),
      ∀ (u₁ : EuclideanSpace ℝ (Fin 2) → ℝ),
        Integrable u₁ volume → MemLp u₁ 2 volume → ∀ t ≥ T₀,
          ∫ ξ : EuclideanSpace ℝ (Fin 2),
            ‖waveFreqMultiplier 2 t ξ * paperFourier (fun x ↦ (u₁ x : ℂ)) ξ‖ ^ 2 ≤
              C * ((eLpNorm u₁ 2 volume).toReal ^ 2 +
                (∫ x : EuclideanSpace ℝ (Fin 2), |u₁ x|) ^ 2) * Real.log t := by
  refine ⟨16 * Real.pi ^ 2 + 9 * Real.pi, by positivity, Real.exp 2,
    (by linarith [Real.add_one_le_exp (2 : ℝ)] : 1 < Real.exp 2), fun u₁ hu₁ hu₁₂ t ht ↦ ?_⟩
  obtain ⟨hA_pos, hAB, hBC⟩ := lowFreqRadius_lt_radiusB_lt_radiusC ht
  have ht3 : 3 ≤ t := three_le_of_exp_two_le ht
  have hlog2 : 2 ≤ Real.log t := log_ge_two_of_exp_two_le ht
  have hδ : deltaZero = (1 / 2 : ℝ) := deltaZero_def
  have hsc_pos : 0 < Real.sqrt (Real.log t - deltaZero ^ 2) :=
    Real.sqrt_pos.mpr (by rw [hδ]; linarith)
  have hsb_pos : 0 < Real.sqrt (t - deltaZero ^ 2) :=
    Real.sqrt_pos.mpr (by rw [hδ]; linarith)
  have hsa_pos : 0 < Real.sqrt (t ^ 2 - deltaZero ^ 2) :=
    Real.sqrt_pos.mpr (by rw [hδ]; nlinarith)
  have hB_le : radiusB t ≤ deltaZero := by
    rw [radiusB_def]
    have hsqrt : 1 ≤ Real.sqrt (t - deltaZero ^ 2) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by rw [hδ]; linarith)
    exact div_le_self deltaZero_mem_Ioo.1.le hsqrt
  have hC_le : radiusC t ≤ deltaZero := by
    rw [radiusC_def]
    have hsqrt : 1 ≤ Real.sqrt (Real.log t - deltaZero ^ 2) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by rw [hδ]; linarith)
    exact div_le_self deltaZero_mem_Ioo.1.le hsqrt
  have hCB_div : radiusC t / radiusB t ≤ t := by
    have hdiv_eq : radiusC t / radiusB t =
        Real.sqrt (t - deltaZero ^ 2) / Real.sqrt (Real.log t - deltaZero ^ 2) := by
      rw [radiusC_def, radiusB_def]
      field_simp [deltaZero_mem_Ioo.1.ne', hsc_pos.ne', hsb_pos.ne']
    rw [hdiv_eq, div_le_iff₀ hsc_pos]
    have h1 : 1 ≤ Real.sqrt (Real.log t - deltaZero ^ 2) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by rw [hδ]; linarith)
    have h2 : Real.sqrt (t - deltaZero ^ 2) ≤ t := by
      calc Real.sqrt (t - deltaZero ^ 2) ≤ Real.sqrt t := Real.sqrt_le_sqrt (by rw [hδ]; linarith)
        _ ≤ Real.sqrt (t ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = t := Real.sqrt_sq (by linarith)
    nlinarith
  have hBA_div : radiusB t / lowFreqRadius t ≤ t := by
    have hdiv_eq : radiusB t / lowFreqRadius t =
        Real.sqrt (t ^ 2 - deltaZero ^ 2) / Real.sqrt (t - deltaZero ^ 2) := by
      rw [radiusB_def, lowFreqRadius_def]
      field_simp [deltaZero_mem_Ioo.1.ne', hsb_pos.ne', hsa_pos.ne']
    rw [hdiv_eq, div_le_iff₀ hsb_pos]
    have h1 : 1 ≤ Real.sqrt (t - deltaZero ^ 2) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by rw [hδ]; linarith)
    have h2 : Real.sqrt (t ^ 2 - deltaZero ^ 2) ≤ t := by
      calc Real.sqrt (t ^ 2 - deltaZero ^ 2) ≤ Real.sqrt (t ^ 2) :=
            Real.sqrt_le_sqrt (by rw [hδ]; linarith)
        _ = t := Real.sqrt_sq (by linarith)
    nlinarith
  have hint : Integrable (wWaveIntegrand t u₁) volume :=
    integrable_norm_waveFreqMultiplier_mul_paperFourier_sq t hu₁ hu₁₂
  let S₁ : Set (EuclideanSpace ℝ (Fin 2)) := {ξ | radiusC t ≤ ‖ξ‖}
  let S₂ : Set (EuclideanSpace ℝ (Fin 2)) := {ξ | ‖ξ‖ ∈ Set.Ico (radiusB t) (radiusC t)}
  let S₃ : Set (EuclideanSpace ℝ (Fin 2)) := {ξ | ‖ξ‖ ∈ Set.Ioo (lowFreqRadius t) (radiusB t)}
  have hS₁_meas : MeasurableSet S₁ := (isClosed_le continuous_const continuous_norm).measurableSet
  have hS₂_meas : MeasurableSet S₂ := measurableSet_Ico.preimage continuous_norm.measurable
  have hS₃_meas : MeasurableSet S₃ := measurableSet_Ioo.preimage continuous_norm.measurable
  have hpart : (lowFreqSet 2 t)ᶜ = S₁ ∪ (S₂ ∪ S₃) := by
    ext ξ
    simp only [S₁, S₂, S₃, Set.mem_compl_iff, mem_lowFreqSet_iff, Set.mem_union,
      Set.mem_Ico, Set.mem_Ioo, Set.mem_ofPred_eq, not_le]
    constructor
    · intro h
      rcases lt_or_ge ‖ξ‖ (radiusB t) with hB | hB
      · exact Or.inr (Or.inr ⟨h, hB⟩)
      · rcases lt_or_ge ‖ξ‖ (radiusC t) with hC | hC
        · exact Or.inr (Or.inl ⟨hB, hC⟩)
        · exact Or.inl hC
    · rintro (h | ⟨h1, _⟩ | ⟨h1, _⟩)
      · exact hAB.trans (hBC.trans_le h)
      · exact hAB.trans_le h1
      · exact h1
  have hdisj23 : Disjoint S₂ S₃ :=
    Set.disjoint_left.mpr fun ξ h2 h3 ↦ not_lt_of_ge h2.1 h3.2
  have hdisj123 : Disjoint S₁ (S₂ ∪ S₃) := Set.disjoint_left.mpr fun ξ h1 h23 ↦ by
    rcases h23 with h2 | h3
    · exact not_lt_of_ge h1 h2.2
    · exact not_lt_of_ge h1 (h3.2.trans hBC)
  have hsplit : ∫ ξ : EuclideanSpace ℝ (Fin 2), wWaveIntegrand t u₁ ξ =
      (∫ ξ in lowFreqSet 2 t, wWaveIntegrand t u₁ ξ) +
        ((∫ ξ in S₁, wWaveIntegrand t u₁ ξ) +
          ((∫ ξ in S₂, wWaveIntegrand t u₁ ξ) + (∫ ξ in S₃, wWaveIntegrand t u₁ ξ))) := by
    rw [← integral_add_compl (measurableSet_lowFreqSet 2 t) hint, hpart,
      setIntegral_union hdisj123 (hS₂_meas.union hS₃_meas) hint.integrableOn hint.integrableOn,
      setIntegral_union hdisj23 hS₃_meas hint.integrableOn hint.integrableOn]
  have hG₁ := upperBound_dim2_lowFreq hu₁ hu₁₂ ht
  have hg₁ := upperBound_dim2_highFreq_tail hu₁ hu₁₂ ht
  have hg₂ := upperBound_dim2_annulus hu₁ hu₁₂ ht (hA_pos.trans hAB) hBC hC_le hCB_div
    measurableSet_Ico Set.Ico_subset_Icc_self Ico_ae_eq_Ioc
  have hg₃ := upperBound_dim2_annulus hu₁ hu₁₂ ht hA_pos hAB hB_le hBA_div
    measurableSet_Ioo Set.Ioo_subset_Icc_self Ioo_ae_eq_Ioc
  have hpi_pos : 0 ≤ Real.pi := Real.pi_pos.le
  have hI₂_nn : 0 ≤ (eLpNorm u₁ 2 volume).toReal ^ 2 := sq_nonneg _
  have hI₁_nn : 0 ≤ (∫ x : EuclideanSpace ℝ (Fin 2), |u₁ x|) ^ 2 := sq_nonneg _
  calc ∫ ξ : EuclideanSpace ℝ (Fin 2), wWaveIntegrand t u₁ ξ
      ≤ (Real.pi / 2) * (∫ x, |u₁ x|) ^ 2 * Real.log t +
          (16 * Real.pi ^ 2 * (eLpNorm u₁ 2 volume).toReal ^ 2 * Real.log t +
            (4 * Real.pi * (∫ x, |u₁ x|) ^ 2 * Real.log t +
              4 * Real.pi * (∫ x, |u₁ x|) ^ 2 * Real.log t)) := by
        rw [hsplit]; exact add_le_add hG₁ (add_le_add hg₁ (add_le_add hg₂ hg₃))
    _ = 16 * Real.pi ^ 2 * (eLpNorm u₁ 2 volume).toReal ^ 2 * Real.log t +
          (17 / 2 : ℝ) * Real.pi * (∫ x, |u₁ x|) ^ 2 * Real.log t := by ring
    _ ≤ (16 * Real.pi ^ 2 + 9 * Real.pi) *
          ((eLpNorm u₁ 2 volume).toReal ^ 2 + (∫ x, |u₁ x|) ^ 2) * Real.log t := by
        nlinarith [mul_nonneg hpi_pos (mul_nonneg hI₁_nn (by linarith : 0 ≤ Real.log t)),
          mul_nonneg (sq_nonneg Real.pi) (mul_nonneg hI₁_nn (by linarith : 0 ≤ Real.log t)),
          mul_nonneg hpi_pos (mul_nonneg hI₂_nn (by linarith : 0 ≤ Real.log t))]

end DimTwoUpperBound

/-! ### High-Dimensional Upper Bound (`n ≥ 3`) -/

section HighDimUpperBound

private lemma upperBound_highDim_lowFreq {n : ℕ} (hn : 3 ≤ n)
    {u₁ : EuclideanSpace ℝ (Fin n) → ℝ} (hu₁ : Integrable u₁ volume)
    (hu₁₂ : MemLp u₁ 2 volume) (t : ℝ) :
    ∫ ξ in highDimLowSet n, wWaveIntegrand t u₁ ξ ≤
      (sphereArea n * ∫ r in (0 : ℝ)..(1 / Real.sqrt 3), (1 + r ^ 2) * r ^ (n - 3)) *
        (∫ x : EuclideanSpace ℝ (Fin n), |u₁ x|) ^ 2 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  let R : ℝ := 1 / Real.sqrt 3
  have hR_pos : 0 < R := one_div_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  let s : Set ℝ := Set.Ioc 0 R
  have hs_sub : s ⊆ Set.Ioi 0 := Set.Ioc_subset_Ioi_self
  let g : ℝ → ℝ := fun r ↦ (1 + r ^ 2) / r ^ 2
  have heq_on : ∀ r ∈ s, r ^ (n - 1) * g r = (1 + r ^ 2) * r ^ (n - 3) := by
    intro r hr_mem
    have hr0 : r ≠ 0 := hr_mem.1.ne'
    have hpow : r ^ (n - 1) = r ^ (n - 3) * r ^ 2 := by
      rw [← pow_add]; congr 1; omega
    rw [hpow]
    dsimp only [g]
    field_simp [hr0]
  have hcont : ContinuousOn (fun r : ℝ ↦ (1 + r ^ 2) * r ^ (n - 3)) (Set.Icc 0 R) :=
    ((continuous_const.add (continuous_pow 2)).mul (continuous_pow (n - 3))).continuousOn
  have hint_s : IntegrableOn (fun r : ℝ ↦ r ^ (n - 1) * g r) s volume := by
    refine (hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).congr_fun
      (fun r hr_mem ↦ (heq_on r hr_mem).symm) measurableSet_Ioc
  have hrad_int : Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ s.indicator g ‖ξ‖) volume :=
    (integrableOn_radial_iff (by omega) g measurableSet_Ioc hs_sub).mpr hint_s
  have hrad_val : ∫ ξ : EuclideanSpace ℝ (Fin n), s.indicator g ‖ξ‖ =
      sphereArea n * ∫ r in (0 : ℝ)..R, (1 + r ^ 2) * r ^ (n - 3) := by
    rw [integral_radial_eq (by omega) g measurableSet_Ioc hs_sub,
      setIntegral_congr_fun measurableSet_Ioc heq_on,
      ← intervalIntegral.integral_of_le hR_pos.le]
  let I₁ := (∫ x : EuclideanSpace ℝ (Fin n), |u₁ x|) ^ 2
  have hint : IntegrableOn (wWaveIntegrand t u₁) (highDimLowSet n) volume :=
    (integrable_norm_waveFreqMultiplier_mul_paperFourier_sq t hu₁ hu₁₂).integrableOn
  have hdom : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin n) ↦ s.indicator g ‖ξ‖ * I₁)
      (highDimLowSet n) volume :=
    (hrad_int.mul_const I₁).integrableOn
  have hne0 : ∀ᵐ ξ : EuclideanSpace ℝ (Fin n) ∂volume, ξ ≠ 0 :=
    ae_iff.mpr (by simp)
  have hae : wWaveIntegrand t u₁ ≤ᵐ[volume.restrict (highDimLowSet n)]
      fun ξ ↦ s.indicator g ‖ξ‖ * I₁ := by
    filter_upwards [ae_restrict_mem (measurableSet_highDimLowSet n),
      ae_restrict_of_ae hne0] with ξ hξ_mem hξ0
    have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ0
    have hξ_le : ‖ξ‖ ≤ R := by simpa [R, mem_highDimLowSet_iff, one_div] using hξ_mem
    have hξ_s : ‖ξ‖ ∈ s := ⟨hξ_pos, hξ_le⟩
    have hind : s.indicator g ‖ξ‖ = g ‖ξ‖ := Set.indicator_of_mem hξ_s _
    calc wWaveIntegrand t u₁ ξ
        ≤ ‖waveFreqMultiplier n t ξ‖ ^ 2 * I₁ :=
          wWaveIntegrand_le_mul_integral_abs_sq t u₁ ξ
      _ ≤ s.indicator g ‖ξ‖ * I₁ := by
          rw [hind]
          exact mul_le_mul_of_nonneg_right
            (norm_waveFreqMultiplier_sq_le_one_add_sq_div_sq t hξ_pos) (sq_nonneg _)
  have hmono := setIntegral_mono_ae_restrict hint hdom hae
  rw [integral_mul_const] at hmono
  have hle_global : ∫ ξ in highDimLowSet n, s.indicator g ‖ξ‖ ≤
      ∫ ξ : EuclideanSpace ℝ (Fin n), s.indicator g ‖ξ‖ :=
    setIntegral_le_integral hrad_int (.of_forall fun ξ ↦
      Set.indicator_nonneg (fun _ _ ↦ by dsimp only [g]; positivity) _)
  calc ∫ ξ in highDimLowSet n, wWaveIntegrand t u₁ ξ
      ≤ (∫ ξ : EuclideanSpace ℝ (Fin n), s.indicator g ‖ξ‖) * I₁ :=
        hmono.trans (mul_le_mul_of_nonneg_right hle_global (sq_nonneg _))
    _ = (sphereArea n * ∫ r in (0 : ℝ)..R, (1 + r ^ 2) * r ^ (n - 3)) * I₁ := by rw [hrad_val]

private lemma upperBound_highDim_highFreq {n : ℕ} {u₁ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu₁ : Integrable u₁ volume) (hu₁₂ : MemLp u₁ 2 volume) (t : ℝ) :
    ∫ ξ in (highDimLowSet n)ᶜ, wWaveIntegrand t u₁ ξ ≤
      4 * (2 * Real.pi) ^ n * (eLpNorm u₁ 2 volume).toReal ^ 2 := by
  have hint : IntegrableOn (wWaveIntegrand t u₁) (highDimLowSet n)ᶜ volume :=
    (integrable_norm_waveFreqMultiplier_mul_paperFourier_sq t hu₁ hu₁₂).integrableOn
  have hdom : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      4 * ‖paperFourier (fun x ↦ (u₁ x : ℂ)) ξ‖ ^ 2) (highDimLowSet n)ᶜ volume :=
    ((integrable_norm_paperFourier_sq hu₁ hu₁₂).const_mul 4).integrableOn
  have hmono := setIntegral_mono_on hint hdom (measurableSet_highDimLowSet n).compl
    fun ξ hξ ↦ by
      have hgt : 1 / Real.sqrt 3 < ‖ξ‖ := by
        simpa [Set.mem_compl_iff, mem_highDimLowSet_iff, one_div] using hξ
      have hle2 : ‖waveFreqMultiplier n t ξ‖ ≤ 2 := by
        rw [waveFreqMultiplier_def, Complex.norm_real, Real.norm_eq_abs]
        exact abs_waveKernel_le_two hgt.le
      have hsq4 : ‖waveFreqMultiplier n t ξ‖ ^ 2 ≤ 4 := by
        calc ‖waveFreqMultiplier n t ξ‖ ^ 2 ≤ (2 : ℝ) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hle2 2
          _ = 4 := by norm_num
      rw [wWaveIntegrand, norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right hsq4 (sq_nonneg _)
  rw [integral_const_mul] at hmono
  calc ∫ ξ in (highDimLowSet n)ᶜ, wWaveIntegrand t u₁ ξ
      ≤ 4 * ∫ ξ in (highDimLowSet n)ᶜ, ‖paperFourier (fun x ↦ (u₁ x : ℂ)) ξ‖ ^ 2 := hmono
    _ ≤ 4 * ∫ ξ : EuclideanSpace ℝ (Fin n), ‖paperFourier (fun x ↦ (u₁ x : ℂ)) ξ‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_left (setIntegral_le_integral
          (integrable_norm_paperFourier_sq hu₁ hu₁₂) (.of_forall fun _ ↦ sq_nonneg _))
          (by norm_num)
    _ = 4 * (2 * Real.pi) ^ n * (eLpNorm u₁ 2 volume).toReal ^ 2 := by
        rw [integral_norm_paperFourier_sq_eq hu₁ hu₁₂]; ring

/-- High-dimensional (`n ≥ 3`) uniform-in-time `L²` upper bound: for `u₁ ∈ L¹(ℝⁿ) ∩ L²(ℝⁿ)` and
`t ≥ 0`, `∫ ξ, ‖waveFreqMultiplier n t ξ * paperFourier u₁ ξ‖² ≤ C (‖u₁‖_{L²}² + ‖u₁‖_{L¹}²)`. -/
theorem upperBound_wWave_highDim :
    ∀ {n : ℕ}, 3 ≤ n → ∃ C > 0,
      ∀ (u₁ : EuclideanSpace ℝ (Fin n) → ℝ),
        Integrable u₁ volume → MemLp u₁ 2 volume → ∀ t ≥ (0 : ℝ),
          ∫ ξ : EuclideanSpace ℝ (Fin n),
            ‖waveFreqMultiplier n t ξ * paperFourier (fun x ↦ (u₁ x : ℂ)) ξ‖ ^ 2 ≤
              C * ((eLpNorm u₁ 2 volume).toReal ^ 2 +
                (∫ x : EuclideanSpace ℝ (Fin n), |u₁ x|) ^ 2) := by
  intro n hn
  let c₁ : ℝ := sphereArea n * ∫ r in (0 : ℝ)..(1 / Real.sqrt 3), (1 + r ^ 2) * r ^ (n - 3)
  let c₂ : ℝ := 4 * (2 * Real.pi) ^ n
  have hR_nn : 0 ≤ 1 / Real.sqrt 3 := by positivity
  have hc₁_nn : 0 ≤ c₁ := by
    refine mul_nonneg (sphereArea_pos (by omega)).le ?_
    exact intervalIntegral.integral_nonneg hR_nn fun r hr ↦
      mul_nonneg (by positivity) (pow_nonneg hr.1 _)
  have hc₂_pos : 0 < c₂ := by positivity
  refine ⟨c₁ + c₂, by linarith, fun u₁ hu₁ hu₁₂ t _ ↦ ?_⟩
  have hint : Integrable (wWaveIntegrand t u₁) volume :=
    integrable_norm_waveFreqMultiplier_mul_paperFourier_sq t hu₁ hu₁₂
  have hsplit : ∫ ξ : EuclideanSpace ℝ (Fin n), wWaveIntegrand t u₁ ξ =
      (∫ ξ in highDimLowSet n, wWaveIntegrand t u₁ ξ) +
        (∫ ξ in (highDimLowSet n)ᶜ, wWaveIntegrand t u₁ ξ) :=
    (integral_add_compl (measurableSet_highDimLowSet n) hint).symm
  have h1 := upperBound_highDim_lowFreq hn hu₁ hu₁₂ t
  have h2 := upperBound_highDim_highFreq hu₁ hu₁₂ t
  have hI₂_nn : 0 ≤ (eLpNorm u₁ 2 volume).toReal ^ 2 := sq_nonneg _
  have hI₁_nn : 0 ≤ (∫ x : EuclideanSpace ℝ (Fin n), |u₁ x|) ^ 2 := sq_nonneg _
  calc ∫ ξ : EuclideanSpace ℝ (Fin n), wWaveIntegrand t u₁ ξ
      ≤ c₁ * (∫ x, |u₁ x|) ^ 2 + c₂ * (eLpNorm u₁ 2 volume).toReal ^ 2 := by
        rw [hsplit]; exact add_le_add h1 h2
    _ ≤ (c₁ + c₂) * ((eLpNorm u₁ 2 volume).toReal ^ 2 + (∫ x, |u₁ x|) ^ 2) := by
        nlinarith

end HighDimUpperBound

end Papers.arxiv_2307_13329
