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

public import Papers.arxiv_2307_13329.LowerBounds
public import Papers.arxiv_2307_13329.UpperBounds
public import Papers.arxiv_2307_13329.WellPosedness

import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Main $L^2$-Growth and Boundedness Theorems for Wave Equations with Higher Derivative Terms

Main asymptotic $L^2$-growth and $L^2$-boundedness theorems for the Cauchy problem
`u_tt - Δu - Δu_tt = 0` on `ℝⁿ` with initial data `(u₀, u₁) ∈ H¹(ℝⁿ) × H¹(ℝⁿ)`, together with
concrete non-vacuity Gaussian witnesses in dimensions `n = 1, 2, 3` and the Plancherel-scaling
counterexample for Lemma 5.1.

## Main declarations

* `Papers.arxiv_2307_13329.theorem_1_1_growth_dim1`: optimal `√t` growth (upper and lower bounds) in
  dimension `n = 1` when `u₀ = 0`.
* `Papers.arxiv_2307_13329.theorem_1_2_growth_dim2`: optimal `√(log t)` growth (upper and lower
  bounds) in dimension `n = 2` when `u₀ = 0`.
* `Papers.arxiv_2307_13329.lemma_5_1_plancherel_equality_counterexample` and
  `Papers.arxiv_2307_13329.not_forall_lemma_5_1_equality`: disproof of the literal unscaled equality
  `‖u(t, ·)‖_{L²}² = ‖w(t, ·)‖_{L²}²` in dimension `n ≥ 3` under the paper's Fourier normalization.
* `Papers.arxiv_2307_13329.lemma_5_1_highDim_bound`: repaired `(2π)ⁿ`-scaled Plancherel identity and
  uniform-in-time `L²` bound in dimensions `n ≥ 3` for `u₀ = 0`.
* `Papers.arxiv_2307_13329.remark_5_1_highDim_nonzero_u0`: uniform-in-time `L²` bound in dimensions
  `n ≥ 3` for arbitrary initial displacement `u₀ ∈ H¹(ℝⁿ)`.
* `Papers.arxiv_2307_13329.gaussianH1`, `Papers.arxiv_2307_13329.integrable_value_gaussianH1`,
  `Papers.arxiv_2307_13329.memWeightedL1Gamma_value_gaussianH1`,
  `Papers.arxiv_2307_13329.integral_value_gaussianH1_pos`,
  `Papers.arxiv_2307_13329.norm_waveSolution_zero_gaussianH1_pos`, and
  `Papers.arxiv_2307_13329.witness_dim1_gaussian`, `Papers.arxiv_2307_13329.witness_dim2_gaussian`,
  `Papers.arxiv_2307_13329.witness_dim3_gaussian`: concrete non-degenerate intended-domain
  witnesses.

## Source correspondence

`main.tex` (`arXiv:2307.13329`, 2023-07-25):
* Theorem 1.1 (`\label{theorem1}`, lines 140–147): `theorem_1_1_growth_dim1`.
* Theorem 1.2 (`\label{theorem2}`, lines 149–158): `theorem_1_2_growth_dim2`.
* Lemma 5.1 (`\label{lem4}`, lines 656–658):
  `Papers.arxiv_2307_13329.lemma_5_1_plancherel_equality_counterexample`,
  `Papers.arxiv_2307_13329.not_forall_lemma_5_1_equality`, and
  `Papers.arxiv_2307_13329.lemma_5_1_highDim_bound`.
* Remark 5.1 (lines 659–662): `Papers.arxiv_2307_13329.remark_5_1_highDim_nonzero_u0`.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_13329

open MeasureTheory Filter Topology Real TopologicalSpace
open scoped ENNReal FourierTransform InnerProductSpace SchwartzMap

/-! ### `L²` Norm and Membership Helpers for `H1Space n` -/

section Helpers

private lemma memLp_value_two {n : ℕ} (u : H1Space n) :
    MemLp (⇑(TauCeti.W1p.value u) : EuclideanSpace ℝ (Fin n) → ℝ) 2 volume := by
  simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.memLp (TauCeti.W1p.value u)

private lemma eLpNorm_value_toReal_eq {n : ℕ} (u : H1Space n) :
    (eLpNorm (⇑(TauCeti.W1p.value u) : EuclideanSpace ℝ (Fin n) → ℝ) 2 volume).toReal =
      ‖TauCeti.W1p.value u‖ := by
  rw [Lp.norm_def]
  congr 1
  simp only [Opens.coe_top, Measure.restrict_univ]

private lemma norm_sq_add_integral_abs_sq_le_initialVelocityNorm_sq {n : ℕ} (u₁ : H1Space n) :
    (eLpNorm (⇑(TauCeti.W1p.value u₁)) 2 volume).toReal ^ 2 +
        (∫ x : EuclideanSpace ℝ (Fin n), |TauCeti.W1p.value u₁ x|) ^ 2 ≤
      initialVelocityNorm n (TauCeti.W1p.value u₁) ^ 2 := by
  rw [initialVelocityNorm_def, add_sq]
  have ha : 0 ≤ (eLpNorm (⇑(TauCeti.W1p.value u₁)) 2 volume).toReal := ENNReal.toReal_nonneg
  have hb : 0 ≤ ∫ x : EuclideanSpace ℝ (Fin n), |TauCeti.W1p.value u₁ x| :=
    integral_nonneg fun _ ↦ abs_nonneg _
  linarith [mul_nonneg (mul_nonneg zero_le_two ha) hb]

private lemma integral_norm_sq_wWave_eq {n : ℕ} {u₁ : H1Space n}
    (hu₁ : Integrable (TauCeti.W1p.value u₁) volume) {t : ℝ} (ht : 0 ≤ t) :
    ∫ ξ : EuclideanSpace ℝ (Fin n), ‖wWave n t (TauCeti.W1p.value u₁) ξ‖ ^ 2 =
      (2 * Real.pi) ^ n * ‖TauCeti.W1p.value (waveSolution n 0 u₁ t)‖ ^ 2 := by
  rw [norm_value_waveSolution_zero_sq_eq hu₁ ht]
  exact integral_congr_ae (.of_forall fun ξ ↦ by simp [wWave_apply])

end Helpers

/-! ### Theorem 1.1 (`n = 1`) and Theorem 1.2 (`n = 2`) -/

section GrowthTheorems

/-- **Theorem 1.1**: optimal `√t` growth rate for `‖u(t, ·)‖_{L²(ℝ)}` when `n = 1`, `u₀ = 0`,
and `u₁ ∈ H¹(ℝ)`, giving the upper bound `O(I_{0,1} √t)` for `u₁ ∈ L¹(ℝ)` and the lower bound
`C₂ |∫ u₁| √t` for `u₁ ∈ L^{1,γ}(ℝ)` with `γ ∈ (1 / 2, 1]`. -/
theorem theorem_1_1_growth_dim1 :
    (∃ C₁ > (0 : ℝ), ∃ T₁ ≥ (1 : ℝ), ∀ (u₁ : H1Space 1),
      Integrable (TauCeti.W1p.value u₁) volume → ∀ t ≥ T₁,
        ‖TauCeti.W1p.value (waveSolution 1 0 u₁ t)‖ ≤
          C₁ * initialVelocityNorm 1 (TauCeti.W1p.value u₁) * Real.sqrt t) ∧
    (∀ γ ∈ Set.Ioc (1 / 2 : ℝ) 1, ∃ C₂ > (0 : ℝ), ∀ (u₁ : H1Space 1),
      MemWeightedL1Gamma 1 γ (TauCeti.W1p.value u₁) → ∃ T₂ ≥ (1 : ℝ), ∀ t ≥ T₂,
        C₂ * |∫ x : EuclideanSpace ℝ (Fin 1), TauCeti.W1p.value u₁ x| * Real.sqrt t ≤
          ‖TauCeti.W1p.value (waveSolution 1 0 u₁ t)‖) := by
  constructor
  · obtain ⟨C, hC_pos, T₀, hT₀, hup⟩ := lemma_4_1_upperBound_dim1
    have h2pi_pos : 0 < 2 * Real.pi := by positivity
    refine ⟨Real.sqrt (C / (2 * Real.pi)), Real.sqrt_pos.mpr (div_pos hC_pos h2pi_pos),
      T₀, hT₀, fun u₁ hu₁ t ht ↦ ?_⟩
    have ht1 : 1 ≤ t := hT₀.trans ht
    have ht0 : 0 ≤ t := by linarith
    have hplanch := norm_value_waveSolution_zero_sq_eq hu₁ ht0
    rw [pow_one] at hplanch
    have hfourier := hup (TauCeti.W1p.value u₁) hu₁ (memLp_value_two u₁) t ht
    have ha_sq : (eLpNorm (⇑(TauCeti.W1p.value u₁)) 2 volume).toReal ^ 2 ≤
        (eLpNorm (⇑(TauCeti.W1p.value u₁)) 2 volume).toReal ^ 2 * t :=
      le_mul_of_one_le_right (sq_nonneg _) ht1
    have hcomb : (eLpNorm (⇑(TauCeti.W1p.value u₁)) 2 volume).toReal ^ 2 +
          (∫ x : EuclideanSpace ℝ (Fin 1), |TauCeti.W1p.value u₁ x|) ^ 2 * t ≤
        initialVelocityNorm 1 (TauCeti.W1p.value u₁) ^ 2 * t := by
      calc (eLpNorm (⇑(TauCeti.W1p.value u₁)) 2 volume).toReal ^ 2 +
            (∫ x : EuclideanSpace ℝ (Fin 1), |TauCeti.W1p.value u₁ x|) ^ 2 * t
          ≤ (eLpNorm (⇑(TauCeti.W1p.value u₁)) 2 volume).toReal ^ 2 * t +
              (∫ x : EuclideanSpace ℝ (Fin 1), |TauCeti.W1p.value u₁ x|) ^ 2 * t := by
            linarith
        _ = ((eLpNorm (⇑(TauCeti.W1p.value u₁)) 2 volume).toReal ^ 2 +
              (∫ x : EuclideanSpace ℝ (Fin 1), |TauCeti.W1p.value u₁ x|) ^ 2) * t := by ring
        _ ≤ initialVelocityNorm 1 (TauCeti.W1p.value u₁) ^ 2 * t :=
            mul_le_mul_of_nonneg_right
              (norm_sq_add_integral_abs_sq_le_initialVelocityNorm_sq u₁) ht0
    have hdiv : ‖TauCeti.W1p.value (waveSolution 1 0 u₁ t)‖ ^ 2 ≤
        (Real.sqrt (C / (2 * Real.pi)) *
          initialVelocityNorm 1 (TauCeti.W1p.value u₁) * Real.sqrt t) ^ 2 := by
      have hsq1 : (2 * Real.pi) * ‖TauCeti.W1p.value (waveSolution 1 0 u₁ t)‖ ^ 2 ≤
          C * (initialVelocityNorm 1 (TauCeti.W1p.value u₁) ^ 2 * t) := by
        calc (2 * Real.pi) * ‖TauCeti.W1p.value (waveSolution 1 0 u₁ t)‖ ^ 2
            = ∫ ξ : EuclideanSpace ℝ (Fin 1),
                ‖waveFreqMultiplier 1 t ξ *
                  paperFourier (fun x ↦ (TauCeti.W1p.value u₁ x : ℂ)) ξ‖ ^ 2 := hplanch
          _ ≤ C * ((eLpNorm (⇑(TauCeti.W1p.value u₁)) 2 volume).toReal ^ 2 +
                (∫ x : EuclideanSpace ℝ (Fin 1), |TauCeti.W1p.value u₁ x|) ^ 2 * t) := hfourier
          _ ≤ C * (initialVelocityNorm 1 (TauCeti.W1p.value u₁) ^ 2 * t) :=
              mul_le_mul_of_nonneg_left hcomb hC_pos.le
      have hdiv' := (le_div_iff₀' h2pi_pos).mpr hsq1
      have hsqrt_c : Real.sqrt (C / (2 * Real.pi)) ^ 2 = C / (2 * Real.pi) :=
        Real.sq_sqrt (div_pos hC_pos h2pi_pos).le
      have hrhs : C * (initialVelocityNorm 1 (TauCeti.W1p.value u₁) ^ 2 * t) / (2 * Real.pi) =
          (Real.sqrt (C / (2 * Real.pi)) *
            initialVelocityNorm 1 (TauCeti.W1p.value u₁) * Real.sqrt t) ^ 2 := by
        rw [mul_pow, mul_pow, hsqrt_c, Real.sq_sqrt ht0]
        ring
      exact hdiv'.trans_eq hrhs
    exact le_of_pow_le_pow_left₀ two_ne_zero
      (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (initialVelocityNorm_nonneg _ _))
        (Real.sqrt_nonneg _)) hdiv
  · intro γ hγ
    obtain ⟨C, hC_pos, hlow⟩ := lemma_3_1_lowerBound_dim1_of_memLp γ hγ
    have h2pi_pos : 0 < 2 * Real.pi := by positivity
    refine ⟨Real.sqrt (C / (2 * Real.pi)), Real.sqrt_pos.mpr (div_pos hC_pos h2pi_pos),
      fun u₁ hu₁ ↦ ?_⟩
    obtain ⟨T₀, hT₀, htlow⟩ := hlow (TauCeti.W1p.value u₁) hu₁ (memLp_value_two u₁)
    refine ⟨T₀, hT₀, fun t ht ↦ ?_⟩
    have ht0 : 0 ≤ t := by linarith
    have hw_eq := integral_norm_sq_wWave_eq hu₁.integrable ht0
    rw [pow_one] at hw_eq
    have hw := htlow t ht
    have hsq : (Real.sqrt (C / (2 * Real.pi)) *
          |∫ x : EuclideanSpace ℝ (Fin 1), TauCeti.W1p.value u₁ x| * Real.sqrt t) ^ 2 ≤
        ‖TauCeti.W1p.value (waveSolution 1 0 u₁ t)‖ ^ 2 := by
      have hw' : C * (∫ x : EuclideanSpace ℝ (Fin 1), TauCeti.W1p.value u₁ x) ^ 2 * t ≤
          (2 * Real.pi) * ‖TauCeti.W1p.value (waveSolution 1 0 u₁ t)‖ ^ 2 := hw.trans_eq hw_eq
      have hdiv' := (div_le_iff₀' h2pi_pos).mpr hw'
      have hsqrt_c : Real.sqrt (C / (2 * Real.pi)) ^ 2 = C / (2 * Real.pi) :=
        Real.sq_sqrt (div_pos hC_pos h2pi_pos).le
      have hlhs : (Real.sqrt (C / (2 * Real.pi)) *
            |∫ x : EuclideanSpace ℝ (Fin 1), TauCeti.W1p.value u₁ x| * Real.sqrt t) ^ 2 =
          C * (∫ x : EuclideanSpace ℝ (Fin 1), TauCeti.W1p.value u₁ x) ^ 2 * t /
            (2 * Real.pi) := by
        rw [mul_pow, mul_pow, hsqrt_c, sq_abs, Real.sq_sqrt ht0]
        ring
      exact hlhs.trans_le hdiv'
    exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq

/-- **Theorem 1.2**: optimal `√(log t)` growth rate for `‖u(t, ·)‖_{L²(ℝ²)}` when `n = 2`, `u₀ = 0`,
and `u₁ ∈ H¹(ℝ²)`, giving the upper bound `O(I_{0,2} √(log t))` for `u₁ ∈ L¹(ℝ²)` and the lower
bound `C₂ |∫ u₁| √(log t)` for `u₁ ∈ L^{1,γ}(ℝ²)` with `γ ∈ (0, 1]`. -/
theorem theorem_1_2_growth_dim2 :
    (∃ C₁ > (0 : ℝ), ∃ T₁ > (1 : ℝ), ∀ (u₁ : H1Space 2),
      Integrable (TauCeti.W1p.value u₁) volume → ∀ t ≥ T₁,
        ‖TauCeti.W1p.value (waveSolution 2 0 u₁ t)‖ ≤
          C₁ * initialVelocityNorm 2 (TauCeti.W1p.value u₁) * Real.sqrt (Real.log t)) ∧
    (∀ γ ∈ Set.Ioc (0 : ℝ) 1, ∃ C₂ > (0 : ℝ), ∀ (u₁ : H1Space 2),
      MemWeightedL1Gamma 2 γ (TauCeti.W1p.value u₁) → ∃ T₂ > (1 : ℝ), ∀ t ≥ T₂,
        C₂ * |∫ x : EuclideanSpace ℝ (Fin 2), TauCeti.W1p.value u₁ x| *
            Real.sqrt (Real.log t) ≤
          ‖TauCeti.W1p.value (waveSolution 2 0 u₁ t)‖) := by
  constructor
  · obtain ⟨C, hC_pos, T₀, hT₀, hup⟩ := lemma_4_2_upperBound_dim2
    have hden_pos : 0 < (2 * Real.pi) ^ 2 := by positivity
    refine ⟨Real.sqrt (C / (2 * Real.pi) ^ 2), Real.sqrt_pos.mpr (div_pos hC_pos hden_pos),
      T₀, hT₀, fun u₁ hu₁ t ht ↦ ?_⟩
    have ht1 : 1 < t := hT₀.trans_le ht
    have hlog_pos : 0 < Real.log t := Real.log_pos ht1
    have hplanch := norm_value_waveSolution_zero_sq_eq hu₁ (by linarith : 0 ≤ t)
    have hfourier := hup (TauCeti.W1p.value u₁) hu₁ (memLp_value_two u₁) t ht
    have hsq : ‖TauCeti.W1p.value (waveSolution 2 0 u₁ t)‖ ^ 2 ≤
        (Real.sqrt (C / (2 * Real.pi) ^ 2) *
          initialVelocityNorm 2 (TauCeti.W1p.value u₁) * Real.sqrt (Real.log t)) ^ 2 := by
      have hcomb : C * ((eLpNorm (⇑(TauCeti.W1p.value u₁)) 2 volume).toReal ^ 2 +
            (∫ x : EuclideanSpace ℝ (Fin 2), |TauCeti.W1p.value u₁ x|) ^ 2) * Real.log t ≤
          C * initialVelocityNorm 2 (TauCeti.W1p.value u₁) ^ 2 * Real.log t :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (norm_sq_add_integral_abs_sq_le_initialVelocityNorm_sq u₁)
            hC_pos.le)
          hlog_pos.le
      have hsq1 : (2 * Real.pi) ^ 2 * ‖TauCeti.W1p.value (waveSolution 2 0 u₁ t)‖ ^ 2 ≤
          C * initialVelocityNorm 2 (TauCeti.W1p.value u₁) ^ 2 * Real.log t :=
        hplanch.trans_le (hfourier.trans hcomb)
      have hdiv' := (le_div_iff₀' hden_pos).mpr hsq1
      have hsqrt_c : Real.sqrt (C / (2 * Real.pi) ^ 2) ^ 2 = C / (2 * Real.pi) ^ 2 :=
        Real.sq_sqrt (div_pos hC_pos hden_pos).le
      have hsqrt_log : Real.sqrt (Real.log t) ^ 2 = Real.log t := Real.sq_sqrt hlog_pos.le
      have hrhs : C * initialVelocityNorm 2 (TauCeti.W1p.value u₁) ^ 2 * Real.log t /
            (2 * Real.pi) ^ 2 =
          (Real.sqrt (C / (2 * Real.pi) ^ 2) *
            initialVelocityNorm 2 (TauCeti.W1p.value u₁) * Real.sqrt (Real.log t)) ^ 2 := by
        rw [mul_pow _ (Real.sqrt (Real.log t)) 2,
          mul_pow _ (initialVelocityNorm 2 (TauCeti.W1p.value u₁)) 2, hsqrt_c, hsqrt_log]
        ring
      exact hdiv'.trans_eq hrhs
    exact le_of_pow_le_pow_left₀ two_ne_zero
      (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (initialVelocityNorm_nonneg _ _))
        (Real.sqrt_nonneg _)) hsq
  · intro γ hγ
    obtain ⟨C, hC_pos, hlow⟩ := lemma_3_2_lowerBound_dim2_of_memLp γ hγ
    have hden_pos : 0 < (2 * Real.pi) ^ 2 := by positivity
    refine ⟨Real.sqrt (C / (2 * Real.pi) ^ 2), Real.sqrt_pos.mpr (div_pos hC_pos hden_pos),
      fun u₁ hu₁ ↦ ?_⟩
    obtain ⟨T₀, hT₀, htlow⟩ := hlow (TauCeti.W1p.value u₁) hu₁ (memLp_value_two u₁)
    refine ⟨T₀, hT₀, fun t ht ↦ ?_⟩
    have ht1 : 1 < t := hT₀.trans_le ht
    have hlog_pos : 0 < Real.log t := Real.log_pos ht1
    have hw_eq := integral_norm_sq_wWave_eq hu₁.integrable (by linarith : 0 ≤ t)
    have hw := htlow t ht
    have hsq : (Real.sqrt (C / (2 * Real.pi) ^ 2) *
          |∫ x : EuclideanSpace ℝ (Fin 2), TauCeti.W1p.value u₁ x| *
          Real.sqrt (Real.log t)) ^ 2 ≤
        ‖TauCeti.W1p.value (waveSolution 2 0 u₁ t)‖ ^ 2 := by
      have hw' : C * (∫ x : EuclideanSpace ℝ (Fin 2), TauCeti.W1p.value u₁ x) ^ 2 * Real.log t ≤
          (2 * Real.pi) ^ 2 * ‖TauCeti.W1p.value (waveSolution 2 0 u₁ t)‖ ^ 2 := hw.trans_eq hw_eq
      have hdiv' := (div_le_iff₀' hden_pos).mpr hw'
      have hsqrt_c : Real.sqrt (C / (2 * Real.pi) ^ 2) ^ 2 = C / (2 * Real.pi) ^ 2 :=
        Real.sq_sqrt (div_pos hC_pos hden_pos).le
      have hsqrt_log : Real.sqrt (Real.log t) ^ 2 = Real.log t := Real.sq_sqrt hlog_pos.le
      have hlhs : (Real.sqrt (C / (2 * Real.pi) ^ 2) *
            |∫ x : EuclideanSpace ℝ (Fin 2), TauCeti.W1p.value u₁ x| *
            Real.sqrt (Real.log t)) ^ 2 =
          C * (∫ x : EuclideanSpace ℝ (Fin 2), TauCeti.W1p.value u₁ x) ^ 2 * Real.log t /
            (2 * Real.pi) ^ 2 := by
        rw [mul_pow _ (Real.sqrt (Real.log t)) 2,
          mul_pow _ |∫ x : EuclideanSpace ℝ (Fin 2), TauCeti.W1p.value u₁ x| 2,
          hsqrt_c, sq_abs, hsqrt_log]
        ring
      exact hlhs.trans_le hdiv'
    exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq

end GrowthTheorems

/-! ### Gaussian Initial Data Witnesses and Non-Vacuity (`n = 1, 2, 3`) -/

section GaussianWitnesses

private def gaussianSchwartz (n : ℕ) : 𝓢(EuclideanSpace ℝ (Fin n), ℝ) :=
  (SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin n)) (b := (1 / 2 : ℂ))
    (by norm_num)).postcompCLM Complex.reCLM

private lemma gaussianSchwartz_apply (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    gaussianSchwartz n x = Real.exp (-‖x‖ ^ 2 / 2) := by
  rw [gaussianSchwartz, SchwartzMap.postcompCLM_apply, SchwartzMap.gaussian_apply]
  have heq : -(1 / 2 : ℂ) * (‖x‖ : ℂ) ^ 2 = ((-‖x‖ ^ 2 / 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [heq, ← Complex.ofReal_exp, Complex.reCLM_apply, Complex.ofReal_re]

/-- Concrete standard Gaussian initial datum `x ↦ exp (-‖x‖² / 2)` in `H¹(ℝⁿ)`. -/
def gaussianH1 (n : ℕ) : H1Space n :=
  SchwartzMap.realToW1p (gaussianSchwartz n)

/-- Almost-everywhere formula `TauCeti.W1p.value (gaussianH1 n) x = exp (-‖x‖² / 2)`. -/
theorem coeFn_value_gaussianH1_ae (n : ℕ) :
    (⇑(TauCeti.W1p.value (gaussianH1 n)) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume]
      fun x : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-‖x‖ ^ 2 / 2) := by
  rw [gaussianH1]
  filter_upwards [SchwartzMap.coeFn_value_realToW1p_ae (gaussianSchwartz n)] with x hx
  rw [hx, gaussianSchwartz_apply]

/-- `gaussianH1 n` is nonzero in `H¹(ℝⁿ)` for every dimension `n`. -/
theorem gaussianH1_ne_zero (n : ℕ) : gaussianH1 n ≠ 0 := by
  intro hzero
  have hval0 : (⇑(TauCeti.W1p.value (gaussianH1 n)) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume]
      0 := by
    rw [hzero, ← TauCeti.W1p.valueL_apply, map_zero]
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      Lp.coeFn_zero ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
        ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))))
  have hae : (fun x : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-‖x‖ ^ 2 / 2)) =ᵐ[volume] 0 :=
    (coeFn_value_gaussianH1_ae n).symm.trans hval0
  have heq := (Continuous.ae_eq_iff_eq (volume : Measure (EuclideanSpace ℝ (Fin n)))
    (by fun_prop) continuous_zero).mp hae
  have h0 := congrFun heq 0
  simp at h0

/-- The Gaussian witness `gaussianH1 n` belongs to `L¹(ℝⁿ)`. -/
theorem integrable_value_gaussianH1 (n : ℕ) :
    Integrable (TauCeti.W1p.value (gaussianH1 n)) volume :=
  (gaussianSchwartz n).integrable.congr
    ((coeFn_value_gaussianH1_ae n).symm.mono fun x hx ↦ by
      simpa [gaussianSchwartz_apply] using hx)

/-- For every `γ ∈ (0, 1]`, `gaussianH1 n` belongs to `L^{1,γ}(ℝⁿ)`. -/
theorem memWeightedL1Gamma_value_gaussianH1 (n : ℕ) {γ : ℝ} (hγ : γ ∈ Set.Ioc (0 : ℝ) 1) :
    MemWeightedL1Gamma n γ (TauCeti.W1p.value (gaussianH1 n)) := by
  have hmeas : AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ (Fin n) ↦
        (1 + ‖x‖ ^ γ) * |gaussianSchwartz n x|) volume :=
    ((measurable_const.add (continuous_norm.measurable.pow_const γ)).aestronglyMeasurable).mul
      (continuous_abs.comp_aestronglyMeasurable
        (gaussianSchwartz n).continuous.aestronglyMeasurable)
  have hdom : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      2 * ‖gaussianSchwartz n x‖ + ‖x‖ * ‖gaussianSchwartz n x‖) volume :=
    ((gaussianSchwartz n).integrable.norm.const_mul 2).add
      (by simpa using (gaussianSchwartz n).integrable_pow_mul volume 1)
  have hw_schwartz : MemWeightedL1Gamma n γ (gaussianSchwartz n) := by
    refine ⟨(gaussianSchwartz n).continuous.aestronglyMeasurable, hdom.mono' hmeas
      (.of_forall fun x ↦ ?_)⟩
    have hrpow : ‖x‖ ^ γ ≤ 1 + ‖x‖ := by
      rcases le_or_gt ‖x‖ 1 with hle | hgt
      · exact (Real.rpow_le_one (norm_nonneg x) hle hγ.1.le).trans
          (le_add_of_nonneg_right (norm_nonneg x))
      · exact (Real.rpow_le_rpow_of_exponent_le hgt.le hγ.2).trans
          (by simpa only [Real.rpow_one] using le_add_of_nonneg_left zero_le_one)
    have hwt : 0 ≤ 1 + ‖x‖ ^ γ := add_nonneg zero_le_one (Real.rpow_nonneg (norm_nonneg x) γ)
    rw [Real.norm_of_nonneg (mul_nonneg hwt (abs_nonneg _)), Real.norm_eq_abs]
    calc (1 + ‖x‖ ^ γ) * |gaussianSchwartz n x|
        ≤ (1 + (1 + ‖x‖)) * |gaussianSchwartz n x| :=
          mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ = 2 * |gaussianSchwartz n x| + ‖x‖ * |gaussianSchwartz n x| := by ring
  exact hw_schwartz.congr_ae
    ((coeFn_value_gaussianH1_ae n).symm.mono fun x hx ↦ by
      simpa [gaussianSchwartz_apply] using hx)

/-- The Gaussian witness `gaussianH1 n` has strictly positive spatial mean `∫ u₁ > 0`. -/
theorem integral_value_gaussianH1_pos (n : ℕ) :
    0 < ∫ x : EuclideanSpace ℝ (Fin n), TauCeti.W1p.value (gaussianH1 n) x := by
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-‖x‖ ^ 2 / 2)) volume :=
    (integrable_value_gaussianH1 n).congr (coeFn_value_gaussianH1_ae n)
  have hpos : 0 < ∫ x : EuclideanSpace ℝ (Fin n), Real.exp (-‖x‖ ^ 2 / 2) :=
    integral_pos_of_integrable_nonneg_ne_zero (by fun_prop) hint
      (fun x ↦ (Real.exp_pos _).le) (x := 0) (by simp)
  rw [integral_congr_ae (coeFn_value_gaussianH1_ae n)]
  exact hpos

/-- For every dimension `n` and time `t > 0`, the frequency integral `∫ ‖wWave n t (gaussianH1 n)‖²`
and the solution `L²` norm `‖waveSolution n 0 (gaussianH1 n) t‖` are strictly positive. -/
theorem norm_waveSolution_zero_gaussianH1_pos (n : ℕ) {t : ℝ} (ht : 0 < t) :
    0 < ∫ ξ : EuclideanSpace ℝ (Fin n),
        ‖wWave n t (TauCeti.W1p.value (gaussianH1 n)) ξ‖ ^ 2 ∧
      0 < ‖TauCeti.W1p.value (waveSolution n 0 (gaussianH1 n) t)‖ := by
  have hu₁ := integrable_value_gaussianH1 n
  have hcont : Continuous (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      ‖wWave n t (TauCeti.W1p.value (gaussianH1 n)) ξ‖ ^ 2) :=
    ((continuous_wWave t hu₁).norm).pow 2
  have hint := integrable_norm_sq_wWave t hu₁ (memLp_value_two (gaussianH1 n))
  have h0_ne : ‖wWave n t (TauCeti.W1p.value (gaussianH1 n)) 0‖ ^ 2 ≠ 0 := by
    have hmean := integral_value_gaussianH1_pos n
    have hval0 : wWave n t (TauCeti.W1p.value (gaussianH1 n)) 0 =
        (t : ℂ) *
          ((∫ x : EuclideanSpace ℝ (Fin n), TauCeti.W1p.value (gaussianH1 n) x : ℝ) : ℂ) := by
      rw [wWave_apply, waveFreqMultiplier_def, norm_zero, waveKernel_zero_right, paperFourier_def]
      congr 1
      simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero,
        one_smul]
      simpa only [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integral_comp_comm hu₁
    rw [hval0]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (mul_ne_zero
      (Complex.ofReal_ne_zero.mpr ht.ne') (Complex.ofReal_ne_zero.mpr hmean.ne')))
  have hfreq_pos : 0 < ∫ ξ : EuclideanSpace ℝ (Fin n),
      ‖wWave n t (TauCeti.W1p.value (gaussianH1 n)) ξ‖ ^ 2 :=
    integral_pos_of_integrable_nonneg_ne_zero hcont hint (fun _ ↦ sq_nonneg _) h0_ne
  have hw_eq := integral_norm_sq_wWave_eq hu₁ ht.le
  have hmul_pos : 0 < (2 * Real.pi) ^ n *
      ‖TauCeti.W1p.value (waveSolution n 0 (gaussianH1 n) t)‖ ^ 2 := hw_eq ▸ hfreq_pos
  have hsq_pos : 0 < ‖TauCeti.W1p.value (waveSolution n 0 (gaussianH1 n) t)‖ ^ 2 :=
    pos_of_mul_pos_right hmul_pos (by positivity)
  have hnorm_pos : 0 < ‖TauCeti.W1p.value (waveSolution n 0 (gaussianH1 n) t)‖ := by
    by_contra hle
    have h0 : ‖TauCeti.W1p.value (waveSolution n 0 (gaussianH1 n) t)‖ = 0 :=
      le_antisymm (not_lt.mp hle) (norm_nonneg _)
    simp [h0] at hsq_pos
  exact ⟨hfreq_pos, hnorm_pos⟩

/-- Non-vacuous intended-domain witness in dimension `n = 1`: `gaussianH1 1` satisfies all
hypotheses of `theorem_1_1_growth_dim1` with strictly positive spatial mean `∫ u₁ > 0` and
two-sided `√t` growth. -/
theorem witness_dim1_gaussian :
    0 < ∫ x : EuclideanSpace ℝ (Fin 1), TauCeti.W1p.value (gaussianH1 1) x ∧
      ∃ C₁ > (0 : ℝ), ∃ C₂ > (0 : ℝ), ∃ T₀ ≥ (1 : ℝ), ∀ t ≥ T₀,
        C₂ * |∫ x : EuclideanSpace ℝ (Fin 1), TauCeti.W1p.value (gaussianH1 1) x| * Real.sqrt t ≤
            ‖TauCeti.W1p.value (waveSolution 1 0 (gaussianH1 1) t)‖ ∧
          ‖TauCeti.W1p.value (waveSolution 1 0 (gaussianH1 1) t)‖ ≤
            C₁ * initialVelocityNorm 1 (TauCeti.W1p.value (gaussianH1 1)) * Real.sqrt t := by
  obtain ⟨⟨C₁, hC₁, T₁, hT₁, hup⟩, hlow_all⟩ := theorem_1_1_growth_dim1
  obtain ⟨C₂, hC₂, hlow⟩ := hlow_all 1 ⟨by norm_num, le_rfl⟩
  obtain ⟨T₂, hT₂, htlow⟩ := hlow (gaussianH1 1)
    (memWeightedL1Gamma_value_gaussianH1 1 ⟨by norm_num, le_rfl⟩)
  refine ⟨integral_value_gaussianH1_pos 1, C₁, hC₁, C₂, hC₂, max T₁ T₂,
    hT₁.trans (le_max_left _ _), fun t ht ↦ ?_⟩
  exact ⟨htlow t ((le_max_right _ _).trans ht),
    hup (gaussianH1 1) (integrable_value_gaussianH1 1) t ((le_max_left _ _).trans ht)⟩

/-- Non-vacuous intended-domain witness in dimension `n = 2`: `gaussianH1 2` satisfies all
hypotheses of `theorem_1_2_growth_dim2` with strictly positive spatial mean `∫ u₁ > 0` and
two-sided `√(log t)` growth. -/
theorem witness_dim2_gaussian :
    0 < ∫ x : EuclideanSpace ℝ (Fin 2), TauCeti.W1p.value (gaussianH1 2) x ∧
      ∃ C₁ > (0 : ℝ), ∃ C₂ > (0 : ℝ), ∃ T₀ > (1 : ℝ), ∀ t ≥ T₀,
        C₂ * |∫ x : EuclideanSpace ℝ (Fin 2), TauCeti.W1p.value (gaussianH1 2) x| *
              Real.sqrt (Real.log t) ≤
            ‖TauCeti.W1p.value (waveSolution 2 0 (gaussianH1 2) t)‖ ∧
          ‖TauCeti.W1p.value (waveSolution 2 0 (gaussianH1 2) t)‖ ≤
            C₁ * initialVelocityNorm 2 (TauCeti.W1p.value (gaussianH1 2)) *
              Real.sqrt (Real.log t) := by
  obtain ⟨⟨C₁, hC₁, T₁, hT₁, hup⟩, hlow_all⟩ := theorem_1_2_growth_dim2
  obtain ⟨C₂, hC₂, hlow⟩ := hlow_all 1 ⟨by norm_num, le_rfl⟩
  obtain ⟨T₂, hT₂, htlow⟩ := hlow (gaussianH1 2)
    (memWeightedL1Gamma_value_gaussianH1 2 ⟨by norm_num, le_rfl⟩)
  refine ⟨integral_value_gaussianH1_pos 2, C₁, hC₁, C₂, hC₂, max T₁ T₂,
    hT₁.trans_le (le_max_left _ _), fun t ht ↦ ?_⟩
  exact ⟨htlow t ((le_max_right _ _).trans ht),
    hup (gaussianH1 2) (integrable_value_gaussianH1 2) t ((le_max_left _ _).trans ht)⟩

end GaussianWitnesses

/-! ### High-Dimensional Boundedness (`n ≥ 3`): Lemma 5.1, Counterexample, and Remark 5.1 -/

section HighDimension

/-- Counterexample to Lemma 5.1's unscaled Plancherel equality `‖u(t, ·)‖² = ‖w(t, ·)‖²`: for
every `n ≥ 1` (in particular `n ≥ 3`), the Gaussian velocity `gaussianH1 n ∈ H¹(ℝⁿ) ∩ L¹(ℝⁿ)`
yields `‖u(t)‖_{L²}² < ∫ ‖wWave n t u₁ ξ‖²` at every `t > 0`. -/
theorem lemma_5_1_plancherel_equality_counterexample {n : ℕ} (hn : 1 ≤ n) :
    ∃ u₁ : H1Space n, Integrable (TauCeti.W1p.value u₁) volume ∧
      (∀ γ ∈ Set.Ioc (0 : ℝ) 1, MemWeightedL1Gamma n γ (TauCeti.W1p.value u₁)) ∧
      ∀ t : ℝ, 0 < t →
        ‖TauCeti.W1p.value (waveSolution n 0 u₁ t)‖ ^ 2 <
          ∫ ξ : EuclideanSpace ℝ (Fin n), ‖wWave n t (TauCeti.W1p.value u₁) ξ‖ ^ 2 := by
  refine ⟨gaussianH1 n, integrable_value_gaussianH1 n,
    fun _ hγ ↦ memWeightedL1Gamma_value_gaussianH1 n hγ, fun t ht ↦ ?_⟩
  have hw_eq := integral_norm_sq_wWave_eq (integrable_value_gaussianH1 n) ht.le
  have hnorm_pos := (norm_waveSolution_zero_gaussianH1_pos n ht).2
  have hsq_pos : 0 < ‖TauCeti.W1p.value (waveSolution n 0 (gaussianH1 n) t)‖ ^ 2 :=
    sq_pos_of_pos hnorm_pos
  have h2pi_gt : (1 : ℝ) < 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hpow_gt : (1 : ℝ) < (2 * Real.pi) ^ n := one_lt_pow₀ h2pi_gt (by omega)
  rw [hw_eq]
  nlinarith

/-- Explicit refutation of `‖u(t, ·)‖_{L²}² = ‖w(t, ·)‖_{L²}²` for `t ≫ 1` in `n ≥ 3`. -/
theorem not_forall_lemma_5_1_equality {n : ℕ} (hn : 3 ≤ n) :
    ¬ ∀ (u₁ : H1Space n), Integrable (TauCeti.W1p.value u₁) volume →
      ∃ T₀ : ℝ, ∀ t ≥ T₀,
        ‖TauCeti.W1p.value (waveSolution n 0 u₁ t)‖ ^ 2 =
          ∫ ξ : EuclideanSpace ℝ (Fin n), ‖wWave n t (TauCeti.W1p.value u₁) ξ‖ ^ 2 := by
  intro hall
  obtain ⟨u₁, hu₁, _, hlt⟩ := lemma_5_1_plancherel_equality_counterexample (by omega : 1 ≤ n)
  obtain ⟨T₀, hT₀⟩ := hall u₁ hu₁
  let t : ℝ := max T₀ 1
  have ht_pos : 0 < t := (zero_lt_one.trans_le (le_max_right _ _))
  exact (hlt t ht_pos).ne (hT₀ t (le_max_left _ _))

/-- Repaired **Lemma 5.1** (`n ≥ 3`): exact `(2π)ⁿ`-scaled Plancherel identity and uniform-in-time
`L²`-boundedness `‖u(t, ·)‖_{L²}² ≤ C (‖u₁‖_{L²}² + ‖u₁‖_{L¹}²)` for `u₀ = 0`, `u₁ ∈ H¹ ∩ L¹`, and
all `t ≥ 0`. -/
theorem lemma_5_1_highDim_bound :
    ∀ {n : ℕ}, 3 ≤ n →
      (∀ (u₁ : H1Space n), Integrable (TauCeti.W1p.value u₁) volume → ∀ t ≥ (0 : ℝ),
        (2 * Real.pi) ^ n * ‖TauCeti.W1p.value (waveSolution n 0 u₁ t)‖ ^ 2 =
          ∫ ξ : EuclideanSpace ℝ (Fin n), ‖wWave n t (TauCeti.W1p.value u₁) ξ‖ ^ 2) ∧
      (∃ C > (0 : ℝ), ∀ (u₁ : H1Space n),
        Integrable (TauCeti.W1p.value u₁) volume → ∀ t ≥ (0 : ℝ),
          ‖TauCeti.W1p.value (waveSolution n 0 u₁ t)‖ ^ 2 ≤
            C * (‖TauCeti.W1p.value u₁‖ ^ 2 +
              (∫ x : EuclideanSpace ℝ (Fin n), |TauCeti.W1p.value u₁ x|) ^ 2)) := by
  intro n hn
  constructor
  · intro u₁ hu₁ t ht
    exact (integral_norm_sq_wWave_eq hu₁ ht).symm
  · obtain ⟨C, hC_pos, hup⟩ := upperBound_wWave_highDim hn
    have hden_pos : 0 < (2 * Real.pi) ^ n := by positivity
    refine ⟨C / (2 * Real.pi) ^ n, div_pos hC_pos hden_pos, fun u₁ hu₁ t ht ↦ ?_⟩
    have hplanch := norm_value_waveSolution_zero_sq_eq hu₁ ht
    have hfourier := hup (TauCeti.W1p.value u₁) hu₁ (memLp_value_two u₁) t ht
    rw [eLpNorm_value_toReal_eq u₁] at hfourier
    have hdiv := (le_div_iff₀' hden_pos).mpr (hplanch.trans_le hfourier)
    exact hdiv.trans_eq (by ring)

/-- **Remark 5.1** (`n ≥ 3`): adding nontrivial initial displacement `u₀ ∈ H¹(ℝⁿ)` preserves the
uniform-in-time `L²` bound `‖u(t, ·)‖_{L²}² ≤ 2 ‖u₀‖_{L²}² + C (‖u₁‖_{L²}² + ‖u₁‖_{L¹}²)` for
all `t ≥ 0`. -/
theorem remark_5_1_highDim_nonzero_u0 :
    ∀ {n : ℕ}, 3 ≤ n → ∃ C > (0 : ℝ), ∀ (u₀ u₁ : H1Space n),
      Integrable (TauCeti.W1p.value u₁) volume → ∀ t ≥ (0 : ℝ),
        ‖TauCeti.W1p.value (waveSolution n u₀ u₁ t)‖ ^ 2 ≤
          2 * ‖TauCeti.W1p.value u₀‖ ^ 2 +
            C * (‖TauCeti.W1p.value u₁‖ ^ 2 +
              (∫ x : EuclideanSpace ℝ (Fin n), |TauCeti.W1p.value u₁ x|) ^ 2) := by
  intro n hn
  obtain ⟨C, hC_pos, hup⟩ := upperBound_wWave_highDim hn
  have hden_pos : 0 < (2 * Real.pi) ^ n := by positivity
  refine ⟨2 * C / (2 * Real.pi) ^ n, div_pos (by positivity) hden_pos, fun u₀ u₁ hu₁ t ht ↦ ?_⟩
  let U := paperFourierL2 n (TauCeti.W1p.toComplexLp (waveSolution n u₀ u₁ t))
  let U₀ := paperFourierL2 n (TauCeti.W1p.toComplexLp u₀)
  let U₁ := paperFourierL2 n (TauCeti.W1p.toComplexLp u₁)
  have hf₁ : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ (TauCeti.W1p.value u₁ x : ℂ))
      volume := hu₁.ofReal
  have hf₂ : MemLp (fun x : EuclideanSpace ℝ (Fin n) ↦ (TauCeti.W1p.value u₁ x : ℂ)) 2 volume :=
    (Lp.memLp (TauCeti.W1p.toComplexLp u₁)).ae_eq (TauCeti.W1p.coeFn_toComplexLp_ae u₁)
  have htoLp : hf₂.toLp (fun x ↦ (TauCeti.W1p.value u₁ x : ℂ)) = TauCeti.W1p.toComplexLp u₁ := by
    apply Lp.ext
    filter_upwards [hf₂.coeFn_toLp, TauCeti.W1p.coeFn_toComplexLp_ae u₁] with x h1 h2
    rw [h1, h2]
  have hfour₁ : (⇑U₁ : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      paperFourier (fun x ↦ (TauCeti.W1p.value u₁ x : ℂ)) := by
    simpa only [U₁, htoLp] using coeFn_paperFourierL2_toLp_ae hf₁ hf₂
  have hint_sol : Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ‖U ξ‖ ^ 2) volume :=
    (Lp.memLp U).integrable_norm_pow two_ne_zero
  have hint_0 : Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ 2 * ‖U₀ ξ‖ ^ 2) volume :=
    ((Lp.memLp U₀).integrable_norm_pow two_ne_zero).const_mul 2
  have hint_1 : Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      2 * ‖waveFreqMultiplier n t ξ *
        paperFourier (fun x ↦ (TauCeti.W1p.value u₁ x : ℂ)) ξ‖ ^ 2) volume :=
    (integrable_norm_waveFreqMultiplier_mul_paperFourier_sq t hu₁
      (memLp_value_two u₁)).const_mul 2
  have hae_le : (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ‖U ξ‖ ^ 2) ≤ᵐ[volume]
      fun ξ ↦ 2 * ‖U₀ ξ‖ ^ 2 +
        2 * ‖waveFreqMultiplier n t ξ *
          paperFourier (fun x ↦ (TauCeti.W1p.value u₁ x : ℂ)) ξ‖ ^ 2 := by
    filter_upwards [paperFourierL2_waveSolution_ae u₀ u₁ ht, hfour₁] with ξ hξ hξ₁
    rw [show U ξ = _ from hξ, hξ₁]
    have htri : ‖(Real.cos (t * dispersionSymbol ‖ξ‖) : ℂ) * U₀ ξ +
        waveFreqMultiplier n t ξ *
          paperFourier (fun x ↦ (TauCeti.W1p.value u₁ x : ℂ)) ξ‖ ^ 2 ≤
      2 * ‖(Real.cos (t * dispersionSymbol ‖ξ‖) : ℂ) * U₀ ξ‖ ^ 2 +
        2 * ‖waveFreqMultiplier n t ξ *
          paperFourier (fun x ↦ (TauCeti.W1p.value u₁ x : ℂ)) ξ‖ ^ 2 := by
      have h1 := norm_add_le ((Real.cos (t * dispersionSymbol ‖ξ‖) : ℂ) * U₀ ξ)
        (waveFreqMultiplier n t ξ * paperFourier (fun x ↦ (TauCeti.W1p.value u₁ x : ℂ)) ξ)
      have hsq1 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      nlinarith [sq_nonneg (‖(Real.cos (t * dispersionSymbol ‖ξ‖) : ℂ) * U₀ ξ‖ -
        ‖waveFreqMultiplier n t ξ * paperFourier (fun x ↦ (TauCeti.W1p.value u₁ x : ℂ)) ξ‖)]
    have hcos : ‖(Real.cos (t * dispersionSymbol ‖ξ‖) : ℂ) * U₀ ξ‖ ^ 2 ≤ ‖U₀ ξ‖ ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      exact mul_le_of_le_one_left (sq_nonneg _) (Real.cos_sq_le_one _)
    linarith
  have hint_le : ∫ ξ : EuclideanSpace ℝ (Fin n), ‖U ξ‖ ^ 2 ≤
      (2 * ∫ ξ : EuclideanSpace ℝ (Fin n), ‖U₀ ξ‖ ^ 2) +
        2 * ∫ ξ : EuclideanSpace ℝ (Fin n),
          ‖waveFreqMultiplier n t ξ *
            paperFourier (fun x ↦ (TauCeti.W1p.value u₁ x : ℂ)) ξ‖ ^ 2 := by
    calc ∫ ξ : EuclideanSpace ℝ (Fin n), ‖U ξ‖ ^ 2
        ≤ ∫ ξ : EuclideanSpace ℝ (Fin n),
            (2 * ‖U₀ ξ‖ ^ 2 +
              2 * ‖waveFreqMultiplier n t ξ *
                paperFourier (fun x ↦ (TauCeti.W1p.value u₁ x : ℂ)) ξ‖ ^ 2) :=
          integral_mono_ae hint_sol (hint_0.add hint_1) hae_le
      _ = (2 * ∫ ξ : EuclideanSpace ℝ (Fin n), ‖U₀ ξ‖ ^ 2) +
            2 * ∫ ξ : EuclideanSpace ℝ (Fin n),
              ‖waveFreqMultiplier n t ξ *
                paperFourier (fun x ↦ (TauCeti.W1p.value u₁ x : ℂ)) ξ‖ ^ 2 := by
          rw [integral_add hint_0 hint_1, integral_const_mul, integral_const_mul]
  have heq_sol : ∫ ξ : EuclideanSpace ℝ (Fin n), ‖U ξ‖ ^ 2 =
      (2 * Real.pi) ^ n * ‖TauCeti.W1p.value (waveSolution n u₀ u₁ t)‖ ^ 2 := by
    rw [Lp.integral_norm_sq_eq_norm_sq, paperFourierL2_norm_sq, TauCeti.W1p.norm_toComplexLp]
  have heq_0 : ∫ ξ : EuclideanSpace ℝ (Fin n), ‖U₀ ξ‖ ^ 2 =
      (2 * Real.pi) ^ n * ‖TauCeti.W1p.value u₀‖ ^ 2 := by
    rw [Lp.integral_norm_sq_eq_norm_sq, paperFourierL2_norm_sq, TauCeti.W1p.norm_toComplexLp]
  have hup₁ := hup (TauCeti.W1p.value u₁) hu₁ (memLp_value_two u₁) t ht
  rw [eLpNorm_value_toReal_eq u₁] at hup₁
  have hmul_le : (2 * Real.pi) ^ n * ‖TauCeti.W1p.value (waveSolution n u₀ u₁ t)‖ ^ 2 ≤
      2 * ((2 * Real.pi) ^ n * ‖TauCeti.W1p.value u₀‖ ^ 2) +
        2 * (C * (‖TauCeti.W1p.value u₁‖ ^ 2 +
          (∫ x : EuclideanSpace ℝ (Fin n), |TauCeti.W1p.value u₁ x|) ^ 2)) := by
    rw [← heq_sol, ← heq_0]
    linarith [hint_le, hup₁]
  have hdiv := (le_div_iff₀' hden_pos).mpr hmul_le
  refine hdiv.trans_eq ?_
  field_simp [hden_pos.ne']

/-- Non-vacuous intended-domain witness in dimension `n = 3`: for nontrivial initial data
`u₀ = gaussianH1 3` and `u₁ = gaussianH1 3`, `waveSolution 3 u₀ u₁` satisfies energy conservation
and remains uniformly bounded in `L²(ℝ³)` for all `t ≥ 0`. -/
theorem witness_dim3_gaussian :
    0 < ‖TauCeti.W1p.value (gaussianH1 3)‖ ∧
      ∃ C > (0 : ℝ), ∀ t ≥ (0 : ℝ),
        totalEnergy (waveState 3 (gaussianH1 3) (gaussianH1 3) t) =
            totalEnergy (WithLp.toLp 2 (gaussianH1 3, gaussianH1 3)) ∧
          ‖TauCeti.W1p.value (waveSolution 3 (gaussianH1 3) (gaussianH1 3) t)‖ ^ 2 ≤
            2 * ‖TauCeti.W1p.value (gaussianH1 3)‖ ^ 2 +
              C * (‖TauCeti.W1p.value (gaussianH1 3)‖ ^ 2 +
                (∫ x : EuclideanSpace ℝ (Fin 3), |TauCeti.W1p.value (gaussianH1 3) x|) ^ 2) := by
  have hpos : 0 < ‖TauCeti.W1p.value (gaussianH1 3)‖ := by
    by_contra hle
    have h0 : TauCeti.W1p.value (gaussianH1 3) = 0 :=
      norm_eq_zero.mp (le_antisymm (not_lt.mp hle) (norm_nonneg _))
    have hval0 : (⇑(TauCeti.W1p.value (gaussianH1 3)) : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[volume]
        0 := by
      rw [h0]
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        Lp.coeFn_zero ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin 3))).restrict
          ((⊤ : Opens (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3))))
    have hint0 : ∫ x : EuclideanSpace ℝ (Fin 3), TauCeti.W1p.value (gaussianH1 3) x = 0 := by
      rw [integral_congr_ae hval0]
      simp
    linarith [integral_value_gaussianH1_pos 3]
  obtain ⟨C, hC_pos, hbound⟩ := remark_5_1_highDim_nonzero_u0 (n := 3) le_rfl
  exact ⟨hpos, C, hC_pos, fun t ht ↦
    ⟨totalEnergy_waveState_eq (gaussianH1 3) (gaussianH1 3) ht,
      hbound (gaussianH1 3) (gaussianH1 3) (integrable_value_gaussianH1 3) t ht⟩⟩

end HighDimension

end Papers.arxiv_2307_13329

end
