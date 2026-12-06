/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergii Favorov, "Generalized Fourier
   quasicrystals and almost periodic sets", arXiv:2308.07585v1,
   https://arxiv.org/abs/2308.07585. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_07585.FourierLogDeriv

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Papers.arxiv_2308_07585.MeasureAP

/-!
# Fourier Representation of the Logarithmic Derivative

Formalization of Proposition 4 (`main.tex:367-445`) from Section 3 of
S. Yu. Favorov, *"Generalized Fourier quasicrystals and almost periodic sets"*
(`arXiv:2308.07585v1`):

1. **Pointwise convergence of `mollifiedHalfExp` (`tendsto_mollifiedHalfExp_pointwise`)**:
   as `ε = 1 / (m + 1) → 0⁺`, `(mollifiedHalfExp hz hε hε1) γ` converges to `0` for `γ < 0`,
   to `-π i` at `γ = 0`, and to `-2π i e^{2π i γ z}` for `γ > 0`.
2. **Poisson–mollifier pairing (`mollifiedHalfExp_poisson_identity`,
   `tendsto_zeroSide_logDeriv`, `tendsto_spectralSide_logDeriv`)**:
   pairing `μ_A` and `𝓕 μ_A` against `mollifiedHalfExp` and passing to the limit `ε → 0⁺`
   identifies the symmetric partial-fraction sum of `f'(z)/f(z)` with the spectral series.
3. **Logarithmic derivative expansions, positivity of `b_0`, and horizontal Bohr almost
   periodicity (`prop4_logDeriv_upper`, `b_zero_pos_re`, `b_zero_ne_zero`,
   `prop4_logDeriv_lower`, `prop4_logDeriv_isBohrAlmostPeriodic`)**:
   gives the exact series on `z.im > 0` and (by Hermitian reflection `b_{-γ} = conj b_γ`) on
   `z.im < 0`, proves `0 < (b 0).re` (`b 0 ≠ 0`) for every Section 3 measure, and shows that
   `x ↦ f'(x + i y₀) / f(x + i y₀)` is Bohr almost periodic on `ℝ` for every `y₀ ≠ 0`.

## Main declarations

* `Papers.arxiv_2308_07585.prop4_logDeriv_upper`,
  `Papers.arxiv_2308_07585.b_zero_pos_re`,
  `Papers.arxiv_2308_07585.b_zero_ne_zero`,
  `Papers.arxiv_2308_07585.prop4_logDeriv_lower`,
  `Papers.arxiv_2308_07585.prop4_logDeriv_isBohrAlmostPeriodic`.

## Source correspondence

* `main.tex` (`arXiv:2308.07585v1`, Equations (10), (11), (13), `main.tex:369,373,389`):
  Proposition 4 (`main.tex:367-377`).

## Formalization Notes

* In `main.tex` (Proposition 4, Equations (10)–(11) and (13), `main.tex:367-390`), the proof
  omits the single atom at `γ = 0`: for a symmetric unit-mass mollifier `φ_ε`,
  `(α_z * φ_ε)(0) → -π i` (for `z.im > 0`) and `+π i` (for `z.im < 0`) while `α_z(0) = 0`.
  Consequently, the exact logarithmic derivative formulas include `-π i b_0` on `z.im > 0` and
  `+π i b_0` on `z.im < 0` (for example, when `a_n = n + 1/2`, `f(z) = cos(π z)`, `b_0 = 1`, and
  `f'(z)/f(z) = -π tan(π z) = -π i - 2π i ∑_{m ≥ 1} (-1)^m e^{2π i m z}` for `z.im > 0`). In fact,
  `b_zero_pos_re` proves `0 < (b 0).re` (`b 0 ≠ 0`) for every positive integer-mass measure
  satisfying Section 3's hypotheses, so the `∓π i b_0` correction is always nonzero. Since
  `b_0 = conj b_0 ∈ ℝ`, `-π i b_0` is purely imaginary and constant, so
  `prop4_logDeriv_isBohrAlmostPeriodic` holds verbatim.
-/

open Filter MeasureTheory Metric Set
open scoped Topology SchwartzMap FourierTransform RealInnerProductSpace

namespace Papers.arxiv_2308_07585

private lemma continuous_mollifier_exp_mul (z : ℂ) (ε : ℝ) :
    Continuous (fun s : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * z * (s : ℂ)) *
      ((ε⁻¹ * mollifier (s / ε) : ℝ) : ℂ)) :=
  (continuous_const.mul Complex.ofRealCLM.continuous).cexp.mul
    (Complex.ofRealCLM.continuous.comp (continuous_const.mul
      (mollifier_contDiff.continuous.comp (continuous_id.div_const ε))))

private lemma continuous_mollifier_exp_scale (z : ℂ) (ε : ℝ) :
    Continuous (fun u : ℝ ↦
      Complex.exp (-2 * Real.pi * Complex.I * z * ((ε * u : ℝ) : ℂ)) * (mollifier u : ℂ)) :=
  ((continuous_const.mul
    (Complex.ofRealCLM.continuous.comp (continuous_const.mul continuous_id))).cexp).mul
    (Complex.ofRealCLM.continuous.comp mollifier_contDiff.continuous)

private lemma tendsto_mollifiedHalfExp_pointwise {z : ℂ} (hz : 0 < z.im) (γ : ℝ) :
    Tendsto (fun m : ℕ ↦
      (mollifiedHalfExp hz (by positivity : (0 : ℝ) < 1 / ((m + 1 : ℕ) : ℝ))
        ((div_le_one (by positivity)).2 (by exact_mod_cast Nat.succ_pos m))) γ)
      atTop
      (𝓝 (if γ < 0 then 0
        else if γ = 0 then -Real.pi * Complex.I
        else -2 * Real.pi * Complex.I * Complex.exp (2 * Real.pi * Complex.I * (γ : ℂ) * z))) := by
  let ε : ℕ → ℝ := fun m ↦ 1 / ((m + 1 : ℕ) : ℝ)
  have hε_pos : ∀ m : ℕ, 0 < ε m := fun m ↦ by positivity
  have hε_lim : Tendsto ε atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  split_ifs with hneg h0
  · refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (-γ⁻¹)
    rw [Filter.EventuallyEq, Filter.eventually_atTop]
    refine ⟨N, fun m hm ↦ ?_⟩
    have hγpos : 0 < -γ := neg_pos.2 hneg
    have hε_lt : ε m ≤ -γ := by
      dsimp only [ε]
      rw [div_le_iff₀ (by positivity)]
      have h1 : -γ⁻¹ < (N : ℝ) := hN
      have h2 : (N : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hm.trans (Nat.le_succ m)
      have h3 : -γ⁻¹ < ((m + 1 : ℕ) : ℝ) := h1.trans_le h2
      have h4 := (mul_lt_mul_iff_right₀ hγpos).2 h3
      rw [neg_mul_neg, mul_inv_cancel₀ hneg.ne] at h4
      linarith
    exact (mollifiedHalfExpFun_eq_zero_of_le_neg_eps (hε_pos m)
      ((div_le_one (by positivity)).2 (by exact_mod_cast Nat.succ_pos m))
      (by linarith)).symm
  · subst h0
    have hhalf_int : (∫ u in (-1 : ℝ)..0, (mollifier u : ℂ)) = 1 / 2 := by
      have htot : (∫ u in (-1 : ℝ)..1, (mollifier u : ℂ)) = 1 := by
        rw [intervalIntegral.integral_of_le (by norm_num)]
        have hset : (∫ u in Ioc (-1 : ℝ) 1, (mollifier u : ℂ)) = ∫ u : ℝ, (mollifier u : ℂ) := by
          refine setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu ↦ ?_
          have habs : 1 ≤ |u| := by
            simp only [mem_Ioc, not_and_or, not_lt, not_le] at hu
            rcases hu with h1 | h2
            · exact le_abs.2 (Or.inr (by linarith))
            · exact h2.le.trans (le_abs_self u)
          simp [mollifier_eq_zero_of_one_le habs]
        have h1 := Complex.ofRealCLM.integral_comp_comm
          (mollifier_contDiff.continuous.integrable_of_hasCompactSupport
            (μ := volume) mollifier_hasCompactSupport)
        simpa [hset, integral_mollifier] using h1
      have hsplit : (∫ u in (-1 : ℝ)..0, (mollifier u : ℂ)) +
          (∫ u in (0 : ℝ)..1, (mollifier u : ℂ)) = 1 := by
        have hcont : Continuous (fun u : ℝ ↦ (mollifier u : ℂ)) :=
          Complex.ofRealCLM.continuous.comp mollifier_contDiff.continuous
        rw [intervalIntegral.integral_add_adjacent_intervals
          (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _), htot]
      have hsymm : (∫ u in (0 : ℝ)..1, (mollifier u : ℂ)) =
          ∫ u in (-1 : ℝ)..0, (mollifier u : ℂ) := by
        have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1)
          (fun u : ℝ ↦ (mollifier u : ℂ))
        simpa [mollifier_neg] using hcomp
      rw [hsymm] at hsplit
      have h2 : 2 * (∫ u in (-1 : ℝ)..0, (mollifier u : ℂ)) = 1 := by linear_combination hsplit
      exact eq_div_of_mul_eq two_ne_zero (by rw [mul_comm]; exact h2)
    have hsub_int : ∀ m : ℕ,
        (∫ s in (-1 : ℝ)..0,
          Complex.exp (-2 * Real.pi * Complex.I * z * (s : ℂ)) *
            ((ε m)⁻¹ * mollifier (s / ε m) : ℝ)) =
        ∫ u in (-1 : ℝ)..0,
          Complex.exp (-2 * Real.pi * Complex.I * z * ((ε m * u : ℝ) : ℂ)) * (mollifier u : ℂ) := by
      intro m
      have hcomp := intervalIntegral.integral_comp_mul_left
        (fun s : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * z * (s : ℂ)) *
          ((ε m)⁻¹ * mollifier (s / ε m) : ℝ)) (hε_pos m).ne' (a := -1) (b := 0)
      have hmul_zero : ε m * 0 = 0 := mul_zero _
      have hmul_neg : ε m * (-1) = -ε m := mul_neg_one _
      rw [hmul_zero, hmul_neg] at hcomp
      have htail0 : (∫ s in (-1 : ℝ)..(-ε m),
          Complex.exp (-2 * Real.pi * Complex.I * z * (s : ℂ)) *
            ((ε m)⁻¹ * mollifier (s / ε m) : ℝ)) = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℂ)) fun s hs ↦ ?_,
          intervalIntegral.integral_zero]
        have hε_le1 : ε m ≤ 1 := (div_le_one (by positivity)).2 (by exact_mod_cast Nat.succ_pos m)
        rw [uIcc_of_le (by linarith [hε_pos m])] at hs
        have hdiv : 1 ≤ |s / ε m| := by
          rw [abs_div, abs_of_pos (hε_pos m), le_div_iff₀ (hε_pos m), one_mul]
          exact le_abs.2 (Or.inr (by linarith [hs.2]))
        simp [mollifier_eq_zero_of_one_le hdiv]
      have hadj : (∫ s in (-1 : ℝ)..0,
          Complex.exp (-2 * Real.pi * Complex.I * z * (s : ℂ)) *
            ((ε m)⁻¹ * mollifier (s / ε m) : ℝ)) =
          ∫ s in (-ε m)..0,
            Complex.exp (-2 * Real.pi * Complex.I * z * (s : ℂ)) *
              ((ε m)⁻¹ * mollifier (s / ε m) : ℝ) := by
        rw [← intervalIntegral.integral_add_adjacent_intervals
          ((continuous_mollifier_exp_mul z (ε m)).intervalIntegrable _ _)
          ((continuous_mollifier_exp_mul z (ε m)).intervalIntegrable _ _), htail0, zero_add]
      have hcomp' : (∫ s in (-ε m)..0,
          Complex.exp (-2 * Real.pi * Complex.I * z * (s : ℂ)) *
            ((ε m)⁻¹ * mollifier (s / ε m) : ℝ)) =
          ε m * ∫ u in (-1 : ℝ)..0,
            Complex.exp (-2 * Real.pi * Complex.I * z * ((ε m * u : ℝ) : ℂ)) *
              ((ε m)⁻¹ * mollifier (ε m * u / ε m) : ℝ) := by
        rw [hcomp, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
          mul_inv_cancel₀ (hε_pos m).ne', Complex.ofReal_one, one_mul]
      rw [hadj, hcomp', ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      simp only [Complex.ofReal_mul, Complex.ofReal_inv, mul_div_cancel_left₀ _ (hε_pos m).ne']
      field_simp [Complex.ofReal_ne_zero.2 (hε_pos m).ne']
    have hlim_int : Tendsto (fun m : ℕ ↦
        ∫ u in (-1 : ℝ)..0,
          Complex.exp (-2 * Real.pi * Complex.I * z * ((ε m * u : ℝ) : ℂ)) * (mollifier u : ℂ))
        atTop (𝓝 (∫ u in (-1 : ℝ)..0, (mollifier u : ℂ))) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (bound := fun u : ℝ ↦ Real.exp (2 * Real.pi * z.im) * mollifier u)
        (Eventually.of_forall fun m ↦ (continuous_mollifier_exp_scale z (ε m)).aestronglyMeasurable)
        (Eventually.of_forall fun m ↦ Eventually.of_forall fun u hu ↦ ?_)
        ((continuous_const.mul mollifier_contDiff.continuous).intervalIntegrable _ _)
        (Eventually.of_forall fun u _ ↦ ?_)
      · rw [uIoc_of_le (by norm_num)] at hu
        have hre : (-2 * Real.pi * Complex.I * z * ((ε m * u : ℝ) : ℂ)).re =
            2 * Real.pi * z.im * (ε m * u) := by
          simp [Complex.mul_re]
        rw [norm_mul, Complex.norm_exp, hre, Complex.norm_real,
          Real.norm_of_nonneg (mollifier_nonneg u)]
        have hle1 : ε m * u ≤ 1 := by nlinarith [hε_pos m, hu.2]
        have hpi_z : 0 < 2 * Real.pi * z.im := by positivity
        exact mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.2 (by nlinarith [hpi_z])) (mollifier_nonneg u)
      · have h1 : Tendsto (fun m : ℕ ↦
            Complex.exp (-2 * Real.pi * Complex.I * z * ((ε m * u : ℝ) : ℂ))) atTop (𝓝 1) := by
          have harg : Tendsto (fun m : ℕ ↦
              -2 * Real.pi * Complex.I * z * ((ε m * u : ℝ) : ℂ)) atTop (𝓝 0) := by
            have := ((hε_lim.mul_const u).ofReal.const_mul (-2 * Real.pi * Complex.I * z))
            simpa using this
          simpa using harg.cexp
        simpa using h1.mul_const (mollifier u : ℂ)
    have hlim_full := hlim_int.const_mul (-2 * Real.pi * Complex.I)
    rw [hhalf_int] at hlim_full
    have hval : -2 * Real.pi * Complex.I * (1 / 2 : ℂ) = -Real.pi * Complex.I := by ring
    rw [hval] at hlim_full
    refine hlim_full.congr' ?_
    filter_upwards with m
    rw [mollifiedHalfExp_apply, mollifiedHalfExpFun_def, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, mul_one, hsub_int m]
  · have hpos : 0 < γ := lt_of_le_of_ne (not_lt.1 hneg) (Ne.symm h0)
    have hfull_int : (∫ u in (-1 : ℝ)..1, (mollifier u : ℂ)) = 1 := by
      rw [intervalIntegral.integral_of_le (by norm_num)]
      have hset : (∫ u in Ioc (-1 : ℝ) 1, (mollifier u : ℂ)) = ∫ u : ℝ, (mollifier u : ℂ) := by
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu ↦ ?_
        have habs : 1 ≤ |u| := by
          simp only [mem_Ioc, not_and_or, not_lt, not_le] at hu
          rcases hu with h1 | h2
          · exact le_abs.2 (Or.inr (by linarith))
          · exact h2.le.trans (le_abs_self u)
        simp [mollifier_eq_zero_of_one_le habs]
      have h1 := Complex.ofRealCLM.integral_comp_comm
        (mollifier_contDiff.continuous.integrable_of_hasCompactSupport
          (μ := volume) mollifier_hasCompactSupport)
      simpa [hset, integral_mollifier] using h1
    have hsub_int : ∀ᶠ m in atTop,
        (∫ s in (-1 : ℝ)..γ,
          Complex.exp (-2 * Real.pi * Complex.I * z * (s : ℂ)) *
            ((ε m)⁻¹ * mollifier (s / ε m) : ℝ)) =
        ∫ u in (-1 : ℝ)..1,
          Complex.exp (-2 * Real.pi * Complex.I * z * ((ε m * u : ℝ) : ℂ)) * (mollifier u : ℂ) := by
      obtain ⟨N, hN⟩ := exists_nat_gt γ⁻¹
      rw [Filter.eventually_atTop]
      refine ⟨N, fun m hm ↦ ?_⟩
      have hε_lt : ε m < γ := by
        dsimp only [ε]
        rw [div_lt_iff₀ (by positivity)]
        have h1 : γ⁻¹ < (N : ℝ) := hN
        have h2 : (N : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hm.trans (Nat.le_succ m)
        have h3 := (mul_lt_mul_iff_right₀ hpos).2 (h1.trans_le h2)
        rw [mul_inv_cancel₀ hpos.ne'] at h3
        linarith
      have hcomp := intervalIntegral.integral_comp_mul_left
        (fun s : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * z * (s : ℂ)) *
          ((ε m)⁻¹ * mollifier (s / ε m) : ℝ)) (hε_pos m).ne' (a := -1) (b := 1)
      have hmul_one : ε m * 1 = ε m := mul_one _
      have hmul_neg : ε m * (-1) = -ε m := mul_neg_one _
      rw [hmul_one, hmul_neg] at hcomp
      have hleft0 : (∫ s in (-1 : ℝ)..(-ε m),
          Complex.exp (-2 * Real.pi * Complex.I * z * (s : ℂ)) *
            ((ε m)⁻¹ * mollifier (s / ε m) : ℝ)) = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℂ)) fun s hs ↦ ?_,
          intervalIntegral.integral_zero]
        have hε_le1 : ε m ≤ 1 := (div_le_one (by positivity)).2 (by exact_mod_cast Nat.succ_pos m)
        rw [uIcc_of_le (by linarith [hε_pos m])] at hs
        have hdiv : 1 ≤ |s / ε m| := by
          rw [abs_div, abs_of_pos (hε_pos m), le_div_iff₀ (hε_pos m), one_mul]
          exact le_abs.2 (Or.inr (by linarith [hs.2]))
        simp [mollifier_eq_zero_of_one_le hdiv]
      have hright0 : (∫ s in (ε m)..γ,
          Complex.exp (-2 * Real.pi * Complex.I * z * (s : ℂ)) *
            ((ε m)⁻¹ * mollifier (s / ε m) : ℝ)) = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℂ)) fun s hs ↦ ?_,
          intervalIntegral.integral_zero]
        rw [uIcc_of_le hε_lt.le] at hs
        have hdiv : 1 ≤ |s / ε m| := by
          rw [abs_div, abs_of_pos (hε_pos m), le_div_iff₀ (hε_pos m), one_mul]
          exact hs.1.trans (le_abs_self s)
        simp [mollifier_eq_zero_of_one_le hdiv]
      have hadj : (∫ s in (-1 : ℝ)..γ,
          Complex.exp (-2 * Real.pi * Complex.I * z * (s : ℂ)) *
            ((ε m)⁻¹ * mollifier (s / ε m) : ℝ)) =
          ∫ s in (-ε m)..(ε m),
            Complex.exp (-2 * Real.pi * Complex.I * z * (s : ℂ)) *
              ((ε m)⁻¹ * mollifier (s / ε m) : ℝ) := by
        have h1 := intervalIntegral.integral_add_adjacent_intervals
          (a := -1) (b := -ε m) (c := γ) (μ := volume)
          ((continuous_mollifier_exp_mul z (ε m)).intervalIntegrable _ _)
          ((continuous_mollifier_exp_mul z (ε m)).intervalIntegrable _ _)
        have h2 := intervalIntegral.integral_add_adjacent_intervals
          (a := -ε m) (b := ε m) (c := γ) (μ := volume)
          ((continuous_mollifier_exp_mul z (ε m)).intervalIntegrable _ _)
          ((continuous_mollifier_exp_mul z (ε m)).intervalIntegrable _ _)
        rw [← h1, hleft0, zero_add, ← h2, hright0, add_zero]
      have hcomp' : (∫ s in (-ε m)..(ε m),
          Complex.exp (-2 * Real.pi * Complex.I * z * (s : ℂ)) *
            ((ε m)⁻¹ * mollifier (s / ε m) : ℝ)) =
          ε m * ∫ u in (-1 : ℝ)..1,
            Complex.exp (-2 * Real.pi * Complex.I * z * ((ε m * u : ℝ) : ℂ)) *
              ((ε m)⁻¹ * mollifier (ε m * u / ε m) : ℝ) := by
        rw [hcomp, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
          mul_inv_cancel₀ (hε_pos m).ne', Complex.ofReal_one, one_mul]
      rw [hadj, hcomp', ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      simp only [Complex.ofReal_mul, Complex.ofReal_inv, mul_div_cancel_left₀ _ (hε_pos m).ne']
      field_simp [Complex.ofReal_ne_zero.2 (hε_pos m).ne']
    have hlim_int : Tendsto (fun m : ℕ ↦
        ∫ u in (-1 : ℝ)..1,
          Complex.exp (-2 * Real.pi * Complex.I * z * ((ε m * u : ℝ) : ℂ)) * (mollifier u : ℂ))
        atTop (𝓝 (∫ u in (-1 : ℝ)..1, (mollifier u : ℂ))) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (bound := fun u : ℝ ↦ Real.exp (2 * Real.pi * z.im) * mollifier u)
        (Eventually.of_forall fun m ↦ (continuous_mollifier_exp_scale z (ε m)).aestronglyMeasurable)
        (Eventually.of_forall fun m ↦ Eventually.of_forall fun u hu ↦ ?_)
        ((continuous_const.mul mollifier_contDiff.continuous).intervalIntegrable _ _)
        (Eventually.of_forall fun u _ ↦ ?_)
      · rw [uIoc_of_le (by norm_num)] at hu
        have hre : (-2 * Real.pi * Complex.I * z * ((ε m * u : ℝ) : ℂ)).re =
            2 * Real.pi * z.im * (ε m * u) := by
          simp [Complex.mul_re]
        rw [norm_mul, Complex.norm_exp, hre, Complex.norm_real,
          Real.norm_of_nonneg (mollifier_nonneg u)]
        have hε_le1 : ε m ≤ 1 :=
          (div_le_one (by positivity)).2 (by exact_mod_cast Nat.succ_pos m)
        have hle1 : ε m * u ≤ 1 := by nlinarith [hε_pos m, hu.2]
        have hpi_z : 0 < 2 * Real.pi * z.im := by positivity
        exact mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.2 (by nlinarith [hpi_z])) (mollifier_nonneg u)
      · have h1 : Tendsto (fun m : ℕ ↦
            Complex.exp (-2 * Real.pi * Complex.I * z * ((ε m * u : ℝ) : ℂ))) atTop (𝓝 1) := by
          have harg : Tendsto (fun m : ℕ ↦
              -2 * Real.pi * Complex.I * z * ((ε m * u : ℝ) : ℂ)) atTop (𝓝 0) := by
            have := ((hε_lim.mul_const u).ofReal.const_mul (-2 * Real.pi * Complex.I * z))
            simpa using this
          simpa using harg.cexp
        simpa using h1.mul_const (mollifier u : ℂ)
    have hlim_full := hlim_int.const_mul
      (-2 * Real.pi * Complex.I * Complex.exp (2 * Real.pi * Complex.I * (γ : ℂ) * z))
    rw [hfull_int, mul_one] at hlim_full
    refine hlim_full.congr' ?_
    filter_upwards [hsub_int] with m hm
    rw [mollifiedHalfExp_apply, mollifiedHalfExpFun_def, hm]
    rw [mul_right_comm (2 * (Real.pi : ℂ) * Complex.I) (γ : ℂ) z]

private lemma mollifiedHalfExp_poisson_identity {a : ℤ → ℝ} {Γ : Set ℝ} {b : ℝ → ℂ}
    (hft : IsPurePointTemperedFourier a Γ b) {z : ℂ} (hz : 0 < z.im) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (𝓕 mollifierSchwartz) (ε * a 0) / (z - (a 0 : ℂ)) +
      ∑' n : ℕ, ((𝓕 mollifierSchwartz) (ε * a ((n : ℤ) + 1)) / (z - (a ((n : ℤ) + 1) : ℂ)) +
        (𝓕 mollifierSchwartz) (ε * a (-((n : ℤ) + 1))) / (z - (a (-((n : ℤ) + 1)) : ℂ))) =
    ∑' γ : Γ, b γ.1 * (mollifiedHalfExp hz hε hε1) γ.1 := by
  obtain ⟨_, hμ, _, _, _, hspec⟩ := hft
  let H := mollifiedHalfExp hz hε hε1
  obtain ⟨_, heq⟩ := hspec H
  have hdist : (𝓕 ((multisetMeasure a).toTemperedDistribution (hμ := hμ))) H =
      ∑' n : ℤ, (𝓕 H) (a n) := by
    rw [TemperedDistribution.fourier_apply,
      Measure.toTemperedDistribution_apply (μ := multisetMeasure a) (hμ := hμ)]
    change ∫ v : ℝ, (𝓕 H) v ∂(multisetMeasure a) = _
    have hint : Integrable (fun v : ℝ ↦ (𝓕 H) v) (Measure.sum fun n : ℤ ↦ Measure.dirac (a n)) := by
      simpa only [multisetMeasure_def] using (𝓕 H).integrable (μ := multisetMeasure a)
    rw [multisetMeasure_def, integral_sum_measure hint]
    refine tsum_congr fun n ↦ ?_
    rw [integral_dirac]
  have hsum_int : Summable (fun n : ℤ ↦ (𝓕 H) (a n)) := by
    have hint : Integrable (fun v : ℝ ↦ (𝓕 H) v) (Measure.sum fun n : ℤ ↦ Measure.dirac (a n)) := by
      simpa only [multisetMeasure_def] using (𝓕 H).integrable (μ := multisetMeasure a)
    have hnorm := (integrable_sum_measure_iff.1 hint).2
    simp only [integral_dirac] at hnorm
    exact hnorm.of_norm
  rw [← heq, hdist, hsum_int.tsum_eq_add_tsum_ite (0 : ℤ)]
  congr 1
  · exact (fourier_mollifiedHalfExp hz hε hε1 (a 0)).symm
  · have hsub_ne : (∑' k : ℤ, if k = 0 then 0 else (𝓕 H) (a k)) =
        ∑' k : {k : ℤ // k ≠ 0}, (𝓕 H) (a k.1) := by
      rw [← tsum_subtype_eq_of_support_subset (s := {k : ℤ | k ≠ 0})
        (fun k hk ↦ by
          by_contra hnot
          rw [Set.mem_ofPred_eq, not_not] at hnot
          simp [hnot] at hk)]
      exact tsum_congr fun k ↦ ite_eq_right_iff.2 (fun h ↦ False.elim (k.2 h))
    let eZ : ℕ ⊕ ℕ ≃ {k : ℤ // k ≠ 0} :=
      { toFun := fun s ↦ match s with
          | Sum.inl n => ⟨(n : ℤ) + 1, by omega⟩
          | Sum.inr n => ⟨-((n : ℤ) + 1), by omega⟩
        invFun := fun k ↦ if 0 < k.1 then Sum.inl (k.1 - 1).toNat else Sum.inr (-k.1 - 1).toNat
        left_inv := fun s ↦ by
          rcases s with n | n <;> dsimp only <;> simp
        right_inv := fun k ↦ by
          have hk := k.2
          dsimp only
          split_ifs with hpos <;> ext <;> dsimp <;> omega }
    have hsum_pos : Summable (fun n : ℕ ↦ (𝓕 H) (a ((n : ℤ) + 1))) :=
      hsum_int.comp_injective (fun m n h ↦ by omega)
    have hsum_neg : Summable (fun n : ℕ ↦ (𝓕 H) (a (-((n : ℤ) + 1)))) :=
      hsum_int.comp_injective (fun m n h ↦ by omega)
    have hsum_eZ : Summable (fun s : ℕ ⊕ ℕ ↦ (𝓕 H) (a (eZ s).1)) :=
      (Equiv.summable_iff eZ).2 (hsum_int.subtype _)
    have heqZ : (∑' s : ℕ ⊕ ℕ, (𝓕 H) (a (eZ s).1)) = ∑' k : {k : ℤ // k ≠ 0}, (𝓕 H) (a k.1) :=
      Equiv.tsum_eq eZ (fun k ↦ (𝓕 H) (a k.1))
    rw [hsub_ne, ← heqZ,
      Summable.tsum_sum (hsum_eZ.comp_injective Sum.inl_injective)
        (hsum_eZ.comp_injective Sum.inr_injective)]
    change (∑' n : ℕ, _) =
      (∑' i : ℕ, (𝓕 H) (a ((i : ℤ) + 1))) + (∑' i : ℕ, (𝓕 H) (a (-((i : ℤ) + 1))))
    rw [← hsum_pos.tsum_add hsum_neg]
    refine tsum_congr fun n ↦ ?_
    rw [fourier_mollifiedHalfExp hz hε hε1 (a ((n : ℤ) + 1)),
      fourier_mollifiedHalfExp hz hε hε1 (a (-((n : ℤ) + 1)))]

private lemma tendsto_zeroSide_logDeriv {a : ℤ → ℝ}
    (ha : IsAlmostPeriodicMultiset a) (hmono : Monotone a) {z : ℂ} (hz : 0 < z.im) :
    Tendsto (fun m : ℕ ↦
      let ε := 1 / ((m + 1 : ℕ) : ℝ)
      (𝓕 mollifierSchwartz) (ε * a 0) / (z - (a 0 : ℂ)) +
        ∑' n : ℕ, ((𝓕 mollifierSchwartz) (ε * a ((n : ℤ) + 1)) / (z - (a ((n : ℤ) + 1) : ℂ)) +
          (𝓕 mollifierSchwartz) (ε * a (-((n : ℤ) + 1))) / (z - (a (-((n : ℤ) + 1)) : ℂ))))
      atTop
      (𝓝 ((z - (a 0 : ℂ))⁻¹ +
        ∑' n : ℕ, ((z - (a ((n : ℤ) + 1) : ℂ))⁻¹ + (z - (a (-((n : ℤ) + 1)) : ℂ))⁻¹))) := by
  let ε : ℕ → ℝ := fun m ↦ 1 / ((m + 1 : ℕ) : ℝ)
  have hε_pos : ∀ m : ℕ, 0 < ε m := fun m ↦ by positivity
  have hε_lim : Tendsto ε atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hza_ne : ∀ k : ℤ, z - (a k : ℂ) ≠ 0 := fun k h0 ↦ by
    have him := congrArg Complex.im (sub_eq_zero.1 h0)
    simp at him
    linarith
  have h0_lim : Tendsto (fun m : ℕ ↦ (𝓕 mollifierSchwartz) (ε m * a 0) / (z - (a 0 : ℂ)))
      atTop (𝓝 ((z - (a 0 : ℂ))⁻¹)) := by
    have hcont : Tendsto (fun m : ℕ ↦ (𝓕 mollifierSchwartz) (ε m * a 0)) atTop
        (𝓝 ((𝓕 mollifierSchwartz) 0)) := by
      refine (𝓕 mollifierSchwartz).continuous.continuousAt.tendsto.comp ?_
      simpa using hε_lim.mul_const (a 0)
    rw [fourier_mollifierSchwartz_zero] at hcont
    simpa [div_eq_mul_inv] using hcont.div_const (z - (a 0 : ℂ))
  obtain ⟨Cφ, hCφ, hφ_diff⟩ := exists_fourier_mollifierSchwartz_diff_bound ha hmono
  set d : ℝ := multisetDensity a
  have hd : 0 < d := multisetDensity_pos ha
  obtain ⟨M, hM0, hM⟩ := theorem1_bounded_perturbation ha hmono
  let φ : ℤ → ℝ := fun k ↦ a k - (k : ℝ) / d
  let N₁ : ℕ := ⌈2 * d * (‖z‖ + M + 1)⌉₊
  have hsymm_norm := corollary1_symm_summable_norm ha hmono fun k h ↦ hza_ne k (sub_eq_zero.2 h)
  have hinv_summ : Summable (fun n : ℕ ↦
      (Cφ / ((n + 1 : ℕ) : ℝ)) * ‖(z - (a ((n : ℤ) + 1) : ℂ))⁻¹‖) := by
    let C₂ : ℝ := 4 * d * Cφ
    have hp : Summable (fun n : ℕ ↦ C₂ / ((n + 1 : ℕ) : ℝ) ^ 2) := by
      have hbase : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) := by
        have hrpow : Summable (fun n : ℕ ↦ ((n : ℝ) ^ (2 : ℝ))⁻¹) :=
          Real.summable_nat_rpow_inv.2 one_lt_two
        refine hrpow.congr fun n ↦ ?_
        rw [Real.rpow_two, ← one_div]
      simpa only [mul_one_div] using ((summable_nat_add_iff 1).2 hbase).mul_left C₂
    rw [← summable_nat_add_iff N₁] at hp ⊢
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hp
    let m : ℕ := n + N₁
    let k : ℝ := ((m + 1 : ℕ) : ℝ)
    have hkpos : 0 < k := by positivity
    have hk_ge : 2 * d * (‖z‖ + M + 1) ≤ k := by
      have hfl := Nat.le_ceil (2 * d * (‖z‖ + M + 1))
      have hN₁_le : (N₁ : ℝ) ≤ (m : ℝ) := Nat.cast_le.2 (Nat.le_add_left N₁ n)
      have hm_lt : (m : ℝ) ≤ k := by dsimp only [k]; push_cast; linarith
      linarith
    have hkd : ‖z‖ + M ≤ k / (2 * d) := (le_div_iff₀ (by positivity)).2 (by linarith)
    have hk_half : k / (2 * d) + k / (2 * d) = k / d := by field_simp [hd.ne']; ring
    have ha1 : k / (2 * d) ≤ a ((m : ℤ) + 1) - ‖z‖ := by
      have hφ1 := abs_le.1 (hM ((m : ℤ) + 1))
      have h1 : a ((m : ℤ) + 1) = k / d + φ ((m : ℤ) + 1) := by
        dsimp only [φ, k]; push_cast; ring
      linarith
    have hnorm_ge : k / (4 * d) ≤ ‖z - (a ((m : ℤ) + 1) : ℂ)‖ := by
      calc k / (4 * d) ≤ k / (2 * d) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
        _ ≤ a ((m : ℤ) + 1) - ‖z‖ := ha1
        _ ≤ a ((m : ℤ) + 1) - z.re := by linarith [Complex.re_le_norm z]
        _ ≤ |z.re - a ((m : ℤ) + 1)| := by linarith [neg_le_abs (z.re - a ((m : ℤ) + 1))]
        _ = |(z - (a ((m : ℤ) + 1) : ℂ)).re| := by simp
        _ ≤ ‖z - (a ((m : ℤ) + 1) : ℂ)‖ := Complex.abs_re_le_norm _
    have hinv_le : ‖(z - (a ((m : ℤ) + 1) : ℂ))⁻¹‖ ≤ 4 * d / k := by
      rw [norm_inv, ← one_div]
      calc 1 / ‖z - (a ((m : ℤ) + 1) : ℂ)‖
          ≤ 1 / (k / (4 * d)) := one_div_le_one_div_of_le (by positivity) hnorm_ge
        _ = 4 * d / k := by field_simp [hd.ne', hkpos.ne']
    calc (Cφ / k) * ‖(z - (a ((m : ℤ) + 1) : ℂ))⁻¹‖
        ≤ (Cφ / k) * (4 * d / k) := mul_le_mul_of_nonneg_left hinv_le (by positivity)
      _ = C₂ / k ^ 2 := by dsimp only [C₂]; ring
  let bound : ℕ → ℝ := fun n ↦
    ‖(z - (a ((n : ℤ) + 1) : ℂ))⁻¹ + (z - (a (-((n : ℤ) + 1)) : ℂ))⁻¹‖ +
      (Cφ / ((n + 1 : ℕ) : ℝ)) * ‖(z - (a ((n : ℤ) + 1) : ℂ))⁻¹‖
  have hsum_lim : Tendsto (fun m : ℕ ↦
      ∑' n : ℕ, ((𝓕 mollifierSchwartz) (ε m * a ((n : ℤ) + 1)) / (z - (a ((n : ℤ) + 1) : ℂ)) +
        (𝓕 mollifierSchwartz) (ε m * a (-((n : ℤ) + 1))) / (z - (a (-((n : ℤ) + 1)) : ℂ))))
      atTop
      (𝓝 (∑' n : ℕ, ((z - (a ((n : ℤ) + 1) : ℂ))⁻¹ + (z - (a (-((n : ℤ) + 1)) : ℂ))⁻¹))) := by
    refine tendsto_tsum_of_dominated_convergence (hsymm_norm.add hinv_summ) (fun n ↦ ?_) ?_
    · have h1 : Tendsto (fun m : ℕ ↦ (𝓕 mollifierSchwartz) (ε m * a ((n : ℤ) + 1))) atTop
          (𝓝 ((𝓕 mollifierSchwartz) 0)) := by
        refine (𝓕 mollifierSchwartz).continuous.continuousAt.tendsto.comp ?_
        simpa using hε_lim.mul_const (a ((n : ℤ) + 1))
      have h2 : Tendsto (fun m : ℕ ↦ (𝓕 mollifierSchwartz) (ε m * a (-((n : ℤ) + 1)))) atTop
          (𝓝 ((𝓕 mollifierSchwartz) 0)) := by
        refine (𝓕 mollifierSchwartz).continuous.continuousAt.tendsto.comp ?_
        simpa using hε_lim.mul_const (a (-((n : ℤ) + 1)))
      rw [fourier_mollifierSchwartz_zero] at h1 h2
      simpa [div_eq_mul_inv] using (h1.div_const _).add (h2.div_const _)
    · filter_upwards with m n
      have hid : (𝓕 mollifierSchwartz) (ε m * a ((n : ℤ) + 1)) / (z - (a ((n : ℤ) + 1) : ℂ)) +
          (𝓕 mollifierSchwartz) (ε m * a (-((n : ℤ) + 1))) / (z - (a (-((n : ℤ) + 1)) : ℂ)) =
          (𝓕 mollifierSchwartz) (ε m * a (-((n : ℤ) + 1))) *
            ((z - (a ((n : ℤ) + 1) : ℂ))⁻¹ + (z - (a (-((n : ℤ) + 1)) : ℂ))⁻¹) +
          ((𝓕 mollifierSchwartz) (ε m * a ((n : ℤ) + 1)) -
            (𝓕 mollifierSchwartz) (ε m * a (-((n : ℤ) + 1)))) *
            (z - (a ((n : ℤ) + 1) : ℂ))⁻¹ := by
        simp only [div_eq_mul_inv]
        ring
      rw [hid]
      calc _ ≤ ‖(𝓕 mollifierSchwartz) (ε m * a (-((n : ℤ) + 1))) *
                ((z - (a ((n : ℤ) + 1) : ℂ))⁻¹ + (z - (a (-((n : ℤ) + 1)) : ℂ))⁻¹)‖ +
              ‖((𝓕 mollifierSchwartz) (ε m * a ((n : ℤ) + 1)) -
                (𝓕 mollifierSchwartz) (ε m * a (-((n : ℤ) + 1)))) *
                (z - (a ((n : ℤ) + 1) : ℂ))⁻¹‖ := norm_add_le _ _
        _ ≤ 1 * ‖(z - (a ((n : ℤ) + 1) : ℂ))⁻¹ + (z - (a (-((n : ℤ) + 1)) : ℂ))⁻¹‖ +
              (Cφ / ((n + 1 : ℕ) : ℝ)) * ‖(z - (a ((n : ℤ) + 1) : ℂ))⁻¹‖ := by
            rw [norm_mul, norm_mul]
            exact add_le_add
              (mul_le_mul_of_nonneg_right (norm_fourier_mollifierSchwartz_le_one _) (norm_nonneg _))
              (mul_le_mul_of_nonneg_right (hφ_diff (ε m) n (hε_pos m)) (norm_nonneg _))
        _ = bound n := by dsimp only [bound]; rw [one_mul]
  exact h0_lim.add hsum_lim

private lemma tendsto_spectralSide_logDeriv {a : ℤ → ℝ} {Γ : Set ℝ} {b : ℝ → ℂ}
    (hft : IsPurePointTemperedFourier a Γ b) {z : ℂ} (hz : 0 < z.im) :
    Tendsto (fun m : ℕ ↦
      ∑' γ : Γ, b γ.1 *
        (mollifiedHalfExp hz (by positivity : (0 : ℝ) < 1 / ((m + 1 : ℕ) : ℝ))
          (div_le_one (by positivity) |>.2 (by exact_mod_cast Nat.succ_pos m))) γ.1)
      atTop
      (𝓝 (-Real.pi * Complex.I * b 0 -
        2 * Real.pi * Complex.I *
          ∑' γ : {γ : ℝ // γ ∈ Γ ∩ Ioi 0},
            b γ.1 * Complex.exp (2 * Real.pi * Complex.I * (γ.1 : ℂ) * z))) := by
  let ε : ℕ → ℝ := fun m ↦ 1 / ((m + 1 : ℕ) : ℝ)
  have hε_pos : ∀ m : ℕ, 0 < ε m := fun m ↦ by positivity
  have hε_le1 : ∀ m : ℕ, ε m ≤ 1 := fun m ↦
    div_le_one (by positivity) |>.2 (by exact_mod_cast Nat.succ_pos m)
  let bound : Γ → ℝ := fun γ ↦
    if γ.1 ≤ -1 then 0
    else if γ.1 ≤ 0 then 2 * Real.pi * Real.exp (4 * Real.pi * z.im) * ‖b γ.1‖
    else 2 * Real.pi * Real.exp (2 * Real.pi * z.im) *
      (‖b γ.1‖ * Real.exp (-2 * Real.pi * γ.1 * z.im))
  have hbound_summ : Summable bound := by
    let g1 : Γ → ℝ := fun γ ↦ 2 * Real.pi * Real.exp (4 * Real.pi * z.im) * ‖b γ.1‖
    let g2 : Γ → ℝ := fun γ ↦
      2 * Real.pi * Real.exp (2 * Real.pi * z.im) *
        (‖b γ.1‖ * Real.exp (-2 * Real.pi * γ.1 * z.im))
    let s1 : Set Γ := {γ : Γ | γ.1 ∈ Ioc (-1) 0}
    let s2 : Set Γ := {γ : Γ | γ.1 ∈ Ioi 0}
    have hb1 : Summable (s1.indicator g1) := by
      refine (summable_subtype_iff_indicator (f := g1) (s := s1)).1 ?_
      let e : s1 ≃ {γ : ℝ // γ ∈ Γ ∩ Ioc (-1) 0} :=
        { toFun := fun γ ↦ ⟨γ.1.1, ⟨γ.1.2, γ.2⟩⟩
          invFun := fun γ ↦ ⟨⟨γ.1, γ.2.1⟩, γ.2.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      exact (Equiv.summable_iff e).2
        ((summable_norm_b_Ioc_neg_one_zero hft).mul_left
          (2 * Real.pi * Real.exp (4 * Real.pi * z.im)))
    have hb2 : Summable (s2.indicator g2) := by
      refine (summable_subtype_iff_indicator (f := g2) (s := s2)).1 ?_
      let e : s2 ≃ {γ : ℝ // γ ∈ Γ ∩ Ioi 0} :=
        { toFun := fun γ ↦ ⟨γ.1.1, ⟨γ.1.2, γ.2⟩⟩
          invFun := fun γ ↦ ⟨⟨γ.1, γ.2.1⟩, γ.2.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      exact (Equiv.summable_iff e).2
        ((summable_norm_b_mul_exp_Ioi hft hz).mul_left
          (2 * Real.pi * Real.exp (2 * Real.pi * z.im)))
    refine (hb1.add hb2).congr fun γ ↦ ?_
    dsimp only [bound, g1, g2, s1, s2, Set.indicator_apply, Set.mem_ofPred_eq, mem_Ioc, mem_Ioi]
    by_cases h1 : γ.1 ≤ -1
    · have h1not : ¬(-1 < γ.1 ∧ γ.1 ≤ 0) := fun h ↦ by linarith
      have h2not : ¬0 < γ.1 := by linarith
      simp [h1, h1not, h2not]
    · by_cases h0 : γ.1 ≤ 0
      · have h1in : -1 < γ.1 ∧ γ.1 ≤ 0 := ⟨not_le.1 h1, h0⟩
        have h2not : ¬0 < γ.1 := by linarith
        simp [h1, h0, h1in, h2not]
      · have h2in : 0 < γ.1 := not_le.1 h0
        simp [h1, h0, h2in]
  let limTerm : Γ → ℂ := fun γ ↦
    if γ.1 < 0 then 0
    else if γ.1 = 0 then -Real.pi * Complex.I * b 0
    else -2 * Real.pi * Complex.I *
      (b γ.1 * Complex.exp (2 * Real.pi * Complex.I * (γ.1 : ℂ) * z))
  have hlim_tsum : Tendsto (fun m : ℕ ↦
      ∑' γ : Γ, b γ.1 * (mollifiedHalfExp hz (hε_pos m) (hε_le1 m)) γ.1)
      atTop (𝓝 (∑' γ : Γ, limTerm γ)) := by
    refine tendsto_tsum_of_dominated_convergence hbound_summ (fun γ ↦ ?_) ?_
    · have hp := (tendsto_mollifiedHalfExp_pointwise hz γ.1).const_mul (b γ.1)
      have hlim_eq : b γ.1 * (if γ.1 < 0 then 0 else if γ.1 = 0 then -Real.pi * Complex.I
          else -2 * Real.pi * Complex.I *
            Complex.exp (2 * Real.pi * Complex.I * (γ.1 : ℂ) * z)) = limTerm γ := by
        dsimp only [limTerm]
        split_ifs with hneg h0
        · ring
        · rw [h0]; ring
        · ring
      rw [hlim_eq] at hp
      exact hp
    · filter_upwards with m γ
      rw [norm_mul]
      have hb := norm_mollifiedHalfExp_le hz (hε_pos m) (hε_le1 m) γ.1
      have hcomm : -2 * Real.pi * z.im * γ.1 = -2 * Real.pi * γ.1 * z.im := by ring
      rw [hcomm] at hb
      dsimp only [bound]
      split_ifs at hb ⊢
      · have h0 : ‖(mollifiedHalfExp hz (hε_pos m) (hε_le1 m)) γ.1‖ = 0 :=
          le_antisymm hb (norm_nonneg _)
        rw [h0, mul_zero]
      · calc ‖b γ.1‖ * ‖(mollifiedHalfExp hz (hε_pos m) (hε_le1 m)) γ.1‖
            ≤ ‖b γ.1‖ * (2 * Real.pi * Real.exp (4 * Real.pi * z.im)) :=
              mul_le_mul_of_nonneg_left hb (norm_nonneg _)
          _ = 2 * Real.pi * Real.exp (4 * Real.pi * z.im) * ‖b γ.1‖ := by ring
      · calc ‖b γ.1‖ * ‖(mollifiedHalfExp hz (hε_pos m) (hε_le1 m)) γ.1‖
            ≤ ‖b γ.1‖ * (2 * Real.pi * Real.exp (2 * Real.pi * z.im) *
                Real.exp (-2 * Real.pi * γ.1 * z.im)) :=
              mul_le_mul_of_nonneg_left hb (norm_nonneg _)
          _ = 2 * Real.pi * Real.exp (2 * Real.pi * z.im) *
                (‖b γ.1‖ * Real.exp (-2 * Real.pi * γ.1 * z.im)) := by ring
  have hlim_eval : (∑' γ : Γ, limTerm γ) =
      -Real.pi * Complex.I * b 0 -
        2 * Real.pi * Complex.I *
          ∑' γ : {γ : ℝ // γ ∈ Γ ∩ Ioi 0},
            b γ.1 * Complex.exp (2 * Real.pi * Complex.I * (γ.1 : ℂ) * z) := by
    classical
    have hsplit_zero : (∑' γ : Γ, limTerm γ) =
        (if h0 : (0 : ℝ) ∈ Γ then limTerm ⟨0, h0⟩ else 0) +
          ∑' γ : {γ : Γ // γ.1 ≠ 0}, limTerm γ.1 := by
      by_cases h0 : (0 : ℝ) ∈ Γ
      · have hsum_lim : Summable limTerm := by
          refine Summable.of_norm_bounded hbound_summ fun γ ↦ ?_
          dsimp only [limTerm, bound]
          by_cases hneg : γ.1 < 0
          · rw [ite_eq_left_iff.2 (fun h ↦ False.elim (h hneg)), norm_zero]
            split_ifs <;> positivity
          · by_cases h0' : γ.1 = 0
            · have hn1 : ¬ γ.1 ≤ -1 := by linarith
              have hle0 : γ.1 ≤ 0 := by linarith
              rw [ite_eq_right_iff.2 (fun h ↦ False.elim (hneg h)),
                ite_eq_left_iff.2 (fun h ↦ False.elim (h h0')),
                ite_eq_right_iff.2 (fun h ↦ False.elim (hn1 h)),
                ite_eq_left_iff.2 (fun h ↦ False.elim (h hle0))]
              simp only [norm_mul, norm_neg, Complex.norm_real,
                Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
              have hle : Real.pi ≤ 2 * Real.pi * Real.exp (4 * Real.pi * z.im) := by
                have h1 : 1 ≤ Real.exp (4 * Real.pi * z.im) := Real.one_le_exp (by positivity)
                nlinarith [Real.pi_pos]
              rw [h0']
              exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
            · have hpos : 0 < γ.1 := lt_of_le_of_ne (not_lt.1 hneg) (Ne.symm h0')
              have hn1 : ¬ γ.1 ≤ -1 := by linarith
              have hn0 : ¬ γ.1 ≤ 0 := not_le.2 hpos
              rw [ite_eq_right_iff.2 (fun h ↦ False.elim (hneg h)),
                ite_eq_right_iff.2 (fun h ↦ False.elim (h0' h)),
                ite_eq_right_iff.2 (fun h ↦ False.elim (hn1 h)),
                ite_eq_right_iff.2 (fun h ↦ False.elim (hn0 h)),
                norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
                Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, norm_b_mul_cexp_eq]
              have h1 : 1 ≤ Real.exp (2 * Real.pi * z.im) := Real.one_le_exp (by positivity)
              have hA : 0 ≤ 2 * Real.pi * (‖b γ.1‖ * Real.exp (-2 * Real.pi * γ.1 * z.im)) := by
                positivity
              nlinarith [hA]
        simp only [h0, ↓reduceDIte]
        rw [hsum_lim.tsum_eq_add_tsum_ite ⟨0, h0⟩]
        congr 1
        have hsub_ne : (∑' n : Γ, if n = ⟨0, h0⟩ then 0 else limTerm n) =
            ∑' γ : {γ : Γ // γ ≠ ⟨0, h0⟩}, limTerm γ.1 := by
          rw [← tsum_subtype_eq_of_support_subset (s := {γ : Γ | γ ≠ ⟨0, h0⟩})
            (fun γ hmem ↦ by
              by_contra hnot
              rw [Set.mem_ofPred_eq, not_not] at hnot
              simp [hnot] at hmem)]
          refine tsum_congr fun γ ↦ ?_
          exact ite_eq_right_iff.2 (fun h ↦ False.elim (γ.2 h))
        rw [hsub_ne]
        let e1 : {γ : Γ // γ.1 ≠ 0} ≃ {γ : Γ // γ ≠ ⟨0, h0⟩} :=
          { toFun := fun γ ↦ ⟨γ.1, fun h ↦ γ.2 (congrArg Subtype.val h)⟩
            invFun := fun γ ↦ ⟨γ.1, fun h ↦ γ.2 (Subtype.ext h)⟩
            left_inv := fun _ ↦ Subtype.ext rfl
            right_inv := fun _ ↦ Subtype.ext rfl }
        exact (Equiv.tsum_eq e1 (fun γ ↦ limTerm γ.1)).symm
      · simp only [h0, ↓reduceDIte, zero_add]
        let e2 : {γ : Γ // γ.1 ≠ 0} ≃ Γ :=
          { toFun := fun γ ↦ γ.1
            invFun := fun γ : Γ ↦ ⟨γ, fun (h : γ.1 = 0) ↦ h0 (h ▸ γ.2)⟩
            left_inv := fun _ ↦ Subtype.ext rfl
            right_inv := fun _ ↦ rfl }
        exact (Equiv.tsum_eq e2 (fun γ : Γ ↦ limTerm γ)).symm
    have h0_term : (if h0 : (0 : ℝ) ∈ Γ then limTerm ⟨0, h0⟩ else 0) =
        -Real.pi * Complex.I * b 0 := by
      by_cases h0 : (0 : ℝ) ∈ Γ
      · simp only [h0, ↓reduceDIte, limTerm, lt_irrefl, ↓reduceIte]
      · obtain ⟨_, _, _, hsupp, _, _⟩ := hft
        have hb0 : b 0 = 0 := by
          by_contra hne
          exact h0 (hsupp hne)
        simp only [h0, ↓reduceDIte, hb0, mul_zero]
    let equivPos : {γ : {γ : Γ // γ.1 ≠ 0} // 0 < γ.1.1} ≃ {γ : ℝ // γ ∈ Γ ∩ Ioi 0} :=
      { toFun := fun γ ↦ ⟨γ.1.1.1, (mem_inter_iff _ _ _).2 ⟨γ.1.1.2, γ.2⟩⟩
        invFun := fun γ ↦
          ⟨⟨⟨γ.1, ((mem_inter_iff _ _ _).1 γ.2).1⟩, ((mem_inter_iff _ _ _).1 γ.2).2.ne'⟩,
            ((mem_inter_iff _ _ _).1 γ.2).2⟩
        left_inv := fun _ ↦ Subtype.ext (Subtype.ext (Subtype.ext rfl))
        right_inv := fun _ ↦ Subtype.ext rfl }
    have hpos_term : (∑' γ : {γ : Γ // γ.1 ≠ 0}, limTerm γ.1) =
        -2 * Real.pi * Complex.I *
          ∑' γ : {γ : ℝ // γ ∈ Γ ∩ Ioi 0},
            b γ.1 * Complex.exp (2 * Real.pi * Complex.I * (γ.1 : ℂ) * z) := by
      have hsupp : ∀ γ : {γ : Γ // γ.1 ≠ 0}, γ ∉ {γ : {γ : Γ // γ.1 ≠ 0} | 0 < γ.1.1} →
          limTerm γ.1 = 0 := by
        intro γ hnot
        have hlt : γ.1.1 < 0 := lt_of_le_of_ne (not_lt.1 hnot) γ.2
        simp [limTerm, hlt]
      rw [← tsum_subtype_eq_of_support_subset (s := {γ : {γ : Γ // γ.1 ≠ 0} | 0 < γ.1.1})
            (fun γ hmem ↦ by by_contra hnot; exact hmem (hsupp γ hnot))]
      change (∑' γ : {γ : {γ : Γ // γ.1 ≠ 0} // 0 < γ.1.1}, limTerm γ.1.1) = _
      have hcongr_pos : (∑' γ : {γ : {γ : Γ // γ.1 ≠ 0} // 0 < γ.1.1}, limTerm γ.1.1) =
          ∑' γ : {γ : {γ : Γ // γ.1 ≠ 0} // 0 < γ.1.1},
            (-2 * Real.pi * Complex.I) *
              (b (equivPos γ).1 *
                Complex.exp (2 * Real.pi * Complex.I * ((equivPos γ).1 : ℂ) * z)) := by
        refine tsum_congr fun γ ↦ ?_
        have hnot_neg : ¬ γ.1.1.1 < 0 := not_lt.2 γ.2.le
        have hne0 : γ.1.1.1 ≠ 0 := γ.2.ne'
        dsimp only [limTerm]
        rw [ite_eq_right_iff.2 (fun h ↦ False.elim (hnot_neg h)),
          ite_eq_right_iff.2 (fun h ↦ False.elim (hne0 h))]
        rfl
      rw [hcongr_pos,
        equivPos.tsum_eq (fun γ ↦ (-2 * Real.pi * Complex.I) *
          (b γ.1 * Complex.exp (2 * Real.pi * Complex.I * (γ.1 : ℂ) * z))),
        ← tsum_mul_left]
    rw [hsplit_zero, h0_term, hpos_term, sub_eq_add_neg]
    ring
  rwa [hlim_eval] at hlim_tsum

public section

/-- **Proposition 4 (`main.tex:367-377`, Eq. (10), upper half-plane logarithmic derivative):** for
`0 < z.im`, `deriv (canonicalProduct a) z / canonicalProduct a z` equals
`-π i b_0 - 2π i ∑_{γ ∈ Γ ∩ (0, ∞)} b_γ e^{2π i γ z}`. -/
theorem prop4_logDeriv_upper {a : ℤ → ℝ} {Γ : Set ℝ} {b : ℝ → ℂ}
    (hmono : Monotone a) (hzero : ∀ n : ℤ, a n ≠ 0)
    (hft : IsPurePointTemperedFourier a Γ b) {z : ℂ} (hz : 0 < z.im) :
    deriv (canonicalProduct a) z / canonicalProduct a z =
      -Real.pi * Complex.I * b 0 -
        2 * Real.pi * Complex.I *
          ∑' γ : {γ : ℝ // γ ∈ Γ ∩ Set.Ioi 0},
            b γ.1 * Complex.exp (2 * Real.pi * Complex.I * (γ.1 : ℂ) * z) := by
  have ha : IsAlmostPeriodicMultiset a := favorov2019_lemma1 hft
  have hza : ∀ n : ℤ, z ≠ (a n : ℂ) := fun n h ↦ by
    have him := congrArg Complex.im h
    simp at him
    linarith
  rw [canonicalProduct_logDeriv ha hmono hzero hza]
  have hlim1 := tendsto_zeroSide_logDeriv ha hmono hz
  have hlim2 := tendsto_spectralSide_logDeriv hft hz
  have heq_seq : ∀ m : ℕ,
      (let ε := 1 / ((m + 1 : ℕ) : ℝ)
      (𝓕 mollifierSchwartz) (ε * a 0) / (z - (a 0 : ℂ)) +
        ∑' n : ℕ, ((𝓕 mollifierSchwartz) (ε * a ((n : ℤ) + 1)) / (z - (a ((n : ℤ) + 1) : ℂ)) +
          (𝓕 mollifierSchwartz) (ε * a (-((n : ℤ) + 1))) / (z - (a (-((n : ℤ) + 1)) : ℂ)))) =
      ∑' γ : Γ, b γ.1 *
        (mollifiedHalfExp hz (by positivity : (0 : ℝ) < 1 / ((m + 1 : ℕ) : ℝ))
          (div_le_one (by positivity) |>.2 (by exact_mod_cast Nat.succ_pos m))) γ.1 :=
    fun m ↦ mollifiedHalfExp_poisson_identity hft hz _ _
  exact tendsto_nhds_unique hlim1 (hlim2.congr fun m ↦ (heq_seq m).symm)

private lemma b_zero_pos_re_of_monotone {a : ℤ → ℝ} {Γ : Set ℝ} {b : ℝ → ℂ}
    (hmono : Monotone a) (hzero : ∀ n : ℤ, a n ≠ 0)
    (hft : IsPurePointTemperedFourier a Γ b) : 0 < (b 0).re := by
  have ha : IsAlmostPeriodicMultiset a := favorov2019_lemma1 hft
  set d : ℝ := multisetDensity a
  have hd : 0 < d := multisetDensity_pos ha
  obtain ⟨M, hM0, hM⟩ := theorem1_bounded_perturbation ha hmono
  have hsum0 := summable_norm_b_Ioo_zero_one hft
  have htail : Tendsto (fun s : Finset {γ : ℝ // γ ∈ Γ ∩ Ioo 0 1} ↦
      ∑' γ : ↥(s : Set {γ : ℝ // γ ∈ Γ ∩ Ioo 0 1})ᶜ, ‖b γ.1‖) atTop (𝓝 0) := by
    have hsub : Tendsto (fun s : Finset {γ : ℝ // γ ∈ Γ ∩ Ioo 0 1} ↦
        (∑' γ : {γ : ℝ // γ ∈ Γ ∩ Ioo 0 1}, ‖b γ.1‖) - ∑ γ ∈ s, ‖b γ.1‖) atTop (𝓝 0) := by
      simpa [sub_self] using
        (tendsto_const_nhds (x := ∑' γ : {γ : ℝ // γ ∈ Γ ∩ Ioo 0 1}, ‖b γ.1‖)).sub
          hsum0.hasSum
    exact hsub.congr fun s ↦ (eq_sub_of_add_eq' (hsum0.sum_add_tsum_compl (s := s))).symm
  have hη : (0 : ℝ) < d / (80 * Real.pi) := by positivity
  have hev_tail : ∀ᶠ s : Finset {γ : ℝ // γ ∈ Γ ∩ Ioo 0 1} in atTop,
      (∑' γ : ↥(s : Set {γ : ℝ // γ ∈ Γ ∩ Ioo 0 1})ᶜ, ‖b γ.1‖) < d / (80 * Real.pi) :=
    htail.eventually (eventually_lt_nhds hη)
  obtain ⟨s, hs⟩ := hev_tail.exists
  obtain ⟨B₁, hB₁0, hB₁⟩ := tsum_norm_b_mul_exp_Ici_le_of_ge hft one_pos
  have hev_y0 : ∀ᶠ y : ℝ in atTop, max (M + 1 / d + 1) (max (2 / d) 1) ≤ y :=
    eventually_ge_atTop _
  have hev_Ici : ∀ᶠ y : ℝ in atTop,
      2 * Real.pi * (B₁ * Real.exp (-2 * Real.pi * (y - 1))) < d / 40 := by
    have ht : Tendsto (fun y : ℝ ↦ 2 * Real.pi * (B₁ * Real.exp (-2 * Real.pi * (y - 1))))
        atTop (𝓝 0) := by
      have harg : Tendsto (fun y : ℝ ↦ -2 * Real.pi * (y - 1)) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (by linarith [Real.pi_pos])
          (tendsto_id.atTop_add (tendsto_const_nhds (x := (-1 : ℝ))))
      simpa [mul_assoc] using (tendsto_const_nhds (x := 2 * Real.pi * B₁)).mul
        (Real.tendsto_exp_atBot.comp harg)
    exact ht.eventually (eventually_lt_nhds (by positivity))
  have hev_Ioo : ∀ᶠ y : ℝ in atTop,
      2 * Real.pi * (∑ γ ∈ s, ‖b γ.1‖ * Real.exp (-2 * Real.pi * γ.1 * y)) < d / 40 := by
    rcases s.eq_empty_or_nonempty with rfl | hs_ne
    · simp only [Finset.sum_empty, mul_zero]
      exact Eventually.of_forall fun _ ↦ by positivity
    · let δ : ℝ := s.inf' hs_ne fun γ ↦ γ.1
      have hδ : 0 < δ := (Finset.lt_inf'_iff hs_ne).2 fun γ _ ↦ γ.2.2.1
      have hδ_le : ∀ γ ∈ s, δ ≤ γ.1 := fun γ hγ ↦ Finset.inf'_le (fun γ ↦ γ.1) hγ
      let S_s : ℝ := ∑ γ ∈ s, ‖b γ.1‖
      have ht : Tendsto (fun y : ℝ ↦ 2 * Real.pi * (S_s * Real.exp (-2 * Real.pi * δ * y)))
          atTop (𝓝 0) := by
        have harg : Tendsto (fun y : ℝ ↦ -2 * Real.pi * δ * y) atTop atBot :=
          Tendsto.const_mul_atTop_of_neg (by nlinarith [Real.pi_pos]) tendsto_id
        simpa [mul_assoc] using (tendsto_const_nhds (x := 2 * Real.pi * S_s)).mul
          (Real.tendsto_exp_atBot.comp harg)
      filter_upwards [ht.eventually (eventually_lt_nhds (by positivity : (0 : ℝ) < d / 40)),
        eventually_ge_atTop (0 : ℝ)] with y hy_lt hy0
      have hsum_le : (∑ γ ∈ s, ‖b γ.1‖ * Real.exp (-2 * Real.pi * γ.1 * y)) ≤
          S_s * Real.exp (-2 * Real.pi * δ * y) := by
        calc (∑ γ ∈ s, ‖b γ.1‖ * Real.exp (-2 * Real.pi * γ.1 * y))
            ≤ ∑ γ ∈ s, ‖b γ.1‖ * Real.exp (-2 * Real.pi * δ * y) := by
              refine Finset.sum_le_sum fun γ hγ ↦ mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
              exact Real.exp_le_exp.2
                (by nlinarith [Real.pi_pos, mul_le_mul_of_nonneg_right (hδ_le γ hγ) hy0])
          _ = S_s * Real.exp (-2 * Real.pi * δ * y) := (Finset.sum_mul _ _ _).symm
      exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_lt hy_lt
  obtain ⟨y, ⟨hy0, hy_Ici⟩, hy_Ioo⟩ := ((hev_y0.and hev_Ici).and hev_Ioo).exists
  have hyM : M + 1 / d + 1 ≤ y := (le_max_left _ _).trans hy0
  have hyd : 2 / d ≤ y := ((le_max_left _ _).trans (le_max_right _ _)).trans hy0
  have hy1 : 1 ≤ y := ((le_max_right _ _).trans (le_max_right _ _)).trans hy0
  have hypos : 0 < y := zero_lt_one.trans_le hy1
  let z : ℂ := (y : ℂ) * Complex.I
  have hz : 0 < z.im := by simp [z, hypos]
  have hza : ∀ n : ℤ, z ≠ (a n : ℂ) := fun n h ↦ by
    have him := congrArg Complex.im h
    simp [z] at him
    linarith
  have him_inv : ∀ c : ℝ, ((z - (c : ℂ))⁻¹).im = -(y / (c ^ 2 + y ^ 2)) := fun c ↦ by
    rw [Complex.inv_im]
    simp [z, Complex.normSq_apply]
    ring
  let S_terms : ℕ → ℂ := fun n ↦
    (z - (a ((n : ℤ) + 1) : ℂ))⁻¹ + (z - (a (-((n : ℤ) + 1)) : ℂ))⁻¹
  have hsum_c : Summable S_terms := corollary1_symm_summable ha hmono hza
  have hsum_im : Summable (fun n : ℕ ↦ -(S_terms n).im) := (Complex.imCLM.summable hsum_c).neg
  have him_tsum : -((∑' n : ℕ, S_terms n).im) = ∑' n : ℕ, -(S_terms n).im := by
    have h1 := (Complex.imCLM.hasSum hsum_c.hasSum).tsum_eq
    change (∑' n : ℕ, (S_terms n).im) = (∑' n : ℕ, S_terms n).im at h1
    rw [← h1]
    exact tsum_neg.symm
  have hterm_nonneg : ∀ n : ℕ, 0 ≤ -(S_terms n).im := fun n ↦ by
    dsimp only [S_terms]
    rw [Complex.add_im, him_inv, him_inv]
    linarith [show (0 : ℝ) ≤ y / (a ((n : ℤ) + 1) ^ 2 + y ^ 2) by positivity,
      show (0 : ℝ) ≤ y / (a (-((n : ℤ) + 1)) ^ 2 + y ^ 2) by positivity]
  let K : ℕ := ⌊d * y⌋₊
  have hK_ge : (d / 2) * y ≤ (K : ℝ) := by
    have hdy2 : 2 ≤ d * y := by linarith [(div_le_iff₀ hd).1 hyd]
    have h1 : d * y - 1 < (K : ℝ) := by linarith [Nat.lt_floor_add_one (d * y)]
    nlinarith
  have hK_sum : d / 10 ≤ ∑ n ∈ Finset.range K, y / (a ((n : ℤ) + 1) ^ 2 + y ^ 2) := by
    have hterm_ge : ∀ n ∈ Finset.range K, 1 / (5 * y) ≤ y / (a ((n : ℤ) + 1) ^ 2 + y ^ 2) := by
      intro n hn
      have hnK : (n : ℝ) < (K : ℝ) := by exact_mod_cast Finset.mem_range.1 hn
      have hK_le : (K : ℝ) ≤ d * y := Nat.floor_le (by positivity)
      have ha_abs : |a ((n : ℤ) + 1)| ≤ 2 * y := by
        have hbd : |a ((n : ℤ) + 1) - ((n : ℤ) + 1 : ℝ) / d| ≤ M := by
          simpa [d] using hM ((n : ℤ) + 1)
        have htri : |a ((n : ℤ) + 1)| ≤ |((n : ℤ) + 1 : ℝ) / d| + M := by
          have := abs_sub_abs_le_abs_sub (a ((n : ℤ) + 1)) (((n : ℤ) + 1 : ℝ) / d)
          linarith [abs_le.1 hbd]
        have hpos_idx : (0 : ℝ) ≤ ((n : ℤ) + 1 : ℝ) / d := by positivity
        rw [abs_of_nonneg hpos_idx] at htri
        have hdiv_le : ((n : ℤ) + 1 : ℝ) / d ≤ y + 1 / d := by
          rw [div_le_iff₀ hd]
          push_cast
          nlinarith [mul_div_cancel₀ (1 : ℝ) hd.ne']
        linarith
      have hsq : a ((n : ℤ) + 1) ^ 2 ≤ 4 * y ^ 2 := by
        nlinarith [sq_abs (a ((n : ℤ) + 1)), abs_nonneg (a ((n : ℤ) + 1))]
      have hden_le : a ((n : ℤ) + 1) ^ 2 + y ^ 2 ≤ 5 * y ^ 2 := by linarith
      calc 1 / (5 * y) = y / (5 * y ^ 2) := by field_simp [hypos.ne']
        _ ≤ y / (a ((n : ℤ) + 1) ^ 2 + y ^ 2) :=
          div_le_div_of_nonneg_left hypos.le (by positivity) hden_le
    calc d / 10 = (d / 2 * y) * (1 / (5 * y)) := by field_simp [hypos.ne']; ring
      _ ≤ (K : ℝ) * (1 / (5 * y)) := mul_le_mul_of_nonneg_right hK_ge (by positivity)
      _ = ∑ _ ∈ Finset.range K, 1 / (5 * y) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ n ∈ Finset.range K, y / (a ((n : ℤ) + 1) ^ 2 + y ^ 2) := Finset.sum_le_sum hterm_ge
  have him_lower : d / 10 ≤ -(deriv (canonicalProduct a) z / canonicalProduct a z).im := by
    rw [canonicalProduct_logDeriv ha hmono hzero hza]
    change d / 10 ≤ -(((z - (a 0 : ℂ))⁻¹ + ∑' n : ℕ, S_terms n).im)
    rw [Complex.add_im, neg_add, him_inv, him_tsum]
    have ha0_nonneg : 0 ≤ -(-(y / (a 0 ^ 2 + y ^ 2))) := by simp only [neg_neg]; positivity
    have hK_tsum : (∑ n ∈ Finset.range K, y / (a ((n : ℤ) + 1) ^ 2 + y ^ 2)) ≤
        ∑' n : ℕ, -(S_terms n).im := by
      have hpt : ∀ n : ℕ, y / (a ((n : ℤ) + 1) ^ 2 + y ^ 2) ≤ -(S_terms n).im := fun n ↦ by
        dsimp only [S_terms]
        rw [Complex.add_im, him_inv, him_inv]
        have hnonneg : 0 ≤ y / (a (-((n : ℤ) + 1)) ^ 2 + y ^ 2) := by positivity
        linarith
      exact (Finset.sum_le_sum fun n _ ↦ hpt n).trans
        (hsum_im.sum_le_tsum (Finset.range K) fun n _ ↦ hterm_nonneg n)
    linarith
  have hsum_up := prop4_summable_upper (hft := hft) hz
  have hnorm_up : Summable (fun γ : {γ : ℝ // γ ∈ Γ ∩ Ioi 0} ↦
      ‖b γ.1‖ * Real.exp (-2 * Real.pi * γ.1 * y)) :=
    summable_norm_b_mul_exp_Ioi hft hypos
  have hIoo_exp_le : (∑' γ : {γ : ℝ // γ ∈ Γ ∩ Ioo 0 1},
      ‖b γ.1‖ * Real.exp (-2 * Real.pi * γ.1 * y)) ≤
      (∑ γ ∈ s, ‖b γ.1‖ * Real.exp (-2 * Real.pi * γ.1 * y)) + d / (80 * Real.pi) := by
    have hsum_y : Summable (fun γ : {γ : ℝ // γ ∈ Γ ∩ Ioo 0 1} ↦
        ‖b γ.1‖ * Real.exp (-2 * Real.pi * γ.1 * y)) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun γ ↦ ?_) hsum0
      have hle : Real.exp (-2 * Real.pi * γ.1 * y) ≤ 1 :=
        Real.exp_le_one_iff.2
          (by nlinarith [Real.pi_pos, mul_nonneg γ.2.2.1.le hypos.le])
      exact mul_le_mul_of_nonneg_left hle (norm_nonneg _) |>.trans_eq (mul_one _)
    rw [← hsum_y.sum_add_tsum_compl (s := s)]
    refine add_le_add le_rfl ?_
    have hcompl_y : (∑' γ : ↥(s : Set {γ : ℝ // γ ∈ Γ ∩ Ioo 0 1})ᶜ,
        ‖b γ.1.1‖ * Real.exp (-2 * Real.pi * γ.1.1 * y)) ≤
        ∑' γ : ↥(s : Set {γ : ℝ // γ ∈ Γ ∩ Ioo 0 1})ᶜ, ‖b γ.1.1‖ := by
      refine (hsum_y.subtype _).tsum_mono (hsum0.subtype _) fun γ ↦ ?_
      have hle : Real.exp (-2 * Real.pi * γ.1.1 * y) ≤ 1 :=
        Real.exp_le_one_iff.2
          (by nlinarith [Real.pi_pos, mul_nonneg γ.1.2.2.1.le hypos.le])
      exact (mul_le_mul_of_nonneg_left hle (norm_nonneg _)).trans_eq (mul_one _)
    exact hcompl_y.trans hs.le
  have hIci_exp_le : (∑' γ : {γ : ℝ // γ ∈ Γ ∩ Ici (1 : ℝ)},
      ‖b γ.1‖ * Real.exp (-2 * Real.pi * γ.1 * y)) ≤
      B₁ * Real.exp (-2 * Real.pi * (y - 1)) := by
    have hsum_y1 : Summable (fun γ : {γ : ℝ // γ ∈ Γ ∩ Ici (1 : ℝ)} ↦
        ‖b γ.1‖ * Real.exp (-2 * Real.pi * γ.1 * 1)) := by
      have h := summable_b_mul_exp_Ici hft one_pos 1 le_rfl
      rwa [Nat.cast_one] at h
    have hsum_yy : Summable (fun γ : {γ : ℝ // γ ∈ Γ ∩ Ici (1 : ℝ)} ↦
        ‖b γ.1‖ * Real.exp (-2 * Real.pi * γ.1 * y)) := by
      have h := summable_b_mul_exp_Ici hft hypos 1 le_rfl
      rwa [Nat.cast_one] at h
    have hmono_y : (∑' γ : {γ : ℝ // γ ∈ Γ ∩ Ici (1 : ℝ)},
        ‖b γ.1‖ * Real.exp (-2 * Real.pi * γ.1 * y)) ≤
        ∑' γ : {γ : ℝ // γ ∈ Γ ∩ Ici (1 : ℝ)},
          (‖b γ.1‖ * Real.exp (-2 * Real.pi * γ.1 * 1)) * Real.exp (-2 * Real.pi * (y - 1)) := by
      refine hsum_yy.tsum_mono (hsum_y1.mul_right _) fun γ ↦ ?_
      have hexp_split : Real.exp (-2 * Real.pi * γ.1 * y) =
          Real.exp (-2 * Real.pi * γ.1 * 1) * Real.exp (-2 * Real.pi * γ.1 * (y - 1)) := by
        rw [← Real.exp_add]
        congr 1; ring
      dsimp only
      rw [hexp_split, ← mul_assoc]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
      have hγ1 : 1 ≤ γ.1 := γ.2.2
      have hy_sub : 0 ≤ y - 1 := sub_nonneg.2 hy1
      nlinarith [Real.pi_pos, le_mul_of_one_le_left hy_sub hγ1]
    rw [tsum_mul_right] at hmono_y
    exact hmono_y.trans (mul_le_mul_of_nonneg_right (hB₁ 1 le_rfl) (Real.exp_nonneg _))
  have hsplit_norm : (∑' γ : {γ : ℝ // γ ∈ Γ ∩ Ioi 0},
      ‖b γ.1‖ * Real.exp (-2 * Real.pi * γ.1 * y)) =
      (∑' γ : {γ : ℝ // γ ∈ Γ ∩ Ioo 0 1}, ‖b γ.1‖ * Real.exp (-2 * Real.pi * γ.1 * y)) +
        ∑' γ : {γ : ℝ // γ ∈ Γ ∩ Ici (1 : ℝ)}, ‖b γ.1‖ * Real.exp (-2 * Real.pi * γ.1 * y) := by
    have hsum_Ioo : Summable (fun γ : {γ : ℝ // γ ∈ Γ ∩ Ioo 0 1} ↦
        ‖b γ.1‖ * Real.exp (-2 * Real.pi * γ.1 * y)) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun γ ↦ ?_) hsum0
      have hle : Real.exp (-2 * Real.pi * γ.1 * y) ≤ 1 :=
        Real.exp_le_one_iff.2
          (by nlinarith [Real.pi_pos, mul_nonneg γ.2.2.1.le hypos.le])
      exact (mul_le_mul_of_nonneg_left hle (norm_nonneg _)).trans_eq (mul_one _)
    have hsum_Ici : Summable (fun γ : {γ : ℝ // γ ∈ Γ ∩ Ici (1 : ℝ)} ↦
        ‖b γ.1‖ * Real.exp (-2 * Real.pi * γ.1 * y)) := by
      have h := summable_b_mul_exp_Ici hft hypos 1 le_rfl
      rwa [Nat.cast_one] at h
    let eSplit : {γ : ℝ // γ ∈ Γ ∩ Ioi 0} ≃
        {γ : ℝ // γ ∈ Γ ∩ Ioo 0 1} ⊕ {γ : ℝ // γ ∈ Γ ∩ Ici (1 : ℝ)} :=
      { toFun := fun γ ↦ if h1 : γ.1 < 1 then Sum.inl ⟨γ.1, γ.2.1, γ.2.2, h1⟩
          else Sum.inr ⟨γ.1, γ.2.1, not_lt.1 h1⟩
        invFun := Sum.elim (fun γ ↦ ⟨γ.1, ⟨γ.2.1, γ.2.2.1⟩⟩)
          (fun γ ↦ ⟨γ.1, ⟨γ.2.1, zero_lt_one.trans_le γ.2.2⟩⟩)
        left_inv := fun γ ↦ by dsimp only; split_ifs <;> rfl
        right_inv := fun s ↦ by
          rcases s with γ | γ
          · simp [γ.2.2.2]
          · simp [not_lt.2 γ.2.2] }
    have heq : (∑' s : {γ : ℝ // γ ∈ Γ ∩ Ioo 0 1} ⊕ {γ : ℝ // γ ∈ Γ ∩ Ici (1 : ℝ)},
        ‖b (eSplit.symm s).1‖ * Real.exp (-2 * Real.pi * (eSplit.symm s).1 * y)) =
        ∑' γ : {γ : ℝ // γ ∈ Γ ∩ Ioi 0}, ‖b γ.1‖ * Real.exp (-2 * Real.pi * γ.1 * y) :=
      eSplit.symm.tsum_eq
        (fun γ : {γ : ℝ // γ ∈ Γ ∩ Ioi 0} ↦ ‖b γ.1‖ * Real.exp (-2 * Real.pi * γ.1 * y))
    exact heq.symm.trans (Summable.tsum_sum hsum_Ioo hsum_Ici)
  have him_upper : -(deriv (canonicalProduct a) z / canonicalProduct a z).im <
      Real.pi * (b 0).re + 3 * (d / 40) := by
    rw [prop4_logDeriv_upper hmono hzero hft hz, Complex.sub_im, neg_sub]
    have hb0_im : (-Real.pi * Complex.I * b 0).im = -Real.pi * (b 0).re := by
      conv_lhs => rw [b_zero_ofReal hft]
      simp
    have hrem_le : (2 * Real.pi * Complex.I * ∑' γ : {γ : ℝ // γ ∈ Γ ∩ Set.Ioi 0},
        b γ.1 * Complex.exp (2 * Real.pi * Complex.I * (γ.1 : ℂ) * z)).im < 3 * (d / 40) := by
      have h1 : (2 * Real.pi * Complex.I * ∑' γ : {γ : ℝ // γ ∈ Γ ∩ Set.Ioi 0},
          b γ.1 * Complex.exp (2 * Real.pi * Complex.I * (γ.1 : ℂ) * z)).im ≤
          ‖2 * Real.pi * Complex.I * ∑' γ : {γ : ℝ // γ ∈ Γ ∩ Set.Ioi 0},
            b γ.1 * Complex.exp (2 * Real.pi * Complex.I * (γ.1 : ℂ) * z)‖ :=
        (le_abs_self _).trans (Complex.abs_im_le_norm _)
      have h2 : ‖2 * Real.pi * Complex.I * ∑' γ : {γ : ℝ // γ ∈ Γ ∩ Set.Ioi 0},
          b γ.1 * Complex.exp (2 * Real.pi * Complex.I * (γ.1 : ℂ) * z)‖ ≤
          2 * Real.pi * ∑' γ : {γ : ℝ // γ ∈ Γ ∩ Set.Ioi 0},
            ‖b γ.1‖ * Real.exp (-2 * Real.pi * γ.1 * y) := by
        have h2norm : ‖(2 : ℂ) * Real.pi * Complex.I‖ = 2 * Real.pi := by
          rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
            Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
        rw [norm_mul, h2norm]
        refine mul_le_mul_of_nonneg_left ((norm_tsum_le_tsum_norm hsum_up.norm).trans ?_)
          (by positivity)
        refine hsum_up.norm.tsum_mono hnorm_up fun γ ↦ ?_
        have hnorm_eq := norm_b_mul_cexp_eq (b := b) γ.1 z
        simp only [z, Complex.mul_I_im, Complex.ofReal_re] at hnorm_eq
        exact hnorm_eq.le
      have h3 : 2 * Real.pi * ∑' γ : {γ : ℝ // γ ∈ Γ ∩ Set.Ioi 0},
          ‖b γ.1‖ * Real.exp (-2 * Real.pi * γ.1 * y) < 3 * (d / 40) := by
        rw [hsplit_norm, mul_add]
        have h_Ioo_pi : 2 * Real.pi * ∑' γ : {γ : ℝ // γ ∈ Γ ∩ Ioo 0 1},
            ‖b γ.1‖ * Real.exp (-2 * Real.pi * γ.1 * y) < d / 40 + d / 40 := by
          have := mul_le_mul_of_nonneg_left hIoo_exp_le (by positivity : 0 ≤ 2 * Real.pi)
          rw [mul_add, show 2 * Real.pi * (d / (80 * Real.pi)) = d / 40 by
            field_simp [Real.pi_pos.ne']; ring] at this
          linarith
        have h_Ici_pi : 2 * Real.pi * ∑' γ : {γ : ℝ // γ ∈ Γ ∩ Ici (1 : ℝ)},
            ‖b γ.1‖ * Real.exp (-2 * Real.pi * γ.1 * y) < d / 40 :=
          (mul_le_mul_of_nonneg_left hIci_exp_le (by positivity)).trans_lt hy_Ici
        linarith
      exact (h1.trans h2).trans_lt h3
    linarith
  have hpi_b0 : 0 < Real.pi * (b 0).re := by linarith
  exact pos_of_mul_pos_right hpi_b0 Real.pi_pos.le

/-- For every counting measure `μ_A` with pure-point tempered distributional Fourier transform
`∑_{γ ∈ Γ} b_γ δ_γ` (`0 ∉ A`), the zero-frequency coefficient satisfies `0 < (b 0).re`
(so the `∓π i b_0` atom contribution in Proposition 4 is always nonzero). -/
theorem b_zero_pos_re {a : ℤ → ℝ} {Γ : Set ℝ} {b : ℝ → ℂ}
    (hzero : ∀ n : ℤ, a n ≠ 0) (hft : IsPurePointTemperedFourier a Γ b) :
    0 < (b 0).re := by
  have ha : IsAlmostPeriodicMultiset a := favorov2019_lemma1 hft
  obtain ⟨π, hmono⟩ := ha.exists_perm_monotone
  have hzero' : ∀ n : ℤ, (a ∘ π) n ≠ 0 := fun n ↦ hzero (π n)
  have hft' : IsPurePointTemperedFourier (a ∘ π) Γ b :=
    (isPurePointTemperedFourier_comp_perm π).2 hft
  exact b_zero_pos_re_of_monotone hmono hzero' hft'

/-- For every counting measure `μ_A` with pure-point tempered distributional Fourier transform
`∑_{γ ∈ Γ} b_γ δ_γ` (`0 ∉ A`), the zero-frequency coefficient satisfies `b 0 ≠ 0`. -/
theorem b_zero_ne_zero {a : ℤ → ℝ} {Γ : Set ℝ} {b : ℝ → ℂ}
    (hzero : ∀ n : ℤ, a n ≠ 0) (hft : IsPurePointTemperedFourier a Γ b) : b 0 ≠ 0 := by
  intro hb0
  have hpos := b_zero_pos_re hzero hft
  rw [hb0, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

/-- **Proposition 4 (`main.tex:367-377`, Eq. (11), lower half-plane logarithmic derivative):** for
`z.im < 0`, `deriv (canonicalProduct a) z / canonicalProduct a z` equals
`π i b_0 + 2π i ∑_{γ ∈ Γ ∩ (-∞, 0)} b_γ e^{2π i γ z}`. -/
theorem prop4_logDeriv_lower {a : ℤ → ℝ} {Γ : Set ℝ} {b : ℝ → ℂ}
    (hmono : Monotone a) (hzero : ∀ n : ℤ, a n ≠ 0)
    (hft : IsPurePointTemperedFourier a Γ b) {z : ℂ} (hz : z.im < 0) :
    deriv (canonicalProduct a) z / canonicalProduct a z =
      Real.pi * Complex.I * b 0 +
        2 * Real.pi * Complex.I *
          ∑' γ : {γ : ℝ // γ ∈ Γ ∩ Set.Iio 0},
            b γ.1 * Complex.exp (2 * Real.pi * Complex.I * (γ.1 : ℂ) * z) := by
  have ha : IsAlmostPeriodicMultiset a := favorov2019_lemma1 hft
  let w : ℂ := starRingEnd ℂ z
  have hw : 0 < w.im := by
    simp only [w, Complex.conj_im]
    linarith
  have hza : ∀ n : ℤ, z ≠ (a n : ℂ) := fun n h ↦ by
    have him := congrArg Complex.im h
    simp at him
    linarith
  have hwa : ∀ n : ℤ, w ≠ (a n : ℂ) := fun n h ↦ by
    have him := congrArg Complex.im h
    simp at him
    linarith
  have hconj_ld : deriv (canonicalProduct a) z / canonicalProduct a z =
      starRingEnd ℂ (deriv (canonicalProduct a) w / canonicalProduct a w) := by
    rw [canonicalProduct_logDeriv ha hmono hzero hza,
      canonicalProduct_logDeriv ha hmono hzero hwa]
    have hsum_w := corollary1_symm_summable ha hmono hwa
    have hconj_tsum : starRingEnd ℂ
        (∑' n : ℕ, ((w - (a ((n : ℤ) + 1) : ℂ))⁻¹ + (w - (a (-((n : ℤ) + 1)) : ℂ))⁻¹)) =
        ∑' n : ℕ, ((z - (a ((n : ℤ) + 1) : ℂ))⁻¹ + (z - (a (-((n : ℤ) + 1)) : ℂ))⁻¹) := by
      have hhas := (Complex.conjCLE.toContinuousLinearMap.hasSum hsum_w.hasSum).tsum_eq
      change (∑' n : ℕ, starRingEnd ℂ ((w - (a ((n : ℤ) + 1) : ℂ))⁻¹ +
          (w - (a (-((n : ℤ) + 1)) : ℂ))⁻¹)) =
        starRingEnd ℂ (∑' n : ℕ, ((w - (a ((n : ℤ) + 1) : ℂ))⁻¹ +
          (w - (a (-((n : ℤ) + 1)) : ℂ))⁻¹)) at hhas
      rw [← hhas]
      refine tsum_congr fun n ↦ ?_
      simp [w]
    rw [map_add, hconj_tsum]
    simp [w]
  rw [hconj_ld, prop4_logDeriv_upper hmono hzero hft hw]
  have ⟨_, _, _, hsupp, _, _⟩ := hft
  have hconj := hft.conj_neg
  have hb0_conj : starRingEnd ℂ (b 0) = b 0 := by
    simpa using (hconj 0).symm
  have hsum_up := prop4_summable_upper (hft := hft) hw
  have hconj_sum : starRingEnd ℂ
      (∑' γ : {γ : ℝ // γ ∈ Γ ∩ Ioi 0},
        b γ.1 * Complex.exp (2 * Real.pi * Complex.I * (γ.1 : ℂ) * w)) =
      ∑' γ : {γ : ℝ // γ ∈ Γ ∩ Iio 0},
        b γ.1 * Complex.exp (2 * Real.pi * Complex.I * (γ.1 : ℂ) * z) := by
    have hhas := (Complex.conjCLE.toContinuousLinearMap.hasSum hsum_up.hasSum).tsum_eq
    change (∑' γ : {γ : ℝ // γ ∈ Γ ∩ Ioi 0},
        starRingEnd ℂ (b γ.1 * Complex.exp (2 * Real.pi * Complex.I * (γ.1 : ℂ) * w))) =
      starRingEnd ℂ (∑' γ : {γ : ℝ // γ ∈ Γ ∩ Ioi 0},
        b γ.1 * Complex.exp (2 * Real.pi * Complex.I * (γ.1 : ℂ) * w)) at hhas
    rw [← hhas]
    let f_bij : {γ : {γ : ℝ // γ ∈ Γ ∩ Iio 0} //
        b γ.1 * Complex.exp (2 * Real.pi * Complex.I * (γ.1 : ℂ) * z) ≠ 0} →
        {γ : ℝ // γ ∈ Γ ∩ Ioi 0} := fun γ ↦
      ⟨-γ.1.1, by
        have hγ := (mem_inter_iff _ _ _).1 γ.1.2
        refine (mem_inter_iff _ _ _).2 ⟨hsupp ?_, mem_Ioi.2 (neg_pos.2 (mem_Iio.1 hγ.2))⟩
        rw [Function.mem_support, hconj γ.1.1, map_ne_zero]
        intro hb0
        apply γ.2
        simp [hb0]⟩
    refine tsum_eq_tsum_of_ne_zero_bij f_bij
      (fun γ₁ γ₂ h ↦ by
        have hval : -γ₁.1.1 = -γ₂.1.1 := congrArg Subtype.val h
        exact Subtype.ext (Subtype.ext (neg_inj.1 hval)))
      (fun γ hne ↦ by
        have hbne : b γ.1 ≠ 0 := by
          intro hb0
          apply hne
          simp [hb0]
        have hγ := (mem_inter_iff _ _ _).1 γ.2
        have hmem : -γ.1 ∈ Γ ∩ Iio 0 := (mem_inter_iff _ _ _).2 ⟨by
          refine hsupp ?_
          rw [Function.mem_support, hconj γ.1, map_ne_zero]
          exact hbne, mem_Iio.2 (neg_lt_zero.2 (mem_Ioi.1 hγ.2))⟩
        refine ⟨⟨⟨-γ.1, hmem⟩, ?_⟩, Subtype.ext (neg_neg γ.1)⟩
        intro h0
        apply hbne
        rw [mul_eq_zero_iff_right (Complex.exp_ne_zero _), hconj γ.1, map_eq_zero] at h0
        exact h0)
      (fun γ ↦ by
        dsimp only [f_bij]
        rw [hconj γ.1.1]
        simp only [map_mul, Complex.conj_ofNat, Complex.conj_ofReal, Complex.conj_I,
          Complex.conj_conj, ← Complex.exp_conj, w]
        congr 2
        push_cast
        ring)
  simp only [map_sub, map_mul, map_neg, Complex.conj_ofNat, Complex.conj_ofReal, Complex.conj_I,
    hb0_conj, hconj_sum]
  ring

/-- **Proposition 4 (`main.tex:376`, horizontal Bohr almost periodicity):** for every `y₀ ≠ 0`,
`x ↦ deriv (canonicalProduct a) (x + y₀ * I) / canonicalProduct a (x + y₀ * I)` is Bohr almost
periodic on `ℝ`. -/
theorem prop4_logDeriv_isBohrAlmostPeriodic {a : ℤ → ℝ} {Γ : Set ℝ} {b : ℝ → ℂ}
    (hmono : Monotone a) (hzero : ∀ n : ℤ, a n ≠ 0)
    (hft : IsPurePointTemperedFourier a Γ b) {y₀ : ℝ} (hy₀ : y₀ ≠ 0) :
    IsAlmostPeriodic (fun x : ℝ ↦
      deriv (canonicalProduct a) ((x : ℂ) + (y₀ : ℂ) * Complex.I) /
        canonicalProduct a ((x : ℂ) + (y₀ : ℂ) * Complex.I)) := by
  have hexp_ap : ∀ (γ : ℝ),
      IsAlmostPeriodic (fun x : ℝ ↦
        b γ * Complex.exp (2 * Real.pi * Complex.I * (γ : ℂ) *
          ((x : ℂ) + (y₀ : ℂ) * Complex.I))) := by
    intro γ
    have hbase := isAlmostPeriodic_smul (isBohrAlmostPeriodic_exp_I_mul (2 * Real.pi * γ))
      (b γ * Complex.exp ((-2 * Real.pi * γ * y₀ : ℝ) : ℂ))
    refine isAlmostPeriodic_congr hbase fun x ↦ ?_
    simp only [smul_eq_mul, mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring_nf
    simp only [Complex.I_sq]
    ring
  rcases lt_or_gt_of_ne hy₀ with hyneg | hypos
  · have hcongr : ∀ x : ℝ,
        deriv (canonicalProduct a) ((x : ℂ) + (y₀ : ℂ) * Complex.I) /
          canonicalProduct a ((x : ℂ) + (y₀ : ℂ) * Complex.I) =
        Real.pi * Complex.I * b 0 +
          2 * Real.pi * Complex.I *
            ∑' γ : {γ : ℝ // γ ∈ Γ ∩ Set.Iio 0},
              b γ.1 * Complex.exp (2 * Real.pi * Complex.I * (γ.1 : ℂ) *
                ((x : ℂ) + (y₀ : ℂ) * Complex.I)) := fun x ↦
      prop4_logDeriv_lower hmono hzero hft (by simp [hyneg])
    refine isAlmostPeriodic_congr ?_ (fun x ↦ (hcongr x).symm)
    have hsum0 := (prop4_summable_lower hft (z := (y₀ : ℂ) * Complex.I) (by simp [hyneg])).norm
    have htsum_ap : IsAlmostPeriodic (fun x : ℝ ↦
        ∑' γ : {γ : ℝ // γ ∈ Γ ∩ Set.Iio 0},
          b γ.1 * Complex.exp (2 * Real.pi * Complex.I * (γ.1 : ℂ) *
            ((x : ℂ) + (y₀ : ℂ) * Complex.I))) := by
      refine isAlmostPeriodic_tsum_of_summable_norm (fun γ ↦ hexp_ap γ.1) hsum0
        fun γ x ↦ ?_
      have h1 := norm_b_mul_cexp_eq (b := b) γ.1 ((x : ℂ) + (y₀ : ℂ) * Complex.I)
      have h2 := norm_b_mul_cexp_eq (b := b) γ.1 ((y₀ : ℂ) * Complex.I)
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re,
        zero_add] at h1 h2
      rw [h1, h2]
    exact isAlmostPeriodic_add (isAlmostPeriodic_const _)
      (isAlmostPeriodic_congr (isAlmostPeriodic_smul htsum_ap (2 * Real.pi * Complex.I))
        fun _ ↦ smul_eq_mul _ _)
  · have hcongr : ∀ x : ℝ,
        deriv (canonicalProduct a) ((x : ℂ) + (y₀ : ℂ) * Complex.I) /
          canonicalProduct a ((x : ℂ) + (y₀ : ℂ) * Complex.I) =
        -Real.pi * Complex.I * b 0 +
          (-2 * Real.pi * Complex.I) *
            ∑' γ : {γ : ℝ // γ ∈ Γ ∩ Set.Ioi 0},
              b γ.1 * Complex.exp (2 * Real.pi * Complex.I * (γ.1 : ℂ) *
                ((x : ℂ) + (y₀ : ℂ) * Complex.I)) := fun x ↦ by
      rw [prop4_logDeriv_upper hmono hzero hft (by simp [hypos])]
      ring
    refine isAlmostPeriodic_congr ?_ (fun x ↦ (hcongr x).symm)
    have hsum0 := (prop4_summable_upper hft (z := (y₀ : ℂ) * Complex.I) (by simp [hypos])).norm
    have htsum_ap : IsAlmostPeriodic (fun x : ℝ ↦
        ∑' γ : {γ : ℝ // γ ∈ Γ ∩ Set.Ioi 0},
          b γ.1 * Complex.exp (2 * Real.pi * Complex.I * (γ.1 : ℂ) *
            ((x : ℂ) + (y₀ : ℂ) * Complex.I))) := by
      refine isAlmostPeriodic_tsum_of_summable_norm (fun γ ↦ hexp_ap γ.1) hsum0
        fun γ x ↦ ?_
      have h1 := norm_b_mul_cexp_eq (b := b) γ.1 ((x : ℂ) + (y₀ : ℂ) * Complex.I)
      have h2 := norm_b_mul_cexp_eq (b := b) γ.1 ((y₀ : ℂ) * Complex.I)
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re,
        zero_add] at h1 h2
      rw [h1, h2]
    exact isAlmostPeriodic_add (isAlmostPeriodic_const _)
      (isAlmostPeriodic_congr (isAlmostPeriodic_smul htsum_ap (-2 * Real.pi * Complex.I))
        fun _ ↦ smul_eq_mul _ _)

end

end Papers.arxiv_2308_07585
