module

/- Source paper attribution (adapted work): Tristram de Piro, "Non Oscillatory Functions and A
Fourier Inversion Theorem for Some Functions of Very Moderate Decrease", arXiv:2301.07106
(https://arxiv.org/abs/2301.07106), Copyright © 2023 Tristram de Piro, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/,
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5);
this Lean 4 formalization is an AI-generated adaptation without endorsement by the author. -/

public import Papers.arxiv_2301_07106.Defs

import Papers.arxiv_2301_07106.Inversion

/-!
# Non-`L¹` Intended-Domain Witness for Fourier Inversion

This module exhibits the explicit non-`L¹` smooth rational function `x ↦ x / (1 + x ^ 2)`
satisfying every hypothesis of `inversion` and therefore recovering
everywhere Fourier inversion despite failing global Lebesgue integrability.

## Main declarations

* `inversion_witness_rational`: non-`L¹` intended-domain witness `x ↦ x / (1 + x ^ 2)`
  satisfying all hypotheses of `inversion`.

## Source correspondence

* Intended-domain non-vacuity witness for `\label{inversion}` in
  `main.tex` (`arXiv:2301.07106`).
-/

public section
noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace Papers.arxiv_2301_07106

private def ratWitness (x : ℝ) : ℝ := x / (1 + x ^ 2)

private lemma ratWitness_contDiff : ContDiff ℝ 3 ratWitness := by
  have hden : ∀ x : ℝ, (1 : ℝ) + x ^ 2 ≠ 0 := fun x ↦ by positivity
  exact contDiff_id.div (contDiff_const.add (contDiff_id.pow 2)) hden

private lemma ratWitness_deriv_formula :
    deriv ratWitness = fun x : ℝ ↦ (1 - x ^ 2) / (1 + x ^ 2) ^ 2 := by
  ext x
  have hnum : HasDerivAt (fun t : ℝ ↦ t) 1 x := hasDerivAt_id x
  have hden : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * x) x := by
    have h1 := hasDerivAt_const x (1 : ℝ)
    have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    convert h1.add h2 using 1
    ring
  have hdiv := hnum.div hden (by positivity : 1 + x ^ 2 ≠ 0)
  have hfn : ratWitness = (fun t : ℝ ↦ t) / (fun t : ℝ ↦ 1 + t ^ 2) := rfl
  rw [hfn, hdiv.deriv]
  ring

private lemma ratWitness_deriv_sq_formula :
    deriv (fun x : ℝ ↦ (1 - x ^ 2) / (1 + x ^ 2) ^ 2) =
      fun x : ℝ ↦ (2 * x ^ 3 - 6 * x) / (1 + x ^ 2) ^ 3 := by
  ext x
  have hnum : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-(2 * x)) x := by
    have h1 := hasDerivAt_const x (1 : ℝ)
    have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    convert h1.sub h2 using 1
    ring
  have hden : HasDerivAt (fun t : ℝ ↦ (1 + t ^ 2) ^ 2) (2 * (1 + x ^ 2) * (2 * x)) x := by
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * x) x := by
      have h0 := hasDerivAt_const x (1 : ℝ)
      have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
      convert h0.add h2 using 1
      ring
    have hp := h1.pow 2
    convert hp using 1
    ring
  have hdiv := hnum.div hden (by positivity : (1 + x ^ 2) ^ 2 ≠ 0)
  have hfn : (fun x : ℝ ↦ (1 - x ^ 2) / (1 + x ^ 2) ^ 2) =
      (fun t : ℝ ↦ 1 - t ^ 2) / (fun t : ℝ ↦ (1 + t ^ 2) ^ 2) := rfl
  rw [hfn, hdiv.deriv]
  field_simp [show (1 + x ^ 2) ≠ 0 by positivity]
  ring

private lemma ratWitness_iteratedDeriv2_formula :
    iteratedDeriv 2 ratWitness = fun x : ℝ ↦ (2 * x ^ 3 - 6 * x) / (1 + x ^ 2) ^ 3 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, ratWitness_deriv_formula,
    ratWitness_deriv_sq_formula]

private lemma ratWitness_iteratedDeriv3_formula :
    iteratedDeriv 3 ratWitness =
      fun x : ℝ ↦ (-6 * x ^ 4 + 36 * x ^ 2 - 6) / (1 + x ^ 2) ^ 4 := by
  rw [iteratedDeriv_succ, ratWitness_iteratedDeriv2_formula]
  ext x
  have hnum : HasDerivAt (fun t : ℝ ↦ 2 * t ^ 3 - 6 * t) (6 * x ^ 2 - 6) x := by
    have h1 : HasDerivAt (fun t : ℝ ↦ 2 * t ^ 3) (2 * (3 * x ^ 2)) x :=
      (hasDerivAt_pow 3 x).const_mul 2
    have h2 : HasDerivAt (fun t : ℝ ↦ 6 * t) 6 x := by
      simpa using (hasDerivAt_id x).const_mul (6 : ℝ)
    convert h1.sub h2 using 1
    ring
  have hden : HasDerivAt (fun t : ℝ ↦ (1 + t ^ 2) ^ 3)
      (3 * (1 + x ^ 2) ^ 2 * (2 * x)) x := by
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * x) x := by
      have h0 := hasDerivAt_const x (1 : ℝ)
      have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
      convert h0.add h2 using 1
      ring
    have hp := h1.pow 3
    convert hp using 1
  have hdiv := hnum.div hden (by positivity : (1 + x ^ 2) ^ 3 ≠ 0)
  have hfn : (fun x : ℝ ↦ (2 * x ^ 3 - 6 * x) / (1 + x ^ 2) ^ 3) =
      (fun t : ℝ ↦ 2 * t ^ 3 - 6 * t) / (fun t : ℝ ↦ (1 + t ^ 2) ^ 3) := rfl
  rw [hfn, hdiv.deriv]
  field_simp [show (1 + x ^ 2) ≠ 0 by positivity]
  ring

private lemma ratWitness_isVeryModerateDecrease : IsVeryModerateDecrease ratWitness := by
  refine ⟨ratWitness_contDiff.continuous, 1, zero_lt_one, fun x hx ↦ ?_⟩
  have hx_pos : 0 < |x| := zero_lt_one.trans hx
  rw [ratWitness, abs_div, abs_of_pos (by positivity : 0 < 1 + x ^ 2)]
  rw [div_le_div_iff₀ (by positivity) hx_pos]
  rw [← sq_abs]
  nlinarith [sq_nonneg |x|]

private lemma ratWitness_deriv_isVeryModerateDecrease :
    IsVeryModerateDecrease (deriv ratWitness) := by
  have hcont : Continuous (deriv ratWitness) := by
    rw [ratWitness_deriv_formula]
    refine Continuous.div (by fun_prop) (by fun_prop) fun x ↦ by positivity
  refine ⟨hcont, 1, zero_lt_one, fun x hx ↦ ?_⟩
  have hx_pos : 0 < |x| := zero_lt_one.trans hx
  have h1x : 1 < x ^ 2 := by
    rw [← sq_abs]
    exact one_lt_pow₀ hx (by norm_num)
  rw [ratWitness_deriv_formula, abs_div, abs_of_pos (by positivity : 0 < (1 + x ^ 2) ^ 2)]
  rw [div_le_div_iff₀ (by positivity) hx_pos]
  have habs_le : |1 - x ^ 2| ≤ x ^ 2 := by
    rw [abs_of_neg (by linarith)]
    linarith
  have hle1 : |1 - x ^ 2| * |x| ≤ x ^ 2 * (1 + x ^ 2) := by
    have h1 : |x| ≤ 1 + x ^ 2 := by
      have : |x| ^ 2 = x ^ 2 := sq_abs x
      nlinarith [sq_nonneg (|x| - 1)]
    exact mul_le_mul habs_le h1 (abs_nonneg _) (by positivity)
  have hle2 : x ^ 2 * (1 + x ^ 2) ≤ (1 + x ^ 2) ^ 2 := by nlinarith [sq_nonneg x]
  linarith

private lemma ratWitness_isNonOscillatory : IsNonOscillatory ratWitness := by
  have hdiff : Differentiable ℝ ratWitness := ratWitness_contDiff.differentiable (by norm_num)
  refine ⟨ratWitness_contDiff.continuous, 1, ![(-1 : ℝ), 1], ?_, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · refine Or.inr (antitoneOn_of_deriv_nonpos (convex_Iio (-1))
      ratWitness_contDiff.continuous.continuousOn (fun x _ ↦ (hdiff x).differentiableWithinAt)
      fun x hx ↦ ?_)
    rw [interior_Iio] at hx
    rw [ratWitness_deriv_formula]
    have hx2 : 1 < x ^ 2 := by nlinarith [Set.mem_Iio.mp hx]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  · intro i
    fin_cases i
    refine Or.inl (monotoneOn_of_deriv_nonneg (convex_Ioo (-1) 1)
      ratWitness_contDiff.continuous.continuousOn (fun x _ ↦ (hdiff x).differentiableWithinAt)
      fun x hx ↦ ?_)
    rw [interior_Ioo] at hx
    rw [ratWitness_deriv_formula]
    have hx2 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
    exact div_nonneg (by linarith) (by positivity)
  · refine Or.inr (antitoneOn_of_deriv_nonpos (convex_Ioi 1)
      ratWitness_contDiff.continuous.continuousOn (fun x _ ↦ (hdiff x).differentiableWithinAt)
      fun x hx ↦ ?_)
    rw [interior_Ioi] at hx
    rw [ratWitness_deriv_formula]
    have hx2 : 1 < x ^ 2 := by nlinarith [Set.mem_Ioi.mp hx]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)

private lemma ratWitness_deriv_isNonOscillatory : IsNonOscillatory (deriv ratWitness) := by
  have hcd2 : ContDiff ℝ 2 (deriv ratWitness) := by
    rw [ratWitness_deriv_formula]
    exact (contDiff_const.sub (contDiff_id.pow 2)).div
      ((contDiff_const.add (contDiff_id.pow 2)).pow 2) fun x ↦ by positivity
  have hdiff : Differentiable ℝ (deriv ratWitness) := hcd2.differentiable (by norm_num)
  let r : ℝ := Real.sqrt 3
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by norm_num)
  have hr2 : r ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨hcd2.continuous, 2, ![-r, 0, r], ?_, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · refine Or.inr (antitoneOn_of_deriv_nonpos (convex_Iio (-r))
      hcd2.continuous.continuousOn (fun x _ ↦ (hdiff x).differentiableWithinAt)
      fun x hx ↦ ?_)
    rw [interior_Iio] at hx
    rw [ratWitness_deriv_formula, ratWitness_deriv_sq_formula]
    have hx_neg : x < 0 := lt_trans (Set.mem_Iio.mp hx) (neg_lt_zero.mpr hr_pos)
    have hx2 : 3 < x ^ 2 := by nlinarith [Set.mem_Iio.mp hx, hr2]
    have hnum : 2 * x ^ 3 - 6 * x ≤ 0 := by
      have : 2 * x ^ 3 - 6 * x = 2 * x * (x ^ 2 - 3) := by ring
      rw [this]
      nlinarith
    exact div_nonpos_of_nonpos_of_nonneg hnum (by positivity)
  · intro i
    fin_cases i
    · refine Or.inl (monotoneOn_of_deriv_nonneg (convex_Ioo (-r) 0)
        hcd2.continuous.continuousOn (fun x _ ↦ (hdiff x).differentiableWithinAt)
        fun x hx ↦ ?_)
      rw [interior_Ioo] at hx
      rw [ratWitness_deriv_formula, ratWitness_deriv_sq_formula]
      have hx_neg : x < 0 := hx.2
      have hx2 : x ^ 2 < 3 := by nlinarith [hx.1, hx.2, hr2]
      have hnum : 0 ≤ 2 * x ^ 3 - 6 * x := by
        have : 2 * x ^ 3 - 6 * x = 2 * x * (x ^ 2 - 3) := by ring
        rw [this]
        nlinarith
      exact div_nonneg hnum (by positivity)
    · refine Or.inr (antitoneOn_of_deriv_nonpos (convex_Ioo 0 r)
        hcd2.continuous.continuousOn (fun x _ ↦ (hdiff x).differentiableWithinAt)
        fun x hx ↦ ?_)
      rw [interior_Ioo] at hx
      rw [ratWitness_deriv_formula, ratWitness_deriv_sq_formula]
      have hx_pos : 0 < x := hx.1
      have hx2 : x ^ 2 < 3 := by nlinarith [hx.1, hx.2, hr2]
      have hnum : 2 * x ^ 3 - 6 * x ≤ 0 := by
        have : 2 * x ^ 3 - 6 * x = 2 * x * (x ^ 2 - 3) := by ring
        rw [this]
        nlinarith
      exact div_nonpos_of_nonpos_of_nonneg hnum (by positivity)
  · refine Or.inl (monotoneOn_of_deriv_nonneg (convex_Ioi r)
      hcd2.continuous.continuousOn (fun x _ ↦ (hdiff x).differentiableWithinAt)
      fun x hx ↦ ?_)
    rw [interior_Ioi] at hx
    rw [ratWitness_deriv_formula, ratWitness_deriv_sq_formula]
    have hx_pos : 0 < x := lt_trans hr_pos (Set.mem_Ioi.mp hx)
    have hx2 : 3 < x ^ 2 := by nlinarith [Set.mem_Ioi.mp hx, hr2]
    have hnum : 0 ≤ 2 * x ^ 3 - 6 * x := by
      have : 2 * x ^ 3 - 6 * x = 2 * x * (x ^ 2 - 3) := by ring
      rw [this]
      nlinarith
    exact div_nonneg hnum (by positivity)

private lemma ratWitness_not_integrable : ¬ Integrable ratWitness := by
  intro hint
  have hlog : ∀ N : ℕ, 1 ≤ N →
      (1 / 2 : ℝ) * Real.log (1 + (N : ℝ) ^ 2) ≤ ∫ x : ℝ, |ratWitness x| := by
    intro N _
    have hint_on : IntegrableOn ratWitness (Set.Ioc 0 (N : ℝ)) volume := hint.integrableOn
    have hle1 : ∫ x in (0 : ℝ)..(N : ℝ), ratWitness x ≤ ∫ x : ℝ, |ratWitness x| := by
      have h1 : (0 : ℝ) ≤ (N : ℝ) := by positivity
      rw [intervalIntegral.integral_of_le h1]
      calc ∫ x in Set.Ioc 0 (N : ℝ), ratWitness x
          ≤ ∫ x in Set.Ioc 0 (N : ℝ), |ratWitness x| := by
            refine setIntegral_mono_on hint_on hint.abs.integrableOn measurableSet_Ioc
              fun x _ ↦ le_abs_self _
        _ ≤ ∫ x : ℝ, |ratWitness x| :=
            setIntegral_le_integral hint.abs (.of_forall fun _ ↦ abs_nonneg _)
    let G : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * Real.log (1 + x ^ 2)
    have hG : ∀ x ∈ Set.uIcc (0 : ℝ) (N : ℝ), HasDerivAt G (ratWitness x) x := fun x _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * x) x := by
        convert (hasDerivAt_const x (1 : ℝ)).add (by simpa using hasDerivAt_pow 2 x) using 1
        ring
      have hlog_d : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t ^ 2)) ((2 * x) / (1 + x ^ 2)) x :=
        h1.log (by positivity : 1 + x ^ 2 ≠ 0)
      convert hlog_d.const_mul (1 / 2 : ℝ) using 1
      dsimp [ratWitness]
      ring
    have heval : ∫ x in (0 : ℝ)..(N : ℝ), ratWitness x = G (N : ℝ) - G 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hG
        (ratWitness_contDiff.continuous.intervalIntegrable 0 (N : ℝ))
    have hG0 : G 0 = 0 := by simp [G]
    rw [heval, hG0, sub_zero] at hle1
    exact hle1
  have htend : Tendsto (fun N : ℕ ↦ (1 / 2 : ℝ) * Real.log (1 + (N : ℝ) ^ 2)) atTop atTop := by
    refine Tendsto.const_mul_atTop (by positivity) ?_
    refine Real.tendsto_log_atTop.comp ?_
    have hsq : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
    exact tendsto_const_nhds.add_atTop hsq
  obtain ⟨N, hNgt, hN1⟩ := ((htend.eventually_gt_atTop (∫ x : ℝ, |ratWitness x|)).and
    (eventually_ge_atTop 1)).exists
  linarith [hlog N hN1, hNgt]

/-- Explicit non-`L¹` intended-domain witness `f(x) = x / (1 + x ^ 2)` satisfying every
hypothesis of `inversion` and hence recovering
`(f x : ℂ) = bochnerFourierInv (improperFourier f) x` everywhere despite `f ∉ L¹(ℝ)`. -/
theorem inversion_witness_rational :
    let f : ℝ → ℝ := fun x ↦ x / (1 + x ^ 2)
    ContDiff ℝ 3 f ∧
      IsVeryModerateDecrease f ∧ IsVeryModerateDecrease (deriv f) ∧
      IsNonOscillatory f ∧ IsNonOscillatory (deriv f) ∧
      ¬ Integrable f ∧
      Integrable (fun k : ℝ ↦ improperFourier (fun x : ℝ ↦ (f x : ℂ)) k) ∧
      ∀ x : ℝ, (f x : ℂ) =
        MeasureTheory.bochnerFourierInv
          (fun k : ℝ ↦ improperFourier (fun y : ℝ ↦ (f y : ℂ)) k) x := by
  have hf0 : ∃ B₀ : ℝ, ∀ x : ℝ, |ratWitness x| ≤ B₀ := ratWitness_isVeryModerateDecrease.bounded
  have hf1 : ∃ B₁ : ℝ, ∀ x : ℝ, |iteratedDeriv 1 ratWitness x| ≤ B₁ := by
    rw [iteratedDeriv_one]
    exact ratWitness_deriv_isVeryModerateDecrease.bounded
  have hf2 : ∃ B₂ : ℝ, ∀ x : ℝ, |iteratedDeriv 2 ratWitness x| ≤ B₂ := by
    refine ⟨8, fun x ↦ ?_⟩
    rw [ratWitness_iteratedDeriv2_formula, abs_div,
      abs_of_pos (by positivity : 0 < (1 + x ^ 2) ^ 3)]
    rw [div_le_iff₀ (by positivity)]
    have hx_le : |x| ≤ 1 + x ^ 2 := by
      have : |x| ^ 2 = x ^ 2 := sq_abs x
      nlinarith [sq_nonneg (|x| - 1)]
    have hx3_le : |x| ^ 3 ≤ (1 + x ^ 2) ^ 3 := by gcongr
    have htri : |2 * x ^ 3 - 6 * x| ≤ 2 * |x| ^ 3 + 6 * |x| := by
      calc |2 * x ^ 3 - 6 * x| ≤ |2 * x ^ 3| + |6 * x| := abs_sub _ _
        _ = 2 * |x| ^ 3 + 6 * |x| := by simp [abs_mul, abs_pow]
    have h8 : 2 * |x| ^ 3 + 6 * |x| ≤ 8 * (1 + x ^ 2) ^ 3 := by
      have : |x| ≤ (1 + x ^ 2) ^ 3 :=
        hx_le.trans (le_self_pow₀ (by linarith [sq_nonneg x]) (by norm_num))
      linarith
    exact htri.trans h8
  have hf3 : ∃ B₃ : ℝ, ∀ x : ℝ, |iteratedDeriv 3 ratWitness x| ≤ B₃ := by
    refine ⟨48, fun x ↦ ?_⟩
    rw [ratWitness_iteratedDeriv3_formula, abs_div,
      abs_of_pos (by positivity : 0 < (1 + x ^ 2) ^ 4)]
    rw [div_le_iff₀ (by positivity)]
    have hx2_le : x ^ 2 ≤ 1 + x ^ 2 := by linarith
    have hx4_le : x ^ 4 ≤ (1 + x ^ 2) ^ 4 := by
      have : x ^ 4 = (x ^ 2) ^ 2 := by ring
      rw [this]
      calc (x ^ 2) ^ 2 ≤ (1 + x ^ 2) ^ 2 := by gcongr
        _ ≤ (1 + x ^ 2) ^ 4 := pow_le_pow_right₀ (by linarith [sq_nonneg x]) (by norm_num)
    have hx2_4 : x ^ 2 ≤ (1 + x ^ 2) ^ 4 :=
      hx2_le.trans (le_self_pow₀ (by linarith [sq_nonneg x]) (by norm_num))
    have h1_4 : (1 : ℝ) ≤ (1 + x ^ 2) ^ 4 := one_le_pow₀ (by linarith [sq_nonneg x])
    have htri : |-6 * x ^ 4 + 36 * x ^ 2 - 6| ≤ 6 * x ^ 4 + 36 * x ^ 2 + 6 := by
      calc |-6 * x ^ 4 + 36 * x ^ 2 - 6|
            ≤ |-6 * x ^ 4 + 36 * x ^ 2| + |6| := abs_sub _ _
        _ ≤ |-6 * x ^ 4| + |36 * x ^ 2| + 6 := by
            refine add_le_add (abs_add_le _ _) ?_
            norm_num
        _ = 6 * x ^ 4 + 36 * x ^ 2 + 6 := by
            rw [abs_mul, abs_mul, show |-6| = (6 : ℝ) by norm_num,
              show |(36 : ℝ)| = 36 by norm_num,
              abs_of_nonneg (by positivity : 0 ≤ x ^ 4), abs_of_nonneg (sq_nonneg x)]
    linarith
  obtain ⟨hint_imp, hinv⟩ := inversion ratWitness_contDiff ratWitness_isVeryModerateDecrease
    ratWitness_deriv_isVeryModerateDecrease ratWitness_isNonOscillatory
    ratWitness_deriv_isNonOscillatory hf0 hf1 hf2 hf3
  refine ⟨ratWitness_contDiff, ratWitness_isVeryModerateDecrease,
    ratWitness_deriv_isVeryModerateDecrease, ratWitness_isNonOscillatory,
    ratWitness_deriv_isNonOscillatory, ratWitness_not_integrable, hint_imp, hinv⟩

end Papers.arxiv_2301_07106
