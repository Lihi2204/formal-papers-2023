module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julieta Bollati, Adriana C. Briozzo,
   Stanislav N. Kharin, Targyn A. Nauryz, "Mathematical model of thermal phenomena of closure
   electrical contact with Joule heat source and nonlinear thermal coefficients",
   arXiv:2311.03165, https://arxiv.org/abs/2311.03165, DOI:
   https://doi.org/10.1016/j.ijnonlinmec.2023.104568. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_03165.SolidModuli

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Solid-Phase A Priori Bounds and Lipschitz Kernel Estimates

A priori bounds and quantitative Lipschitz kernel estimates for `StefanJoule.integE2`,
`StefanJoule.chi2`, `StefanJoule.chi2Inf`, `StefanJoule.phi2`, and `StefanJoule.phi2Inf` in
Section 3 of Julieta Bollati, Adriana C. Briozzo, Stanislav N. Kharin, and Targyn A. Nauryz,
*Mathematical model of thermal phenomena of closure electrical contact with Joule heat source
and nonlinear thermal coefficients* (`arXiv:2311.03165`,
`BoBrKhaNa-Arxiv-6-11-2023-JouleSource.tex`, lines 448–523,
541–598, and 681–728).

## Main declarations

* **Pointwise and asymptotic bounds**: `StefanJoule.integE2_bounds`, `StefanJoule.chi2_bounds`,
  `StefanJoule.chi2Inf_ge`, `StefanJoule.chi2Inf_le`, `StefanJoule.chi2Inf_le_inv`,
  `StefanJoule.phi2_le`, `StefanJoule.phi2Inf_le`.
* **Lipschitz kernel estimates**: `StefanJoule.abs_integE2_sub_le`,
  `StefanJoule.abs_chi2_sub_le`, `StefanJoule.abs_chi2Inf_sub_le`,
  `StefanJoule.abs_phi2_sub_le`, `StefanJoule.abs_phi2Inf_sub_le`.

## Source correspondence

`BoBrKhaNa-Arxiv-6-11-2023-JouleSource.tex`:
* `\label{lem1}` (`\eqref{57}`, `\eqref{59}`, `\eqref{61}`): `StefanJoule.integE2_bounds`,
  `StefanJoule.chi2_bounds`, `StefanJoule.chi2Inf_ge`, `StefanJoule.chi2Inf_le`,
  `StefanJoule.phi2_le`, `StefanJoule.phi2Inf_le`.
* `\label{lem2}` (`\eqref{610}`, `\eqref{61a}`): `StefanJoule.abs_integE2_sub_le`,
  `StefanJoule.abs_chi2_sub_le`, `StefanJoule.abs_chi2Inf_sub_le`.
* `\label{lem3}` (`\eqref{63}`): `StefanJoule.abs_phi2_sub_le`,
  `StefanJoule.abs_phi2Inf_sub_le`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped BoundedContinuousFunction NNReal Topology

namespace Papers.arxiv_2311_03165
namespace StefanJoule

/-! ### Pointwise and Lipschitz kernel estimates -/

private lemma continuous_of_abs_sub_le {f : ℝ → ℝ} {C : ℝ}
    (hLip : ∀ x y, |f x - f y| ≤ C * |x - y|) : Continuous f := by
  have hC : 0 ≤ C := by
    have h := hLip 1 0
    simp only [sub_zero, abs_one, mul_one] at h
    exact (abs_nonneg _).trans h
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε / (C + 1), by positivity, fun y hy ↦ ?_⟩
  rw [Real.dist_eq] at hy ⊢
  by_cases hC0 : C = 0
  · calc |f y - f x| ≤ C * |y - x| := hLip y x
      _ = 0 := by simp [hC0]
      _ < ε := hε
  · calc |f y - f x| ≤ C * |y - x| := hLip y x
      _ < C * (ε / (C + 1)) := mul_lt_mul_of_pos_left hy (lt_of_le_of_ne hC (Ne.symm hC0))
      _ = (C / (C + 1)) * ε := by ring
      _ ≤ 1 * ε := mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr (by linarith)) hε.le
      _ = ε := one_mul ε

private lemma lip_nonneg {f : ℝ → ℝ} {C : ℝ} (hLip : ∀ x y, |f x - f y| ≤ C * |x - y|) :
    0 ≤ C := by
  have h := hLip 1 0
  simp only [sub_zero, abs_one, mul_one] at h
  exact (abs_nonneg _).trans h

private lemma intervalIntegrable_uIcc_Ioi {x₀ η : ℝ} (hx₀ : 0 < x₀) (hη : 0 < η)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Ioi 0)) : IntervalIntegrable f volume x₀ η := by
  refine (hf.mono fun v hv ↦ ?_).intervalIntegrable
  rcases Set.mem_uIcc.mp hv with ⟨hv1, _⟩ | ⟨hv1, _⟩
  · exact lt_of_lt_of_le hx₀ hv1
  · exact lt_of_lt_of_le hη hv1

private lemma continuousOn_primitive_Ioi {x₀ : ℝ} (hx₀ : 0 < x₀) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ioi 0)) : ContinuousOn (fun τ ↦ ∫ v in x₀..τ, f v) (Set.Ioi 0) :=
  fun η hη ↦ (intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_uIcc_Ioi hx₀ hη hf)
    (hf.stronglyMeasurableAtFilter isOpen_Ioi η hη)
    (hf.continuousAt (Ioi_mem_nhds hη))).continuousAt.continuousWithinAt

private lemma intervalIntegrable_inv_sq_Icc {ξ η : ℝ} (hξ : 0 < ξ) (hξη : ξ ≤ η) :
    IntervalIntegrable (fun v : ℝ ↦ (v ^ 2)⁻¹) volume ξ η := by
  refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le hξη]
  exact (continuousOn_pow 2).inv₀ fun v hv ↦ pow_ne_zero 2 (hξ.trans_le hv.1).ne'

private lemma integral_inv_sq_mul_le_half_sq {ξ η : ℝ} (hξ : 0 < ξ) (hξη : ξ ≤ η) :
    ∫ v in ξ..η, (v ^ 2)⁻¹ * ∫ s in ξ..v, (s ^ 2)⁻¹ ≤ 1 / (2 * ξ ^ 2) := by
  rw [integral_double_inv_sq hξ (hξ.trans_le hξη)]
  have hdiff_nn : 0 ≤ 1 / ξ - 1 / η := sub_nonneg.mpr (one_div_le_one_div_of_le hξ hξη)
  have hdiff_le : 1 / ξ - 1 / η ≤ 1 / ξ := by linarith [one_div_pos.mpr (hξ.trans_le hξη)]
  calc (1 / ξ - 1 / η) ^ 2 / 2 ≤ (1 / ξ) ^ 2 / 2 :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ hdiff_nn hdiff_le 2) zero_le_two
    _ = 1 / (2 * ξ ^ 2) := by ring

private lemma integE2_congr_Icc {a : ℝ} {N₂ L₂ : ℝ → ℝ} {s v : ℝ} {u₂ v₂ : ℝ → ℝ}
    (huv : ∀ x ∈ Set.Icc s v, u₂ x = v₂ x) {η : ℝ} (hη : η ∈ Set.Icc s v) :
    integE2 a N₂ L₂ s u₂ η = integE2 a N₂ L₂ s v₂ η := by
  rw [integE2_def, integE2_def]; congr 2
  refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  rw [Set.uIcc_of_le hη.1] at hτ; rw [huv τ ⟨hτ.1, hτ.2.trans hη.2⟩]

private lemma intervalIntegrable_chi2_Icc {a L_m : ℝ} {N₂ L₂ : ℝ → ℝ} {s v : ℝ} {u₂ : ℝ → ℝ}
    (hs : 0 < s) (hsv : s ≤ v) (hLm : 0 < L_m) (hL₂ : ∀ x, L_m ≤ L₂ x)
    (hu₂ : ContinuousOn u₂ (Set.Icc s v)) (hcN₂ : Continuous N₂) (hcL₂ : Continuous L₂) :
    IntervalIntegrable (fun t ↦ integE2 a N₂ L₂ s u₂ t / (t ^ 2 * L₂ (u₂ t))) volume s v := by
  have hLpos : ∀ x, 0 < L₂ x := fun x ↦ hLm.trans_le (hL₂ x)
  let uExt := Set.IccExtend hsv ((Set.Icc s v).domRestrict u₂)
  have hc_uExt : Continuous uExt := (continuousOn_iff_continuous_domRestrict.mp hu₂).Icc_extend'
  have hc_chi_ext : ContinuousOn (fun t ↦ integE2 a N₂ L₂ s uExt t / (t ^ 2 * L₂ (uExt t)))
      (Set.Icc s v) :=
    ((continuousOn_integE2_of_continuous hs hc_uExt hcN₂ hcL₂ hLpos).mono
      fun t (ht : t ∈ Set.Icc s v) ↦ hs.trans_le ht.1).div
      ((continuousOn_pow 2).mul (hcL₂.comp hc_uExt).continuousOn)
      fun t ht ↦ mul_ne_zero (pow_ne_zero 2 (hs.trans_le ht.1).ne') (hLpos _).ne'
  refine (hc_chi_ext.intervalIntegrable_of_Icc (μ := volume) hsv).congr fun t ht ↦ ?_
  rw [Set.uIoc_of_le hsv] at ht
  have htm : t ∈ Set.Icc s v := ⟨ht.1.le, ht.2⟩
  have heq : ∀ x ∈ Set.Icc s v, uExt x = u₂ x := fun x hx ↦
    Set.IccExtend_of_mem hsv ((Set.Icc s v).domRestrict u₂) hx
  change integE2 a N₂ L₂ s uExt t / (t ^ 2 * L₂ (uExt t)) = _
  rw [heq t htm, integE2_congr_Icc heq htm]

private lemma intervalIntegrable_exp_neg_sq_div_sq_Icc {a N L ξ η : ℝ} (hξ : 0 < ξ)
    (hξη : ξ ≤ η) :
    IntervalIntegrable (fun v ↦ Real.exp (-a ^ 2 * (N / L) * v ^ 2) / v ^ 2) volume ξ η := by
  refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le hξη]
  exact (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))).continuousOn.div
    (continuousOn_pow 2) fun v hv ↦ pow_ne_zero 2 (hξ.trans_le hv.1).ne'

private lemma integE2_le_exp_of_ge {a N_m L_M L_m : ℝ} {N₂ L₂ : ℝ → ℝ} {ξ η : ℝ}
    {u₂ : ℝ → ℝ} (hξ : 0 ≤ ξ) (hξη : ξ ≤ η) (hLm : 0 < L_m) (hNm : 0 ≤ N_m)
    (hL₂ : ∀ x, L_m ≤ L₂ x ∧ L₂ x ≤ L_M) (hN₂ : ∀ x, N_m ≤ N₂ x)
    (hu₂ : ContinuousOn u₂ (Set.Icc ξ η)) (hcN₂ : Continuous N₂) (hcL₂ : Continuous L₂) :
    integE2 a N₂ L₂ ξ u₂ η ≤ Real.exp (-a ^ 2 * (N_m / L_M) * (η ^ 2 - ξ ^ 2)) := by
  have hLpos : ∀ x, 0 < L₂ x := fun x ↦ hLm.trans_le (hL₂ x).1
  have hi := (continuousOn_id.mul ((hcN₂.comp_continuousOn hu₂).div (hcL₂.comp_continuousOn hu₂)
    fun _ _ ↦ (hLpos _).ne')).intervalIntegrable_of_Icc (μ := volume) hξη
  have hi_lo : IntervalIntegrable (fun v : ℝ ↦ v * (N_m / L_M)) volume ξ η :=
    (continuous_id.mul continuous_const).intervalIntegrable ξ η
  have h_lo : (η ^ 2 - ξ ^ 2) / 2 * (N_m / L_M) ≤ ∫ v in ξ..η, v * (N₂ (u₂ v) / L₂ (u₂ v)) := by
    rw [← integral_id, ← intervalIntegral.integral_mul_const]
    exact intervalIntegral.integral_mono_on hξη hi_lo hi fun v hv ↦
      mul_le_mul_of_nonneg_left (div_le_div₀ (hNm.trans (hN₂ _)) (hN₂ _) (hLpos _) (hL₂ _).2)
        (hξ.trans hv.1)
  rw [integE2_def, Real.exp_le_exp]
  have ha2 : 0 ≤ 2 * a ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h_lo ha2]

/-- Two-sided exponential bounds on `StefanJoule.integE2` over `[ξ, η]`. -/
theorem integE2_bounds {a N_m N_M L_m L_M : ℝ} {N₂ L₂ : ℝ → ℝ} {ξ η : ℝ} {u₂ : ℝ → ℝ}
    (hξ : 0 ≤ ξ) (hξη : ξ ≤ η) (hLm : 0 < L_m) (hNm : 0 ≤ N_m)
    (hL₂ : ∀ x, L_m ≤ L₂ x ∧ L₂ x ≤ L_M) (hN₂ : ∀ x, N_m ≤ N₂ x ∧ N₂ x ≤ N_M)
    (hu₂ : ContinuousOn u₂ (Set.Icc ξ η)) (hcN₂ : Continuous N₂) (hcL₂ : Continuous L₂) :
    Real.exp (-a ^ 2 * (N_M / L_m) * (η ^ 2 - ξ ^ 2)) ≤ integE2 a N₂ L₂ ξ u₂ η ∧
      integE2 a N₂ L₂ ξ u₂ η ≤ Real.exp (-a ^ 2 * (N_m / L_M) * (η ^ 2 - ξ ^ 2)) := by
  have hLpos : ∀ x, 0 < L₂ x := fun x ↦ hLm.trans_le (hL₂ x).1
  have hNM : 0 ≤ N_M := hNm.trans ((hN₂ 0).1.trans (hN₂ 0).2)
  have hi := (continuousOn_id.mul ((hcN₂.comp_continuousOn hu₂).div (hcL₂.comp_continuousOn hu₂)
    fun _ _ ↦ (hLpos _).ne')).intervalIntegrable_of_Icc (μ := volume) hξη
  have hi_hi : IntervalIntegrable (fun v : ℝ ↦ v * (N_M / L_m)) volume ξ η :=
    (continuous_id.mul continuous_const).intervalIntegrable ξ η
  have h_hi : ∫ v in ξ..η, v * (N₂ (u₂ v) / L₂ (u₂ v)) ≤ (η ^ 2 - ξ ^ 2) / 2 * (N_M / L_m) := by
    rw [← integral_id, ← intervalIntegral.integral_mul_const]
    exact intervalIntegral.integral_mono_on hξη hi hi_hi fun v hv ↦
      mul_le_mul_of_nonneg_left (div_le_div₀ hNM (hN₂ _).2 hLm (hL₂ _).1) (hξ.trans hv.1)
  refine ⟨?_, integE2_le_exp_of_ge hξ hξη hLm hNm hL₂ (fun x ↦ (hN₂ x).1) hu₂ hcN₂ hcL₂⟩
  rw [integE2_def, Real.exp_le_exp]
  have ha2 : 0 ≤ 2 * a ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h_hi ha2]

private lemma integE2_le_one_on {a L_m : ℝ} {N₂ L₂ : ℝ → ℝ} {s v : ℝ} {u₂ : ℝ → ℝ}
    (hs : 0 ≤ s) (hsv : s ≤ v) (hLm : 0 < L_m) (hL₂ : ∀ x, L_m ≤ L₂ x) (hN₂ : ∀ x, 0 ≤ N₂ x) :
    integE2 a N₂ L₂ s u₂ v ≤ 1 := by
  rw [integE2_def, Real.exp_le_one_iff]
  have hint : 0 ≤ ∫ τ in s..v, τ * (N₂ (u₂ τ) / L₂ (u₂ τ)) :=
    intervalIntegral.integral_nonneg hsv fun τ hτ ↦
      mul_nonneg (hs.trans hτ.1) (div_nonneg (hN₂ _) (hLm.trans_le (hL₂ _)).le)
  exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg a]) hint

private lemma integE2_div_integE2_eq {a L_m : ℝ} {N₂ L₂ : ℝ → ℝ} {ξ s v : ℝ} {u₂ : ℝ → ℝ}
    (hξs : ξ ≤ s) (hsv : s ≤ v) (hLm : 0 < L_m) (hL₂ : ∀ x, L_m ≤ L₂ x)
    (hu₂ : ContinuousOn u₂ (Set.Icc ξ v)) (hcN₂ : Continuous N₂) (hcL₂ : Continuous L₂) :
    integE2 a N₂ L₂ ξ u₂ v / integE2 a N₂ L₂ ξ u₂ s = integE2 a N₂ L₂ s u₂ v := by
  have hLpos : ∀ x, 0 < L₂ x := fun x ↦ hLm.trans_le (hL₂ x)
  have hf : ContinuousOn (fun τ ↦ τ * (N₂ (u₂ τ) / L₂ (u₂ τ))) (Set.Icc ξ v) :=
    continuousOn_id.mul ((hcN₂.comp_continuousOn hu₂).div (hcL₂.comp_continuousOn hu₂)
      fun _ _ ↦ (hLpos _).ne')
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    ((hf.mono (Set.Icc_subset_Icc_right hsv)).intervalIntegrable_of_Icc (μ := volume) hξs)
    ((hf.mono (Set.Icc_subset_Icc_left hξs)).intervalIntegrable_of_Icc (μ := volume) hsv)
  rw [integE2_def, integE2_def, integE2_def, ← Real.exp_sub]
  congr 1; rw [← hsplit]; ring

private lemma tendsto_exp_mul_int_inv_sq {a N L M ξ : ℝ} (ha : 0 < a) (hN : 0 < N)
    (hL : 0 < L) (hξ : 0 < ξ) :
    Filter.Tendsto (fun η : ℝ ↦ (Real.exp (a ^ 2 * (N / L) * ξ ^ 2) / M) *
        ∫ v in ξ..η, Real.exp (-a ^ 2 * (N / L) * v ^ 2) / v ^ 2) Filter.atTop
      (𝓝 ((1 - gaussianRatio (a * ξ * √(N / L))) / (M * ξ))) := by
  have h1 := (intervalIntegral_tendsto_integral_Ioi ξ
    (integrableOn_exp_neg_sq_div_sq_Ioi a hN.le hL.le hξ) Filter.tendsto_id).const_mul
    (Real.exp (a ^ 2 * (N / L) * ξ ^ 2) / M)
  rw [integral_Ioi_exp_neg_sq_div_sq ha hN hL hξ] at h1
  have hexp1 : Real.exp (a ^ 2 * (N / L) * ξ ^ 2) * Real.exp (-a ^ 2 * (N / L) * ξ ^ 2) = 1 := by
    rw [← Real.exp_add, show a ^ 2 * (N / L) * ξ ^ 2 + -a ^ 2 * (N / L) * ξ ^ 2 = 0 by ring,
      Real.exp_zero]
  have heq : Real.exp (a ^ 2 * (N / L) * ξ ^ 2) / M *
      ((Real.exp (-a ^ 2 * (N / L) * ξ ^ 2) / ξ) * (1 - gaussianRatio (a * ξ * √(N / L)))) =
      (1 - gaussianRatio (a * ξ * √(N / L))) / (M * ξ) := by
    calc _ = (Real.exp (a ^ 2 * (N / L) * ξ ^ 2) * Real.exp (-a ^ 2 * (N / L) * ξ ^ 2)) *
            (1 - gaussianRatio (a * ξ * √(N / L))) / (M * ξ) := by ring
      _ = _ := by rw [hexp1, one_mul]
  rwa [heq] at h1

/-- Two-sided `StefanJoule.auxH` bounds and inverse bound on `StefanJoule.chi2` over `[ξ, η]`. -/
theorem chi2_bounds {a N_m N_M L_m L_M : ℝ} {N₂ L₂ : ℝ → ℝ} {ξ η : ℝ} {u₂ : ℝ → ℝ}
    (ha : 0 < a) (hξ : 0 < ξ) (hξη : ξ ≤ η) (hLm : 0 < L_m) (hNm : 0 < N_m)
    (hL₂ : ∀ x, L_m ≤ L₂ x ∧ L₂ x ≤ L_M) (hN₂ : ∀ x, N_m ≤ N₂ x ∧ N₂ x ≤ N_M)
    (hu₂ : ContinuousOn u₂ (Set.Icc ξ η)) (hcN₂ : Continuous N₂) (hcL₂ : Continuous L₂) :
    (a * Real.exp (a ^ 2 * (N_M / L_m) * ξ ^ 2) / L_M) * √(N_M / L_m) * auxH a η N_M L_m ξ ≤
        chi2 a N₂ L₂ ξ u₂ η ∧
      chi2 a N₂ L₂ ξ u₂ η ≤
        (a * Real.exp (a ^ 2 * (N_m / L_M) * ξ ^ 2) / L_m) * √(N_m / L_M) * auxH a η N_m L_M ξ ∧
      (a * Real.exp (a ^ 2 * (N_m / L_M) * ξ ^ 2) / L_m) * √(N_m / L_M) * auxH a η N_m L_M ξ ≤
        (1 / L_m) * (1 / ξ - 1 / η) := by
  have hLM : 0 < L_M := hLm.trans_le ((hL₂ 0).1.trans (hL₂ 0).2)
  have hNM : 0 < N_M := hNm.trans_le ((hN₂ 0).1.trans (hN₂ 0).2)
  have hLpos : ∀ x, 0 < L₂ x := fun x ↦ hLm.trans_le (hL₂ x).1
  have hi_chi := intervalIntegrable_chi2_Icc hξ hξη hLm (fun x ↦ (hL₂ x).1) hu₂ hcN₂ hcL₂ (a := a)
  have hlo : (a * Real.exp (a ^ 2 * (N_M / L_m) * ξ ^ 2) / L_M) * √(N_M / L_m) *
      auxH a η N_M L_m ξ ≤ chi2 a N₂ L₂ ξ u₂ η := by
    rw [show (a * Real.exp (a ^ 2 * (N_M / L_m) * ξ ^ 2) / L_M) * √(N_M / L_m) *
          auxH a η N_M L_m ξ =
        (Real.exp (a ^ 2 * (N_M / L_m) * ξ ^ 2) / L_M) *
          (a * √(N_M / L_m) * auxH a η N_M L_m ξ) by ring,
      ← integral_exp_neg_sq_div_sq ha hNM hLm hξ hξη,
      ← intervalIntegral.integral_const_mul, chi2_def]
    refine intervalIntegral.integral_mono_on hξη
      ((intervalIntegrable_exp_neg_sq_div_sq_Icc hξ hξη (a := a) (N := N_M)
        (L := L_m)).const_mul _) hi_chi fun v hv ↦ ?_
    have hEb := (integE2_bounds hξ.le hv.1 hLm hNm.le hL₂ hN₂
      (hu₂.mono (Set.Icc_subset_Icc_right hv.2)) hcN₂ hcL₂ (a := a)).1
    calc Real.exp (a ^ 2 * (N_M / L_m) * ξ ^ 2) / L_M *
          (Real.exp (-a ^ 2 * (N_M / L_m) * v ^ 2) / v ^ 2)
        = (Real.exp (a ^ 2 * (N_M / L_m) * ξ ^ 2) *
            Real.exp (-a ^ 2 * (N_M / L_m) * v ^ 2)) / (v ^ 2 * L_M) := by ring
      _ = Real.exp (-a ^ 2 * (N_M / L_m) * (v ^ 2 - ξ ^ 2)) / (v ^ 2 * L_M) := by
            rw [← Real.exp_add]; congr 2; ring
      _ ≤ integE2 a N₂ L₂ ξ u₂ v / (v ^ 2 * L₂ (u₂ v)) :=
            div_le_div₀ (Real.exp_pos _).le hEb
              (mul_pos (sq_pos_of_pos (hξ.trans_le hv.1)) (hLpos _))
              (mul_le_mul_of_nonneg_left (hL₂ _).2 (sq_nonneg v))
  have hhi : chi2 a N₂ L₂ ξ u₂ η ≤ (a * Real.exp (a ^ 2 * (N_m / L_M) * ξ ^ 2) / L_m) *
      √(N_m / L_M) * auxH a η N_m L_M ξ := by
    rw [show (a * Real.exp (a ^ 2 * (N_m / L_M) * ξ ^ 2) / L_m) * √(N_m / L_M) *
          auxH a η N_m L_M ξ =
        (Real.exp (a ^ 2 * (N_m / L_M) * ξ ^ 2) / L_m) *
          (a * √(N_m / L_M) * auxH a η N_m L_M ξ) by ring,
      ← integral_exp_neg_sq_div_sq ha hNm hLM hξ hξη,
      ← intervalIntegral.integral_const_mul, chi2_def]
    refine intervalIntegral.integral_mono_on hξη hi_chi
      ((intervalIntegrable_exp_neg_sq_div_sq_Icc hξ hξη (a := a) (N := N_m)
        (L := L_M)).const_mul _) fun v hv ↦ ?_
    have hEb := (integE2_bounds hξ.le hv.1 hLm hNm.le hL₂ hN₂
      (hu₂.mono (Set.Icc_subset_Icc_right hv.2)) hcN₂ hcL₂ (a := a)).2
    calc integE2 a N₂ L₂ ξ u₂ v / (v ^ 2 * L₂ (u₂ v))
        ≤ Real.exp (-a ^ 2 * (N_m / L_M) * (v ^ 2 - ξ ^ 2)) / (v ^ 2 * L_m) :=
            div_le_div₀ (Real.exp_pos _).le hEb
              (mul_pos (sq_pos_of_pos (hξ.trans_le hv.1)) hLm)
              (mul_le_mul_of_nonneg_left (hL₂ _).1 (sq_nonneg v))
      _ = (Real.exp (a ^ 2 * (N_m / L_M) * ξ ^ 2) *
            Real.exp (-a ^ 2 * (N_m / L_M) * v ^ 2)) / (v ^ 2 * L_m) := by
            rw [← Real.exp_add]; congr 2; ring
      _ = Real.exp (a ^ 2 * (N_m / L_M) * ξ ^ 2) / L_m *
            (Real.exp (-a ^ 2 * (N_m / L_M) * v ^ 2) / v ^ 2) := by ring
  have hinv : (a * Real.exp (a ^ 2 * (N_m / L_M) * ξ ^ 2) / L_m) * √(N_m / L_M) *
      auxH a η N_m L_M ξ ≤ (1 / L_m) * (1 / ξ - 1 / η) := by
    have hmul := mul_le_mul_of_nonneg_left (mul_auxH_le_sub_inv ha hNm hLM hξ hξη (η := η))
      (show 0 ≤ Real.exp (a ^ 2 * (N_m / L_M) * ξ ^ 2) / L_m by positivity)
    refine le_of_eq_of_le (by ring) (hmul.trans_eq ?_)
    have hexp1 : Real.exp (a ^ 2 * (N_m / L_M) * ξ ^ 2) *
        Real.exp (-a ^ 2 * (N_m / L_M) * ξ ^ 2) = 1 := by
      rw [← Real.exp_add, show a ^ 2 * (N_m / L_M) * ξ ^ 2 +
        -a ^ 2 * (N_m / L_M) * ξ ^ 2 = 0 by ring, Real.exp_zero]
    calc _ = (Real.exp (a ^ 2 * (N_m / L_M) * ξ ^ 2) *
            Real.exp (-a ^ 2 * (N_m / L_M) * ξ ^ 2)) / L_m * (1 / ξ - 1 / η) := by ring
      _ = _ := by rw [hexp1]
  exact ⟨hlo, hhi, hinv⟩

/-- Lower bound for `chi2Inf` in terms of `gaussianRatio`. -/
theorem chi2Inf_ge {a N_M L_m L_M : ℝ} {N₂ L₂ : ℝ → ℝ} {ξ : ℝ} {u₂ : ℝ → ℝ}
    (ha : 0 < a) (hξ : 0 < ξ) (hLm : 0 < L_m) (hNM : 0 < N_M)
    (hL₂ : ∀ x, L_m ≤ L₂ x ∧ L₂ x ≤ L_M) (hN₂ : ∀ x, 0 ≤ N₂ x ∧ N₂ x ≤ N_M)
    (hu₂ : ContinuousOn u₂ (Set.Ici ξ)) (hcN₂ : Continuous N₂) (hcL₂ : Continuous L₂) :
    (1 - gaussianRatio (a * ξ * √(N_M / L_m))) / (L_M * ξ) ≤ chi2Inf a N₂ L₂ ξ u₂ := by
  have hLpos : ∀ x, 0 < L₂ x := fun x ↦ hLm.trans_le (hL₂ x).1
  refine le_of_tendsto_of_tendsto
    (tendsto_exp_mul_int_inv_sq (M := L_M) ha hNM hLm hξ)
    (tendsto_chi2_atTop hξ hLm (fun x ↦ (hL₂ x).1) (fun x ↦ (hN₂ x).1) hu₂ hcN₂ hcL₂ (a := a)) ?_
  filter_upwards [Filter.eventually_ge_atTop ξ] with η hξη
  have hi_chi := intervalIntegrable_chi2_Icc hξ hξη hLm (fun x ↦ (hL₂ x).1)
    (hu₂.mono Set.Icc_subset_Ici_self) hcN₂ hcL₂ (a := a)
  rw [← intervalIntegral.integral_const_mul, chi2_def]
  refine intervalIntegral.integral_mono_on hξη
    ((intervalIntegrable_exp_neg_sq_div_sq_Icc hξ hξη (a := a) (N := N_M)
      (L := L_m)).const_mul _) hi_chi fun v hv ↦ ?_
  have hEb := (integE2_bounds hξ.le hv.1 hLm le_rfl hL₂ hN₂
    (hu₂.mono Set.Icc_subset_Ici_self) hcN₂ hcL₂ (a := a)).1
  calc Real.exp (a ^ 2 * (N_M / L_m) * ξ ^ 2) / L_M *
        (Real.exp (-a ^ 2 * (N_M / L_m) * v ^ 2) / v ^ 2)
      = (Real.exp (a ^ 2 * (N_M / L_m) * ξ ^ 2) *
          Real.exp (-a ^ 2 * (N_M / L_m) * v ^ 2)) / (v ^ 2 * L_M) := by ring
    _ = Real.exp (-a ^ 2 * (N_M / L_m) * (v ^ 2 - ξ ^ 2)) / (v ^ 2 * L_M) := by
          rw [← Real.exp_add]; congr 2; ring
    _ ≤ integE2 a N₂ L₂ ξ u₂ v / (v ^ 2 * L₂ (u₂ v)) :=
          div_le_div₀ (Real.exp_pos _).le hEb
            (mul_pos (sq_pos_of_pos (hξ.trans_le hv.1)) (hLpos _))
            (mul_le_mul_of_nonneg_left (hL₂ _).2 (sq_nonneg v))

/-- Upper bound for `chi2Inf` in terms of `gaussianRatio`. -/
theorem chi2Inf_le {a N_m L_m L_M : ℝ} {N₂ L₂ : ℝ → ℝ} {ξ : ℝ} {u₂ : ℝ → ℝ}
    (ha : 0 < a) (hξ : 0 < ξ) (hLm : 0 < L_m) (hNm : 0 < N_m)
    (hL₂ : ∀ x, L_m ≤ L₂ x ∧ L₂ x ≤ L_M) (hN₂ : ∀ x, N_m ≤ N₂ x)
    (hu₂ : ContinuousOn u₂ (Set.Ici ξ)) (hcN₂ : Continuous N₂) (hcL₂ : Continuous L₂) :
    chi2Inf a N₂ L₂ ξ u₂ ≤ (1 - gaussianRatio (a * ξ * √(N_m / L_M))) / (L_m * ξ) := by
  have hLM : 0 < L_M := hLm.trans_le ((hL₂ 0).1.trans (hL₂ 0).2)
  refine le_of_tendsto_of_tendsto
    (tendsto_chi2_atTop hξ hLm (fun x ↦ (hL₂ x).1) (fun x ↦ hNm.le.trans (hN₂ x))
      hu₂ hcN₂ hcL₂ (a := a))
    (tendsto_exp_mul_int_inv_sq (M := L_m) ha hNm hLM hξ) ?_
  filter_upwards [Filter.eventually_ge_atTop ξ] with η hξη
  have hi_chi := intervalIntegrable_chi2_Icc hξ hξη hLm (fun x ↦ (hL₂ x).1)
    (hu₂.mono Set.Icc_subset_Ici_self) hcN₂ hcL₂ (a := a)
  rw [← intervalIntegral.integral_const_mul, chi2_def]
  refine intervalIntegral.integral_mono_on hξη hi_chi
    ((intervalIntegrable_exp_neg_sq_div_sq_Icc hξ hξη (a := a) (N := N_m)
      (L := L_M)).const_mul _) fun v hv ↦ ?_
  have hEb := integE2_le_exp_of_ge hξ.le hv.1 hLm hNm.le hL₂ hN₂
    (hu₂.mono Set.Icc_subset_Ici_self) hcN₂ hcL₂ (a := a)
  calc integE2 a N₂ L₂ ξ u₂ v / (v ^ 2 * L₂ (u₂ v))
      ≤ Real.exp (-a ^ 2 * (N_m / L_M) * (v ^ 2 - ξ ^ 2)) / (v ^ 2 * L_m) :=
          div_le_div₀ (Real.exp_pos _).le hEb
            (mul_pos (sq_pos_of_pos (hξ.trans_le hv.1)) hLm)
            (mul_le_mul_of_nonneg_left (hL₂ _).1 (sq_nonneg v))
    _ = (Real.exp (a ^ 2 * (N_m / L_M) * ξ ^ 2) *
          Real.exp (-a ^ 2 * (N_m / L_M) * v ^ 2)) / (v ^ 2 * L_m) := by
          rw [← Real.exp_add]; congr 2; ring
    _ = Real.exp (a ^ 2 * (N_m / L_M) * ξ ^ 2) / L_m *
          (Real.exp (-a ^ 2 * (N_m / L_M) * v ^ 2) / v ^ 2) := by ring

/-- Crude inverse bound `chi2Inf ... ≤ 1 / (L_m * ξ)`. -/
theorem chi2Inf_le_inv {a L_m : ℝ} {N₂ L₂ : ℝ → ℝ} {ξ : ℝ} {u₂ : ℝ → ℝ}
    (hξ : 0 < ξ) (hLm : 0 < L_m) (hL₂ : ∀ x, L_m ≤ L₂ x) (hN₂ : ∀ x, 0 ≤ N₂ x)
    (hu₂ : ContinuousOn u₂ (Set.Ici ξ)) (hcN₂ : Continuous N₂) (hcL₂ : Continuous L₂) :
    chi2Inf a N₂ L₂ ξ u₂ ≤ 1 / (L_m * ξ) := by
  have hlim_hi : Filter.Tendsto (fun η : ℝ ↦ (1 / L_m) * (1 / ξ - 1 / η)) Filter.atTop
      (𝓝 (1 / (L_m * ξ))) := by
    have hinv : Filter.Tendsto (fun η : ℝ ↦ 1 / η) Filter.atTop (𝓝 0) := by
      simpa [one_div] using
        (tendsto_inv_atTop_zero : Filter.Tendsto Inv.inv Filter.atTop (𝓝 (0 : ℝ)))
    have hlim := ((tendsto_const_nhds (x := 1 / ξ)).sub hinv).const_mul (1 / L_m)
    rwa [show (1 / L_m) * (1 / ξ - 0) = 1 / (L_m * ξ) by ring] at hlim
  refine le_of_tendsto_of_tendsto
    (tendsto_chi2_atTop hξ hLm hL₂ hN₂ hu₂ hcN₂ hcL₂ (a := a)) hlim_hi ?_
  filter_upwards [Filter.eventually_ge_atTop ξ] with η hξη
  have hi_chi := intervalIntegrable_chi2_Icc hξ hξη hLm hL₂
    (hu₂.mono Set.Icc_subset_Ici_self) hcN₂ hcL₂ (a := a)
  have h_le : chi2 a N₂ L₂ ξ u₂ η ≤ ∫ v in ξ..η, (1 / L_m) * (v ^ 2)⁻¹ := by
    rw [chi2_def]
    refine intervalIntegral.integral_mono_on hξη hi_chi
      ((intervalIntegrable_inv_sq_Icc hξ hξη).const_mul _) fun v hv ↦ ?_
    calc integE2 a N₂ L₂ ξ u₂ v / (v ^ 2 * L₂ (u₂ v))
        ≤ 1 / (v ^ 2 * L_m) := div_le_div₀ zero_le_one
            (integE2_le_one_on hξ.le hv.1 hLm hL₂ hN₂)
            (mul_pos (sq_pos_of_pos (hξ.trans_le hv.1)) hLm)
            (mul_le_mul_of_nonneg_left (hL₂ _) (sq_nonneg v))
      _ = (1 / L_m) * (v ^ 2)⁻¹ := by ring
  refine h_le.trans_eq ?_
  rw [intervalIntegral.integral_const_mul, integral_inv_sq hξ (hξ.trans_le hξη)]

private lemma intervalIntegrable_phi2_Icc {a L_m : ℝ} {N₂ L₂ K₂ : ℝ → ℝ} {ξ η : ℝ}
    {u₂ : ℝ → ℝ} (hξ : 0 < ξ) (hξη : ξ ≤ η) (hLm : 0 < L_m) (hL₂ : ∀ x, L_m ≤ L₂ x)
    (hu₂ : ContinuousOn u₂ (Set.Icc ξ η)) (hcN₂ : Continuous N₂) (hcL₂ : Continuous L₂)
    (hcK₂ : Continuous K₂) :
    IntervalIntegrable (fun v ↦ integE2 a N₂ L₂ ξ u₂ v / (v ^ 2 * L₂ (u₂ v)) *
      ∫ s in ξ..v, K₂ (u₂ s) / (s ^ 2 * integE2 a N₂ L₂ ξ u₂ s)) volume ξ η := by
  have hLpos : ∀ x, 0 < L₂ x := fun x ↦ hLm.trans_le (hL₂ x)
  let uExt := Set.IccExtend hξη ((Set.Icc ξ η).domRestrict u₂)
  have hc_uExt : Continuous uExt := (continuousOn_iff_continuous_domRestrict.mp hu₂).Icc_extend'
  have hcE : ContinuousOn (integE2 a N₂ L₂ ξ uExt) (Set.Icc ξ η) :=
    (continuousOn_integE2_of_continuous hξ hc_uExt hcN₂ hcL₂ hLpos).mono
      fun _ (hv : _ ∈ Set.Icc ξ η) ↦ hξ.trans_le hv.1
  have hc_inner : ContinuousOn (fun v ↦ ∫ s in ξ..v, K₂ (uExt s) /
      (s ^ 2 * integE2 a N₂ L₂ ξ uExt s)) (Set.Icc ξ η) := by
    have hf : ContinuousOn (fun s ↦ K₂ (uExt s) / (s ^ 2 * integE2 a N₂ L₂ ξ uExt s))
        (Set.Ioi 0) :=
      (hcK₂.comp hc_uExt).continuousOn.div
        ((continuousOn_pow 2).mul (continuousOn_integE2_of_continuous hξ hc_uExt hcN₂ hcL₂ hLpos))
        fun _ hs ↦ mul_ne_zero (pow_ne_zero 2 (ne_of_gt hs)) (integE2_pos _ _ _ _ _ _).ne'
    exact (continuousOn_primitive_Ioi hξ hf).mono fun _ hv ↦ hξ.trans_le hv.1
  have hc_ext : ContinuousOn (fun v ↦ integE2 a N₂ L₂ ξ uExt v / (v ^ 2 * L₂ (uExt v)) *
      ∫ s in ξ..v, K₂ (uExt s) / (s ^ 2 * integE2 a N₂ L₂ ξ uExt s)) (Set.Icc ξ η) :=
    (hcE.div ((continuousOn_pow 2).mul (hcL₂.comp hc_uExt).continuousOn)
      fun v hv ↦ mul_ne_zero (pow_ne_zero 2 (hξ.trans_le hv.1).ne') (hLpos _).ne').mul hc_inner
  refine (hc_ext.intervalIntegrable_of_Icc (μ := volume) hξη).congr fun v hv ↦ ?_
  rw [Set.uIoc_of_le hξη] at hv
  have hvm : v ∈ Set.Icc ξ η := ⟨hv.1.le, hv.2⟩
  have heq : ∀ x ∈ Set.Icc ξ η, uExt x = u₂ x := fun x hx ↦
    Set.IccExtend_of_mem hξη ((Set.Icc ξ η).domRestrict u₂) hx
  change integE2 a N₂ L₂ ξ uExt v / (v ^ 2 * L₂ (uExt v)) *
      ∫ s in ξ..v, K₂ (uExt s) / (s ^ 2 * integE2 a N₂ L₂ ξ uExt s) = _
  rw [heq v hvm, integE2_congr_Icc heq hvm]
  congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le hvm.1] at hs
  have hsm : s ∈ Set.Icc ξ η := ⟨hs.1, hs.2.trans hvm.2⟩
  rw [heq s hsm, integE2_congr_Icc heq hsm]

private lemma intervalIntegrable_double_inv_sq {ξ η : ℝ} (hξ : 0 < ξ) (hξη : ξ ≤ η) :
    IntervalIntegrable (fun v : ℝ ↦ (v ^ 2)⁻¹ * ∫ s in ξ..v, (s ^ 2)⁻¹) volume ξ η := by
  refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le hξη]
  have h1 : ContinuousOn (fun v : ℝ ↦ (v ^ 2)⁻¹) (Set.Icc ξ η) :=
    (continuousOn_pow 2).inv₀ fun v hv ↦ pow_ne_zero 2 (hξ.trans_le hv.1).ne'
  have h2 : ContinuousOn (fun v : ℝ ↦ ∫ s in ξ..v, (s ^ 2)⁻¹) (Set.Ioi 0) :=
    continuousOn_primitive_Ioi hξ
      ((continuousOn_pow 2).inv₀ fun s (hs : s ∈ Set.Ioi 0) ↦ pow_ne_zero 2 hs.ne')
  exact h1.mul (h2.mono fun _ hv ↦ hξ.trans_le hv.1)

/-- Uniform upper bound on `StefanJoule.phi2` over `[ξ, η]`. -/
theorem phi2_le {a k K_M L_m : ℝ} {N₂ L₂ K₂ : ℝ → ℝ} {ξ η : ℝ} {u₂ : ℝ → ℝ}
    (hξ : 0 < ξ) (hξη : ξ ≤ η) (hLm : 0 < L_m)
    (hL₂ : ∀ x, L_m ≤ L₂ x) (hN₂ : ∀ x, 0 ≤ N₂ x) (hK₂ : ∀ x, 0 ≤ K₂ x ∧ K₂ x ≤ K_M)
    (hu₂ : ContinuousOn u₂ (Set.Icc ξ η)) (hcN₂ : Continuous N₂) (hcL₂ : Continuous L₂)
    (hcK₂ : Continuous K₂) :
    phi2 a k N₂ L₂ K₂ ξ u₂ η ≤ k ^ 2 * K_M / (16 * a ^ 2 * Real.pi ^ 2 * L_m * ξ ^ 2) := by
  have hLpos : ∀ x, 0 < L₂ x := fun x ↦ hLm.trans_le (hL₂ x)
  have hKM : 0 ≤ K_M := (hK₂ 0).1.trans (hK₂ 0).2
  have hi_phi := intervalIntegrable_phi2_Icc hξ hξη hLm hL₂ hu₂ hcN₂ hcL₂ hcK₂ (a := a)
  have hint_mono : ∫ v in ξ..η, integE2 a N₂ L₂ ξ u₂ v / (v ^ 2 * L₂ (u₂ v)) *
        ∫ s in ξ..v, K₂ (u₂ s) / (s ^ 2 * integE2 a N₂ L₂ ξ u₂ s) ≤
      ∫ v in ξ..η, (K_M / L_m) * ((v ^ 2)⁻¹ * ∫ s in ξ..v, (s ^ 2)⁻¹) := by
    refine intervalIntegral.integral_mono_on hξη hi_phi
      ((intervalIntegrable_double_inv_sq hξ hξη).const_mul _) fun v hv ↦ ?_
    have hv0 : 0 < v := hξ.trans_le hv.1
    have hinner_eq : integE2 a N₂ L₂ ξ u₂ v *
        ∫ s in ξ..v, K₂ (u₂ s) / (s ^ 2 * integE2 a N₂ L₂ ξ u₂ s) =
        ∫ s in ξ..v, K₂ (u₂ s) * integE2 a N₂ L₂ s u₂ v * (s ^ 2)⁻¹ := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le hv.1] at hs
      rw [← integE2_div_integE2_eq hs.1 hs.2 hLm hL₂ (hu₂.mono (Set.Icc_subset_Icc_right hv.2))
        hcN₂ hcL₂]
      field_simp [(integE2_pos a N₂ L₂ ξ u₂ s).ne']
    have hi_s : IntervalIntegrable (fun s ↦ K₂ (u₂ s) * integE2 a N₂ L₂ s u₂ v * (s ^ 2)⁻¹)
        volume ξ v := by
      let uExt := Set.IccExtend hv.1 ((Set.Icc ξ v).domRestrict u₂)
      have hc_uExt : Continuous uExt :=
        (continuousOn_iff_continuous_domRestrict.mp
          (hu₂.mono (Set.Icc_subset_Icc_right hv.2))).Icc_extend'
      have hc_s : ContinuousOn (fun s ↦ K₂ (uExt s) *
          (integE2 a N₂ L₂ ξ uExt v / integE2 a N₂ L₂ ξ uExt s) * (s ^ 2)⁻¹) (Set.Icc ξ v) := by
        have hcE : ContinuousOn (integE2 a N₂ L₂ ξ uExt) (Set.Icc ξ v) :=
          (continuousOn_integE2_of_continuous hξ hc_uExt hcN₂ hcL₂ hLpos).mono
            fun _ (hs : _ ∈ Set.Icc ξ v) ↦ hξ.trans_le hs.1
        exact ((hcK₂.comp hc_uExt).continuousOn.mul (continuousOn_const.div hcE
          fun _ _ ↦ (integE2_pos _ _ _ _ _ _).ne')).mul
          ((continuousOn_pow 2).inv₀ fun s hs ↦ pow_ne_zero 2 (hξ.trans_le hs.1).ne')
      refine (hc_s.intervalIntegrable_of_Icc (μ := volume) hv.1).congr fun s hs ↦ ?_
      rw [Set.uIoc_of_le hv.1] at hs
      have hsm : s ∈ Set.Icc ξ v := ⟨hs.1.le, hs.2⟩
      have heq : ∀ x ∈ Set.Icc ξ v, uExt x = u₂ x := fun x hx ↦
        Set.IccExtend_of_mem hv.1 ((Set.Icc ξ v).domRestrict u₂) hx
      change K₂ (uExt s) * (integE2 a N₂ L₂ ξ uExt v / integE2 a N₂ L₂ ξ uExt s) * (s ^ 2)⁻¹ = _
      rw [heq s hsm, integE2_congr_Icc heq ⟨hv.1, le_rfl⟩, integE2_congr_Icc heq hsm,
        integE2_div_integE2_eq hsm.1 hsm.2 hLm hL₂ (hu₂.mono (Set.Icc_subset_Icc_right hv.2))
          hcN₂ hcL₂]
    have hinner_le : integE2 a N₂ L₂ ξ u₂ v *
        ∫ s in ξ..v, K₂ (u₂ s) / (s ^ 2 * integE2 a N₂ L₂ ξ u₂ s) ≤
        K_M * ∫ s in ξ..v, (s ^ 2)⁻¹ := by
      rw [hinner_eq, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hv.1 hi_s
        ((intervalIntegrable_inv_sq_Icc hξ hv.1).const_mul _) fun s hs ↦ ?_
      exact mul_le_mul_of_nonneg_right
        ((mul_le_of_le_one_right (hK₂ _).1
          (integE2_le_one_on (hξ.le.trans hs.1) hs.2 hLm hL₂ hN₂)).trans (hK₂ _).2)
        (inv_nonneg.mpr (sq_nonneg s))
    calc _ = (integE2 a N₂ L₂ ξ u₂ v *
            ∫ s in ξ..v, K₂ (u₂ s) / (s ^ 2 * integE2 a N₂ L₂ ξ u₂ s)) / (v ^ 2 * L₂ (u₂ v)) := by
            ring
      _ ≤ (K_M * ∫ s in ξ..v, (s ^ 2)⁻¹) / (v ^ 2 * L_m) :=
            div_le_div₀ (mul_nonneg hKM (intervalIntegral.integral_nonneg hv.1 fun _ _ ↦ by
                positivity))
              hinner_le (mul_pos (sq_pos_of_pos hv0) hLm)
              (mul_le_mul_of_nonneg_left (hL₂ _) (sq_nonneg v))
      _ = _ := by ring
  have h_dbl : ∫ v in ξ..η, (K_M / L_m) * ((v ^ 2)⁻¹ * ∫ s in ξ..v, (s ^ 2)⁻¹) ≤
      (K_M / L_m) * (1 / (2 * ξ ^ 2)) := by
    rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (integral_inv_sq_mul_le_half_sq hξ hξη) (div_nonneg hKM hLm.le)
  rw [phi2_def]
  have h1 := (mul_le_mul_of_nonneg_left (hint_mono.trans h_dbl)
    (show 0 ≤ k ^ 2 / (16 * a ^ 2 * Real.pi ^ 2) by positivity))
  have h2 : k ^ 2 / (16 * a ^ 2 * Real.pi ^ 2) * ((K_M / L_m) * (1 / (2 * ξ ^ 2))) ≤
      k ^ 2 * K_M / (16 * a ^ 2 * Real.pi ^ 2 * L_m * ξ ^ 2) := by
    have hpos : 0 ≤ k ^ 2 * K_M / (16 * a ^ 2 * Real.pi ^ 2 * L_m * ξ ^ 2) := by positivity
    calc _ = (1 / 2) * (k ^ 2 * K_M / (16 * a ^ 2 * Real.pi ^ 2 * L_m * ξ ^ 2)) := by ring
      _ ≤ 1 * (k ^ 2 * K_M / (16 * a ^ 2 * Real.pi ^ 2 * L_m * ξ ^ 2)) := by gcongr; norm_num
      _ = _ := one_mul _
  exact h1.trans h2

/-- Improper bound `phi2Inf ... ≤ k^2 * K_M / (16 * a^2 * π^2 * L_m * ξ^2)`. -/
theorem phi2Inf_le {a k K_M L_m : ℝ} {N₂ L₂ K₂ : ℝ → ℝ} {ξ : ℝ} {u₂ : ℝ → ℝ}
    (hξ : 0 < ξ) (hLm : 0 < L_m) (hL₂ : ∀ x, L_m ≤ L₂ x) (hN₂ : ∀ x, 0 ≤ N₂ x)
    (hK₂ : ∀ x, 0 ≤ K₂ x ∧ K₂ x ≤ K_M) (hu₂ : ContinuousOn u₂ (Set.Ici ξ))
    (hcN₂ : Continuous N₂) (hcL₂ : Continuous L₂) (hcK₂ : Continuous K₂) :
    phi2Inf a k N₂ L₂ K₂ ξ u₂ ≤ k ^ 2 * K_M / (16 * a ^ 2 * Real.pi ^ 2 * L_m * ξ ^ 2) := by
  refine le_of_tendsto
    (tendsto_phi2_atTop hξ hLm hL₂ hN₂ hK₂ hu₂ hcN₂ hcL₂ hcK₂ (a := a) (k := k)) ?_
  filter_upwards [Filter.eventually_ge_atTop ξ] with η hξη
  exact phi2_le hξ hξη hLm hL₂ hN₂ hK₂ (hu₂.mono Set.Icc_subset_Ici_self) hcN₂ hcL₂ hcK₂

private lemma abs_integE2_sub_le_of_bound {a N_m L_M L_m N_M Ntilde₂ Ltilde₂ s v D : ℝ}
    {N₂ L₂ : ℝ → ℝ} {u₂ v₂ : ℝ → ℝ} (hs : 0 ≤ s) (hsv : s ≤ v) (hLm : 0 < L_m)
    (hNm : 0 ≤ N_m) (hL₂ : ∀ x, L_m ≤ L₂ x ∧ L₂ x ≤ L_M) (hN₂ : ∀ x, N_m ≤ N₂ x ∧ N₂ x ≤ N_M)
    (hNLip : ∀ x y, |N₂ x - N₂ y| ≤ Ntilde₂ * |x - y|)
    (hLLip : ∀ x y, |L₂ x - L₂ y| ≤ Ltilde₂ * |x - y|)
    (hu₂ : ContinuousOn u₂ (Set.Icc s v)) (hv₂ : ContinuousOn v₂ (Set.Icc s v))
    (hD : 0 ≤ D) (huv : ∀ x ∈ Set.Icc s v, |u₂ x - v₂ x| ≤ D) :
    |integE2 a N₂ L₂ s u₂ v - integE2 a N₂ L₂ s v₂ v| ≤
      tildeE2 a N_m L_M L_m N_M Ntilde₂ Ltilde₂ s v * D := by
  have hcN₂ := continuous_of_abs_sub_le hNLip
  have hcL₂ := continuous_of_abs_sub_le hLLip
  have hLM : 0 < L_M := hLm.trans_le ((hL₂ 0).1.trans (hL₂ 0).2)
  have hNM : 0 ≤ N_M := hNm.trans ((hN₂ 0).1.trans (hN₂ 0).2)
  have hNt := lip_nonneg hNLip
  have hLt := lip_nonneg hLLip
  have hLpos : ∀ x, 0 < L₂ x := fun x ↦ hLm.trans_le (hL₂ x).1
  set I₁ : ℝ := ∫ τ in s..v, τ * (N₂ (u₂ τ) / L₂ (u₂ τ))
  set I₂ : ℝ := ∫ τ in s..v, τ * (N₂ (v₂ τ) / L₂ (v₂ τ))
  set m : ℝ := a ^ 2 * (v ^ 2 - s ^ 2) * (N_m / L_M)
  have hi₁ : IntervalIntegrable (fun τ ↦ τ * (N₂ (u₂ τ) / L₂ (u₂ τ))) volume s v :=
    (continuousOn_id.mul ((hcN₂.comp_continuousOn hu₂).div (hcL₂.comp_continuousOn hu₂)
      fun _ _ ↦ (hLpos _).ne')).intervalIntegrable_of_Icc hsv
  have hi₂ : IntervalIntegrable (fun τ ↦ τ * (N₂ (v₂ τ) / L₂ (v₂ τ))) volume s v :=
    (continuousOn_id.mul ((hcN₂.comp_continuousOn hv₂).div (hcL₂.comp_continuousOn hv₂)
      fun _ _ ↦ (hLpos _).ne')).intervalIntegrable_of_Icc hsv
  have hm_le : ∀ w : ℝ → ℝ, ContinuousOn w (Set.Icc s v) →
      m ≤ 2 * a ^ 2 * ∫ τ in s..v, τ * (N₂ (w τ) / L₂ (w τ)) := fun w hw ↦ by
    have hi_w : IntervalIntegrable (fun τ ↦ τ * (N₂ (w τ) / L₂ (w τ))) volume s v :=
      (continuousOn_id.mul ((hcN₂.comp_continuousOn hw).div (hcL₂.comp_continuousOn hw)
        fun _ _ ↦ (hLpos _).ne')).intervalIntegrable_of_Icc hsv
    have h_lo : (v ^ 2 - s ^ 2) / 2 * (N_m / L_M) ≤ ∫ τ in s..v, τ * (N₂ (w τ) / L₂ (w τ)) := by
      rw [← integral_id, ← intervalIntegral.integral_mul_const]
      exact intervalIntegral.integral_mono_on hsv
        ((continuous_id.mul continuous_const).intervalIntegrable s v) hi_w fun τ hτ ↦
        mul_le_mul_of_nonneg_left (div_le_div₀ (hNm.trans (hN₂ _).1) (hN₂ _).1 (hLpos _) (hL₂ _).2)
          (hs.trans hτ.1)
    have ha2 : 0 ≤ 2 * a ^ 2 := by positivity
    calc m = (2 * a ^ 2) * ((v ^ 2 - s ^ 2) / 2 * (N_m / L_M)) := by dsimp only [m]; ring
      _ ≤ 2 * a ^ 2 * ∫ τ in s..v, τ * (N₂ (w τ) / L₂ (w τ)) := mul_le_mul_of_nonneg_left h_lo ha2
  have hx1 : 0 ≤ 2 * a ^ 2 * I₁ - m := sub_nonneg.mpr (hm_le u₂ hu₂)
  have hx2 : 0 ≤ 2 * a ^ 2 * I₂ - m := sub_nonneg.mpr (hm_le v₂ hv₂)
  have hexp_diff : integE2 a N₂ L₂ s u₂ v - integE2 a N₂ L₂ s v₂ v =
      Real.exp (-m) * (Real.exp (-(2 * a ^ 2 * I₁ - m)) - Real.exp (-(2 * a ^ 2 * I₂ - m))) := by
    rw [integE2_def, integE2_def, mul_sub, ← Real.exp_add, ← Real.exp_add]; congr 2 <;> ring
  have hI_diff : |I₁ - I₂| ≤ ((L_M * Ntilde₂ + N_M * Ltilde₂) / L_m ^ 2) * D *
      ((v ^ 2 - s ^ 2) / 2) := by
    rw [← intervalIntegral.integral_sub hi₁ hi₂]
    have hnorm0 :
        ‖∫ τ in s..v, (τ * (N₂ (u₂ τ) / L₂ (u₂ τ)) - τ * (N₂ (v₂ τ) / L₂ (v₂ τ)))‖ ≤
          ∫ τ in s..v, ‖τ * (N₂ (u₂ τ) / L₂ (u₂ τ)) - τ * (N₂ (v₂ τ) / L₂ (v₂ τ))‖ :=
      intervalIntegral.norm_integral_le_integral_norm hsv
    have hnorm : |∫ τ in s..v, (τ * (N₂ (u₂ τ) / L₂ (u₂ τ)) - τ * (N₂ (v₂ τ) / L₂ (v₂ τ)))| ≤
        ∫ τ in s..v, |τ * (N₂ (u₂ τ) / L₂ (u₂ τ)) - τ * (N₂ (v₂ τ) / L₂ (v₂ τ))| := by
      simpa only [Real.norm_eq_abs] using hnorm0
    calc |∫ τ in s..v, (τ * (N₂ (u₂ τ) / L₂ (u₂ τ)) - τ * (N₂ (v₂ τ) / L₂ (v₂ τ)))|
        ≤ ∫ τ in s..v, |τ * (N₂ (u₂ τ) / L₂ (u₂ τ)) - τ * (N₂ (v₂ τ) / L₂ (v₂ τ))| := hnorm
      _ ≤ ∫ τ in s..v, ((L_M * Ntilde₂ + N_M * Ltilde₂) / L_m ^ 2) * D * τ := by
          refine intervalIntegral.integral_mono_on hsv (hi₁.sub hi₂).abs
            ((continuous_const.mul continuous_id).intervalIntegrable s v) fun τ hτ ↦ ?_
          have hτ0 : 0 ≤ τ := hs.trans hτ.1
          have hfrac : N₂ (u₂ τ) / L₂ (u₂ τ) - N₂ (v₂ τ) / L₂ (v₂ τ) =
              ((N₂ (u₂ τ) - N₂ (v₂ τ)) * L₂ (v₂ τ) +
                N₂ (v₂ τ) * (L₂ (v₂ τ) - L₂ (u₂ τ))) / (L₂ (u₂ τ) * L₂ (v₂ τ)) := by
            field_simp [(hLpos _).ne']; ring
          have h1 : |N₂ (u₂ τ) - N₂ (v₂ τ)| ≤ Ntilde₂ * D :=
            (hNLip _ _).trans (mul_le_mul_of_nonneg_left (huv τ hτ) hNt)
          have h2 : |L₂ (v₂ τ) - L₂ (u₂ τ)| ≤ Ltilde₂ * D := by
            rw [abs_sub_comm]; exact (hLLip _ _).trans (mul_le_mul_of_nonneg_left (huv τ hτ) hLt)
          have hLv : |L₂ (v₂ τ)| ≤ L_M := by rw [abs_of_pos (hLpos _)]; exact (hL₂ _).2
          have hNv : |N₂ (v₂ τ)| ≤ N_M := by
            rw [abs_of_nonneg (hNm.trans (hN₂ _).1)]; exact (hN₂ _).2
          have hnum : |(N₂ (u₂ τ) - N₂ (v₂ τ)) * L₂ (v₂ τ) +
                N₂ (v₂ τ) * (L₂ (v₂ τ) - L₂ (u₂ τ))| ≤ (L_M * Ntilde₂ + N_M * Ltilde₂) * D :=
            calc _ ≤ |N₂ (u₂ τ) - N₂ (v₂ τ)| * |L₂ (v₂ τ)| +
                    |N₂ (v₂ τ)| * |L₂ (v₂ τ) - L₂ (u₂ τ)| :=
                  (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
              _ ≤ (Ntilde₂ * D) * L_M + N_M * (Ltilde₂ * D) := by gcongr
              _ = _ := by ring
          have hden : L_m ^ 2 ≤ L₂ (u₂ τ) * L₂ (v₂ τ) := by
            rw [sq]; exact mul_le_mul (hL₂ _).1 (hL₂ _).1 hLm.le (hLpos _).le
          have hq : |N₂ (u₂ τ) / L₂ (u₂ τ) - N₂ (v₂ τ) / L₂ (v₂ τ)| ≤
              ((L_M * Ntilde₂ + N_M * Ltilde₂) / L_m ^ 2) * D := by
            rw [hfrac, abs_div, abs_of_pos (mul_pos (hLpos _) (hLpos _))]
            exact (div_le_div₀ (by positivity) hnum (sq_pos_of_pos hLm) hden).trans_eq (by ring)
          rw [← mul_sub, abs_mul, abs_of_nonneg hτ0]
          exact (mul_le_mul_of_nonneg_left hq hτ0).trans_eq (by ring)
      _ = ((L_M * Ntilde₂ + N_M * Ltilde₂) / L_m ^ 2) * D * ((v ^ 2 - s ^ 2) / 2) := by
          rw [intervalIntegral.integral_const_mul, integral_id]
  calc |integE2 a N₂ L₂ s u₂ v - integE2 a N₂ L₂ s v₂ v|
      = Real.exp (-m) * |Real.exp (-(2 * a ^ 2 * I₁ - m)) - Real.exp (-(2 * a ^ 2 * I₂ - m))| := by
        rw [hexp_diff, abs_mul, abs_of_pos (Real.exp_pos _)]
    _ ≤ Real.exp (-m) * |(2 * a ^ 2 * I₁ - m) - (2 * a ^ 2 * I₂ - m)| :=
        mul_le_mul_of_nonneg_left (abs_exp_neg_sub_exp_neg_le hx1 hx2) (Real.exp_pos _).le
    _ = Real.exp (-m) * (2 * a ^ 2 * |I₁ - I₂|) := by
        congr 1; rw [show (2 * a ^ 2 * I₁ - m) - (2 * a ^ 2 * I₂ - m) =
          2 * a ^ 2 * (I₁ - I₂) by ring, abs_mul, abs_of_nonneg (by positivity)]
    _ ≤ Real.exp (-m) * (2 * a ^ 2 * (((L_M * Ntilde₂ + N_M * Ltilde₂) / L_m ^ 2) * D *
          ((v ^ 2 - s ^ 2) / 2))) := by gcongr
    _ = tildeE2 a N_m L_M L_m N_M Ntilde₂ Ltilde₂ s v * D := by
        rw [tildeE2_def, show Real.exp (-m) = Real.exp (-a ^ 2 * (v ^ 2 - s ^ 2) * (N_m / L_M)) by
          dsimp only [m]; congr 1; ring]
        ring

/-- Lipschitz bound for `StefanJoule.integE2` on `StefanJoule.solidSpace ξ`. -/
theorem abs_integE2_sub_le {a N_m N_M L_m L_M Ntilde₂ Ltilde₂ ξ η : ℝ} {N₂ L₂ : ℝ → ℝ}
    (hξ : 0 ≤ ξ) (hξη : ξ ≤ η) (hLm : 0 < L_m) (hNm : 0 ≤ N_m)
    (hL₂ : ∀ x, L_m ≤ L₂ x ∧ L₂ x ≤ L_M) (hN₂ : ∀ x, N_m ≤ N₂ x ∧ N₂ x ≤ N_M)
    (hNLip : ∀ x y, |N₂ x - N₂ y| ≤ Ntilde₂ * |x - y|)
    (hLLip : ∀ x y, |L₂ x - L₂ y| ≤ Ltilde₂ * |x - y|) (u v : solidSpace ξ) :
    |integE2 a N₂ L₂ ξ (solidExt ξ u) η - integE2 a N₂ L₂ ξ (solidExt ξ v) η| ≤
      tildeE2 a N_m L_M L_m N_M Ntilde₂ Ltilde₂ ξ η * dist u v :=
  abs_integE2_sub_le_of_bound hξ hξη hLm hNm hL₂ hN₂ hNLip hLLip
    (continuous_solidExt ξ u).continuousOn (continuous_solidExt ξ v).continuousOn dist_nonneg
    fun x _ ↦ abs_solidExt_sub_le ξ u v x

/-- Lipschitz bound for `StefanJoule.chi2` on `StefanJoule.solidSpace ξ`. -/
theorem abs_chi2_sub_le {a N_m N_M L_m L_M Ntilde₂ Ltilde₂ ξ η : ℝ} {N₂ L₂ : ℝ → ℝ}
    (ha : 0 < a) (hξ : 0 < ξ) (hξη : ξ ≤ η) (hLm : 0 < L_m) (hNm : 0 < N_m)
    (hL₂ : ∀ x, L_m ≤ L₂ x ∧ L₂ x ≤ L_M) (hN₂ : ∀ x, N_m ≤ N₂ x ∧ N₂ x ≤ N_M)
    (hNLip : ∀ x y, |N₂ x - N₂ y| ≤ Ntilde₂ * |x - y|)
    (hLLip : ∀ x y, |L₂ x - L₂ y| ≤ Ltilde₂ * |x - y|) (u v : solidSpace ξ) :
    |chi2 a N₂ L₂ ξ (solidExt ξ u) η - chi2 a N₂ L₂ ξ (solidExt ξ v) η| ≤
      tildeChi2 a N_m L_M L_m N_M Ntilde₂ Ltilde₂ ξ η * dist u v := by
  have hcN₂ := continuous_of_abs_sub_le hNLip
  have hcL₂ := continuous_of_abs_sub_le hLLip
  have hLM : 0 < L_M := hLm.trans_le ((hL₂ 0).1.trans (hL₂ 0).2)
  have hNM : 0 ≤ N_M := hNm.le.trans ((hN₂ 0).1.trans (hN₂ 0).2)
  have hNt := lip_nonneg hNLip
  have hLt := lip_nonneg hLLip
  have hLpos : ∀ x, 0 < L₂ x := fun x ↦ hLm.trans_le (hL₂ x).1
  have hi_u := intervalIntegrable_chi2_Icc hξ hξη hLm (fun x ↦ (hL₂ x).1)
    (continuous_solidExt ξ u).continuousOn hcN₂ hcL₂ (a := a)
  have hi_v := intervalIntegrable_chi2_Icc hξ hξη hLm (fun x ↦ (hL₂ x).1)
    (continuous_solidExt ξ v).continuousOn hcN₂ hcL₂ (a := a)
  set c : ℝ := a ^ 2 * (N_m / L_M)
  have hint_maj : IntervalIntegrable (fun w : ℝ ↦
      ((a ^ 2 * L_M / L_m ^ 4) * (L_M * Ntilde₂ + N_M * Ltilde₂) * Real.exp (c * ξ ^ 2) *
        Real.exp (-c * w ^ 2) + (Ltilde₂ / L_m ^ 2) * (w ^ 2)⁻¹) * dist u v) volume ξ η := by
    refine (ContinuousOn.intervalIntegrable ?_).mul_const _; rw [Set.uIcc_of_le hξη]
    exact (continuousOn_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_pow 2))).continuousOn).add
      (continuousOn_const.mul ((continuousOn_pow 2).inv₀ fun w hw ↦
        pow_ne_zero 2 (hξ.trans_le hw.1).ne'))
  have hpt : |chi2 a N₂ L₂ ξ (solidExt ξ u) η - chi2 a N₂ L₂ ξ (solidExt ξ v) η| ≤
      ∫ w in ξ..η,
        ((a ^ 2 * L_M / L_m ^ 4) * (L_M * Ntilde₂ + N_M * Ltilde₂) * Real.exp (c * ξ ^ 2) *
          Real.exp (-c * w ^ 2) + (Ltilde₂ / L_m ^ 2) * (w ^ 2)⁻¹) * dist u v := by
    rw [chi2_def, chi2_def, ← intervalIntegral.integral_sub hi_u hi_v]
    have hnorm0 :
        ‖∫ w in ξ..η, (integE2 a N₂ L₂ ξ (solidExt ξ u) w / (w ^ 2 * L₂ (solidExt ξ u w)) -
            integE2 a N₂ L₂ ξ (solidExt ξ v) w / (w ^ 2 * L₂ (solidExt ξ v w)))‖ ≤
          ∫ w in ξ..η, ‖integE2 a N₂ L₂ ξ (solidExt ξ u) w / (w ^ 2 * L₂ (solidExt ξ u w)) -
            integE2 a N₂ L₂ ξ (solidExt ξ v) w / (w ^ 2 * L₂ (solidExt ξ v w))‖ :=
      intervalIntegral.norm_integral_le_integral_norm hξη
    have hnorm :
        |∫ w in ξ..η, (integE2 a N₂ L₂ ξ (solidExt ξ u) w / (w ^ 2 * L₂ (solidExt ξ u w)) -
            integE2 a N₂ L₂ ξ (solidExt ξ v) w / (w ^ 2 * L₂ (solidExt ξ v w)))| ≤
          ∫ w in ξ..η, |integE2 a N₂ L₂ ξ (solidExt ξ u) w / (w ^ 2 * L₂ (solidExt ξ u w)) -
            integE2 a N₂ L₂ ξ (solidExt ξ v) w / (w ^ 2 * L₂ (solidExt ξ v w))| := by
      simpa only [Real.norm_eq_abs] using hnorm0
    refine hnorm.trans
      (intervalIntegral.integral_mono_on hξη (hi_u.sub hi_v).abs hint_maj fun w hw ↦ ?_)
    have hw0 : 0 < w := hξ.trans_le hw.1
    have hsplit : integE2 a N₂ L₂ ξ (solidExt ξ u) w / (w ^ 2 * L₂ (solidExt ξ u w)) -
        integE2 a N₂ L₂ ξ (solidExt ξ v) w / (w ^ 2 * L₂ (solidExt ξ v w)) =
        ((integE2 a N₂ L₂ ξ (solidExt ξ u) w - integE2 a N₂ L₂ ξ (solidExt ξ v) w) *
          L₂ (solidExt ξ v w) + integE2 a N₂ L₂ ξ (solidExt ξ v) w *
          (L₂ (solidExt ξ v w) - L₂ (solidExt ξ u w))) /
          (w ^ 2 * (L₂ (solidExt ξ u w) * L₂ (solidExt ξ v w))) := by
      field_simp [hw0.ne', (hLpos _).ne']; ring
    have hE_bd := abs_integE2_sub_le hξ.le hw.1 hLm hNm.le hL₂ hN₂ hNLip hLLip u v (a := a)
    have hE_le1 : |integE2 a N₂ L₂ ξ (solidExt ξ v) w| ≤ 1 := by
      rw [abs_of_pos (integE2_pos _ _ _ _ _ _)]
      exact integE2_le_one_on hξ.le hw.1 hLm (fun x ↦ (hL₂ x).1) (fun x ↦ hNm.le.trans (hN₂ x).1)
    have hL_bd : |L₂ (solidExt ξ v w) - L₂ (solidExt ξ u w)| ≤ Ltilde₂ * dist u v := by
      rw [abs_sub_comm]
      exact (hLLip _ _).trans (mul_le_mul_of_nonneg_left (abs_solidExt_sub_le ξ u v w) hLt)
    have hLv_bd : |L₂ (solidExt ξ v w)| ≤ L_M := by rw [abs_of_pos (hLpos _)]; exact (hL₂ _).2
    have hden_pos : 0 < w ^ 2 * (L₂ (solidExt ξ u w) * L₂ (solidExt ξ v w)) :=
      mul_pos (sq_pos_of_pos hw0) (mul_pos (hLpos _) (hLpos _))
    have hden_ge : w ^ 2 * L_m ^ 2 ≤ w ^ 2 * (L₂ (solidExt ξ u w) * L₂ (solidExt ξ v w)) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg w)
      rw [sq]; exact mul_le_mul (hL₂ _).1 (hL₂ _).1 hLm.le (hLpos _).le
    have h1 : (tildeE2 a N_m L_M L_m N_M Ntilde₂ Ltilde₂ ξ w * dist u v) * L_M /
        (w ^ 2 * L_m ^ 2) ≤ (a ^ 2 * L_M / L_m ^ 4) * (L_M * Ntilde₂ + N_M * Ltilde₂) *
        Real.exp (c * ξ ^ 2) * Real.exp (-c * w ^ 2) * dist u v := by
      have hw_rat : (w ^ 2 - ξ ^ 2) / w ^ 2 ≤ 1 := by
        rw [div_le_one (sq_pos_of_pos hw0)]; linarith [sq_nonneg ξ]
      have hexp_eq : Real.exp (-a ^ 2 * (w ^ 2 - ξ ^ 2) * (N_m / L_M)) =
          Real.exp (c * ξ ^ 2) * Real.exp (-c * w ^ 2) := by
        rw [← Real.exp_add]; congr 1; dsimp only [c]; ring
      rw [tildeE2_def, hexp_eq]
      have hnonneg : 0 ≤ (a ^ 2 * L_M / L_m ^ 4) * (L_M * Ntilde₂ + N_M * Ltilde₂) *
          Real.exp (c * ξ ^ 2) * Real.exp (-c * w ^ 2) * dist u v := by positivity
      calc _ = ((w ^ 2 - ξ ^ 2) / w ^ 2) *
              ((a ^ 2 * L_M / L_m ^ 4) * (L_M * Ntilde₂ + N_M * Ltilde₂) *
                Real.exp (c * ξ ^ 2) * Real.exp (-c * w ^ 2) * dist u v) := by ring
        _ ≤ 1 * _ := mul_le_mul_of_nonneg_right hw_rat hnonneg
        _ = _ := one_mul _
    calc _ = |(integE2 a N₂ L₂ ξ (solidExt ξ u) w - integE2 a N₂ L₂ ξ (solidExt ξ v) w) *
              L₂ (solidExt ξ v w) + integE2 a N₂ L₂ ξ (solidExt ξ v) w *
              (L₂ (solidExt ξ v w) - L₂ (solidExt ξ u w))| /
            (w ^ 2 * (L₂ (solidExt ξ u w) * L₂ (solidExt ξ v w))) := by
          rw [hsplit, abs_div, abs_of_pos hden_pos]
      _ ≤ ((tildeE2 a N_m L_M L_m N_M Ntilde₂ Ltilde₂ ξ w * dist u v) * L_M +
            1 * (Ltilde₂ * dist u v)) / (w ^ 2 * L_m ^ 2) := by
          have hE_nn : 0 ≤ tildeE2 a N_m L_M L_m N_M Ntilde₂ Ltilde₂ ξ w * dist u v :=
            (abs_nonneg _).trans hE_bd
          exact div_le_div₀
            (add_nonneg (mul_nonneg hE_nn hLM.le)
              (mul_nonneg zero_le_one (mul_nonneg hLt dist_nonneg)))
            ((abs_add_le _ _).trans (by
              rw [abs_mul, abs_mul]
              exact add_le_add (mul_le_mul hE_bd hLv_bd (abs_nonneg _) hE_nn)
                (mul_le_mul hE_le1 hL_bd (abs_nonneg _) zero_le_one)))
            (mul_pos (sq_pos_of_pos hw0) (sq_pos_of_pos hLm)) hden_ge
      _ = (tildeE2 a N_m L_M L_m N_M Ntilde₂ Ltilde₂ ξ w * dist u v) * L_M /
            (w ^ 2 * L_m ^ 2) + (Ltilde₂ / L_m ^ 2) * (w ^ 2)⁻¹ * dist u v := by ring
      _ ≤ _ := by linarith
  have hi_exp : IntervalIntegrable (fun w : ℝ ↦ Real.exp (-c * w ^ 2)) volume ξ η :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))).intervalIntegrable ξ η
  have hi_inv := intervalIntegrable_inv_sq_Icc hξ hξη
  set d : ℝ := a * √(N_m / L_M)
  have hd_pos : 0 < d := mul_pos ha (Real.sqrt_pos.mpr (div_pos hNm hLM))
  have hd_sq : d ^ 2 = c := by
    dsimp only [d, c]; rw [mul_pow, Real.sq_sqrt (div_nonneg hNm.le hLM.le)]
  have herf_int : ∫ w in ξ..η, Real.exp (-c * w ^ 2) = (√Real.pi / (2 * d)) *
      (TauCeti.Real.erf (a * η * √(N_m / L_M)) - TauCeti.Real.erf (a * ξ * √(N_m / L_M))) := by
    have hderiv : ∀ w ∈ Set.uIcc ξ η,
        HasDerivAt (fun t ↦ (√Real.pi / (2 * d)) * TauCeti.Real.erf (d * t))
          (Real.exp (-c * w ^ 2)) w := fun w _ ↦ by
      have h1 := ((TauCeti.Real.hasDerivAt_erf (d * w)).comp w
        (by simpa using (hasDerivAt_id' w).const_mul d)).const_mul (√Real.pi / (2 * d))
      refine h1.congr_deriv ?_
      rw [show -(d * w) ^ 2 = -c * w ^ 2 by rw [mul_pow, hd_sq]; ring]
      field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', hd_pos.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hi_exp]
    have ha1 : d * η = a * η * √(N_m / L_M) := by dsimp only [d]; ring
    have ha2 : d * ξ = a * ξ * √(N_m / L_M) := by dsimp only [d]; ring
    rw [ha1, ha2]; ring
  have hcoeff_eq : (a ^ 2 * L_M / L_m ^ 4) * (L_M * Ntilde₂ + N_M * Ltilde₂) *
      Real.exp (c * ξ ^ 2) * (√Real.pi / (2 * d)) =
      (a * L_M * √L_M * √Real.pi / (2 * L_m ^ 4 * √N_m)) * (L_M * Ntilde₂ + N_M * Ltilde₂) *
        Real.exp (a ^ 2 * ξ ^ 2 * (N_m / L_M)) := by
    dsimp only [d, c]; rw [Real.sqrt_div hNm.le]
    field_simp [ha.ne', hLm.ne', (Real.sqrt_pos.mpr hNm).ne', (Real.sqrt_pos.mpr hLM).ne']
  have hinv_le : 1 / ξ - 1 / η ≤ 1 / ξ := by linarith [one_div_pos.mpr (hξ.trans_le hξη)]
  refine hpt.trans ?_
  rw [intervalIntegral.integral_mul_const,
    intervalIntegral.integral_add (hi_exp.const_mul _) (hi_inv.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    herf_int, integral_inv_sq hξ (hξ.trans_le hξη)]
  have hsum : (a ^ 2 * L_M / L_m ^ 4) * (L_M * Ntilde₂ + N_M * Ltilde₂) * Real.exp (c * ξ ^ 2) *
        ((√Real.pi / (2 * d)) * (TauCeti.Real.erf (a * η * √(N_m / L_M)) -
          TauCeti.Real.erf (a * ξ * √(N_m / L_M)))) + (Ltilde₂ / L_m ^ 2) * (1 / ξ - 1 / η) ≤
      tildeChi2 a N_m L_M L_m N_M Ntilde₂ Ltilde₂ ξ η := by
    rw [tildeChi2_def, ← hcoeff_eq]
    have hL2 : 0 ≤ Ltilde₂ / L_m ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hinv_le hL2]
  exact mul_le_mul_of_nonneg_right hsum dist_nonneg

/-- Asymptotic Lipschitz bound for `chi2Inf` on `solidSpace ξ`. -/
theorem abs_chi2Inf_sub_le {a N_m N_M L_m L_M Ntilde₂ Ltilde₂ ξ : ℝ} {N₂ L₂ : ℝ → ℝ}
    (ha : 0 < a) (hξ : 0 < ξ) (hLm : 0 < L_m) (hNm : 0 < N_m)
    (hL₂ : ∀ x, L_m ≤ L₂ x ∧ L₂ x ≤ L_M) (hN₂ : ∀ x, N_m ≤ N₂ x ∧ N₂ x ≤ N_M)
    (hNLip : ∀ x y, |N₂ x - N₂ y| ≤ Ntilde₂ * |x - y|)
    (hLLip : ∀ x y, |L₂ x - L₂ y| ≤ Ltilde₂ * |x - y|) (u v : solidSpace ξ) :
    |chi2Inf a N₂ L₂ ξ (solidExt ξ u) - chi2Inf a N₂ L₂ ξ (solidExt ξ v)| ≤
      tildeChi2Inf a N_m L_M L_m N_M Ntilde₂ Ltilde₂ ξ * dist u v := by
  have hcN₂ := continuous_of_abs_sub_le hNLip
  have hcL₂ := continuous_of_abs_sub_le hLLip
  have hLM : 0 < L_M := hLm.trans_le ((hL₂ 0).1.trans (hL₂ 0).2)
  have h1 := (tendsto_chi2_atTop hξ hLm (fun x ↦ (hL₂ x).1) (fun x ↦ hNm.le.trans (hN₂ x).1)
    (continuous_solidExt ξ u).continuousOn hcN₂ hcL₂ (a := a)).sub
    (tendsto_chi2_atTop hξ hLm (fun x ↦ (hL₂ x).1) (fun x ↦ hNm.le.trans (hN₂ x).1)
      (continuous_solidExt ξ v).continuousOn hcN₂ hcL₂ (a := a))
  refine le_of_tendsto_of_tendsto h1.abs
    ((tendsto_tildeChi2_atTop (Ntilde₂ := Ntilde₂) (Ltilde₂ := Ltilde₂) (N_M := N_M)
      ha hNm hLM hLm.ne' hξ).mul_const (dist u v)) ?_
  filter_upwards [Filter.eventually_ge_atTop ξ] with η hξη
  exact abs_chi2_sub_le ha hξ hξη hLm hNm hL₂ hN₂ hNLip hLLip u v

private lemma innerI_int_solid {a L_m : ℝ} {N₂ L₂ K₂ : ℝ → ℝ} {ξ w : ℝ} {z : ℝ → ℝ}
    (hξ : 0 < ξ) (hξw : ξ ≤ w) (hLm : 0 < L_m) (hL₂ : ∀ x, L_m ≤ L₂ x)
    (hz : Continuous z) (hcN₂ : Continuous N₂) (hcL₂ : Continuous L₂) (hcK₂ : Continuous K₂) :
    IntervalIntegrable (fun s ↦ K₂ (z s) * integE2 a N₂ L₂ s z w * (s ^ 2)⁻¹) volume ξ w := by
  have hLpos : ∀ x, 0 < L₂ x := fun x ↦ hLm.trans_le (hL₂ x)
  have hc_s : ContinuousOn (fun s ↦ K₂ (z s) *
      (integE2 a N₂ L₂ ξ z w / integE2 a N₂ L₂ ξ z s) * (s ^ 2)⁻¹) (Set.Icc ξ w) := by
    have hcE : ContinuousOn (integE2 a N₂ L₂ ξ z) (Set.Icc ξ w) :=
      (continuousOn_integE2_of_continuous hξ hz hcN₂ hcL₂ hLpos).mono
        fun _ (hs : _ ∈ Set.Icc ξ w) ↦ hξ.trans_le hs.1
    exact ((hcK₂.comp hz).continuousOn.mul (continuousOn_const.div hcE
      fun _ _ ↦ (integE2_pos _ _ _ _ _ _).ne')).mul
      ((continuousOn_pow 2).inv₀ fun s hs ↦ pow_ne_zero 2 (hξ.trans_le hs.1).ne')
  refine (hc_s.intervalIntegrable_of_Icc (μ := volume) hξw).congr fun s hs ↦ ?_
  rw [Set.uIoc_of_le hξw] at hs
  rw [integE2_div_integE2_eq hs.1.le hs.2 hLm hL₂ hz.continuousOn hcN₂ hcL₂]

private lemma abs_innerI_sub_le {a K_M N_m N_M L_m L_M Ntilde₂ Ltilde₂ Ktilde₂ ξ w : ℝ}
    {N₂ L₂ K₂ : ℝ → ℝ} (ha : 0 < a) (hξ : 0 < ξ) (hξw : ξ ≤ w) (hLm : 0 < L_m) (hNm : 0 < N_m)
    (hL₂ : ∀ x, L_m ≤ L₂ x ∧ L₂ x ≤ L_M) (hN₂ : ∀ x, N_m ≤ N₂ x ∧ N₂ x ≤ N_M)
    (hK₂ : ∀ x, 0 ≤ K₂ x ∧ K₂ x ≤ K_M)
    (hNLip : ∀ x y, |N₂ x - N₂ y| ≤ Ntilde₂ * |x - y|)
    (hLLip : ∀ x y, |L₂ x - L₂ y| ≤ Ltilde₂ * |x - y|)
    (hKLip : ∀ x y, |K₂ x - K₂ y| ≤ Ktilde₂ * |x - y|) (u v : solidSpace ξ) :
    |(∫ s in ξ..w, K₂ (solidExt ξ u s) * integE2 a N₂ L₂ s (solidExt ξ u) w * (s ^ 2)⁻¹) -
        (∫ s in ξ..w, K₂ (solidExt ξ v s) * integE2 a N₂ L₂ s (solidExt ξ v) w * (s ^ 2)⁻¹)| ≤
      (Ktilde₂ + K_M * L_M * (L_M * Ntilde₂ + N_M * Ltilde₂) / (N_m * L_m ^ 2)) * dist u v *
        ∫ s in ξ..w, (s ^ 2)⁻¹ := by
  have hcN₂ := continuous_of_abs_sub_le hNLip
  have hcL₂ := continuous_of_abs_sub_le hLLip
  have hcK₂ := continuous_of_abs_sub_le hKLip
  have hLM : 0 < L_M := hLm.trans_le ((hL₂ 0).1.trans (hL₂ 0).2)
  have hNM : 0 ≤ N_M := hNm.le.trans ((hN₂ 0).1.trans (hN₂ 0).2)
  have hKM : 0 ≤ K_M := (hK₂ 0).1.trans (hK₂ 0).2
  have hKt := lip_nonneg hKLip
  have hNt := lip_nonneg hNLip
  have hLt := lip_nonneg hLLip
  have hLlo : ∀ x, L_m ≤ L₂ x := fun x ↦ (hL₂ x).1
  have hNnn : ∀ x, 0 ≤ N₂ x := fun x ↦ hNm.le.trans (hN₂ x).1
  have hiu := innerI_int_solid hξ hξw hLm hLlo (continuous_solidExt ξ u) hcN₂ hcL₂ hcK₂ (a := a)
  have hiv := innerI_int_solid hξ hξw hLm hLlo (continuous_solidExt ξ v) hcN₂ hcL₂ hcK₂ (a := a)
  rw [← intervalIntegral.integral_sub hiu hiv]
  have hnorm0 :
      ‖∫ s in ξ..w, (K₂ (solidExt ξ u s) * integE2 a N₂ L₂ s (solidExt ξ u) w * (s ^ 2)⁻¹ -
          K₂ (solidExt ξ v s) * integE2 a N₂ L₂ s (solidExt ξ v) w * (s ^ 2)⁻¹)‖ ≤
        ∫ s in ξ..w, ‖K₂ (solidExt ξ u s) * integE2 a N₂ L₂ s (solidExt ξ u) w * (s ^ 2)⁻¹ -
          K₂ (solidExt ξ v s) * integE2 a N₂ L₂ s (solidExt ξ v) w * (s ^ 2)⁻¹‖ :=
    intervalIntegral.norm_integral_le_integral_norm hξw
  have hnorm :
      |∫ s in ξ..w, (K₂ (solidExt ξ u s) * integE2 a N₂ L₂ s (solidExt ξ u) w * (s ^ 2)⁻¹ -
          K₂ (solidExt ξ v s) * integE2 a N₂ L₂ s (solidExt ξ v) w * (s ^ 2)⁻¹)| ≤
        ∫ s in ξ..w, |K₂ (solidExt ξ u s) * integE2 a N₂ L₂ s (solidExt ξ u) w * (s ^ 2)⁻¹ -
          K₂ (solidExt ξ v s) * integE2 a N₂ L₂ s (solidExt ξ v) w * (s ^ 2)⁻¹| := by
    simpa only [Real.norm_eq_abs] using hnorm0
  calc _ ≤ ∫ s in ξ..w, |K₂ (solidExt ξ u s) * integE2 a N₂ L₂ s (solidExt ξ u) w * (s ^ 2)⁻¹ -
            K₂ (solidExt ξ v s) * integE2 a N₂ L₂ s (solidExt ξ v) w * (s ^ 2)⁻¹| := hnorm
    _ ≤ ∫ s in ξ..w, (Ktilde₂ + K_M * L_M * (L_M * Ntilde₂ + N_M * Ltilde₂) / (N_m * L_m ^ 2)) *
            dist u v * (s ^ 2)⁻¹ := by
          refine intervalIntegral.integral_mono_on hξw (hiu.sub hiv).abs
            ((intervalIntegrable_inv_sq_Icc hξ hξw).const_mul _) fun s hs ↦ ?_
          have hK_bd : |K₂ (solidExt ξ u s) - K₂ (solidExt ξ v s)| ≤ Ktilde₂ * dist u v :=
            (hKLip _ _).trans (mul_le_mul_of_nonneg_left (abs_solidExt_sub_le ξ u v s) hKt)
          have hE_u1 : |integE2 a N₂ L₂ s (solidExt ξ u) w| ≤ 1 := by
            rw [abs_of_pos (integE2_pos _ _ _ _ _ _)]
            exact integE2_le_one_on (hξ.le.trans hs.1) hs.2 hLm hLlo hNnn
          have hKv_bd : |K₂ (solidExt ξ v s)| ≤ K_M := by
            rw [abs_of_nonneg (hK₂ _).1]; exact (hK₂ _).2
          have hE_diff : |integE2 a N₂ L₂ s (solidExt ξ u) w -
                integE2 a N₂ L₂ s (solidExt ξ v) w| ≤
              (L_M * (L_M * Ntilde₂ + N_M * Ltilde₂) / (N_m * L_m ^ 2)) * dist u v := by
            have hEd := abs_integE2_sub_le_of_bound (hξ.le.trans hs.1) hs.2 hLm hNm.le hL₂ hN₂
              hNLip hLLip (continuous_solidExt ξ u).continuousOn
              (continuous_solidExt ξ v).continuousOn dist_nonneg
              (fun x _ ↦ abs_solidExt_sub_le ξ u v x) (a := a)
            have hdecay := mul_exp_neg_le (show 0 < a ^ 2 * (N_m / L_M) by positivity)
              (sub_nonneg.mpr (sq_le_sq' (by linarith [hξ.le.trans hs.1]) hs.2))
            have htE : tildeE2 a N_m L_M L_m N_M Ntilde₂ Ltilde₂ s w ≤
                L_M * (L_M * Ntilde₂ + N_M * Ltilde₂) / (N_m * L_m ^ 2) := by
              have hexp : Real.exp (-a ^ 2 * (w ^ 2 - s ^ 2) * (N_m / L_M)) =
                  Real.exp (-(a ^ 2 * (N_m / L_M)) * (w ^ 2 - s ^ 2)) := by congr 1; ring
              rw [tildeE2_def, hexp]
              calc _ = ((w ^ 2 - s ^ 2) * Real.exp (-(a ^ 2 * (N_m / L_M)) * (w ^ 2 - s ^ 2))) *
                      ((a ^ 2 / L_m ^ 2) * (L_M * Ntilde₂ + N_M * Ltilde₂)) := by ring
                _ ≤ (1 / (a ^ 2 * (N_m / L_M))) *
                      ((a ^ 2 / L_m ^ 2) * (L_M * Ntilde₂ + N_M * Ltilde₂)) :=
                    mul_le_mul_of_nonneg_right hdecay (by positivity)
                _ = _ := by field_simp [ha.ne', hNm.ne', hLm.ne']
            exact hEd.trans (mul_le_mul_of_nonneg_right htE dist_nonneg)
          have hdiff_s : K₂ (solidExt ξ u s) * integE2 a N₂ L₂ s (solidExt ξ u) w -
              K₂ (solidExt ξ v s) * integE2 a N₂ L₂ s (solidExt ξ v) w =
              (K₂ (solidExt ξ u s) - K₂ (solidExt ξ v s)) * integE2 a N₂ L₂ s (solidExt ξ u) w +
              K₂ (solidExt ξ v s) *
                (integE2 a N₂ L₂ s (solidExt ξ u) w - integE2 a N₂ L₂ s (solidExt ξ v) w) := by
            ring
          rw [← sub_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg s)), hdiff_s]
          have h12 : |(K₂ (solidExt ξ u s) - K₂ (solidExt ξ v s)) *
                integE2 a N₂ L₂ s (solidExt ξ u) w + K₂ (solidExt ξ v s) *
                (integE2 a N₂ L₂ s (solidExt ξ u) w - integE2 a N₂ L₂ s (solidExt ξ v) w)| ≤
              (Ktilde₂ + K_M * L_M * (L_M * Ntilde₂ + N_M * Ltilde₂) / (N_m * L_m ^ 2)) *
                dist u v :=
            calc _ ≤ |K₂ (solidExt ξ u s) - K₂ (solidExt ξ v s)| *
                      |integE2 a N₂ L₂ s (solidExt ξ u) w| + |K₂ (solidExt ξ v s)| *
                      |integE2 a N₂ L₂ s (solidExt ξ u) w - integE2 a N₂ L₂ s (solidExt ξ v) w| :=
                  (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
              _ ≤ (Ktilde₂ * dist u v) * 1 + K_M *
                    ((L_M * (L_M * Ntilde₂ + N_M * Ltilde₂) / (N_m * L_m ^ 2)) * dist u v) := by
                  gcongr
              _ = _ := by ring
          exact mul_le_mul_of_nonneg_right h12 (inv_nonneg.mpr (sq_nonneg s))
    _ = _ := by rw [intervalIntegral.integral_const_mul]

/-- Uniform Lipschitz bound for `StefanJoule.phi2` on `StefanJoule.solidSpace ξ`. -/
theorem abs_phi2_sub_le {a k K_M N_m N_M L_m L_M Ntilde₂ Ltilde₂ Ktilde₂ ξ η : ℝ}
    {N₂ L₂ K₂ : ℝ → ℝ} (ha : 0 < a) (hξ : 0 < ξ) (hξη : ξ ≤ η) (hLm : 0 < L_m) (hNm : 0 < N_m)
    (hL₂ : ∀ x, L_m ≤ L₂ x ∧ L₂ x ≤ L_M) (hN₂ : ∀ x, N_m ≤ N₂ x ∧ N₂ x ≤ N_M)
    (hK₂ : ∀ x, 0 ≤ K₂ x ∧ K₂ x ≤ K_M)
    (hNLip : ∀ x y, |N₂ x - N₂ y| ≤ Ntilde₂ * |x - y|)
    (hLLip : ∀ x y, |L₂ x - L₂ y| ≤ Ltilde₂ * |x - y|)
    (hKLip : ∀ x y, |K₂ x - K₂ y| ≤ Ktilde₂ * |x - y|) (u v : solidSpace ξ) :
    |phi2 a k N₂ L₂ K₂ ξ (solidExt ξ u) η - phi2 a k N₂ L₂ K₂ ξ (solidExt ξ v) η| ≤
      tildePhi2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ ξ * dist u v := by
  have hcN₂ := continuous_of_abs_sub_le hNLip
  have hcL₂ := continuous_of_abs_sub_le hLLip
  have hcK₂ := continuous_of_abs_sub_le hKLip
  have hLM : 0 < L_M := hLm.trans_le ((hL₂ 0).1.trans (hL₂ 0).2)
  have hNM : 0 ≤ N_M := hNm.le.trans ((hN₂ 0).1.trans (hN₂ 0).2)
  have hLt := lip_nonneg hLLip
  have hLpos : ∀ x, 0 < L₂ x := fun x ↦ hLm.trans_le (hL₂ x).1
  have hNnn : ∀ x, 0 ≤ N₂ x := fun x ↦ hNm.le.trans (hN₂ x).1
  have hi_u := intervalIntegrable_phi2_Icc hξ hξη hLm (fun x ↦ (hL₂ x).1)
    (continuous_solidExt ξ u).continuousOn hcN₂ hcL₂ hcK₂ (a := a)
  have hi_v := intervalIntegrable_phi2_Icc hξ hξη hLm (fun x ↦ (hL₂ x).1)
    (continuous_solidExt ξ v).continuousOn hcN₂ hcL₂ hcK₂ (a := a)
  set C : ℝ := K_M * Ltilde₂ / L_m ^ 2 +
    K_M * L_M * (L_M * Ntilde₂ + N_M * Ltilde₂) / (N_m * L_m ^ 3) + Ktilde₂ / L_m
  have hint_bd : ∫ w in ξ..η,
        |(integE2 a N₂ L₂ ξ (solidExt ξ u) w / (w ^ 2 * L₂ (solidExt ξ u w)) *
            ∫ s in ξ..w, K₂ (solidExt ξ u s) / (s ^ 2 * integE2 a N₂ L₂ ξ (solidExt ξ u) s)) -
          (integE2 a N₂ L₂ ξ (solidExt ξ v) w / (w ^ 2 * L₂ (solidExt ξ v w)) *
            ∫ s in ξ..w, K₂ (solidExt ξ v s) / (s ^ 2 * integE2 a N₂ L₂ ξ (solidExt ξ v) s))| ≤
      ∫ w in ξ..η, (C * dist u v) * ((w ^ 2)⁻¹ * ∫ s in ξ..w, (s ^ 2)⁻¹) := by
    refine intervalIntegral.integral_mono_on hξη (hi_u.sub hi_v).abs
      ((intervalIntegrable_double_inv_sq hξ hξη).const_mul _) fun w hw ↦ ?_
    let I : (ℝ → ℝ) → ℝ := fun z ↦ ∫ s in ξ..w, K₂ (z s) * integE2 a N₂ L₂ s z w * (s ^ 2)⁻¹
    have hI_eq : ∀ z : ℝ → ℝ, Continuous z →
        integE2 a N₂ L₂ ξ z w * ∫ s in ξ..w, K₂ (z s) / (s ^ 2 * integE2 a N₂ L₂ ξ z s) =
          I z := fun z hz ↦ by
      dsimp only [I]; rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le hw.1] at hs
      rw [← integE2_div_integE2_eq hs.1 hs.2 hLm (fun x ↦ (hL₂ x).1) hz.continuousOn hcN₂ hcL₂]
      field_simp [(integE2_pos a N₂ L₂ ξ z s).ne']
    have hI_bd : |I (solidExt ξ v)| ≤ K_M * ∫ s in ξ..w, (s ^ 2)⁻¹ := by
      rw [abs_of_nonneg (intervalIntegral.integral_nonneg hw.1 fun s _ ↦
        mul_nonneg (mul_nonneg (hK₂ _).1 (integE2_pos _ _ _ _ _ _).le)
          (inv_nonneg.mpr (sq_nonneg s)))]
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hw.1
        (innerI_int_solid hξ hw.1 hLm (fun x ↦ (hL₂ x).1) (continuous_solidExt ξ v)
          hcN₂ hcL₂ hcK₂ (a := a))
        ((intervalIntegrable_inv_sq_Icc hξ hw.1).const_mul _) fun s hs ↦ ?_
      exact mul_le_mul_of_nonneg_right
        ((mul_le_of_le_one_right (hK₂ _).1
          (integE2_le_one_on (hξ.le.trans hs.1) hs.2 hLm (fun x ↦ (hL₂ x).1) hNnn)).trans
          (hK₂ _).2) (inv_nonneg.mpr (sq_nonneg s))
    have hI_diff := abs_innerI_sub_le ha hξ hw.1 hLm hNm hL₂ hN₂ hK₂ hNLip hLLip hKLip u v
    have hsplit : (integE2 a N₂ L₂ ξ (solidExt ξ u) w / (w ^ 2 * L₂ (solidExt ξ u w)) *
          ∫ s in ξ..w, K₂ (solidExt ξ u s) / (s ^ 2 * integE2 a N₂ L₂ ξ (solidExt ξ u) s)) -
        (integE2 a N₂ L₂ ξ (solidExt ξ v) w / (w ^ 2 * L₂ (solidExt ξ v w)) *
          ∫ s in ξ..w, K₂ (solidExt ξ v s) / (s ^ 2 * integE2 a N₂ L₂ ξ (solidExt ξ v) s)) =
        (w ^ 2)⁻¹ * ((L₂ (solidExt ξ u w))⁻¹ * (I (solidExt ξ u) - I (solidExt ξ v)) +
          ((L₂ (solidExt ξ v w) - L₂ (solidExt ξ u w)) /
            (L₂ (solidExt ξ u w) * L₂ (solidExt ξ v w))) * I (solidExt ξ v)) := by
      have huI := hI_eq _ (continuous_solidExt ξ u)
      have hvI := hI_eq _ (continuous_solidExt ξ v)
      have hu_rew : integE2 a N₂ L₂ ξ (solidExt ξ u) w / (w ^ 2 * L₂ (solidExt ξ u w)) *
          ∫ s in ξ..w, K₂ (solidExt ξ u s) / (s ^ 2 * integE2 a N₂ L₂ ξ (solidExt ξ u) s) =
          I (solidExt ξ u) / (w ^ 2 * L₂ (solidExt ξ u w)) := by
        rw [← huI]; ring
      have hv_rew : integE2 a N₂ L₂ ξ (solidExt ξ v) w / (w ^ 2 * L₂ (solidExt ξ v w)) *
          ∫ s in ξ..w, K₂ (solidExt ξ v s) / (s ^ 2 * integE2 a N₂ L₂ ξ (solidExt ξ v) s) =
          I (solidExt ξ v) / (w ^ 2 * L₂ (solidExt ξ v w)) := by
        rw [← hvI]; ring
      rw [hu_rew, hv_rew]
      generalize I (solidExt ξ u) = Iu
      generalize I (solidExt ξ v) = Iv
      have hw0 : w ≠ 0 := (hξ.trans_le hw.1).ne'
      field_simp [hw0, (hLpos _).ne']
      ring
    have hL_diff : |L₂ (solidExt ξ v w) - L₂ (solidExt ξ u w)| ≤ Ltilde₂ * dist u v := by
      rw [abs_sub_comm]
      exact (hLLip _ _).trans (mul_le_mul_of_nonneg_left (abs_solidExt_sub_le ξ u v w) hLt)
    have hLinv1 : |(L₂ (solidExt ξ u w))⁻¹| ≤ L_m⁻¹ := by
      rw [abs_of_pos (inv_pos.mpr (hLpos _))]; exact inv_anti₀ hLm (hL₂ _).1
    have hLinv2 : |(L₂ (solidExt ξ v w) - L₂ (solidExt ξ u w)) /
        (L₂ (solidExt ξ u w) * L₂ (solidExt ξ v w))| ≤ (Ltilde₂ / L_m ^ 2) * dist u v := by
      rw [abs_div, abs_of_pos (mul_pos (hLpos _) (hLpos _))]
      have hden_le : L_m ^ 2 ≤ L₂ (solidExt ξ u w) * L₂ (solidExt ξ v w) := by
        rw [sq]; exact mul_le_mul (hL₂ _).1 (hL₂ _).1 hLm.le (hLpos _).le
      exact (div_le_div₀ (by positivity) hL_diff (sq_pos_of_pos hLm) hden_le).trans_eq (by ring)
    have hsum_bd : |(L₂ (solidExt ξ u w))⁻¹ * (I (solidExt ξ u) - I (solidExt ξ v)) +
          ((L₂ (solidExt ξ v w) - L₂ (solidExt ξ u w)) /
            (L₂ (solidExt ξ u w) * L₂ (solidExt ξ v w))) * I (solidExt ξ v)| ≤
        C * dist u v * ∫ s in ξ..w, (s ^ 2)⁻¹ :=
      calc _ ≤ |(L₂ (solidExt ξ u w))⁻¹| * |I (solidExt ξ u) - I (solidExt ξ v)| +
              |(L₂ (solidExt ξ v w) - L₂ (solidExt ξ u w)) /
                (L₂ (solidExt ξ u w) * L₂ (solidExt ξ v w))| * |I (solidExt ξ v)| :=
            (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
        _ ≤ L_m⁻¹ * ((Ktilde₂ + K_M * L_M * (L_M * Ntilde₂ + N_M * Ltilde₂) / (N_m * L_m ^ 2)) *
              dist u v * ∫ s in ξ..w, (s ^ 2)⁻¹) +
              ((Ltilde₂ / L_m ^ 2) * dist u v) * (K_M * ∫ s in ξ..w, (s ^ 2)⁻¹) := by gcongr
        _ = C * dist u v * ∫ s in ξ..w, (s ^ 2)⁻¹ := by dsimp only [C]; ring
    rw [hsplit, abs_mul, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg w))]
    exact (mul_le_mul_of_nonneg_left hsum_bd (inv_nonneg.mpr (sq_nonneg w))).trans_eq (by ring)
  have hC : 0 ≤ C := by
    have hKt := lip_nonneg hKLip
    have hKM : 0 ≤ K_M := (hK₂ 0).1.trans (hK₂ 0).2
    have hNt := lip_nonneg hNLip
    dsimp only [C]; positivity
  have h_dbl : ∫ w in ξ..η, (C * dist u v) * ((w ^ 2)⁻¹ * ∫ s in ξ..w, (s ^ 2)⁻¹) ≤
      (C * dist u v) * (1 / (2 * ξ ^ 2)) := by
    rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (integral_inv_sq_mul_le_half_sq hξ hξη)
      (mul_nonneg hC dist_nonneg)
  have hk_nn : 0 ≤ k ^ 2 / (16 * a ^ 2 * Real.pi ^ 2) := by positivity
  rw [phi2_def, phi2_def, ← mul_sub, abs_mul, abs_of_nonneg hk_nn,
    ← intervalIntegral.integral_sub hi_u hi_v]
  have hnorm0 :
      ‖∫ w in ξ..η, ((integE2 a N₂ L₂ ξ (solidExt ξ u) w / (w ^ 2 * L₂ (solidExt ξ u w)) *
            ∫ s in ξ..w, K₂ (solidExt ξ u s) / (s ^ 2 * integE2 a N₂ L₂ ξ (solidExt ξ u) s)) -
          (integE2 a N₂ L₂ ξ (solidExt ξ v) w / (w ^ 2 * L₂ (solidExt ξ v w)) *
            ∫ s in ξ..w, K₂ (solidExt ξ v s) / (s ^ 2 * integE2 a N₂ L₂ ξ (solidExt ξ v) s)))‖ ≤
        ∫ w in ξ..η,
          ‖(integE2 a N₂ L₂ ξ (solidExt ξ u) w / (w ^ 2 * L₂ (solidExt ξ u w)) *
              ∫ s in ξ..w, K₂ (solidExt ξ u s) / (s ^ 2 * integE2 a N₂ L₂ ξ (solidExt ξ u) s)) -
            (integE2 a N₂ L₂ ξ (solidExt ξ v) w / (w ^ 2 * L₂ (solidExt ξ v w)) *
              ∫ s in ξ..w, K₂ (solidExt ξ v s) / (s ^ 2 * integE2 a N₂ L₂ ξ (solidExt ξ v) s))‖ :=
    intervalIntegral.norm_integral_le_integral_norm hξη
  have hnorm :
      |∫ w in ξ..η, ((integE2 a N₂ L₂ ξ (solidExt ξ u) w / (w ^ 2 * L₂ (solidExt ξ u w)) *
            ∫ s in ξ..w, K₂ (solidExt ξ u s) / (s ^ 2 * integE2 a N₂ L₂ ξ (solidExt ξ u) s)) -
          (integE2 a N₂ L₂ ξ (solidExt ξ v) w / (w ^ 2 * L₂ (solidExt ξ v w)) *
            ∫ s in ξ..w, K₂ (solidExt ξ v s) / (s ^ 2 * integE2 a N₂ L₂ ξ (solidExt ξ v) s)))| ≤
        ∫ w in ξ..η,
          |(integE2 a N₂ L₂ ξ (solidExt ξ u) w / (w ^ 2 * L₂ (solidExt ξ u w)) *
              ∫ s in ξ..w, K₂ (solidExt ξ u s) / (s ^ 2 * integE2 a N₂ L₂ ξ (solidExt ξ u) s)) -
            (integE2 a N₂ L₂ ξ (solidExt ξ v) w / (w ^ 2 * L₂ (solidExt ξ v w)) *
              ∫ s in ξ..w,
                K₂ (solidExt ξ v s) / (s ^ 2 * integE2 a N₂ L₂ ξ (solidExt ξ v) s))| := by
    simpa only [Real.norm_eq_abs] using hnorm0
  calc _ ≤ k ^ 2 / (16 * a ^ 2 * Real.pi ^ 2) * ∫ w in ξ..η,
          |(integE2 a N₂ L₂ ξ (solidExt ξ u) w / (w ^ 2 * L₂ (solidExt ξ u w)) *
              ∫ s in ξ..w, K₂ (solidExt ξ u s) / (s ^ 2 * integE2 a N₂ L₂ ξ (solidExt ξ u) s)) -
            (integE2 a N₂ L₂ ξ (solidExt ξ v) w / (w ^ 2 * L₂ (solidExt ξ v w)) *
              ∫ s in ξ..w, K₂ (solidExt ξ v s) / (s ^ 2 * integE2 a N₂ L₂ ξ (solidExt ξ v) s))| :=
        mul_le_mul_of_nonneg_left hnorm hk_nn
    _ ≤ k ^ 2 / (16 * a ^ 2 * Real.pi ^ 2) * ((C * dist u v) * (1 / (2 * ξ ^ 2))) :=
        mul_le_mul_of_nonneg_left (hint_bd.trans h_dbl) hk_nn
    _ = tildePhi2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ ξ * dist u v := by
        rw [tildePhi2Rep_def]; dsimp only [C]; ring

/-- Asymptotic Lipschitz bound for `phi2Inf` on `solidSpace ξ`. -/
theorem abs_phi2Inf_sub_le {a k K_M N_m N_M L_m L_M Ntilde₂ Ltilde₂ Ktilde₂ ξ : ℝ}
    {N₂ L₂ K₂ : ℝ → ℝ} (ha : 0 < a) (hξ : 0 < ξ) (hLm : 0 < L_m) (hNm : 0 < N_m)
    (hL₂ : ∀ x, L_m ≤ L₂ x ∧ L₂ x ≤ L_M) (hN₂ : ∀ x, N_m ≤ N₂ x ∧ N₂ x ≤ N_M)
    (hK₂ : ∀ x, 0 ≤ K₂ x ∧ K₂ x ≤ K_M)
    (hNLip : ∀ x y, |N₂ x - N₂ y| ≤ Ntilde₂ * |x - y|)
    (hLLip : ∀ x y, |L₂ x - L₂ y| ≤ Ltilde₂ * |x - y|)
    (hKLip : ∀ x y, |K₂ x - K₂ y| ≤ Ktilde₂ * |x - y|) (u v : solidSpace ξ) :
    |phi2Inf a k N₂ L₂ K₂ ξ (solidExt ξ u) - phi2Inf a k N₂ L₂ K₂ ξ (solidExt ξ v)| ≤
      tildePhi2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ ξ * dist u v := by
  have hcN₂ := continuous_of_abs_sub_le hNLip
  have hcL₂ := continuous_of_abs_sub_le hLLip
  have hcK₂ := continuous_of_abs_sub_le hKLip
  have h1 := (tendsto_phi2_atTop hξ hLm (fun x ↦ (hL₂ x).1) (fun x ↦ hNm.le.trans (hN₂ x).1)
    hK₂ (continuous_solidExt ξ u).continuousOn hcN₂ hcL₂ hcK₂ (a := a) (k := k)).sub
    (tendsto_phi2_atTop hξ hLm (fun x ↦ (hL₂ x).1) (fun x ↦ hNm.le.trans (hN₂ x).1)
      hK₂ (continuous_solidExt ξ v).continuousOn hcN₂ hcL₂ hcK₂ (a := a) (k := k))
  refine le_of_tendsto h1.abs ?_
  filter_upwards [Filter.eventually_ge_atTop ξ] with η hξη
  exact abs_phi2_sub_le ha hξ hξη hLm hNm hL₂ hN₂ hK₂ hNLip hLLip hKLip u v


end StefanJoule
end Papers.arxiv_2311_03165

end
