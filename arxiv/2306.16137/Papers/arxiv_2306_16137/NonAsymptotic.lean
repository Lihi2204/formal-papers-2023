/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mirza Karamehmedović, Faouzi Triki,
   "Localization and the landscape function for regular Sturm-Liouville operators",
   arXiv:2306.16137, https://arxiv.org/abs/2306.16137. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_16137.Liouville

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Non-Asymptotic Localization Bounds and Model Mode Asymptotics

Formalizes Lemma 1 (`lemma:norms`), Theorem 1 (`thm:non-asymptotic`), and Remarks 1–3
(`eqn:alpha_f`, `eqn:flim`, `eqn:bvc`) of `arXiv:2306.16137`
(`main.tex`, lines 67–160 and 245–309).

## Main declarations

* `integral_sin_sq_sub`, `integral_integral_sin_sq_sub_eq`, `integral_integral_sin_sq_sub_le`,
  `integral_volterraApply_sq_le`, `lpNormReal_two_volterraApply_le`: `L²` kernel estimates and
  Volterra operator norm bound (`lemma:norms`).
* `integral_integral_sin_sq_sub_sq_eq`, `integral_integral_sin_sq_sub_sq_le`,
  `integral_volterraApply_pow_four_le`, `lpNormReal_four_volterraApply_le`: `L⁴` kernel estimates
  and Volterra operator norm bound (`lemma:norms`).
* `one_sub_boundA_mul_lpNormReal_two_le`, `le_one_add_boundA_mul_lpNormReal_two`,
  `one_sub_boundB_mul_lpNormReal_four_le`, `le_one_add_boundB_mul_lpNormReal_four`,
  `locCoeff_liouvilleMode_div_modelMode_bounds`: intermediate `L²`, `L⁴`, and localization
  coefficient bounds for Liouville-transformed modes (`main.tex:287-308`).
* `nonAsymptotic_locCoeff_bounds`, `nonAsymptotic_locCoeff_bounds_of_isWeakEigenpair`:
  non-asymptotic lower and upper bounds on `α(φ_λ) / α(Φ_λ)` (`thm:non-asymptotic`).
* `locCoeff_modelMode_eq`, `locCoeff_modelMode_pos`, `locCoeff_modelMode_dirichlet`,
  `locCoeff_modelMode_asymptotic`, `tendsto_locCoeff_modelMode`,
  `strictMonoOn_nonAsymptoticLowerFactor`: closed-form formula, Dirichlet invariance, high-frequency
  limit `2B/3`, and monotonicity of the non-asymptotic lower bound (Remarks 1–3).

## Source correspondence

Formalizes `main.tex` (`arXiv:2306.16137`), lines 67–160 and
245–309 (`lemma:norms`, `thm:non-asymptotic`, `eqn:alpha_f`, `eqn:flim`, `eqn:bvc`).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Interval Topology

namespace Papers.arxiv_2306_16137

/-! ### 1. Integral and `L^t` Norm Helpers -/

section IntegralHelpers

private lemma continuousOn_modelMode (lam : ℝ) (s : Set ℝ) :
    ContinuousOn (modelMode lam) s := by
  rw [modelMode_def]
  exact (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn

private lemma hasDerivAt_cos_mul (μ y : ℝ) :
    HasDerivAt (fun s ↦ Real.cos (μ * s)) (-Real.sin (μ * y) * μ) y := by
  have hlin : HasDerivAt (fun s ↦ μ * s) μ y := by
    simpa using (hasDerivAt_id y).const_mul μ
  simpa only [Function.comp_def] using (Real.hasDerivAt_cos (μ * y)).comp y hlin

private lemma hasDerivAt_sin_mul (μ y : ℝ) :
    HasDerivAt (fun s ↦ Real.sin (μ * s)) (Real.cos (μ * y) * μ) y := by
  have hlin : HasDerivAt (fun s ↦ μ * s) μ y := by
    simpa using (hasDerivAt_id y).const_mul μ
  simpa only [Function.comp_def] using (Real.hasDerivAt_sin (μ * y)).comp y hlin

private lemma intervalIntegral_mul_sq_le {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b)) :
    (∫ x in a..b, f x * g x) ^ 2 ≤ (∫ x in a..b, f x ^ 2) * (∫ x in a..b, g x ^ 2) := by
  set A : ℝ := ∫ x in a..b, f x ^ 2
  set C : ℝ := ∫ x in a..b, f x * g x
  set D : ℝ := ∫ x in a..b, g x ^ 2
  have hA_nonneg : 0 ≤ A := intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
  have hD_nonneg : 0 ≤ D := intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
  have hA_int : IntervalIntegrable (fun x ↦ f x ^ 2) volume a b :=
    (hf.pow 2).intervalIntegrable_of_Icc hab
  have hC_int : IntervalIntegrable (fun x ↦ f x * g x) volume a b :=
    (hf.mul hg).intervalIntegrable_of_Icc hab
  have hD_int : IntervalIntegrable (fun x ↦ g x ^ 2) volume a b :=
    (hg.pow 2).intervalIntegrable_of_Icc hab
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * C + D := by
    intro t
    have hnonneg : 0 ≤ ∫ x in a..b, (t * f x - g x) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
    have hexp : ∫ x in a..b, (t * f x - g x) ^ 2 = t ^ 2 * A - 2 * t * C + D := by
      have hcongr : ∫ x in a..b, (t * f x - g x) ^ 2 =
          ∫ x in a..b, (t ^ 2 * f x ^ 2 - 2 * t * (f x * g x) + g x ^ 2) :=
        intervalIntegral.integral_congr fun x _ ↦ by ring
      rw [hcongr, intervalIntegral.integral_add ((hA_int.const_mul _).sub (hC_int.const_mul _))
        hD_int, intervalIntegral.integral_sub (hA_int.const_mul _) (hC_int.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    linarith
  by_cases hA0 : A = 0
  · have hC0 : C = 0 := by
      by_contra hC
      have hq := hquad ((D + 1) / (2 * C))
      rw [hA0, mul_zero, zero_sub] at hq
      have hcancel : 2 * ((D + 1) / (2 * C)) * C = D + 1 := by field_simp [hC]
      linarith
    rw [hA0, hC0]
    norm_num
  · have hA_pos : 0 < A := lt_of_le_of_ne hA_nonneg (Ne.symm hA0)
    have hq := hquad (C / A)
    have halg : (C / A) ^ 2 * A - 2 * (C / A) * C + D = D - C ^ 2 / A := by
      field_simp [hA0]
      ring
    rw [halg] at hq
    have hdiv : C ^ 2 / A ≤ D := by linarith
    have hmul := (div_le_iff₀ hA_pos).mp hdiv
    linarith [mul_comm D A]

private lemma intervalIntegral_mono_right_of_nonneg {B y : ℝ} (hy0 : 0 ≤ y) (hyB : y ≤ B)
    {h : ℝ → ℝ} (hh_int : IntervalIntegrable h volume 0 B)
    (hh_nonneg : ∀ z ∈ Icc 0 B, 0 ≤ h z) :
    ∫ z in (0 : ℝ)..y, h z ≤ ∫ z in (0 : ℝ)..B, h z := by
  have hy_sub : Icc y B ⊆ Icc 0 B := Icc_subset_Icc_left hy0
  have hy_uIcc : y ∈ [[0, B]] := (uIcc_of_le (hy0.trans hyB)).symm ▸ ⟨hy0, hyB⟩
  have h1 : IntervalIntegrable h volume 0 y := hh_int.mono_set (uIcc_subset_uIcc_left hy_uIcc)
  have h2 : IntervalIntegrable h volume y B := hh_int.mono_set (uIcc_subset_uIcc_right hy_uIcc)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals h1 h2
  have htail : 0 ≤ ∫ z in y..B, h z :=
    intervalIntegral.integral_nonneg hyB fun z hz ↦ hh_nonneg z (hy_sub hz)
  linarith

private lemma lpNormReal_const_mul {t a b : ℝ} (ht : 0 < t) (hab : a ≤ b) (c : ℝ) (u : ℝ → ℝ) :
    lpNormReal t a b (fun x ↦ c * u x) = |c| * lpNormReal t a b u := by
  rw [lpNormReal_def, lpNormReal_def]
  have hcongr : ∫ x in a..b, |c * u x| ^ t = |c| ^ t * ∫ x in a..b, |u x| ^ t := by
    have h1 : ∫ x in a..b, |c * u x| ^ t = ∫ x in a..b, |c| ^ t * |u x| ^ t :=
      intervalIntegral.integral_congr fun x _ ↦ by
        rw [abs_mul, Real.mul_rpow (abs_nonneg c) (abs_nonneg (u x))]
    rw [h1, intervalIntegral.integral_const_mul]
  have hI : 0 ≤ ∫ x in a..b, |u x| ^ t :=
    intervalIntegral.integral_nonneg hab fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  rw [hcongr, Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) t) hI, ← Real.rpow_mul (abs_nonneg c),
    mul_one_div_cancel ht.ne', Real.rpow_one]

private lemma memLp_of_continuousOn_Icc {a b : ℝ} {u : ℝ → ℝ}
    (hu : ContinuousOn u (Icc a b)) (p : ℝ≥0∞) :
    MemLp u p (volume.restrict (Ioo a b)) := by
  have hmeas : AEStronglyMeasurable u (volume.restrict (Ioo a b)) :=
    (hu.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  have hfin : Fact (volume (Ioo a b) < ⊤) := ⟨measure_Ioo_lt_top⟩
  refine MemLp.of_bound hmeas (supNormOn a b u) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [Real.norm_eq_abs]
  exact abs_le_supNormOn hu (Ioo_subset_Icc_self hx)

private lemma lpNormReal_add_le_of_continuousOn {t a b : ℝ} (ht : 1 ≤ t) (hab : a ≤ b)
    {u v : ℝ → ℝ} (hu : ContinuousOn u (Icc a b)) (hv : ContinuousOn v (Icc a b)) :
    lpNormReal t a b (u + v) ≤ lpNormReal t a b u + lpNormReal t a b v := by
  set p : ℝ≥0∞ := ENNReal.ofReal t
  have hu_mem : MemLp u p (volume.restrict (Ioo a b)) := memLp_of_continuousOn_Icc hu p
  have hv_mem : MemLp v p (volume.restrict (Ioo a b)) := memLp_of_continuousOn_Icc hv p
  have huv_mem : MemLp (u + v) p (volume.restrict (Ioo a b)) :=
    memLp_of_continuousOn_Icc (hu.add hv) p
  rw [lpNormReal_eq_eLpNorm_toReal ht hab huv_mem, lpNormReal_eq_eLpNorm_toReal ht hab hu_mem,
    lpNormReal_eq_eLpNorm_toReal ht hab hv_mem]
  have hp1 : 1 ≤ p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ht
  have htri : eLpNorm (u + v) p (volume.restrict (Ioo a b)) ≤
      eLpNorm u p (volume.restrict (Ioo a b)) + eLpNorm v p (volume.restrict (Ioo a b)) :=
    eLpNorm_add_le hp1
  have hsum_top : eLpNorm u p (volume.restrict (Ioo a b)) +
      eLpNorm v p (volume.restrict (Ioo a b)) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨hu_mem.eLpNorm_ne_top, hv_mem.eLpNorm_ne_top⟩
  rw [← ENNReal.toReal_add hu_mem.eLpNorm_ne_top hv_mem.eLpNorm_ne_top]
  exact ENNReal.toReal_mono hsum_top htri

private lemma abs_lpNormReal_sub_le_of_continuousOn {t a b : ℝ} (ht : 1 ≤ t) (hab : a ≤ b)
    {u v : ℝ → ℝ} (hu : ContinuousOn u (Icc a b)) (hv : ContinuousOn v (Icc a b)) :
    |lpNormReal t a b u - lpNormReal t a b v| ≤ lpNormReal t a b (u - v) := by
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
  rw [abs_sub_le_iff]
  refine ⟨?_, ?_⟩
  · have hu_eq : u = (u - v) + v := by ext x; simp
    have htri := lpNormReal_add_le_of_continuousOn ht hab (hu.sub hv) hv
    rw [← hu_eq] at htri
    linarith
  · have hv_eq : v = (v - u) + u := by ext x; simp
    have htri := lpNormReal_add_le_of_continuousOn ht hab (hv.sub hu) hu
    rw [← hv_eq] at htri
    have hneg : lpNormReal t a b (v - u) = lpNormReal t a b (u - v) := by
      have hcongr : v - u = fun x ↦ (-1 : ℝ) * (u - v) x := by ext x; simp
      rw [hcongr, lpNormReal_const_mul ht_pos hab, abs_neg, abs_one, one_mul]
    linarith

private lemma lpNormReal_pos_of_continuousOn {t a b : ℝ} (ht : 0 < t) (hab : a < b)
    {u : ℝ → ℝ} (hu : ContinuousOn u (Icc a b)) (hne : ∃ x ∈ Icc a b, u x ≠ 0) :
    0 < lpNormReal t a b u := by
  rw [lpNormReal_def]
  refine Real.rpow_pos_of_pos ?_ _
  obtain ⟨x₀, hx₀, hux₀⟩ := hne
  have hint : IntervalIntegrable (fun x ↦ |u x| ^ t) volume a b :=
    ((hu.abs).rpow_const fun _ _ ↦ Or.inr ht.le).intervalIntegrable_of_Icc hab.le
  have hnonneg : ∀ x : ℝ, 0 ≤ |u x| ^ t := fun x ↦ Real.rpow_nonneg (abs_nonneg _) _
  rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae (Eventually.of_forall hnonneg) hint]
  refine ⟨hab, ?_⟩
  have hcont_Ioo : ContinuousOn u (Ioo a b) := hu.mono Ioo_subset_Icc_self
  have hx₀' : x₀ ∈ closure (Ioo a b) := (closure_Ioo hab.ne).symm ▸ hx₀
  have hnhds : ∀ᶠ x in 𝓝[Ioo a b] x₀, u x ≠ 0 :=
    ((hu x₀ hx₀).tendsto.mono_left (nhdsWithin_mono x₀ Ioo_subset_Icc_self)).eventually
      (isOpen_ne.mem_nhds hux₀)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp hnhds
  obtain ⟨y, hyI, hyd⟩ := Metric.mem_closure_iff.mp hx₀' δ hδ
  have hy_mem : y ∈ {x ∈ Ioo a b | u x ≠ 0} :=
    ⟨hyI, hball ⟨Metric.mem_ball.mpr (by simpa [Real.dist_eq, dist_comm] using hyd), hyI⟩⟩
  have hopen : IsOpen {x ∈ Ioo a b | u x ≠ 0} :=
    hcont_Ioo.isOpen_inter_preimage isOpen_Ioo isOpen_ne
  have hpos_meas : 0 < volume {x ∈ Ioo a b | u x ≠ 0} := hopen.measure_pos volume ⟨y, hy_mem⟩
  refine hpos_meas.trans_le (measure_mono fun x ⟨hxI, hux⟩ ↦ ?_)
  refine ⟨Function.mem_support.mpr ?_, Ioo_subset_Ioc_self hxI⟩
  exact (Real.rpow_pos_of_pos (abs_pos.mpr hux) t).ne'

private lemma abs_volterraApply_le_integral_mul {L : ℝ} (op : SturmLiouville.RegularOperator 0 L)
    (lam : ℝ) (u : ℝ → ℝ) {y : ℝ} (hy : 0 ≤ y) :
    |volterraApply op lam u y| ≤
      ∫ z in (0 : ℝ)..y,
        |Real.sin (Real.sqrt lam * (y - z))| * |liouvillePotential op z * u z| := by
  rw [volterraApply_apply]
  calc |∫ z in (0 : ℝ)..y,
          liouvillePotential op z * Real.sin (Real.sqrt lam * (y - z)) * u z|
      ≤ ∫ z in (0 : ℝ)..y,
          |liouvillePotential op z * Real.sin (Real.sqrt lam * (y - z)) * u z| :=
        intervalIntegral.abs_integral_le_integral_abs hy
    _ = ∫ z in (0 : ℝ)..y,
          |Real.sin (Real.sqrt lam * (y - z))| * |liouvillePotential op z * u z| :=
        intervalIntegral.integral_congr fun z _ ↦ by
          rw [abs_mul, abs_mul, abs_mul]
          ring

private lemma continuousOn_volterraApply {L : ℝ} (op : SturmLiouville.RegularOperator 0 L)
    (hp2 : ContDiffOn ℝ 2 op.p (Icc 0 L)) (hw2 : ContDiffOn ℝ 2 op.w (Icc 0 L))
    (lam : ℝ) {u : ℝ → ℝ} (hu : ContinuousOn u (Icc 0 (liouvilleLength op))) :
    ContinuousOn (volterraApply op lam u) (Icc 0 (liouvilleLength op)) := by
  have hQ_cont := continuousOn_liouvillePotential op hp2 hw2
  have hB := liouvilleLength_pos op
  set B : ℝ := liouvilleLength op
  set μ : ℝ := Real.sqrt lam
  set Q : ℝ → ℝ := liouvillePotential op
  have hvol : ∀ y ∈ Icc 0 B,
      volterraApply op lam u y =
        (Real.sin (μ * y) * ∫ z in (0 : ℝ)..y, Q z * Real.cos (μ * z) * u z) -
        (Real.cos (μ * y) * ∫ z in (0 : ℝ)..y, Q z * Real.sin (μ * z) * u z) := by
    intro y hy
    have hsub : Icc 0 y ⊆ Icc 0 B := Icc_subset_Icc_right hy.2
    have h1_int : IntervalIntegrable (fun z ↦ Q z * Real.cos (μ * z) * u z) volume 0 y :=
      (((hQ_cont.mono hsub).mul (Real.continuous_cos.comp
        (continuous_const.mul continuous_id)).continuousOn).mul
        (hu.mono hsub)).intervalIntegrable_of_Icc hy.1
    have h2_int : IntervalIntegrable (fun z ↦ Q z * Real.sin (μ * z) * u z) volume 0 y :=
      (((hQ_cont.mono hsub).mul (Real.continuous_sin.comp
        (continuous_const.mul continuous_id)).continuousOn).mul
        (hu.mono hsub)).intervalIntegrable_of_Icc hy.1
    have hI1_eq : (Real.sin (μ * y) * ∫ z in (0 : ℝ)..y, Q z * Real.cos (μ * z) * u z) =
        ∫ z in (0 : ℝ)..y, Real.sin (μ * y) * (Q z * Real.cos (μ * z) * u z) :=
      (intervalIntegral.integral_const_mul _ _).symm
    have hI2_eq : (Real.cos (μ * y) * ∫ z in (0 : ℝ)..y, Q z * Real.sin (μ * z) * u z) =
        ∫ z in (0 : ℝ)..y, Real.cos (μ * y) * (Q z * Real.sin (μ * z) * u z) :=
      (intervalIntegral.integral_const_mul _ _).symm
    rw [volterraApply_apply, hI1_eq, hI2_eq,
      ← intervalIntegral.integral_sub (h1_int.const_mul _) (h2_int.const_mul _)]
    refine intervalIntegral.integral_congr fun z _ ↦ ?_
    dsimp only [μ]
    rw [mul_sub, Real.sin_sub]
    ring
  have h0_uIcc : (0 : ℝ) ∈ [[0, B]] := by
    rw [uIcc_of_le hB.le]
    exact left_mem_Icc.mpr hB.le
  have hI1 : ContinuousOn (fun y ↦ ∫ z in (0 : ℝ)..y, Q z * Real.cos (μ * z) * u z) (Icc 0 B) := by
    rw [← uIcc_of_le hB.le]
    exact intervalIntegral.continuousOn_primitive_interval'
      (((hQ_cont.mul (Real.continuous_cos.comp
        (continuous_const.mul continuous_id)).continuousOn).mul hu).intervalIntegrable_of_Icc
        hB.le) h0_uIcc
  have hI2 : ContinuousOn (fun y ↦ ∫ z in (0 : ℝ)..y, Q z * Real.sin (μ * z) * u z) (Icc 0 B) := by
    rw [← uIcc_of_le hB.le]
    exact intervalIntegral.continuousOn_primitive_interval'
      (((hQ_cont.mul (Real.continuous_sin.comp
        (continuous_const.mul continuous_id)).continuousOn).mul hu).intervalIntegrable_of_Icc
        hB.le) h0_uIcc
  have hsin_c : ContinuousOn (fun y ↦ Real.sin (μ * y)) (Icc 0 B) :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn
  have hcos_c : ContinuousOn (fun y ↦ Real.cos (μ * y)) (Icc 0 B) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn
  refine ContinuousOn.congr ((hsin_c.mul hI1).sub (hcos_c.mul hI2)) fun y hy ↦ ?_
  simp only [Pi.sub_apply, Pi.mul_apply]
  exact hvol y hy

end IntegralHelpers

/-! ### 2. Lemma 1: Volterra Kernel and Operator Norm Bounds (`lemma:norms`) -/

section Lemma1

/-- Exact `L²(0, y)` norm squared of the Volterra sine kernel (`main.tex:278`). -/
theorem integral_sin_sq_sub {lam y : ℝ} (hlam : 0 < lam) (hy : 0 ≤ y) :
    ∫ z in (0 : ℝ)..y, Real.sin (Real.sqrt lam * (y - z)) ^ 2 =
      y / 2 - Real.cos (Real.sqrt lam * y) * Real.sin (Real.sqrt lam * y) /
        (2 * Real.sqrt lam) := by
  set μ : ℝ := Real.sqrt lam
  have hμ : 0 < μ := Real.sqrt_pos.mpr hlam
  let F : ℝ → ℝ := fun z ↦
    z / 2 + Real.cos (μ * (y - z)) * Real.sin (μ * (y - z)) / (2 * μ)
  have hF_deriv : ∀ z ∈ Ioo 0 y, HasDerivAt F (Real.sin (μ * (y - z)) ^ 2) z := by
    intro z _
    have hlin : HasDerivAt (fun s ↦ μ * (y - s)) (-μ) z := by
      simpa using ((hasDerivAt_const z y).sub (hasDerivAt_id z)).const_mul μ
    have hcos : HasDerivAt (fun s ↦ Real.cos (μ * (y - s)))
        (-Real.sin (μ * (y - z)) * (-μ)) z := by
      simpa only [Function.comp_def] using (Real.hasDerivAt_cos (μ * (y - z))).comp z hlin
    have hsin : HasDerivAt (fun s ↦ Real.sin (μ * (y - s)))
        (Real.cos (μ * (y - z)) * (-μ)) z := by
      simpa only [Function.comp_def] using (Real.hasDerivAt_sin (μ * (y - z))).comp z hlin
    have hd := ((hasDerivAt_id z).div_const 2).add ((hcos.mul hsin).div_const (2 * μ))
    refine hd.congr_deriv ?_
    have hsc : Real.sin (μ * (y - z)) ^ 2 + Real.cos (μ * (y - z)) ^ 2 = 1 :=
      Real.sin_sq_add_cos_sq _
    have halg : (1 : ℝ) / 2 +
        (-Real.sin (μ * (y - z)) * (-μ) * Real.sin (μ * (y - z)) +
          Real.cos (μ * (y - z)) * (Real.cos (μ * (y - z)) * (-μ))) / (2 * μ) =
        1 / 2 + (Real.sin (μ * (y - z)) ^ 2 - Real.cos (μ * (y - z)) ^ 2) / 2 := by
      field_simp [hμ.ne']
      ring
    rw [halg]
    linarith
  have hF_cont : ContinuousOn F (Icc 0 y) := by
    have h1 : Continuous (fun z ↦ μ * (y - z)) :=
      continuous_const.mul (continuous_const.sub continuous_id)
    exact ((continuous_id.div_const 2).add
      (((Real.continuous_cos.comp h1).mul (Real.continuous_sin.comp h1)).div_const (2 * μ))
      ).continuousOn
  have hint : IntervalIntegrable (fun z ↦ Real.sin (μ * (y - z)) ^ 2) volume 0 y :=
    ((Real.continuous_sin.comp (continuous_const.mul
      (continuous_const.sub continuous_id))).pow 2).continuousOn.intervalIntegrable_of_Icc hy
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hy hF_cont hF_deriv hint]
  simp [F]

/-- Double integral identity for the squared `L²` Volterra sine kernel (`main.tex:278`). -/
theorem integral_integral_sin_sq_sub_eq {lam B : ℝ} (hlam : 0 < lam) (hB : 0 ≤ B) :
    ∫ y in (0 : ℝ)..B, (∫ z in (0 : ℝ)..y, Real.sin (Real.sqrt lam * (y - z)) ^ 2) =
      (B ^ 2 - Real.sin (Real.sqrt lam * B) ^ 2 / lam) / 4 := by
  set μ : ℝ := Real.sqrt lam
  have hμ : 0 < μ := Real.sqrt_pos.mpr hlam
  have hμ_sq : μ ^ 2 = lam := Real.sq_sqrt hlam.le
  have hcongr : ∫ y in (0 : ℝ)..B, (∫ z in (0 : ℝ)..y, Real.sin (μ * (y - z)) ^ 2) =
      ∫ y in (0 : ℝ)..B, (y / 2 - Real.cos (μ * y) * Real.sin (μ * y) / (2 * μ)) :=
    intervalIntegral.integral_congr fun y hy ↦ by
      rw [uIcc_of_le hB] at hy
      exact integral_sin_sq_sub hlam hy.1
  rw [hcongr]
  let G : ℝ → ℝ := fun y ↦ y ^ 2 / 4 - Real.sin (μ * y) ^ 2 / (4 * μ ^ 2)
  have hG_deriv : ∀ y ∈ Ioo 0 B,
      HasDerivAt G (y / 2 - Real.cos (μ * y) * Real.sin (μ * y) / (2 * μ)) y := by
    intro y _
    have hsin := hasDerivAt_sin_mul μ y
    have hd := (((hasDerivAt_id y).pow 2).div_const 4).sub ((hsin.pow 2).div_const (4 * μ ^ 2))
    refine hd.congr_deriv ?_
    dsimp only [id_eq, Pi.pow_apply]
    field_simp [hμ.ne']
    ring
  have hG_cont : ContinuousOn G (Icc 0 B) :=
    (((continuous_id.pow 2).div_const 4).sub
      (((Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow 2).div_const
        (4 * μ ^ 2))).continuousOn
  have hint : IntervalIntegrable
      (fun y ↦ y / 2 - Real.cos (μ * y) * Real.sin (μ * y) / (2 * μ)) volume 0 B :=
    (((continuous_id.div_const 2).sub
      (((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_id))).div_const (2 * μ))
      )).continuousOn.intervalIntegrable_of_Icc hB
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hB hG_cont hG_deriv hint]
  simp only [G, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, mul_zero,
    Real.sin_zero, sub_self, sub_zero, hμ_sq]
  ring

/-- Upper bound `B² / 4` on the double integral of the `L²` Volterra sine kernel (`main.tex:278`).
-/
theorem integral_integral_sin_sq_sub_le {lam B : ℝ} (hlam : 0 < lam) (hB : 0 ≤ B) :
    ∫ y in (0 : ℝ)..B, (∫ z in (0 : ℝ)..y, Real.sin (Real.sqrt lam * (y - z)) ^ 2) ≤
      B ^ 2 / 4 := by
  rw [integral_integral_sin_sq_sub_eq hlam hB]
  have hnonneg : 0 ≤ Real.sin (Real.sqrt lam * B) ^ 2 / lam :=
    div_nonneg (sq_nonneg _) hlam.le
  linarith

/-- `L²` integral norm bound for the Volterra operator `K_Q` (`lemma:norms`, `main.tex:268`). -/
theorem integral_volterraApply_sq_le {L : ℝ} (op : SturmLiouville.RegularOperator 0 L)
    (hp2 : ContDiffOn ℝ 2 op.p (Icc 0 L)) (hw2 : ContDiffOn ℝ 2 op.w (Icc 0 L))
    {lam : ℝ} (hlam : 0 < lam) {u : ℝ → ℝ}
    (hu : ContinuousOn u (Icc 0 (liouvilleLength op))) :
    ∫ y in (0 : ℝ)..liouvilleLength op, volterraApply op lam u y ^ 2 ≤
      (liouvilleLength op ^ 2 / 4) *
        supNormOn 0 (liouvilleLength op) (liouvillePotential op) ^ 2 *
        ∫ y in (0 : ℝ)..liouvilleLength op, u y ^ 2 := by
  have hB : 0 < liouvilleLength op := liouvilleLength_pos op
  have hQ_cont := continuousOn_liouvillePotential op hp2 hw2
  set B : ℝ := liouvilleLength op
  set μ : ℝ := Real.sqrt lam
  set Q : ℝ → ℝ := liouvillePotential op
  have hu2_int : IntervalIntegrable (fun z ↦ u z ^ 2) volume 0 B :=
    (hu.pow 2).intervalIntegrable_of_Icc hB.le
  have hu2_nonneg : 0 ≤ ∫ z in (0 : ℝ)..B, u z ^ 2 :=
    intervalIntegral.integral_nonneg hB.le fun _ _ ↦ sq_nonneg _
  have hpt : ∀ y ∈ Icc 0 B,
      volterraApply op lam u y ^ 2 ≤
        supNormOn 0 B Q ^ 2 * (∫ z in (0 : ℝ)..y, Real.sin (μ * (y - z)) ^ 2) *
          (∫ z in (0 : ℝ)..B, u z ^ 2) := by
    intro y hy
    have hsub : Icc 0 y ⊆ Icc 0 B := Icc_subset_Icc_right hy.2
    have hsin_cont : ContinuousOn (fun z ↦ Real.sin (μ * (y - z))) (Icc 0 y) :=
      (Real.continuous_sin.comp (continuous_const.mul
        (continuous_const.sub continuous_id))).continuousOn
    have h1 : |volterraApply op lam u y| ≤
        supNormOn 0 B Q * ∫ z in (0 : ℝ)..y, |Real.sin (μ * (y - z))| * |u z| := by
      have hint_lhs : IntervalIntegrable
          (fun z ↦ |Real.sin (μ * (y - z))| * |Q z * u z|) volume 0 y :=
        (hsin_cont.abs.mul ((hQ_cont.mono hsub).mul (hu.mono hsub)).abs).intervalIntegrable_of_Icc
          hy.1
      have hint_rhs : IntervalIntegrable
          (fun z ↦ supNormOn 0 B Q * (|Real.sin (μ * (y - z))| * |u z|)) volume 0 y :=
        ((hsin_cont.abs.mul (hu.mono hsub).abs).const_mul _).intervalIntegrable_of_Icc hy.1
      calc |volterraApply op lam u y|
          ≤ ∫ z in (0 : ℝ)..y, |Real.sin (μ * (y - z))| * |Q z * u z| :=
            abs_volterraApply_le_integral_mul op lam u hy.1
        _ ≤ ∫ z in (0 : ℝ)..y, supNormOn 0 B Q * (|Real.sin (μ * (y - z))| * |u z|) := by
            refine intervalIntegral.integral_mono_on hy.1 hint_lhs hint_rhs fun z hz ↦ ?_
            rw [abs_mul, ← mul_assoc, mul_comm _ (|Q z|), mul_assoc]
            exact mul_le_mul_of_nonneg_right (abs_le_supNormOn hQ_cont (hsub hz))
              (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        _ = supNormOn 0 B Q * ∫ z in (0 : ℝ)..y, |Real.sin (μ * (y - z))| * |u z| :=
            intervalIntegral.integral_const_mul _ _
    have h1_sq : volterraApply op lam u y ^ 2 ≤
        supNormOn 0 B Q ^ 2 * (∫ z in (0 : ℝ)..y, |Real.sin (μ * (y - z))| * |u z|) ^ 2 := by
      rw [← sq_abs (volterraApply op lam u y), ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hcs := intervalIntegral_mul_sq_le hy.1 hsin_cont.abs (hu.mono hsub).abs
    have hcs' : (∫ z in (0 : ℝ)..y, |Real.sin (μ * (y - z))| * |u z|) ^ 2 ≤
        (∫ z in (0 : ℝ)..y, Real.sin (μ * (y - z)) ^ 2) * (∫ z in (0 : ℝ)..y, u z ^ 2) := by
      have hs1 : ∫ z in (0 : ℝ)..y, |Real.sin (μ * (y - z))| ^ 2 =
          ∫ z in (0 : ℝ)..y, Real.sin (μ * (y - z)) ^ 2 :=
        intervalIntegral.integral_congr fun z _ ↦ sq_abs _
      have hs2 : ∫ z in (0 : ℝ)..y, |u z| ^ 2 = ∫ z in (0 : ℝ)..y, u z ^ 2 :=
        intervalIntegral.integral_congr fun z _ ↦ sq_abs _
      rwa [hs1, hs2] at hcs
    have hmono_u : ∫ z in (0 : ℝ)..y, u z ^ 2 ≤ ∫ z in (0 : ℝ)..B, u z ^ 2 :=
      intervalIntegral_mono_right_of_nonneg hy.1 hy.2 hu2_int fun _ _ ↦ sq_nonneg _
    have hsin_nonneg : 0 ≤ ∫ z in (0 : ℝ)..y, Real.sin (μ * (y - z)) ^ 2 :=
      intervalIntegral.integral_nonneg hy.1 fun _ _ ↦ sq_nonneg _
    calc volterraApply op lam u y ^ 2
        ≤ supNormOn 0 B Q ^ 2 * (∫ z in (0 : ℝ)..y, |Real.sin (μ * (y - z))| * |u z|) ^ 2 := h1_sq
      _ ≤ supNormOn 0 B Q ^ 2 *
            ((∫ z in (0 : ℝ)..y, Real.sin (μ * (y - z)) ^ 2) * (∫ z in (0 : ℝ)..B, u z ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (hcs'.trans (mul_le_mul_of_nonneg_left hmono_u hsin_nonneg)) (sq_nonneg _)
      _ = supNormOn 0 B Q ^ 2 * (∫ z in (0 : ℝ)..y, Real.sin (μ * (y - z)) ^ 2) *
            (∫ z in (0 : ℝ)..B, u z ^ 2) := by ring
  have hvolt_cont : ContinuousOn (volterraApply op lam u) (Icc 0 B) :=
    continuousOn_volterraApply op hp2 hw2 lam hu
  have hker_int : IntervalIntegrable
      (fun y ↦ ∫ z in (0 : ℝ)..y, Real.sin (μ * (y - z)) ^ 2) volume 0 B := by
    have heq : EqOn (fun y ↦ ∫ z in (0 : ℝ)..y, Real.sin (μ * (y - z)) ^ 2)
        (fun y ↦ y / 2 - Real.cos (μ * y) * Real.sin (μ * y) / (2 * μ)) (Icc 0 B) :=
      fun y hy ↦ integral_sin_sq_sub hlam hy.1
    have hc : ContinuousOn (fun y ↦ y / 2 - Real.cos (μ * y) * Real.sin (μ * y) / (2 * μ))
        (Icc 0 B) :=
      ((continuous_id.div_const 2).sub
        (((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
          (Real.continuous_sin.comp (continuous_const.mul continuous_id))).div_const (2 * μ))
        ).continuousOn
    exact (hc.congr heq).intervalIntegrable_of_Icc hB.le
  calc ∫ y in (0 : ℝ)..B, volterraApply op lam u y ^ 2
      ≤ ∫ y in (0 : ℝ)..B,
          supNormOn 0 B Q ^ 2 * (∫ z in (0 : ℝ)..y, Real.sin (μ * (y - z)) ^ 2) *
            (∫ z in (0 : ℝ)..B, u z ^ 2) :=
        intervalIntegral.integral_mono_on hB.le
          ((hvolt_cont.pow 2).intervalIntegrable_of_Icc hB.le)
          ((hker_int.const_mul _).mul_const _) hpt
    _ = supNormOn 0 B Q ^ 2 *
          (∫ y in (0 : ℝ)..B, ∫ z in (0 : ℝ)..y, Real.sin (μ * (y - z)) ^ 2) *
          (∫ z in (0 : ℝ)..B, u z ^ 2) := by
        rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
    _ ≤ supNormOn 0 B Q ^ 2 * (B ^ 2 / 4) * (∫ z in (0 : ℝ)..B, u z ^ 2) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (integral_integral_sin_sq_sub_le hlam hB.le) (sq_nonneg _))
          hu2_nonneg
    _ = (B ^ 2 / 4) * supNormOn 0 B Q ^ 2 * ∫ y in (0 : ℝ)..B, u y ^ 2 := by ring

/-- `lpNormReal 2` operator norm bound for `volterraApply op lam` (`lemma:norms`, `main.tex:268`).
-/
theorem lpNormReal_two_volterraApply_le {L : ℝ} (op : SturmLiouville.RegularOperator 0 L)
    (hp2 : ContDiffOn ℝ 2 op.p (Icc 0 L)) (hw2 : ContDiffOn ℝ 2 op.w (Icc 0 L))
    {lam : ℝ} (hlam : 0 < lam) {u : ℝ → ℝ}
    (hu : ContinuousOn u (Icc 0 (liouvilleLength op))) :
    lpNormReal 2 0 (liouvilleLength op) (volterraApply op lam u) ≤
      (liouvilleLength op / 2) * supNormOn 0 (liouvilleLength op) (liouvillePotential op) *
        lpNormReal 2 0 (liouvilleLength op) u := by
  set B : ℝ := liouvilleLength op
  set Q : ℝ → ℝ := liouvillePotential op
  have hB : 0 < B := liouvilleLength_pos op
  have hQ_nonneg : 0 ≤ supNormOn 0 B Q :=
    supNormOn_nonneg hB.le (continuousOn_liouvillePotential op hp2 hw2)
  have h2_sq := integral_volterraApply_sq_le op hp2 hw2 hlam hu
  rw [← lpNormReal_two_sq hB.le (volterraApply op lam u), ← lpNormReal_two_sq hB.le u] at h2_sq
  have hrhs_eq : (B ^ 2 / 4) * supNormOn 0 B Q ^ 2 * lpNormReal 2 0 B u ^ 2 =
      ((B / 2) * supNormOn 0 B Q * lpNormReal 2 0 B u) ^ 2 := by ring
  rw [hrhs_eq] at h2_sq
  have hnonneg_rhs : 0 ≤ (B / 2) * supNormOn 0 B Q * lpNormReal 2 0 B u :=
    mul_nonneg (mul_nonneg (by linarith) hQ_nonneg) (lpNormReal_nonneg (t := 2) hB.le u)
  nlinarith [lpNormReal_nonneg (t := 2) hB.le (volterraApply op lam u)]

/-- Exact double integral identity for the fourth power of the `L²` Volterra sine kernel
(`main.tex:282`). -/
theorem integral_integral_sin_sq_sub_sq_eq {lam B : ℝ} (hlam : 0 < lam) (hB : 0 ≤ B) :
    ∫ y in (0 : ℝ)..B, (∫ z in (0 : ℝ)..y, Real.sin (Real.sqrt lam * (y - z)) ^ 2) ^ 2 =
      B ^ 3 / 12 + B * Real.cos (Real.sqrt lam * B) ^ 2 / (4 * lam) -
        Real.sin (Real.sqrt lam * B) * Real.cos (Real.sqrt lam * B) ^ 3 /
          (16 * lam ^ ((3 : ℝ) / 2)) -
        3 * B / (32 * lam) -
        3 * Real.cos (Real.sqrt lam * B) * Real.sin (Real.sqrt lam * B) /
          (32 * lam ^ ((3 : ℝ) / 2)) := by
  set μ : ℝ := Real.sqrt lam
  have hμ : 0 < μ := Real.sqrt_pos.mpr hlam
  have hμ_sq : μ ^ 2 = lam := Real.sq_sqrt hlam.le
  have hμ_cube : μ ^ 3 = lam ^ ((3 : ℝ) / 2) := by
    dsimp only [μ]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 3, ← Real.rpow_mul hlam.le]
    norm_num
  have hcongr : ∫ y in (0 : ℝ)..B, (∫ z in (0 : ℝ)..y, Real.sin (μ * (y - z)) ^ 2) ^ 2 =
      ∫ y in (0 : ℝ)..B, (y / 2 - Real.cos (μ * y) * Real.sin (μ * y) / (2 * μ)) ^ 2 :=
    intervalIntegral.integral_congr fun y hy ↦ by
      rw [uIcc_of_le hB] at hy
      dsimp only [μ]
      rw [integral_sin_sq_sub hlam hy.1]
  rw [hcongr]
  let H : ℝ → ℝ := fun y ↦
    y ^ 3 / 12 + y * Real.cos (μ * y) ^ 2 / (4 * μ ^ 2) -
      Real.sin (μ * y) * Real.cos (μ * y) ^ 3 / (16 * μ ^ 3) -
      3 * y / (32 * μ ^ 2) -
      3 * Real.cos (μ * y) * Real.sin (μ * y) / (32 * μ ^ 3)
  have hH_deriv : ∀ y ∈ Ioo 0 B,
      HasDerivAt H ((y / 2 - Real.cos (μ * y) * Real.sin (μ * y) / (2 * μ)) ^ 2) y := by
    intro y _
    have hcos := hasDerivAt_cos_mul μ y
    have hsin := hasDerivAt_sin_mul μ y
    have hd1 := ((hasDerivAt_id y).pow 3).div_const 12
    have hd2 := ((hasDerivAt_id y).mul (hcos.pow 2)).div_const (4 * μ ^ 2)
    have hd3 := (hsin.mul (hcos.pow 3)).div_const (16 * μ ^ 3)
    have hd4 := ((hasDerivAt_id y).const_mul 3).div_const (32 * μ ^ 2)
    have hd5 := (((hcos.const_mul 3).mul hsin)).div_const (32 * μ ^ 3)
    have hd := (((hd1.add hd2).sub hd3).sub hd4).sub hd5
    refine hd.congr_deriv ?_
    dsimp only [Pi.pow_apply, id_eq]
    field_simp [hμ.ne']
    norm_num
    ring_nf
    have hsin2 : Real.sin (y * μ) ^ 2 = 1 - Real.cos (y * μ) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (y * μ)]
    simp only [hsin2]
    ring
  have hH_cont : ContinuousOn H (Icc 0 B) := by
    have hc : Continuous (fun y ↦ Real.cos (μ * y)) :=
      Real.continuous_cos.comp (continuous_const.mul continuous_id)
    have hs : Continuous (fun y ↦ Real.sin (μ * y)) :=
      Real.continuous_sin.comp (continuous_const.mul continuous_id)
    exact ((((((continuous_id.pow 3).div_const 12).add
      ((continuous_id.mul (hc.pow 2)).div_const (4 * μ ^ 2))).sub
      ((hs.mul (hc.pow 3)).div_const (16 * μ ^ 3))).sub
      ((continuous_const.mul continuous_id).div_const (32 * μ ^ 2))).sub
      (((continuous_const.mul hc).mul hs).div_const (32 * μ ^ 3))).continuousOn
  have hint : IntervalIntegrable
      (fun y ↦ (y / 2 - Real.cos (μ * y) * Real.sin (μ * y) / (2 * μ)) ^ 2) volume 0 B :=
    (((continuous_id.div_const 2).sub
      (((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_id))).div_const (2 * μ))
      ).pow 2).continuousOn.intervalIntegrable_of_Icc hB
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hB hH_cont hH_deriv hint]
  simp only [H, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, mul_zero,
    Real.cos_zero, one_pow, mul_one, Real.sin_zero, sub_self, add_zero, sub_zero, hμ_sq, hμ_cube]

/-- Upper bound on the double integral of the fourth power of the `L²` Volterra sine kernel
(`main.tex:282`). -/
theorem integral_integral_sin_sq_sub_sq_le {lam B : ℝ} (hlam : 0 < lam) (hB : 0 ≤ B) :
    ∫ y in (0 : ℝ)..B, (∫ z in (0 : ℝ)..y, Real.sin (Real.sqrt lam * (y - z)) ^ 2) ^ 2 ≤
      B ^ 3 / 12 + 5 * B / (32 * lam) + 5 / (32 * lam ^ ((3 : ℝ) / 2)) := by
  rw [integral_integral_sin_sq_sub_sq_eq hlam hB]
  set c : ℝ := Real.cos (Real.sqrt lam * B)
  set s : ℝ := Real.sin (Real.sqrt lam * B)
  have hc_abs : |c| ≤ 1 := Real.abs_cos_le_one _
  have hs_abs : |s| ≤ 1 := Real.abs_sin_le_one _
  have hc2 : c ^ 2 ≤ 1 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg c]
  have hsc3 : -1 ≤ s * c ^ 3 := by
    have habs : |s * c ^ 3| ≤ 1 := by
      rw [abs_mul, abs_pow]
      calc |s| * |c| ^ 3 ≤ 1 * 1 ^ 3 :=
            mul_le_mul hs_abs (pow_le_pow_left₀ (abs_nonneg c) hc_abs 3)
              (pow_nonneg (abs_nonneg c) 3) (by norm_num)
        _ = 1 := by norm_num
    exact (abs_le.mp habs).1
  have hcs : -1 ≤ c * s := by
    have habs : |c * s| ≤ 1 := by
      rw [abs_mul]
      calc |c| * |s| ≤ 1 * 1 := mul_le_mul hc_abs hs_abs (abs_nonneg s) zero_le_one
        _ = 1 := by norm_num
    exact (abs_le.mp habs).1
  have hlam32 : 0 < lam ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hlam _
  have hBc : B * c ^ 2 ≤ B := by nlinarith
  have hb1 : B * c ^ 2 / (4 * lam) ≤ B / (4 * lam) :=
    div_le_div_of_nonneg_right hBc (by positivity)
  have hb2 : -(1 / (16 * lam ^ ((3 : ℝ) / 2))) ≤ s * c ^ 3 / (16 * lam ^ ((3 : ℝ) / 2)) := by
    rw [← neg_div]
    exact div_le_div_of_nonneg_right hsc3 (by positivity)
  have hb3 : -(3 / (32 * lam ^ ((3 : ℝ) / 2))) ≤ 3 * c * s / (32 * lam ^ ((3 : ℝ) / 2)) := by
    rw [← neg_div]
    have hmul : -3 ≤ 3 * c * s := by linarith
    exact div_le_div_of_nonneg_right hmul (by positivity)
  have hlin : B / (4 * lam) - 3 * B / (32 * lam) = 5 * B / (32 * lam) := by ring
  have hlin2 : 1 / (16 * lam ^ ((3 : ℝ) / 2)) + 3 / (32 * lam ^ ((3 : ℝ) / 2)) =
      5 / (32 * lam ^ ((3 : ℝ) / 2)) := by ring
  linarith

/-- `L⁴` integral norm bound for the Volterra operator `K_Q` (`lemma:norms`, `main.tex:272`). -/
theorem integral_volterraApply_pow_four_le {L : ℝ} (op : SturmLiouville.RegularOperator 0 L)
    (hp2 : ContDiffOn ℝ 2 op.p (Icc 0 L)) (hw2 : ContDiffOn ℝ 2 op.w (Icc 0 L))
    {lam : ℝ} (hlam : 0 < lam) {u : ℝ → ℝ}
    (hu : ContinuousOn u (Icc 0 (liouvilleLength op))) :
    ∫ y in (0 : ℝ)..liouvilleLength op, volterraApply op lam u y ^ 4 ≤
      (liouvilleLength op ^ 3 / 12 + 5 * liouvilleLength op / (32 * lam) +
          5 / (32 * lam ^ ((3 : ℝ) / 2))) *
        (∫ y in (0 : ℝ)..liouvilleLength op, liouvillePotential op y ^ 4) *
        (∫ y in (0 : ℝ)..liouvilleLength op, u y ^ 4) := by
  have hB : 0 < liouvilleLength op := liouvilleLength_pos op
  have hQ_cont := continuousOn_liouvillePotential op hp2 hw2
  set B : ℝ := liouvilleLength op
  set Q : ℝ → ℝ := liouvillePotential op
  have hQ4_nonneg : 0 ≤ ∫ z in (0 : ℝ)..B, Q z ^ 4 :=
    intervalIntegral.integral_nonneg hB.le fun _ _ ↦ (by decide : Even 4).pow_nonneg _
  have hu4_nonneg : 0 ≤ ∫ z in (0 : ℝ)..B, u z ^ 4 :=
    intervalIntegral.integral_nonneg hB.le fun _ _ ↦ (by decide : Even 4).pow_nonneg _
  have hQu2_int : IntervalIntegrable (fun z ↦ (Q z * u z) ^ 2) volume 0 B :=
    ((hQ_cont.mul hu).pow 2).intervalIntegrable_of_Icc hB.le
  have hQu_cs : (∫ z in (0 : ℝ)..B, (Q z * u z) ^ 2) ^ 2 ≤
      (∫ z in (0 : ℝ)..B, Q z ^ 4) * (∫ z in (0 : ℝ)..B, u z ^ 4) := by
    have hcongr : ∫ z in (0 : ℝ)..B, (Q z * u z) ^ 2 = ∫ z in (0 : ℝ)..B, Q z ^ 2 * u z ^ 2 :=
      intervalIntegral.integral_congr fun z _ ↦ mul_pow _ _ 2
    have hcs := intervalIntegral_mul_sq_le hB.le (hQ_cont.pow 2) (hu.pow 2)
    dsimp only [Pi.pow_apply] at hcs
    have hq4 : ∫ z in (0 : ℝ)..B, (Q z ^ 2) ^ 2 = ∫ z in (0 : ℝ)..B, Q z ^ 4 :=
      intervalIntegral.integral_congr fun z _ ↦ by ring
    have hu4 : ∫ z in (0 : ℝ)..B, (u z ^ 2) ^ 2 = ∫ z in (0 : ℝ)..B, u z ^ 4 :=
      intervalIntegral.integral_congr fun z _ ↦ by ring
    rwa [← hcongr, hq4, hu4] at hcs
  set μ : ℝ := Real.sqrt lam
  have hpt : ∀ y ∈ Icc 0 B,
      volterraApply op lam u y ^ 4 ≤
        (∫ z in (0 : ℝ)..y, Real.sin (μ * (y - z)) ^ 2) ^ 2 *
          (∫ z in (0 : ℝ)..B, Q z ^ 4) * (∫ z in (0 : ℝ)..B, u z ^ 4) := by
    intro y hy
    have hsub : Icc 0 y ⊆ Icc 0 B := Icc_subset_Icc_right hy.2
    have hsin_cont : ContinuousOn (fun z ↦ Real.sin (μ * (y - z))) (Icc 0 y) :=
      (Real.continuous_sin.comp (continuous_const.mul
        (continuous_const.sub continuous_id))).continuousOn
    have hQu_cont_y : ContinuousOn (fun z ↦ Q z * u z) (Icc 0 y) :=
      (hQ_cont.mono hsub).mul (hu.mono hsub)
    have h1_sq : volterraApply op lam u y ^ 2 ≤
        (∫ z in (0 : ℝ)..y, |Real.sin (μ * (y - z))| * |Q z * u z|) ^ 2 := by
      rw [← sq_abs (volterraApply op lam u y)]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_volterraApply_le_integral_mul op lam u hy.1) 2
    have hcs := intervalIntegral_mul_sq_le hy.1 hsin_cont.abs hQu_cont_y.abs
    have hcs' : (∫ z in (0 : ℝ)..y, |Real.sin (μ * (y - z))| * |Q z * u z|) ^ 2 ≤
        (∫ z in (0 : ℝ)..y, Real.sin (μ * (y - z)) ^ 2) *
          (∫ z in (0 : ℝ)..y, (Q z * u z) ^ 2) := by
      have hs1 : ∫ z in (0 : ℝ)..y, |Real.sin (μ * (y - z))| ^ 2 =
          ∫ z in (0 : ℝ)..y, Real.sin (μ * (y - z)) ^ 2 :=
        intervalIntegral.integral_congr fun z _ ↦ sq_abs _
      have hs2 : ∫ z in (0 : ℝ)..y, |Q z * u z| ^ 2 = ∫ z in (0 : ℝ)..y, (Q z * u z) ^ 2 :=
        intervalIntegral.integral_congr fun z _ ↦ sq_abs _
      rwa [hs1, hs2] at hcs
    have hmono_Qu : ∫ z in (0 : ℝ)..y, (Q z * u z) ^ 2 ≤ ∫ z in (0 : ℝ)..B, (Q z * u z) ^ 2 :=
      intervalIntegral_mono_right_of_nonneg hy.1 hy.2 hQu2_int fun _ _ ↦ sq_nonneg _
    have hsin_nonneg : 0 ≤ ∫ z in (0 : ℝ)..y, Real.sin (μ * (y - z)) ^ 2 :=
      intervalIntegral.integral_nonneg hy.1 fun _ _ ↦ sq_nonneg _
    have hsq : volterraApply op lam u y ^ 2 ≤
        (∫ z in (0 : ℝ)..y, Real.sin (μ * (y - z)) ^ 2) *
          (∫ z in (0 : ℝ)..B, (Q z * u z) ^ 2) :=
      h1_sq.trans (hcs'.trans (mul_le_mul_of_nonneg_left hmono_Qu hsin_nonneg))
    have hpow4 : volterraApply op lam u y ^ 4 ≤
        (∫ z in (0 : ℝ)..y, Real.sin (μ * (y - z)) ^ 2) ^ 2 *
          (∫ z in (0 : ℝ)..B, (Q z * u z) ^ 2) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, ← mul_pow]
      exact pow_le_pow_left₀ (sq_nonneg _) hsq 2
    calc volterraApply op lam u y ^ 4
        ≤ (∫ z in (0 : ℝ)..y, Real.sin (μ * (y - z)) ^ 2) ^ 2 *
            (∫ z in (0 : ℝ)..B, (Q z * u z) ^ 2) ^ 2 := hpow4
      _ ≤ (∫ z in (0 : ℝ)..y, Real.sin (μ * (y - z)) ^ 2) ^ 2 *
            ((∫ z in (0 : ℝ)..B, Q z ^ 4) * (∫ z in (0 : ℝ)..B, u z ^ 4)) :=
          mul_le_mul_of_nonneg_left hQu_cs (sq_nonneg _)
      _ = (∫ z in (0 : ℝ)..y, Real.sin (μ * (y - z)) ^ 2) ^ 2 *
            (∫ z in (0 : ℝ)..B, Q z ^ 4) * (∫ z in (0 : ℝ)..B, u z ^ 4) := by ring
  have hvolt_cont : ContinuousOn (volterraApply op lam u) (Icc 0 B) :=
    continuousOn_volterraApply op hp2 hw2 lam hu
  have hker_sq_int : IntervalIntegrable
      (fun y ↦ (∫ z in (0 : ℝ)..y, Real.sin (μ * (y - z)) ^ 2) ^ 2) volume 0 B := by
    have heq : EqOn (fun y ↦ (∫ z in (0 : ℝ)..y, Real.sin (μ * (y - z)) ^ 2) ^ 2)
        (fun y ↦ (y / 2 - Real.cos (μ * y) * Real.sin (μ * y) / (2 * μ)) ^ 2) (Icc 0 B) := by
      intro y hy
      dsimp only [μ]
      rw [integral_sin_sq_sub hlam hy.1]
    have hc : ContinuousOn (fun y ↦ (y / 2 - Real.cos (μ * y) * Real.sin (μ * y) / (2 * μ)) ^ 2)
        (Icc 0 B) :=
      (((continuous_id.div_const 2).sub
        (((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
          (Real.continuous_sin.comp (continuous_const.mul continuous_id))).div_const (2 * μ))
        ).pow 2).continuousOn
    exact (hc.congr heq).intervalIntegrable_of_Icc hB.le
  calc ∫ y in (0 : ℝ)..B, volterraApply op lam u y ^ 4
      ≤ ∫ y in (0 : ℝ)..B,
          (∫ z in (0 : ℝ)..y, Real.sin (μ * (y - z)) ^ 2) ^ 2 *
            (∫ z in (0 : ℝ)..B, Q z ^ 4) * (∫ z in (0 : ℝ)..B, u z ^ 4) :=
        intervalIntegral.integral_mono_on hB.le
          ((hvolt_cont.pow 4).intervalIntegrable_of_Icc hB.le)
          ((hker_sq_int.mul_const _).mul_const _) hpt
    _ = (∫ y in (0 : ℝ)..B, (∫ z in (0 : ℝ)..y, Real.sin (μ * (y - z)) ^ 2) ^ 2) *
          (∫ z in (0 : ℝ)..B, Q z ^ 4) * (∫ z in (0 : ℝ)..B, u z ^ 4) := by
        rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
    _ ≤ (B ^ 3 / 12 + 5 * B / (32 * lam) + 5 / (32 * lam ^ ((3 : ℝ) / 2))) *
          (∫ z in (0 : ℝ)..B, Q z ^ 4) * (∫ z in (0 : ℝ)..B, u z ^ 4) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (integral_integral_sin_sq_sub_sq_le hlam hB.le) hQ4_nonneg)
          hu4_nonneg

/-- `lpNormReal 4` operator norm bound for `volterraApply op lam` (`lemma:norms`, `main.tex:272`).
-/
theorem lpNormReal_four_volterraApply_le {L : ℝ} (op : SturmLiouville.RegularOperator 0 L)
    (hp2 : ContDiffOn ℝ 2 op.p (Icc 0 L)) (hw2 : ContDiffOn ℝ 2 op.w (Icc 0 L))
    {lam : ℝ} (hlam : 0 < lam) {u : ℝ → ℝ}
    (hu : ContinuousOn u (Icc 0 (liouvilleLength op))) :
    lpNormReal 4 0 (liouvilleLength op) (volterraApply op lam u) ≤
      (liouvilleLength op ^ 3 / 12 + 5 * liouvilleLength op / (32 * lam) +
          5 / (32 * lam ^ ((3 : ℝ) / 2))) ^ ((1 : ℝ) / 4) *
        lpNormReal 4 0 (liouvilleLength op) (liouvillePotential op) *
        lpNormReal 4 0 (liouvilleLength op) u := by
  set B : ℝ := liouvilleLength op
  set Q : ℝ → ℝ := liouvillePotential op
  set C : ℝ := B ^ 3 / 12 + 5 * B / (32 * lam) + 5 / (32 * lam ^ ((3 : ℝ) / 2))
  have hB : 0 < B := liouvilleLength_pos op
  have hC_nonneg : 0 ≤ C := by
    have hlam32 : 0 < lam ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hlam _
    positivity
  have h4 := integral_volterraApply_pow_four_le op hp2 hw2 hlam hu
  rw [← lpNormReal_four_pow_four hB.le (volterraApply op lam u),
    ← lpNormReal_four_pow_four hB.le Q, ← lpNormReal_four_pow_four hB.le u] at h4
  have hrpow4 : (C ^ ((1 : ℝ) / 4)) ^ 4 = C := by
    rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hC_nonneg]
    norm_num
  have hrhs_eq : C * lpNormReal 4 0 B Q ^ 4 * lpNormReal 4 0 B u ^ 4 =
      (C ^ ((1 : ℝ) / 4) * lpNormReal 4 0 B Q * lpNormReal 4 0 B u) ^ 4 := by
    rw [mul_pow, mul_pow, hrpow4]
  rw [hrhs_eq] at h4
  have hnonneg_rhs : 0 ≤ C ^ ((1 : ℝ) / 4) * lpNormReal 4 0 B Q * lpNormReal 4 0 B u :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg hC_nonneg _) (lpNormReal_nonneg hB.le Q))
      (lpNormReal_nonneg hB.le u)
  by_contra hlt
  push Not at hlt
  have hpow := pow_lt_pow_left₀ hlt hnonneg_rhs (by decide : 4 ≠ 0)
  linarith

end Lemma1

/-! ### 3. Intermediate Mode Bounds and Theorem 1 (`thm:non-asymptotic`) -/

section Theorem1

private lemma lpNormReal_liouvilleMode_sub_model_le {L : ℝ}
    (op : SturmLiouville.RegularOperator 0 L)
    (hp2 : ContDiffOn ℝ 2 op.p (Icc 0 L)) (hw2 : ContDiffOn ℝ 2 op.w (Icc 0 L))
    {lam : ℝ} {φ : ℝ → ℝ} (hφ : IsClassicalEigenpair op lam φ)
    {t : ℝ} (ht : 1 ≤ t) :
    |lpNormReal t 0 (liouvilleLength op) (liouvilleMode op φ) -
        lam ^ (-(1 : ℝ) / 2) *
          |derivWithin (liouvilleMode op φ) (Icc 0 (liouvilleLength op)) 0| *
          lpNormReal t 0 (liouvilleLength op) (modelMode lam)| ≤
      lam ^ (-(1 : ℝ) / 2) *
        lpNormReal t 0 (liouvilleLength op) (volterraApply op lam (liouvilleMode op φ)) := by
  set B : ℝ := liouvilleLength op
  set v : ℝ → ℝ := liouvilleMode op φ
  have hB : 0 < B := liouvilleLength_pos op
  have hlam : 0 < lam := hφ.pos (hp2.of_le (by norm_num))
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hv_cont : ContinuousOn v (Icc 0 B) :=
    continuousOn_liouvilleMode op ((isClassicalEigenpair_iff op lam φ).mp hφ).1.continuousOn
  let c₀ : ℝ := derivWithin v (Icc 0 B) 0 / Real.sqrt lam
  let g : ℝ → ℝ := fun y ↦ c₀ * modelMode lam y
  have hg_cont : ContinuousOn g (Icc 0 B) :=
    (continuousOn_const (c := c₀)).mul (continuousOn_modelMode lam (Icc 0 B))
  have htri := abs_lpNormReal_sub_le_of_continuousOn ht hB.le hv_cont hg_cont
  have hg_norm : lpNormReal t 0 B g =
      lam ^ (-(1 : ℝ) / 2) * |derivWithin v (Icc 0 B) 0| * lpNormReal t 0 B (modelMode lam) := by
    dsimp only [g]
    rw [lpNormReal_const_mul ht_pos hB.le]
    have hc0 : |c₀| = lam ^ (-(1 : ℝ) / 2) * |derivWithin v (Icc 0 B) 0| := by
      dsimp only [c₀]
      rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr hlam),
        show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) from by ring, Real.rpow_neg hlam.le,
        ← Real.sqrt_eq_rpow, div_eq_inv_mul]
    rw [hc0]
  have hdiff_eq : lpNormReal t 0 B (v - g) =
      lam ^ (-(1 : ℝ) / 2) * lpNormReal t 0 B (volterraApply op lam v) := by
    have hcongr : ∫ y in (0 : ℝ)..B, |(v - g) y| ^ t =
        ∫ y in (0 : ℝ)..B, |(fun z ↦ lam ^ (-(1 : ℝ) / 2) * volterraApply op lam v z) y| ^ t := by
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [uIcc_of_le hB.le] at hy
      have hv_eq := hφ.volterra_eq hp2 hw2 hy
      dsimp only [Pi.sub_apply, g, c₀]
      have hsub : v y - derivWithin v (Icc 0 B) 0 / Real.sqrt lam * modelMode lam y =
          lam ^ (-(1 : ℝ) / 2) * volterraApply op lam v y := by linarith
      rw [hsub]
    have hlp : lpNormReal t 0 B (v - g) =
        lpNormReal t 0 B (fun z ↦ lam ^ (-(1 : ℝ) / 2) * volterraApply op lam v z) := by
      rw [lpNormReal_def, lpNormReal_def, hcongr]
    rw [hlp, lpNormReal_const_mul ht_pos hB.le,
      abs_of_pos (Real.rpow_pos_of_pos hlam _)]
  rw [hg_norm, hdiff_eq] at htri
  exact htri

private lemma rpow_neg_half_mul_lpNormReal_two_volterraApply_le {L : ℝ}
    (op : SturmLiouville.RegularOperator 0 L)
    (hp2 : ContDiffOn ℝ 2 op.p (Icc 0 L)) (hw2 : ContDiffOn ℝ 2 op.w (Icc 0 L))
    {lam : ℝ} (hlam : 0 < lam) {u : ℝ → ℝ}
    (hu : ContinuousOn u (Icc 0 (liouvilleLength op))) :
    lam ^ (-(1 : ℝ) / 2) *
        lpNormReal 2 0 (liouvilleLength op) (volterraApply op lam u) ≤
      boundA op lam * lpNormReal 2 0 (liouvilleLength op) u := by
  set B : ℝ := liouvilleLength op
  calc lam ^ (-(1 : ℝ) / 2) * lpNormReal 2 0 B (volterraApply op lam u)
      ≤ lam ^ (-(1 : ℝ) / 2) *
          ((B / 2) * supNormOn 0 B (liouvillePotential op) * lpNormReal 2 0 B u) :=
        mul_le_mul_of_nonneg_left (lpNormReal_two_volterraApply_le op hp2 hw2 hlam hu)
          (Real.rpow_nonneg hlam.le _)
    _ = boundA op lam * lpNormReal 2 0 B u := by
        rw [boundA_def, show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) from by ring, Real.rpow_neg hlam.le,
          ← Real.sqrt_eq_rpow]
        ring

private lemma rpow_neg_half_mul_lpNormReal_four_volterraApply_le {L : ℝ}
    (op : SturmLiouville.RegularOperator 0 L)
    (hp2 : ContDiffOn ℝ 2 op.p (Icc 0 L)) (hw2 : ContDiffOn ℝ 2 op.w (Icc 0 L))
    {lam : ℝ} (hlam : 0 < lam) {u : ℝ → ℝ}
    (hu : ContinuousOn u (Icc 0 (liouvilleLength op))) :
    lam ^ (-(1 : ℝ) / 2) *
        lpNormReal 4 0 (liouvilleLength op) (volterraApply op lam u) ≤
      boundB op lam * lpNormReal 4 0 (liouvilleLength op) u := by
  set B : ℝ := liouvilleLength op
  calc lam ^ (-(1 : ℝ) / 2) * lpNormReal 4 0 B (volterraApply op lam u)
      ≤ lam ^ (-(1 : ℝ) / 2) *
          ((B ^ 3 / 12 + 5 * B / (32 * lam) + 5 / (32 * lam ^ ((3 : ℝ) / 2))) ^ ((1 : ℝ) / 4) *
            lpNormReal 4 0 B (liouvillePotential op) * lpNormReal 4 0 B u) :=
        mul_le_mul_of_nonneg_left (lpNormReal_four_volterraApply_le op hp2 hw2 hlam hu)
          (Real.rpow_nonneg hlam.le _)
    _ = boundB op lam * lpNormReal 4 0 B u := by
        rw [boundB_def, show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) from by ring, Real.rpow_neg hlam.le,
          ← Real.sqrt_eq_rpow]
        ring

/-- Non-asymptotic lower bound `(1 - a(B, λ)) ‖v_λ‖₂ ≤ λ⁻¹/² |v_λ'(0)| ‖Φ_λ‖₂` (`main.tex:289`). -/
theorem one_sub_boundA_mul_lpNormReal_two_le {L : ℝ}
    (op : SturmLiouville.RegularOperator 0 L)
    (hp2 : ContDiffOn ℝ 2 op.p (Icc 0 L)) (hw2 : ContDiffOn ℝ 2 op.w (Icc 0 L))
    {lam : ℝ} {φ : ℝ → ℝ} (hφ : IsClassicalEigenpair op lam φ) :
    (1 - boundA op lam) * lpNormReal 2 0 (liouvilleLength op) (liouvilleMode op φ) ≤
      lam ^ (-(1 : ℝ) / 2) *
        |derivWithin (liouvilleMode op φ) (Icc 0 (liouvilleLength op)) 0| *
        lpNormReal 2 0 (liouvilleLength op) (modelMode lam) := by
  have hlam : 0 < lam := hφ.pos (hp2.of_le (by norm_num))
  have hv_cont :=
    continuousOn_liouvilleMode op ((isClassicalEigenpair_iff op lam φ).mp hφ).1.continuousOn
  have htri :=
    (abs_le.mp (lpNormReal_liouvilleMode_sub_model_le op hp2 hw2 hφ (t := 2) (by norm_num))).2
  have hmul := rpow_neg_half_mul_lpNormReal_two_volterraApply_le op hp2 hw2 hlam hv_cont
  linarith

/-- Non-asymptotic upper bound `λ⁻¹/² |v_λ'(0)| ‖Φ_λ‖₂ ≤ (1 + a(B, λ)) ‖v_λ‖₂` (`main.tex:292`). -/
theorem le_one_add_boundA_mul_lpNormReal_two {L : ℝ}
    (op : SturmLiouville.RegularOperator 0 L)
    (hp2 : ContDiffOn ℝ 2 op.p (Icc 0 L)) (hw2 : ContDiffOn ℝ 2 op.w (Icc 0 L))
    {lam : ℝ} {φ : ℝ → ℝ} (hφ : IsClassicalEigenpair op lam φ) :
    lam ^ (-(1 : ℝ) / 2) *
        |derivWithin (liouvilleMode op φ) (Icc 0 (liouvilleLength op)) 0| *
        lpNormReal 2 0 (liouvilleLength op) (modelMode lam) ≤
      (1 + boundA op lam) * lpNormReal 2 0 (liouvilleLength op) (liouvilleMode op φ) := by
  have hlam : 0 < lam := hφ.pos (hp2.of_le (by norm_num))
  have hv_cont :=
    continuousOn_liouvilleMode op ((isClassicalEigenpair_iff op lam φ).mp hφ).1.continuousOn
  have htri :=
    (abs_le.mp (lpNormReal_liouvilleMode_sub_model_le op hp2 hw2 hφ (t := 2) (by norm_num))).1
  have hmul := rpow_neg_half_mul_lpNormReal_two_volterraApply_le op hp2 hw2 hlam hv_cont
  linarith

/-- Non-asymptotic lower bound `(1 - b(B, λ)) ‖v_λ‖₄ ≤ λ⁻¹/² |v_λ'(0)| ‖Φ_λ‖₄` (`main.tex:295`). -/
theorem one_sub_boundB_mul_lpNormReal_four_le {L : ℝ}
    (op : SturmLiouville.RegularOperator 0 L)
    (hp2 : ContDiffOn ℝ 2 op.p (Icc 0 L)) (hw2 : ContDiffOn ℝ 2 op.w (Icc 0 L))
    {lam : ℝ} {φ : ℝ → ℝ} (hφ : IsClassicalEigenpair op lam φ) :
    (1 - boundB op lam) * lpNormReal 4 0 (liouvilleLength op) (liouvilleMode op φ) ≤
      lam ^ (-(1 : ℝ) / 2) *
        |derivWithin (liouvilleMode op φ) (Icc 0 (liouvilleLength op)) 0| *
        lpNormReal 4 0 (liouvilleLength op) (modelMode lam) := by
  have hlam : 0 < lam := hφ.pos (hp2.of_le (by norm_num))
  have hv_cont :=
    continuousOn_liouvilleMode op ((isClassicalEigenpair_iff op lam φ).mp hφ).1.continuousOn
  have htri :=
    (abs_le.mp (lpNormReal_liouvilleMode_sub_model_le op hp2 hw2 hφ (t := 4) (by norm_num))).2
  have hmul := rpow_neg_half_mul_lpNormReal_four_volterraApply_le op hp2 hw2 hlam hv_cont
  linarith

/-- Non-asymptotic upper bound `λ⁻¹/² |v_λ'(0)| ‖Φ_λ‖₄ ≤ (1 + b(B, λ)) ‖v_λ‖₄` (`main.tex:299`). -/
theorem le_one_add_boundB_mul_lpNormReal_four {L : ℝ}
    (op : SturmLiouville.RegularOperator 0 L)
    (hp2 : ContDiffOn ℝ 2 op.p (Icc 0 L)) (hw2 : ContDiffOn ℝ 2 op.w (Icc 0 L))
    {lam : ℝ} {φ : ℝ → ℝ} (hφ : IsClassicalEigenpair op lam φ) :
    lam ^ (-(1 : ℝ) / 2) *
        |derivWithin (liouvilleMode op φ) (Icc 0 (liouvilleLength op)) 0| *
        lpNormReal 4 0 (liouvilleLength op) (modelMode lam) ≤
      (1 + boundB op lam) * lpNormReal 4 0 (liouvilleLength op) (liouvilleMode op φ) := by
  have hlam : 0 < lam := hφ.pos (hp2.of_le (by norm_num))
  have hv_cont :=
    continuousOn_liouvilleMode op ((isClassicalEigenpair_iff op lam φ).mp hφ).1.continuousOn
  have htri :=
    (abs_le.mp (lpNormReal_liouvilleMode_sub_model_le op hp2 hw2 hφ (t := 4) (by norm_num))).1
  have hmul := rpow_neg_half_mul_lpNormReal_four_volterraApply_le op hp2 hw2 hlam hv_cont
  linarith

private lemma boundA_nonneg {L : ℝ} (op : SturmLiouville.RegularOperator 0 L)
    (hp2 : ContDiffOn ℝ 2 op.p (Icc 0 L)) (hw2 : ContDiffOn ℝ 2 op.w (Icc 0 L))
    {lam : ℝ} (hlam : 0 < lam) : 0 ≤ boundA op lam := by
  rw [boundA_def]
  have hB := liouvilleLength_pos op
  have hQ := supNormOn_nonneg hB.le (continuousOn_liouvillePotential op hp2 hw2)
  have hμ := Real.sqrt_pos.mpr hlam
  positivity

private lemma boundB_nonneg {L : ℝ} (op : SturmLiouville.RegularOperator 0 L)
    {lam : ℝ} (hlam : 0 < lam) : 0 ≤ boundB op lam := by
  rw [boundB_def]
  have hB := liouvilleLength_pos op
  have hlam32 : 0 < lam ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hlam _
  have hC : 0 ≤ liouvilleLength op ^ 3 / 12 + 5 * liouvilleLength op / (32 * lam) +
      5 / (32 * lam ^ ((3 : ℝ) / 2)) := by positivity
  exact div_nonneg (mul_nonneg (Real.rpow_nonneg hC _)
    (lpNormReal_nonneg hB.le (liouvillePotential op))) (Real.sqrt_nonneg lam)

private lemma exists_modelMode_ne_zero {B lam : ℝ} (hB : 0 < B) (hlam : 0 < lam) :
    ∃ y ∈ Icc 0 B, modelMode lam y ≠ 0 := by
  set y : ℝ := min (B / 2) (Real.pi / (2 * Real.sqrt lam))
  have hμ : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  have hy_pos : 0 < y := lt_min (by linarith) (div_pos Real.pi_pos (by positivity))
  have hy_le : y ≤ B := (min_le_left _ _).trans (by linarith)
  have harg_pos : 0 < Real.sqrt lam * y := mul_pos hμ hy_pos
  have harg_lt_pi : Real.sqrt lam * y < Real.pi := by
    have hle : y ≤ Real.pi / (2 * Real.sqrt lam) := min_le_right _ _
    have hmul : Real.sqrt lam * y ≤ Real.pi / 2 := by
      calc Real.sqrt lam * y ≤ Real.sqrt lam * (Real.pi / (2 * Real.sqrt lam)) :=
            mul_le_mul_of_nonneg_left hle hμ.le
        _ = Real.pi / 2 := by field_simp [hμ.ne']
    linarith [Real.pi_pos]
  refine ⟨y, ⟨hy_pos.le, hy_le⟩, ?_⟩
  rw [modelMode_apply]
  exact (Real.sin_pos_of_pos_of_lt_pi harg_pos harg_lt_pi).ne'

/-- Non-asymptotic bounds on the Liouville mode localization coefficient ratio
`α(v_λ) / α(Φ_λ)` (`main.tex:307`). -/
theorem locCoeff_liouvilleMode_div_modelMode_bounds {L : ℝ}
    (op : SturmLiouville.RegularOperator 0 L)
    (hp2 : ContDiffOn ℝ 2 op.p (Icc 0 L)) (hw2 : ContDiffOn ℝ 2 op.w (Icc 0 L))
    {lam : ℝ} {φ : ℝ → ℝ} (hφ : IsClassicalEigenpair op lam φ)
    (ha : boundA op lam < 1) (hb : boundB op lam < 1) :
    ((1 - boundB op lam) / (1 + boundA op lam)) ^ 4 ≤
        locCoeff 0 (liouvilleLength op) (liouvilleMode op φ) /
          locCoeff 0 (liouvilleLength op) (modelMode lam) ∧
      locCoeff 0 (liouvilleLength op) (liouvilleMode op φ) /
          locCoeff 0 (liouvilleLength op) (modelMode lam) ≤
        ((1 + boundB op lam) / (1 - boundA op lam)) ^ 4 := by
  set B : ℝ := liouvilleLength op
  set v : ℝ → ℝ := liouvilleMode op φ
  have hB : 0 < B := liouvilleLength_pos op
  have hp1 : ContDiffOn ℝ 1 op.p (Icc 0 L) := hp2.of_le (by norm_num)
  have hlam : 0 < lam := hφ.pos hp1
  have ha0 : 0 ≤ boundA op lam := boundA_nonneg op hp2 hw2 hlam
  have hb0 : 0 ≤ boundB op lam := boundB_nonneg op hlam
  have h1a_sub : 0 < 1 - boundA op lam := by linarith
  have h1a_add : 0 < 1 + boundA op lam := by linarith
  have h1b_sub : 0 < 1 - boundB op lam := by linarith
  have h1b_add : 0 < 1 + boundB op lam := by linarith
  have hv_cont : ContinuousOn v (Icc 0 B) :=
    continuousOn_liouvilleMode op ((isClassicalEigenpair_iff op lam φ).mp hφ).1.continuousOn
  have hφ_ne : ∃ x ∈ Icc 0 L, φ x ≠ 0 := ((isClassicalEigenpair_iff op lam φ).mp hφ).2.2.2.1
  have hv_ne : ∃ y ∈ Icc 0 B, v y ≠ 0 := by
    obtain ⟨x, hx, hfx⟩ := hφ_ne
    refine ⟨liouvilleCoord op x, (bijOn_liouvilleCoord op).mapsTo hx, ?_⟩
    dsimp only [v]
    rw [liouvilleMode_apply, liouvilleInv_liouvilleCoord op hx]
    exact mul_ne_zero hfx (liouvilleScale_pos op ((bijOn_liouvilleCoord op).mapsTo hx)).ne'
  have hmod_cont := continuousOn_modelMode lam (Icc 0 B)
  have hv2_pos : 0 < lpNormReal 2 0 B v :=
    lpNormReal_pos_of_continuousOn zero_lt_two hB hv_cont hv_ne
  have hv4_pos : 0 < lpNormReal 4 0 B v :=
    lpNormReal_pos_of_continuousOn (by norm_num) hB hv_cont hv_ne
  have hm2_pos : 0 < lpNormReal 2 0 B (modelMode lam) :=
    lpNormReal_pos_of_continuousOn zero_lt_two hB hmod_cont (exists_modelMode_ne_zero hB hlam)
  have hm4_pos : 0 < lpNormReal 4 0 B (modelMode lam) :=
    lpNormReal_pos_of_continuousOn (by norm_num) hB hmod_cont (exists_modelMode_ne_zero hB hlam)
  set c₀ : ℝ := lam ^ (-(1 : ℝ) / 2) * |derivWithin v (Icc 0 B) 0|
  have hc₀_pos : 0 < c₀ :=
    mul_pos (Real.rpow_pos_of_pos hlam _)
      (abs_pos.mpr (derivWithin_liouvilleMode_zero_ne_zero hp1 hφ))
  have h2_lo := one_sub_boundA_mul_lpNormReal_two_le op hp2 hw2 hφ
  have h2_hi := le_one_add_boundA_mul_lpNormReal_two op hp2 hw2 hφ
  have h4_lo := one_sub_boundB_mul_lpNormReal_four_le op hp2 hw2 hφ
  have h4_hi := le_one_add_boundB_mul_lpNormReal_four op hp2 hw2 hφ
  have hratio_eq : locCoeff 0 B v / locCoeff 0 B (modelMode lam) =
      ((lpNormReal 2 0 B v * lpNormReal 4 0 B (modelMode lam)) /
        (lpNormReal 4 0 B v * lpNormReal 2 0 B (modelMode lam))) ^ 4 := by
    rw [locCoeff_def, locCoeff_def, div_pow, mul_pow, mul_pow]
    field_simp [hv4_pos.ne', hm2_pos.ne', hm4_pos.ne']
  rw [hratio_eq]
  refine ⟨?_, ?_⟩
  · have hprod :
        (1 - boundB op lam) * lpNormReal 4 0 B v * (c₀ * lpNormReal 2 0 B (modelMode lam)) ≤
          (c₀ * lpNormReal 4 0 B (modelMode lam)) * ((1 + boundA op lam) * lpNormReal 2 0 B v) :=
      mul_le_mul h4_lo h2_hi (by positivity) (by positivity)
    have hlin : (1 - boundB op lam) / (1 + boundA op lam) ≤
        (lpNormReal 2 0 B v * lpNormReal 4 0 B (modelMode lam)) /
          (lpNormReal 4 0 B v * lpNormReal 2 0 B (modelMode lam)) := by
      rw [div_le_div_iff₀ h1a_add (mul_pos hv4_pos hm2_pos)]
      nlinarith
    exact pow_le_pow_left₀ (div_nonneg h1b_sub.le h1a_add.le) hlin 4
  · have hprod :
        (1 - boundA op lam) * lpNormReal 2 0 B v * (c₀ * lpNormReal 4 0 B (modelMode lam)) ≤
          (c₀ * lpNormReal 2 0 B (modelMode lam)) * ((1 + boundB op lam) * lpNormReal 4 0 B v) :=
      mul_le_mul h2_lo h4_hi (by positivity) (by positivity)
    have hlin : (lpNormReal 2 0 B v * lpNormReal 4 0 B (modelMode lam)) /
          (lpNormReal 4 0 B v * lpNormReal 2 0 B (modelMode lam)) ≤
        (1 + boundB op lam) / (1 - boundA op lam) := by
      rw [div_le_div_iff₀ (mul_pos hv4_pos hm2_pos) h1a_sub]
      nlinarith
    exact pow_le_pow_left₀ (div_nonneg (mul_nonneg hv2_pos.le hm4_pos.le)
      (mul_nonneg hv4_pos.le hm2_pos.le)) hlin 4

/-- **Theorem 1 (`thm:non-asymptotic`, `main.tex:98-111`)**: non-asymptotic lower and upper bounds
on the localization coefficient ratio `α(φ_λ) / α(Φ_λ)` for a classical Sturm–Liouville eigenpair
`(lam, φ)` satisfying `a(B, lam) < 1` and `b(B, lam) < 1`. -/
theorem nonAsymptotic_locCoeff_bounds {L : ℝ}
    (op : SturmLiouville.RegularOperator 0 L)
    (hp2 : ContDiffOn ℝ 2 op.p (Icc 0 L)) (hw2 : ContDiffOn ℝ 2 op.w (Icc 0 L))
    {lam : ℝ} {φ : ℝ → ℝ} (hφ : IsClassicalEigenpair op lam φ)
    (ha : boundA op lam < 1) (hb : boundB op lam < 1) :
    betaCoeff op * ((1 - boundB op lam) / (1 + boundA op lam)) ^ 4 ≤
        locCoeff 0 L φ / locCoeff 0 (liouvilleLength op) (modelMode lam) ∧
      locCoeff 0 L φ / locCoeff 0 (liouvilleLength op) (modelMode lam) ≤
        gammaCoeff op * ((1 + boundB op lam) / (1 - boundA op lam)) ^ 4 := by
  set B : ℝ := liouvilleLength op
  have hB : 0 < B := liouvilleLength_pos op
  have hlam : 0 < lam := hφ.pos (hp2.of_le (by norm_num))
  have hφ_cont : ContinuousOn φ (Icc 0 L) :=
    ((isClassicalEigenpair_iff op lam φ).mp hφ).1.continuousOn
  have hmod_pos : 0 < locCoeff 0 B (modelMode lam) :=
    locCoeff_pos_of_continuousOn hB (continuousOn_modelMode lam (Icc 0 B))
      (exists_modelMode_ne_zero hB hlam)
  obtain ⟨hv_lo, hv_hi⟩ := locCoeff_liouvilleMode_div_modelMode_bounds op hp2 hw2 hφ ha hb
  refine ⟨?_, ?_⟩
  · have hbeta := betaCoeff_mul_locCoeff_le op hφ_cont
    have hdiv :
        betaCoeff op * (locCoeff 0 B (liouvilleMode op φ) / locCoeff 0 B (modelMode lam)) ≤
          locCoeff 0 L φ / locCoeff 0 B (modelMode lam) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hbeta hmod_pos.le
    exact (mul_le_mul_of_nonneg_left hv_lo (betaCoeff_pos op).le).trans hdiv
  · have hgamma := locCoeff_le_gammaCoeff_mul op hφ_cont
    have hdiv : locCoeff 0 L φ / locCoeff 0 B (modelMode lam) ≤
        gammaCoeff op * (locCoeff 0 B (liouvilleMode op φ) / locCoeff 0 B (modelMode lam)) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hgamma hmod_pos.le
    exact hdiv.trans (mul_le_mul_of_nonneg_left hv_hi (gammaCoeff_pos op).le)

/-- **Theorem 1 (`thm:non-asymptotic`, weak formulation)**: non-asymptotic localization
coefficient bounds for any weak eigenpair `(lam, u)` in `W^{1,2}_0(0, L)`. -/
theorem nonAsymptotic_locCoeff_bounds_of_isWeakEigenpair {L : ℝ}
    (op : SturmLiouville.RegularOperator 0 L)
    (hp2 : ContDiffOn ℝ 2 op.p (Icc 0 L)) (hw2 : ContDiffOn ℝ 2 op.w (Icc 0 L))
    {lam : ℝ} {u : SturmLiouville.IntervalW120 0 L} (hu : IsWeakEigenpair op lam u)
    (ha : boundA op lam < 1) (hb : boundB op lam < 1) :
    betaCoeff op * ((1 - boundB op lam) / (1 + boundA op lam)) ^ 4 ≤
        locCoeff 0 L (repFn op.hab u) / locCoeff 0 (liouvilleLength op) (modelMode lam) ∧
      locCoeff 0 L (repFn op.hab u) / locCoeff 0 (liouvilleLength op) (modelMode lam) ≤
        gammaCoeff op * ((1 + boundB op lam) / (1 - boundA op lam)) ^ 4 :=
  nonAsymptotic_locCoeff_bounds op hp2 hw2 (hu.toClassical (hp2.of_le (by norm_num))) ha hb

end Theorem1

/-! ### 4. Remarks 1–3: Exact Formula, Dirichlet Modes, Asymptotics, and Monotonicity -/

section ModelModeRemarks

private lemma integral_modelMode_sq_eq {B lam : ℝ} (hB : 0 ≤ B) (hlam : 0 < lam) :
    ∫ y in (0 : ℝ)..B, modelMode lam y ^ 2 =
      B / 2 - Real.cos (Real.sqrt lam * B) * Real.sin (Real.sqrt lam * B) /
        (2 * Real.sqrt lam) := by
  set μ : ℝ := Real.sqrt lam
  have hμ : 0 < μ := Real.sqrt_pos.mpr hlam
  let F : ℝ → ℝ := fun y ↦ y / 2 - Real.cos (μ * y) * Real.sin (μ * y) / (2 * μ)
  have hF_deriv : ∀ y ∈ Ioo 0 B, HasDerivAt F (modelMode lam y ^ 2) y := by
    intro y _
    have hcos := hasDerivAt_cos_mul μ y
    have hsin := hasDerivAt_sin_mul μ y
    have hd := ((hasDerivAt_id y).div_const 2).sub ((hcos.mul hsin).div_const (2 * μ))
    refine hd.congr_deriv ?_
    rw [modelMode_apply]
    have hsc : Real.sin (μ * y) ^ 2 + Real.cos (μ * y) ^ 2 = 1 := Real.sin_sq_add_cos_sq _
    field_simp [hμ.ne']
    have hcomm : y * Real.sqrt lam = μ * y := by dsimp only [μ]; ring
    rw [hcomm]
    linarith
  have hF_cont : ContinuousOn F (Icc 0 B) :=
    ((continuous_id.div_const 2).sub
      (((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_id))).div_const (2 * μ))
      ).continuousOn
  have hint : IntervalIntegrable (fun y ↦ modelMode lam y ^ 2) volume 0 B :=
    ((continuousOn_modelMode lam (Icc 0 B)).pow 2).intervalIntegrable_of_Icc hB
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hB hF_cont hF_deriv hint]
  simp [F]

private lemma integral_modelMode_pow_four_eq {B lam : ℝ} (hB : 0 ≤ B) (hlam : 0 < lam) :
    ∫ y in (0 : ℝ)..B, modelMode lam y ^ 4 =
      3 * B / 8 + Real.cos (Real.sqrt lam * B) ^ 3 * Real.sin (Real.sqrt lam * B) /
        (4 * Real.sqrt lam) -
        5 * Real.cos (Real.sqrt lam * B) * Real.sin (Real.sqrt lam * B) /
          (8 * Real.sqrt lam) := by
  set μ : ℝ := Real.sqrt lam
  have hμ : 0 < μ := Real.sqrt_pos.mpr hlam
  let F : ℝ → ℝ := fun y ↦
    3 * y / 8 + Real.cos (μ * y) ^ 3 * Real.sin (μ * y) / (4 * μ) -
      5 * Real.cos (μ * y) * Real.sin (μ * y) / (8 * μ)
  have hF_deriv : ∀ y ∈ Ioo 0 B, HasDerivAt F (modelMode lam y ^ 4) y := by
    intro y _
    have hcos := hasDerivAt_cos_mul μ y
    have hsin := hasDerivAt_sin_mul μ y
    have hd1 := ((hasDerivAt_id y).const_mul 3).div_const 8
    have hd2 := ((hcos.pow 3).mul hsin).div_const (4 * μ)
    have hd3 := ((hcos.const_mul 5).mul hsin).div_const (8 * μ)
    have hd := (hd1.add hd2).sub hd3
    refine hd.congr_deriv ?_
    dsimp only [Pi.pow_apply, id_eq]
    rw [modelMode_apply]
    have hsc : Real.sin (μ * y) ^ 2 + Real.cos (μ * y) ^ 2 = 1 := Real.sin_sq_add_cos_sq _
    have hcos2 : Real.cos (μ * y) ^ 2 = 1 - Real.sin (μ * y) ^ 2 := by linarith
    have hcos4 : Real.cos (μ * y) ^ 4 = (1 - Real.sin (μ * y) ^ 2) ^ 2 := by
      rw [show Real.cos (μ * y) ^ 4 = (Real.cos (μ * y) ^ 2) ^ 2 by ring, hcos2]
    field_simp [hμ.ne']
    norm_num
    rw [hcos2, hcos4, mul_comm y (Real.sqrt lam)]
    ring
  have hF_cont : ContinuousOn F (Icc 0 B) := by
    have hc : Continuous (fun y ↦ Real.cos (μ * y)) :=
      Real.continuous_cos.comp (continuous_const.mul continuous_id)
    have hs : Continuous (fun y ↦ Real.sin (μ * y)) :=
      Real.continuous_sin.comp (continuous_const.mul continuous_id)
    exact ((((continuous_const.mul continuous_id).div_const 8).add
      (((hc.pow 3).mul hs).div_const (4 * μ))).sub
      (((continuous_const.mul hc).mul hs).div_const (8 * μ))).continuousOn
  have hint : IntervalIntegrable (fun y ↦ modelMode lam y ^ 4) volume 0 B :=
    ((continuousOn_modelMode lam (Icc 0 B)).pow 4).intervalIntegrable_of_Icc hB
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hB hF_cont hF_deriv hint]
  simp [F]

/-- **Remark 1 (`eqn:alpha_f`, `main.tex:138`)**: exact closed-form expression for the
localization coefficient `α(Φ_λ)` of the model sine mode `Φ_λ(y) = sin(√λ y)` on `[0, B]`. -/
theorem locCoeff_modelMode_eq {B lam : ℝ} (hB : 0 ≤ B) (hlam : 0 < lam) :
    locCoeff 0 B (modelMode lam) =
      (B ^ 2 / 4 + Real.cos (Real.sqrt lam * B) ^ 2 / (4 * lam) -
          B * Real.cos (Real.sqrt lam * B) * Real.sin (Real.sqrt lam * B) /
            (2 * Real.sqrt lam) -
          Real.cos (Real.sqrt lam * B) ^ 4 / (4 * lam)) /
        (3 * B / 8 + Real.cos (Real.sqrt lam * B) ^ 3 * Real.sin (Real.sqrt lam * B) /
            (4 * Real.sqrt lam) -
          5 * Real.cos (Real.sqrt lam * B) * Real.sin (Real.sqrt lam * B) /
            (8 * Real.sqrt lam)) := by
  rw [locCoeff_eq_div hB, integral_modelMode_sq_eq hB hlam, integral_modelMode_pow_four_eq hB hlam]
  set μ : ℝ := Real.sqrt lam
  set c : ℝ := Real.cos (μ * B)
  set s : ℝ := Real.sin (μ * B)
  have hμ : 0 < μ := Real.sqrt_pos.mpr hlam
  have hμ_sq : μ ^ 2 = lam := Real.sq_sqrt hlam.le
  have hsc : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have hs2 : s ^ 2 = 1 - c ^ 2 := by linarith
  have hcs_sq : (B * μ - c * s) ^ 2 = B ^ 2 * μ ^ 2 - 2 * B * μ * c * s + c ^ 2 * (1 - c ^ 2) := by
    calc (B * μ - c * s) ^ 2 = B ^ 2 * μ ^ 2 - 2 * B * μ * c * s + c ^ 2 * s ^ 2 := by ring
      _ = B ^ 2 * μ ^ 2 - 2 * B * μ * c * s + c ^ 2 * (1 - c ^ 2) := by rw [hs2]
  congr 1
  field_simp [hμ.ne', hlam.ne']
  rw [hcs_sq, ← hμ_sq]
  ring

/-- Strict positivity of `locCoeff 0 B (modelMode lam)` for `0 < B` and `0 < lam`. -/
theorem locCoeff_modelMode_pos {B lam : ℝ} (hB : 0 < B) (hlam : 0 < lam) :
    0 < locCoeff 0 B (modelMode lam) :=
  locCoeff_pos_of_continuousOn hB (continuousOn_modelMode lam (Icc 0 B))
    (exists_modelMode_ne_zero hB hlam)

/-- **Remark 1 (`main.tex:140`)**: every Dirichlet Laplacian eigenfunction
`Φ_{λ_n}(y) = sin(nπ y/B)` (`n ≥ 1`, `λ_n = (nπ/B)²`) has localization coefficient
`α(Φ_{λ_n}) = 2B / 3`. -/
theorem locCoeff_modelMode_dirichlet {B : ℝ} (hB : 0 < B) {n : ℕ} (hn : 1 ≤ n)
    {lam : ℝ} (hlam : lam = ((n : ℝ) * Real.pi / B) ^ 2) :
    locCoeff 0 B (modelMode lam) = 2 * B / 3 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hω : 0 < (n : ℝ) * Real.pi / B := div_pos (mul_pos hn_pos Real.pi_pos) hB
  have hlam_pos : 0 < lam := by
    rw [hlam]
    exact sq_pos_of_pos hω
  have hsqrt : Real.sqrt lam = (n : ℝ) * Real.pi / B := by
    rw [hlam, Real.sqrt_sq hω.le]
  have harg : Real.sqrt lam * B = (n : ℝ) * Real.pi := by
    rw [hsqrt]
    exact div_mul_cancel₀ _ hB.ne'
  have hsin0 : Real.sin (Real.sqrt lam * B) = 0 := by
    rw [harg]
    exact Real.sin_nat_mul_pi n
  have hcos_sq : Real.cos (Real.sqrt lam * B) ^ 2 = 1 := by
    nlinarith [Real.sin_sq_add_cos_sq (Real.sqrt lam * B), hsin0]
  have hcos_pow4 : Real.cos (Real.sqrt lam * B) ^ 4 = 1 := by
    calc Real.cos (Real.sqrt lam * B) ^ 4
        = (Real.cos (Real.sqrt lam * B) ^ 2) ^ 2 := by ring
      _ = 1 := by rw [hcos_sq]; norm_num
  rw [locCoeff_modelMode_eq hB.le hlam_pos, hsin0, hcos_sq, hcos_pow4]
  field_simp [hB.ne', hlam_pos.ne']
  ring

/-- **Remark 1 (`eqn:bvc`, `main.tex:146`)**: explicit quantitative `O(λ⁻¹/²)` convergence rate
`|α(Φ_λ) - 2B / 3| ≤ (40 / 3) / √λ` for `0 < B` and `16 / B² ≤ λ`. -/
theorem locCoeff_modelMode_asymptotic {B lam : ℝ} (hB : 0 < B) (hlam : 16 / B ^ 2 ≤ lam) :
    |locCoeff 0 B (modelMode lam) - 2 * B / 3| ≤ (40 / 3) / Real.sqrt lam := by
  have hlam_pos : 0 < lam := lt_of_lt_of_le (by positivity) hlam
  set μ : ℝ := Real.sqrt lam
  have hμ : 0 < μ := Real.sqrt_pos.mpr hlam_pos
  have hμ_sq : μ ^ 2 = lam := Real.sq_sqrt hlam_pos.le
  have hμ_ge : 4 / B ≤ μ := by
    have h4 : (4 / B) ^ 2 ≤ μ ^ 2 := by
      rw [hμ_sq]
      linarith [show (4 / B) ^ 2 = 16 / B ^ 2 by ring]
    nlinarith [show 0 < 4 / B by positivity]
  have h4_le_Bμ : 4 ≤ B * μ := by
    have h := mul_le_mul_of_nonneg_left hμ_ge hB.le
    rwa [mul_div_cancel₀ _ hB.ne'] at h
  have h1_le_Bμ : 1 ≤ B * μ := by linarith
  set c : ℝ := Real.cos (μ * B)
  set s : ℝ := Real.sin (μ * B)
  have hc_abs : |c| ≤ 1 := Real.abs_cos_le_one _
  have hs_abs : |s| ≤ 1 := Real.abs_sin_le_one _
  have hcs_abs : |c * s| ≤ 1 := by
    rw [abs_mul]
    nlinarith [abs_nonneg c, abs_nonneg s]
  have hc3s_abs : |c ^ 3 * s| ≤ 1 := by
    rw [abs_mul, abs_pow]
    calc |c| ^ 3 * |s| ≤ 1 ^ 3 * 1 :=
          mul_le_mul (pow_le_pow_left₀ (abs_nonneg c) hc_abs 3) hs_abs (abs_nonneg s) (by norm_num)
      _ = 1 := by norm_num
  set EN : ℝ := c ^ 2 / (4 * lam) - B * c * s / (2 * μ) - c ^ 4 / (4 * lam)
  set ED : ℝ := c ^ 3 * s / (4 * μ) - 5 * c * s / (8 * μ)
  have hEN_abs : |EN| ≤ B / μ := by
    have h1 : c ^ 2 / (4 * lam) - c ^ 4 / (4 * lam) = c ^ 2 * s ^ 2 / (4 * μ ^ 2) := by
      have hs2 : s ^ 2 = 1 - c ^ 2 := by nlinarith [Real.sin_sq_add_cos_sq (μ * B)]
      rw [hμ_sq, hs2]
      ring
    have hEN' : EN = c ^ 2 * s ^ 2 / (4 * μ ^ 2) - B * (c * s) / (2 * μ) := by
      dsimp only [EN]
      rw [sub_right_comm, h1]
      ring
    have hc2s2 : |c ^ 2 * s ^ 2| ≤ 1 := by
      have heq : c ^ 2 * s ^ 2 = (c * s) ^ 2 := by ring
      rw [heq, abs_pow]
      nlinarith [abs_nonneg (c * s)]
    rw [hEN']
    calc |c ^ 2 * s ^ 2 / (4 * μ ^ 2) - B * (c * s) / (2 * μ)|
        ≤ |c ^ 2 * s ^ 2 / (4 * μ ^ 2)| + |B * (c * s) / (2 * μ)| := abs_sub _ _
      _ = |c ^ 2 * s ^ 2| / (4 * μ ^ 2) + B * |c * s| / (2 * μ) := by
          rw [abs_div, abs_div, abs_mul B (c * s),
            abs_of_pos (by positivity : 0 < 4 * μ ^ 2),
            abs_of_pos hB, abs_of_pos (by positivity : 0 < 2 * μ)]
      _ ≤ 1 / (4 * μ ^ 2) + B * 1 / (2 * μ) :=
          add_le_add (div_le_div_of_nonneg_right hc2s2 (by positivity))
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcs_abs hB.le) (by positivity))
      _ ≤ B / (4 * μ) + B / (2 * μ) := by
          have hinv : 1 / (4 * μ ^ 2) ≤ B / (4 * μ) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
          rw [mul_one]
          linarith
      _ ≤ B / μ := by
          have hpos : 0 < B / μ := div_pos hB hμ
          linarith [show B / (4 * μ) + B / (2 * μ) = 3 / 4 * (B / μ) by ring]
  have hED_abs : |ED| ≤ 1 / μ := by
    dsimp only [ED]
    calc |c ^ 3 * s / (4 * μ) - 5 * c * s / (8 * μ)|
        ≤ |c ^ 3 * s / (4 * μ)| + |5 * (c * s) / (8 * μ)| := by
          rw [show 5 * c * s = 5 * (c * s) by ring]
          exact abs_sub _ _
      _ = |c ^ 3 * s| / (4 * μ) + 5 * |c * s| / (8 * μ) := by
          rw [abs_div, abs_div, abs_mul (5 : ℝ) (c * s),
            abs_of_pos (by norm_num : (0 : ℝ) < 5),
            abs_of_pos (by positivity : 0 < 4 * μ), abs_of_pos (by positivity : 0 < 8 * μ)]
      _ ≤ 1 / (4 * μ) + 5 * 1 / (8 * μ) :=
          add_le_add (div_le_div_of_nonneg_right hc3s_abs (by positivity))
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcs_abs (by norm_num))
              (by positivity))
      _ ≤ 1 / μ := by
          have hpos : 0 < 1 / μ := div_pos zero_lt_one hμ
          linarith [show 1 / (4 * μ) + 5 * 1 / (8 * μ) = 7 / 8 * (1 / μ) by ring]
  have hED_le_B4 : |ED| ≤ B / 4 := by
    calc |ED| ≤ 1 / μ := hED_abs
      _ ≤ B / 4 := by
          rw [div_le_div_iff₀ hμ zero_lt_four]
          norm_num
          exact h4_le_Bμ
  have hD_pos : B / 8 ≤ 3 * B / 8 + ED := by
    linarith [(abs_le.mp hED_abs).1, (abs_le.mp hED_le_B4).1]
  have hD_gt0 : 0 < 3 * B / 8 + ED := lt_of_lt_of_le (by positivity) hD_pos
  have heq_sub : locCoeff 0 B (modelMode lam) - 2 * B / 3 =
      (3 * EN - 2 * B * ED) / (3 * (3 * B / 8 + ED)) := by
    have hN_eq : B ^ 2 / 4 + Real.cos (Real.sqrt lam * B) ^ 2 / (4 * lam) -
        B * Real.cos (Real.sqrt lam * B) * Real.sin (Real.sqrt lam * B) / (2 * Real.sqrt lam) -
        Real.cos (Real.sqrt lam * B) ^ 4 / (4 * lam) = B ^ 2 / 4 + EN := by
      dsimp only [EN, c, s, μ]; ring
    have hD_eq : 3 * B / 8 + Real.cos (Real.sqrt lam * B) ^ 3 * Real.sin (Real.sqrt lam * B) /
        (4 * Real.sqrt lam) -
        5 * Real.cos (Real.sqrt lam * B) * Real.sin (Real.sqrt lam * B) / (8 * Real.sqrt lam) =
        3 * B / 8 + ED := by
      dsimp only [ED, c, s, μ]; ring
    rw [locCoeff_modelMode_eq hB.le hlam_pos, hN_eq, hD_eq]
    have hD_ne : 3 * B / 8 + ED ≠ 0 := hD_gt0.ne'
    rw [div_sub_div _ _ hD_ne (by norm_num : (3 : ℝ) ≠ 0),
      div_eq_div_iff (mul_ne_zero hD_ne (by norm_num)) (mul_ne_zero (by norm_num) hD_ne)]
    ring
  rw [heq_sub, abs_div, abs_of_pos (by positivity : 0 < 3 * (3 * B / 8 + ED))]
  have hnum_abs : |3 * EN - 2 * B * ED| ≤ 5 * B / μ := by
    calc |3 * EN - 2 * B * ED|
        ≤ |3 * EN| + |2 * B * ED| := abs_sub _ _
      _ = 3 * |EN| + 2 * B * |ED| := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
            abs_of_pos (by positivity : 0 < 2 * B)]
      _ ≤ 3 * (B / μ) + 2 * B * (1 / μ) :=
          add_le_add (mul_le_mul_of_nonneg_left hEN_abs (by norm_num))
            (mul_le_mul_of_nonneg_left hED_abs (by positivity))
      _ = 5 * B / μ := by ring
  calc |3 * EN - 2 * B * ED| / (3 * (3 * B / 8 + ED))
      ≤ (5 * B / μ) / (3 * (B / 8)) :=
        div_le_div₀ (by positivity) hnum_abs (by positivity) (by linarith)
    _ = (40 / 3) / μ := by
        field_simp [hB.ne', hμ.ne']
        ring

/-- **Remark 1 (`eqn:flim`, `main.tex:142`)**: high-frequency limit `lim_{λ → ∞} α(Φ_λ) = 2B / 3`.
-/
theorem tendsto_locCoeff_modelMode {B : ℝ} (hB : 0 < B) :
    Tendsto (fun lam ↦ locCoeff 0 B (modelMode lam)) atTop (𝓝 (2 * B / 3)) := by
  refine tendsto_sub_nhds_zero_iff.mp (squeeze_zero_norm'
    (f := fun lam ↦ locCoeff 0 B (modelMode lam) - 2 * B / 3)
    (a := fun lam ↦ (40 / 3) / Real.sqrt lam) ?_ ?_)
  · filter_upwards [eventually_ge_atTop (16 / B ^ 2)] with lam hlam
    rw [Real.norm_eq_abs]
    exact locCoeff_modelMode_asymptotic hB hlam
  · exact tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop

/-- **Remark 3 (`main.tex:157-159`)**: for any operator with nontrivial Liouville potential `Q`,
the non-asymptotic lower bound factor `((1 - b(B, λ)) / (1 + a(B, λ)))⁴` is strictly increasing in
`λ` on `{λ > 0 | a(B, λ) < 1 ∧ b(B, λ) < 1}`. -/
theorem strictMonoOn_nonAsymptoticLowerFactor {L : ℝ}
    (op : SturmLiouville.RegularOperator 0 L)
    (hq : 0 < supNormOn 0 (liouvilleLength op) (liouvillePotential op) ∨
      0 < lpNormReal 4 0 (liouvilleLength op) (liouvillePotential op)) :
    StrictMonoOn
      (fun lam ↦ ((1 - boundB op lam) / (1 + boundA op lam)) ^ 4)
      {lam : ℝ | 0 < lam ∧ boundA op lam < 1 ∧ boundB op lam < 1} := by
  set B : ℝ := liouvilleLength op
  set Q : ℝ → ℝ := liouvillePotential op
  have hB : 0 < B := liouvilleLength_pos op
  intro lam₁ h₁ lam₂ h₂ hlt
  obtain ⟨hlam₁, ha₁, hb₁⟩ := h₁
  obtain ⟨hlam₂, ha₂, hb₂⟩ := h₂
  have hμ₁ : 0 < Real.sqrt lam₁ := Real.sqrt_pos.mpr hlam₁
  have hμ₂ : 0 < Real.sqrt lam₂ := Real.sqrt_pos.mpr hlam₂
  have hμ_lt : Real.sqrt lam₁ < Real.sqrt lam₂ := Real.sqrt_lt_sqrt hlam₁.le hlt
  have hQ_inf_nonneg : 0 ≤ supNormOn 0 B Q := by
    rw [supNormOn_def]
    refine Real.sSup_nonneg ?_
    rintro _ ⟨z, _, rfl⟩
    exact abs_nonneg _
  have ha₀ : 0 ≤ boundA op lam₂ := by
    rw [boundA_def]
    exact div_nonneg (mul_nonneg hB.le hQ_inf_nonneg) (by positivity)
  have hQ4_nonneg : 0 ≤ lpNormReal 4 0 B Q := lpNormReal_nonneg hB.le Q
  have ha_le : boundA op lam₂ ≤ boundA op lam₁ := by
    rw [boundA_def, boundA_def]
    exact div_le_div_of_nonneg_left (mul_nonneg hB.le hQ_inf_nonneg) (by positivity)
      (mul_le_mul_of_nonneg_left hμ_lt.le zero_le_two)
  set C₁ : ℝ := B ^ 3 / 12 + 5 * B / (32 * lam₁) + 5 / (32 * lam₁ ^ ((3 : ℝ) / 2))
  set C₂ : ℝ := B ^ 3 / 12 + 5 * B / (32 * lam₂) + 5 / (32 * lam₂ ^ ((3 : ℝ) / 2))
  have hlam32_lt : lam₁ ^ ((3 : ℝ) / 2) < lam₂ ^ ((3 : ℝ) / 2) :=
    Real.rpow_lt_rpow hlam₁.le hlt (by norm_num)
  have hlam32_pos₁ : 0 < lam₁ ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hlam₁ _
  have hlam32_pos₂ : 0 < lam₂ ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hlam₂ _
  have hC₂_pos : 0 < C₂ := by positivity
  have hC_lt : C₂ < C₁ := by
    have ht1 : 5 * B / (32 * lam₂) < 5 * B / (32 * lam₁) :=
      div_lt_div_of_pos_left (by positivity) (by positivity)
        (mul_lt_mul_of_pos_left hlt (by norm_num))
    have ht2 : 5 / (32 * lam₂ ^ ((3 : ℝ) / 2)) < 5 / (32 * lam₁ ^ ((3 : ℝ) / 2)) :=
      div_lt_div_of_pos_left (by norm_num) (by positivity)
        (mul_lt_mul_of_pos_left hlam32_lt (by norm_num))
    dsimp only [C₁, C₂]
    linarith
  have hC_rpow_lt : C₂ ^ ((1 : ℝ) / 4) < C₁ ^ ((1 : ℝ) / 4) :=
    Real.rpow_lt_rpow hC₂_pos.le hC_lt (by norm_num)
  have hb_le : boundB op lam₂ ≤ boundB op lam₁ := by
    rw [boundB_def, boundB_def]
    calc C₂ ^ ((1 : ℝ) / 4) * lpNormReal 4 0 B Q / Real.sqrt lam₂
        ≤ C₁ ^ ((1 : ℝ) / 4) * lpNormReal 4 0 B Q / Real.sqrt lam₂ :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hC_rpow_lt.le hQ4_nonneg) hμ₂.le
      _ ≤ C₁ ^ ((1 : ℝ) / 4) * lpNormReal 4 0 B Q / Real.sqrt lam₁ :=
          div_le_div_of_nonneg_left
            (mul_nonneg (Real.rpow_nonneg (hC₂_pos.trans hC_lt).le _) hQ4_nonneg) hμ₁ hμ_lt.le
  have hstrict : boundB op lam₂ < boundB op lam₁ ∨ boundA op lam₂ < boundA op lam₁ := by
    rcases hq with hq_inf | hq_4
    · right
      rw [boundA_def, boundA_def]
      exact div_lt_div_of_pos_left (mul_pos hB hq_inf) (by positivity)
        (mul_lt_mul_of_pos_left hμ_lt zero_lt_two)
    · left
      rw [boundB_def, boundB_def]
      calc C₂ ^ ((1 : ℝ) / 4) * lpNormReal 4 0 B Q / Real.sqrt lam₂
          < C₁ ^ ((1 : ℝ) / 4) * lpNormReal 4 0 B Q / Real.sqrt lam₂ :=
            div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hC_rpow_lt hq_4) hμ₂
        _ < C₁ ^ ((1 : ℝ) / 4) * lpNormReal 4 0 B Q / Real.sqrt lam₁ :=
            div_lt_div_of_pos_left
              (mul_pos (Real.rpow_pos_of_pos (hC₂_pos.trans hC_lt) _) hq_4) hμ₁ hμ_lt
  have h1b₁_pos : 0 < 1 - boundB op lam₁ := by linarith
  have h1a₁_pos : 0 < 1 + boundA op lam₁ := by
    have ha1_nonneg : 0 ≤ boundA op lam₁ := ha₀.trans ha_le
    linarith
  have h1a₂_pos : 0 < 1 + boundA op lam₂ := by linarith
  have hquot_lt :
      (1 - boundB op lam₁) / (1 + boundA op lam₁) <
        (1 - boundB op lam₂) / (1 + boundA op lam₂) := by
    rw [div_lt_div_iff₀ h1a₁_pos h1a₂_pos]
    rcases hstrict with hb_lt | ha_lt
    · nlinarith
    · nlinarith
  exact pow_lt_pow_left₀ hquot_lt (div_nonneg h1b₁_pos.le h1a₁_pos.le) (by decide : 4 ≠ 0)

end ModelModeRemarks

end Papers.arxiv_2306_16137

end
