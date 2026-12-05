module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amarjit Budhiraja, Adam Waterbury, Pavlos
   Zoubouloglou, "Large deviations for empirical measures of self-interacting Markov chains",
   arXiv:2304.01384, https://arxiv.org/abs/2304.01384, DOI:
   https://doi.org/10.1016/j.spa.2025.104640. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_01384.NearOptimalPath

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Self-Interacting Markov Chains: Interval-Average Exponential Estimates

This module proves the Fubini boundary and exponential cost estimates for interval-averaged
controls used in Section 5 Subsection 5.3 of Amarjit Budhiraja, Adam Waterbury, and Pavlos
Zoubouloglou, *Large deviations for empirical measures of self-interacting Markov chains*
(`arXiv:2304.01384`). All results hold under standard Lean axioms.

## Main declarations

- `integral_intervalAvg_sub_le`, `exp_integral_intervalAvg_le`: Fubini remainder estimates for
  interval averages (`\eqref{eq:1401aa}`).
-/

@[expose] public section

namespace Papers.arxiv_2304_01384

open Filter InformationTheory MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

section IntervalAverageEstimates

/-- Fubini boundary estimate for the integral of a $\kappa$-interval average versus the original
$[0, 1]$-valued measurable function. -/
theorem integral_intervalAvg_sub_le {f : ℝ → ℝ} (hf_m : Measurable f)
    (hf0 : ∀ u, 0 ≤ f u) (hf1 : ∀ u, f u ≤ 1) {κ t : ℝ} (hκ : 0 < κ) (ht : 0 ≤ t) :
    |(∫ s in Set.Icc 0 t, κ⁻¹ * ∫ u in Set.Icc s (s + κ), f u) - ∫ s in Set.Icc 0 t, f s| ≤
      (∫ u in Set.Icc 0 κ, f u) + ∫ u in Set.Icc t (t + κ), f u := by
  have hf_i : ∀ a b, IntegrableOn f (Set.Icc a b) := fun a b ↦
    integrableOn_Icc_of_measurable_bounded hf_m (C := 1) fun u _ ↦ by
      rw [abs_of_nonneg (hf0 u)]; exact hf1 u
  let μ1 := volume.restrict (Set.Icc (0 : ℝ) t)
  let μ2 := volume.restrict (Set.Icc (0 : ℝ) κ)
  have : IsFiniteMeasure μ1 := ⟨by simp [μ1]⟩
  have : IsFiniteMeasure μ2 := ⟨by simp [μ2]⟩
  let K : ℝ × ℝ → ℝ := fun p ↦ f (p.1 + p.2)
  have hK_int : Integrable K (μ1.prod μ2) := by
    have hprod : μ1.prod μ2 = volume.restrict (Set.Icc 0 t ×ˢ Set.Icc 0 κ) :=
      Measure.prod_restrict _ _
    refine ⟨(hf_m.comp (measurable_fst.add measurable_snd)).aestronglyMeasurable, ?_⟩
    rw [hprod]; refine HasFiniteIntegral.restrict_of_bounded (C := 1)
      (by simpa [hprod] using measure_lt_top (μ1.prod μ2) Set.univ) ?_
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with p _
    dsimp [K]; rw [abs_of_nonneg (hf0 _)]; exact hf1 _
  have hfub : ∫ s in Set.Icc 0 t, κ⁻¹ * ∫ u in Set.Icc s (s + κ), f u =
      κ⁻¹ * ∫ r in Set.Icc 0 κ, ∫ s in Set.Icc 0 t, f (s + r) := by
    rw [integral_const_mul]
    simp_rw [setIntegral_Icc_shift f _ hκ.le]
    exact congrArg (κ⁻¹ * ·) ((integral_prod K hK_int).symm.trans (integral_prod_symm K hK_int))
  have hconst : ∫ s in Set.Icc 0 t, f s =
      κ⁻¹ * ∫ _r in Set.Icc 0 κ, (∫ s in Set.Icc 0 t, f s) := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hκ.le, sub_zero,
      inv_mul_cancel_left₀ hκ.ne']
  rw [hfub, hconst, ← mul_sub, ← integral_sub hK_int.integral_prod_right
      ((continuousOn_const (c := ∫ s in Set.Icc 0 t, f s)).integrableOn_Icc (μ := volume)),
    abs_mul, abs_of_pos (inv_pos.mpr hκ)]
  let B : ℝ := (∫ u in Set.Icc 0 κ, f u) + ∫ u in Set.Icc t (t + κ), f u
  have hslice : ∀ r ∈ Set.Icc 0 κ,
      ‖(∫ s in Set.Icc 0 t, f (s + r)) - ∫ s in Set.Icc 0 t, f s‖ ≤ B := fun r hr ↦ by
    have hsh : ∫ s in Set.Icc 0 t, f (s + r) = ∫ u in Set.Icc r (r + t), f u := by
      rw [setIntegral_Icc_shift f r ht]; exact setIntegral_congr_fun measurableSet_Icc
        fun s _ ↦ by simp only [add_comm]
    have hdiff := setIntegral_Icc_shift_sub hr.1 ht (hf_i 0 (r + t))
    rw [zero_add] at hdiff
    have h1 : ∫ u in Set.Icc 0 r, f u ≤ ∫ u in Set.Icc 0 κ, f u :=
      setIntegral_mono_set (hf_i 0 κ) (Eventually.of_forall hf0)
        (Eventually.of_forall fun u hu ↦ ⟨hu.1, hu.2.trans hr.2⟩)
    have h2 : ∫ u in Set.Icc t (r + t), f u ≤ ∫ u in Set.Icc t (t + κ), f u :=
      setIntegral_mono_set (hf_i t (t + κ)) (Eventually.of_forall hf0)
        (Eventually.of_forall fun u hu ↦ ⟨hu.1, hu.2.trans (by linarith [hr.2])⟩)
    have h01 : 0 ≤ ∫ u in Set.Icc 0 r, f u :=
      setIntegral_nonneg (s := Set.Icc 0 r) measurableSet_Icc fun u _ ↦ hf0 u
    have h02 : 0 ≤ ∫ u in Set.Icc t (r + t), f u :=
      setIntegral_nonneg (s := Set.Icc t (r + t)) measurableSet_Icc fun u _ ↦ hf0 u
    rw [Real.norm_eq_abs, hsh, ← neg_sub (∫ r in Set.Icc 0 t, f r) _, abs_neg, hdiff]
    dsimp [B]; rw [abs_le]; constructor <;> linarith
  have hbd := norm_setIntegral_le_of_norm_le_const (s := Set.Icc 0 κ) (μ := volume)
    measure_Icc_lt_top hslice
  rw [Real.norm_eq_abs, Real.volume_real_Icc_of_le hκ.le, sub_zero] at hbd
  exact (mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr hκ.le)).trans_eq
    (by rw [mul_comm B κ, inv_mul_cancel_left₀ hκ.ne'])

/-- Fubini exponential cost estimate `\eqref{eq:1401aa}` for interval-averaged bounded functions. -/
theorem exp_integral_intervalAvg_le {R : ℝ → ℝ} (hR_m : Measurable R)
    (hR0 : ∀ u, 0 ≤ R u) {C : ℝ} (hC0 : 0 ≤ C) (hRC : ∀ u, R u ≤ C) {κ T : ℝ} (hκ : 0 < κ)
    (hT : 0 ≤ T) :
    ∫ s in Set.Icc 0 T, Real.exp s * (κ⁻¹ * ∫ u in Set.Icc s (s + κ), R u) ≤
      (∫ u in Set.Icc 0 T, Real.exp u * R u) + κ * Real.exp T * C := by
  let μ1 := volume.restrict (Set.Icc (0 : ℝ) T)
  let μ2 := volume.restrict (Set.Icc (0 : ℝ) κ)
  have : IsFiniteMeasure μ1 := ⟨by simp [μ1]⟩
  have : IsFiniteMeasure μ2 := ⟨by simp [μ2]⟩
  let K : ℝ × ℝ → ℝ := fun p ↦ Real.exp p.1 * R (p.1 + p.2)
  have hK_int : Integrable K (μ1.prod μ2) := by
    have hprod : μ1.prod μ2 = volume.restrict (Set.Icc 0 T ×ˢ Set.Icc 0 κ) :=
      Measure.prod_restrict _ _
    refine ⟨(Real.continuous_exp.measurable.comp measurable_fst |>.mul
      (hR_m.comp (measurable_fst.add measurable_snd))).aestronglyMeasurable, ?_⟩
    rw [hprod]; refine HasFiniteIntegral.restrict_of_bounded (C := Real.exp T * C)
      (by simpa [hprod] using measure_lt_top (μ1.prod μ2) Set.univ) ?_
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with p hp
    dsimp [K]; rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (hR0 _)]
    exact mul_le_mul (Real.exp_le_exp.mpr hp.1.2) (hRC _) (hR0 _) (Real.exp_pos _).le
  have hfub : ∫ s in Set.Icc 0 T, Real.exp s * (κ⁻¹ * ∫ u in Set.Icc s (s + κ), R u) =
      κ⁻¹ * ∫ r in Set.Icc 0 κ, ∫ s in Set.Icc 0 T, K (s, r) := by
    have hcongr : (fun s ↦ Real.exp s * (κ⁻¹ * ∫ u in Set.Icc s (s + κ), R u)) =
        fun s ↦ κ⁻¹ * ∫ r in Set.Icc 0 κ, K (s, r) := funext fun s ↦ by
      rw [setIntegral_Icc_shift R s hκ.le, ← mul_left_comm, ← integral_const_mul]
    rw [hcongr, integral_const_mul]
    exact congrArg (κ⁻¹ * ·) ((integral_prod K hK_int).symm.trans (integral_prod_symm K hK_int))
  let B : ℝ := (∫ u in Set.Icc 0 T, Real.exp u * R u) + κ * Real.exp T * C
  have hslice : ∀ r ∈ Set.Icc 0 κ, ∫ s in Set.Icc 0 T, K (s, r) ≤ B := fun r hr ↦ by
    let g : ℝ → ℝ := fun u ↦ Real.exp (-r) * (Real.exp u * R u)
    have hg0 : ∀ u, 0 ≤ g u := fun u ↦ mul_nonneg (Real.exp_pos _).le
      (mul_nonneg (Real.exp_pos _).le (hR0 u))
    have hg_i : ∀ a b, IntegrableOn g (Set.Icc a b) := fun a b ↦
      integrableOn_Icc_of_measurable_bounded
        (measurable_const.mul (Real.continuous_exp.measurable.mul hR_m))
        (C := Real.exp (-r) * (Real.exp b * C)) fun u hu ↦ by
          dsimp [g]; rw [abs_of_nonneg (hg0 u)]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul (Real.exp_le_exp.mpr hu.2) (hRC u) (hR0 u) (Real.exp_pos _).le)
            (Real.exp_pos _).le
    have hsh : ∫ s in Set.Icc 0 T, K (s, r) = ∫ u in Set.Icc r (r + T), g u := by
      rw [setIntegral_Icc_shift g r hT]
      refine setIntegral_congr_fun measurableSet_Icc fun s _ ↦ ?_
      dsimp only [K, g]
      rw [add_comm r s, ← mul_assoc, ← Real.exp_add, show -r + (s + r) = s by ring]
    have hsub1 : ∫ u in Set.Icc r (r + T), g u ≤ ∫ u in Set.Icc 0 (r + T), g u :=
      setIntegral_mono_set (hg_i 0 (r + T)) (Eventually.of_forall hg0)
        (Eventually.of_forall fun u hu ↦ ⟨hr.1.trans hu.1, hu.2⟩)
    have hdisj : Disjoint (Set.Icc 0 T) (Set.Ioc T (r + T)) :=
      Set.disjoint_left.mpr fun u h1 h2 ↦ h2.1.not_ge h1.2
    have hsplit : ∫ u in Set.Icc 0 (r + T), g u =
        (∫ u in Set.Icc 0 T, g u) + ∫ u in Set.Ioc T (r + T), g u := by
      rw [show Set.Icc 0 (r + T) = Set.Icc 0 T ∪ Set.Ioc T (r + T) from
        (Set.Icc_union_Ioc_eq_Icc hT (by linarith [hr.1])).symm]
      exact setIntegral_union hdisj measurableSet_Ioc (hg_i 0 T)
        ((hg_i 0 (r + T)).mono_set fun u hu ↦ ⟨hT.trans hu.1.le, hu.2⟩)
    have hI1 : ∫ u in Set.Icc 0 T, g u ≤ ∫ u in Set.Icc 0 T, Real.exp u * R u := by
      refine setIntegral_mono_on (hg_i 0 T) (integrableOn_Icc_of_measurable_bounded
        (Real.continuous_exp.measurable.mul hR_m) (C := Real.exp T * C) fun u hu ↦ by
          change |Real.exp u * R u| ≤ Real.exp T * C
          rw [abs_mul, abs_of_pos (Real.exp_pos u), abs_of_nonneg (hR0 u)]
          exact mul_le_mul (Real.exp_le_exp.mpr hu.2) (hRC u) (hR0 u) (Real.exp_pos _).le)
        measurableSet_Icc fun u _ ↦ ?_
      exact mul_le_of_le_one_left (mul_nonneg (Real.exp_pos _).le (hR0 u))
        (Real.exp_le_one_iff.mpr (by linarith [hr.1]))
    have hI2 : ∫ u in Set.Ioc T (r + T), g u ≤ κ * Real.exp T * C := by
      have hle := norm_setIntegral_le_of_norm_le_const (s := Set.Ioc T (r + T)) (μ := volume)
        (C := Real.exp T * C) measure_Ioc_lt_top fun u hu ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hg0 u)]; dsimp [g]
          rw [← mul_assoc, ← Real.exp_add]
          exact mul_le_mul (Real.exp_le_exp.mpr (by linarith [hu.2])) (hRC u) (hR0 u)
            (Real.exp_pos _).le
      rw [Real.norm_eq_abs, abs_of_nonneg (setIntegral_nonneg measurableSet_Ioc fun u _ ↦ hg0 u),
        Real.volume_real_Ioc_of_le (by linarith [hr.1]), show r + T - T = r by ring] at hle
      exact hle.trans ((mul_le_mul_of_nonneg_left hr.2
        (mul_nonneg (Real.exp_pos _).le hC0)).trans_eq (by ring))
    linarith [hsh, hsub1, hsplit, hI1, hI2]
  rw [hfub]
  have hint := setIntegral_mono_on hK_int.integral_prod_right
    ((continuousOn_const (c := B)).integrableOn_Icc (μ := volume)) measurableSet_Icc hslice
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hκ.le, sub_zero] at hint
  exact (mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr hκ.le)).trans_eq
    (inv_mul_cancel_left₀ hκ.ne' B)

end IntervalAverageEstimates

end Papers.arxiv_2304_01384
