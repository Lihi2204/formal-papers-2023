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

public import Papers.arxiv_2311_14528.LinearTransportCutoffs

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Friedrichs Commutator and Mollifier `L¹` Convergence (`arXiv:2311.14528`)

This module establishes joint measurability, pointwise Friedrichs commutator estimates, and
`L¹((0, T) × (-R₁, R₁))` convergence for spatial mollifications of bounded measurable functions:

* `stronglyMeasurable_ltConv`, `stronglyMeasurable_ltFluxConv`: joint strong measurability of
  `ltConv δ g` and `ltFluxConv δ b g`.
* `abs_ltCommutator_le`: pointwise Friedrichs commutator bound in terms of spatial translation
  moduli of `g` and `∂_x b`.
* `linearTransport_commutator_l1_tendsto`: `L¹((0, T) × (-R₁, R₁))` convergence to `0` of
  `ltCommutator (1 / (k + 1)) b g`.
* `ltConv_l1_tendsto`: `L¹((0, T) × (-R₁, R₁))` convergence of `ltConv (1 / (k + 1)) g` to `g`.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_14528

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

section FriedrichsCommutator

theorem stronglyMeasurable_ltConv (δ : ℝ) {g : ℝ → ℝ → ℝ} (hg_meas : Measurable (uncurry g)) :
    StronglyMeasurable (uncurry (ltConv δ g)) := by
  have hm : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ ltBump δ (q.1.2 - q.2) * g q.1.1 q.2) :=
    ((contDiff_ltBump δ).continuous.measurable.comp
      (measurable_fst.snd.sub measurable_snd)).mul
      (hg_meas.comp (measurable_fst.fst.prodMk measurable_snd))
  have heq : uncurry (ltConv δ g) =
      fun p : ℝ × ℝ ↦ ∫ y : ℝ, ltBump δ (p.2 - y) * g p.1 y := by
    ext p; exact ltConv_apply δ g p.1 p.2
  simpa only [heq] using hm.stronglyMeasurable.integral_prod_right'

theorem stronglyMeasurable_ltFluxConv (δ : ℝ) {b g : ℝ → ℝ → ℝ}
    (hb_cont : Continuous (uncurry b)) (hg_meas : Measurable (uncurry g)) :
    StronglyMeasurable (uncurry (ltFluxConv δ b g)) := by
  have hm : Measurable
      (fun q : (ℝ × ℝ) × ℝ ↦ deriv (ltBump δ) (q.1.2 - q.2) * b q.1.1 q.2 * g q.1.1 q.2) :=
    ((((contDiff_ltBump δ).continuous_deriv (by simp)).measurable.comp
      (measurable_fst.snd.sub measurable_snd)).mul
      (hb_cont.measurable.comp (measurable_fst.fst.prodMk measurable_snd))).mul
      (hg_meas.comp (measurable_fst.fst.prodMk measurable_snd))
  have heq : uncurry (ltFluxConv δ b g) =
      fun p : ℝ × ℝ ↦ ∫ y : ℝ, deriv (ltBump δ) (p.2 - y) * b p.1 y * g p.1 y := by
    ext p; exact ltFluxConv_apply δ b g p.1 p.2
  simpa only [heq] using hm.stronglyMeasurable.integral_prod_right'

/-- Pointwise Friedrichs commutator bound in terms of spatial difference quotients of `g` and
`deriv (b t)`. -/
theorem abs_ltCommutator_le {δ M L_b : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) (hLb : 0 ≤ L_b)
    {b g : ℝ → ℝ → ℝ} (hb_lip : ∀ t x₁ x₂ : ℝ, |b t x₁ - b t x₂| ≤ L_b * |x₁ - x₂|)
    (hb_cont : ∀ t : ℝ, Continuous (b t)) (hg_meas : Measurable (uncurry g))
    (hg_bd : ∀ t y : ℝ, |g t y| ≤ M) (t x : ℝ) :
    |ltCommutator δ b g t x| ≤
      (∫ u in Icc (-1 : ℝ) 1,
        (L_b * (|deriv (normalizedRadialBump : ℝ → ℝ) u| * |u| + normalizedRadialBump u)) *
          |g t (x - δ * u) - g t x|) +
      M * ∫ u in Icc (-1 : ℝ) 1,
        normalizedRadialBump u * |deriv (b t) x - deriv (b t) (x - δ * u)| := by
  have hg_t : Measurable (g t) := hg_meas.comp (measurable_const.prodMk measurable_id)
  have hj_shift : Integrable (fun z : ℝ ↦ ltBump δ z * g t (x - z)) volume := by
    refine ((integrable_ltBump hδ).const_mul M).mono'
      (((contDiff_ltBump δ).continuous.measurable.mul
        (hg_t.comp (measurable_const.sub measurable_id))).aestronglyMeasurable)
      (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ltBump_nonneg hδ.le _), mul_comm M]
    exact mul_le_mul_of_nonneg_left (hg_bd t (x - z)) (ltBump_nonneg hδ.le _)
  have hdj_int : Integrable (deriv (ltBump δ)) volume :=
    ((contDiff_ltBump δ).continuous_deriv (by simp)).integrable_of_hasCompactSupport
      (hasCompactSupport_ltBump hδ).deriv
  have hdj_shift : Integrable (fun z : ℝ ↦ deriv (ltBump δ) z * g t (x - z)) volume := by
    refine (hdj_int.norm.const_mul M).mono'
      ((((contDiff_ltBump δ).continuous_deriv (by simp)).measurable.mul
        (hg_t.comp (measurable_const.sub measurable_id))).aestronglyMeasurable)
      (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hg_bd t (x - z)) (abs_nonneg _)
  have hconv_eq : ltConv δ g t x = ∫ z : ℝ, ltBump δ z * g t (x - z) := by
    rw [← integral_sub_left_eq_self (fun z ↦ ltBump δ z * g t (x - z)) volume x, ltConv_apply]
    congr 1; ext y; rw [sub_sub_cancel]
  have hderiv_eq : deriv (ltConv δ g t) x = ∫ z : ℝ, deriv (ltBump δ) z * g t (x - z) := by
    rw [(hasDerivAt_ltConv hδ hM hg_meas hg_bd t x).deriv,
      ← integral_sub_left_eq_self (fun z ↦ deriv (ltBump δ) z * g t (x - z)) volume x]
    congr 1; ext y; rw [sub_sub_cancel]
  have hflux_eq : ltFluxConv δ b g t x =
      ∫ z : ℝ, deriv (ltBump δ) z * b t (x - z) * g t (x - z) := by
    rw [← integral_sub_left_eq_self (fun z ↦ deriv (ltBump δ) z * b t (x - z) * g t (x - z))
      volume x, ltFluxConv_apply]
    congr 1; ext y; rw [sub_sub_cancel]
  have h_bt_lw : LipschitzWith ⟨L_b, hLb⟩ (b t) := LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ by
    rw [Real.dist_eq, Real.dist_eq]; exact hb_lip t x₁ x₂
  have hdb_bd : ∀ y : ℝ, |deriv (b t) y| ≤ L_b := fun y ↦ by
    have hn := norm_deriv_le_of_lipschitz h_bt_lw (x₀ := y)
    rw [Real.norm_eq_abs] at hn
    exact hn
  let Kz (z : ℝ) : ℝ :=
    deriv (ltBump δ) z * (b t x - b t (x - z)) + ltBump δ z * deriv (b t) x
  have hKz_bd : ∀ z : ℝ, |Kz z| ≤ L_b * |z| * |deriv (ltBump δ) z| + L_b * ltBump δ z :=
    fun z ↦ by
      dsimp [Kz]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (ltBump_nonneg hδ.le z)]
      have h1 : |b t x - b t (x - z)| ≤ L_b * |z| := by
        simpa [sub_sub_cancel] using hb_lip t x (x - z)
      calc |deriv (ltBump δ) z| * |b t x - b t (x - z)| + ltBump δ z * |deriv (b t) x|
          ≤ |deriv (ltBump δ) z| * (L_b * |z|) + ltBump δ z * L_b := by
              gcongr <;> [exact ltBump_nonneg hδ.le z; exact hdb_bd x]
        _ = L_b * |z| * |deriv (ltBump δ) z| + L_b * ltBump δ z := by ring
  have hKz_int1 : Integrable (fun z : ℝ ↦ Kz z * (g t (x - z) - g t x)) volume := by
    have hK_cont : Continuous Kz :=
      (((contDiff_ltBump δ).continuous_deriv (by simp)).mul
        (continuous_const.sub ((hb_cont t).comp (continuous_const.sub continuous_id)))).add
        ((contDiff_ltBump δ).continuous.mul continuous_const)
    have hK_supp : HasCompactSupport Kz := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -δ) (b := δ))
        fun z hz ↦ ?_
      by_contra hnot
      rw [mem_Icc, not_and_or, not_le, not_le] at hnot
      have hge : δ ≤ |z| := by
        rcases hnot with h1 | h2
        · exact le_trans (by linarith) (neg_le_abs z)
        · exact le_trans h2.le (le_abs_self z)
      exact hz (by
        dsimp [Kz]
        rw [deriv_ltBump_eq_zero_of_le_abs hδ hge, ltBump_eq_zero_of_le_abs hδ hge]
        ring)
    have hK_int : Integrable Kz volume := hK_cont.integrable_of_hasCompactSupport hK_supp
    refine (hK_int.norm.const_mul (2 * M)).mono'
      (hK_cont.measurable.mul ((hg_t.comp (measurable_const.sub measurable_id)).sub
        measurable_const)).aestronglyMeasurable
      (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm (2 * M)]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    calc |g t (x - z) - g t x| ≤ |g t (x - z)| + |g t x| := abs_sub _ _
      _ ≤ M + M := add_le_add (hg_bd t _) (hg_bd t _)
      _ = 2 * M := by ring
  have hKz_diff_int :
      Integrable (fun z : ℝ ↦ deriv (ltBump δ) z * (b t x - b t (x - z))) volume := by
    have hc : Continuous (fun z : ℝ ↦ deriv (ltBump δ) z * (b t x - b t (x - z))) :=
      ((contDiff_ltBump δ).continuous_deriv (by simp)).mul
        (continuous_const.sub ((hb_cont t).comp (continuous_const.sub continuous_id)))
    exact hc.integrable_of_hasCompactSupport ((hasCompactSupport_ltBump hδ).deriv.mul_right)
  have hKz_lin_int : Integrable (fun z : ℝ ↦ ltBump δ z * deriv (b t) x) volume :=
    (integrable_ltBump hδ).mul_const _
  have hKz_int2 : Integrable (fun z : ℝ ↦ Kz z * g t x) volume :=
    (hKz_diff_int.add hKz_lin_int).mul_const (g t x)
  have hflux_int :
      Integrable (fun z : ℝ ↦ deriv (ltBump δ) z * b t (x - z) * g t (x - z)) volume := by
    have hcont_b : Continuous (fun z ↦ deriv (ltBump δ) z * b t (x - z)) :=
      ((contDiff_ltBump δ).continuous_deriv (by simp)).mul
        ((hb_cont t).comp (continuous_const.sub continuous_id))
    have hsupp_b : HasCompactSupport (fun z ↦ deriv (ltBump δ) z * b t (x - z)) :=
      (hasCompactSupport_ltBump hδ).deriv.mul_right
    refine ((hcont_b.integrable_of_hasCompactSupport hsupp_b).norm.const_mul M).mono'
      ((hcont_b.measurable.mul
        (hg_t.comp (measurable_const.sub measurable_id))).aestronglyMeasurable)
      (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hg_bd t _) (abs_nonneg _)
  have hcomm_eq : ltCommutator δ b g t x =
      (∫ z : ℝ, Kz z * (g t (x - z) - g t x)) +
      g t x * ∫ z : ℝ, ltBump δ z * (deriv (b t) x - deriv (b t) (x - z)) := by
    have hcomb : ltCommutator δ b g t x = ∫ z : ℝ, Kz z * g t (x - z) := by
      have h1 : b t x * deriv (ltConv δ g t) x =
          ∫ z : ℝ, b t x * (deriv (ltBump δ) z * g t (x - z)) := by
        rw [hderiv_eq, ← integral_const_mul]
      have h2 : deriv (b t) x * ltConv δ g t x =
          ∫ z : ℝ, deriv (b t) x * (ltBump δ z * g t (x - z)) := by
        rw [hconv_eq, ← integral_const_mul]
      have ha := integral_add (hdj_shift.const_mul (b t x)) (hj_shift.const_mul (deriv (b t) x))
      have hs := integral_sub
        ((hdj_shift.const_mul (b t x)).add (hj_shift.const_mul (deriv (b t) x))) hflux_int
      rw [ltCommutator_apply, h1, h2, hflux_eq, ← ha]
      change (∫ z : ℝ, ((fun y ↦ b t x * (deriv (ltBump δ) y * g t (x - y))) +
        fun y ↦ deriv (b t) x * (ltBump δ y * g t (x - y))) z) -
        ∫ z : ℝ, deriv (ltBump δ) z * b t (x - z) * g t (x - z) = _
      rw [← hs]
      congr 1; ext z; dsimp only [Kz, Pi.add_apply, Pi.sub_apply]; ring
    have hsplit : ∫ z : ℝ, Kz z * g t (x - z) =
        (∫ z : ℝ, Kz z * (g t (x - z) - g t x)) + ∫ z : ℝ, Kz z * g t x := by
      rw [← integral_add hKz_int1 hKz_int2]
      congr 1; ext z; ring
    have hibp :
        ∫ z : ℝ, Kz z = ∫ z : ℝ, ltBump δ z * (deriv (b t) x - deriv (b t) (x - z)) := by
      have h3 : Integrable (fun z : ℝ ↦ ltBump δ z * deriv (b t) (x - z)) volume := by
        refine ((integrable_ltBump hδ).const_mul L_b).mono'
          (((contDiff_ltBump δ).continuous.measurable.mul
            ((measurable_deriv (b t)).comp
              (measurable_const.sub measurable_id))).aestronglyMeasurable)
          (Eventually.of_forall fun z ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ltBump_nonneg hδ.le z), mul_comm L_b]
        exact mul_le_mul_of_nonneg_left (hdb_bd _) (ltBump_nonneg hδ.le z)
      calc ∫ z : ℝ, Kz z
          = (∫ z : ℝ, deriv (ltBump δ) z * (b t x - b t (x - z))) +
              ∫ z : ℝ, ltBump δ z * deriv (b t) x := integral_add hKz_diff_int hKz_lin_int
        _ = (- ∫ z : ℝ, ltBump δ z * deriv (b t) (x - z)) +
              ∫ z : ℝ, ltBump δ z * deriv (b t) x := by
            rw [linearTransport_ibp_kernel hδ hLb (hb_lip t) x]
        _ = (∫ z : ℝ, ltBump δ z * deriv (b t) x) -
              ∫ z : ℝ, ltBump δ z * deriv (b t) (x - z) := by ring
        _ = ∫ z : ℝ, ltBump δ z * (deriv (b t) x - deriv (b t) (x - z)) := by
            rw [← integral_sub hKz_lin_int h3]
            congr 1; ext z; ring
    rw [hcomb, hsplit, integral_mul_const, hibp, mul_comm (∫ z, _) (g t x)]
  rw [hcomm_eq]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · let F1 (z : ℝ) : ℝ :=
      (L_b * |z| * |deriv (ltBump δ) z| + L_b * ltBump δ z) * |g t (x - z) - g t x|
    have hF1_int : Integrable F1 volume := by
      have h1 : Integrable (fun z : ℝ ↦ L_b * |z| * |deriv (ltBump δ) z| + L_b * ltBump δ z)
          volume := by
        have hcont : Continuous (fun z : ℝ ↦ |z| * |deriv (ltBump δ) z|) :=
          continuous_abs.mul ((contDiff_ltBump δ).continuous_deriv (by simp)).abs
        have hsupp : HasCompactSupport (fun z : ℝ ↦ |z| * |deriv (ltBump δ) z|) :=
          (hasCompactSupport_ltBump hδ).deriv.abs.mul_left
        exact ((hcont.integrable_of_hasCompactSupport hsupp).const_mul L_b).add
          ((integrable_ltBump hδ).const_mul L_b) |>.congr (Eventually.of_forall fun z ↦ by
            simp only [Pi.add_apply]; ring)
      have hm_left : Measurable (fun z : ℝ ↦
          L_b * |z| * |deriv (ltBump δ) z| + L_b * ltBump δ z) :=
        ((continuous_const.mul continuous_abs).mul
          ((contDiff_ltBump δ).continuous_deriv (by simp)).abs).measurable.add
          (continuous_const.mul (contDiff_ltBump δ).continuous).measurable
      have hm_right : Measurable (fun z : ℝ ↦ |g t (x - z) - g t x|) :=
        continuous_abs.measurable.comp
          ((hg_t.comp (measurable_const.sub measurable_id)).sub measurable_const)
      refine (h1.const_mul (2 * M)).mono' (hm_left.mul hm_right).aestronglyMeasurable
        (Eventually.of_forall fun z ↦ ?_)
      have hnn : 0 ≤ L_b * |z| * |deriv (ltBump δ) z| + L_b * ltBump δ z := by
        have := ltBump_nonneg hδ.le z; positivity
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn, abs_abs, mul_comm (2 * M)]
      refine mul_le_mul_of_nonneg_left ?_ hnn
      calc |g t (x - z) - g t x| ≤ |g t (x - z)| + |g t x| := abs_sub _ _
        _ ≤ M + M := add_le_add (hg_bd t _) (hg_bd t _)
        _ = 2 * M := by ring
    have hle1 : |∫ z : ℝ, Kz z * (g t (x - z) - g t x)| ≤ ∫ z : ℝ, F1 z := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans
        (integral_mono hKz_int1.norm hF1_int fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hKz_bd z) (abs_nonneg _)
    refine hle1.trans_eq ?_
    have hch : ∫ z : ℝ, F1 z = δ * ∫ u : ℝ, F1 (δ * u) := by
      have hm := Measure.integral_comp_mul_left F1 δ
      rw [abs_inv, abs_of_pos hδ, smul_eq_mul] at hm
      rw [hm, ← mul_assoc, mul_inv_cancel₀ hδ.ne', one_mul]
    rw [hch, ← integral_const_mul]
    have heq_u : (fun u : ℝ ↦ δ * F1 (δ * u)) =
        (Icc (-1 : ℝ) 1).indicator (fun u : ℝ ↦
          (L_b * (|deriv (normalizedRadialBump : ℝ → ℝ) u| * |u| + normalizedRadialBump u)) *
            |g t (x - δ * u) - g t x|) := by
      ext u
      by_cases hu : u ∈ Icc (-1 : ℝ) 1
      · rw [Set.indicator_of_mem hu]
        dsimp only [F1]
        have hsc1 := deriv_ltBump_scaling hδ u
        have hsc2 := ltBump_scaling hδ u
        calc δ * ((L_b * |δ * u| * |deriv (ltBump δ) (δ * u)| + L_b * ltBump δ (δ * u)) *
              |g t (x - δ * u) - g t x|)
            = (L_b * (δ * |deriv (ltBump δ) (δ * u)| * |δ * u|) +
                L_b * (δ * ltBump δ (δ * u))) * |g t (x - δ * u) - g t x| := by ring
          _ = (L_b * (|deriv (normalizedRadialBump : ℝ → ℝ) u| * |u| + normalizedRadialBump u)) *
                |g t (x - δ * u) - g t x| := by rw [hsc1, hsc2]; ring
      · rw [Set.indicator_of_notMem hu]
        have hge1 : 1 ≤ |u| := by
          rw [mem_Icc, not_and_or, not_le, not_le] at hu
          rcases hu with h1 | h2
          · exact le_trans (by linarith) (neg_le_abs u)
          · exact le_trans h2.le (le_abs_self u)
        have hgeδ : δ ≤ |δ * u| := by
          rw [abs_mul, abs_of_pos hδ]
          exact le_mul_of_one_le_right hδ.le hge1
        dsimp only [F1]
        rw [deriv_ltBump_eq_zero_of_le_abs hδ hgeδ, ltBump_eq_zero_of_le_abs hδ hgeδ]
        ring
    rw [heq_u, integral_indicator measurableSet_Icc]
  · rw [abs_mul]
    refine mul_le_mul (hg_bd t x) ?_ (abs_nonneg _) hM
    let F2 (z : ℝ) : ℝ := ltBump δ z * |deriv (b t) x - deriv (b t) (x - z)|
    have hF2_int : Integrable F2 volume := by
      refine ((integrable_ltBump hδ).const_mul (2 * L_b)).mono'
        (((contDiff_ltBump δ).continuous.measurable.mul
          (continuous_abs.measurable.comp (measurable_const.sub ((measurable_deriv (b t)).comp
            (measurable_const.sub measurable_id))))).aestronglyMeasurable)
        (Eventually.of_forall fun z ↦ ?_)
      have hnn := ltBump_nonneg hδ.le z
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn, abs_abs, mul_comm (2 * L_b)]
      refine mul_le_mul_of_nonneg_left ?_ hnn
      calc |deriv (b t) x - deriv (b t) (x - z)|
          ≤ |deriv (b t) x| + |deriv (b t) (x - z)| := abs_sub _ _
        _ ≤ L_b + L_b := add_le_add (hdb_bd x) (hdb_bd (x - z))
        _ = 2 * L_b := by ring
    have hF2_base :
        Integrable (fun z : ℝ ↦ ltBump δ z * (deriv (b t) x - deriv (b t) (x - z))) volume := by
      refine ((integrable_ltBump hδ).const_mul (2 * L_b)).mono'
        (((contDiff_ltBump δ).continuous.measurable.mul
          (measurable_const.sub ((measurable_deriv (b t)).comp
            (measurable_const.sub measurable_id)))).aestronglyMeasurable)
        (Eventually.of_forall fun z ↦ ?_)
      have hnn := ltBump_nonneg hδ.le z
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn, mul_comm (2 * L_b)]
      refine mul_le_mul_of_nonneg_left ?_ hnn
      calc |deriv (b t) x - deriv (b t) (x - z)|
          ≤ |deriv (b t) x| + |deriv (b t) (x - z)| := abs_sub _ _
        _ ≤ L_b + L_b := add_le_add (hdb_bd x) (hdb_bd (x - z))
        _ = 2 * L_b := by ring
    have hle2 : |∫ z : ℝ, ltBump δ z * (deriv (b t) x - deriv (b t) (x - z))| ≤ ∫ z : ℝ, F2 z := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans
        (integral_mono hF2_base.norm hF2_int fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ltBump_nonneg hδ.le z)]
    refine hle2.trans_eq ?_
    have hch : ∫ z : ℝ, F2 z = δ * ∫ u : ℝ, F2 (δ * u) := by
      have hm := Measure.integral_comp_mul_left F2 δ
      rw [abs_inv, abs_of_pos hδ, smul_eq_mul] at hm
      rw [hm, ← mul_assoc, mul_inv_cancel₀ hδ.ne', one_mul]
    rw [hch, ← integral_const_mul]
    have heq_u : (fun u : ℝ ↦ δ * F2 (δ * u)) =
        (Icc (-1 : ℝ) 1).indicator (fun u : ℝ ↦
          normalizedRadialBump u * |deriv (b t) x - deriv (b t) (x - δ * u)|) := by
      ext u
      by_cases hu : u ∈ Icc (-1 : ℝ) 1
      · rw [Set.indicator_of_mem hu]
        dsimp only [F2]
        rw [← mul_assoc, ltBump_scaling hδ u]
      · rw [Set.indicator_of_notMem hu]
        have hge1 : 1 ≤ |u| := by
          rw [mem_Icc, not_and_or, not_le, not_le] at hu
          rcases hu with h1 | h2
          · exact le_trans (by linarith) (neg_le_abs u)
          · exact le_trans h2.le (le_abs_self u)
        have hgeδ : δ ≤ |δ * u| := by
          rw [abs_mul, abs_of_pos hδ]
          exact le_mul_of_one_le_right hδ.le hge1
        dsimp only [F2]
        rw [ltBump_eq_zero_of_le_abs hδ hgeδ, zero_mul, mul_zero]
    rw [heq_u, integral_indicator measurableSet_Icc]

private lemma integral_Ioc_abs_diff_le {R₁ C : ℝ} (hR₁ : 0 < R₁)
    {f₁ f₂ : ℝ → ℝ} (hf₁_m : Measurable f₁) (hf₂_m : Measurable f₂)
    (hf₁_bd : ∀ x : ℝ, |f₁ x| ≤ C) (hf₂_bd : ∀ x : ℝ, |f₂ x| ≤ C) :
    ∫ x in Ioc (-R₁) R₁, |f₁ x - f₂ x| ≤ 2 * C * (2 * R₁) := by
  have hm : Measurable (fun x : ℝ ↦ |f₁ x - f₂ x|) :=
    continuous_abs.measurable.comp (hf₁_m.sub hf₂_m)
  have hle : ∫ x in Ioc (-R₁) R₁, |f₁ x - f₂ x| ≤ ∫ _ in Ioc (-R₁) R₁, 2 * C := by
    refine setIntegral_mono_on ?_ (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      measurableSet_Ioc fun x _ ↦ ?_
    · refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := 2 * C)).mono'
        hm.aestronglyMeasurable.restrict (ae_restrict_of_forall_mem measurableSet_Ioc fun x _ ↦ ?_)
      rw [Real.norm_eq_abs, abs_abs]
      calc |f₁ x - f₂ x| ≤ |f₁ x| + |f₂ x| := abs_sub _ _
        _ ≤ C + C := add_le_add (hf₁_bd x) (hf₂_bd x)
        _ = 2 * C := by ring
    · calc |f₁ x - f₂ x| ≤ |f₁ x| + |f₂ x| := abs_sub _ _
        _ ≤ C + C := add_le_add (hf₁_bd x) (hf₂_bd x)
        _ = 2 * C := by ring
  refine hle.trans_eq ?_
  rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc,
    ENNReal.toReal_ofReal (by linarith)]
  ring

private lemma integral_Icc_weight_diff_le {C Cw : ℝ} {w f₁ f₂ : ℝ → ℝ}
    (hw_cont : Continuous w) (hw_nn : ∀ u : ℝ, 0 ≤ w u)
    (hCw : ∀ u ∈ Icc (-1 : ℝ) 1, ‖w u‖ ≤ Cw)
    (hf₁_m : Measurable f₁) (hf₂_m : Measurable f₂)
    (hf₁_bd : ∀ u : ℝ, |f₁ u| ≤ C) (hf₂_bd : ∀ u : ℝ, |f₂ u| ≤ C) :
    ∫ u in Icc (-1 : ℝ) 1, w u * |f₁ u - f₂ u| ≤ max Cw 0 * (2 * C) * 2 := by
  have hm : Measurable (fun u : ℝ ↦ w u * |f₁ u - f₂ u|) :=
    hw_cont.measurable.mul (continuous_abs.measurable.comp (hf₁_m.sub hf₂_m))
  have hle : ∫ u in Icc (-1 : ℝ) 1, w u * |f₁ u - f₂ u| ≤
      ∫ _ in Icc (-1 : ℝ) 1, max Cw 0 * (2 * C) := by
    refine setIntegral_mono_on ?_ (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne))
      measurableSet_Icc fun u hu ↦ ?_
    · refine (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)
        (C := max Cw 0 * (2 * C))).mono' hm.aestronglyMeasurable.restrict
        (ae_restrict_of_forall_mem measurableSet_Icc fun u hu ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn u), abs_abs]
      refine mul_le_mul ((abs_of_nonneg (hw_nn u) ▸ (Real.norm_eq_abs (w u)).symm.trans_le
        (hCw u hu)).trans (le_max_left _ _)) ?_ (abs_nonneg _) (le_max_right _ _)
      calc |f₁ u - f₂ u| ≤ |f₁ u| + |f₂ u| := abs_sub _ _
        _ ≤ C + C := add_le_add (hf₁_bd u) (hf₂_bd u)
        _ = 2 * C := by ring
    · refine mul_le_mul ((abs_of_nonneg (hw_nn u) ▸ (Real.norm_eq_abs (w u)).symm.trans_le
        (hCw u hu)).trans (le_max_left _ _)) ?_ (abs_nonneg _) (le_max_right _ _)
      calc |f₁ u - f₂ u| ≤ |f₁ u| + |f₂ u| := abs_sub _ _
        _ ≤ C + C := add_le_add (hf₁_bd u) (hf₂_bd u)
        _ = 2 * C := by ring
  refine hle.trans_eq ?_
  rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
    ENNReal.toReal_ofReal (by norm_num)]
  ring

private lemma integrable_prod_Ioc_Icc {R₁ C_F : ℝ} {w : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (hw_cont : Continuous w) (hw_nn : ∀ u : ℝ, 0 ≤ w u)
    (hF_meas : Measurable (uncurry F)) (hF_bd : ∀ t y : ℝ, |F t y| ≤ C_F) (t δ : ℝ) :
    Integrable (uncurry fun x u : ℝ ↦ w u * |F t (x - δ * u) - F t x|)
      ((volume.restrict (Ioc (-R₁) R₁)).prod (volume.restrict (Icc (-1 : ℝ) 1))) := by
  let μx : Measure ℝ := volume.restrict (Ioc (-R₁) R₁)
  let μu : Measure ℝ := volume.restrict (Icc (-1 : ℝ) 1)
  have : IsFiniteMeasure μx := ⟨by simp [μx]⟩
  have : IsFiniteMeasure μu := ⟨by simp [μu]⟩
  obtain ⟨Cw, hCw⟩ :=
    (isCompact_Icc (a := (-1 : ℝ)) (b := (1 : ℝ))).exists_bound_of_continuousOn hw_cont.continuousOn
  have hm : Measurable (uncurry fun x u : ℝ ↦ w u * |F t (x - δ * u) - F t x|) :=
    (hw_cont.measurable.comp measurable_snd).mul
      (continuous_abs.measurable.comp
        ((hF_meas.comp (measurable_const.prodMk (measurable_fst.sub
          (measurable_const.mul measurable_snd)))).sub
          (hF_meas.comp (measurable_const.prodMk measurable_fst))))
  refine (integrable_const (max Cw 0 * (2 * C_F))).mono' hm.aestronglyMeasurable ?_
  have hsub_u : ∀ᵐ p : ℝ × ℝ ∂(μx.prod μu), p.2 ∈ Icc (-1 : ℝ) 1 :=
    (Measure.quasiMeasurePreserving_snd (μ := μx) (ν := μu)).ae (ae_restrict_mem measurableSet_Icc)
  filter_upwards [hsub_u] with p hp
  rw [uncurry_apply_pair, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn p.2), abs_abs]
  refine mul_le_mul ((abs_of_nonneg (hw_nn p.2) ▸ (Real.norm_eq_abs (w p.2)).symm.trans_le
    (hCw p.2 hp)).trans (le_max_left _ _)) ?_ (abs_nonneg _) (le_max_right _ _)
  calc |F t (p.1 - δ * p.2) - F t p.1| ≤ |F t (p.1 - δ * p.2)| + |F t p.1| := abs_sub _ _
    _ ≤ C_F + C_F := add_le_add (hF_bd t _) (hF_bd t _)
    _ = 2 * C_F := by ring

private lemma stronglyMeasurable_translate_term (R₁ δ : ℝ) {w : ℝ → ℝ} (hw_cont : Continuous w)
    {F : ℝ → ℝ → ℝ} (hF_meas : Measurable (uncurry F)) :
    StronglyMeasurable (uncurry fun t u : ℝ ↦
      w u * ∫ x in Ioc (-R₁) R₁, |F t (x - δ * u) - F t x|) := by
  have hm_prod : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ |F q.1.1 (q.2 - δ * q.1.2) - F q.1.1 q.2|) :=
    continuous_abs.measurable.comp
      ((hF_meas.comp (measurable_fst.fst.prodMk
        (measurable_snd.sub (measurable_const.mul measurable_fst.snd)))).sub
        (hF_meas.comp (measurable_fst.fst.prodMk measurable_snd)))
  exact (hw_cont.measurable.comp measurable_snd).stronglyMeasurable.mul
    hm_prod.stronglyMeasurable.integral_prod_right'

private lemma integrable_translate_term_t {T R₁ C_F : ℝ} (hR₁ : 0 < R₁)
    (δ : ℝ) {w : ℝ → ℝ} (hw_cont : Continuous w) (hw_nn : ∀ u : ℝ, 0 ≤ w u)
    {F : ℝ → ℝ → ℝ} (hF_meas : Measurable (uncurry F)) (hF_bd : ∀ t y : ℝ, |F t y| ≤ C_F) :
    Integrable (fun t ↦ ∫ u in Icc (-1 : ℝ) 1,
        w u * ∫ x in Ioc (-R₁) R₁, |F t (x - δ * u) - F t x|)
        (volume.restrict (Ioo (0 : ℝ) T)) := by
  obtain ⟨Cw, hCw⟩ :=
    (isCompact_Icc (a := (-1 : ℝ)) (b := (1 : ℝ))).exists_bound_of_continuousOn hw_cont.continuousOn
  let C_lim : ℝ := max Cw 0 * (2 * C_F * (2 * R₁))
  have hpt : ∀ t : ℝ, ∀ u ∈ Icc (-1 : ℝ) 1,
      0 ≤ w u * ∫ x in Ioc (-R₁) R₁, |F t (x - δ * u) - F t x| ∧
      w u * ∫ x in Ioc (-R₁) R₁, |F t (x - δ * u) - F t x| ≤ C_lim := by
    intro t u hu
    have hi_nn : 0 ≤ ∫ x in Ioc (-R₁) R₁, |F t (x - δ * u) - F t x| :=
      integral_nonneg fun _ ↦ abs_nonneg _
    have hi_le : ∫ x in Ioc (-R₁) R₁, |F t (x - δ * u) - F t x| ≤ 2 * C_F * (2 * R₁) :=
      integral_Ioc_abs_diff_le hR₁
        (hF_meas.comp (measurable_const.prodMk (measurable_id.sub measurable_const)))
        (hF_meas.comp (measurable_const.prodMk measurable_id))
        (fun x ↦ hF_bd t _) (fun x ↦ hF_bd t _)
    refine ⟨mul_nonneg (hw_nn u) hi_nn, ?_⟩
    exact mul_le_mul ((abs_of_nonneg (hw_nn u) ▸ (Real.norm_eq_abs (w u)).symm.trans_le
      (hCw u hu)).trans (le_max_left _ _)) hi_le hi_nn (le_max_right _ _)
  have hsm := stronglyMeasurable_translate_term R₁ δ hw_cont hF_meas
  let μt : Measure ℝ := volume.restrict (Ioo (0 : ℝ) T)
  have : IsFiniteMeasure μt := ⟨by simp [μt]⟩
  have hsm_int : AEStronglyMeasurable
      (fun t ↦ ∫ u in Icc (-1 : ℝ) 1, w u * ∫ x in Ioc (-R₁) R₁, |F t (x - δ * u) - F t x|)
      μt := by
    simpa only [uncurry_apply_pair] using
      (hsm.integral_prod_right' (ν := volume.restrict (Icc (-1 : ℝ) 1))).aestronglyMeasurable
  refine (integrable_const (C_lim * 2)).mono' hsm_int
    (Eventually.of_forall fun t ↦ ?_)
  have hnn : 0 ≤ ∫ u in Icc (-1 : ℝ) 1, w u * ∫ x in Ioc (-R₁) R₁, |F t (x - δ * u) - F t x| :=
    integral_nonneg fun u ↦ mul_nonneg (hw_nn u) (integral_nonneg fun _ ↦ abs_nonneg _)
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  have hint_u : Integrable (fun u ↦ w u * ∫ x in Ioc (-R₁) R₁, |F t (x - δ * u) - F t x|)
      (volume.restrict (Icc (-1 : ℝ) 1)) := by
    refine (integrable_const C_lim).mono'
      ((hsm.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable.restrict)
      (ae_restrict_of_forall_mem measurableSet_Icc fun u hu ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hpt t u hu).1]
    exact (hpt t u hu).2
  have hle : ∫ u in Icc (-1 : ℝ) 1, w u * ∫ x in Ioc (-R₁) R₁, |F t (x - δ * u) - F t x| ≤
      ∫ _ in Icc (-1 : ℝ) 1, C_lim :=
    setIntegral_mono_on hint_u (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne))
      measurableSet_Icc fun u hu ↦ (hpt t u hu).2
  refine hle.trans_eq ?_
  rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
    ENNReal.toReal_ofReal (by norm_num)]
  ring

private lemma l1_translate_avg_tendsto {T R₁ C_F : ℝ} (_hT : 0 < T) (hR₁ : 0 < R₁)
    {F : ℝ → ℝ → ℝ} (hF_meas : Measurable (uncurry F)) (hF_bd : ∀ t y : ℝ, |F t y| ≤ C_F)
    {w : ℝ → ℝ} (hw_cont : Continuous w) (hw_nn : ∀ u : ℝ, 0 ≤ w u) :
    Tendsto (fun k : ℕ ↦
        ∫ t in Ioo (0 : ℝ) T, ∫ u in Icc (-1 : ℝ) 1,
          w u * ∫ x in Ioc (-R₁) R₁, |F t (x - (1 / ((k : ℝ) + 1)) * u) - F t x|)
      atTop (𝓝 0) := by
  let δseq (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  have hδ_pos : ∀ k : ℕ, 0 < δseq k := fun k ↦ by dsimp [δseq]; positivity
  have hδ_le1 : ∀ k : ℕ, δseq k ≤ 1 := fun k ↦ by
    dsimp [δseq]
    exact div_le_one_of_le₀ (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]) (by positivity)
  have hδ_lim : Tendsto δseq atTop (𝓝 0) := by
    simpa [δseq, one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun n : ℕ ↦ (1 : ℝ) / (↑n + 1)) atTop (𝓝 0))
  obtain ⟨Cw, hCw⟩ :=
    (isCompact_Icc (a := (-1 : ℝ)) (b := (1 : ℝ))).exists_bound_of_continuousOn hw_cont.continuousOn
  let C_lim : ℝ := max Cw 0 * (2 * C_F * (2 * R₁))
  let Term (k : ℕ) (t u : ℝ) : ℝ :=
    w u * ∫ x in Ioc (-R₁) R₁, |F t (x - δseq k * u) - F t x|
  have hpt_bd : ∀ k : ℕ, ∀ t : ℝ, ∀ u ∈ Icc (-1 : ℝ) 1,
      0 ≤ Term k t u ∧ Term k t u ≤ C_lim := fun k t u hu ↦ by
    have hi_nn : 0 ≤ ∫ x in Ioc (-R₁) R₁, |F t (x - δseq k * u) - F t x| :=
      integral_nonneg fun _ ↦ abs_nonneg _
    have hi_le : ∫ x in Ioc (-R₁) R₁, |F t (x - δseq k * u) - F t x| ≤ 2 * C_F * (2 * R₁) :=
      integral_Ioc_abs_diff_le hR₁
        (hF_meas.comp (measurable_const.prodMk (measurable_id.sub measurable_const)))
        (hF_meas.comp (measurable_const.prodMk measurable_id))
        (fun _ ↦ hF_bd t _) (fun _ ↦ hF_bd t _)
    refine ⟨mul_nonneg (hw_nn u) hi_nn, ?_⟩
    exact mul_le_mul ((abs_of_nonneg (hw_nn u) ▸ (Real.norm_eq_abs (w u)).symm.trans_le
      (hCw u hu)).trans (le_max_left _ _)) hi_le hi_nn (le_max_right _ _)
  let μu : Measure ℝ := volume.restrict (Icc (-1 : ℝ) 1)
  let μt : Measure ℝ := volume.restrict (Ioo (0 : ℝ) T)
  have : IsFiniteMeasure μu := ⟨by simp [μu]⟩
  have : IsFiniteMeasure μt := ⟨by simp [μt]⟩
  have hpt_t : ∀ t ∈ Ioo (0 : ℝ) T,
      Tendsto (fun k : ℕ ↦ ∫ u in Icc (-1 : ℝ) 1, Term k t u) atTop (𝓝 0) := by
    intro t _
    have htend_u : ∀ u ∈ Icc (-1 : ℝ) 1, Tendsto (fun k : ℕ ↦ Term k t u) atTop (𝓝 0) := by
      intro u hu
      let Ft : ℝ → ℝ := (Ioc (-(R₁ + 1)) (R₁ + 1)).indicator (F t)
      have hFt_int : Integrable Ft volume := by
        refine (integrableOn_const (s := Ioc (-(R₁ + 1)) (R₁ + 1))
          (hs := measure_Ioc_lt_top.ne) (C := C_F)).integrable_indicator
          measurableSet_Ioc |>.mono'
          ((hF_meas.comp (measurable_const.prodMk measurable_id)).indicator
            measurableSet_Ioc).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
        rw [Real.norm_eq_abs]
        dsimp [Ft]
        by_cases hx : x ∈ Ioc (-(R₁ + 1)) (R₁ + 1)
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
          exact hF_bd t x
        · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, abs_zero]
      have htrans := hFt_int.tendsto_integral_norm_translate_sub
        (c := fun k : ℕ ↦ δseq k * u) (b := (0 : ℝ)) (l := atTop)
        (by simpa [zero_mul] using hδ_lim.mul_const u)
      have hdom_k : ∀ k : ℕ,
          0 ≤ Term k t u ∧ Term k t u ≤ w u * ∫ x : ℝ, ‖Ft (x - δseq k * u) - Ft (x - 0)‖ := by
        intro k
        refine ⟨(hpt_bd k t u hu).1, mul_le_mul_of_nonneg_left ?_ (hw_nn u)⟩
        have hshift_bd : |δseq k * u| ≤ 1 := by
          rw [abs_mul, abs_of_pos (hδ_pos k)]
          calc δseq k * |u| ≤ 1 * 1 :=
                mul_le_mul (hδ_le1 k) (abs_le.mpr hu) (abs_nonneg _) zero_le_one
            _ = 1 := one_mul 1
        have heq_set : ∫ x in Ioc (-R₁) R₁, |F t (x - δseq k * u) - F t x| =
            ∫ x in Ioc (-R₁) R₁, ‖Ft (x - δseq k * u) - Ft (x - 0)‖ := by
          refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
          have hx1 : x - 0 ∈ Ioc (-(R₁ + 1)) (R₁ + 1) := by
            rw [sub_zero]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
          have hx2 : x - δseq k * u ∈ Ioc (-(R₁ + 1)) (R₁ + 1) :=
            ⟨by linarith [hx.1, (abs_le.mp hshift_bd).2],
             by linarith [hx.2, (abs_le.mp hshift_bd).1]⟩
          rw [Real.norm_eq_abs]
          dsimp [Ft]
          rw [Set.indicator_of_mem hx2, Set.indicator_of_mem hx1, sub_zero]
        rw [heq_set]
        exact setIntegral_le_integral
          ((hFt_int.comp_sub_right _).sub (hFt_int.comp_sub_right _)).norm
          (Eventually.of_forall fun _ ↦ norm_nonneg _)
      refine squeeze_zero (fun k ↦ (hdom_k k).1) (fun k ↦ (hdom_k k).2) ?_
      simpa [mul_zero] using htrans.const_mul (w u)
    have hsm := fun k ↦ stronglyMeasurable_translate_term R₁ (δseq k) hw_cont hF_meas
    simpa using tendsto_integral_of_dominated_convergence (fun _ ↦ C_lim)
      (fun k ↦
        ((hsm k).comp_measurable
          (measurable_const.prodMk measurable_id)).aestronglyMeasurable.restrict)
      (integrable_const C_lim)
      (fun k ↦ ae_restrict_of_forall_mem measurableSet_Icc fun u hu ↦ by
        dsimp only [Function.comp_def, uncurry_apply_pair, id_eq]
        rw [Real.norm_eq_abs, abs_of_nonneg (hpt_bd k t u hu).1]
        exact (hpt_bd k t u hu).2)
      (ae_restrict_of_forall_mem measurableSet_Icc htend_u)
  have hbound_t : ∀ k : ℕ, ∀ᵐ t ∂μt, ‖∫ u in Icc (-1 : ℝ) 1, Term k t u‖ ≤ C_lim * 2 := by
    intro k
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun t _ ↦ ?_
    have hnn : 0 ≤ ∫ u in Icc (-1 : ℝ) 1, Term k t u :=
      integral_nonneg fun u ↦ mul_nonneg (hw_nn u) (integral_nonneg fun _ ↦ abs_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    have hint_u : Integrable (Term k t) μu := by
      refine (integrable_const C_lim).mono'
        (((stronglyMeasurable_translate_term R₁ (δseq k) hw_cont hF_meas).comp_measurable
          (measurable_const.prodMk measurable_id)).aestronglyMeasurable.restrict)
        (ae_restrict_of_forall_mem measurableSet_Icc fun u hu ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hpt_bd k t u hu).1]
      exact (hpt_bd k t u hu).2
    have hle : ∫ u in Icc (-1 : ℝ) 1, Term k t u ≤ ∫ _ in Icc (-1 : ℝ) 1, C_lim :=
      setIntegral_mono_on hint_u (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne))
        measurableSet_Icc fun u hu ↦ (hpt_bd k t u hu).2
    refine hle.trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (by norm_num)]
    ring
  have hdom_t : Tendsto (fun k : ℕ ↦ ∫ t in Ioo (0 : ℝ) T, ∫ u in Icc (-1 : ℝ) 1, Term k t u)
      atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence (fun _ ↦ C_lim * 2)
      (fun k ↦ (integrable_translate_term_t (T := T) hR₁ (δseq k) hw_cont hw_nn
        hF_meas hF_bd).aestronglyMeasurable)
      (integrable_const (C_lim * 2)) hbound_t
      (ae_restrict_of_forall_mem measurableSet_Ioo hpt_t)
  simpa only [Term, δseq, one_div] using hdom_t

/-- `L¹((0, T) × (-R₁, R₁))` convergence to `0` of the Friedrichs commutator
`ltCommutator (1 / (k + 1)) b g`. -/
theorem linearTransport_commutator_l1_tendsto {T R₁ M L_b : ℝ} (hT : 0 < T) (hR₁ : 0 < R₁)
    (hM : 0 ≤ M) (hLb : 0 ≤ L_b)
    {b g : ℝ → ℝ → ℝ} (hb_cont : Continuous (uncurry b))
    (hb_lip : ∀ t x₁ x₂ : ℝ, |b t x₁ - b t x₂| ≤ L_b * |x₁ - x₂|)
    (hg_meas : Measurable (uncurry g)) (hg_bd : ∀ t y : ℝ, |g t y| ≤ M) :
    Tendsto (fun k : ℕ ↦
        ∫ t in Ioo (0 : ℝ) T, ∫ x in Ioc (-R₁) R₁,
          |ltCommutator (1 / ((k : ℝ) + 1)) b g t x|)
      atTop (𝓝 0) := by
  let δseq (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  have hδ_pos : ∀ k : ℕ, 0 < δseq k := fun k ↦ by dsimp [δseq]; positivity
  let W (u : ℝ) : ℝ :=
    L_b * (|deriv (normalizedRadialBump : ℝ → ℝ) u| * |u| + normalizedRadialBump u)
  let B (u : ℝ) : ℝ := normalizedRadialBump u
  let MB (u : ℝ) : ℝ := M * B u
  have hW_nn : ∀ u : ℝ, 0 ≤ W u := fun u ↦
    mul_nonneg hLb (add_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (normalizedRadialBump_nonneg u))
  have hB_nn : ∀ u : ℝ, 0 ≤ B u := normalizedRadialBump_nonneg
  have hMB_nn : ∀ u : ℝ, 0 ≤ MB u := fun u ↦ mul_nonneg hM (hB_nn u)
  have hW_cont : Continuous W :=
    continuous_const.mul
      (((contDiff_normalizedRadialBump (n := 1)).continuous_deriv le_rfl |>.abs.mul
        continuous_abs).add (contDiff_normalizedRadialBump (n := 0)).continuous)
  have hB_cont : Continuous B := (contDiff_normalizedRadialBump (n := 0)).continuous
  have hMB_cont : Continuous MB := continuous_const.mul hB_cont
  let db : ℝ → ℝ → ℝ := fun t x ↦ deriv (b t) x
  have hdb_sm : StronglyMeasurable (uncurry db) := stronglyMeasurable_deriv_with_param hb_cont
  have hdb_bd : ∀ t y : ℝ, |db t y| ≤ L_b := fun t y ↦ by
    have h_lw : LipschitzWith ⟨L_b, hLb⟩ (b t) := LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ by
      rw [Real.dist_eq, Real.dist_eq]; exact hb_lip t x₁ x₂
    have hn := norm_deriv_le_of_lipschitz h_lw (x₀ := y)
    rw [Real.norm_eq_abs] at hn
    exact hn
  let Term1 (k : ℕ) (t u : ℝ) : ℝ :=
    W u * ∫ x in Ioc (-R₁) R₁, |g t (x - δseq k * u) - g t x|
  let Term2 (k : ℕ) (t u : ℝ) : ℝ :=
    MB u * ∫ x in Ioc (-R₁) R₁, |db t (x - δseq k * u) - db t x|
  have hpt_bd : ∀ k : ℕ, ∀ t ∈ Ioo (0 : ℝ) T, ∀ x ∈ Ioc (-R₁) R₁,
      |ltCommutator (δseq k) b g t x| ≤
        (∫ u in Icc (-1 : ℝ) 1, W u * |g t (x - δseq k * u) - g t x|) +
        M * ∫ u in Icc (-1 : ℝ) 1, B u * |db t (x - δseq k * u) - db t x| := by
    intro k t _ x _
    have h := abs_ltCommutator_le (hδ_pos k) hM hLb hb_lip
      (fun τ ↦ hb_cont.comp (continuous_const.prodMk continuous_id)) hg_meas hg_bd t x
    refine h.trans_eq ?_
    congr 2
    refine setIntegral_congr_fun measurableSet_Icc fun u _ ↦ ?_
    rw [abs_sub_comm]
  let μx : Measure ℝ := volume.restrict (Ioc (-R₁) R₁)
  let μu : Measure ℝ := volume.restrict (Icc (-1 : ℝ) 1)
  let μt : Measure ℝ := volume.restrict (Ioo (0 : ℝ) T)
  have : IsFiniteMeasure μx := ⟨by simp [μx]⟩
  have : IsFiniteMeasure μu := ⟨by simp [μu]⟩
  have : IsFiniteMeasure μt := ⟨by simp [μt]⟩
  have hcomm_sm : ∀ k : ℕ, StronglyMeasurable
      (uncurry fun t x : ℝ ↦ |ltCommutator (δseq k) b g t x|) := fun k ↦ by
    have heq : (fun p : ℝ × ℝ ↦ deriv (ltConv (δseq k) g p.1) p.2) =
        fun p : ℝ × ℝ ↦ ∫ y : ℝ, deriv (ltBump (δseq k)) (p.2 - y) * g p.1 y := by
      ext p; exact (hasDerivAt_ltConv (hδ_pos k) hM hg_meas hg_bd p.1 p.2).deriv
    have hderiv_sm : StronglyMeasurable (fun p : ℝ × ℝ ↦ deriv (ltConv (δseq k) g p.1) p.2) := by
      rw [heq]
      have hm : Measurable
          (fun q : (ℝ × ℝ) × ℝ ↦ deriv (ltBump (δseq k)) (q.1.2 - q.2) * g q.1.1 q.2) :=
        (((contDiff_ltBump (δseq k)).continuous_deriv (by simp)).measurable.comp
          (measurable_fst.snd.sub measurable_snd)).mul
          (hg_meas.comp (measurable_fst.fst.prodMk measurable_snd))
      exact hm.stronglyMeasurable.integral_prod_right'
    have hsm : StronglyMeasurable (uncurry fun t x : ℝ ↦ ltCommutator (δseq k) b g t x) := by
      have hu : uncurry (fun t x : ℝ ↦ ltCommutator (δseq k) b g t x) =
          fun p : ℝ × ℝ ↦ b p.1 p.2 * deriv (ltConv (δseq k) g p.1) p.2 +
            db p.1 p.2 * ltConv (δseq k) g p.1 p.2 - ltFluxConv (δseq k) b g p.1 p.2 := by
        ext p; exact ltCommutator_apply (δseq k) b g p.1 p.2
      rw [hu]
      exact ((hb_cont.stronglyMeasurable.mul hderiv_sm).add
        (hdb_sm.mul (stronglyMeasurable_ltConv (δseq k) hg_meas))).sub
        (stronglyMeasurable_ltFluxConv (δseq k) hb_cont hg_meas)
    exact continuous_abs.comp_stronglyMeasurable hsm
  have hslice_le : ∀ k : ℕ, ∀ t ∈ Ioo (0 : ℝ) T,
      ∫ x in Ioc (-R₁) R₁, |ltCommutator (δseq k) b g t x| ≤
        ∫ u in Icc (-1 : ℝ) 1, (Term1 k t u + Term2 k t u) := by
    intro k t ht
    obtain ⟨CW, hCW⟩ :=
      (isCompact_Icc (a := (-1 : ℝ)) (b := (1 : ℝ))).exists_bound_of_continuousOn
        hW_cont.continuousOn
    obtain ⟨CB, hCB⟩ :=
      (isCompact_Icc (a := (-1 : ℝ)) (b := (1 : ℝ))).exists_bound_of_continuousOn
        hB_cont.continuousOn
    have hcomm_x_int : Integrable (fun x ↦ |ltCommutator (δseq k) b g t x|) μx := by
      let C_pt : ℝ := max CW 0 * (2 * M) * 2 + M * (max CB 0 * (2 * L_b) * 2)
      refine (integrable_const C_pt).mono'
        ((hcomm_sm k).comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ ?_)
      rw [Real.norm_eq_abs, abs_abs]
      refine (hpt_bd k t ht x hx).trans ?_
      have hbd1 : ∫ u in Icc (-1 : ℝ) 1, W u * |g t (x - δseq k * u) - g t x| ≤
          max CW 0 * (2 * M) * 2 :=
        integral_Icc_weight_diff_le hW_cont hW_nn hCW
          (hg_meas.comp (measurable_const.prodMk (measurable_const.sub
            (measurable_const.mul measurable_id))))
          measurable_const (fun _ ↦ hg_bd t _) (fun _ ↦ hg_bd t _)
      have hbd2 : ∫ u in Icc (-1 : ℝ) 1, B u * |db t (x - δseq k * u) - db t x| ≤
          max CB 0 * (2 * L_b) * 2 :=
        integral_Icc_weight_diff_le hB_cont hB_nn hCB
          (hdb_sm.measurable.comp (measurable_const.prodMk (measurable_const.sub
            (measurable_const.mul measurable_id))))
          measurable_const (fun _ ↦ hdb_bd t _) (fun _ ↦ hdb_bd t _)
      dsimp [C_pt]
      gcongr
    have hint_g_prod : Integrable
        (uncurry fun x u : ℝ ↦ W u * |g t (x - δseq k * u) - g t x|) (μx.prod μu) :=
      integrable_prod_Ioc_Icc hW_cont hW_nn hg_meas hg_bd t (δseq k)
    have hint_b_prod : Integrable
        (uncurry fun x u : ℝ ↦ B u * |db t (x - δseq k * u) - db t x|) (μx.prod μu) :=
      integrable_prod_Ioc_Icc hB_cont hB_nn hdb_sm.measurable hdb_bd t (δseq k)
    have hint_g_L :
        Integrable (fun x : ℝ ↦ ∫ u in Icc (-1 : ℝ) 1, W u * |g t (x - δseq k * u) - g t x|) μx :=
      hint_g_prod.integral_prod_left
    have hint_b_L :
        Integrable (fun x : ℝ ↦ ∫ u in Icc (-1 : ℝ) 1, B u * |db t (x - δseq k * u) - db t x|) μx :=
      hint_b_prod.integral_prod_left
    have hsum_int : Integrable (fun x : ℝ ↦
        (∫ u in Icc (-1 : ℝ) 1, W u * |g t (x - δseq k * u) - g t x|) +
        M * ∫ u in Icc (-1 : ℝ) 1, B u * |db t (x - δseq k * u) - db t x|) μx :=
      hint_g_L.add (hint_b_L.const_mul M)
    have hmono := integral_mono_ae hcomm_x_int hsum_int
      (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ hpt_bd k t ht x hx)
    refine hmono.trans_eq ?_
    have hg_swap := integral_integral_swap hint_g_prod
    have hb_swap := integral_integral_swap hint_b_prod
    rw [integral_add hint_g_L (hint_b_L.const_mul M), integral_const_mul, hg_swap, hb_swap]
    have h1 : (∫ u : ℝ, ∫ x : ℝ, W u * |g t (x - δseq k * u) - g t x| ∂μx ∂μu) =
        ∫ u in Icc (-1 : ℝ) 1, Term1 k t u := by
      refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
      dsimp only [Term1]; rw [integral_const_mul]
    have h2 : M * (∫ u : ℝ, ∫ x : ℝ, B u * |db t (x - δseq k * u) - db t x| ∂μx ∂μu) =
        ∫ u in Icc (-1 : ℝ) 1, Term2 k t u := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
      dsimp only [Term2, MB]; rw [integral_const_mul]; ring
    have hT1_u : Integrable (Term1 k t) μu := by
      refine hint_g_prod.integral_prod_right.congr (Eventually.of_forall fun u ↦ ?_)
      dsimp only [uncurry_apply_pair, Term1]; rw [integral_const_mul]
    have hT2_u : Integrable (Term2 k t) μu := by
      refine (hint_b_prod.integral_prod_right.const_mul M).congr (Eventually.of_forall fun u ↦ ?_)
      dsimp only [uncurry_apply_pair, Term2, MB]; rw [integral_const_mul]; ring
    rw [h1, h2, ← integral_add hT1_u hT2_u]
  have htend1 : Tendsto (fun k : ℕ ↦ ∫ t in Ioo (0 : ℝ) T, ∫ u in Icc (-1 : ℝ) 1, Term1 k t u)
      atTop (𝓝 0) :=
    l1_translate_avg_tendsto hT hR₁ hg_meas hg_bd hW_cont hW_nn
  have htend2 : Tendsto (fun k : ℕ ↦ ∫ t in Ioo (0 : ℝ) T, ∫ u in Icc (-1 : ℝ) 1, Term2 k t u)
      atTop (𝓝 0) :=
    l1_translate_avg_tendsto hT hR₁ hdb_sm.measurable hdb_bd hMB_cont hMB_nn
  have houter_le : ∀ k : ℕ,
      ∫ t in Ioo (0 : ℝ) T, ∫ x in Ioc (-R₁) R₁, |ltCommutator (δseq k) b g t x| ≤
        (∫ t in Ioo (0 : ℝ) T, ∫ u in Icc (-1 : ℝ) 1, Term1 k t u) +
        (∫ t in Ioo (0 : ℝ) T, ∫ u in Icc (-1 : ℝ) 1, Term2 k t u) := by
    intro k
    have hint1 : Integrable (fun t ↦ ∫ u in Icc (-1 : ℝ) 1, Term1 k t u) μt :=
      integrable_translate_term_t (T := T) hR₁ (δseq k) hW_cont hW_nn hg_meas hg_bd
    have hint2 : Integrable (fun t ↦ ∫ u in Icc (-1 : ℝ) 1, Term2 k t u) μt :=
      integrable_translate_term_t (T := T) hR₁ (δseq k) hMB_cont hMB_nn hdb_sm.measurable hdb_bd
    have hTerm1_int_u : ∀ t : ℝ, Integrable (Term1 k t) μu := fun t ↦ by
      refine (integrable_prod_Ioc_Icc (R₁ := R₁) hW_cont hW_nn hg_meas hg_bd t
        (δseq k)).integral_prod_right.congr (Eventually.of_forall fun u ↦ ?_)
      dsimp only [uncurry_apply_pair, Term1]; rw [integral_const_mul]
    have hTerm2_int_u : ∀ t : ℝ, Integrable (Term2 k t) μu := fun t ↦ by
      refine ((integrable_prod_Ioc_Icc (R₁ := R₁) hB_cont hB_nn hdb_sm.measurable hdb_bd t
        (δseq k)).integral_prod_right.const_mul M).congr (Eventually.of_forall fun u ↦ ?_)
      dsimp only [uncurry_apply_pair, Term2, MB]; rw [integral_const_mul]; ring
    have hcomm_sm_int : AEStronglyMeasurable
        (fun t ↦ ∫ x in Ioc (-R₁) R₁, |ltCommutator (δseq k) b g t x|) μt := by
      simpa only [uncurry_apply_pair] using
        ((hcomm_sm k).integral_prod_right' (ν := μx)).aestronglyMeasurable
    have hleft_int :
        Integrable (fun t ↦ ∫ x in Ioc (-R₁) R₁, |ltCommutator (δseq k) b g t x|) μt := by
      refine (hint1.add hint2).mono' hcomm_sm_int
        (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _), Pi.add_apply]
      rw [← integral_add (hTerm1_int_u t) (hTerm2_int_u t)]
      exact hslice_le k t ht
    rw [← integral_add hint1 hint2]
    refine integral_mono_ae hleft_int (hint1.add hint2)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [← integral_add (hTerm1_int_u t) (hTerm2_int_u t)]
    exact hslice_le k t ht
  exact squeeze_zero
    (fun k ↦ integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
    houter_le (by simpa [add_zero] using htend1.add htend2)

/-- `L¹((0, T) × (-R₁, R₁))` convergence of `ltConv (1 / (k + 1)) g` to `g`. -/
theorem ltConv_l1_tendsto {T R₁ M : ℝ} (hT : 0 < T) (hR₁ : 0 < R₁) (hM : 0 ≤ M)
    {g : ℝ → ℝ → ℝ} (hg_meas : Measurable (uncurry g)) (hg_bd : ∀ t y : ℝ, |g t y| ≤ M) :
    Tendsto (fun k : ℕ ↦
        ∫ t in Ioo (0 : ℝ) T, ∫ x in Ioc (-R₁) R₁,
          |ltConv (1 / ((k : ℝ) + 1)) g t x - g t x|)
      atTop (𝓝 0) := by
  let δseq (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  have hδ_pos : ∀ k : ℕ, 0 < δseq k := fun k ↦ by dsimp [δseq]; positivity
  let μx : Measure ℝ := volume.restrict (Ioc (-R₁) R₁)
  let μu : Measure ℝ := volume.restrict (Icc (-1 : ℝ) 1)
  let μt : Measure ℝ := volume.restrict (Ioo (0 : ℝ) T)
  have : IsFiniteMeasure μx := ⟨by simp [μx]⟩
  have : IsFiniteMeasure μu := ⟨by simp [μu]⟩
  have : IsFiniteMeasure μt := ⟨by simp [μt]⟩
  have hpt : ∀ k : ℕ, ∀ t x : ℝ,
      |ltConv (δseq k) g t x - g t x| ≤
        ∫ u in Icc (-1 : ℝ) 1, normalizedRadialBump u * |g t (x - δseq k * u) - g t x| := by
    intro k t x
    have hg_t : Measurable (g t) := hg_meas.comp (measurable_const.prodMk measurable_id)
    have hint1 : Integrable (fun z : ℝ ↦ ltBump (δseq k) z * g t (x - z)) volume := by
      refine ((integrable_ltBump (hδ_pos k)).const_mul M).mono'
        (((contDiff_ltBump (δseq k)).continuous.measurable.mul
          (hg_t.comp (measurable_const.sub measurable_id))).aestronglyMeasurable)
        (Eventually.of_forall fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ltBump_nonneg (hδ_pos k).le z), mul_comm M]
      exact mul_le_mul_of_nonneg_left (hg_bd t (x - z)) (ltBump_nonneg (hδ_pos k).le z)
    have hint2 : Integrable (fun z : ℝ ↦ ltBump (δseq k) z * g t x) volume :=
      (integrable_ltBump (hδ_pos k)).mul_const (g t x)
    have hdiff : ltConv (δseq k) g t x - g t x =
        ∫ z : ℝ, ltBump (δseq k) z * (g t (x - z) - g t x) := by
      have hconv_eq : ltConv (δseq k) g t x = ∫ z : ℝ, ltBump (δseq k) z * g t (x - z) := by
        rw [← integral_sub_left_eq_self (fun z ↦ ltBump (δseq k) z * g t (x - z)) volume x,
          ltConv_apply]
        congr 1; ext y; rw [sub_sub_cancel]
      have hg_one : g t x = ∫ z : ℝ, ltBump (δseq k) z * g t x := by
        rw [integral_mul_const, integral_ltBump (hδ_pos k), one_mul]
      nth_rw 1 [hconv_eq, hg_one]
      rw [← integral_sub hint1 hint2]
      congr 1; ext z; ring
    have hF_int : Integrable (fun z : ℝ ↦ ltBump (δseq k) z * |g t (x - z) - g t x|) volume := by
      refine ((integrable_ltBump (hδ_pos k)).const_mul (2 * M)).mono'
        (((contDiff_ltBump (δseq k)).continuous.measurable.mul
          (continuous_abs.measurable.comp
            ((hg_t.comp (measurable_const.sub measurable_id)).sub
              measurable_const))).aestronglyMeasurable) (Eventually.of_forall fun z ↦ ?_)
      have hnn := ltBump_nonneg (hδ_pos k).le z
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn, abs_abs, mul_comm (2 * M)]
      refine mul_le_mul_of_nonneg_left ?_ hnn
      calc |g t (x - z) - g t x| ≤ |g t (x - z)| + |g t x| := abs_sub _ _
        _ ≤ M + M := add_le_add (hg_bd t _) (hg_bd t _)
        _ = 2 * M := by ring
    have hle : |ltConv (δseq k) g t x - g t x| ≤
        ∫ z : ℝ, ltBump (δseq k) z * |g t (x - z) - g t x| := by
      rw [hdiff, ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans (integral_mono (hint1.sub hint2 |>.congr
        (Eventually.of_forall fun z ↦ by simp only [Pi.sub_apply]; ring)).norm hF_int fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ltBump_nonneg (hδ_pos k).le z)]
    refine hle.trans_eq ?_
    let F (z : ℝ) : ℝ := ltBump (δseq k) z * |g t (x - z) - g t x|
    have hch : ∫ z : ℝ, F z = δseq k * ∫ u : ℝ, F (δseq k * u) := by
      have hm := Measure.integral_comp_mul_left F (δseq k)
      rw [abs_inv, abs_of_pos (hδ_pos k), smul_eq_mul] at hm
      rw [hm, ← mul_assoc, mul_inv_cancel₀ (hδ_pos k).ne', one_mul]
    rw [hch, ← integral_const_mul]
    have heq_u : (fun u : ℝ ↦ δseq k * F (δseq k * u)) =
        (Icc (-1 : ℝ) 1).indicator (fun u : ℝ ↦
          normalizedRadialBump u * |g t (x - δseq k * u) - g t x|) := by
      ext u
      by_cases hu : u ∈ Icc (-1 : ℝ) 1
      · rw [Set.indicator_of_mem hu]; dsimp only [F]; rw [← mul_assoc, ltBump_scaling (hδ_pos k) u]
      · rw [Set.indicator_of_notMem hu]
        have hge1 : 1 ≤ |u| := by
          rw [mem_Icc, not_and_or, not_le, not_le] at hu
          rcases hu with h1 | h2
          · exact le_trans (by linarith) (neg_le_abs u)
          · exact le_trans h2.le (le_abs_self u)
        have hgeδ : δseq k ≤ |δseq k * u| := by
          rw [abs_mul, abs_of_pos (hδ_pos k)]
          exact le_mul_of_one_le_right (hδ_pos k).le hge1
        dsimp only [F]
        rw [ltBump_eq_zero_of_le_abs (hδ_pos k) hgeδ, zero_mul, mul_zero]
    rw [heq_u, integral_indicator measurableSet_Icc]
  have houter_le : ∀ k : ℕ,
      ∫ t in Ioo (0 : ℝ) T, ∫ x in Ioc (-R₁) R₁, |ltConv (δseq k) g t x - g t x| ≤
        ∫ t in Ioo (0 : ℝ) T, ∫ u in Icc (-1 : ℝ) 1,
          normalizedRadialBump u * ∫ x in Ioc (-R₁) R₁, |g t (x - δseq k * u) - g t x| := by
    intro k
    have hm_diff : StronglyMeasurable
        (uncurry fun t x : ℝ ↦ |ltConv (δseq k) g t x - g t x|) :=
      continuous_abs.comp_stronglyMeasurable
        ((stronglyMeasurable_ltConv (δseq k) hg_meas).sub hg_meas.stronglyMeasurable)
    have hslice : ∀ t : ℝ,
        ∫ x in Ioc (-R₁) R₁, |ltConv (δseq k) g t x - g t x| ≤
          ∫ u in Icc (-1 : ℝ) 1,
            normalizedRadialBump u * ∫ x in Ioc (-R₁) R₁, |g t (x - δseq k * u) - g t x| := by
      intro t
      have hprod := integrable_prod_Ioc_Icc (R₁ := R₁)
        (contDiff_normalizedRadialBump (n := 0)).continuous
        normalizedRadialBump_nonneg hg_meas hg_bd t (δseq k)
      have hleft_int : Integrable (fun x ↦ |ltConv (δseq k) g t x - g t x|) μx := by
        refine (integrable_const (2 * M)).mono'
          ((hm_diff.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
          (Eventually.of_forall fun x ↦ ?_)
        rw [Real.norm_eq_abs, abs_abs]
        calc |ltConv (δseq k) g t x - g t x| ≤ |ltConv (δseq k) g t x| + |g t x| := abs_sub _ _
          _ ≤ M + M := add_le_add (abs_ltConv_le (hδ_pos k) hM hg_meas hg_bd t x) (hg_bd t x)
          _ = 2 * M := by ring
      have hprod_L : Integrable
          (fun x : ℝ ↦ ∫ u in Icc (-1 : ℝ) 1,
            normalizedRadialBump u * |g t (x - δseq k * u) - g t x|) μx :=
        hprod.integral_prod_left
      refine (integral_mono hleft_int hprod_L fun x ↦ hpt k t x).trans_eq ?_
      rw [integral_integral_swap hprod]
      refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
      dsimp only; rw [integral_const_mul]
    have hm_diff_int : AEStronglyMeasurable
        (fun t ↦ ∫ x in Ioc (-R₁) R₁, |ltConv (δseq k) g t x - g t x|) μt := by
      simpa only [uncurry_apply_pair] using
        (hm_diff.integral_prod_right' (ν := μx)).aestronglyMeasurable
    have hL_int : Integrable (fun t ↦ ∫ x in Ioc (-R₁) R₁, |ltConv (δseq k) g t x - g t x|) μt := by
      refine (integrable_const (2 * M * (2 * R₁))).mono' hm_diff_int
        (Eventually.of_forall fun t ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
      exact integral_Ioc_abs_diff_le hR₁
        ((stronglyMeasurable_ltConv (δseq k) hg_meas).measurable.comp
          (measurable_const.prodMk measurable_id))
        (hg_meas.comp (measurable_const.prodMk measurable_id))
        (abs_ltConv_le (hδ_pos k) hM hg_meas hg_bd t) (hg_bd t)
    have hR_int := integrable_translate_term_t (T := T) hR₁ (δseq k)
      (contDiff_normalizedRadialBump (n := 0)).continuous normalizedRadialBump_nonneg hg_meas hg_bd
    exact integral_mono hL_int hR_int hslice
  exact squeeze_zero
    (fun k ↦ integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
    houter_le
    (l1_translate_avg_tendsto hT hR₁ hg_meas hg_bd
      (contDiff_normalizedRadialBump (n := 0)).continuous normalizedRadialBump_nonneg)

end FriedrichsCommutator

end Papers.arxiv_2311_14528
