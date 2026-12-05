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

public import Papers.arxiv_2311_14528.LinearTransportCommutator

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval

/-!
# Friedrichs Commutator Uniqueness for Linear Transport (`arXiv:2311.14528`)

This module proves uniqueness of bounded distributional weak solutions to the homogeneous
Cauchy problem for linear transport $\partial_t \rho + \partial_x (b(t, x) \rho) = 0$
with $\rho(0, \cdot) = 0$ when $b$ is continuous, bounded, and uniformly spatially Lipschitz:

* `linearTransport_ae_eq_zero`: Friedrichs commutator estimate using spatial mollification
  (`ltConv`), smooth regularized entropy (`etaAlpha`), and the finite-speed cone cutoff
  (`coneCutoff`), yielding `ρ = 0` a.e. on `(0, T) × ℝ`.
* `linearTransport_ae_eq_zero_slices`: slicewise form `∀ᵐ t ∈ (0, T), ρ t =ᵐ 0`.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_14528

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

section LinearTransportTheorem

private lemma abs_ltFluxConv_le {δ M M_b : ℝ} (hδ : 0 < δ) (_hM : 0 ≤ M) (hMb : 0 ≤ M_b)
    {b g : ℝ → ℝ → ℝ} (hb_cont : Continuous (uncurry b)) (hb_bd : ∀ t x : ℝ, |b t x| ≤ M_b)
    (hg_meas : Measurable (uncurry g)) (hg_bd : ∀ t y : ℝ, |g t y| ≤ M) (t x : ℝ) :
    |ltFluxConv δ b g t x| ≤ M_b * M * ∫ z : ℝ, |deriv (ltBump δ) z| := by
  have hdj : Integrable (fun y ↦ deriv (ltBump δ) (x - y)) volume :=
    (((contDiff_ltBump δ).continuous_deriv (by simp)).comp
      (continuous_const.sub continuous_id)).integrable_of_hasCompactSupport
      ((hasCompactSupport_ltBump hδ).deriv.comp_homeomorph (Homeomorph.subLeft x))
  have hint : Integrable (fun y ↦ deriv (ltBump δ) (x - y) * b t y * g t y) volume := by
    refine (hdj.norm.const_mul (M_b * M)).mono'
      (((((contDiff_ltBump δ).continuous_deriv (by simp)).measurable.comp
        (measurable_const.sub measurable_id)).mul
        (hb_cont.measurable.comp (measurable_const.prodMk measurable_id))).mul
        (hg_meas.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
      (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_eq_abs]
    calc |deriv (ltBump δ) (x - y)| * |b t y| * |g t y|
        ≤ |deriv (ltBump δ) (x - y)| * M_b * M := by
          gcongr <;> [exact hb_bd t y; exact hg_bd t y]
      _ = M_b * M * |deriv (ltBump δ) (x - y)| := by ring
  rw [ltFluxConv_apply, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hle : ∫ y : ℝ, ‖deriv (ltBump δ) (x - y) * b t y * g t y‖ ≤
      ∫ y : ℝ, (M_b * M) * |deriv (ltBump δ) (x - y)| := by
    refine integral_mono hint.norm ((hdj.norm.const_mul (M_b * M)).congr
      (Eventually.of_forall fun y ↦ by simp [Real.norm_eq_abs])) fun y ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    calc |deriv (ltBump δ) (x - y)| * |b t y| * |g t y|
        ≤ |deriv (ltBump δ) (x - y)| * M_b * M := by
          gcongr <;> [exact hb_bd t y; exact hg_bd t y]
      _ = (M_b * M) * |deriv (ltBump δ) (x - y)| := by ring
  refine hle.trans_eq ?_
  rw [integral_const_mul,
    integral_sub_left_eq_self (fun z : ℝ ↦ |deriv (ltBump δ) z|) volume x]

private lemma abs_ltConv_sub_le {δ M : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M)
    {g : ℝ → ℝ → ℝ} (hg_meas : Measurable (uncurry g)) (hg_bd : ∀ t y : ℝ, |g t y| ≤ M)
    (t x₁ x₂ : ℝ) :
    |ltConv δ g t x₁ - ltConv δ g t x₂| ≤
      (M * ∫ z : ℝ, |deriv (ltBump δ) z|) * |x₁ - x₂| := by
  let K : ℝ := M * ∫ z : ℝ, |deriv (ltBump δ) z|
  have hK : 0 ≤ K := mul_nonneg hM (integral_nonneg fun _ ↦ abs_nonneg _)
  have hdiff : ∀ x : ℝ, DifferentiableAt ℝ (ltConv δ g t) x := fun x ↦
    (hasDerivAt_ltConv hδ hM hg_meas hg_bd t x).differentiableAt
  have hbound : ∀ x ∈ (univ : Set ℝ), ‖deriv (ltConv δ g t) x‖ ≤ K := fun x _ ↦ by
    rw [(hasDerivAt_ltConv hδ hM hg_meas hg_bd t x).deriv, Real.norm_eq_abs]
    have hdj : Integrable (fun y ↦ deriv (ltBump δ) (x - y)) volume :=
      (((contDiff_ltBump δ).continuous_deriv (by simp)).comp
        (continuous_const.sub continuous_id)).integrable_of_hasCompactSupport
        ((hasCompactSupport_ltBump hδ).deriv.comp_homeomorph (Homeomorph.subLeft x))
    have hint : Integrable (fun y ↦ deriv (ltBump δ) (x - y) * g t y) volume := by
      refine (hdj.norm.const_mul M).mono'
        ((((contDiff_ltBump δ).continuous_deriv (by simp)).measurable.comp
          (measurable_const.sub measurable_id)).mul
          (hg_meas.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
        (Eventually.of_forall fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm M]
      exact mul_le_mul_of_nonneg_left (hg_bd t y) (abs_nonneg _)
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hle : ∫ y : ℝ, ‖deriv (ltBump δ) (x - y) * g t y‖ ≤
        ∫ y : ℝ, M * |deriv (ltBump δ) (x - y)| := by
      refine integral_mono hint.norm ((hdj.norm.const_mul M).congr
        (Eventually.of_forall fun y ↦ by simp [Real.norm_eq_abs])) fun y ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, mul_comm M]
      exact mul_le_mul_of_nonneg_left (hg_bd t y) (abs_nonneg _)
    refine hle.trans_eq ?_
    rw [integral_const_mul,
      integral_sub_left_eq_self (fun z : ℝ ↦ |deriv (ltBump δ) z|) volume x]
  simpa only [Real.norm_eq_abs] using
    convex_univ.norm_image_sub_le_of_norm_deriv_le (fun x _ ↦ hdiff x) hbound
      (mem_univ x₂) (mem_univ x₁)

private lemma linearTransport_spatial_ibp {R₀ M_b L_b T δ M α : ℝ}
    (hR₀ : 0 < R₀) (hMb : 0 ≤ M_b) (hLb : 0 ≤ L_b) (hT : 0 < T) (hδ : 0 < δ)
    (hM : 0 ≤ M) (hα : 0 < α)
    {b g : ℝ → ℝ → ℝ} (hb_cont : Continuous (uncurry b)) (hb_bd : ∀ t x : ℝ, |b t x| ≤ M_b)
    (hb_lip : ∀ t x₁ x₂ : ℝ, |b t x₁ - b t x₂| ≤ L_b * |x₁ - x₂|)
    (hg_meas : Measurable (uncurry g)) (hg_bd : ∀ t y : ℝ, |g t y| ≤ M)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    let R₂ : ℝ := R₀ + M_b * T + 3
    let χ := coneCutoff R₀ M_b T
    let w := ltConv δ g
    ∫ x in Ioc (-R₂) R₂, χ t x * deriv (etaAlpha α) (w t x) * (b t x * deriv (w t) x) =
      -(∫ x in Ioc (-R₂) R₂, deriv (fun y ↦ χ t y) x * b t x * etaAlpha α (w t x)) -
       (∫ x in Ioc (-R₂) R₂, χ t x * deriv (b t) x * etaAlpha α (w t x)) := by
  intro R₂ χ w
  have hR₂_pos : 0 < R₂ := by dsimp [R₂]; positivity
  have hχ_diff : ContDiff ℝ ∞ (fun y : ℝ ↦ χ t y) :=
    (contDiff_coneCutoff R₀ M_b T).comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨Kχ, Mχ, hKχ, hMχ, hχ_lip, hχ_bd⟩ :=
    exists_lipschitzOnWith_of_contDiff (hχ_diff.of_le (by simp)) (-R₂) R₂
  have hb_lw : LipschitzWith ⟨L_b, hLb⟩ (b t) := LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ by
    rw [Real.dist_eq, Real.dist_eq]; exact hb_lip t x₁ x₂
  have hb_on_lip : ∀ x ∈ uIcc (-R₂) R₂, ∀ y ∈ uIcc (-R₂) R₂, |b t x - b t y| ≤ L_b * |x - y| :=
    fun x _ y _ ↦ hb_lip t x y
  have hb_on_bd : ∀ x ∈ uIcc (-R₂) R₂, |b t x| ≤ M_b := fun x _ ↦ hb_bd t x
  obtain ⟨Kχb, hKχb⟩ :=
    exists_lipschitzOnWith_mul hKχ hLb hMχ hMb hχ_lip hb_on_lip hχ_bd hb_on_bd
  let K_w : ℝ := M * ∫ z : ℝ, |deriv (ltBump δ) z|
  have hKw : 0 ≤ K_w := mul_nonneg hM (integral_nonneg fun _ ↦ abs_nonneg _)
  have hηw_lip : ∀ x ∈ uIcc (-R₂) R₂, ∀ y ∈ uIcc (-R₂) R₂,
      |etaAlpha α (w t x) - etaAlpha α (w t y)| ≤ K_w * |x - y| := fun x _ y _ ↦
    (abs_etaAlpha_sub_le hα _ _).trans (abs_ltConv_sub_le hδ hM hg_meas hg_bd t x y)
  have hηw_bd : ∀ x ∈ uIcc (-R₂) R₂, |etaAlpha α (w t x)| ≤ M := fun x _ ↦
    (abs_etaAlpha_le hα _).trans (abs_ltConv_le hδ hM hg_meas hg_bd t x)
  have hχb_lip : ∀ x ∈ uIcc (-R₂) R₂, ∀ y ∈ uIcc (-R₂) R₂,
      |χ t x * b t x - χ t y * b t y| ≤ (Kχb : ℝ) * |x - y| := fun x hx y hy ↦ by
    simpa only [← Real.dist_eq] using hKχb.dist_le_mul x hx y hy
  have hχb_bd : ∀ x ∈ uIcc (-R₂) R₂, |χ t x * b t x| ≤ 1 * M_b := fun x _ ↦ by
    rw [abs_mul]
    exact mul_le_mul (abs_le.mpr ⟨by linarith [(coneCutoff_bounds R₀ M_b T t x).1],
      (coneCutoff_bounds R₀ M_b T t x).2⟩) (hb_bd t x) (abs_nonneg _) zero_le_one
  obtain ⟨Kall, hKall⟩ := exists_lipschitzOnWith_mul Kχb.coe_nonneg hKw
    (mul_nonneg zero_le_one hMb) hM hχb_lip hηw_lip hχb_bd hηw_bd
  have hAC : AbsolutelyContinuousOnInterval (fun y ↦ χ t y * b t y * etaAlpha α (w t y))
      (-R₂) R₂ := hKall.absolutelyContinuousOnInterval
  have hFTC := hAC.integral_deriv_eq_sub
  have hge_R₂ : R₀ + M_b * T + 2 ≤ |R₂| := by
    dsimp [R₂]; rw [abs_of_pos (by positivity)]; linarith
  have hge_mR₂ : R₀ + M_b * T + 2 ≤ |-R₂| := by rwa [abs_neg]
  dsimp only [χ] at hFTC
  rw [coneCutoff_eq_zero hMb ht.1 hge_R₂, coneCutoff_eq_zero hMb ht.1 hge_mR₂] at hFTC
  simp only [zero_mul, sub_self] at hFTC
  have hdiff_ae : ∀ᵐ y : ℝ ∂volume,
      deriv (fun z ↦ χ t z * b t z * etaAlpha α (w t z)) y =
        deriv (fun z ↦ χ t z) y * b t y * etaAlpha α (w t y) +
        χ t y * deriv (b t) y * etaAlpha α (w t y) +
        χ t y * deriv (etaAlpha α) (w t y) * (b t y * deriv (w t) y) := by
    filter_upwards [hb_lw.ae_differentiableAt_real] with y hy_b
    have h1 : HasDerivAt (fun z ↦ χ t z) (deriv (fun z ↦ χ t z) y) y :=
      (hχ_diff.differentiable (by simp) y).hasDerivAt
    have h2 : HasDerivAt (b t) (deriv (b t) y) y := hy_b.hasDerivAt
    have hw_d : HasDerivAt (w t) (deriv (w t) y) y :=
      (hasDerivAt_ltConv hδ hM hg_meas hg_bd t y).differentiableAt.hasDerivAt
    have hη_d : HasDerivAt (etaAlpha α) (deriv (etaAlpha α) (w t y)) (w t y) :=
      ((contDiff_etaAlpha hα).differentiable (by simp) (w t y)).hasDerivAt
    have h3 : HasDerivAt (fun z ↦ etaAlpha α (w t z))
        (deriv (etaAlpha α) (w t y) * deriv (w t) y) y := hη_d.comp y hw_d
    have hmul : deriv (fun z ↦ χ t z * b t z * etaAlpha α (w t z)) y =
        (deriv (fun z ↦ χ t z) y * b t y + χ t y * deriv (b t) y) * etaAlpha α (w t y) +
          χ t y * b t y * (deriv (etaAlpha α) (w t y) * deriv (w t) y) :=
      ((h1.mul h2).mul h3).deriv
    rw [hmul]
    ring
  have hw_cont : Continuous (w t) :=
    continuous_iff_continuousAt.mpr fun y ↦
      (hasDerivAt_ltConv hδ hM hg_meas hg_bd t y).continuousAt
  have hηw_cont : Continuous (fun y ↦ etaAlpha α (w t y)) :=
    (contDiff_etaAlpha hα).continuous.comp hw_cont
  let T1 : ℝ → ℝ := fun y ↦ deriv (fun z ↦ χ t z) y * b t y * etaAlpha α (w t y)
  let T2 : ℝ → ℝ := fun y ↦ χ t y * deriv (b t) y * etaAlpha α (w t y)
  let T3 : ℝ → ℝ := fun y ↦ χ t y * deriv (etaAlpha α) (w t y) * (b t y * deriv (w t) y)
  have hT1_cont : Continuous T1 :=
    ((hχ_diff.continuous_deriv (by simp)).mul
      (hb_cont.comp (continuous_const.prodMk continuous_id))).mul hηw_cont
  have hT1_int : IntegrableOn T1 (Ioc (-R₂) R₂) volume := hT1_cont.integrableOn_Ioc
  have hT2_int : IntegrableOn T2 (Ioc (-R₂) R₂) volume := by
    have hm : AEStronglyMeasurable T2 volume :=
      (((hχ_diff.continuous.measurable.mul (measurable_deriv (b t))).mul
        hηw_cont.measurable)).aestronglyMeasurable
    refine (integrableOn_const (C := L_b * M) measure_Ioc_lt_top.ne).mono' hm.restrict
      (Eventually.of_forall fun y ↦ ?_)
    have hb_d_le : |deriv (b t) y| ≤ L_b := by
      have hn := norm_deriv_le_of_lipschitz hb_lw (x₀ := y)
      rwa [Real.norm_eq_abs] at hn
    dsimp only [T2]; rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have hχb_y : |χ t y| ≤ 1 := abs_le.mpr
      ⟨by linarith [(coneCutoff_bounds R₀ M_b T t y).1], (coneCutoff_bounds R₀ M_b T t y).2⟩
    calc |χ t y| * |deriv (b t) y| * |etaAlpha α (w t y)|
        ≤ 1 * L_b * M := by
          gcongr; exact (abs_etaAlpha_le hα _).trans (abs_ltConv_le hδ hM hg_meas hg_bd t y)
      _ = L_b * M := by ring
  have hT3_int : IntegrableOn T3 (Ioc (-R₂) R₂) volume := by
    have hm : AEStronglyMeasurable T3 volume :=
      (((hχ_diff.continuous.measurable.mul
        (((contDiff_etaAlpha hα).continuous_deriv (by simp)).measurable.comp
          hw_cont.measurable)).mul
        ((hb_cont.comp (continuous_const.prodMk continuous_id)).measurable.mul
          (measurable_deriv (w t))))).aestronglyMeasurable
    refine (integrableOn_const (C := M_b * K_w) measure_Ioc_lt_top.ne).mono' hm.restrict
      (Eventually.of_forall fun y ↦ ?_)
    have hw_d_le : |deriv (w t) y| ≤ K_w := by
      have hlip : LipschitzWith ⟨K_w, hKw⟩ (w t) := LipschitzWith.of_dist_le_mul fun a c ↦ by
        rw [Real.dist_eq, Real.dist_eq]; exact abs_ltConv_sub_le hδ hM hg_meas hg_bd t a c
      have hn := norm_deriv_le_of_lipschitz hlip (x₀ := y)
      rwa [Real.norm_eq_abs] at hn
    dsimp only [T3]; rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
    have hχ_y : |χ t y| ≤ 1 := abs_le.mpr
      ⟨by linarith [(coneCutoff_bounds R₀ M_b T t y).1], (coneCutoff_bounds R₀ M_b T t y).2⟩
    calc |χ t y| * |deriv (etaAlpha α) (w t y)| * (|b t y| * |deriv (w t) y|)
        ≤ 1 * 1 * (M_b * K_w) := by
          gcongr <;> [exact abs_deriv_etaAlpha_le_one hα _; exact hb_bd t y]
      _ = M_b * K_w := by ring
  have hcongr : ∫ y in Ioc (-R₂) R₂, deriv (fun z ↦ χ t z * b t z * etaAlpha α (w t z)) y =
      ∫ y in Ioc (-R₂) R₂, (T1 y + T2 y + T3 y) :=
    setIntegral_congr_ae measurableSet_Ioc (hdiff_ae.mono fun _ hy _ ↦ hy)
  rw [intervalIntegral.integral_of_le (by linarith)] at hFTC
  have h12_int : IntegrableOn (fun y ↦ T1 y + T2 y) (Ioc (-R₂) R₂) volume := hT1_int.add hT2_int
  have h123 : ∫ y in Ioc (-R₂) R₂, (T1 y + T2 y + T3 y) =
      (∫ y in Ioc (-R₂) R₂, T1 y) + (∫ y in Ioc (-R₂) R₂, T2 y) +
        (∫ y in Ioc (-R₂) R₂, T3 y) := by
    rw [integral_add h12_int hT3_int, integral_add hT1_int hT2_int]
  rw [hFTC, h123] at hcongr
  change 0 = (∫ x in Ioc (-R₂) R₂, T1 x) + (∫ x in Ioc (-R₂) R₂, T2 x) +
    (∫ x in Ioc (-R₂) R₂, T3 x) at hcongr
  linarith

private lemma linearTransport_cone_integral_zero {T : ℝ} (hT : 0 < T)
    {b : ℝ → ℝ → ℝ} (hb_cont : Continuous (uncurry b))
    {M_b L_b : ℝ} (hb_bd : ∀ t x : ℝ, |b t x| ≤ M_b) (hLb : 0 ≤ L_b)
    (hb_lip : ∀ t x₁ x₂ : ℝ, |b t x₁ - b t x₂| ≤ L_b * |x₁ - x₂|)
    {ρ : ℝ → ℝ → ℝ}
    (hρ_meas : AEStronglyMeasurable (uncurry ρ) (volume.restrict (Ici (0 : ℝ) ×ˢ univ)))
    {M_ρ : ℝ} (hρ_bd : ∀ᵐ p ∂(volume.restrict (Icc (0 : ℝ) T ×ˢ univ)), |ρ p.1 p.2| ≤ M_ρ)
    (hρ_weak : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Iio T ×ˢ univ →
      (∫ t in Ioi (0 : ℝ), ∫ x : ℝ, ρ t x *
        (deriv (fun s ↦ φ (s, x)) t + b t x * deriv (fun y ↦ φ (t, y)) x)) = 0)
    {R₀ : ℝ} (hR₀ : 0 < R₀) :
    ∫ t in Ioo (0 : ℝ) T, ∫ x in Ioc (-R₀) R₀, |ρ t x| = 0 := by
  have hMb : 0 ≤ M_b := (abs_nonneg _).trans (hb_bd 0 0)
  let M : ℝ := max M_ρ 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  let ρMk : ℝ × ℝ → ℝ := hρ_meas.mk (uncurry ρ)
  let ρClamped : ℝ × ℝ → ℝ := fun p ↦ max (-M) (min M (ρMk p))
  let ρFn : ℝ → ℝ → ℝ := fun t x ↦ ρClamped (t, x)
  have hρCl_meas : Measurable ρClamped :=
    measurable_const.max (measurable_const.min hρ_meas.stronglyMeasurable_mk.measurable)
  have hρFn_meas : Measurable (uncurry ρFn) := hρCl_meas
  have hρFn_bd : ∀ t x : ℝ, |ρFn t x| ≤ M := fun t x ↦ by
    dsimp [ρFn, ρClamped]; rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hsub_T : Icc (0 : ℝ) T ×ˢ (univ : Set ℝ) ⊆ Ici (0 : ℝ) ×ˢ univ :=
    prod_mono Icc_subset_Ici_self Subset.rfl
  have hvol_T : (volume : Measure (ℝ × ℝ)).restrict (Icc (0 : ℝ) T ×ˢ univ) =
      ((volume : Measure ℝ).restrict (Icc (0 : ℝ) T)).prod (volume : Measure ℝ) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  have hρ_eq_clamped : uncurry ρ =ᵐ[volume.restrict (Icc (0 : ℝ) T ×ˢ univ)] uncurry ρFn := by
    have hmk := ae_restrict_of_ae_restrict_of_subset hsub_T hρ_meas.ae_eq_mk
    filter_upwards [hmk, hρ_bd] with p heq hbd
    dsimp only [ρFn, ρClamped]
    have heq' : ρMk p = uncurry ρ p := heq.symm
    have hbd_le : uncurry ρ p ≤ M :=
      (le_abs_self (ρ p.1 p.2)).trans (hbd.trans (le_max_left M_ρ 0))
    have hbd_ge : -M ≤ uncurry ρ p := by
      dsimp [uncurry]; linarith [(abs_le.mp hbd).1, le_max_left M_ρ 0]
    rw [show uncurry (fun t x ↦ max (-M) (min M (ρMk (t, x)))) p =
        max (-M) (min M (ρMk p)) from rfl, heq', min_eq_right hbd_le, max_eq_right hbd_ge]
  have hρ_slice_Ioo : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo (0 : ℝ) T)),
      ρ t =ᵐ[volume] ρFn t :=
    ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self
      (Measure.ae_ae_of_ae_prod (hvol_T ▸ hρ_eq_clamped))
  let δseq (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  have hδ_pos : ∀ k : ℕ, 0 < δseq k := fun k ↦ by dsimp [δseq]; positivity
  let wMoll (k : ℕ) : ℝ → ℝ → ℝ := ltConv (δseq k) ρFn
  let fMoll (k : ℕ) : ℝ → ℝ → ℝ := ltFluxConv (δseq k) b ρFn
  let wBar (k : ℕ) (t x : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, (-fMoll k s x)
  have hw_sm : ∀ k : ℕ, StronglyMeasurable (uncurry (wMoll k)) := fun k ↦
    stronglyMeasurable_ltConv (δseq k) hρFn_meas
  have hf_sm : ∀ k : ℕ, StronglyMeasurable (uncurry (fMoll k)) := fun k ↦
    stronglyMeasurable_ltFluxConv (δseq k) hb_cont hρFn_meas
  have hw_bd : ∀ k : ℕ, ∀ t x : ℝ, |wMoll k t x| ≤ M := fun k t x ↦
    abs_ltConv_le (hδ_pos k) hM_nn hρFn_meas hρFn_bd t x
  have hf_bd : ∀ k : ℕ, ∃ C_f : ℝ, 0 ≤ C_f ∧ ∀ t x : ℝ, |fMoll k t x| ≤ C_f := fun k ↦
    ⟨M_b * M * ∫ z : ℝ, |deriv (ltBump (δseq k)) z|,
      mul_nonneg (mul_nonneg hMb hM_nn) (integral_nonneg fun _ ↦ abs_nonneg _),
      fun t x ↦ abs_ltFluxConv_le (hδ_pos k) hM_nn hMb hb_cont hb_bd hρFn_meas hρFn_bd t x⟩
  have hf_intOn : ∀ k : ℕ, ∀ x : ℝ,
      IntegrableOn (fun t ↦ -fMoll k t x) (Ioo 0 T) volume := fun k x ↦ by
    obtain ⟨C_f, _, hCf⟩ := hf_bd k
    have hm : Measurable (fun t ↦ -fMoll k t x) :=
      ((hf_sm k).measurable.comp (measurable_id.prodMk measurable_const)).neg
    have : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioo (0 : ℝ) T)) := ⟨by simp⟩
    exact (integrable_const C_f).mono' hm.aestronglyMeasurable.restrict
      (Eventually.of_forall fun t ↦ by rw [Real.norm_eq_abs, abs_neg]; exact hCf t x)
  have hw_intOn : ∀ k : ℕ, ∀ x : ℝ,
      IntegrableOn (fun t ↦ wMoll k t x) (Ioo 0 T) volume := fun k x ↦ by
    have hm : Measurable (fun t ↦ wMoll k t x) :=
      (hw_sm k).measurable.comp (measurable_id.prodMk measurable_const)
    have : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioo (0 : ℝ) T)) := ⟨by simp⟩
    exact (integrable_const M).mono' hm.aestronglyMeasurable.restrict
      (Eventually.of_forall fun t ↦ by rw [Real.norm_eq_abs]; exact hw_bd k t x)
  have hw_ae_wBar : ∀ k : ℕ, ∀ x : ℝ,
      (fun t ↦ wMoll k t x) =ᵐ[volume.restrict (Ioo (0 : ℝ) T)] (fun t ↦ wBar k t x) := by
    intro k x
    have hweak_test_Iio : ∀ ψ : ℝ → ℝ,
        ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Iio T →
        ∫ t in Ioo (0 : ℝ) T, (deriv ψ t * wMoll k t x + ψ t * (-fMoll k t x)) = 0 := by
      intro ψ hψ_diff hψ_supp hψ_sub
      let φ : ℝ × ℝ → ℝ := fun p ↦ ψ p.1 * ltBump (δseq k) (x - p.2)
      have hφ_diff : ContDiff ℝ ∞ φ :=
        (hψ_diff.comp contDiff_fst).mul
          ((contDiff_ltBump (δseq k)).comp (contDiff_const.sub contDiff_snd))
      have hψ_out : ∀ t : ℝ, t ∉ Iio T → ψ t = 0 ∧ deriv ψ t = 0 := fun t ht ↦
        ⟨image_eq_zero_of_notMem_tsupport fun hm ↦ ht (hψ_sub hm),
         Function.notMem_support.mp fun hm ↦ ht (hψ_sub (support_deriv_subset hm))⟩
      have hφ_supp : HasCompactSupport φ := by
        obtain ⟨A, hA⟩ := hψ_supp.isCompact.isBounded.subset_closedBall (0 : ℝ)
        refine HasCompactSupport.of_support_subset_isCompact
          ((isCompact_Icc (a := -(max A 0 + 1)) (b := max A 0 + 1)).prod
            (isCompact_Icc (a := x - δseq k) (b := x + δseq k)))
          fun ⟨t, y⟩ hne ↦ ?_
        by_contra hnot
        rw [mem_prod, not_and_or] at hnot
        rcases hnot with ht | hy
        · have hzero : ψ t = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ by
            have hcb := hA hm
            rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hcb
            exact ht ⟨by linarith [(abs_le.mp hcb).1, le_max_left A 0],
              by linarith [(abs_le.mp hcb).2, le_max_left A 0]⟩
          exact hne (by dsimp [φ]; rw [hzero, zero_mul])
        · have hge : δseq k ≤ |x - y| := by
            rw [mem_Icc, not_and_or, not_le, not_le] at hy
            rcases hy with h1 | h2
            · exact le_trans (by linarith) (le_abs_self _)
            · exact le_trans (by linarith) (neg_le_abs _)
          exact hne (by dsimp [φ]; rw [ltBump_eq_zero_of_le_abs (hδ_pos k) hge, mul_zero])
      have hφ_sub : tsupport φ ⊆ Iio T ×ˢ univ := by
        refine (closure_minimal (fun ⟨t, y⟩ hne ↦ ?_)
          ((isClosed_tsupport ψ).prod isClosed_univ)).trans (prod_mono hψ_sub Subset.rfl)
        by_contra hnot
        have hzero : ψ t = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hnot ⟨hm, mem_univ _⟩
        exact hne (by dsimp [φ]; rw [hzero, zero_mul])
      have hderiv_t : ∀ t y : ℝ,
          deriv (fun s ↦ φ (s, y)) t = deriv ψ t * ltBump (δseq k) (x - y) := fun t y ↦
        ((hψ_diff.differentiable (by simp) t).hasDerivAt.mul_const
          (ltBump (δseq k) (x - y))).deriv
      have hderiv_y : ∀ t y : ℝ,
          deriv (fun z ↦ φ (t, z)) y = -(ψ t * deriv (ltBump (δseq k)) (x - y)) := fun t y ↦ by
        have hsub : HasDerivAt (fun z : ℝ ↦ x - z) (-1) y := (hasDerivAt_id y).const_sub x
        have hcomp : HasDerivAt (fun z : ℝ ↦ ltBump (δseq k) (x - z))
            (deriv (ltBump (δseq k)) (x - y) * (-1)) y :=
          ((contDiff_ltBump (δseq k)).differentiable (by simp) (x - y)).hasDerivAt.comp y hsub
        rw [(hcomp.const_mul (ψ t)).deriv]; ring
      have hweak := hρ_weak φ hφ_diff hφ_supp hφ_sub
      have hind_eq : (Ioi (0 : ℝ)).indicator (fun t : ℝ ↦ ∫ y : ℝ, ρ t y *
            (deriv (fun s ↦ φ (s, y)) t + b t y * deriv (fun z ↦ φ (t, z)) y)) =
          (Ioo (0 : ℝ) T).indicator (fun t : ℝ ↦ ∫ y : ℝ, ρ t y *
            (deriv (fun s ↦ φ (s, y)) t + b t y * deriv (fun z ↦ φ (t, z)) y)) := by
        ext t
        by_cases ht : t ∈ Ioo (0 : ℝ) T
        · rw [Set.indicator_of_mem (Ioo_subset_Ioi_self ht), Set.indicator_of_mem ht]
        · by_cases ht0 : t ∈ Ioi (0 : ℝ)
          · obtain ⟨hψ0, hψ'0⟩ := hψ_out t fun hm ↦ ht ⟨ht0, hm⟩
            have h0 : (∫ y : ℝ, ρ t y *
                (deriv (fun s ↦ φ (s, y)) t + b t y * deriv (fun z ↦ φ (t, z)) y)) = 0 := by
              refine integral_eq_zero_of_ae (Eventually.of_forall fun y ↦ ?_)
              simp [hderiv_t, hderiv_y, hψ0, hψ'0]
            rw [Set.indicator_of_mem ht0, Set.indicator_of_notMem ht, h0]
          · rw [Set.indicator_of_notMem ht0,
              Set.indicator_of_notMem (fun (hm : t ∈ Ioo (0 : ℝ) T) ↦ ht0 hm.1)]
      rw [← integral_indicator measurableSet_Ioi, hind_eq, integral_indicator measurableSet_Ioo]
        at hweak
      have hcongr : ∫ t in Ioo (0 : ℝ) T, ∫ y : ℝ, ρ t y *
            (deriv (fun s ↦ φ (s, y)) t + b t y * deriv (fun z ↦ φ (t, z)) y) =
          ∫ t in Ioo (0 : ℝ) T, (deriv ψ t * wMoll k t x + ψ t * (-fMoll k t x)) := by
        refine setIntegral_congr_ae measurableSet_Ioo ?_
        filter_upwards [ae_imp_of_ae_restrict hρ_slice_Ioo] with t ht_fn ht
        have hj_int : Integrable (fun y ↦ ltBump (δseq k) (x - y)) volume := by
          simpa [sub_eq_add_neg] using (integrable_ltBump (hδ_pos k)).comp_sub_left x
        have hdj_int : Integrable (fun y ↦ deriv (ltBump (δseq k)) (x - y)) volume :=
          (((contDiff_ltBump (δseq k)).continuous_deriv (by simp)).comp
            (continuous_const.sub continuous_id)).integrable_of_hasCompactSupport
            ((hasCompactSupport_ltBump (hδ_pos k)).deriv.comp_homeomorph (Homeomorph.subLeft x))
        have hA_int : Integrable (fun y : ℝ ↦ deriv ψ t * (ltBump (δseq k) (x - y) * ρFn t y))
            volume := by
          refine ((hj_int.const_mul M).mono'
            (((contDiff_ltBump (δseq k)).continuous.measurable.comp
              (measurable_const.sub measurable_id)).mul
              (hρFn_meas.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
            (Eventually.of_forall fun y ↦ ?_)).const_mul (deriv ψ t)
          dsimp only [Function.comp_apply, Pi.mul_apply, id_eq, uncurry_apply_pair]
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ltBump_nonneg (hδ_pos k).le _), mul_comm M]
          exact mul_le_mul_of_nonneg_left (hρFn_bd t y) (ltBump_nonneg (hδ_pos k).le _)
        have hB_int : Integrable
            (fun y : ℝ ↦ ψ t * (deriv (ltBump (δseq k)) (x - y) * b t y * ρFn t y)) volume := by
          refine ((hdj_int.norm.const_mul (M_b * M)).mono'
            (((((contDiff_ltBump (δseq k)).continuous_deriv (by simp)).measurable.comp
              (measurable_const.sub measurable_id)).mul
              (hb_cont.measurable.comp (measurable_const.prodMk measurable_id))).mul
              (hρFn_meas.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
            (Eventually.of_forall fun y ↦ ?_)).const_mul (ψ t)
          dsimp only [Function.comp_apply, Pi.mul_apply, id_eq, uncurry_apply_pair]
          rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_eq_abs]
          calc |deriv (ltBump (δseq k)) (x - y)| * |b t y| * |ρFn t y|
              ≤ |deriv (ltBump (δseq k)) (x - y)| * M_b * M := by
                gcongr <;> [exact hb_bd t y; exact hρFn_bd t y]
            _ = M_b * M * |deriv (ltBump (δseq k)) (x - y)| := by ring
        have hinner_eq : (∫ y : ℝ, ρ t y *
              (deriv (fun s ↦ φ (s, y)) t + b t y * deriv (fun z ↦ φ (t, z)) y)) =
            ∫ y : ℝ, (deriv ψ t * (ltBump (δseq k) (x - y) * ρFn t y) -
              ψ t * (deriv (ltBump (δseq k)) (x - y) * b t y * ρFn t y)) := by
          refine integral_congr_ae ?_
          filter_upwards [ht_fn ht] with y hy
          rw [hy, hderiv_t, hderiv_y]; ring
        rw [hinner_eq, integral_sub hA_int hB_int, integral_const_mul, integral_const_mul]
        dsimp only [wMoll, fMoll]; rw [ltConv_apply, ltFluxConv_apply]; ring
      rwa [hcongr] at hweak
    have hw_weak : TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) T, isOpen_Ioo⟩
        (fun t ↦ wMoll k t x) (fun t ↦ -fMoll k t x) 1 := by
      rw [TauCeti.hasWeakLineDerivOn_iff (hw_intOn k x).locallyIntegrableOn
        (hf_intOn k x).locallyIntegrableOn]
      intro ψ hψ_diff hψ_supp hψ_sub
      have heq := hweak_test_Iio ψ hψ_diff hψ_supp (hψ_sub.trans Ioo_subset_Iio_self)
      have hψ_out : ∀ t : ℝ, t ∉ Ioo (0 : ℝ) T → ψ t = 0 ∧ deriv ψ t = 0 := fun t ht ↦
        ⟨image_eq_zero_of_notMem_tsupport fun hm ↦ ht (hψ_sub hm),
         Function.notMem_support.mp fun hm ↦ ht (hψ_sub (support_deriv_subset hm))⟩
      have hfull_A : ∫ t : ℝ, lineDeriv ℝ ψ t 1 • wMoll k t x =
          ∫ t in Ioo (0 : ℝ) T, deriv ψ t * wMoll k t x := by
        have hl : ∀ t : ℝ, lineDeriv ℝ ψ t 1 • wMoll k t x = deriv ψ t * wMoll k t x := fun t ↦ by
          have hd : HasDerivAt ψ (deriv ψ t) t := (hψ_diff.differentiable (by simp) t).hasDerivAt
          have hf : fderiv ℝ ψ t 1 = deriv ψ t := by simp [hd.hasFDerivAt.fderiv]
          rw [smul_eq_mul, (hψ_diff.differentiable (by simp) t).lineDeriv_eq_fderiv, hf]
        simp_rw [hl]
        exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
          rw [(hψ_out t ht).2, zero_mul]).symm
      have hfull_B : -∫ t : ℝ, ψ t • (-fMoll k t x) =
          -(∫ t in Ioo (0 : ℝ) T, ψ t * (-fMoll k t x)) := by
        congr 1; simp_rw [smul_eq_mul]
        exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
          rw [(hψ_out t ht).1, zero_mul]).symm
      have hA_on : IntegrableOn (fun t ↦ deriv ψ t * wMoll k t x) (Ioo 0 T) volume := by
        obtain ⟨Cd, hCd⟩ := (hψ_diff.continuous_deriv (by simp)).bounded_above_of_compact_support
          hψ_supp.deriv
        refine ((hw_intOn k x).norm.const_mul (max Cd 0)).mono'
          (((hψ_diff.continuous_deriv (by simp)).aestronglyMeasurable.restrict).mul
            (hw_intOn k x).aestronglyMeasurable) (Eventually.of_forall fun t ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right
          (((Real.norm_eq_abs _).symm.trans_le (hCd t)).trans (le_max_left _ _)) (abs_nonneg _)
      have hB_on : IntegrableOn (fun t ↦ ψ t * (-fMoll k t x)) (Ioo 0 T) volume := by
        obtain ⟨Cψ, hCψ⟩ := hψ_diff.continuous.bounded_above_of_compact_support hψ_supp
        refine ((hf_intOn k x).norm.const_mul (max Cψ 0)).mono'
          ((hψ_diff.continuous.aestronglyMeasurable.restrict).mul
            (hf_intOn k x).aestronglyMeasurable) (Eventually.of_forall fun t ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right
          (((Real.norm_eq_abs _).symm.trans_le (hCψ t)).trans (le_max_left _ _)) (abs_nonneg _)
      rw [integral_add hA_on hB_on] at heq
      rw [hfull_A, hfull_B]; linarith
    obtain ⟨v, hv_cont, hw_ae⟩ := hw_weak.exists_continuousOn_ae_eq (hf_intOn k x)
    obtain ⟨ψ₀, hψ₀_diff, hψ₀_supp, hψ₀_sub, hψ₀_zero⟩ := exists_init_test_func hT
    have hibp := hw_weak.integral_deriv_smul_eq_sub (hf_intOn k x) hv_cont hw_ae hT.le
      (hψ₀_diff.of_le (by simp))
    have hψ₀_T : ψ₀ T = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦
      lt_irrefl T (hψ₀_sub hm).2
    rw [hψ₀_T, zero_smul, hψ₀_zero, one_smul, zero_sub] at hibp
    have hA_Ioc : ∫ t in (0 : ℝ)..T, deriv ψ₀ t • v t =
        ∫ t in Ioo (0 : ℝ) T, deriv ψ₀ t * wMoll k t x := by
      rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_ae measurableSet_Ioo ?_
      filter_upwards [ae_imp_of_ae_restrict hw_ae] with t ht ht_mem
      rw [smul_eq_mul, ht ht_mem]
    have hB_Ioc : ∫ t in (0 : ℝ)..T, ψ₀ t • (-fMoll k t x) =
        ∫ t in Ioo (0 : ℝ) T, ψ₀ t * (-fMoll k t x) := by
      rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo]
      simp only [smul_eq_mul]
    have htest := hweak_test_Iio ψ₀ hψ₀_diff hψ₀_supp (hψ₀_sub.trans Ioo_subset_Iio_self)
    have hA_on : IntegrableOn (fun t ↦ deriv ψ₀ t * wMoll k t x) (Ioo 0 T) volume := by
      obtain ⟨Cd, hCd⟩ := (hψ₀_diff.continuous_deriv (by simp)).bounded_above_of_compact_support
        hψ₀_supp.deriv
      refine ((hw_intOn k x).norm.const_mul (max Cd 0)).mono'
        (((hψ₀_diff.continuous_deriv (by simp)).aestronglyMeasurable.restrict).mul
          (hw_intOn k x).aestronglyMeasurable) (Eventually.of_forall fun t ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right
        (((Real.norm_eq_abs _).symm.trans_le (hCd t)).trans (le_max_left _ _)) (abs_nonneg _)
    have hB_on : IntegrableOn (fun t ↦ ψ₀ t * (-fMoll k t x)) (Ioo 0 T) volume := by
      obtain ⟨Cψ, hCψ⟩ := hψ₀_diff.continuous.bounded_above_of_compact_support hψ₀_supp
      refine ((hf_intOn k x).norm.const_mul (max Cψ 0)).mono'
        ((hψ₀_diff.continuous.aestronglyMeasurable.restrict).mul
          (hf_intOn k x).aestronglyMeasurable) (Eventually.of_forall fun t ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right
        (((Real.norm_eq_abs _).symm.trans_le (hCψ t)).trans (le_max_left _ _)) (abs_nonneg _)
    rw [integral_add hA_on hB_on] at htest
    have hv0 : v 0 = 0 := by linarith
    refine hw_ae.trans (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ ?_)
    have hftc := hw_weak.integral_eq_sub (hf_intOn k x) hv_cont hw_ae (left_mem_Icc.mpr hT.le)
      (Ioo_subset_Icc_self ht)
    dsimp [wBar]
    linarith
  have hwBar_lip_t : ∀ k : ℕ, ∃ C_f : ℝ, 0 ≤ C_f ∧ ∀ x s t : ℝ,
      |wBar k t x - wBar k s x| ≤ C_f * |t - s| := fun k ↦ by
    obtain ⟨C_f, hCf_nn, hCf⟩ := hf_bd k
    refine ⟨C_f, hCf_nn, fun x s t ↦ ?_⟩
    have hf_int : ∀ a c : ℝ, IntervalIntegrable (fun r ↦ -fMoll k r x) volume a c := fun a c ↦ by
      have hm : Measurable (fun r ↦ -fMoll k r x) :=
        ((hf_sm k).measurable.comp (measurable_id.prodMk measurable_const)).neg
      refine (intervalIntegrable_const (c := C_f)).mono_fun' hm.aestronglyMeasurable
        (Eventually.of_forall fun r ↦ ?_)
      dsimp only; rw [Real.norm_eq_abs, abs_neg]; exact hCf r x
    dsimp [wBar]
    rw [intervalIntegral.integral_interval_sub_left (hf_int 0 t) (hf_int 0 s), ← Real.norm_eq_abs]
    exact intervalIntegral.norm_integral_le_of_norm_le_const (fun r _ ↦ by
      rw [Real.norm_eq_abs, abs_neg]; exact hCf r x)
  have hwBar_bd : ∀ k : ℕ, ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ, |wBar k t x| ≤ M := fun k t ht x ↦ by
    by_contra hgt
    push Not at hgt
    let δ : ℝ := (|wBar k t x| - M) / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith
    obtain ⟨C_f, hCf_nn, hCf_lip⟩ := hwBar_lip_t k
    let r : ℝ := min (T / 2) (δ / (C_f + 1))
    have hr : 0 < r := lt_min (by positivity) (by positivity)
    let U : Set ℝ := Ioo 0 T ∩ Metric.ball t r
    have hU_open : IsOpen U := isOpen_Ioo.inter Metric.isOpen_ball
    have hU_ne : U.Nonempty := by
      let a : ℝ := max 0 (t - r)
      let c : ℝ := min T (t + r)
      have hac : a < c := by
        dsimp [a, c]
        simp only [lt_min_iff, max_lt_iff]
        exact ⟨⟨hT, by linarith [ht.2, hr]⟩, ⟨by linarith [ht.1, hr], by linarith [hr]⟩⟩
      refine ⟨(a + c) / 2, ⟨by linarith [le_max_left 0 (t - r), hac],
        by linarith [min_le_left T (t + r), hac]⟩, ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [le_max_right 0 (t - r), min_le_right T (t + r), hac]
    have hU_pos : 0 < (volume.restrict (Ioo (0 : ℝ) T)) U := by
      rw [Measure.restrict_apply hU_open.measurableSet, inter_eq_left.mpr inter_subset_left]
      exact hU_open.measure_pos volume hU_ne
    have hpt : ∃ s ∈ U, wMoll k s x = wBar k s x := by
      by_contra hnone
      push Not at hnone
      have hzero : ∀ᵐ s ∂(volume.restrict (Ioo (0 : ℝ) T)), s ∉ U :=
        (hw_ae_wBar k x).mono fun s hs hsU ↦ hnone s hsU hs
      have hmeas0 : (volume.restrict (Ioo (0 : ℝ) T)) U = 0 :=
        measure_mono_null (fun _ hs ↦ not_not_intro hs) (ae_iff.mp hzero)
      exact absurd hmeas0 hU_pos.ne'
    obtain ⟨s, ⟨_, hs_ball⟩, hs_eq⟩ := hpt
    rw [Metric.mem_ball, Real.dist_eq] at hs_ball
    have hdiff : |wBar k t x - wBar k s x| < δ := by
      have h1 := hCf_lip x s t
      have h2 : C_f * |t - s| ≤ C_f * (δ / (C_f + 1)) :=
        mul_le_mul_of_nonneg_left ((abs_sub_comm t s ▸ hs_ball).le.trans (min_le_right _ _))
          hCf_nn
      have h3 : C_f * (δ / (C_f + 1)) < δ := by
        calc C_f * (δ / (C_f + 1)) < (C_f + 1) * (δ / (C_f + 1)) := by gcongr; linarith
          _ = δ := by field_simp
      linarith
    have htri : |wBar k t x| ≤ |wBar k t x - wBar k s x| + |wMoll k s x| := by
      rw [hs_eq]
      calc |wBar k t x| = |(wBar k t x - wBar k s x) + wBar k s x| := by ring_nf
        _ ≤ |wBar k t x - wBar k s x| + |wBar k s x| := abs_add_le _ _
    dsimp [δ] at hdiff
    linarith [hw_bd k s x, hdiff, htri]
  have hwBar_meas : ∀ k : ℕ, Measurable (uncurry (wBar k)) := fun k ↦ by
    have hm_pos : Measurable (fun p : ℝ × ℝ ↦
        ∫ s : ℝ, (Ioc (0 : ℝ) p.1).indicator (fun τ ↦ -fMoll k τ p.2) s) := by
      have hm' : Measurable (fun p : (ℝ × ℝ) × ℝ ↦
          (Ioc (0 : ℝ) p.1.1).indicator (fun τ ↦ -fMoll k τ p.1.2) p.2) := by
        have hind : (fun p : (ℝ × ℝ) × ℝ ↦
              (Ioc (0 : ℝ) p.1.1).indicator (fun τ ↦ -fMoll k τ p.1.2) p.2) =
            ({ q : (ℝ × ℝ) × ℝ | 0 < q.2 ∧ q.2 ≤ q.1.1 }.indicator
              (fun q : (ℝ × ℝ) × ℝ ↦ -fMoll k q.2 q.1.2)) := by
          ext q; by_cases h : 0 < q.2 ∧ q.2 ≤ q.1.1 <;> simp [Set.indicator, mem_Ioc, h]
        rw [hind]
        refine Measurable.indicator
          (((hf_sm k).measurable.comp (measurable_snd.prodMk measurable_fst.snd)).neg) ?_
        exact (measurableSet_lt measurable_const measurable_snd).inter
          (measurableSet_le measurable_snd measurable_fst.fst)
      exact hm'.stronglyMeasurable.integral_prod_right'.measurable
    have hm_neg : Measurable (fun p : ℝ × ℝ ↦
        ∫ s : ℝ, (Ioc p.1 0).indicator (fun τ ↦ -fMoll k τ p.2) s) := by
      have hm' : Measurable (fun q : (ℝ × ℝ) × ℝ ↦
          (Ioc q.1.1 0).indicator (fun τ ↦ -fMoll k τ q.1.2) q.2) := by
        have hind : (fun q : (ℝ × ℝ) × ℝ ↦
              (Ioc q.1.1 0).indicator (fun τ ↦ -fMoll k τ q.1.2) q.2) =
            ({ q : (ℝ × ℝ) × ℝ | q.1.1 < q.2 ∧ q.2 ≤ 0 }.indicator
              (fun q : (ℝ × ℝ) × ℝ ↦ -fMoll k q.2 q.1.2)) := by
          ext q; by_cases h : q.1.1 < q.2 ∧ q.2 ≤ 0 <;> simp [Set.indicator, mem_Ioc, h]
        rw [hind]
        refine Measurable.indicator
          (((hf_sm k).measurable.comp (measurable_snd.prodMk measurable_fst.snd)).neg) ?_
        exact (measurableSet_lt measurable_fst.fst measurable_snd).inter
          (measurableSet_le measurable_snd measurable_const)
      exact hm'.stronglyMeasurable.integral_prod_right'.measurable
    change Measurable (fun p : ℝ × ℝ ↦ ∫ s in (0 : ℝ)..p.1, -fMoll k s p.2)
    have hsub : (fun p : ℝ × ℝ ↦ ∫ s in (0 : ℝ)..p.1, -fMoll k s p.2) = fun p ↦
        if 0 ≤ p.1 then ∫ s : ℝ, (Ioc (0 : ℝ) p.1).indicator (fun τ ↦ -fMoll k τ p.2) s
        else -∫ s : ℝ, (Ioc p.1 0).indicator (fun τ ↦ -fMoll k τ p.2) s := by
      ext ⟨t, x⟩
      split_ifs with ht
      · rw [intervalIntegral.integral_of_le ht, integral_indicator measurableSet_Ioc]
      · rw [intervalIntegral.integral_of_ge (le_of_not_ge ht), integral_indicator measurableSet_Ioc]
    rw [hsub]
    exact Measurable.ite (measurableSet_le measurable_const measurable_fst) hm_pos hm_neg.neg
  have hdb_sm : StronglyMeasurable (uncurry fun t x ↦ deriv (b t) x) :=
    stronglyMeasurable_deriv_with_param hb_cont
  have hdb_bd : ∀ t y : ℝ, |deriv (b t) y| ≤ L_b := fun t y ↦ by
    have h_lw : LipschitzWith ⟨L_b, hLb⟩ (b t) := LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ by
      rw [Real.dist_eq, Real.dist_eq]; exact hb_lip t x₁ x₂
    have hn := norm_deriv_le_of_lipschitz h_lw (x₀ := y)
    rwa [Real.norm_eq_abs] at hn
  let R₂ : ℝ := R₀ + M_b * T + 3
  have hR₂_pos : 0 < R₂ := by dsimp [R₂]; positivity
  have hmain_bound : ∀ k : ℕ,
      ∫ t in Ioo (0 : ℝ) T, ∫ x in Ioc (-R₀) R₀, |wMoll k t x| ≤
        T * ∫ t in Ioo (0 : ℝ) T, ∫ x in Ioc (-R₂) R₂,
          |ltCommutator (δseq k) b ρFn t x| := by
    intro k
    obtain ⟨C_f, hCf_nn, hCf⟩ := hf_bd k
    obtain ⟨C_f', hCf'_nn, hwBar_lip⟩ := hwBar_lip_t k
    let χ := coneCutoff R₀ M_b T
    have hcomm_sm : StronglyMeasurable
        (uncurry fun t x : ℝ ↦ |ltCommutator (δseq k) b ρFn t x|) := by
      have heq : (fun p : ℝ × ℝ ↦ deriv (wMoll k p.1) p.2) =
          fun p : ℝ × ℝ ↦ ∫ y : ℝ, deriv (ltBump (δseq k)) (p.2 - y) * ρFn p.1 y := by
        ext p; exact (hasDerivAt_ltConv (hδ_pos k) hM_nn hρFn_meas hρFn_bd p.1 p.2).deriv
      have hderiv_sm : StronglyMeasurable (fun p : ℝ × ℝ ↦ deriv (wMoll k p.1) p.2) := by
        rw [heq]
        have hm : Measurable (fun q : (ℝ × ℝ) × ℝ ↦
            deriv (ltBump (δseq k)) (q.1.2 - q.2) * ρFn q.1.1 q.2) :=
          (((contDiff_ltBump (δseq k)).continuous_deriv (by simp)).measurable.comp
            (measurable_fst.snd.sub measurable_snd)).mul
            (hρFn_meas.comp (measurable_fst.fst.prodMk measurable_snd))
        exact hm.stronglyMeasurable.integral_prod_right'
      have hsm : StronglyMeasurable (uncurry fun t x ↦ ltCommutator (δseq k) b ρFn t x) := by
        have hu : uncurry (fun t x ↦ ltCommutator (δseq k) b ρFn t x) =
            fun p : ℝ × ℝ ↦ b p.1 p.2 * deriv (wMoll k p.1) p.2 +
              deriv (b p.1) p.2 * wMoll k p.1 p.2 - fMoll k p.1 p.2 := by
          ext p; exact ltCommutator_apply (δseq k) b ρFn p.1 p.2
        rw [hu]
        exact ((hb_cont.stronglyMeasurable.mul hderiv_sm).add
          (hdb_sm.mul (hw_sm k))).sub (hf_sm k)
      exact continuous_abs.comp_stronglyMeasurable hsm
    let K_w : ℝ := M * ∫ z : ℝ, |deriv (ltBump (δseq k)) z|
    have hcomm_bd : ∀ t x : ℝ, |ltCommutator (δseq k) b ρFn t x| ≤
        M_b * K_w + L_b * M + C_f := fun t x ↦ by
      rw [ltCommutator_apply]
      have h1 : |deriv (wMoll k t) x| ≤ K_w := by
        have hlip : LipschitzWith ⟨K_w, mul_nonneg hM_nn (integral_nonneg fun _ ↦ abs_nonneg _)⟩
            (wMoll k t) := LipschitzWith.of_dist_le_mul fun a c ↦ by
          rw [Real.dist_eq, Real.dist_eq]
          exact abs_ltConv_sub_le (hδ_pos k) hM_nn hρFn_meas hρFn_bd t a c
        have hn := norm_deriv_le_of_lipschitz hlip (x₀ := x)
        rwa [Real.norm_eq_abs] at hn
      calc |b t x * deriv (wMoll k t) x + deriv (b t) x * wMoll k t x - fMoll k t x|
          ≤ |b t x * deriv (wMoll k t) x| + |deriv (b t) x * wMoll k t x| + |fMoll k t x| := by
            refine (abs_sub _ _).trans ?_
            gcongr; exact abs_add_le _ _
        _ = |b t x| * |deriv (wMoll k t) x| + |deriv (b t) x| * |wMoll k t x| + |fMoll k t x| := by
            rw [abs_mul, abs_mul]
        _ ≤ M_b * K_w + L_b * M + C_f := by
            gcongr <;> [exact hb_bd t x; exact hdb_bd t x; exact hw_bd k t x; exact hCf t x]
    have hwBar_slice : ∀ t₁ ∈ Ioo (0 : ℝ) T, ∀ α : ℝ, 0 < α →
        ∫ x in Ioc (-R₂) R₂, χ t₁ x * etaAlpha α (wBar k t₁ x) ≤
          T * (L_b * α * (2 * R₂)) +
          ∫ t in Ioo (0 : ℝ) T, ∫ x in Ioc (-R₂) R₂, |ltCommutator (δseq k) b ρFn t x| := by
      intro t₁ ht₁ α hα
      have hG_eq : ∀ x : ℝ, χ t₁ x * etaAlpha α (wBar k t₁ x) =
          ∫ t in Ioc 0 t₁, (deriv (fun s ↦ χ s x) t * etaAlpha α (wBar k t x) -
            χ t x * deriv (etaAlpha α) (wBar k t x) * fMoll k t x) := by
        intro x
        have hχt_diff : ContDiff ℝ ∞ (fun s ↦ χ s x) :=
          (contDiff_coneCutoff R₀ M_b T).comp (contDiff_id.prodMk contDiff_const)
        obtain ⟨Kχ, Mχ, hKχ, hMχ, hχ_lip, hχ_bd⟩ :=
          exists_lipschitzOnWith_of_contDiff (hχt_diff.of_le (by simp)) 0 t₁
        have hηw_lip : ∀ s ∈ uIcc 0 t₁, ∀ s' ∈ uIcc 0 t₁,
            |etaAlpha α (wBar k s x) - etaAlpha α (wBar k s' x)| ≤ C_f' * |s - s'| :=
          fun s _ s' _ ↦ (abs_etaAlpha_sub_le hα _ _).trans (hwBar_lip x s' s)
        have hηw_bd : ∀ s ∈ uIcc 0 t₁, |etaAlpha α (wBar k s x)| ≤ M := fun s hs ↦ by
          have hs_T : s ∈ Icc 0 T := by
            rw [uIcc_of_le ht₁.1.le] at hs; exact ⟨hs.1, hs.2.trans ht₁.2.le⟩
          exact (abs_etaAlpha_le hα _).trans (hwBar_bd k s hs_T x)
        obtain ⟨KG, hKG⟩ := exists_lipschitzOnWith_mul hKχ hCf'_nn hMχ hM_nn hχ_lip hηw_lip
          hχ_bd hηw_bd
        have hAC : AbsolutelyContinuousOnInterval (fun s ↦ χ s x * etaAlpha α (wBar k s x))
            0 t₁ := hKG.absolutelyContinuousOnInterval
        have hFTC := hAC.integral_deriv_eq_sub
        have hwBar0 : wBar k 0 x = 0 := by dsimp [wBar]; exact intervalIntegral.integral_same
        rw [hwBar0, etaAlpha_zero hα.le, mul_zero, sub_zero] at hFTC
        have hf_int_0T : IntervalIntegrable (fun r ↦ -fMoll k r x) volume 0 T :=
          (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mpr (hf_intOn k x)
        have hderiv_ae : ∀ᵐ s ∂volume, s ∈ Ioc 0 t₁ →
            deriv (fun r ↦ χ r x * etaAlpha α (wBar k r x)) s =
              deriv (fun r ↦ χ r x) s * etaAlpha α (wBar k s x) -
                χ s x * deriv (etaAlpha α) (wBar k s x) * fMoll k s x := by
          filter_upwards [hf_int_0T.ae_hasDerivAt_integral] with s hs hs_mem
          have hs_mem' : s ∈ uIcc 0 T := by
            rw [uIcc_of_le hT.le]; exact ⟨hs_mem.1.le, hs_mem.2.trans ht₁.2.le⟩
          have hw_d : HasDerivAt (fun r ↦ wBar k r x) (-fMoll k s x) s :=
            hs hs_mem' 0 left_mem_uIcc
          have h1 : HasDerivAt (fun r ↦ χ r x) (deriv (fun r ↦ χ r x) s) s :=
            (hχt_diff.differentiable (by simp) s).hasDerivAt
          have hη_d : HasDerivAt (etaAlpha α) (deriv (etaAlpha α) (wBar k s x)) (wBar k s x) :=
            ((contDiff_etaAlpha hα).differentiable (by simp) (wBar k s x)).hasDerivAt
          have hprod : HasDerivAt (fun r ↦ χ r x * etaAlpha α (wBar k r x))
              (deriv (fun r ↦ χ r x) s * etaAlpha α (wBar k s x) +
                χ s x * (deriv (etaAlpha α) (wBar k s x) * (-fMoll k s x))) s :=
            h1.mul (hη_d.comp s hw_d)
          rw [hprod.deriv]; ring
        rw [← hFTC, intervalIntegral.integral_of_le ht₁.1.le]
        exact setIntegral_congr_ae measurableSet_Ioc hderiv_ae
      let μt1 : Measure ℝ := volume.restrict (Ioc 0 t₁)
      let μx2 : Measure ℝ := volume.restrict (Ioc (-R₂) R₂)
      have : IsFiniteMeasure μt1 := ⟨by simp [μt1]⟩
      have : IsFiniteMeasure μx2 := ⟨by simp [μx2]⟩
      let H : ℝ → ℝ → ℝ := fun t x ↦
        deriv (fun s ↦ χ s x) t * etaAlpha α (wBar k t x) -
          χ t x * deriv (etaAlpha α) (wBar k t x) * fMoll k t x
      have hdt_eq : (fun p : ℝ × ℝ ↦ deriv (fun s ↦ χ s p.2) p.1) =
          fun p : ℝ × ℝ ↦ fderiv ℝ (uncurry χ) p (1, 0) := by
        ext p
        have hf : HasFDerivAt (uncurry χ) (fderiv ℝ (uncurry χ) p) p :=
          ((contDiff_coneCutoff R₀ M_b T).differentiable (by simp) p).hasFDerivAt
        have hg : HasDerivAt (fun s : ℝ ↦ (s, p.2)) ((1 : ℝ), (0 : ℝ)) p.1 :=
          (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
        exact (hf.comp_hasDerivAt p.1 hg).deriv
      have hdt_cont : Continuous (fun p : ℝ × ℝ ↦ deriv (fun s ↦ χ s p.2) p.1) := by
        rw [hdt_eq]
        exact ((contDiff_coneCutoff R₀ M_b T).continuous_fderiv (by simp)).clm_apply
          continuous_const
      have hH_sm : StronglyMeasurable (uncurry H) :=
        ((hdt_cont.measurable.mul
          ((contDiff_etaAlpha hα).continuous.measurable.comp (hwBar_meas k))).sub
          ((((contDiff_coneCutoff R₀ M_b T).continuous.measurable.mul
            (((contDiff_etaAlpha hα).continuous_deriv (by simp)).measurable.comp
              (hwBar_meas k))).mul (hf_sm k).measurable))).stronglyMeasurable
      have hH_prod_int : Integrable (uncurry H) (μt1.prod μx2) := by
        obtain ⟨Cd_χ, hCd_χ⟩ :=
          ((isCompact_Icc (a := (0 : ℝ)) (b := T)).prod
            (isCompact_Icc (a := -R₂) (b := R₂))).exists_bound_of_continuousOn
            (f := fun p : ℝ × ℝ ↦ deriv (fun s ↦ χ s p.2) p.1) hdt_cont.continuousOn
        let CH : ℝ := max Cd_χ 0 * M + 1 * 1 * C_f
        refine (integrable_const CH).mono' hH_sm.aestronglyMeasurable ?_
        have hmem_prod : ∀ᵐ p : ℝ × ℝ ∂(μt1.prod μx2),
            p.1 ∈ Icc (0 : ℝ) T ∧ p.2 ∈ Icc (-R₂) R₂ := by
          have h1 : ∀ᵐ t ∂μt1, t ∈ Icc (0 : ℝ) T := (ae_restrict_mem measurableSet_Ioc).mono
            fun _ ht ↦ ⟨ht.1.le, ht.2.trans ht₁.2.le⟩
          have h2 : ∀ᵐ x ∂μx2, x ∈ Icc (-R₂) R₂ := (ae_restrict_mem measurableSet_Ioc).mono
            fun _ hx ↦ Ioc_subset_Icc_self hx
          exact (Measure.ae_prod_iff_ae_ae
            (measurableSet_Icc.prod measurableSet_Icc :
              MeasurableSet (Icc 0 T ×ˢ Icc (-R₂) R₂))).mpr
            (h1.mono fun _ ht ↦ h2.mono fun _ hx ↦ ⟨ht, hx⟩)
        filter_upwards [hmem_prod] with ⟨t, x⟩ ⟨ht_mem, hx_mem⟩
        dsimp only [uncurry, H]
        rw [Real.norm_eq_abs]
        have h1 : |deriv (fun s ↦ χ s x) t| ≤ max Cd_χ 0 :=
          ((Real.norm_eq_abs _).symm.trans_le
            (hCd_χ (t, x) ⟨ht_mem, hx_mem⟩)).trans (le_max_left _ _)
        have h2 : |etaAlpha α (wBar k t x)| ≤ M :=
          (abs_etaAlpha_le hα _).trans (hwBar_bd k t ht_mem x)
        have h3 : |χ t x| ≤ 1 := abs_le.mpr
          ⟨by linarith [(coneCutoff_bounds R₀ M_b T t x).1], (coneCutoff_bounds R₀ M_b T t x).2⟩
        calc |deriv (fun s ↦ χ s x) t * etaAlpha α (wBar k t x) -
              χ t x * deriv (etaAlpha α) (wBar k t x) * fMoll k t x|
            ≤ |deriv (fun s ↦ χ s x) t * etaAlpha α (wBar k t x)| +
              |χ t x * deriv (etaAlpha α) (wBar k t x) * fMoll k t x| := abs_sub _ _
          _ = |deriv (fun s ↦ χ s x) t| * |etaAlpha α (wBar k t x)| +
              |χ t x| * |deriv (etaAlpha α) (wBar k t x)| * |fMoll k t x| := by
                rw [abs_mul, abs_mul, abs_mul]
          _ ≤ max Cd_χ 0 * M + 1 * 1 * C_f := by
                gcongr <;> [exact abs_deriv_etaAlpha_le_one hα _; exact hCf t x]
      have hG_int_x : ∫ x in Ioc (-R₂) R₂, χ t₁ x * etaAlpha α (wBar k t₁ x) =
          ∫ x in Ioc (-R₂) R₂, ∫ t in Ioc 0 t₁, H t x :=
        setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ hG_eq x
      have hswap := (integral_integral_swap hH_prod_int).symm
      change ∫ x in Ioc (-R₂) R₂, ∫ t in Ioc 0 t₁, H t x =
          ∫ t in Ioc 0 t₁, ∫ x in Ioc (-R₂) R₂, H t x at hswap
      rw [hG_int_x, hswap]
      have hwBar_prod_ae : ∀ᵐ t ∂μt1, ∀ᵐ x ∂μx2, wBar k t x = wMoll k t x := by
        let μT_oo : Measure ℝ := volume.restrict (Ioo (0 : ℝ) T)
        have hswap_ae : ∀ᵐ p : ℝ × ℝ ∂(μx2.prod μT_oo), wMoll k p.2 p.1 = wBar k p.2 p.1 := by
          have hm : MeasurableSet { p : ℝ × ℝ | wMoll k p.2 p.1 = wBar k p.2 p.1 } :=
            measurableSet_eq_fun ((hw_sm k).measurable.comp measurable_swap)
              ((hwBar_meas k).comp measurable_swap)
          exact (Measure.ae_prod_iff_ae_ae hm).mpr (Eventually.of_forall fun x ↦ hw_ae_wBar k x)
        have hprod_oo : ∀ᵐ p : ℝ × ℝ ∂(μT_oo.prod μx2), wBar k p.1 p.2 = wMoll k p.1 p.2 := by
          have hmp : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ)
              (μT_oo.prod μx2) (μx2.prod μT_oo) := Measure.measurePreserving_swap
          filter_upwards [hmp.quasiMeasurePreserving.ae hswap_ae] with p hp
          exact hp.symm
        have hslice_oo : ∀ᵐ t ∂μT_oo, ∀ᵐ x ∂μx2, wBar k t x = wMoll k t x :=
          Measure.ae_ae_of_ae_prod hprod_oo
        have hslice_ocT : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), ∀ᵐ x ∂μx2, wBar k t x = wMoll k t x :=
          by rwa [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        exact ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right ht₁.2.le) hslice_ocT
      have hslice_le : ∀ᵐ t ∂μt1, ∫ x in Ioc (-R₂) R₂, H t x ≤
          L_b * α * (2 * R₂) + ∫ x in Ioc (-R₂) R₂, |ltCommutator (δseq k) b ρFn t x| := by
        filter_upwards [hwBar_prod_ae, ae_restrict_mem measurableSet_Ioc] with t ht_ae ht_oc
        have ht_cc : t ∈ Icc 0 T := ⟨ht_oc.1.le, ht_oc.2.trans ht₁.2.le⟩
        have hcongr_x : ∫ x in Ioc (-R₂) R₂, H t x = ∫ x in Ioc (-R₂) R₂,
            (deriv (fun s ↦ χ s x) t * etaAlpha α (wMoll k t x) -
              χ t x * deriv (etaAlpha α) (wMoll k t x) * fMoll k t x) := by
          refine setIntegral_congr_ae measurableSet_Ioc ?_
          filter_upwards [ae_imp_of_ae_restrict ht_ae] with x hx hx_mem
          dsimp only [H]; rw [hx hx_mem]
        rw [hcongr_x]
        have hw_cont : Continuous (wMoll k t) :=
          continuous_iff_continuousAt.mpr fun y ↦
            (hasDerivAt_ltConv (hδ_pos k) hM_nn hρFn_meas hρFn_bd t y).continuousAt
        have hχ_x_diff : ContDiff ℝ ∞ (fun y : ℝ ↦ χ t y) :=
          (contDiff_coneCutoff R₀ M_b T).comp (contDiff_const.prodMk contDiff_id)
        have hdt_cont_x : Continuous (fun y : ℝ ↦ deriv (fun s ↦ χ s y) t) :=
          hdt_cont.comp (continuous_const.prodMk continuous_id)
        have hη_cont : Continuous (fun y ↦ etaAlpha α (wMoll k t y)) :=
          (contDiff_etaAlpha hα).continuous.comp hw_cont
        have hη'_cont : Continuous (fun y ↦ deriv (etaAlpha α) (wMoll k t y)) :=
          ((contDiff_etaAlpha hα).continuous_deriv (by simp)).comp hw_cont
        let A₁ : ℝ → ℝ := fun x ↦ deriv (fun s ↦ χ s x) t * etaAlpha α (wMoll k t x)
        let A₂ : ℝ → ℝ := fun x ↦ χ t x * deriv (etaAlpha α) (wMoll k t x) *
          (b t x * deriv (wMoll k t) x)
        let A₃ : ℝ → ℝ := fun x ↦ χ t x * deriv (etaAlpha α) (wMoll k t x) *
          (deriv (b t) x * wMoll k t x)
        let A₄ : ℝ → ℝ := fun x ↦ χ t x * deriv (etaAlpha α) (wMoll k t x) *
          ltCommutator (δseq k) b ρFn t x
        have hA₁_int : IntegrableOn A₁ (Ioc (-R₂) R₂) volume :=
          (hdt_cont_x.mul hη_cont).integrableOn_Ioc
        have hA₂_int : IntegrableOn A₂ (Ioc (-R₂) R₂) volume := by
          have hm : AEStronglyMeasurable A₂ volume :=
            ((hχ_x_diff.continuous.measurable.mul hη'_cont.measurable).mul
              ((hb_cont.comp (continuous_const.prodMk continuous_id)).measurable.mul
                (measurable_deriv (wMoll k t)))).aestronglyMeasurable
          refine (integrableOn_const (C := M_b * K_w) measure_Ioc_lt_top.ne).mono' hm.restrict
            (Eventually.of_forall fun y ↦ ?_)
          have hw_d_le : |deriv (wMoll k t) y| ≤ K_w := by
            have hlip : LipschitzWith
                ⟨K_w, mul_nonneg hM_nn (integral_nonneg fun _ ↦ abs_nonneg _)⟩
                (wMoll k t) := LipschitzWith.of_dist_le_mul fun a c ↦ by
              rw [Real.dist_eq, Real.dist_eq]
              exact abs_ltConv_sub_le (hδ_pos k) hM_nn hρFn_meas hρFn_bd t a c
            have hn := norm_deriv_le_of_lipschitz hlip (x₀ := y)
            rwa [Real.norm_eq_abs] at hn
          dsimp only [A₂]; rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
          have hχ_y : |χ t y| ≤ 1 := abs_le.mpr
            ⟨by linarith [(coneCutoff_bounds R₀ M_b T t y).1], (coneCutoff_bounds R₀ M_b T t y).2⟩
          calc |χ t y| * |deriv (etaAlpha α) (wMoll k t y)| * (|b t y| * |deriv (wMoll k t) y|)
              ≤ 1 * 1 * (M_b * K_w) := by
                gcongr <;> [exact abs_deriv_etaAlpha_le_one hα _; exact hb_bd t y]
            _ = M_b * K_w := by ring
        have hA₃_int : IntegrableOn A₃ (Ioc (-R₂) R₂) volume := by
          have hm : AEStronglyMeasurable A₃ volume :=
            ((hχ_x_diff.continuous.measurable.mul hη'_cont.measurable).mul
              ((hdb_sm.measurable.comp (measurable_const.prodMk measurable_id)).mul
                hw_cont.measurable)).aestronglyMeasurable
          refine (integrableOn_const (C := L_b * M) measure_Ioc_lt_top.ne).mono' hm.restrict
            (Eventually.of_forall fun y ↦ ?_)
          dsimp only [A₃]; rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
          have hχ_y : |χ t y| ≤ 1 := abs_le.mpr
            ⟨by linarith [(coneCutoff_bounds R₀ M_b T t y).1], (coneCutoff_bounds R₀ M_b T t y).2⟩
          calc |χ t y| * |deriv (etaAlpha α) (wMoll k t y)| * (|deriv (b t) y| * |wMoll k t y|)
              ≤ 1 * 1 * (L_b * M) := by
                gcongr <;> [exact abs_deriv_etaAlpha_le_one hα _; exact hdb_bd t y;
                  exact hw_bd k t y]
            _ = L_b * M := by ring
        have hA₄_int : IntegrableOn A₄ (Ioc (-R₂) R₂) volume := by
          have hm_inner : Measurable
              (fun y ↦ b t y * deriv (wMoll k t) y + deriv (b t) y * wMoll k t y - fMoll k t y) :=
            (((hb_cont.comp (continuous_const.prodMk continuous_id)).measurable.mul
              (measurable_deriv (wMoll k t))).add
              ((hdb_sm.measurable.comp (measurable_const.prodMk measurable_id)).mul
                hw_cont.measurable)).sub
              ((hf_sm k).measurable.comp (measurable_const.prodMk measurable_id))
          have hm : AEStronglyMeasurable A₄ volume :=
            ((hχ_x_diff.continuous.measurable.mul hη'_cont.measurable).mul
              hm_inner).aestronglyMeasurable.congr
              (Eventually.of_forall fun y ↦ by
                simp only [Pi.mul_apply]; dsimp only [A₄]; rw [ltCommutator_apply])
          refine (integrableOn_const (C := M_b * K_w + L_b * M + C_f) measure_Ioc_lt_top.ne).mono'
            hm.restrict (Eventually.of_forall fun y ↦ ?_)
          dsimp only [A₄]; rw [Real.norm_eq_abs, abs_mul, abs_mul]
          have hχ_y : |χ t y| ≤ 1 := abs_le.mpr
            ⟨by linarith [(coneCutoff_bounds R₀ M_b T t y).1], (coneCutoff_bounds R₀ M_b T t y).2⟩
          calc |χ t y| * |deriv (etaAlpha α) (wMoll k t y)| * |ltCommutator (δseq k) b ρFn t y|
              ≤ 1 * 1 * (M_b * K_w + L_b * M + C_f) := by
                gcongr <;> [exact abs_deriv_etaAlpha_le_one hα _; exact hcomm_bd t y]
            _ = M_b * K_w + L_b * M + C_f := by ring
        have hdecomp : (fun x ↦ deriv (fun s ↦ χ s x) t * etaAlpha α (wMoll k t x) -
              χ t x * deriv (etaAlpha α) (wMoll k t x) * fMoll k t x) =
            fun x ↦ A₁ x - A₂ x - A₃ x + A₄ x := by
          ext x; dsimp [A₁, A₂, A₃, A₄]; rw [ltCommutator_apply]; ring
        have hA₁₂_int : IntegrableOn (fun x ↦ A₁ x - A₂ x) (Ioc (-R₂) R₂) volume :=
          hA₁_int.sub hA₂_int
        have hA₁₂₃_int : IntegrableOn (fun x ↦ A₁ x - A₂ x - A₃ x) (Ioc (-R₂) R₂) volume :=
          hA₁₂_int.sub hA₃_int
        have hsum_lhs : ∫ x in Ioc (-R₂) R₂, (A₁ x - A₂ x - A₃ x + A₄ x) =
            ((∫ x in Ioc (-R₂) R₂, A₁ x) - (∫ x in Ioc (-R₂) R₂, A₂ x)) -
              (∫ x in Ioc (-R₂) R₂, A₃ x) + (∫ x in Ioc (-R₂) R₂, A₄ x) := by
          rw [integral_add hA₁₂₃_int hA₄_int, integral_sub hA₁₂_int hA₃_int,
            integral_sub hA₁_int hA₂_int]
        rw [hdecomp, hsum_lhs]
        have hibp := linearTransport_spatial_ibp hR₀ hMb hLb hT (hδ_pos k) hM_nn hα hb_cont hb_bd
          hb_lip hρFn_meas hρFn_bd ht_cc
        change ∫ x in Ioc (-R₂) R₂, A₂ x = _ at hibp
        let B₁ : ℝ → ℝ := fun x ↦ deriv (fun y ↦ χ t y) x * b t x * etaAlpha α (wMoll k t x)
        let B₂ : ℝ → ℝ := fun x ↦ χ t x * deriv (b t) x * etaAlpha α (wMoll k t x)
        have hB₁_int : IntegrableOn B₁ (Ioc (-R₂) R₂) volume :=
          (((hχ_x_diff.continuous_deriv (by simp)).mul
            (hb_cont.comp (continuous_const.prodMk continuous_id))).mul hη_cont).integrableOn_Ioc
        have hB₂_int : IntegrableOn B₂ (Ioc (-R₂) R₂) volume := by
          have hm : AEStronglyMeasurable B₂ volume :=
            ((hχ_x_diff.continuous.measurable.mul
              (hdb_sm.measurable.comp (measurable_const.prodMk measurable_id))).mul
              hη_cont.measurable).aestronglyMeasurable
          refine (integrableOn_const (C := L_b * M) measure_Ioc_lt_top.ne).mono' hm.restrict
            (Eventually.of_forall fun y ↦ ?_)
          dsimp only [B₂]; rw [Real.norm_eq_abs, abs_mul, abs_mul]
          have hχ_y : |χ t y| ≤ 1 := abs_le.mpr
            ⟨by linarith [(coneCutoff_bounds R₀ M_b T t y).1], (coneCutoff_bounds R₀ M_b T t y).2⟩
          calc |χ t y| * |deriv (b t) y| * |etaAlpha α (wMoll k t y)|
              ≤ 1 * L_b * M := by
                gcongr <;> [exact hdb_bd t y; exact (abs_etaAlpha_le hα _).trans (hw_bd k t y)]
            _ = L_b * M := by ring
        have hibp' : -(∫ x in Ioc (-R₂) R₂, A₂ x) =
            (∫ x in Ioc (-R₂) R₂, B₁ x) + (∫ x in Ioc (-R₂) R₂, B₂ x) := by
          change ∫ x in Ioc (-R₂) R₂, A₂ x =
            -(∫ x in Ioc (-R₂) R₂, B₁ x) - (∫ x in Ioc (-R₂) R₂, B₂ x) at hibp
          linarith
        have hAB1_int : IntegrableOn (fun x ↦ A₁ x + B₁ x) (Ioc (-R₂) R₂) volume :=
          hA₁_int.add hB₁_int
        have hBA3_int : IntegrableOn (fun x ↦ B₂ x - A₃ x) (Ioc (-R₂) R₂) volume :=
          hB₂_int.sub hA₃_int
        have hAB_sum_int : IntegrableOn (fun x ↦ (A₁ x + B₁ x) + (B₂ x - A₃ x))
            (Ioc (-R₂) R₂) volume := hAB1_int.add hBA3_int
        have hrecomb :
            ((∫ x in Ioc (-R₂) R₂, A₁ x) - (∫ x in Ioc (-R₂) R₂, A₂ x)) -
              (∫ x in Ioc (-R₂) R₂, A₃ x) + (∫ x in Ioc (-R₂) R₂, A₄ x) =
            ∫ x in Ioc (-R₂) R₂,
              ((A₁ x + B₁ x) + (B₂ x - A₃ x) + A₄ x) := by
          rw [integral_add hAB_sum_int hA₄_int, integral_add hAB1_int hBA3_int,
            integral_add hA₁_int hB₁_int, integral_sub hB₂_int hA₃_int]
          linarith
        rw [hrecomb]
        have hrhs_int : IntegrableOn
            (fun x ↦ L_b * α + |ltCommutator (δseq k) b ρFn t x|) (Ioc (-R₂) R₂) volume := by
          have hc : IntegrableOn (fun _ : ℝ ↦ L_b * α) (Ioc (-R₂) R₂) volume :=
            integrableOn_const measure_Ioc_lt_top.ne
          have hcm : IntegrableOn (fun x ↦ |ltCommutator (δseq k) b ρFn t x|)
              (Ioc (-R₂) R₂) volume := by
            refine (integrableOn_const (C := M_b * K_w + L_b * M + C_f)
              measure_Ioc_lt_top.ne).mono'
              ((hcomm_sm.comp_measurable
                (measurable_const.prodMk measurable_id)).aestronglyMeasurable.restrict)
              (Eventually.of_forall fun y ↦ by rw [Real.norm_eq_abs, abs_abs]; exact hcomm_bd t y)
          exact hc.add hcm
        have hmono : ∫ x in Ioc (-R₂) R₂, ((A₁ x + B₁ x) + (B₂ x - A₃ x) + A₄ x) ≤
            ∫ x in Ioc (-R₂) R₂, (L_b * α + |ltCommutator (δseq k) b ρFn t x|) := by
          refine integral_mono (hAB_sum_int.add hA₄_int) hrhs_int fun x ↦ ?_
          have hterm1 : A₁ x + B₁ x ≤ 0 := by
            dsimp [A₁, B₁]
            rw [show deriv (fun s ↦ χ s x) t * etaAlpha α (wMoll k t x) +
                deriv (fun y ↦ χ t y) x * b t x * etaAlpha α (wMoll k t x) =
                (deriv (fun s ↦ χ s x) t + b t x * deriv (fun y ↦ χ t y) x) *
                  etaAlpha α (wMoll k t x) by ring]
            exact mul_nonpos_of_nonpos_of_nonneg
              (coneCutoff_deriv_transport_nonpos (hb_bd t x) t x) (etaAlpha_nonneg hα.le _)
          have hterm2 : B₂ x - A₃ x ≤ L_b * α := by
            dsimp [B₂, A₃]
            rw [show χ t x * deriv (b t) x * etaAlpha α (wMoll k t x) -
                χ t x * deriv (etaAlpha α) (wMoll k t x) * (deriv (b t) x * wMoll k t x) =
                χ t x * deriv (b t) x *
                  (etaAlpha α (wMoll k t x) - wMoll k t x * deriv (etaAlpha α) (wMoll k t x)) by
                  ring]
            calc χ t x * deriv (b t) x *
                  (etaAlpha α (wMoll k t x) - wMoll k t x * deriv (etaAlpha α) (wMoll k t x))
                ≤ |χ t x * deriv (b t) x *
                  (etaAlpha α (wMoll k t x) - wMoll k t x * deriv (etaAlpha α) (wMoll k t x))| :=
                  le_abs_self _
              _ = |χ t x| * |deriv (b t) x| *
                  |etaAlpha α (wMoll k t x) - wMoll k t x * deriv (etaAlpha α) (wMoll k t x)| := by
                  rw [abs_mul, abs_mul]
              _ ≤ 1 * L_b * α := by
                  gcongr
                  · exact abs_le.mpr ⟨by linarith [(coneCutoff_bounds R₀ M_b T t x).1],
                      (coneCutoff_bounds R₀ M_b T t x).2⟩
                  · exact hdb_bd t x
                  · exact abs_etaAlpha_sub_mul_deriv_le hα _
              _ = L_b * α := by ring
          have hterm3 : A₄ x ≤ |ltCommutator (δseq k) b ρFn t x| := by
            dsimp [A₄]
            calc χ t x * deriv (etaAlpha α) (wMoll k t x) * ltCommutator (δseq k) b ρFn t x
                ≤ |χ t x * deriv (etaAlpha α) (wMoll k t x) * ltCommutator (δseq k) b ρFn t x| :=
                  le_abs_self _
              _ = |χ t x| * |deriv (etaAlpha α) (wMoll k t x)| *
                  |ltCommutator (δseq k) b ρFn t x| := by rw [abs_mul, abs_mul]
              _ ≤ 1 * 1 * |ltCommutator (δseq k) b ρFn t x| := by
                  gcongr
                  · exact abs_le.mpr ⟨by linarith [(coneCutoff_bounds R₀ M_b T t x).1],
                      (coneCutoff_bounds R₀ M_b T t x).2⟩
                  · exact abs_deriv_etaAlpha_le_one hα _
              _ = |ltCommutator (δseq k) b ρFn t x| := by ring
          linarith
        refine hmono.trans_eq ?_
        have hc : IntegrableOn (fun _ : ℝ ↦ L_b * α) (Ioc (-R₂) R₂) volume :=
          integrableOn_const measure_Ioc_lt_top.ne
        have hcm : IntegrableOn (fun x ↦ |ltCommutator (δseq k) b ρFn t x|)
            (Ioc (-R₂) R₂) volume := by
          refine (integrableOn_const (C := M_b * K_w + L_b * M + C_f)
            measure_Ioc_lt_top.ne).mono'
            ((hcomm_sm.comp_measurable
              (measurable_const.prodMk measurable_id)).aestronglyMeasurable.restrict)
            (Eventually.of_forall fun y ↦ by rw [Real.norm_eq_abs, abs_abs]; exact hcomm_bd t y)
        rw [integral_add hc hcm, setIntegral_const, smul_eq_mul, Measure.real_def,
          Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith), show R₂ - -R₂ = 2 * R₂ by ring]
        ring
      have hcomm_x_int : ∀ t : ℝ,
          Integrable (fun x ↦ |ltCommutator (δseq k) b ρFn t x|) μx2 := fun t ↦ by
        refine (integrable_const (M_b * K_w + L_b * M + C_f)).mono'
          ((hcomm_sm.comp_measurable
            (measurable_const.prodMk measurable_id)).aestronglyMeasurable.restrict)
          (Eventually.of_forall fun y ↦ by rw [Real.norm_eq_abs, abs_abs]; exact hcomm_bd t y)
      have hcomm_t_sm : StronglyMeasurable
          (fun t ↦ ∫ x in Ioc (-R₂) R₂, |ltCommutator (δseq k) b ρFn t x|) := by
        simpa only [uncurry_apply_pair] using
          (hcomm_sm.integral_prod_right' (ν := μx2))
      have hcomm_t_int_oo :
          IntegrableOn (fun t ↦ ∫ x in Ioc (-R₂) R₂, |ltCommutator (δseq k) b ρFn t x|)
            (Ioo 0 T) volume := by
        refine (integrableOn_const (C := (M_b * K_w + L_b * M + C_f) * (2 * R₂))
          measure_Ioo_lt_top.ne).mono' hcomm_t_sm.aestronglyMeasurable.restrict
          (Eventually.of_forall fun t ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
        have hle := setIntegral_mono_on (hcomm_x_int t)
          (integrableOn_const (C := M_b * K_w + L_b * M + C_f) measure_Ioc_lt_top.ne)
          measurableSet_Ioc fun y _ ↦ hcomm_bd t y
        refine hle.trans_eq ?_
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc,
          ENNReal.toReal_ofReal (by linarith), show R₂ - -R₂ = 2 * R₂ by ring]
        ring
      have hcomm_t_int_oc1 :
          Integrable (fun t ↦ ∫ x in Ioc (-R₂) R₂, |ltCommutator (δseq k) b ρFn t x|) μt1 :=
        (hcomm_t_int_oo.congr_set_ae Ioo_ae_eq_Ioc.symm).mono_set
          (Ioc_subset_Ioc_right ht₁.2.le)
      have h_rhs_t_int : Integrable
          (fun t ↦ L_b * α * (2 * R₂) + ∫ x in Ioc (-R₂) R₂, |ltCommutator (δseq k) b ρFn t x|)
          μt1 := (integrable_const (L_b * α * (2 * R₂))).add hcomm_t_int_oc1
      have houter := integral_mono_ae hH_prod_int.integral_prod_left h_rhs_t_int hslice_le
      refine houter.trans ?_
      rw [integral_add (integrable_const _) hcomm_t_int_oc1, setIntegral_const, smul_eq_mul,
        Measure.real_def, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal ht₁.1.le]
      have hT_le : t₁ * (L_b * α * (2 * R₂)) ≤ T * (L_b * α * (2 * R₂)) :=
        mul_le_mul_of_nonneg_right ht₁.2.le (by positivity)
      have hint_le : ∫ t in Ioc 0 t₁, ∫ x in Ioc (-R₂) R₂, |ltCommutator (δseq k) b ρFn t x| ≤
          ∫ t in Ioo 0 T, ∫ x in Ioc (-R₂) R₂, |ltCommutator (δseq k) b ρFn t x| := by
        rw [← integral_Ioc_eq_integral_Ioo]
        exact setIntegral_mono_set
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp
            ((intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mpr hcomm_t_int_oo))
          (Eventually.of_forall fun t ↦ integral_nonneg fun _ ↦ abs_nonneg _)
          (Eventually.of_forall (Ioc_subset_Ioc_right ht₁.2.le))
      linarith
    have hwBar_slice_0 : ∀ t₁ ∈ Ioo (0 : ℝ) T,
        ∫ x in Ioc (-R₀) R₀, |wBar k t₁ x| ≤
          ∫ t in Ioo (0 : ℝ) T, ∫ x in Ioc (-R₂) R₂, |ltCommutator (δseq k) b ρFn t x| := by
      intro t₁ ht₁
      let αseq (m : ℕ) : ℝ := 1 / ((m : ℝ) + 1)
      have hα_pos : ∀ m : ℕ, 0 < αseq m := fun m ↦ by dsimp [αseq]; positivity
      have h_le_m : ∀ m : ℕ,
          ∫ x in Ioc (-R₀) R₀, |wBar k t₁ x| ≤
            αseq m * (2 * R₀) + T * (L_b * αseq m * (2 * R₂)) +
              ∫ t in Ioo (0 : ℝ) T, ∫ x in Ioc (-R₂) R₂, |ltCommutator (δseq k) b ρFn t x| := by
        intro m
        have hm := hwBar_slice t₁ ht₁ (αseq m) (hα_pos m)
        have hsub_R : Ioc (-R₀) R₀ ⊆ Ioc (-R₂) R₂ :=
          Ioc_subset_Ioc (by dsimp [R₂]; linarith [mul_nonneg hMb hT.le])
            (by dsimp [R₂]; linarith [mul_nonneg hMb hT.le])
        have hχ_int : IntegrableOn (fun x ↦ χ t₁ x * etaAlpha (αseq m) (wBar k t₁ x))
            (Ioc (-R₂) R₂) volume := by
          have hm_χ : Measurable (fun x ↦ χ t₁ x * etaAlpha (αseq m) (wBar k t₁ x)) :=
            ((contDiff_coneCutoff R₀ M_b T).continuous.measurable.comp
              (measurable_const.prodMk measurable_id)).mul
              ((contDiff_etaAlpha (hα_pos m)).continuous.measurable.comp
                ((hwBar_meas k).comp (measurable_const.prodMk measurable_id)))
          refine (integrableOn_const (C := M) measure_Ioc_lt_top.ne).mono'
            hm_χ.aestronglyMeasurable.restrict (Eventually.of_forall fun x ↦ ?_)
          rw [Real.norm_eq_abs, abs_mul]
          have h1 : |χ t₁ x| ≤ 1 := abs_le.mpr
            ⟨by linarith [(coneCutoff_bounds R₀ M_b T t₁ x).1],
             (coneCutoff_bounds R₀ M_b T t₁ x).2⟩
          have h2 : |etaAlpha (αseq m) (wBar k t₁ x)| ≤ M :=
            (abs_etaAlpha_le (hα_pos m) _).trans
              (hwBar_bd k t₁ (Ioo_subset_Icc_self ht₁) x)
          exact (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one).trans_eq (one_mul M)
        have hw_int_R₀ : IntegrableOn (fun x ↦ |wBar k t₁ x|) (Ioc (-R₀) R₀) volume := by
          have hm_w : Measurable (fun x ↦ |wBar k t₁ x|) :=
            continuous_abs.measurable.comp
              ((hwBar_meas k).comp (measurable_const.prodMk measurable_id))
          refine (integrableOn_const (C := M) measure_Ioc_lt_top.ne).mono'
            hm_w.aestronglyMeasurable.restrict (Eventually.of_forall fun x ↦ ?_)
          rw [Real.norm_eq_abs, abs_abs]
          exact hwBar_bd k t₁ (Ioo_subset_Icc_self ht₁) x
        have hle1 : ∫ x in Ioc (-R₀) R₀, (|wBar k t₁ x| - αseq m) ≤
            ∫ x in Ioc (-R₀) R₀, χ t₁ x * etaAlpha (αseq m) (wBar k t₁ x) := by
          refine setIntegral_mono_on (hw_int_R₀.sub (integrableOn_const measure_Ioc_lt_top.ne))
            (hχ_int.mono_set hsub_R) measurableSet_Ioc fun x hx ↦ ?_
          have hx_abs : |x| ≤ R₀ := abs_le.mpr ⟨hx.1.le, hx.2⟩
          have hχ1 : χ t₁ x = 1 := coneCutoff_eq_one hMb ht₁.2.le hx_abs
          rw [hχ1, one_mul]
          exact abs_sub_le_etaAlpha (αseq m) (wBar k t₁ x)
        have hle2 : ∫ x in Ioc (-R₀) R₀, χ t₁ x * etaAlpha (αseq m) (wBar k t₁ x) ≤
            ∫ x in Ioc (-R₂) R₂, χ t₁ x * etaAlpha (αseq m) (wBar k t₁ x) :=
          setIntegral_mono_set hχ_int (Eventually.of_forall fun x ↦
            mul_nonneg (coneCutoff_bounds R₀ M_b T t₁ x).1 (etaAlpha_nonneg (hα_pos m).le _))
            (Eventually.of_forall hsub_R)
        rw [integral_sub hw_int_R₀ (integrableOn_const measure_Ioc_lt_top.ne),
          setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc,
          ENNReal.toReal_ofReal (by linarith), show R₀ - -R₀ = 2 * R₀ by ring] at hle1
        linarith
      have hα_lim : Tendsto αseq atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      have hrhs_lim : Tendsto (fun m : ℕ ↦ αseq m * (2 * R₀) + T * (L_b * αseq m * (2 * R₂)) +
          ∫ t in Ioo (0 : ℝ) T, ∫ x in Ioc (-R₂) R₂, |ltCommutator (δseq k) b ρFn t x|)
          atTop
          (𝓝 (0 * (2 * R₀) + T * (L_b * 0 * (2 * R₂)) +
            ∫ t in Ioo (0 : ℝ) T, ∫ x in Ioc (-R₂) R₂, |ltCommutator (δseq k) b ρFn t x|)) :=
        ((hα_lim.mul_const _).add
          (tendsto_const_nhds.mul ((tendsto_const_nhds.mul hα_lim).mul_const _))).add
          tendsto_const_nhds
      simp only [zero_mul, mul_zero, zero_add] at hrhs_lim
      exact le_of_tendsto_of_tendsto tendsto_const_nhds hrhs_lim (Eventually.of_forall h_le_m)
    let μt0 : Measure ℝ := volume.restrict (Ioo (0 : ℝ) T)
    let μx0 : Measure ℝ := volume.restrict (Ioc (-R₀) R₀)
    have : IsFiniteMeasure μt0 := ⟨by simp [μt0]⟩
    have : IsFiniteMeasure μx0 := ⟨by simp [μx0]⟩
    have hm_w : Integrable (uncurry fun t x ↦ |wMoll k t x|) (μt0.prod μx0) :=
      (integrable_const M).mono'
        (continuous_abs.comp_stronglyMeasurable (hw_sm k)).aestronglyMeasurable
        (Eventually.of_forall fun p ↦ by
          dsimp only [uncurry]; rw [Real.norm_eq_abs, abs_abs]; exact hw_bd k p.1 p.2)
    have hm_wBar : Integrable (uncurry fun t x ↦ |wBar k t x|) (μt0.prod μx0) := by
      refine (integrable_const M).mono'
        (continuous_abs.measurable.comp (hwBar_meas k)).aestronglyMeasurable ?_
      have h1 : ∀ᵐ p : ℝ × ℝ ∂(μt0.prod μx0), p.1 ∈ Ioo 0 T :=
        (Measure.quasiMeasurePreserving_fst (μ := μt0) (ν := μx0)).ae
          (ae_restrict_mem measurableSet_Ioo)
      filter_upwards [h1] with p hp
      dsimp only [uncurry]; rw [Real.norm_eq_abs, abs_abs]
      exact hwBar_bd k p.1 (Ioo_subset_Icc_self hp) p.2
    have heq_swap : ∫ t₁ in Ioo (0 : ℝ) T, ∫ x in Ioc (-R₀) R₀, |wMoll k t₁ x| =
        ∫ t₁ in Ioo (0 : ℝ) T, ∫ x in Ioc (-R₀) R₀, |wBar k t₁ x| := by
      change ∫ t₁, ∫ x, |wMoll k t₁ x| ∂μx0 ∂μt0 = ∫ t₁, ∫ x, |wBar k t₁ x| ∂μx0 ∂μt0
      rw [integral_integral_swap hm_w, integral_integral_swap hm_wBar]
      refine setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
      refine integral_congr_ae ?_
      filter_upwards [hw_ae_wBar k x] with t ht
      rw [ht]
    rw [heq_swap]
    have hle_out : ∫ t₁ in Ioo (0 : ℝ) T, ∫ x in Ioc (-R₀) R₀, |wBar k t₁ x| ≤
        ∫ _ in Ioo (0 : ℝ) T,
          ∫ t in Ioo (0 : ℝ) T, ∫ x in Ioc (-R₂) R₂, |ltCommutator (δseq k) b ρFn t x| :=
      integral_mono_ae hm_wBar.integral_prod_left (integrable_const _)
        (ae_restrict_of_forall_mem measurableSet_Ioo hwBar_slice_0)
    refine hle_out.trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo,
      sub_zero, ENNReal.toReal_ofReal hT.le]
  have hρFn_zero : ∫ t in Ioo (0 : ℝ) T, ∫ x in Ioc (-R₀) R₀, |ρFn t x| = 0 := by
    refine le_antisymm ?_ (integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
    have h_le_k : ∀ k : ℕ,
        ∫ t in Ioo (0 : ℝ) T, ∫ x in Ioc (-R₀) R₀, |ρFn t x| ≤
          (∫ t in Ioo (0 : ℝ) T, ∫ x in Ioc (-R₀) R₀, |wMoll k t x - ρFn t x|) +
          T * ∫ t in Ioo (0 : ℝ) T, ∫ x in Ioc (-R₂) R₂,
            |ltCommutator (δseq k) b ρFn t x| := by
      intro k
      let μt0 : Measure ℝ := volume.restrict (Ioo (0 : ℝ) T)
      let μx0 : Measure ℝ := volume.restrict (Ioc (-R₀) R₀)
      have : IsFiniteMeasure μt0 := ⟨by simp [μt0]⟩
      have : IsFiniteMeasure μx0 := ⟨by simp [μx0]⟩
      have hρFn_int : Integrable (uncurry fun t x ↦ |ρFn t x|) (μt0.prod μx0) :=
        (integrable_const M).mono'
          (continuous_abs.measurable.comp hρFn_meas).aestronglyMeasurable
          (Eventually.of_forall fun p ↦ by
            dsimp only [uncurry]; rw [Real.norm_eq_abs, abs_abs]; exact hρFn_bd p.1 p.2)
      have hdiff_int : Integrable (uncurry fun t x ↦ |wMoll k t x - ρFn t x|) (μt0.prod μx0) :=
        (integrable_const (2 * M)).mono'
          (continuous_abs.comp_stronglyMeasurable
            ((hw_sm k).sub hρFn_meas.stronglyMeasurable)).aestronglyMeasurable
          (Eventually.of_forall fun p ↦ by
            dsimp only [uncurry]; rw [Real.norm_eq_abs, abs_abs]
            calc |wMoll k p.1 p.2 - ρFn p.1 p.2| ≤ |wMoll k p.1 p.2| + |ρFn p.1 p.2| := abs_sub _ _
              _ ≤ M + M := add_le_add (hw_bd k p.1 p.2) (hρFn_bd p.1 p.2)
              _ = 2 * M := by ring)
      have hw_int : Integrable (uncurry fun t x ↦ |wMoll k t x|) (μt0.prod μx0) :=
        (integrable_const M).mono'
          (continuous_abs.comp_stronglyMeasurable (hw_sm k)).aestronglyMeasurable
          (Eventually.of_forall fun p ↦ by
            dsimp only [uncurry]; rw [Real.norm_eq_abs, abs_abs]; exact hw_bd k p.1 p.2)
      have htri_int : ∫ t in Ioo (0 : ℝ) T, ∫ x in Ioc (-R₀) R₀, |ρFn t x| ≤
          (∫ t in Ioo (0 : ℝ) T, ∫ x in Ioc (-R₀) R₀, |wMoll k t x - ρFn t x|) +
          (∫ t in Ioo (0 : ℝ) T, ∫ x in Ioc (-R₀) R₀, |wMoll k t x|) := by
        have hρ_int_t : Integrable (fun t ↦ ∫ x, |ρFn t x| ∂μx0) μt0 :=
          hρFn_int.integral_prod_left
        have hdiff_int_t : Integrable (fun t ↦ ∫ x, |wMoll k t x - ρFn t x| ∂μx0) μt0 :=
          hdiff_int.integral_prod_left
        have hw_int_t : Integrable (fun t ↦ ∫ x, |wMoll k t x| ∂μx0) μt0 :=
          hw_int.integral_prod_left
        change ∫ t, ∫ x, |ρFn t x| ∂μx0 ∂μt0 ≤
          (∫ t, ∫ x, |wMoll k t x - ρFn t x| ∂μx0 ∂μt0) + ∫ t, ∫ x, |wMoll k t x| ∂μx0 ∂μt0
        rw [← integral_add hdiff_int_t hw_int_t]
        refine integral_mono hρ_int_t (hdiff_int_t.add hw_int_t) fun t ↦ ?_
        dsimp only [Pi.add_apply]
        have hx1 : Integrable (fun x ↦ |ρFn t x|) μx0 :=
          (integrable_const M).mono'
            (continuous_abs.measurable.comp
              (hρFn_meas.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
            (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs, abs_abs]; exact hρFn_bd t x)
        have hx2 : Integrable (fun x ↦ |wMoll k t x - ρFn t x|) μx0 :=
          (integrable_const (2 * M)).mono'
            ((continuous_abs.comp_stronglyMeasurable
              ((hw_sm k).sub hρFn_meas.stronglyMeasurable)).comp_measurable
              (measurable_const.prodMk measurable_id)).aestronglyMeasurable
            (Eventually.of_forall fun x ↦ by
              rw [Real.norm_eq_abs, abs_abs]
              calc |wMoll k t x - ρFn t x| ≤ |wMoll k t x| + |ρFn t x| := abs_sub _ _
                _ ≤ M + M := add_le_add (hw_bd k t x) (hρFn_bd t x)
                _ = 2 * M := by ring)
        have hx3 : Integrable (fun x ↦ |wMoll k t x|) μx0 :=
          (integrable_const M).mono'
            ((continuous_abs.comp_stronglyMeasurable (hw_sm k)).comp_measurable
              (measurable_const.prodMk measurable_id)).aestronglyMeasurable
            (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs, abs_abs]; exact hw_bd k t x)
        rw [← integral_add hx2 hx3]
        refine integral_mono hx1 (hx2.add hx3) fun x ↦ ?_
        dsimp only [Pi.add_apply]
        calc |ρFn t x| = |wMoll k t x - (wMoll k t x - ρFn t x)| := by ring_nf
          _ ≤ |wMoll k t x| + |wMoll k t x - ρFn t x| := abs_sub _ _
          _ = |wMoll k t x - ρFn t x| + |wMoll k t x| := add_comm _ _
      linarith [hmain_bound k]
    have htend1 : Tendsto (fun k : ℕ ↦
        ∫ t in Ioo (0 : ℝ) T, ∫ x in Ioc (-R₀) R₀, |wMoll k t x - ρFn t x|) atTop (𝓝 0) :=
      ltConv_l1_tendsto hT hR₀ hM_nn hρFn_meas hρFn_bd
    have htend2 : Tendsto (fun k : ℕ ↦
        T * ∫ t in Ioo (0 : ℝ) T, ∫ x in Ioc (-R₂) R₂, |ltCommutator (δseq k) b ρFn t x|)
        atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul
        (linearTransport_commutator_l1_tendsto hT hR₂_pos hM_nn hLb hb_cont hb_lip hρFn_meas
          hρFn_bd)
    exact le_of_tendsto_of_tendsto tendsto_const_nhds
      (by simpa only [add_zero] using htend1.add htend2)
      (Eventually.of_forall h_le_k)
  refine (setIntegral_congr_ae measurableSet_Ioo ?_).trans hρFn_zero
  filter_upwards [ae_imp_of_ae_restrict hρ_slice_Ioo] with t ht_fn ht
  exact setIntegral_congr_ae measurableSet_Ioc ((ht_fn ht).mono fun x hx _ ↦ congrArg abs hx)

/-- **Friedrichs commutator uniqueness for linear transport**: a bounded measurable solution `ρ`
of the homogeneous distributional transport equation `∂_t ρ + ∂_x (b ρ) = 0` on `[0, T) × ℝ` with
initial value `0` vanishes almost everywhere on `(0, T) × ℝ`, provided `b` is jointly continuous,
bounded, and uniformly spatially Lipschitz. -/
theorem linearTransport_ae_eq_zero {T : ℝ} (hT : 0 < T)
    {b : ℝ → ℝ → ℝ} (hb_cont : Continuous (uncurry b))
    {M_b L_b : ℝ} (hb_bd : ∀ t x : ℝ, |b t x| ≤ M_b) (hLb : 0 ≤ L_b)
    (hb_lip : ∀ t x₁ x₂ : ℝ, |b t x₁ - b t x₂| ≤ L_b * |x₁ - x₂|)
    {ρ : ℝ → ℝ → ℝ}
    (hρ_meas : AEStronglyMeasurable (uncurry ρ) (volume.restrict (Ici (0 : ℝ) ×ˢ univ)))
    {M_ρ : ℝ} (hρ_bd : ∀ᵐ p ∂(volume.restrict (Icc (0 : ℝ) T ×ˢ univ)), |ρ p.1 p.2| ≤ M_ρ)
    (hρ_weak : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Iio T ×ˢ univ →
      (∫ t in Ioi (0 : ℝ), ∫ x : ℝ, ρ t x *
        (deriv (fun s ↦ φ (s, x)) t + b t x * deriv (fun y ↦ φ (t, y)) x)) = 0) :
    ∀ᵐ p ∂(volume.restrict (Ioo (0 : ℝ) T ×ˢ univ)), ρ p.1 p.2 = 0 := by
  have hcone_zero : ∀ n : ℕ,
      ∀ᵐ p ∂(volume.restrict (Ioo (0 : ℝ) T ×ˢ Ioc (-((n : ℝ) + 1)) ((n : ℝ) + 1))),
        ρ p.1 p.2 = 0 := by
    intro n
    let R₀ : ℝ := (n : ℝ) + 1
    have hR₀ : 0 < R₀ := by positivity
    have hint0 := linearTransport_cone_integral_zero hT hb_cont hb_bd hLb hb_lip hρ_meas hρ_bd
      hρ_weak hR₀
    let μt : Measure ℝ := volume.restrict (Ioo (0 : ℝ) T)
    let μx : Measure ℝ := volume.restrict (Ioc (-R₀) R₀)
    have : IsFiniteMeasure μt := ⟨by simp [μt]⟩
    have : IsFiniteMeasure μx := ⟨by simp [μx]⟩
    have hprod_vol : (volume : Measure (ℝ × ℝ)).restrict (Ioo (0 : ℝ) T ×ˢ Ioc (-R₀) R₀) =
        μt.prod μx := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    have hsub_prod : Ioo (0 : ℝ) T ×ˢ Ioc (-R₀) R₀ ⊆ Ici (0 : ℝ) ×ˢ univ :=
      prod_mono (Ioo_subset_Icc_self.trans Icc_subset_Ici_self) (subset_univ _)
    have hsub_cc : Ioo (0 : ℝ) T ×ˢ Ioc (-R₀) R₀ ⊆ Icc (0 : ℝ) T ×ˢ univ :=
      prod_mono Ioo_subset_Icc_self (subset_univ _)
    have hmeas_abs : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ |ρ p.1 p.2|) (μt.prod μx) :=
      continuous_abs.comp_aestronglyMeasurable
        (hprod_vol ▸ hρ_meas.mono_measure (Measure.restrict_mono hsub_prod le_rfl))
    have hint_prod : Integrable (fun p : ℝ × ℝ ↦ |ρ p.1 p.2|) (μt.prod μx) := by
      refine (integrable_const (max M_ρ 0)).mono' hmeas_abs ?_
      have hbd_sub := ae_restrict_of_ae_restrict_of_subset hsub_cc hρ_bd
      rw [hprod_vol] at hbd_sub
      filter_upwards [hbd_sub] with p hp
      rw [Real.norm_eq_abs, abs_abs]
      exact hp.trans (le_max_left _ _)
    have hprod_eq0 : ∫ p : ℝ × ℝ, |ρ p.1 p.2| ∂(μt.prod μx) = 0 := by
      rw [integral_prod _ hint_prod]
      exact hint0
    have hae_0 : (fun p : ℝ × ℝ ↦ |ρ p.1 p.2|) =ᵐ[μt.prod μx] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ abs_nonneg _)
        hint_prod).mp hprod_eq0
    rw [hprod_vol]
    filter_upwards [hae_0] with p hp
    exact abs_eq_zero.mp hp
  have hcov : (⋃ n : ℕ, Ioo (0 : ℝ) T ×ˢ Ioc (-((n : ℝ) + 1)) ((n : ℝ) + 1)) =
      Ioo (0 : ℝ) T ×ˢ (univ : Set ℝ) := by
    ext ⟨t, x⟩
    simp only [mem_iUnion, mem_prod, mem_univ, and_true]
    constructor
    · rintro ⟨_, ht, _⟩; exact ht
    · intro ht
      obtain ⟨n, hn⟩ := exists_nat_gt |x|
      exact ⟨n, ht, ⟨by linarith [neg_le_abs x], (le_abs_self x).trans (by linarith)⟩⟩
  rw [← hcov, ae_restrict_iUnion_iff]
  exact hcone_zero

/-- Slicewise consequence of `linearTransport_ae_eq_zero`: `ρ t =ᵐ[volume] 0` for a.e.
`t ∈ (0, T)`. -/
theorem linearTransport_ae_eq_zero_slices {T : ℝ} (hT : 0 < T)
    {b : ℝ → ℝ → ℝ} (hb_cont : Continuous (uncurry b))
    {M_b L_b : ℝ} (hb_bd : ∀ t x : ℝ, |b t x| ≤ M_b) (hLb : 0 ≤ L_b)
    (hb_lip : ∀ t x₁ x₂ : ℝ, |b t x₁ - b t x₂| ≤ L_b * |x₁ - x₂|)
    {ρ : ℝ → ℝ → ℝ}
    (hρ_meas : AEStronglyMeasurable (uncurry ρ) (volume.restrict (Ici (0 : ℝ) ×ˢ univ)))
    {M_ρ : ℝ} (hρ_bd : ∀ᵐ p ∂(volume.restrict (Icc (0 : ℝ) T ×ˢ univ)), |ρ p.1 p.2| ≤ M_ρ)
    (hρ_weak : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Iio T ×ˢ univ →
      (∫ t in Ioi (0 : ℝ), ∫ x : ℝ, ρ t x *
        (deriv (fun s ↦ φ (s, x)) t + b t x * deriv (fun y ↦ φ (t, y)) x)) = 0) :
    ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) T)), ρ t =ᵐ[volume] 0 := by
  have hae := linearTransport_ae_eq_zero hT hb_cont hb_bd hLb hb_lip hρ_meas hρ_bd hρ_weak
  have hvol : (volume : Measure (ℝ × ℝ)).restrict (Ioo (0 : ℝ) T ×ˢ univ) =
      ((volume : Measure ℝ).restrict (Ioo (0 : ℝ) T)).prod (volume : Measure ℝ) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  exact Measure.ae_ae_of_ae_prod (hvol ▸ hae)

end LinearTransportTheorem

end Papers.arxiv_2311_14528
