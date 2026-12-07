module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga S. Rozanova, "On the solution of the
   Kolmogorov-Feller equation arising in the model of biological evolution", arXiv:2305.16010
   (v2), https://arxiv.org/abs/2305.16010v2. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_16010.GreenFunction
public import Papers.arxiv_2305_16010.ExamplesAndHyperbolic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Cauchy Problem Representation, Measure Pairing, Laplace Transform, and Regular-Part Bounds

This module formalizes the Cauchy problem representation Eq. (3) and core
analytical properties of `cauchySol` from Olga S. Rozanova, *"On the solution of the
Kolmogorov-Feller equation arising in the model of biological evolution"*, `arXiv:2305.16010v2`
(`Vestnik_eng.tex`, lines 135–163 and 218), proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* Representation `cauchySol_eq_sing_add_full_integral`, pairing with `greenMeasure`
  (`integral_cauchySol_mul_eq_greenMeasure`), initial data recovery `cauchySol_zero_time`, and
  full-line zero-time measure Laplace transform `measureLaplaceTransform_greenMeasure_zero_time`.
* Nonnegativity (`cauchySol_nonneg`), exponential integrability
  (`integrableOn_cauchySol_exp_neg_mul`, `integrableOn_cauchySol`), explicit Laplace transform
  (`laplaceTransform_cauchySol`), Laplace PDE (`laplaceTransform_cauchySol_pde`), and mass
  conservation (`integral_cauchySol`, `integral_cauchySol_eq_one`).
* Convolution form `cauchySolReg_eq_exp_mul_conv`, continuity and uniform bound for `cauchySolReg`
  (`continuousOn_cauchySolReg`, `abs_cauchySolReg_le`), and zero-flux boundary condition
  (`tendsto_mul_cauchySol_nhdsWithin_zero`).

Classical PDE solvability (`solvesKF_cauchySol`) and Section 3 discontinuity / closed-form results
are split into `Papers.arxiv_2305_16010.CauchyClassical` and
`Papers.arxiv_2305_16010.CauchyExamples`.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_16010

open MeasureTheory Filter Set Topology ProbabilityTheory
open scoped Real ENNReal ContDiff Interval

/-! ### 1. Green's Representation, Measure Pairing, and Initial Data -/

private lemma measurable_greenRegKernel (p : KFRates) {t : ℝ} (ht : 0 ≤ t) :
    Measurable (greenRegKernel p t) := by
  have heq : greenRegKernel p t = Set.piecewise (Ici 0) (greenRegKernel p t) (fun _ ↦ 0) := by
    ext u; by_cases hu : 0 ≤ u
    · simp [Set.piecewise, hu]
    · simp [Set.piecewise, hu, greenRegKernel_of_neg p t (not_le.mp hu)]
  rw [heq]
  exact ContinuousOn.measurable_piecewise (continuousOn_greenRegKernel_space p ht)
    continuousOn_const measurableSet_Ici

private lemma measurable_greenReg (p : KFRates) {t : ℝ} (ht : 0 ≤ t) :
    Measurable (fun q : ℝ × ℝ ↦ greenReg p t q.1 q.2) := by
  have heq : (fun q : ℝ × ℝ ↦ greenReg p t q.1 q.2) =
      fun q ↦ greenRegKernel p t (q.1 - q.2 * Real.exp (-(p.β * t))) :=
    funext fun _ ↦ by rw [greenReg_def, shiftedCoord_apply]
  rw [heq]
  exact (measurable_greenRegKernel p ht).comp
    (measurable_fst.sub (measurable_snd.mul measurable_const))

private lemma greenReg_le_const (p : KFRates) {t : ℝ} (ht : 0 ≤ t) :
    ∃ C > 0, ∀ x y : ℝ, 0 ≤ greenReg p t x y ∧ greenReg p t x y ≤ C := by
  obtain ⟨C, hC, hbd⟩ := abs_greenRegKernel_le_exp_half p ht le_rfl
  refine ⟨C, hC, fun x y ↦ ⟨greenReg_nonneg p ht x y, ?_⟩⟩
  rw [greenReg_def]; by_cases hu : 0 ≤ shiftedCoord p.β t x y
  · exact ((le_abs_self _).trans (hbd t ⟨le_rfl, le_rfl⟩ _ hu)).trans
      (mul_le_of_le_one_right hC.le (Real.exp_le_one_iff.mpr (by nlinarith [p.k_pos])))
  · rw [greenRegKernel_of_neg p t (not_le.mp hu)]; exact hC.le

private lemma greenReg_eq_zero_of_lt (p : KFRates) {t x y : ℝ}
    (hy : x * Real.exp (p.β * t) < y) : greenReg p t x y = 0 := by
  rw [greenReg_def]; refine greenRegKernel_of_neg p t ?_; rw [shiftedCoord_apply]
  have h1 := mul_lt_mul_of_pos_right hy (Real.exp_pos (-(p.β * t)))
  rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at h1; linarith

private lemma integral_greenReg_le_one (p : KFRates) {t : ℝ} (ht : 0 ≤ t) {y : ℝ}
    (hy : 0 ≤ y) : ∫ x in Ioi (0 : ℝ), greenReg p t x y ≤ 1 := by
  have hlap := laplaceTransform_greenReg p ht hy (w := 0) (by linarith [p.k_pos])
  rw [laplaceTransform_def] at hlap
  simp only [zero_mul, neg_zero, Real.exp_zero, smul_eq_mul, one_mul, zero_add,
    div_self p.k_pos.ne', Real.one_rpow] at hlap
  have hsing : 0 < greenSingAmp p t := by rw [greenSingAmp_def]; exact Real.exp_pos _
  linarith

private lemma cauchySolReg_eq_full_integral (p : KFRates) (φ : ℝ → ℝ) {t x : ℝ} (hx : 0 ≤ x) :
    cauchySolReg p φ t x = ∫ y in Ioi (0 : ℝ), greenReg p t x y * φ y := by
  rw [cauchySolReg_def, ite_eq_left_iff.mpr fun h ↦ absurd hx h,
    ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioi]
  congr 1; ext y; by_cases hy0 : 0 < y
  · rw [Set.indicator_of_mem (mem_Ioi.mpr hy0)]
    by_cases hyY : y ≤ x * Real.exp (p.β * t)
    · rw [Set.indicator_of_mem (mem_Ioc.mpr ⟨hy0, hyY⟩)]
    · rw [Set.indicator_of_notMem (fun (h : y ∈ Ioc 0 _) ↦ hyY h.2),
        greenReg_eq_zero_of_lt p (not_le.mp hyY), zero_mul]
  · rw [Set.indicator_of_notMem (fun (h : y ∈ Ioc 0 _) ↦ hy0 h.1), Set.indicator_of_notMem hy0]

/-- Green's representation Eq. (3) (`\label{conv}`, `Vestnik_eng.tex`, lines 153–160) writing
`cauchySol p φ t x` as the propagated singular part plus the full `(0, ∞)` integral against
`greenReg p t x`. -/
theorem cauchySol_eq_sing_add_full_integral (p : KFRates) {φ : ℝ → ℝ}
    (_hφ : IntegrableOn φ (Ioi 0)) {t x : ℝ} (_ht : 0 ≤ t) (hx : 0 ≤ x) :
    cauchySol p φ t x =
      cauchySolSing p φ t x + ∫ y in Ioi (0 : ℝ), greenReg p t x y * φ y := by
  rw [cauchySol_def, cauchySolReg_eq_full_integral p φ hx]

private lemma integrableOn_comp_mul_exp (φ : ℝ → ℝ) (hφ : IntegrableOn φ (Ioi 0)) (a : ℝ) :
    IntegrableOn (fun x ↦ φ (x * Real.exp a)) (Ioi 0) := by
  rw [← integrable_indicator_iff measurableSet_Ioi] at hφ ⊢
  have heq : Set.indicator (Ioi (0 : ℝ)) (fun x ↦ φ (x * Real.exp a)) =
      fun x ↦ Set.indicator (Ioi (0 : ℝ)) φ (x * Real.exp a) := by
    ext x; by_cases hx : 0 < x
    · rw [Set.indicator_of_mem (mem_Ioi.mpr hx),
        Set.indicator_of_mem (mem_Ioi.mpr (mul_pos hx (Real.exp_pos a)))]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem
        (fun h ↦ hx (pos_of_mul_pos_left h (Real.exp_pos a).le))]
  rw [heq]; exact hφ.comp_mul_right' (Real.exp_pos a).ne'

private lemma greenReg_prod_integrable (p : KFRates) {φ ψ : ℝ → ℝ}
    (hφ : IntegrableOn φ (Ioi 0)) (hψ_meas : AEStronglyMeasurable ψ volume)
    (hψ_bd : ∃ M, ∀ x ≥ 0, |ψ x| ≤ M) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun q : ℝ × ℝ ↦ ψ q.2 * greenReg p t q.2 q.1 * φ q.1)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  obtain ⟨M, hM⟩ := hψ_bd
  have hM0 : 0 ≤ M := (abs_nonneg (ψ 0)).trans (hM 0 le_rfl)
  let μ := volume.restrict (Ioi (0 : ℝ))
  let G : ℝ × ℝ → ℝ := fun q ↦ ψ q.2 * greenReg p t q.2 q.1 * φ q.1
  have hG_meas : AEStronglyMeasurable G (μ.prod μ) :=
    ((hψ_meas.restrict.comp_snd).mul ((measurable_greenReg p ht).comp
      measurable_swap).aestronglyMeasurable).mul hφ.aestronglyMeasurable.comp_fst
  have hpt_bd : ∀ y : ℝ, ∀ᵐ x ∂μ, ‖G (y, x)‖ ≤ (M * |φ y|) * greenReg p t x y := fun y ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    dsimp only [G]; rw [Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (greenReg_nonneg p ht x y)]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hM x hx.le)
      (greenReg_nonneg p ht x y)) (abs_nonneg (φ y))).trans_eq (by ring)
  have hslice_int : ∀ y : ℝ, Integrable (fun x ↦ G (y, x)) μ := fun y ↦
    Integrable.mono' ((integrable_greenReg p ht y).integrableOn.const_mul (M * |φ y|))
      ((hψ_meas.restrict.mul ((measurable_greenReg p ht).comp
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable.restrict).mul_const (φ y))
      (hpt_bd y)
  refine (integrable_prod_iff hG_meas).mpr ⟨Eventually.of_forall hslice_int,
    Integrable.mono' (hφ.norm.const_mul M)
      (AEStronglyMeasurable.integral_prod_right' hG_meas.norm) ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  calc ∫ x in Ioi (0 : ℝ), ‖G (y, x)‖
      ≤ ∫ x in Ioi (0 : ℝ), (M * |φ y|) * greenReg p t x y := integral_mono_ae
        (hslice_int y).norm ((integrable_greenReg p ht y).integrableOn.const_mul _) (hpt_bd y)
    _ = M * |φ y| * ∫ x in Ioi (0 : ℝ), greenReg p t x y := integral_const_mul ..
    _ ≤ M * |φ y| * 1 := mul_le_mul_of_nonneg_left (integral_greenReg_le_one p ht hy.le)
        (mul_nonneg hM0 (abs_nonneg _))
    _ = M * ‖φ y‖ := by rw [mul_one, Real.norm_eq_abs]

private lemma integrableOn_mul_cauchySol (p : KFRates) {φ ψ : ℝ → ℝ}
    (hφ : IntegrableOn φ (Ioi 0)) (hψ_meas : AEStronglyMeasurable ψ volume)
    (hψ_bd : ∃ M, ∀ x ≥ 0, |ψ x| ≤ M) {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (fun x ↦ ψ x * cauchySolSing p φ t x) (Ioi 0) ∧
      IntegrableOn (fun x ↦ ψ x * cauchySolReg p φ t x) (Ioi 0) := by
  obtain ⟨M, hM⟩ := hψ_bd
  refine ⟨?_, ?_⟩
  · have hcomp : IntegrableOn (fun x ↦ Real.exp ((1 - p.α) * p.β * t) *
        (ψ x * φ (x * Real.exp (p.β * t)))) (Ioi 0) := by
      refine (Integrable.bdd_mul (c := M) (integrableOn_comp_mul_exp φ hφ (p.β * t))
        hψ_meas.restrict ?_).const_mul _
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
      rw [Real.norm_eq_abs]; exact hM x hx.le
    refine IntegrableOn.congr_fun hcomp (fun x (hx : 0 < x) ↦ ?_) measurableSet_Ioi
    rw [cauchySolSing_def, ite_eq_left_iff.mpr fun h ↦ absurd hx.le h]; ring
  · refine IntegrableOn.congr_fun
      (greenReg_prod_integrable p hφ hψ_meas ⟨M, hM⟩ ht).integral_prod_right
      (fun x (hx : 0 < x) ↦ ?_) measurableSet_Ioi
    dsimp only; rw [cauchySolReg_eq_full_integral p φ hx.le, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring

private lemma integral_greenMeasure_eq (p : KFRates) {ψ : ℝ → ℝ}
    (hψ_meas : AEStronglyMeasurable ψ volume) (hψ_bd : ∃ M, ∀ x ≥ 0, |ψ x| ≤ M)
    {t y : ℝ} (ht : 0 ≤ t) (hy : 0 < y) :
    ∫ x, ψ x ∂greenMeasure p t y =
      greenSingAmp p t * ψ (y * Real.exp (-(p.β * t))) +
        ∫ x in Ioi (0 : ℝ), ψ x * greenReg p t x y := by
  obtain ⟨M, hM⟩ := hψ_bd
  set μ₁ : Measure ℝ := ENNReal.ofReal (greenSingAmp p t) •
    Measure.dirac (y * Real.exp (-(p.β * t)))
  set μ₂ : Measure ℝ := volume.withDensity (fun x ↦ ENNReal.ofReal (greenReg p t x y))
  have hsing_nn : 0 ≤ greenSingAmp p t := by rw [greenSingAmp_def]; exact (Real.exp_pos _).le
  have hgm : Measurable (fun x : ℝ ↦ greenReg p t x y) :=
    (measurable_greenReg p ht).comp (measurable_id.prodMk measurable_const)
  have haem_g : AEMeasurable (fun x ↦ ENNReal.ofReal (greenReg p t x y)) volume :=
    ENNReal.measurable_ofReal.comp_aemeasurable hgm.aemeasurable
  have hzero_le : ∀ {x : ℝ}, ¬ 0 < x → greenReg p t x y = 0 := fun {x} hx ↦
    greenReg_eq_zero_of_lt p (lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hx)
      (Real.exp_pos _).le) hy)
  have hint_prod : Integrable (fun x ↦ greenReg p t x y * ψ x) volume := by
    have hsupp : (fun x ↦ greenReg p t x y * ψ x) =
        Set.indicator (Ioi (0 : ℝ)) (fun x ↦ greenReg p t x y * ψ x) := by
      ext x; by_cases hx : 0 < x
      · rw [Set.indicator_of_mem (mem_Ioi.mpr hx)]
      · rw [Set.indicator_of_notMem hx, hzero_le hx, zero_mul]
    rw [hsupp, integrable_indicator_iff measurableSet_Ioi]
    refine Integrable.mono' ((integrable_greenReg p ht y).integrableOn.const_mul M)
      (hgm.aestronglyMeasurable.restrict.mul hψ_meas.restrict) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (greenReg_nonneg p ht x y)]
    exact (mul_le_mul_of_nonneg_left (hM x hx.le) (greenReg_nonneg p ht x y)).trans_eq (by ring)
  have hint_μ₂ : Integrable ψ μ₂ :=
    (integrable_withDensity_iff_integrable_smul₀' haem_g
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).mpr
      (hint_prod.congr (Eventually.of_forall fun x ↦ by
        simp only [ENNReal.toReal_ofReal (greenReg_nonneg p ht x y), smul_eq_mul]))
  rw [greenMeasure_def]; change ∫ x, ψ x ∂(μ₁ + μ₂) = _
  rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
    hint_μ₂]
  have h1 : ∫ x, ψ x ∂μ₁ = greenSingAmp p t * ψ (y * Real.exp (-(p.β * t))) := by
    dsimp only [μ₁]; rw [integral_smul_measure, ENNReal.toReal_ofReal hsing_nn, smul_eq_mul,
      integral_dirac]
  have h2 : ∫ x, ψ x ∂μ₂ = ∫ x in Ioi (0 : ℝ), ψ x * greenReg p t x y := by
    dsimp only [μ₂]
    rw [integral_withDensity_eq_integral_toReal_smul₀ haem_g (Eventually.of_forall fun _ ↦
      ENNReal.ofReal_lt_top), ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [ENNReal.toReal_ofReal (greenReg_nonneg p ht x y), smul_eq_mul]
    by_cases hx : 0 < x
    · rw [Set.indicator_of_mem (mem_Ioi.mpr hx), mul_comm]
    · rw [Set.indicator_of_notMem hx, hzero_le hx, zero_mul]
  rw [h1, h2]

/-- Green's measure pairing identity: integrating a bounded measurable observable `ψ` against
`cauchySol p φ t` over `(0, ∞)` equals integrating `y ↦ ∫ x, ψ x ∂greenMeasure p t y` against
`φ` over `(0, ∞)`. -/
theorem integral_cauchySol_mul_eq_greenMeasure (p : KFRates) {φ ψ : ℝ → ℝ}
    (hφ : IntegrableOn φ (Ioi 0)) (hψ_meas : AEStronglyMeasurable ψ volume)
    (hψ_bd : ∃ M, ∀ x ≥ 0, |ψ x| ≤ M) {t : ℝ} (ht : 0 ≤ t) :
    ∫ x in Ioi (0 : ℝ), ψ x * cauchySol p φ t x =
      ∫ y in Ioi (0 : ℝ), (∫ x, ψ x ∂greenMeasure p t y) * φ y := by
  obtain ⟨M, hM⟩ := hψ_bd
  have hG_int := greenReg_prod_integrable p hφ hψ_meas ⟨M, hM⟩ ht
  obtain ⟨hsing_int, hreg_int⟩ := integrableOn_mul_cauchySol p hφ hψ_meas ⟨M, hM⟩ ht
  have hlhs_split : ∫ x in Ioi (0 : ℝ), ψ x * cauchySol p φ t x =
      (∫ x in Ioi (0 : ℝ), ψ x * cauchySolSing p φ t x) +
        ∫ x in Ioi (0 : ℝ), ψ x * cauchySolReg p φ t x := by
    rw [← integral_add hsing_int hreg_int]
    exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by rw [cauchySol_def]; ring
  have hsing_eq : ∫ x in Ioi (0 : ℝ), ψ x * cauchySolSing p φ t x =
      ∫ y in Ioi (0 : ℝ), (greenSingAmp p t * ψ (y * Real.exp (-(p.β * t)))) * φ y := by
    have hrew : EqOn (fun x ↦ ψ x * cauchySolSing p φ t x)
        (fun x ↦ Real.exp ((1 - p.α) * p.β * t) *
          (ψ ((x * Real.exp (p.β * t)) * Real.exp (-(p.β * t))) *
            φ (x * Real.exp (p.β * t)))) (Ioi 0) := fun x (hx : 0 < x) ↦ by
      dsimp only; rw [cauchySolSing_def, ite_eq_left_iff.mpr fun h ↦ absurd hx.le h,
        mul_assoc x, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hrew, integral_const_mul,
      integral_comp_mul_right_Ioi (fun y ↦ ψ (y * Real.exp (-(p.β * t))) * φ y) 0
        (Real.exp_pos (p.β * t)), zero_mul, smul_eq_mul, ← mul_assoc, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
    have hamp : Real.exp ((1 - p.α) * p.β * t) * (Real.exp (p.β * t))⁻¹ = greenSingAmp p t := by
      rw [← Real.exp_neg, ← Real.exp_add, greenSingAmp_def]; congr 1; ring
    rw [hamp]; ring
  have hreg_eq : ∫ x in Ioi (0 : ℝ), ψ x * cauchySolReg p φ t x =
      ∫ y in Ioi (0 : ℝ), (∫ x in Ioi (0 : ℝ), ψ x * greenReg p t x y) * φ y := by
    have h1 : ∫ x in Ioi (0 : ℝ), ψ x * cauchySolReg p φ t x =
        ∫ x in Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ), ψ x * greenReg p t x y * φ y := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
      rw [cauchySolReg_eq_full_integral p φ hx.le, ← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by ring
    rw [h1, ← integral_integral_swap hG_int]
    exact setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ integral_mul_const (φ y) _
  have hrhs_sing_int : IntegrableOn
      (fun y ↦ (greenSingAmp p t * ψ (y * Real.exp (-(p.β * t)))) * φ y) (Ioi 0) := by
    have hscaled : Integrable
        ((Set.indicator (Ioi (0 : ℝ)) (fun x ↦ ψ x * cauchySolSing p φ t x)) ∘
          (· * Real.exp (-(p.β * t)))) volume :=
      ((integrable_indicator_iff measurableSet_Ioi).mpr hsing_int).comp_mul_right'
        (Real.exp_pos _).ne'
    have hind : IntegrableOn (fun y ↦ Real.exp (p.β * t) *
        (greenSingAmp p t * ψ (y * Real.exp (-(p.β * t))) * φ y)) (Ioi 0) := by
      refine IntegrableOn.congr_fun hscaled.integrableOn (fun y (hy : 0 < y) ↦ ?_)
        measurableSet_Ioi
      have hye : 0 < y * Real.exp (-(p.β * t)) := mul_pos hy (Real.exp_pos _)
      dsimp only [Function.comp_apply]
      rw [Set.indicator_of_mem (mem_Ioi.mpr hye), cauchySolSing_def,
        ite_eq_left_iff.mpr fun h ↦ absurd hye.le h,
        mul_assoc y, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      have hamp : Real.exp ((1 - p.α) * p.β * t) = Real.exp (p.β * t) * greenSingAmp p t := by
        rw [greenSingAmp_def, ← Real.exp_add]; congr 1; ring
      rw [hamp]; ring
    refine IntegrableOn.congr_fun (hind.const_mul (Real.exp (-(p.β * t))))
      (fun y _ ↦ ?_) measurableSet_Ioi
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have hrhs_reg_int : IntegrableOn
      (fun y ↦ (∫ x in Ioi (0 : ℝ), ψ x * greenReg p t x y) * φ y) (Ioi 0) :=
    IntegrableOn.congr_fun hG_int.integral_prod_left (fun y _ ↦ integral_mul_const (φ y) _)
      measurableSet_Ioi
  rw [hlhs_split, hsing_eq, hreg_eq, ← integral_add hrhs_sing_int hrhs_reg_int]
  refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
  rw [integral_greenMeasure_eq p hψ_meas ⟨M, hM⟩ ht hy, add_mul]

/-- Exact recovery of initial data at `t = 0`: `cauchySol p φ 0 x = φ x` for all `x ≥ 0`. -/
theorem cauchySol_zero_time (p : KFRates) {φ : ℝ → ℝ} (_hφ : IntegrableOn φ (Ioi 0))
    {x : ℝ} (hx : 0 ≤ x) : cauchySol p φ 0 x = φ x := by
  have hreg0 : cauchySolReg p φ 0 x = 0 := by
    rw [cauchySolReg_def, ite_eq_left_iff.mpr fun h ↦ absurd hx h]
    simp only [greenReg_def, greenRegKernel_zero_time, zero_mul, integral_zero]
  rw [cauchySol_def, hreg0, add_zero, cauchySolSing_def, ite_eq_left_iff.mpr fun h ↦ absurd hx h]
  simp

/-! ### 2. Nonnegativity, Integrability, Laplace Transform, and Mass Conservation -/

/-- Preservation of pointwise nonnegativity along the Cauchy evolution for `t ≥ 0`. -/
theorem cauchySol_nonneg (p : KFRates) {φ : ℝ → ℝ} (hφ : ∀ y ≥ 0, 0 ≤ φ y) {t : ℝ}
    (ht : 0 ≤ t) (x : ℝ) : 0 ≤ cauchySol p φ t x := by
  by_cases hx : 0 ≤ x
  · rw [cauchySol_def, cauchySolSing_def, cauchySolReg_def,
      ite_eq_left_iff.mpr fun h ↦ absurd hx h, ite_eq_left_iff.mpr fun h ↦ absurd hx h]
    exact add_nonneg (mul_nonneg (Real.exp_pos _).le (hφ _ (mul_nonneg hx (Real.exp_pos _).le)))
      (setIntegral_nonneg measurableSet_Ioc fun y hy ↦
        mul_nonneg (greenReg_nonneg p ht x y) (hφ y hy.1.le))
  · rw [cauchySol_def, cauchySolSing_def, cauchySolReg_def,
      ite_eq_right_iff.mpr fun h ↦ absurd h hx, ite_eq_right_iff.mpr fun h ↦ absurd h hx,
      add_zero]

/-- Exponential integrability of `x ↦ e^{-w x} cauchySol p φ t x` on `(0, ∞)` for `t ≥ 0` and
`w ≥ 0` (`Vestnik_eng.tex`, line 218). -/
theorem integrableOn_cauchySol_exp_neg_mul (p : KFRates) {φ : ℝ → ℝ}
    (hφ : IntegrableOn φ (Ioi 0)) {t w : ℝ} (ht : 0 ≤ t) (hw : 0 ≤ w) :
    IntegrableOn (fun x ↦ Real.exp (-(w * x)) * cauchySol p φ t x) (Ioi 0) := by
  let ψ : ℝ → ℝ := fun x ↦ Real.exp (-(w * x))
  have hψ_bd : ∃ M, ∀ x ≥ (0 : ℝ), |ψ x| ≤ M := ⟨1, fun x hx ↦ by
    dsimp only [ψ]; rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_one_iff.mpr (by nlinarith)⟩
  obtain ⟨hsing, hreg⟩ := integrableOn_mul_cauchySol p hφ
    (Continuous.aestronglyMeasurable (by fun_prop : Continuous ψ)) hψ_bd ht
  refine IntegrableOn.congr_fun (hsing.add hreg) (fun x _ ↦ ?_) measurableSet_Ioi
  dsimp only [Pi.add_apply, ψ]; rw [cauchySol_def]; ring

/-- Absolute integrability of `cauchySol p φ t` on `(0, ∞)` for every `t ≥ 0` and
`φ ∈ L^1(0, ∞)` (`Vestnik_eng.tex`, line 218). -/
theorem integrableOn_cauchySol (p : KFRates) {φ : ℝ → ℝ} (hφ : IntegrableOn φ (Ioi 0))
    {t : ℝ} (ht : 0 ≤ t) : IntegrableOn (cauchySol p φ t) (Ioi 0) := by
  simpa using integrableOn_cauchySol_exp_neg_mul p hφ ht le_rfl

/-- Exact one-sided Laplace transform of `cauchySol p φ t` for `t ≥ 0` and `w ≥ 0`:
`ℒ{P(t, ·)}(w) = ((w e^{-β t} + k) / (w + k))^α * ℒ{φ}(w e^{-β t})`. -/
theorem laplaceTransform_cauchySol (p : KFRates) {φ : ℝ → ℝ} (hφ : IntegrableOn φ (Ioi 0))
    {t w : ℝ} (ht : 0 ≤ t) (hw : 0 ≤ w) :
    laplaceTransform (cauchySol p φ t) w =
      ((w * Real.exp (-(p.β * t)) + p.k) / (w + p.k)) ^ p.α *
        laplaceTransform φ (w * Real.exp (-(p.β * t))) := by
  let ψ : ℝ → ℝ := fun x ↦ Real.exp (-(w * x))
  have hψ_meas : AEStronglyMeasurable ψ volume :=
    Continuous.aestronglyMeasurable (by fun_prop : Continuous ψ)
  have hψ_bd : ∃ M, ∀ x ≥ 0, |ψ x| ≤ M := ⟨1, fun x hx ↦ by
    dsimp only [ψ]; rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_one_iff.mpr (by nlinarith)⟩
  have hpair := integral_cauchySol_mul_eq_greenMeasure p hφ hψ_meas hψ_bd ht
  rw [laplaceTransform_def]; simp only [smul_eq_mul]
  change ∫ x in Ioi (0 : ℝ), ψ x * cauchySol p φ t x = _
  rw [hpair]
  have hcongr : EqOn (fun y ↦ (∫ x, ψ x ∂greenMeasure p t y) * φ y)
      (fun y ↦ ((w * Real.exp (-(p.β * t)) + p.k) / (w + p.k)) ^ p.α *
        (Real.exp (-((w * Real.exp (-(p.β * t))) * y)) * φ y)) (Ioi 0) := by
    intro y (hy : 0 < y)
    have hgm := integral_greenMeasure_eq p hψ_meas hψ_bd ht hy
    have hlap := laplaceTransform_greenReg p ht hy.le (w := w) (by linarith [p.k_pos])
    rw [laplaceTransform_def] at hlap; simp only [smul_eq_mul] at hlap
    change ∫ x, ψ x ∂greenMeasure p t y = _ at hgm
    dsimp only; rw [hgm]
    have h2 : (∫ x in Ioi (0 : ℝ), ψ x * greenReg p t x y) =
        Real.exp (-(w * (y * Real.exp (-(p.β * t))))) *
          (((w * Real.exp (-(p.β * t)) + p.k) / (w + p.k)) ^ p.α - greenSingAmp p t) := hlap
    rw [h2]; dsimp only [ψ]
    have hexp : Real.exp (-(w * (y * Real.exp (-(p.β * t))))) =
        Real.exp (-((w * Real.exp (-(p.β * t))) * y)) := by congr 1; ring
    rw [hexp]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul, laplaceTransform_def]
  simp only [smul_eq_mul]

/-- Exact Laplace-space PDE satisfied by `laplaceTransform (cauchySol p φ ·)` for `t > 0`,
`w > 0`. -/
theorem laplaceTransform_cauchySol_pde (p : KFRates) {φ : ℝ → ℝ}
    (hφ : IntegrableOn φ (Ioi 0)) (_hxφ : IntegrableOn (fun y ↦ y * φ y) (Ioi 0))
    {t w : ℝ} (ht : 0 < t) (hw : 0 < w) :
    deriv (fun s ↦ laplaceTransform (cauchySol p φ s) w) t +
      p.β * w * deriv (fun u ↦ laplaceTransform (cauchySol p φ t) u) w +
      (p.rate * w / (w + p.k)) * laplaceTransform (cauchySol p φ t) w = 0 := by
  let Q : ℝ → ℝ → ℝ := fun s u ↦ laplaceGreenImage p s u 0
  set e : ℝ := Real.exp (-(p.β * t)); set z₀ : ℝ := w * e
  have hz₀_pos : 0 < z₀ := mul_pos hw (Real.exp_pos _)
  have hL_deriv : HasDerivAt (laplaceTransform φ)
      (-laplaceTransform (fun y ↦ y * φ y) z₀) z₀ := by
    have h := hasDerivAt_laplaceTransform (w₀ := 0) hz₀_pos (by simpa using hφ)
    simp only [smul_eq_mul] at h; exact h
  set L' : ℝ := -laplaceTransform (fun y ↦ y * φ y) z₀
  have hQ_eq : ∀ s u, Q s u = ((u * Real.exp (-(p.β * s)) + p.k) / (u + p.k)) ^ p.α :=
    fun s u ↦ by dsimp [Q]; rw [laplaceGreenImage_def]; simp
  have hs_ev : (fun s ↦ laplaceTransform (cauchySol p φ s) w) =ᶠ[𝓝 t]
      fun s ↦ Q s w * laplaceTransform φ (w * Real.exp (-(p.β * s))) := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with s (hs : 0 < s)
    rw [laplaceTransform_cauchySol p hφ hs.le hw.le, hQ_eq]
  have hu_ev : (fun u ↦ laplaceTransform (cauchySol p φ t) u) =ᶠ[𝓝 w]
      fun u ↦ Q t u * laplaceTransform φ (u * e) := by
    filter_upwards [isOpen_Ioi.mem_nhds hw] with u (hu : 0 < u)
    rw [laplaceTransform_cauchySol p hφ ht.le hu.le, hQ_eq]
  have hs_arg : HasDerivAt (fun s ↦ w * Real.exp (-(p.β * s))) (-(p.β * w * e)) t := by
    have h0 : HasDerivAt (fun s ↦ -(p.β * s)) (-p.β) t :=
      ((hasDerivAt_neg (p.β * t)).comp t ((hasDerivAt_id t).const_mul p.β)).congr_deriv (by ring)
    simpa [e] using (h0.exp.const_mul w).congr_deriv (by ring)
  have hd_t : HasDerivAt (fun s ↦ laplaceTransform (cauchySol p φ s) w)
      (deriv (fun s ↦ Q s w) t * laplaceTransform φ z₀ + Q t w * (L' * (-(p.β * w * e)))) t :=
    (((hasDerivAt_laplaceGreenImage_time p ht.le (by linarith [p.k_pos])
      0).differentiableAt.hasDerivAt).mul (hL_deriv.comp t hs_arg)).congr_of_eventuallyEq hs_ev
  have hd_w : HasDerivAt (fun u ↦ laplaceTransform (cauchySol p φ t) u)
      (deriv (fun u ↦ Q t u) w * laplaceTransform φ z₀ + Q t w * (L' * e)) w :=
    (((hasDerivAt_laplaceGreenImage_w p ht.le (by linarith [p.k_pos])
      0).differentiableAt.hasDerivAt).mul
      (hL_deriv.comp w (by simpa using (hasDerivAt_id w).mul_const e))).congr_of_eventuallyEq hu_ev
  have hval : laplaceTransform (cauchySol p φ t) w = Q t w * laplaceTransform φ z₀ := by
    rw [laplaceTransform_cauchySol p hφ ht.le hw.le, hQ_eq]
  rw [hd_t.deriv, hd_w.deriv, hval]
  linear_combination laplaceTransform φ z₀ *
    laplaceGreenImage_pde p ht.le (w := w) (by linarith [p.k_pos]) 0

/-- Conservation of total integral along the Cauchy evolution for all `t ≥ 0`. -/
theorem integral_cauchySol (p : KFRates) {φ : ℝ → ℝ} (hφ : IntegrableOn φ (Ioi 0))
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ x in Ioi (0 : ℝ), cauchySol p φ t x = ∫ y in Ioi (0 : ℝ), φ y := by
  have h := laplaceTransform_cauchySol p hφ ht le_rfl
  rw [laplaceTransform_def, laplaceTransform_def] at h
  simp only [zero_mul, neg_zero, Real.exp_zero, smul_eq_mul, one_mul, zero_add,
    div_self p.k_pos.ne', Real.one_rpow] at h
  exact h

/-- Conservation of probability normalization along the Cauchy evolution for `t ≥ 0`. -/
theorem integral_cauchySol_eq_one (p : KFRates) {φ : ℝ → ℝ} (hφ : IntegrableOn φ (Ioi 0))
    (hunit : ∫ y in Ioi (0 : ℝ), φ y = 1) {t : ℝ} (ht : 0 ≤ t) :
    ∫ x in Ioi (0 : ℝ), cauchySol p φ t x = 1 :=
  (integral_cauchySol p hφ ht).trans hunit

/-! ### 3. Regular-Part Continuity, Boundary Flux, and Classical Solvability -/

/-- Canonical shifted-convolution representation of the regular Cauchy solution for `t ≥ 0`,
`x ≥ 0`: `cauchySolReg p φ t x = e^{β t} ∫_0^x 𝒢_reg(t, v) φ((x - v) e^{β t}) dv`. -/
theorem cauchySolReg_eq_exp_mul_conv (p : KFRates) (φ : ℝ → ℝ) {t x : ℝ} (_ht : 0 ≤ t)
    (hx : 0 ≤ x) :
    cauchySolReg p φ t x =
      Real.exp (p.β * t) *
        ∫ v in Ioc (0 : ℝ) x, greenRegKernel p t v * φ ((x - v) * Real.exp (p.β * t)) := by
  set E := Real.exp (p.β * t); set e := Real.exp (-(p.β * t))
  have hEe : E * e = 1 := by dsimp [E, e]; rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have heE : e * E = 1 := by rw [mul_comm, hEe]
  have he_inv : e⁻¹ = E := by dsimp [e, E]; rw [Real.exp_neg, inv_inv]
  rw [cauchySolReg_def, ite_eq_left_iff.mpr fun h ↦ absurd hx h,
    ← intervalIntegral.integral_of_le (mul_nonneg hx (Real.exp_pos _).le),
    ← intervalIntegral.integral_of_le hx]
  have hcongr1 : ∀ y : ℝ, greenReg p t x y * φ y =
      greenRegKernel p t (x - y * e) * φ ((y * e) * E) := fun y ↦ by
    rw [greenReg_def, shiftedCoord_apply, mul_assoc, heE, mul_one]
  simp_rw [hcongr1]
  rw [intervalIntegral.integral_comp_mul_right
    (fun z ↦ greenRegKernel p t (x - z) * φ (z * E)) (Real.exp_pos _).ne',
    zero_mul, mul_assoc, hEe, mul_one, smul_eq_mul, he_inv]
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun v ↦ greenRegKernel p t v * φ ((x - v) * E)) x (a := 0) (b := x)
  rw [sub_self, sub_zero] at hsub; simp_rw [sub_sub_cancel] at hsub; rw [hsub]

/-- Uniform spatial bound on the regular Cauchy component for `t ≥ 0` and `φ ∈ L^1(0, ∞)`. -/
theorem abs_cauchySolReg_le (p : KFRates) {φ : ℝ → ℝ} (hφ : IntegrableOn φ (Ioi 0))
    {t : ℝ} (ht : 0 ≤ t) :
    ∃ C > 0, ∀ x ≥ 0, |cauchySolReg p φ t x| ≤ C * ∫ y in Ioi (0 : ℝ), |φ y| := by
  obtain ⟨C, hC, hbd⟩ := greenReg_le_const p ht
  refine ⟨C, hC, fun x hx ↦ ?_⟩
  rw [cauchySolReg_eq_full_integral p φ hx]
  have hint_prod : IntegrableOn (fun y ↦ greenReg p t x y * φ y) (Ioi 0) :=
    hφ.bdd_mul ((measurable_greenReg p ht).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable.restrict
      (Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (greenReg_nonneg p ht x y)]; exact (hbd x y).2)
  have hnorm_le := norm_integral_le_integral_norm (μ := volume.restrict (Ioi (0 : ℝ)))
    (fun y ↦ greenReg p t x y * φ y)
  rw [Real.norm_eq_abs] at hnorm_le
  refine hnorm_le.trans ((integral_mono hint_prod.norm (hφ.norm.const_mul C) fun y ↦ ?_).trans_eq
    (integral_const_mul C _))
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (greenReg_nonneg p ht x y)]
  exact mul_le_mul_of_nonneg_right (hbd x y).2 (abs_nonneg _)

/-- Spatial continuity of `x ↦ cauchySolReg p φ t x` on `[0, ∞)` for every `t ≥ 0` and
`φ ∈ L^1(0, ∞)`. -/
theorem continuousOn_cauchySolReg (p : KFRates) {φ : ℝ → ℝ} (hφ : IntegrableOn φ (Ioi 0))
    {t : ℝ} (ht : 0 ≤ t) : ContinuousOn (cauchySolReg p φ t) (Ici 0) := by
  obtain ⟨C, _, hbd⟩ := greenReg_le_const p ht
  intro x₀ (hx₀ : 0 ≤ x₀)
  have hcongr : EqOn (cauchySolReg p φ t) (fun x ↦ ∫ y in Ioi (0 : ℝ), greenReg p t x y * φ y)
      (Ici 0) := fun _ hx ↦ cauchySolReg_eq_full_integral p φ hx
  refine ContinuousWithinAt.congr ?_ hcongr (hcongr hx₀)
  refine continuousWithinAt_of_dominated (bound := fun y ↦ C * |φ y|)
    (Eventually.of_forall fun x ↦ ((measurable_greenReg p ht).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable.restrict.mul
      hφ.aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ Eventually.of_forall fun y ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (greenReg_nonneg p ht x y)]
      exact mul_le_mul_of_nonneg_right (hbd x y).2 (abs_nonneg _))
    (hφ.norm.const_mul C) ?_
  set y₀ := x₀ * Real.exp (p.β * t)
  have hne : ∀ᵐ y ∂(volume.restrict (Ioi (0 : ℝ))), y ≠ y₀ := by
    rw [ae_restrict_iff' measurableSet_Ioi, ae_iff]
    refine measure_mono_null (fun _ ha ↦ ?_) (measure_singleton y₀)
    by_contra hne; exact ha (fun _ ↦ hne)
  filter_upwards [hne] with y hy
  have hshift_cont : Continuous fun x ↦ x - y * Real.exp (-(p.β * t)) := by fun_prop
  rcases lt_or_gt_of_ne hy with hlt | hgt
  · have hu₀ : 0 < x₀ - y * Real.exp (-(p.β * t)) := by
      have h1 := mul_lt_mul_of_pos_right hlt (Real.exp_pos (-(p.β * t)))
      rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at h1; linarith
    have hcomp : ContinuousAt (fun x ↦ greenRegKernel p t (x - y * Real.exp (-(p.β * t)))) x₀ :=
      ((continuousOn_greenRegKernel_space p ht).continuousAt (Ici_mem_nhds hu₀)).comp
        (g := greenRegKernel p t) (f := fun x : ℝ ↦ x - y * Real.exp (-(p.β * t)))
        hshift_cont.continuousAt
    exact ((hcomp.congr (Eventually.of_forall fun x ↦ by
      dsimp only; rw [greenReg_def, shiftedCoord_apply])).mul_const (φ y)).continuousWithinAt
  · have hu₀ : x₀ - y * Real.exp (-(p.β * t)) < 0 := by
      have h1 := mul_lt_mul_of_pos_right hgt (Real.exp_pos (-(p.β * t)))
      rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at h1; linarith
    have hev : (fun x ↦ greenReg p t x y * φ y) =ᶠ[𝓝 x₀] fun _ ↦ 0 := by
      filter_upwards [hshift_cont.continuousAt.preimage_mem_nhds (Iio_mem_nhds hu₀)] with x hx
      rw [greenReg_def, shiftedCoord_apply, greenRegKernel_of_neg p t hx, zero_mul]
    exact (continuousAt_const.congr hev.symm).continuousWithinAt

/-- Zero-flux boundary condition `lim_{x → 0+} x cauchySol p φ t x = 0` (`Vestnik_eng.tex`,
line 143) for bounded `φ ∈ L^1(0, ∞)`. -/
theorem tendsto_mul_cauchySol_nhdsWithin_zero (p : KFRates) {φ : ℝ → ℝ}
    (hφ : IntegrableOn φ (Ioi 0)) (hbd : ∃ M, ∀ y > 0, |φ y| ≤ M) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun x ↦ x * cauchySol p φ t x) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨M, hM⟩ := hbd
  have hsing_lim : Tendsto (fun x ↦ x * cauchySolSing p φ t x) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (by
        have hc : Continuous fun x : ℝ ↦ x * (Real.exp ((1 - p.α) * p.β * t) * M) := by fun_prop
        simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds))
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hx, cauchySolSing_def,
      ite_eq_left_iff.mpr fun h ↦ absurd hx.le h, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (hM _ (mul_pos hx (Real.exp_pos _))) (Real.exp_pos _).le) hx.le
  have hreg_lim : Tendsto (fun x ↦ x * cauchySolReg p φ t x) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousWithinAt (fun x ↦ x * cauchySolReg p φ t x) (Ici 0) 0 :=
      continuous_id.continuousWithinAt.mul (continuousOn_cauchySolReg p hφ ht 0 le_rfl)
    simpa using hc.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  have hsum : Tendsto (fun x ↦ x * cauchySolSing p φ t x + x * cauchySolReg p φ t x)
      (𝓝[>] 0) (𝓝 0) := by simpa only [add_zero] using hsing_lim.add hreg_lim
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x _; rw [cauchySol_def]; ring


end Papers.arxiv_2305_16010
