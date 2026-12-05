module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nitish Deshpande, Miguel R. Castellanos,
   Saeed R. Khosravirad, Jinfeng Du, Harish Viswanathan, Robert W. Heath, "A generalization of
   the achievable rate of a MISO system using Bode-Fano wideband matching theory",
   arXiv:2310.09723 (v1), https://arxiv.org/abs/2310.09723v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Convex.FenchelRockafellar
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Papers.arxiv_2310_09723.OptimizationDefs

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Convexity, Slater Regularity, and Lagrangian Saddle Existence

Convexity of the admissible set, negative achievable rate, and Bode-Fano inequality constraints,
together with Slater strict feasibility and existence of an Uzawa-Slater Lagrangian saddle point.

## Main declarations

* `convexOn_neg_logb_one_add_mul`, `BodeFanoProblem.aemeasurable_snrIdeal_of_integrableOn`,
  `BodeFanoProblem.integrableOn_logb_of_admissible`: pointwise convexity and integrability lemmas.
* `BodeFanoProblem.convex_admissibleSet`, `BodeFanoProblem.convexOn_neg_achievableRate`,
  `BodeFanoProblem.convexOn_bodeFanoConstraint`: convexity of feasible domain, objective, and
  constraints.
* `BodeFanoProblem.hasSlaterCondition`, `BodeFanoProblem.exists_isLagrangianSaddleOn`,
  `BodeFanoProblem.achievableRate_lt_ideal`: Slater condition, Lagrangian saddle existence, and
  strict sub-optimality relative to the ideal lossless rate.

## Source correspondence

Read against `main_Nitish_TWC_preprint.tex` (`arXiv:2310.09723v1`), Section 3.2–3.3 and
Appendix C.
-/

public section
noncomputable section

namespace Papers.arxiv_2310_09723

open MeasureTheory Set

private lemma convexOn_neg_log_one_sub :
    ConvexOn ℝ (Set.Iio (1 : ℝ)) (fun t ↦ Real.log (1 / (1 - t))) := by
  refine ⟨convex_Iio 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hx1 : 0 < 1 - x := sub_pos.mpr hx
  have hy1 : 0 < 1 - y := sub_pos.mpr hy
  have hconv := strictConcaveOn_log_Ioi.concaveOn.2 hx1 hy1 ha hb hab
  have heq : a * (1 - x) + b * (1 - y) = 1 - (a * x + b * y) := by
    calc a * (1 - x) + b * (1 - y) = (a + b) - (a * x + b * y) := by ring
      _ = 1 - (a * x + b * y) := by rw [hab]
  simp only [smul_eq_mul, one_div, Real.log_inv] at hconv ⊢
  rw [heq] at hconv
  linarith

/-- For `0 ≤ S`, the negative capacity integrand `t ↦ -log₂(1 + S * t)` is convex on `[0, ∞)`. -/
theorem convexOn_neg_logb_one_add_mul {S : ℝ} (hS : 0 ≤ S) :
    ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t ↦ -Real.logb 2 (1 + S * t)) := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hx1 : 0 < 1 + S * x := by nlinarith [mem_Ici.mp hx]
  have hy1 : 0 < 1 + S * y := by nlinarith [mem_Ici.mp hy]
  have hconv := strictConcaveOn_log_Ioi.concaveOn.2 hx1 hy1 ha hb hab
  have heq : a * (1 + S * x) + b * (1 + S * y) = 1 + S * (a * x + b * y) := by
    calc a * (1 + S * x) + b * (1 + S * y) = (a + b) + S * (a * x + b * y) := by ring
      _ = 1 + S * (a * x + b * y) := by rw [hab]
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  simp only [smul_eq_mul] at hconv ⊢
  rw [heq] at hconv
  have hdiv := div_le_div_of_nonneg_right hconv hlog2.le
  simp only [Real.logb]
  rw [add_div, mul_div_assoc, mul_div_assoc] at hdiv
  linarith

/-- Nonnegative `snrIdeal` with integrable `log₂(1 + snrIdeal)` is `AEMeasurable` on
`[fMin, fMax]`. -/
theorem BodeFanoProblem.aemeasurable_snrIdeal_of_integrableOn {N_BF : ℕ}
    (P : BodeFanoProblem N_BF) (hsnr_nn : ∀ f ∈ Set.Icc P.fMin P.fMax, 0 ≤ P.snrIdeal f)
    (hsnr_int : IntegrableOn (fun f ↦ Real.logb 2 (1 + P.snrIdeal f)) (Set.Icc P.fMin P.fMax)) :
    AEMeasurable P.snrIdeal (volume.restrict (Set.Icc P.fMin P.fMax)) := by
  have hmeas_log : AEMeasurable (fun f ↦ Real.logb 2 (1 + P.snrIdeal f))
      (volume.restrict (Set.Icc P.fMin P.fMax)) :=
    hsnr_int.aestronglyMeasurable.aemeasurable
  have hmeas_pow :
      AEMeasurable (fun f ↦ Real.exp (Real.logb 2 (1 + P.snrIdeal f) * Real.log 2) - 1)
        (volume.restrict (Set.Icc P.fMin P.fMax)) :=
    ((Real.measurable_exp.comp (measurable_id.mul_const (Real.log 2))).comp_aemeasurable
      hmeas_log).sub_const 1
  refine hmeas_pow.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with f hf
  have hpos : 0 < 1 + P.snrIdeal f := by linarith [hsnr_nn f hf]
  rw [mul_comm, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
    Real.rpow_logb (by norm_num) (by norm_num) hpos, add_sub_cancel_left]

/-- Every admissible transmission profile `T` has integrable rate integrand on `[fMin, fMax]`. -/
theorem BodeFanoProblem.integrableOn_logb_of_admissible {N_BF : ℕ} (P : BodeFanoProblem N_BF)
    (hsnr_nn : ∀ f ∈ Set.Icc P.fMin P.fMax, 0 ≤ P.snrIdeal f)
    (hsnr_int : IntegrableOn (fun f ↦ Real.logb 2 (1 + P.snrIdeal f)) (Set.Icc P.fMin P.fMax))
    {T : ℝ → ℝ} (hT : T ∈ P.admissibleSet) :
    IntegrableOn (fun f ↦ Real.logb 2 (1 + P.snrIdeal f * T f)) (Set.Icc P.fMin P.fMax) := by
  obtain ⟨hT_meas, hT_nn, hT_lt1, _, _⟩ := P.mem_admissibleSet_iff.mp hT
  have hsnr_meas : AEMeasurable P.snrIdeal (volume.restrict (Set.Icc P.fMin P.fMax)) :=
    P.aemeasurable_snrIdeal_of_integrableOn hsnr_nn hsnr_int
  have hmeas : AEStronglyMeasurable (fun f ↦ Real.logb 2 (1 + P.snrIdeal f * T f))
      (volume.restrict (Set.Icc P.fMin P.fMax)) := by
    refine ((Real.measurable_log.div_const (Real.log 2)).comp_aemeasurable ?_).aestronglyMeasurable
    exact (aemeasurable_const.add (hsnr_meas.mul hT_meas.aemeasurable))
  refine hsnr_int.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with f hf
  have hS : 0 ≤ P.snrIdeal f := hsnr_nn f hf
  have h1 : 1 ≤ 1 + P.snrIdeal f * T f := by nlinarith [hT_nn f]
  have h2 : 1 + P.snrIdeal f * T f ≤ 1 + P.snrIdeal f := by nlinarith [(hT_lt1 f).le]
  have hlog_nn : 0 ≤ Real.logb 2 (1 + P.snrIdeal f * T f) :=
    Real.logb_nonneg one_lt_two h1
  rw [Real.norm_of_nonneg hlog_nn]
  exact Real.logb_le_logb_of_le (by norm_num) (by positivity) h2

/-- The admissible set `P.admissibleSet` is convex when `0 ≤ P.xiBF i f`. -/
theorem BodeFanoProblem.convex_admissibleSet {N_BF : ℕ} (P : BodeFanoProblem N_BF)
    (hxi_nn : ∀ i f, 0 ≤ P.xiBF i f) : Convex ℝ P.admissibleSet := by
  rintro T₁ hT₁ T₂ hT₂ a b ha hb hab
  rw [P.mem_admissibleSet_iff] at hT₁ hT₂ ⊢
  refine ⟨(hT₁.1.const_smul a).add (hT₂.1.const_smul b), fun f ↦ ?_, fun f ↦ ?_, fun f hf ↦ ?_,
    fun i ↦ ?_⟩
  · exact add_nonneg (mul_nonneg ha (hT₁.2.1 f)) (mul_nonneg hb (hT₂.2.1 f))
  · change a * T₁ f + b * T₂ f < 1
    by_cases ha0 : a = 0
    · have hb1 : b = 1 := by linarith
      simp [ha0, hb1, hT₂.2.2.1 f]
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      nlinarith [hT₁.2.2.1 f, (hT₂.2.2.1 f).le]
  · change a * T₁ f + b * T₂ f = 0
    rw [hT₁.2.2.2.1 f hf, hT₂.2.2.2.1 f hf, mul_zero, mul_zero, add_zero]
  · let g₁ : ℝ → ℝ := fun f ↦ P.xiBF i f * Real.log (1 / (1 - T₁ f))
    let g₂ : ℝ → ℝ := fun f ↦ P.xiBF i f * Real.log (1 / (1 - T₂ f))
    let T : ℝ → ℝ := a • T₁ + b • T₂
    let g : ℝ → ℝ := fun f ↦ P.xiBF i f * Real.log (1 / (1 - T f))
    have hg1_int : IntegrableOn g₁ (Set.Ioi 0) := hT₁.2.2.2.2 i
    have hg2_int : IntegrableOn g₂ (Set.Ioi 0) := hT₂.2.2.2.2 i
    let g1m : ℝ → ℝ := hg1_int.aestronglyMeasurable.aemeasurable.mk g₁
    let g2m : ℝ → ℝ := hg2_int.aestronglyMeasurable.aemeasurable.mk g₂
    have hg1_ae : g₁ =ᵐ[volume.restrict (Set.Ioi 0)] g1m :=
      hg1_int.aestronglyMeasurable.aemeasurable.ae_eq_mk
    have hg2_ae : g₂ =ᵐ[volume.restrict (Set.Ioi 0)] g2m :=
      hg2_int.aestronglyMeasurable.aemeasurable.ae_eq_mk
    let xiApprox : ℝ → ℝ := fun f ↦
      if 0 < T₁ f then g1m f / Real.log (1 / (1 - T₁ f))
      else if 0 < T₂ f then g2m f / Real.log (1 / (1 - T₂ f))
      else 0
    have hxi_meas : Measurable xiApprox := by
      have hm1 : Measurable (fun f ↦ g1m f / Real.log (1 / (1 - T₁ f))) :=
        hg1_int.aestronglyMeasurable.aemeasurable.measurable_mk.div
          (Real.measurable_log.comp (measurable_const.div (measurable_const.sub hT₁.1)))
      have hm2 : Measurable (fun f ↦ g2m f / Real.log (1 / (1 - T₂ f))) :=
        hg2_int.aestronglyMeasurable.aemeasurable.measurable_mk.div
          (Real.measurable_log.comp (measurable_const.div (measurable_const.sub hT₂.1)))
      exact Measurable.ite (hT₁.1 measurableSet_Ioi) hm1
        (Measurable.ite (hT₂.1 measurableSet_Ioi) hm2 measurable_const)
    have hT_meas : Measurable T := (hT₁.1.const_smul a).add (hT₂.1.const_smul b)
    have hg_aem : AEStronglyMeasurable g (volume.restrict (Set.Ioi 0)) := by
      have hm : Measurable (fun f ↦ xiApprox f * Real.log (1 / (1 - T f))) :=
        hxi_meas.mul
          (Real.measurable_log.comp (measurable_const.div (measurable_const.sub hT_meas)))
      refine hm.aestronglyMeasurable.congr ?_
      filter_upwards [hg1_ae, hg2_ae] with f hfg1 hfg2
      by_cases h1 : 0 < T₁ f
      · have hlog : Real.log (1 / (1 - T₁ f)) ≠ 0 :=
          (Real.log_pos (one_lt_one_div (by linarith [hT₁.2.2.1 f]) (by linarith))).ne'
        simp only [xiApprox, h1, ↓reduceIte, ← hfg1, g1m, g₁]
        rw [mul_div_cancel_right₀ _ hlog]
      · by_cases h2 : 0 < T₂ f
        · have hlog : Real.log (1 / (1 - T₂ f)) ≠ 0 :=
            (Real.log_pos (one_lt_one_div (by linarith [hT₂.2.2.1 f]) (by linarith))).ne'
          simp only [xiApprox, h1, ↓reduceIte, h2, ← hfg2, g2m, g₂]
          rw [mul_div_cancel_right₀ _ hlog]
        · have h10 : T₁ f = 0 := le_antisymm (not_lt.mp h1) (hT₁.2.1 f)
          have h20 : T₂ f = 0 := le_antisymm (not_lt.mp h2) (hT₂.2.1 f)
          simp [g, T, h10, h20]
    refine (Integrable.add (hg1_int.const_mul a) (hg2_int.const_mul b)).mono' hg_aem ?_
    filter_upwards with f
    have hconv := convexOn_neg_log_one_sub.2 (mem_Iio.mpr (hT₁.2.2.1 f))
      (mem_Iio.mpr (hT₂.2.2.1 f)) ha hb hab
    simp only [smul_eq_mul] at hconv
    have hT_nn : 0 ≤ T f := add_nonneg (mul_nonneg ha (hT₁.2.1 f)) (mul_nonneg hb (hT₂.2.1 f))
    have hT_lt1 : T f < 1 := by
      change a * T₁ f + b * T₂ f < 1
      by_cases ha0 : a = 0
      · have hb1 : b = 1 := by linarith
        simp [ha0, hb1, hT₂.2.2.1 f]
      · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        nlinarith [hT₁.2.2.1 f, (hT₂.2.2.1 f).le]
    have hlog_nn : 0 ≤ Real.log (1 / (1 - T f)) :=
      Real.log_nonneg (one_le_one_div (by linarith) (by linarith))
    have hg_nn : 0 ≤ g f := mul_nonneg (hxi_nn i f) hlog_nn
    rw [Real.norm_of_nonneg hg_nn]
    calc g f = P.xiBF i f * Real.log (1 / (1 - (a * T₁ f + b * T₂ f))) := rfl
      _ ≤ P.xiBF i f * (a * Real.log (1 / (1 - T₁ f)) + b * Real.log (1 / (1 - T₂ f))) :=
          mul_le_mul_of_nonneg_left hconv (hxi_nn i f)
      _ = a * g₁ f + b * g₂ f := by ring

/-- `-P.achievableRate` is convex on `P.admissibleSet`. -/
theorem BodeFanoProblem.convexOn_neg_achievableRate {N_BF : ℕ} (P : BodeFanoProblem N_BF)
    (hxi_nn : ∀ i f, 0 ≤ P.xiBF i f)
    (hsnr_nn : ∀ f ∈ Set.Icc P.fMin P.fMax, 0 ≤ P.snrIdeal f)
    (hsnr_int : IntegrableOn (fun f ↦ Real.logb 2 (1 + P.snrIdeal f)) (Set.Icc P.fMin P.fMax)) :
    ConvexOn ℝ P.admissibleSet (fun T ↦ -P.achievableRate T) := by
  refine ⟨P.convex_admissibleSet hxi_nn, fun T₁ hT₁ T₂ hT₂ a b ha hb hab ↦ ?_⟩
  have hT_mem : a • T₁ + b • T₂ ∈ P.admissibleSet :=
    P.convex_admissibleSet hxi_nn hT₁ hT₂ ha hb hab
  have hi1 := P.integrableOn_logb_of_admissible hsnr_nn hsnr_int hT₁
  have hi2 := P.integrableOn_logb_of_admissible hsnr_nn hsnr_int hT₂
  have hi_comb := P.integrableOn_logb_of_admissible hsnr_nn hsnr_int hT_mem
  have hT₁_u := P.mem_admissibleSet_iff.mp hT₁
  have hT₂_u := P.mem_admissibleSet_iff.mp hT₂
  have hle : ∫ f in Set.Icc P.fMin P.fMax,
      (a * Real.logb 2 (1 + P.snrIdeal f * T₁ f) + b * Real.logb 2 (1 + P.snrIdeal f * T₂ f)) ≤
      ∫ f in Set.Icc P.fMin P.fMax, Real.logb 2 (1 + P.snrIdeal f * (a • T₁ + b • T₂) f) := by
    refine setIntegral_mono_on ((hi1.const_mul a).add (hi2.const_mul b)) hi_comb
      measurableSet_Icc ?_
    intro f hf
    have hconv := (convexOn_neg_logb_one_add_mul (hsnr_nn f hf)).2 (mem_Ici.mpr (hT₁_u.2.1 f))
      (mem_Ici.mpr (hT₂_u.2.1 f)) ha hb hab
    simp only [smul_eq_mul] at hconv
    change a * Real.logb 2 (1 + P.snrIdeal f * T₁ f) + b * Real.logb 2 (1 + P.snrIdeal f * T₂ f) ≤
      Real.logb 2 (1 + P.snrIdeal f * (a * T₁ f + b * T₂ f))
    linarith
  rw [integral_add (hi1.const_mul a) (hi2.const_mul b), integral_const_mul,
    integral_const_mul] at hle
  simp only [smul_eq_mul, achievableRate_def] at hle ⊢
  linarith

/-- Each Bode-Fano constraint `T ↦ P.bodeFanoConstraint T i` is convex on `P.admissibleSet`. -/
theorem BodeFanoProblem.convexOn_bodeFanoConstraint {N_BF : ℕ} (P : BodeFanoProblem N_BF)
    (hxi_nn : ∀ i f, 0 ≤ P.xiBF i f) (i : Fin N_BF) :
    ConvexOn ℝ P.admissibleSet (fun T ↦ P.bodeFanoConstraint T i) := by
  refine ⟨P.convex_admissibleSet hxi_nn, fun T₁ hT₁ T₂ hT₂ a b ha hb hab ↦ ?_⟩
  have hT_mem : a • T₁ + b • T₂ ∈ P.admissibleSet :=
    P.convex_admissibleSet hxi_nn hT₁ hT₂ ha hb hab
  have hT₁_u := P.mem_admissibleSet_iff.mp hT₁
  have hT₂_u := P.mem_admissibleSet_iff.mp hT₂
  have hT_u := P.mem_admissibleSet_iff.mp hT_mem
  have hi1 := hT₁_u.2.2.2.2 i
  have hi2 := hT₂_u.2.2.2.2 i
  have hi_comb := hT_u.2.2.2.2 i
  have hle : ∫ f in Set.Ioi (0 : ℝ), P.xiBF i f * Real.log (1 / (1 - (a • T₁ + b • T₂) f)) ≤
      ∫ f in Set.Ioi (0 : ℝ),
        (a * (P.xiBF i f * Real.log (1 / (1 - T₁ f))) +
          b * (P.xiBF i f * Real.log (1 / (1 - T₂ f)))) := by
    refine setIntegral_mono_on hi_comb ((hi1.const_mul a).add (hi2.const_mul b))
      measurableSet_Ioi ?_
    intro f _
    have hconv := convexOn_neg_log_one_sub.2 (mem_Iio.mpr (hT₁_u.2.2.1 f))
      (mem_Iio.mpr (hT₂_u.2.2.1 f)) ha hb hab
    simp only [smul_eq_mul] at hconv
    change P.xiBF i f * Real.log (1 / (1 - (a * T₁ f + b * T₂ f))) ≤ _
    calc P.xiBF i f * Real.log (1 / (1 - (a * T₁ f + b * T₂ f)))
        ≤ P.xiBF i f * (a * Real.log (1 / (1 - T₁ f)) + b * Real.log (1 / (1 - T₂ f))) :=
            mul_le_mul_of_nonneg_left hconv (hxi_nn i f)
      _ = a * (P.xiBF i f * Real.log (1 / (1 - T₁ f))) +
            b * (P.xiBF i f * Real.log (1 / (1 - T₂ f))) := by ring
  rw [integral_add (hi1.const_mul a) (hi2.const_mul b), integral_const_mul,
    integral_const_mul] at hle
  simp only [smul_eq_mul, bodeFanoConstraint_def, bodeFanoIntegral_def] at hle ⊢
  have hB : P.bBF i = a * P.bBF i + b * P.bBF i := by rw [← add_mul, hab, one_mul]
  linarith

/-- Slater's strict feasibility condition holds (witnessed by `T = 0`) whenever `0 < P.bBF i`. -/
theorem BodeFanoProblem.hasSlaterCondition {N_BF : ℕ} (P : BodeFanoProblem N_BF)
    (hb_pos : ∀ i, 0 < P.bBF i) :
    TauCeti.HasSlaterCondition P.admissibleSet (fun i T ↦ P.bodeFanoConstraint T i) :=
  TauCeti.hasSlaterCondition_iff.mpr
    ⟨0, P.zero_mem_admissibleSet, fun i ↦ by simpa using hb_pos i⟩

/-- Uzawa-Slater Lagrangian saddle-point existence for an optimal transmission coefficient. -/
theorem BodeFanoProblem.exists_isLagrangianSaddleOn {N_BF : ℕ} (P : BodeFanoProblem N_BF)
    (hb_pos : ∀ i, 0 < P.bBF i) (hxi_nn : ∀ i f, 0 ≤ P.xiBF i f)
    (hsnr_nn : ∀ f ∈ Set.Icc P.fMin P.fMax, 0 ≤ P.snrIdeal f)
    (hsnr_int : IntegrableOn (fun f ↦ Real.logb 2 (1 + P.snrIdeal f)) (Set.Icc P.fMin P.fMax))
    {TStar : ℝ → ℝ} (hopt : P.IsOptimal TStar) :
    ∃ μStar : Fin N_BF → ℝ,
      TauCeti.IsLagrangianSaddleOn P.admissibleSet (fun T ↦ -P.achievableRate T)
        (fun i T ↦ P.bodeFanoConstraint T i) TStar μStar := by
  obtain ⟨hfeas, hmin⟩ := (P.isOptimal_iff_isMinOn).mp hopt
  rw [P.isFeasible_def] at hfeas
  exact TauCeti.exists_isLagrangianSaddleOn_of_hasSlaterCondition
    (P.convex_admissibleSet hxi_nn) (P.convexOn_neg_achievableRate hxi_nn hsnr_nn hsnr_int)
    (fun i ↦ P.convexOn_bodeFanoConstraint hxi_nn i) (P.hasSlaterCondition hb_pos) hfeas hmin

/-- Any admissible policy achieves strictly less rate than the ideal lossless rate whenever
there is positive measure where `0 < P.snrIdeal f` (e.g. a Bode-Fano kernel has positive weighted
integral over `{f | 0 < snrIdeal f}`). -/
theorem BodeFanoProblem.achievableRate_lt_ideal {N_BF : ℕ} (P : BodeFanoProblem N_BF)
    (hsnr_nn : ∀ f ∈ Set.Icc P.fMin P.fMax, 0 ≤ P.snrIdeal f)
    (hsnr_int : IntegrableOn (fun f ↦ Real.logb 2 (1 + P.snrIdeal f)) (Set.Icc P.fMin P.fMax))
    (hpos : ∃ i₀ : Fin N_BF,
      0 < ∫ f in Set.Icc P.fMin P.fMax, if 0 < P.snrIdeal f then P.xiBF i₀ f else 0)
    {T : ℝ → ℝ} (hT : T ∈ P.admissibleSet) :
    P.achievableRate T < ∫ f in Set.Icc P.fMin P.fMax, Real.logb 2 (1 + P.snrIdeal f) := by
  obtain ⟨_, hT_nn, hT_lt1, _, _⟩ := P.mem_admissibleSet_iff.mp hT
  have hRT_int := P.integrableOn_logb_of_admissible hsnr_nn hsnr_int hT
  have hle : P.achievableRate T ≤
      ∫ f in Set.Icc P.fMin P.fMax, Real.logb 2 (1 + P.snrIdeal f) := by
    rw [P.achievableRate_def]
    refine setIntegral_mono_on hRT_int hsnr_int measurableSet_Icc fun f hf ↦ ?_
    have hS : 0 ≤ P.snrIdeal f := hsnr_nn f hf
    exact Real.logb_le_logb_of_le (by norm_num) (by nlinarith [hT_nn f])
      (by nlinarith [(hT_lt1 f).le])
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hdiff0 : ∫ f in Set.Icc P.fMin P.fMax,
      (Real.logb 2 (1 + P.snrIdeal f) - Real.logb 2 (1 + P.snrIdeal f * T f)) = 0 := by
    rw [integral_sub hsnr_int hRT_int, ← BodeFanoProblem.achievableRate_def, heq, sub_self]
  have h_ae_nn : 0 ≤ᵐ[volume.restrict (Set.Icc P.fMin P.fMax)]
      (fun f ↦ Real.logb 2 (1 + P.snrIdeal f) - Real.logb 2 (1 + P.snrIdeal f * T f)) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with f hf
    have hS : 0 ≤ P.snrIdeal f := hsnr_nn f hf
    exact sub_nonneg.mpr (Real.logb_le_logb_of_le (by norm_num) (by nlinarith [hT_nn f])
      (by nlinarith [(hT_lt1 f).le]))
  have h_ae_zero := (setIntegral_eq_zero_iff_of_nonneg_ae h_ae_nn (hsnr_int.sub hRT_int)).mp hdiff0
  obtain ⟨i₀, hi₀⟩ := hpos
  have hzero_xi : ∫ f in Set.Icc P.fMin P.fMax,
      (if 0 < P.snrIdeal f then P.xiBF i₀ f else 0) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [h_ae_zero] with f hf
    by_cases hS : 0 < P.snrIdeal f
    · exfalso
      have h1 : 0 < 1 + P.snrIdeal f * T f := by nlinarith [hT_nn f]
      have h2 : 1 + P.snrIdeal f * T f < 1 + P.snrIdeal f := by nlinarith [hT_lt1 f]
      have hlt : Real.logb 2 (1 + P.snrIdeal f * T f) < Real.logb 2 (1 + P.snrIdeal f) :=
        Real.logb_lt_logb (by norm_num) h1 h2
      have h0 : Real.logb 2 (1 + P.snrIdeal f) - Real.logb 2 (1 + P.snrIdeal f * T f) = 0 := hf
      linarith
    · simp [hS]
  linarith

end Papers.arxiv_2310_09723
