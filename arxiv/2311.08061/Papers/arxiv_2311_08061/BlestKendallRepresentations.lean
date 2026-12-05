module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shital Saha and Suchandan Kayal,
"Copula-based extropy measures, properties and dependence in bivariate distributions",
arXiv:2311.08061 (v1), https://arxiv.org/abs/2311.08061.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv-2311.08061/README.md.
-/

public import Papers.arxiv_2311_08061.DependenceBounds

import PaperLib.Statistics.Dependence.Copula.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv

/-!
# Blest's Rank Correlation and Smooth-Density Kendall's Tau Representations

This module formalizes the integral and linear-moment representations of Blest's rank
correlation `η` and smooth-density Kendall's `τ` in Section 5 (lines 1038--1176) of Saha and
Kayal (`arXiv:2311.08061v1`):
1. Blest's rank correlation `Copula.blestEta` (`η`), its concordance monotonicity, independence
   normalization, linear-moment bridge (`blestEta_eq_sub_weightedCumExtropy`), and survival
   copula representation (`\label{eq5.17}`--Remark 5.3).
2. Smooth-density formulas for Kendall's `τ`
   (`Copula.kendallTau_measure_eq_integral_of_continuousOn` and the survival analogue
   `\label{eq5.18}`).

## Main declarations

* `Papers.«arxiv-2311.08061».Copula.blestEta`,
  `Papers.«arxiv-2311.08061».Copula.blestEta_eq_integral_survival`: Blest's rank correlation `η`
  and its survival copula integral identity.
* `Papers.«arxiv-2311.08061».Copula.kendallTau_measure_eq_integral_of_continuousOn`,
  `Papers.«arxiv-2311.08061».Copula.kendallTau_measure_eq_integral_survival_of_continuousOn`:
  smooth-density Kendall's `τ` formulas.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_08061

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open ProbabilityTheory.Copula
open scoped ENNReal MeasureTheory ProbabilityTheory

private lemma integrable_of_continuous_compact {α : Type*} [TopologicalSpace α] [CompactSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] {μ : Measure α} [IsFiniteMeasureOnCompacts μ]
    {f : α → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private lemma integral_unitInterval_eq_intervalIntegral (f : ℝ → ℝ) :
    (∫ u : unitInterval, f u) = ∫ u in (0 : ℝ)..1, f u := by
  have hmp := unitInterval.measurePreserving_coe
  have hme := unitInterval.measurableEmbedding_coe
  have h1 : (∫ u : unitInterval, f u) = ∫ u in Set.Icc (0 : ℝ) 1, f u :=
    (hme.integral_map (μ := volume) f).symm.trans (by rw [hmp.map_eq])
  rw [h1, MeasureTheory.integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le zero_le_one]

private lemma integral_prod_unitInterval_eq_setIntegral (F : ℝ × ℝ → ℝ) :
    (∫ p : unitInterval × unitInterval, F (p.1, p.2)) =
      ∫ z in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, F z := by
  have hmp : MeasurePreserving (Prod.map ((↑) : unitInterval → ℝ) ((↑) : unitInterval → ℝ))
      (volume : Measure (unitInterval × unitInterval))
      ((volume : Measure (ℝ × ℝ)).restrict (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) := by
    rw [Measure.volume_eq_prod unitInterval unitInterval, Measure.volume_eq_prod ℝ ℝ,
      ← Measure.prod_restrict]
    exact unitInterval.measurePreserving_coe.prod unitInterval.measurePreserving_coe
  have hme := unitInterval.measurableEmbedding_coe.prodMap unitInterval.measurableEmbedding_coe
  exact (hme.integral_map (μ := volume) F).symm.trans (by rw [hmp.map_eq])

private lemma integral_prod_unitInterval_eq_iterated (F : ℝ → ℝ → ℝ)
    (hF : Continuous (fun z : ℝ × ℝ ↦ F z.1 z.2)) :
    (∫ p : unitInterval × unitInterval, F p.1 p.2) =
      ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, F u v := by
  have hc : Continuous (fun p : unitInterval × unitInterval ↦ F p.1 p.2) :=
    hF.comp (continuous_subtype_val.prodMap continuous_subtype_val)
  rw [Measure.volume_eq_prod unitInterval unitInterval,
    MeasureTheory.integral_prod _ (integrable_of_continuous_compact hc)]
  simp_rw [integral_unitInterval_eq_intervalIntegral]
  exact integral_unitInterval_eq_intervalIntegral (fun u ↦ ∫ v in (0 : ℝ)..1, F u v)

private lemma integral_prod_unitInterval_symm (F : unitInterval × unitInterval → ℝ) :
    (∫ p : unitInterval × unitInterval, F (unitInterval.symm p.1, unitInterval.symm p.2)) =
      ∫ p : unitInterval × unitInterval, F p := by
  have hmp : MeasurePreserving
      (Prod.map unitInterval.symmMeasurableEquiv unitInterval.symmMeasurableEquiv)
      volume volume := by
    rw [Measure.volume_eq_prod unitInterval unitInterval]
    exact unitInterval.measurePreserving_symm.prod unitInterval.measurePreserving_symm
  have hme := unitInterval.symmMeasurableEquiv.measurableEmbedding.prodMap
    unitInterval.symmMeasurableEquiv.measurableEmbedding
  exact (hme.integral_map (μ := volume) F).symm.trans (by rw [hmp.map_eq])

namespace Copula

/-- **Blest's measure of rank correlation** `η = 24 ∫_{[0, 1]^2} (1 - u) C(u, v) du dv - 2`
(Section 5, line 1042 of `arXiv:2311.08061v1`). -/
def blestEta (C : Copula) : ℝ :=
  24 * (∫ p : unitInterval × unitInterval, (1 - (p.1 : ℝ)) * C p.1 p.2) - 2

theorem blestEta_def (C : Copula) :
  blestEta C = 24 * (∫ p : unitInterval × unitInterval, (1 - (p.1 : ℝ)) * C p.1 p.2) - 2 :=
  (rfl)

/-- Concordance monotonicity of Blest's rank correlation: `C₁ ≤ C₂ → blestEta C₁ ≤ blestEta C₂`. -/
theorem blestEta_mono {C₁ C₂ : Copula} (h : C₁ ≤ C₂) : blestEta C₁ ≤ blestEta C₂ := by
  rw [blestEta_def, blestEta_def]
  have h1 :
      Integrable (fun p : unitInterval × unitInterval ↦ (1 - (p.1 : ℝ)) * C₁ p.1 p.2) volume :=
    integrable_of_continuous_compact
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        C₁.continuous_uncurry)
  have h2 :
      Integrable (fun p : unitInterval × unitInterval ↦ (1 - (p.1 : ℝ)) * C₂ p.1 p.2) volume :=
    integrable_of_continuous_compact
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        C₂.continuous_uncurry)
  refine sub_le_sub_right
    (mul_le_mul_of_nonneg_left (integral_mono h1 h2 fun p ↦ ?_) (by norm_num)) _
  exact mul_le_mul_of_nonneg_left (h p.1 p.2) (unitInterval.one_sub_nonneg p.1)

/-- Blest's rank correlation vanishes on the independence copula (`blestEta indep = 0`). -/
@[simp] theorem blestEta_indep : blestEta ProbabilityTheory.Copula.indep = 0 := by
  rw [blestEta_def]
  have hfun : (fun p : unitInterval × unitInterval ↦ (1 - (p.1 : ℝ)) * indep p.1 p.2) =
      fun p ↦ (1 - (p.1 : ℝ)) * ((p.1 : ℝ) * (p.2 : ℝ)) := by
    ext p; simp only [indep_apply]
  rw [hfun, integral_prod_unitInterval_eq_iterated
    (fun u v : ℝ ↦ (1 - u) * (u * v)) (by fun_prop)]
  have hinner : ∀ u : ℝ, (∫ v in (0 : ℝ)..1, (1 - u) * (u * v)) = (1 - u) * u / 2 := fun u ↦ by
    have hfun' : (fun v : ℝ ↦ (1 - u) * (u * v)) = fun v ↦ ((1 - u) * u) * v := by ext v; ring
    rw [hfun', intervalIntegral.integral_const_mul, integral_id]; ring
  simp_rw [hinner]
  have hfun2 : (fun u : ℝ ↦ (1 - u) * u / 2) =
      fun u ↦ (1 / 2 : ℝ) * u - (1 / 2 : ℝ) * u ^ 2 := by ext u; ring
  have hi1 : IntervalIntegrable (fun u : ℝ ↦ (1 / 2 : ℝ) * u) volume 0 1 :=
    (by fun_prop : Continuous fun u : ℝ ↦ (1 / 2 : ℝ) * u).intervalIntegrable 0 1
  have hi2 : IntervalIntegrable (fun u : ℝ ↦ (1 / 2 : ℝ) * u ^ 2) volume 0 1 :=
    (by fun_prop : Continuous fun u : ℝ ↦ (1 / 2 : ℝ) * u ^ 2).intervalIntegrable 0 1
  rw [hfun2, intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_id, integral_pow]
  norm_num

/-- **Linear-moment decomposition of Blest's rank correlation**:
`blestEta C = 2 * C.spearmanRho - 96 * weightedCumExtropy C + 4`. -/
theorem blestEta_eq_sub_weightedCumExtropy (C : Copula) :
    blestEta C = 2 * C.spearmanRho - 96 * weightedCumExtropy C + 4 := by
  rw [blestEta_def, spearmanRho_def, weightedCumExtropy_def]
  have h1 : Integrable (fun p : unitInterval × unitInterval ↦ (C p.1 p.2 : ℝ)) volume :=
    integrable_of_continuous_compact C.continuous_uncurry
  have h2 : Integrable (fun p : unitInterval × unitInterval ↦ (p.1 : ℝ) * C p.1 p.2) volume :=
    integrable_of_continuous_compact
      ((continuous_subtype_val.comp continuous_fst).mul C.continuous_uncurry)
  have hfun : (fun p : unitInterval × unitInterval ↦ (1 - (p.1 : ℝ)) * C p.1 p.2) =
      fun p : unitInterval × unitInterval ↦ (C p.1 p.2 : ℝ) - (p.1 : ℝ) * C p.1 p.2 := by
    ext p; ring
  have hsub : (∫ p : unitInterval × unitInterval, ((C p.1 p.2 : ℝ) - (p.1 : ℝ) * C p.1 p.2)) =
      (∫ p : unitInterval × unitInterval, C p.1 p.2) -
        ∫ p : unitInterval × unitInterval, (p.1 : ℝ) * C p.1 p.2 := integral_sub h1 h2
  rw [hfun, hsub]
  ring

/-- **Survival copula formula for Blest's rank correlation** (`Remark 5.3`, line 1173):
`24 ∫_{[0, 1]^2} u C̄(u, v) du dv - 4 = blestEta C`. -/
theorem blestEta_eq_integral_survival (C : Copula) :
    24 * (∫ p : unitInterval × unitInterval, (p.1 : ℝ) * C.survival p.1 p.2) - 4 = blestEta C := by
  rw [← integral_prod_unitInterval_symm
    (fun p : unitInterval × unitInterval ↦ (p.1 : ℝ) * C.survival p.1 p.2), blestEta_def]
  have hfun : (fun p : unitInterval × unitInterval ↦
      ((unitInterval.symm p.1 : unitInterval) : ℝ) *
        C.survival (unitInterval.symm p.1) (unitInterval.symm p.2)) =
      fun p : unitInterval × unitInterval ↦
        ((1 - (p.1 : ℝ)) ^ 2 - (1 - (p.1 : ℝ)) * (p.2 : ℝ)) +
          (1 - (p.1 : ℝ)) * C p.1 p.2 := by
    ext p
    simp only [survival_apply, unitInterval.symm_symm, unitInterval.coe_symm_eq]
    ring
  have ha : Integrable (fun p : unitInterval × unitInterval ↦ (1 - (p.1 : ℝ)) ^ 2) volume :=
    integrable_of_continuous_compact
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).pow 2)
  have hb : Integrable
      (fun p : unitInterval × unitInterval ↦ (1 - (p.1 : ℝ)) * (p.2 : ℝ)) volume :=
    integrable_of_continuous_compact
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (continuous_subtype_val.comp continuous_snd))
  have hc : Integrable
      (fun p : unitInterval × unitInterval ↦ (1 - (p.1 : ℝ)) * C p.1 p.2) volume :=
    integrable_of_continuous_compact
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        C.continuous_uncurry)
  have ha_val : (∫ p : unitInterval × unitInterval, (1 - (p.1 : ℝ)) ^ 2) = 1 / 3 := by
    rw [integral_prod_unitInterval_eq_iterated (fun u _ : ℝ ↦ (1 - u) ^ 2) (by fun_prop)]
    have h1 : ∀ u : ℝ, (∫ _ in (0 : ℝ)..1, (1 - u) ^ 2) = (1 - u) ^ 2 := fun u ↦ by
      rw [intervalIntegral.integral_const]; norm_num
    simp_rw [h1]
    have h2 : (fun u : ℝ ↦ (1 - u) ^ 2) = fun u ↦ (1 : ℝ) - 2 * u + u ^ 2 := by ext u; ring
    have hi1 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 1 := intervalIntegrable_const
    have hi2 : IntervalIntegrable (fun u : ℝ ↦ 2 * u) volume 0 1 :=
      (by fun_prop : Continuous fun u : ℝ ↦ 2 * u).intervalIntegrable 0 1
    have hi3 : IntervalIntegrable (fun u : ℝ ↦ u ^ 2) volume 0 1 :=
      (by fun_prop : Continuous fun u : ℝ ↦ u ^ 2).intervalIntegrable 0 1
    rw [h2, intervalIntegral.integral_add (hi1.sub hi2) hi3, intervalIntegral.integral_sub hi1 hi2,
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id,
      integral_pow]
    norm_num
  have hb_val : (∫ p : unitInterval × unitInterval, (1 - (p.1 : ℝ)) * (p.2 : ℝ)) = 1 / 4 := by
    rw [integral_prod_unitInterval_eq_iterated (fun u v : ℝ ↦ (1 - u) * v) (by fun_prop)]
    have h1 : ∀ u : ℝ, (∫ v in (0 : ℝ)..1, (1 - u) * v) = (1 - u) / 2 := fun u ↦ by
      rw [intervalIntegral.integral_const_mul, integral_id]; ring
    simp_rw [h1]
    have h2 : (fun u : ℝ ↦ (1 - u) / 2) = fun u ↦ (1 / 2 : ℝ) - (1 / 2 : ℝ) * u := by ext u; ring
    have hi1 : IntervalIntegrable (fun _ : ℝ ↦ (1 / 2 : ℝ)) volume 0 1 := intervalIntegrable_const
    have hi2 : IntervalIntegrable (fun u : ℝ ↦ (1 / 2 : ℝ) * u) volume 0 1 :=
      (by fun_prop : Continuous fun u : ℝ ↦ (1 / 2 : ℝ) * u).intervalIntegrable 0 1
    rw [h2, intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, integral_id]
    norm_num
  have hadd : (∫ p : unitInterval × unitInterval,
      (((1 - (p.1 : ℝ)) ^ 2 - (1 - (p.1 : ℝ)) * (p.2 : ℝ)) + (1 - (p.1 : ℝ)) * C p.1 p.2)) =
      (∫ p : unitInterval × unitInterval, ((1 - (p.1 : ℝ)) ^ 2 - (1 - (p.1 : ℝ)) * (p.2 : ℝ))) +
        ∫ p : unitInterval × unitInterval, (1 - (p.1 : ℝ)) * C p.1 p.2 :=
    integral_add (ha.sub hb) hc
  have hsub : (∫ p : unitInterval × unitInterval,
      ((1 - (p.1 : ℝ)) ^ 2 - (1 - (p.1 : ℝ)) * (p.2 : ℝ))) =
      (∫ p : unitInterval × unitInterval, (1 - (p.1 : ℝ)) ^ 2) -
        ∫ p : unitInterval × unitInterval, (1 - (p.1 : ℝ)) * (p.2 : ℝ) :=
    integral_sub ha hb
  rw [hfun, hadd, hsub, ha_val, hb_val]
  ring

/-- **Smooth-density formula for Kendall's tau** (Section 5, line 1041):
when `C` has continuous nonnegative density `c` on `[0, 1]^2`,
`kendallTau C.measure = 4 ∫_{[0, 1]^2} c(u, v) C(u, v) du dv - 1`. -/
theorem kendallTau_measure_eq_integral_of_continuousOn (C : Copula) {c : ℝ × ℝ → ℝ}
    (hc_cont : ContinuousOn c (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1))
    (hc_nn : ∀ z ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, 0 ≤ c z)
    (hC : ∀ u v : unitInterval, C u v = ∫ x in (0 : ℝ)..u, ∫ y in (0 : ℝ)..v, c (x, y)) :
    kendallTau C.measure =
      4 * (∫ p : unitInterval × unitInterval, c (p.1, p.2) * C p.1 p.2) - 1 := by
  let S : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  have hS_meas : MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
  have hc_int : IntegrableOn c S volume :=
    hc_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hset : (∫ z, jointCdf C.measure z.1 z.2 ∂C.measure) = ∫ z in S, c z * C.cdf z.1 z.2 := by
    have hcdf : ∀ z : ℝ × ℝ, jointCdf C.measure z.1 z.2 = C.cdf z.1 z.2 :=
      fun z ↦ jointCdf_measure C z.1 z.2
    simp_rw [hcdf]
    rw [measure_eq_withDensity_of_continuousOn C hc_cont hc_nn hC,
      integral_withDensity_eq_integral_toReal_smul₀ hc_int.aemeasurable.ennreal_ofReal
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine setIntegral_congr_ae hS_meas (Eventually.of_forall fun z hz ↦ ?_)
    rw [ENNReal.toReal_ofReal (hc_nn z hz), smul_eq_mul]
  have hunit : (∫ p : unitInterval × unitInterval, c (p.1, p.2) * C p.1 p.2) =
      ∫ z in S, c z * C.cdf z.1 z.2 := by
    have hfun : (fun p : unitInterval × unitInterval ↦ c (p.1, p.2) * C p.1 p.2) =
        fun p : unitInterval × unitInterval ↦ c (p.1, p.2) * C.cdf p.1 p.2 := by
      ext p
      rw [C.cdf_def, Set.projIcc_val, Set.projIcc_val]
    rw [hfun, integral_prod_unitInterval_eq_setIntegral (fun z ↦ c z * C.cdf z.1 z.2)]
  rw [kendallTau_eq_four_mul_integral_jointCdf_sub_one C.measure, hset, hunit]

/-- **Survival smooth-density formula for Kendall's tau** (`\label{eq5.18}`, line 1172):
when `C` has continuous nonnegative density `c` on `[0, 1]^2`,
`4 ∫_{[0, 1]^2} c(1 - u, 1 - v) (C̄(u, v) - u - v + 1) du dv - 1 = kendallTau C.measure`. -/
theorem kendallTau_measure_eq_integral_survival_of_continuousOn (C : Copula) {c : ℝ × ℝ → ℝ}
    (hc_cont : ContinuousOn c (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1))
    (hc_nn : ∀ z ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, 0 ≤ c z)
    (hC : ∀ u v : unitInterval, C u v = ∫ x in (0 : ℝ)..u, ∫ y in (0 : ℝ)..v, c (x, y)) :
    4 * (∫ p : unitInterval × unitInterval,
      c (1 - (p.1 : ℝ), 1 - (p.2 : ℝ)) * (C.survival p.1 p.2 - (p.1 : ℝ) - (p.2 : ℝ) + 1)) - 1 =
      kendallTau C.measure := by
  rw [kendallTau_measure_eq_integral_of_continuousOn C hc_cont hc_nn hC,
    ← integral_prod_unitInterval_symm
      (fun p : unitInterval × unitInterval ↦ c (p.1, p.2) * C p.1 p.2)]
  congr 1; congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
  simp only [survival_apply, unitInterval.coe_symm_eq]
  ring

end Copula

end Papers.arxiv_2311_08061

end

end
