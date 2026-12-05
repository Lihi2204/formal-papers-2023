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

/-!
# Daniels' Universal Inequality Between Spearman's Rho and Kendall's Tau

This module formalizes Daniels' universal inequality (`\label{eq5.3}`, Daniels 1950; cited in
Section 5, line 1044 of Saha and Kayal, `arXiv:2311.08061v1`), proving
`-1 ≤ 3 * τ - 2 * ρ ≤ 1` for every bivariate probability measure `π` with atom-free marginals
(`daniels_ineq`) and for every copula `C` (`Copula.daniels_ineq`), together with `L^2`
probability-integral-transform identities used in rank-correlation inequalities.

## Main declarations

* `Papers.«arxiv-2311.08061».daniels_ineq`,
  `Papers.«arxiv-2311.08061».Copula.daniels_ineq`: Daniels' universal inequality
  `-1 ≤ 3 * τ - 2 * ρ ≤ 1`.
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

/-- Reflection of the second coordinate negates Spearman's `ρ` of a copula. -/
theorem spearmanRho_flipSnd (C : Copula) :
    (Copula.flipSnd C).spearmanRho = -C.spearmanRho := by
  rw [spearmanRho_def, spearmanRho_def]
  have h2 : Integrable (fun p : unitInterval × unitInterval ↦ (p.1 : ℝ)) volume :=
    integrable_of_continuous_compact (continuous_subtype_val.comp continuous_fst)
  have h3 : Integrable
      (fun p : unitInterval × unitInterval ↦ C p.1 (unitInterval.symm p.2)) volume := by
    have hcont : Continuous (fun p : unitInterval × unitInterval ↦ (p.1, unitInterval.symm p.2)) :=
      continuous_fst.prodMk
        (Continuous.subtype_mk
          (continuous_const.sub (continuous_subtype_val.comp continuous_snd)) _)
    exact integrable_of_continuous_compact (C.continuous_uncurry.comp hcont)
  have hfun : (fun p : unitInterval × unitInterval ↦ (Copula.flipSnd C) p.1 p.2) =
      fun p ↦ (p.1 : ℝ) - C p.1 (unitInterval.symm p.2) := by
    ext p; rw [Copula.flipSnd_apply]
  have hp1 : (∫ p : unitInterval × unitInterval, (p.1 : ℝ)) = 1 / 2 := by
    rw [integral_prod_unitInterval_eq_iterated (fun u _ : ℝ ↦ u) (by fun_prop)]
    have hi : ∀ u : ℝ, (∫ _ in (0 : ℝ)..1, u) = u := fun u ↦ by
      rw [intervalIntegral.integral_const]; norm_num
    simp_rw [hi, integral_id]; norm_num
  have hsymm : (∫ p : unitInterval × unitInterval, C p.1 (unitInterval.symm p.2)) =
      ∫ p : unitInterval × unitInterval, C p.1 p.2 := by
    let e : (unitInterval × unitInterval) ≃ᵐ (unitInterval × unitInterval) :=
      (MeasurableEquiv.refl unitInterval).prodCongr unitInterval.symmMeasurableEquiv
    have hmp : MeasurePreserving e volume volume := by
      rw [Measure.volume_eq_prod unitInterval unitInterval]
      exact (MeasurePreserving.id volume).prod unitInterval.measurePreserving_symm
    exact (e.measurableEmbedding.integral_map (μ := volume)
      (fun p : unitInterval × unitInterval ↦ C p.1 p.2)).symm.trans (by rw [hmp.map_eq])
  rw [hfun, integral_sub h2 h3, hp1, hsymm]
  ring

private lemma map_cdf_fst_eq (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    [NullSingletonClass π.fst] :
    π.map (fun z : ℝ × ℝ ↦ cdf π.fst z.1) = volume.restrict (Set.Icc (0 : ℝ) 1) := by
  have hcomp : (fun z : ℝ × ℝ ↦ cdf π.fst z.1) = cdf π.fst ∘ Prod.fst := rfl
  rw [hcomp, ← Measure.map_map (monotone_cdf π.fst).measurable measurable_fst]
  exact π.fst.cdf_map_eq_volume_restrict

private lemma map_cdf_snd_eq (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    [NullSingletonClass π.snd] :
    π.map (fun z : ℝ × ℝ ↦ cdf π.snd z.2) = volume.restrict (Set.Icc (0 : ℝ) 1) := by
  have hcomp : (fun z : ℝ × ℝ ↦ cdf π.snd z.2) = cdf π.snd ∘ Prod.snd := rfl
  rw [hcomp, ← Measure.map_map (monotone_cdf π.snd).measurable measurable_snd]
  exact π.snd.cdf_map_eq_volume_restrict

/-- Probability integral transform expectation along the first marginal of `π`. -/
theorem integral_poly_cdf_fst (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    [NullSingletonClass π.fst] (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ z, f (cdf π.fst z.1) ∂π) = ∫ u in (0 : ℝ)..1, f u := by
  have hm : Measurable (fun z : ℝ × ℝ ↦ cdf π.fst z.1) :=
    (monotone_cdf π.fst).measurable.comp measurable_fst
  rw [← integral_map hm.aemeasurable hf.aestronglyMeasurable, map_cdf_fst_eq,
    MeasureTheory.integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le zero_le_one]

/-- Probability integral transform expectation along the second marginal of `π`. -/
theorem integral_poly_cdf_snd (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    [NullSingletonClass π.snd] (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ z, f (cdf π.snd z.2) ∂π) = ∫ u in (0 : ℝ)..1, f u := by
  have hm : Measurable (fun z : ℝ × ℝ ↦ cdf π.snd z.2) :=
    (monotone_cdf π.snd).measurable.comp measurable_snd
  rw [← integral_map hm.aemeasurable hf.aestronglyMeasurable, map_cdf_snd_eq,
    MeasureTheory.integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le zero_le_one]

private lemma integral_cdf_fst (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    [NullSingletonClass π.fst] :
    (∫ z, cdf π.fst z.1 ∂π) = 1 / 2 := by
  have h := integral_poly_cdf_fst π (fun t : ℝ ↦ t) continuous_id
  rw [h, integral_id]; norm_num

private lemma integral_cdf_snd (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    [NullSingletonClass π.snd] :
    (∫ z, cdf π.snd z.2 ∂π) = 1 / 2 := by
  have h := integral_poly_cdf_snd π (fun t : ℝ ↦ t) continuous_id
  rw [h, integral_id]; norm_num

private lemma integral_cdf_fst_mul_snd (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    [NullSingletonClass π.fst] [NullSingletonClass π.snd] :
    (∫ z, cdf π.fst z.1 * cdf π.snd z.2 ∂π) = ((sklarCopula π).spearmanRho + 3) / 12 := by
  let _ : NullSingletonClass (π.map Prod.fst) := inferInstanceAs (NullSingletonClass π.fst)
  let _ : NullSingletonClass (π.map Prod.snd) := inferInstanceAs (NullSingletonClass π.snd)
  have hgrade := spearmanGradeCorr_eq_spearmanRho_sklarCopula (μ := π)
    measurable_fst.aemeasurable measurable_snd.aemeasurable
  have hfst_map : π.map Prod.fst = π.fst := rfl
  have hsnd_map : π.map Prod.snd = π.snd := rfl
  have hid_map : π.map (fun ω : ℝ × ℝ ↦ (ω.1, ω.2)) = π := Measure.map_id
  rw [spearmanGradeCorr_def, pearsonCorr_def, hfst_map, hsnd_map] at hgrade
  simp_rw [hid_map] at hgrade
  let U : ℝ × ℝ → ℝ := cdf π.fst ∘ Prod.fst
  let V : ℝ × ℝ → ℝ := cdf π.snd ∘ Prod.snd
  have hU_meas : Measurable U := (monotone_cdf π.fst).measurable.comp measurable_fst
  have hV_meas : Measurable V := (monotone_cdf π.snd).measurable.comp measurable_snd
  have hU_bdd : ∀ z, ‖U z‖ ≤ 1 := fun z ↦ by
    dsimp only [U, Function.comp_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (cdf_nonneg π.fst z.1)]; exact cdf_le_one π.fst z.1
  have hV_bdd : ∀ z, ‖V z‖ ≤ 1 := fun z ↦ by
    dsimp only [V, Function.comp_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (cdf_nonneg π.snd z.2)]; exact cdf_le_one π.snd z.2
  have hU_Lp : MemLp U 2 π := MemLp.of_bound hU_meas.aestronglyMeasurable 1
    (Filter.Eventually.of_forall hU_bdd)
  have hV_Lp : MemLp V 2 π := MemLp.of_bound hV_meas.aestronglyMeasurable 1
    (Filter.Eventually.of_forall hV_bdd)
  have hEU : π[U] = 1 / 2 := integral_cdf_fst π
  have hEV : π[V] = 1 / 2 := integral_cdf_snd π
  have hpoly_var : (∫ t in (0 : ℝ)..1, (t - 1 / 2) ^ 2) = 1 / 12 := by
    have hf : (fun t : ℝ ↦ (t - 1 / 2) ^ 2) = fun t ↦ (t ^ 2 - t) + (1 / 4 : ℝ) := by ext t; ring
    have hi1 : IntervalIntegrable (fun t : ℝ ↦ t ^ 2) volume 0 1 :=
      (by fun_prop : Continuous fun t : ℝ ↦ t ^ 2).intervalIntegrable 0 1
    have hi2 : IntervalIntegrable (fun t : ℝ ↦ t) volume 0 1 :=
      continuous_id.intervalIntegrable 0 1
    have hi3 : IntervalIntegrable (fun _ : ℝ ↦ (1 / 4 : ℝ)) volume 0 1 := intervalIntegrable_const
    rw [hf, intervalIntegral.integral_add (hi1.sub hi2) hi3, intervalIntegral.integral_sub hi1 hi2,
      integral_pow, integral_id, intervalIntegral.integral_const]
    norm_num
  have hVarU : Var[U; π] = 1 / 12 := by
    rw [variance_eq_integral hU_meas.aemeasurable, hEU]
    change (∫ z, (cdf π.fst z.1 - 1 / 2) ^ 2 ∂π) = 1 / 12
    rw [integral_poly_cdf_fst π (fun t : ℝ ↦ (t - 1 / 2) ^ 2) (by fun_prop), hpoly_var]
  have hVarV : Var[V; π] = 1 / 12 := by
    rw [variance_eq_integral hV_meas.aemeasurable, hEV]
    change (∫ z, (cdf π.snd z.2 - 1 / 2) ^ 2 ∂π) = 1 / 12
    rw [integral_poly_cdf_snd π (fun t : ℝ ↦ (t - 1 / 2) ^ 2) (by fun_prop), hpoly_var]
  rw [covariance_eq_sub hU_Lp hV_Lp, hEU, hEV, hVarU, hVarV] at hgrade
  have hsq12 : √(1 / 12 : ℝ) * √(1 / 12 : ℝ) = 1 / 12 :=
    Real.mul_self_sqrt (by norm_num)
  rw [hsq12] at hgrade
  have hUV_eq : π[U * V] = ∫ z, cdf π.fst z.1 * cdf π.snd z.2 ∂π := rfl
  rw [hUV_eq] at hgrade
  linarith

/-- Second moment of the difference of marginal probability integral transforms. -/
theorem integral_diff_cdf_sq (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    [NullSingletonClass π.fst] [NullSingletonClass π.snd] :
    (∫ z, (cdf π.snd z.2 - cdf π.fst z.1) ^ 2 ∂π) =
      (1 - (sklarCopula π).spearmanRho) / 6 := by
  have hU_meas : Measurable (fun z : ℝ × ℝ ↦ cdf π.fst z.1) :=
    (monotone_cdf π.fst).measurable.comp measurable_fst
  have hV_meas : Measurable (fun z : ℝ × ℝ ↦ cdf π.snd z.2) :=
    (monotone_cdf π.snd).measurable.comp measurable_snd
  have hU2 : Integrable (fun z : ℝ × ℝ ↦ (cdf π.fst z.1) ^ 2) π :=
    Integrable.of_bound (hU_meas.pow_const 2).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        nlinarith [cdf_nonneg π.fst z.1, cdf_le_one π.fst z.1])
  have hV2 : Integrable (fun z : ℝ × ℝ ↦ (cdf π.snd z.2) ^ 2) π :=
    Integrable.of_bound (hV_meas.pow_const 2).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        nlinarith [cdf_nonneg π.snd z.2, cdf_le_one π.snd z.2])
  have hUV : Integrable (fun z : ℝ × ℝ ↦ 2 * (cdf π.fst z.1 * cdf π.snd z.2)) π :=
    Integrable.of_bound ((hU_meas.mul hV_meas).const_mul 2).aestronglyMeasurable 2
      (Filter.Eventually.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg
          (mul_nonneg (by norm_num) (mul_nonneg (cdf_nonneg _ _) (cdf_nonneg _ _)))]
        nlinarith [cdf_nonneg π.fst z.1, cdf_le_one π.fst z.1,
          cdf_nonneg π.snd z.2, cdf_le_one π.snd z.2])
  have hfun : (fun z : ℝ × ℝ ↦ (cdf π.snd z.2 - cdf π.fst z.1) ^ 2) =
      fun z : ℝ × ℝ ↦ ((cdf π.snd z.2) ^ 2 + (cdf π.fst z.1) ^ 2) -
        2 * (cdf π.fst z.1 * cdf π.snd z.2) := by ext z; ring
  have hU2_val : (∫ z, (cdf π.fst z.1) ^ 2 ∂π) = 1 / 3 := by
    rw [integral_poly_cdf_fst π (fun t : ℝ ↦ t ^ 2) (by fun_prop), integral_pow]; norm_num
  have hV2_val : (∫ z, (cdf π.snd z.2) ^ 2 ∂π) = 1 / 3 := by
    rw [integral_poly_cdf_snd π (fun t : ℝ ↦ t ^ 2) (by fun_prop), integral_pow]; norm_num
  have hsub : (∫ z : ℝ × ℝ, (((cdf π.snd z.2) ^ 2 + (cdf π.fst z.1) ^ 2) -
      2 * (cdf π.fst z.1 * cdf π.snd z.2)) ∂π) =
      (∫ z : ℝ × ℝ, ((cdf π.snd z.2) ^ 2 + (cdf π.fst z.1) ^ 2) ∂π) -
        ∫ z : ℝ × ℝ, 2 * (cdf π.fst z.1 * cdf π.snd z.2) ∂π :=
    integral_sub (hV2.add hU2) hUV
  have hadd : (∫ z : ℝ × ℝ, ((cdf π.snd z.2) ^ 2 + (cdf π.fst z.1) ^ 2) ∂π) =
      (∫ z : ℝ × ℝ, (cdf π.snd z.2) ^ 2 ∂π) + ∫ z : ℝ × ℝ, (cdf π.fst z.1) ^ 2 ∂π :=
    integral_add hV2 hU2
  rw [hfun, hsub, hadd, integral_const_mul, hV2_val, hU2_val, integral_cdf_fst_mul_snd]
  ring

private lemma daniels_upper (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    [NullSingletonClass π.fst] [NullSingletonClass π.snd] :
    3 * kendallTau π - 2 * (sklarCopula π).spearmanRho ≤ 1 := by
  let a : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun p ↦ if p.1.1 < p.2.1 then 1 else 0
  let b : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun p ↦ if p.1.2 < p.2.2 then 1 else 0
  let Z : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun p ↦ a p - b p
  let W : ℝ × ℝ → ℝ := fun z ↦ cdf π.snd z.2 - cdf π.fst z.1
  have ha_meas : Measurable a :=
    Measurable.ite (measurableSet_lt (measurable_fst.comp measurable_fst)
      (measurable_fst.comp measurable_snd)) measurable_const measurable_const
  have hb_meas : Measurable b :=
    Measurable.ite (measurableSet_lt (measurable_snd.comp measurable_fst)
      (measurable_snd.comp measurable_snd)) measurable_const measurable_const
  have hZ_meas : Measurable Z := ha_meas.sub hb_meas
  have hW_meas : Measurable W :=
    ((monotone_cdf π.snd).measurable.comp measurable_snd).sub
      ((monotone_cdf π.fst).measurable.comp measurable_fst)
  have hZ_bdd : ∀ p, ‖Z p‖ ≤ 1 := fun p ↦ by
    dsimp only [Z, a, b]; split_ifs <;> norm_num
  have hW_bdd : ∀ z, ‖W z‖ ≤ 1 := fun z ↦ by
    dsimp only [W]; rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [cdf_nonneg π.fst z.1, cdf_le_one π.fst z.1,
      cdf_nonneg π.snd z.2, cdf_le_one π.snd z.2]
  have hZ2_int : Integrable (fun p ↦ (Z p) ^ 2) (π.prod π) :=
    Integrable.of_bound (hZ_meas.pow_const 2).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun p ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have := hZ_bdd p; rw [Real.norm_eq_abs] at this
        nlinarith [abs_nonneg (Z p), sq_abs (Z p)])
  -- 1. E[(Z)^2] = (1 - τ) / 2
  have hZ2_val : (∫ p, (Z p) ^ 2 ∂(π.prod π)) = (1 - kendallTau π) / 2 := by
    have hdiag1 : (π.prod π) {p : (ℝ × ℝ) × (ℝ × ℝ) | p.1.1 = p.2.1} = 0 := by
      have hs1 : MeasurableSet {p : (ℝ × ℝ) × (ℝ × ℝ) | p.1.1 = p.2.1} :=
        measurableSet_eq_fun (measurable_fst.comp measurable_fst)
          (measurable_fst.comp measurable_snd)
      rw [Measure.prod_apply hs1]
      refine lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun z₁ ↦ ?_)
      have hpre : Prod.mk z₁ ⁻¹' {p : (ℝ × ℝ) × (ℝ × ℝ) | p.1.1 = p.2.1} =
          Prod.fst ⁻¹' {z₁.1} := by ext z₂; simp [eq_comm]
      dsimp only [Pi.zero_apply]
      rw [hpre, ← Measure.map_apply measurable_fst (measurableSet_singleton z₁.1)]
      exact measure_singleton (μ := π.fst) z₁.1
    have hdiag2 : (π.prod π) {p : (ℝ × ℝ) × (ℝ × ℝ) | p.1.2 = p.2.2} = 0 := by
      have hs2 : MeasurableSet {p : (ℝ × ℝ) × (ℝ × ℝ) | p.1.2 = p.2.2} :=
        measurableSet_eq_fun (measurable_snd.comp measurable_fst)
          (measurable_snd.comp measurable_snd)
      rw [Measure.prod_apply hs2]
      refine lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun z₁ ↦ ?_)
      have hpre : Prod.mk z₁ ⁻¹' {p : (ℝ × ℝ) × (ℝ × ℝ) | p.1.2 = p.2.2} =
          Prod.snd ⁻¹' {z₁.2} := by ext z₂; simp [eq_comm]
      dsimp only [Pi.zero_apply]
      rw [hpre, ← Measure.map_apply measurable_snd (measurableSet_singleton z₁.2)]
      exact measure_singleton (μ := π.snd) z₁.2
    have hae : (fun p ↦ (Z p) ^ 2) =ᵐ[π.prod π]
        fun p ↦ (1 - concordanceKernel p.1 p.2) / 2 := by
      have hne1 : ∀ᵐ p ∂(π.prod π), p.1.1 ≠ p.2.1 :=
        compl_mem_ae_iff.mpr (by simpa [Set.compl_ofPred] using hdiag1)
      have hne2 : ∀ᵐ p ∂(π.prod π), p.1.2 ≠ p.2.2 :=
        compl_mem_ae_iff.mpr (by simpa [Set.compl_ofPred] using hdiag2)
      filter_upwards [hne1, hne2] with p hp1 hp2
      rw [concordanceKernel_eq_mul_sign]
      rcases lt_or_gt_of_ne hp1 with h1 | h1 <;> rcases lt_or_gt_of_ne hp2 with h2 | h2
      · have ha : a p = 1 := ite_eq_left h1
        have hb : b p = 1 := ite_eq_left h2
        have hs1 : Real.sign (p.1.1 - p.2.1) = -1 := Real.sign_of_neg (sub_neg.mpr h1)
        have hs2 : Real.sign (p.1.2 - p.2.2) = -1 := Real.sign_of_neg (sub_neg.mpr h2)
        dsimp only [Z]; rw [ha, hb, hs1, hs2]; norm_num
      · have ha : a p = 1 := ite_eq_left h1
        have hb : b p = 0 := ite_eq_right (not_lt.mpr h2.le)
        have hs1 : Real.sign (p.1.1 - p.2.1) = -1 := Real.sign_of_neg (sub_neg.mpr h1)
        have hs2 : Real.sign (p.1.2 - p.2.2) = 1 := Real.sign_of_pos (sub_pos.mpr h2)
        dsimp only [Z]; rw [ha, hb, hs1, hs2]; norm_num
      · have ha : a p = 0 := ite_eq_right (not_lt.mpr h1.le)
        have hb : b p = 1 := ite_eq_left h2
        have hs1 : Real.sign (p.1.1 - p.2.1) = 1 := Real.sign_of_pos (sub_pos.mpr h1)
        have hs2 : Real.sign (p.1.2 - p.2.2) = -1 := Real.sign_of_neg (sub_neg.mpr h2)
        dsimp only [Z]; rw [ha, hb, hs1, hs2]; norm_num
      · have ha : a p = 0 := ite_eq_right (not_lt.mpr h1.le)
        have hb : b p = 0 := ite_eq_right (not_lt.mpr h2.le)
        have hs1 : Real.sign (p.1.1 - p.2.1) = 1 := Real.sign_of_pos (sub_pos.mpr h1)
        have hs2 : Real.sign (p.1.2 - p.2.2) = 1 := Real.sign_of_pos (sub_pos.mpr h2)
        dsimp only [Z]; rw [ha, hb, hs1, hs2]; norm_num
    rw [integral_congr_ae hae, integral_div,
      integral_sub (integrable_const 1) (integrable_concordanceKernel π),
      integral_const, probReal_univ, one_smul, ← kendallTau_eq_integral π]
  -- 2. Conditional expectations of Z
  have hZ_right (z₁ : ℝ × ℝ) : (∫ z₂, Z (z₁, z₂) ∂π) = W z₁ := by
    have ha_eq : (fun z₂ : ℝ × ℝ ↦ a (z₁, z₂)) = (Prod.fst ⁻¹' Set.Ioi z₁.1).indicator 1 := by
      ext z₂; dsimp only [a]
      by_cases h : z₁.1 < z₂.1
      · rw [ite_eq_left h, Set.indicator_of_mem h, Pi.one_apply]
      · rw [ite_eq_right h, Set.indicator_of_notMem h]
    have hb_eq : (fun z₂ : ℝ × ℝ ↦ b (z₁, z₂)) = (Prod.snd ⁻¹' Set.Ioi z₁.2).indicator 1 := by
      ext z₂; dsimp only [b]
      by_cases h : z₁.2 < z₂.2
      · rw [ite_eq_left h, Set.indicator_of_mem h, Pi.one_apply]
      · rw [ite_eq_right h, Set.indicator_of_notMem h]
    have ha_int : (∫ z₂, a (z₁, z₂) ∂π) = 1 - cdf π.fst z₁.1 := by
      rw [ha_eq, integral_indicator_one (measurableSet_Ioi.preimage measurable_fst),
        ← map_measureReal_apply measurable_fst measurableSet_Ioi]
      exact Measure.measureReal_Ioi_eq_one_sub_cdf π.fst z₁.1
    have hb_int : (∫ z₂, b (z₁, z₂) ∂π) = 1 - cdf π.snd z₁.2 := by
      rw [hb_eq, integral_indicator_one (measurableSet_Ioi.preimage measurable_snd),
        ← map_measureReal_apply measurable_snd measurableSet_Ioi]
      exact Measure.measureReal_Ioi_eq_one_sub_cdf π.snd z₁.2
    have h1 : Integrable (fun z₂ : ℝ × ℝ ↦ a (z₁, z₂)) π := by
      rw [ha_eq]; exact (integrable_const (1 : ℝ)).indicator
        (measurableSet_Ioi.preimage measurable_fst)
    have h2 : Integrable (fun z₂ : ℝ × ℝ ↦ b (z₁, z₂)) π := by
      rw [hb_eq]; exact (integrable_const (1 : ℝ)).indicator
        (measurableSet_Ioi.preimage measurable_snd)
    rw [integral_sub h1 h2, ha_int, hb_int]; dsimp only [W]; ring
  have hZ_left (z₂ : ℝ × ℝ) : (∫ z₁, Z (z₁, z₂) ∂π) = -W z₂ := by
    have ha_eq : (fun z₁ : ℝ × ℝ ↦ a (z₁, z₂)) = (Prod.fst ⁻¹' Set.Iio z₂.1).indicator 1 := by
      ext z₁; dsimp only [a]
      by_cases h : z₁.1 < z₂.1
      · rw [ite_eq_left h, Set.indicator_of_mem h, Pi.one_apply]
      · rw [ite_eq_right h, Set.indicator_of_notMem h]
    have hb_eq : (fun z₁ : ℝ × ℝ ↦ b (z₁, z₂)) = (Prod.snd ⁻¹' Set.Iio z₂.2).indicator 1 := by
      ext z₁; dsimp only [b]
      by_cases h : z₁.2 < z₂.2
      · rw [ite_eq_left h, Set.indicator_of_mem h, Pi.one_apply]
      · rw [ite_eq_right h, Set.indicator_of_notMem h]
    have ha_int : (∫ z₁, a (z₁, z₂) ∂π) = cdf π.fst z₂.1 := by
      rw [ha_eq, integral_indicator_one (measurableSet_Iio.preimage measurable_fst),
        ← map_measureReal_apply measurable_fst measurableSet_Iio, cdf_eq_real]
      refine measureReal_eq_measureReal_of_null_sdiff Iio_subset_Iic_self ?_
      rw [measureReal_eq_zero_iff]
      exact measure_mono_null (fun x ⟨h1, h2⟩ ↦ le_antisymm h1 (not_lt.mp h2))
        (measure_singleton (μ := π.fst) _)
    have hb_int : (∫ z₁, b (z₁, z₂) ∂π) = cdf π.snd z₂.2 := by
      rw [hb_eq, integral_indicator_one (measurableSet_Iio.preimage measurable_snd),
        ← map_measureReal_apply measurable_snd measurableSet_Iio, cdf_eq_real]
      refine measureReal_eq_measureReal_of_null_sdiff Iio_subset_Iic_self ?_
      rw [measureReal_eq_zero_iff]
      exact measure_mono_null (fun x ⟨h1, h2⟩ ↦ le_antisymm h1 (not_lt.mp h2))
        (measure_singleton (μ := π.snd) _)
    have h1 : Integrable (fun z₁ : ℝ × ℝ ↦ a (z₁, z₂)) π := by
      rw [ha_eq]; exact (integrable_const (1 : ℝ)).indicator
        (measurableSet_Iio.preimage measurable_fst)
    have h2 : Integrable (fun z₁ : ℝ × ℝ ↦ b (z₁, z₂)) π := by
      rw [hb_eq]; exact (integrable_const (1 : ℝ)).indicator
        (measurableSet_Iio.preimage measurable_snd)
    rw [integral_sub h1 h2, ha_int, hb_int]; dsimp only [W]; ring
  -- 3. Cross terms and L2 norm of W(z₁) - W(z₂)
  have hZW1_int : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ Z p * W p.1) (π.prod π) :=
    Integrable.of_bound (hZ_meas.mul (hW_meas.comp measurable_fst)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun p ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        have := hZ_bdd p; have := hW_bdd p.1; rw [Real.norm_eq_abs] at *
        nlinarith [abs_nonneg (Z p), abs_nonneg (W p.1)])
  have hZW2_int : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ Z p * W p.2) (π.prod π) :=
    Integrable.of_bound (hZ_meas.mul (hW_meas.comp measurable_snd)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun p ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        have := hZ_bdd p; have := hW_bdd p.2; rw [Real.norm_eq_abs] at *
        nlinarith [abs_nonneg (Z p), abs_nonneg (W p.2)])
  have hW_int : Integrable W π :=
    Integrable.of_bound hW_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall hW_bdd)
  have hW2_int : Integrable (fun z ↦ (W z) ^ 2) π :=
    Integrable.of_bound (hW_meas.pow_const 2).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have := hW_bdd z; rw [Real.norm_eq_abs] at this
        nlinarith [abs_nonneg (W z), sq_abs (W z)])
  have hW_mean : (∫ z, W z ∂π) = 0 := by
    have hU_int : Integrable (fun z : ℝ × ℝ ↦ cdf π.fst z.1) π :=
      Integrable.of_bound
        ((monotone_cdf π.fst).measurable.comp measurable_fst).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun z ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (cdf_nonneg π.fst z.1)]; exact cdf_le_one π.fst z.1)
    have hV_int : Integrable (fun z : ℝ × ℝ ↦ cdf π.snd z.2) π :=
      Integrable.of_bound
        ((monotone_cdf π.snd).measurable.comp measurable_snd).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun z ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (cdf_nonneg π.snd z.2)]; exact cdf_le_one π.snd z.2)
    have hU_val : (∫ z, cdf π.fst z.1 ∂π) = 1 / 2 := integral_cdf_fst π
    have hV_val : (∫ z, cdf π.snd z.2 ∂π) = 1 / 2 := integral_cdf_snd π
    dsimp only [W]; rw [integral_sub hV_int hU_int, hV_val, hU_val]; norm_num
  have hZW1_val : (∫ p, Z p * W p.1 ∂(π.prod π)) = (1 - (sklarCopula π).spearmanRho) / 6 := by
    rw [integral_prod _ hZW1_int]
    simp_rw [integral_mul_const, hZ_right]
    have hfun : (fun z₁ : ℝ × ℝ ↦ W z₁ * W z₁) =
        fun z₁ ↦ (cdf π.snd z₁.2 - cdf π.fst z₁.1) ^ 2 := by
      ext z₁; dsimp only [W]; ring
    rw [hfun]
    exact integral_diff_cdf_sq π
  have hZW2_val :
      (∫ p, Z p * W p.2 ∂(π.prod π)) = -((1 - (sklarCopula π).spearmanRho) / 6) := by
    rw [integral_prod_symm (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ Z p * W p.2) hZW2_int]
    simp_rw [integral_mul_const, hZ_left]
    have hfun : (fun z₂ : ℝ × ℝ ↦ -W z₂ * W z₂) =
        fun z₂ ↦ -((cdf π.snd z₂.2 - cdf π.fst z₂.1) ^ 2) := by
      ext z₂; dsimp only [W]; ring
    simp_rw [hfun]
    rw [integral_neg, integral_diff_cdf_sq π]
  have hWdiff2_int : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ (W p.1 - W p.2) ^ 2) (π.prod π) :=
    Integrable.of_bound (((hW_meas.comp measurable_fst).sub
      (hW_meas.comp measurable_snd)).pow_const 2).aestronglyMeasurable 4
      (Filter.Eventually.of_forall fun p ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have := hW_bdd p.1; have := hW_bdd p.2; rw [Real.norm_eq_abs] at *
        have h1 : |W p.1 - W p.2| ≤ 2 := (abs_sub _ _).trans (by linarith)
        nlinarith [abs_nonneg (W p.1 - W p.2), sq_abs (W p.1 - W p.2)])
  have hWdiff2_val : (∫ p, (W p.1 - W p.2) ^ 2 ∂(π.prod π)) =
      (1 - (sklarCopula π).spearmanRho) / 3 := by
    have hW1_sq : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ (W p.1) ^ 2) (π.prod π) :=
      hW2_int.comp_fst π
    have hW2_sq : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ (W p.2) ^ 2) (π.prod π) :=
      hW2_int.comp_snd π
    have hW12 : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ 2 * (W p.1 * W p.2)) (π.prod π) :=
      (hW_int.mul_prod hW_int).const_mul 2
    have hfun : (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ (W p.1 - W p.2) ^ 2) =
        fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ ((W p.1) ^ 2 + (W p.2) ^ 2) - 2 * (W p.1 * W p.2) := by
      ext p; ring
    have hsub : (∫ p : (ℝ × ℝ) × (ℝ × ℝ), (((W p.1) ^ 2 + (W p.2) ^ 2) - 2 * (W p.1 * W p.2))
        ∂(π.prod π)) =
        (∫ p : (ℝ × ℝ) × (ℝ × ℝ), ((W p.1) ^ 2 + (W p.2) ^ 2) ∂(π.prod π)) -
          ∫ p : (ℝ × ℝ) × (ℝ × ℝ), 2 * (W p.1 * W p.2) ∂(π.prod π) :=
      integral_sub (hW1_sq.add hW2_sq) hW12
    have hadd : (∫ p : (ℝ × ℝ) × (ℝ × ℝ), ((W p.1) ^ 2 + (W p.2) ^ 2) ∂(π.prod π)) =
        (∫ p : (ℝ × ℝ) × (ℝ × ℝ), (W p.1) ^ 2 ∂(π.prod π)) +
          ∫ p : (ℝ × ℝ) × (ℝ × ℝ), (W p.2) ^ 2 ∂(π.prod π) :=
      integral_add hW1_sq hW2_sq
    have hW1_val : (∫ p : (ℝ × ℝ) × (ℝ × ℝ), (W p.1) ^ 2 ∂(π.prod π)) = ∫ z, (W z) ^ 2 ∂π := by
      rw [integral_prod _ hW1_sq]
      simp_rw [integral_const, probReal_univ, one_smul]
    have hW2_val : (∫ p : (ℝ × ℝ) × (ℝ × ℝ), (W p.2) ^ 2 ∂(π.prod π)) = ∫ z, (W z) ^ 2 ∂π := by
      rw [integral_prod_symm (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ (W p.2) ^ 2) hW2_sq]
      simp_rw [integral_const, probReal_univ, one_smul]
    rw [hfun, hsub, hadd, integral_const_mul, hW1_val, hW2_val,
      integral_prod_mul, hW_mean]
    have hWsq : (∫ z, (W z) ^ 2 ∂π) = (1 - (sklarCopula π).spearmanRho) / 6 :=
      integral_diff_cdf_sq π
    rw [hWsq]
    ring
  have hnonneg : 0 ≤ ∫ p, (Z p - (W p.1 - W p.2)) ^ 2 ∂(π.prod π) :=
    integral_nonneg fun p ↦ sq_nonneg _
  have hexp : (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ (Z p - (W p.1 - W p.2)) ^ 2) =
      fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
        (((Z p) ^ 2 - 2 * (Z p * W p.1)) + 2 * (Z p * W p.2)) + (W p.1 - W p.2) ^ 2 := by
    ext p; ring
  have hint1 :
      Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ (Z p) ^ 2 - 2 * (Z p * W p.1)) (π.prod π) :=
    hZ2_int.sub (hZW1_int.const_mul 2)
  have hint2 : Integrable
      (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ ((Z p) ^ 2 - 2 * (Z p * W p.1)) + 2 * (Z p * W p.2))
      (π.prod π) :=
    hint1.add (hZW2_int.const_mul 2)
  have ha1 : (∫ p : (ℝ × ℝ) × (ℝ × ℝ),
      ((((Z p) ^ 2 - 2 * (Z p * W p.1)) + 2 * (Z p * W p.2)) + (W p.1 - W p.2) ^ 2) ∂(π.prod π)) =
      (∫ p : (ℝ × ℝ) × (ℝ × ℝ), (((Z p) ^ 2 - 2 * (Z p * W p.1)) + 2 * (Z p * W p.2))
        ∂(π.prod π)) + ∫ p : (ℝ × ℝ) × (ℝ × ℝ), (W p.1 - W p.2) ^ 2 ∂(π.prod π) :=
    integral_add hint2 hWdiff2_int
  have ha2 : (∫ p : (ℝ × ℝ) × (ℝ × ℝ),
      (((Z p) ^ 2 - 2 * (Z p * W p.1)) + 2 * (Z p * W p.2)) ∂(π.prod π)) =
      (∫ p : (ℝ × ℝ) × (ℝ × ℝ), ((Z p) ^ 2 - 2 * (Z p * W p.1)) ∂(π.prod π)) +
        ∫ p : (ℝ × ℝ) × (ℝ × ℝ), 2 * (Z p * W p.2) ∂(π.prod π) :=
    integral_add hint1 (hZW2_int.const_mul 2)
  have ha3 : (∫ p : (ℝ × ℝ) × (ℝ × ℝ), ((Z p) ^ 2 - 2 * (Z p * W p.1)) ∂(π.prod π)) =
      (∫ p : (ℝ × ℝ) × (ℝ × ℝ), (Z p) ^ 2 ∂(π.prod π)) -
        ∫ p : (ℝ × ℝ) × (ℝ × ℝ), 2 * (Z p * W p.1) ∂(π.prod π) :=
    integral_sub hZ2_int (hZW1_int.const_mul 2)
  rw [hexp, ha1, ha2, ha3, integral_const_mul, integral_const_mul,
    hZ2_val, hZW1_val, hZW2_val, hWdiff2_val] at hnonneg
  linarith

/-- **Daniels' universal inequality** (`\label{eq5.3}`, Daniels 1950):
for any bivariate probability measure `π` with atom-free marginals, Spearman's `ρ` and
Kendall's `τ` satisfy `-1 ≤ 3 * τ - 2 * ρ ≤ 1`. -/
theorem daniels_ineq (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    [NullSingletonClass π.fst] [NullSingletonClass π.snd] :
    -1 ≤ 3 * kendallTau π - 2 * (sklarCopula π).spearmanRho ∧
      3 * kendallTau π - 2 * (sklarCopula π).spearmanRho ≤ 1 := by
  refine ⟨?_, daniels_upper π⟩
  let σ : Measure (ℝ × ℝ) := π.map (Prod.map id Neg.neg)
  have hanti : StrictAnti (Neg.neg : ℝ → ℝ) := fun _ _ h ↦ neg_lt_neg h
  have hprob : IsProbabilityMeasure σ :=
    (Measure.isProbabilityMeasure_map_iff (measurable_id.prodMap measurable_neg).aemeasurable).mpr
      inferInstance
  let _ : NullSingletonClass σ.fst :=
    nullSingletonClass_fst_map_prodMap π measurable_id Function.injective_id measurable_neg
  let _ : NullSingletonClass σ.snd :=
    nullSingletonClass_snd_map_prodMap π measurable_id measurable_neg neg_injective
  have hub := daniels_upper σ
  have hsk : sklarCopula σ = Copula.flipSnd (sklarCopula π) :=
    sklarCopula_map_prodMap_of_strictMono_strictAnti π strictMono_id hanti
  have htau : kendallTau σ = -kendallTau π :=
    kendallTau_map_prodMap_of_strictMono_strictAnti π strictMono_id hanti
  rw [hsk, spearmanRho_flipSnd, htau] at hub
  linarith

namespace Copula

/-- **Daniels' universal inequality for a copula** (`\label{eq5.3}`):
`-1 ≤ 3 * kendallTau C.measure - 2 * C.spearmanRho ≤ 1`. -/
theorem daniels_ineq (C : Copula) :
    -1 ≤ 3 * kendallTau C.measure - 2 * C.spearmanRho ∧
      3 * kendallTau C.measure - 2 * C.spearmanRho ≤ 1 := by
  have h := Papers.arxiv_2311_08061.daniels_ineq C.measure
  rwa [C.sklarCopula_measure] at h

end Copula

end Papers.arxiv_2311_08061

end

end
