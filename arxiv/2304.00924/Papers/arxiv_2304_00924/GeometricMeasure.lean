module

/- Source paper attribution (adapted work):
   Adapted from: Wlodzimierz Bryc and Yizao Wang, "Limit theorems for random Motzkin paths near
   boundary", arXiv:2304.00924 (https://arxiv.org/abs/2304.00924), Bernoulli (2024),
   DOI: https://doi.org/10.3150/23-bej1669. Copyright (c) 2023 Wlodzimierz Bryc and Yizao Wang.
   Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (CC BY 4.0
   Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2304_00924.Viennot
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Probability.Distributions.Semicircle.ResolventTransform

/-!
# Mixed Measure `μ_ρ` and Integral Representation for `ρ₁ ≥ 1`

Formalization of Section 4 of Bryc and Wang, *Limit theorems for random Motzkin paths near
boundary* (`arXiv:2304.00924`, lines 996–1118): the mixed probability measure `μ_ρ`, Lemma 4.1
(integral representation of `(M_1^L W_{ρ₁}(1))_m` with respect to `μ_{ρ₁}` for all `ρ₁ > 0`), and
Lemma 4.2 (asymptotic ratio limit for `μ_{ρ₁}` when `ρ₁ ≥ 1`).

## Main declarations

- Mixed measure `μ_ρ` (`\label{sec:4}`, lines 999–1010): `motzkinMuRho`, `motzkinMuRho_zero`,
  `motzkinMuRho_of_pos`, `motzkinMuRho_of_pos_le_one`, `integrable_inv_quad_semicircleReal`,
  `integrable_div_quad_semicircleReal`, `integral_motzkinMuRho`,
  `integral_inv_sub_two_semicircleReal`, `integral_inv_quad_semicircleReal`,
  `isProbabilityMeasure_motzkinMuRho`, `support_motzkinMuRho_subset`,
  `add_inv_mem_support_motzkinMuRho`.
- Lemma 4.2 (`\label{L-lim-F-rho}`, `\label{Lim-F-rho}`, lines 1111–1117):
  `eventually_pos_integral_add_pow_motzkinMuRho`, `tendsto_motzkinMuRho_ratio`.
- Lemma 4.1 (`\label{L-rho-I}`, `\label{VMW2I}`, lines 1010–1108):
  `iterate_tridiagOp_geom_eq_integral_motzkinMuRho`.

## Source correspondence (`arXiv:2304.00924v3`)

- Section 4, mixed measure `μ_ρ`: `motzkinMuRho` and its density, normalization,
  and support lemmas.
- Section 4, Lemma 4.1 (`\label{L-rho-I}`, `\label{VMW2I}`):
  `iterate_tridiagOp_geom_eq_integral_motzkinMuRho`.
- Section 4, Lemma 4.2 (`\label{L-lim-F-rho}`, `\label{Lim-F-rho}`):
  `eventually_pos_integral_add_pow_motzkinMuRho`, `tendsto_motzkinMuRho_ratio`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Combinatorics TauCeti.Probability
open scoped ENNReal Topology

namespace Papers.arxiv_2304_00924

/-! ### Section 4: Mixed Measure `μ_ρ` -/

/-- Mixed measure `μ_ρ` on `ℝ` (`\label{sec:4}`, lines 999–1010):
- for `ρ = 0`, the standard radius-two semicircle law `semicircleReal 0 1`;
- for `ρ > 0`, the density `(1 - x ρ + ρ^2)⁻¹` against `semicircleReal 0 1` plus an atom of
  mass `max 0 (1 - 1 / ρ^2)` at `ρ + ρ⁻¹`;
- for `ρ < 0`, the zero measure. -/
@[expose] def motzkinMuRho (ρ : ℝ) : Measure ℝ :=
  if ρ = 0 then semicircleReal 0 1
  else if 0 < ρ then
    (semicircleReal 0 1).withDensity (fun x ↦ ENNReal.ofReal (1 / (1 - x * ρ + ρ ^ 2))) +
      ENNReal.ofReal (max 0 (1 - 1 / ρ ^ 2)) • Measure.dirac (ρ + ρ⁻¹)
  else 0

theorem motzkinMuRho_def (ρ : ℝ) :
    motzkinMuRho ρ =
      if ρ = 0 then semicircleReal 0 1
      else if 0 < ρ then
        (semicircleReal 0 1).withDensity (fun x ↦ ENNReal.ofReal (1 / (1 - x * ρ + ρ ^ 2))) +
          ENNReal.ofReal (max 0 (1 - 1 / ρ ^ 2)) • Measure.dirac (ρ + ρ⁻¹)
      else 0 := rfl

@[simp] theorem motzkinMuRho_zero : motzkinMuRho 0 = semicircleReal 0 1 := ite_eq_left rfl

theorem motzkinMuRho_of_pos {ρ : ℝ} (hρ : 0 < ρ) :
    motzkinMuRho ρ =
      (semicircleReal 0 1).withDensity (fun x ↦ ENNReal.ofReal (1 / (1 - x * ρ + ρ ^ 2))) +
        ENNReal.ofReal (max 0 (1 - 1 / ρ ^ 2)) • Measure.dirac (ρ + ρ⁻¹) := by
  rw [motzkinMuRho_def, ite_eq_right hρ.ne', ite_eq_left hρ]

theorem motzkinMuRho_of_lt_zero {ρ : ℝ} (hρ : ρ < 0) : motzkinMuRho ρ = 0 := by
  rw [motzkinMuRho_def, ite_eq_right hρ.ne, ite_eq_right (not_lt.mpr hρ.le)]

theorem motzkinMuRho_of_pos_le_one {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    motzkinMuRho ρ =
      (semicircleReal 0 1).withDensity (fun x ↦ ENNReal.ofReal (1 / (1 - x * ρ + ρ ^ 2))) := by
  rw [motzkinMuRho_of_pos hρ0]
  have hle : 1 - 1 / ρ ^ 2 ≤ 0 := by
    have hsq : ρ ^ 2 ≤ 1 := by nlinarith
    have h1 : 1 ≤ 1 / ρ ^ 2 := (le_div_iff₀ (sq_pos_of_pos hρ0)).mpr (by linarith)
    linarith
  rw [max_eq_left hle]
  simp

private lemma quad_eq_sq_add_mul (x ρ : ℝ) :
    1 - x * ρ + ρ ^ 2 = (1 - ρ) ^ 2 + ρ * (2 - x) := by ring

private lemma quad_pos_of_ne_one {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≠ 1) {x : ℝ}
    (hx : x ∈ Set.Icc (-2 : ℝ) 2) :
    0 < 1 - x * ρ + ρ ^ 2 := by
  rw [quad_eq_sq_add_mul]
  have hsq : 0 < (1 - ρ) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hρ1.symm)
  have h2 : 0 ≤ ρ * (2 - x) := mul_nonneg hρ.le (sub_nonneg.mpr hx.2)
  linarith

private lemma quad_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) {x : ℝ} (hx : x ≤ 2) :
    0 ≤ 1 - x * ρ + ρ ^ 2 := by
  rw [quad_eq_sq_add_mul]
  exact add_nonneg (sq_nonneg _) (mul_nonneg hρ (sub_nonneg.mpr hx))

private lemma ae_mem_Ioo_semicircleReal :
    ∀ᵐ x ∂(semicircleReal 0 1), x ∈ Set.Ioo (-2 : ℝ) 2 := by
  have hIcc : ∀ᵐ x ∂(semicircleReal 0 1), x ∈ Set.Icc (-2 : ℝ) 2 := by
    simpa using ae_mem_Icc_semicircleReal 0 1
  have hnull : (semicircleReal 0 1) ({-2, 2} : Set ℝ) = 0 := by
    rw [semicircleReal_eq_withDensity 0 zero_lt_one]
    exact withDensity_absolutelyContinuous _ _ (by
      rw [Set.insert_eq, measure_union_null_iff]; exact ⟨measure_singleton _, measure_singleton _⟩)
  filter_upwards [hIcc, compl_mem_ae_iff.mpr hnull] with x hx hne
  simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hne
  exact ⟨lt_of_le_of_ne hx.1 (Ne.symm hne.1), lt_of_le_of_ne hx.2 hne.2⟩

private lemma integrable_inv_sub_two_semicircleReal :
    Integrable (fun x : ℝ ↦ (2 - x)⁻¹) (semicircleReal 0 1) := by
  rw [semicircleReal_eq_withDensity 0 zero_lt_one]
  let d : ℝ → ℝ := fun x ↦ (2 * Real.pi * ((1 : NNReal) : ℝ))⁻¹ *
    √(4 * ((1 : NNReal) : ℝ) - (x - 0) ^ 2)
  have hd_meas : Measurable d := by unfold d; fun_prop
  have hd_nn : ∀ x, 0 ≤ d x := fun x ↦ by unfold d; positivity
  refine ⟨(by fun_prop : Measurable fun x : ℝ ↦ (2 - x)⁻¹).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_withDensity_eq_lintegral_mul _ hd_meas.ennreal_ofReal]
  · simp only [Pi.mul_apply]
    let maj : ℝ → ℝ := Set.indicator (Set.Ioc (-2 : ℝ) 2) (fun y ↦ 2 * (2 - y) ^ (-(1 / 2 : ℝ)))
    have hint_vol : Integrable maj volume := by
      rw [integrable_indicator_iff measurableSet_Ioc,
        ← intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
      have hrpow : IntervalIntegrable (fun u : ℝ ↦ u ^ (-(1 / 2 : ℝ))) volume 0 4 :=
        intervalIntegral.intervalIntegrable_rpow' (by norm_num)
      have hsub := (hrpow.comp_sub_left 2).symm
      norm_num at hsub
      exact hsub.const_mul 2
    refine (lintegral_mono fun x ↦ ?_).trans_lt hint_vol.hasFiniteIntegral
    rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (hd_nn x)]
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases hx : x ∈ Set.Ioc (-2 : ℝ) 2
    · dsimp only [maj]
      rw [Set.indicator_of_mem hx]
      rcases eq_or_lt_of_le hx.2 with rfl | hx2
      · simp [d]
      · have h2x : 0 < 2 - x := sub_pos.mpr hx2
        have h2px : 0 < 2 + x := by linarith [hx.1]
        have h4x : 4 - x ^ 2 = (2 - x) * (2 + x) := by ring
        have hd_eq : d x = (2 * Real.pi)⁻¹ * (√(2 - x) * √(2 + x)) := by
          simp only [d, NNReal.coe_one, mul_one, sub_zero, h4x, Real.sqrt_mul h2x.le]
        have hsqrt_le : √(2 + x) ≤ 2 := by
          conv_rhs => rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
          exact Real.sqrt_le_sqrt (by linarith [hx.2])
        have hpi : 1 ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
        have hrpow_eq : (2 - x) ^ (-(1 / 2 : ℝ)) = (√(2 - x))⁻¹ := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_neg h2x.le]
        have habs : |(2 - x)⁻¹| = (2 - x)⁻¹ := abs_of_pos (inv_pos.mpr h2x)
        rw [hd_eq, habs, hrpow_eq, abs_of_nonneg (by positivity)]
        calc (2 * Real.pi)⁻¹ * (√(2 - x) * √(2 + x)) * (2 - x)⁻¹
            ≤ 1 * (√(2 - x) * 2) * (2 - x)⁻¹ := by
              gcongr
              exact inv_le_one_of_one_le₀ hpi
          _ = 2 * (√(2 - x) * (2 - x)⁻¹) := by ring
          _ = 2 * (√(2 - x))⁻¹ := by
              congr 1
              have hsq : 2 - x = √(2 - x) * √(2 - x) := (Real.mul_self_sqrt h2x.le).symm
              conv_lhs => rw [hsq]
              rw [mul_inv_rev]
              field_simp [(Real.sqrt_pos.mpr h2x).ne']
              rw [Real.sqrt_sq (Real.sqrt_nonneg _)]
    · dsimp only [maj]
      rw [Set.indicator_of_notMem hx, abs_zero]
      have hx' : 4 - x ^ 2 ≤ 0 := by
        simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hx
        rcases hx with hx | hx <;> nlinarith
      have hd0 : d x = 0 := by
        simp [d, Real.sqrt_eq_zero_of_nonpos hx']
      simp [hd0]
  · exact (by fun_prop : Measurable fun a : ℝ ↦ (2 - a)⁻¹).eNorm

/-- Integrability of `(1 - x ρ + ρ^2)⁻¹` against `semicircleReal 0 1` for all `ρ > 0`. -/
theorem integrable_inv_quad_semicircleReal {ρ : ℝ} (hρ : 0 < ρ) :
    Integrable (fun x : ℝ ↦ (1 - x * ρ + ρ ^ 2)⁻¹) (semicircleReal 0 1) := by
  by_cases hρ1 : ρ = 1
  · subst hρ1
    have hfun : (fun x : ℝ ↦ (1 - x * 1 + 1 ^ 2)⁻¹) = fun x : ℝ ↦ (2 - x)⁻¹ :=
      funext fun x ↦ by ring_nf
    rw [hfun]
    exact integrable_inv_sub_two_semicircleReal
  · have hsupp : (semicircleReal 0 1).support ⊆ Set.Icc (-2) 2 := by
      simp [support_semicircleReal]
    have hae : ∀ᵐ x ∂(semicircleReal 0 1), x ∈ Set.Icc (-2 : ℝ) 2 :=
      (ae_iff.mpr Measure.measure_compl_support).mono fun _ hx ↦ hsupp hx
    rw [← Measure.restrict_eq_self_of_ae_mem hae]
    refine ContinuousOn.integrableOn_Icc fun x hx ↦ ?_
    exact (by fun_prop : Continuous fun y : ℝ ↦ 1 - y * ρ + ρ ^ 2).continuousWithinAt.inv₀
      (quad_pos_of_ne_one hρ hρ1 hx).ne'

/-- Integrability of `f x / (1 - x ρ + ρ^2)` against `semicircleReal 0 1` for `ρ > 0` and `f`
continuous on `[-2, 2]`. -/
theorem integrable_div_quad_semicircleReal {ρ : ℝ} (hρ : 0 < ρ) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (-2) 2)) :
    Integrable (fun x : ℝ ↦ f x / (1 - x * ρ + ρ ^ 2)) (semicircleReal 0 1) := by
  have hae : ∀ᵐ x ∂(semicircleReal 0 1), x ∈ Set.Icc (-2 : ℝ) 2 := by
    simpa using ae_mem_Icc_semicircleReal 0 1
  by_cases hρ1 : ρ = 1
  · subst hρ1
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
    have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ f x / (1 - x * 1 + 1 ^ 2))
        (semicircleReal 0 1) := by
      rw [← Measure.restrict_eq_self_of_ae_mem hae]
      have hnum : AEStronglyMeasurable f ((semicircleReal 0 1).restrict (Set.Icc (-2) 2)) :=
        hf.aestronglyMeasurable measurableSet_Icc
      have hden : AEStronglyMeasurable (fun x : ℝ ↦ 1 - x * 1 + 1 ^ 2)
          ((semicircleReal 0 1).restrict (Set.Icc (-2) 2)) := by fun_prop
      simp_rw [div_eq_mul_inv]
      exact hnum.mul hden.aemeasurable.inv.aestronglyMeasurable
    refine ((integrable_inv_quad_semicircleReal zero_lt_one).const_mul B).mono' hmeas ?_
    filter_upwards [hae] with x hx
    rw [Real.norm_eq_abs, div_eq_mul_inv, abs_mul]
    have hnn : 0 ≤ (1 - x * 1 + 1 ^ 2)⁻¹ :=
      inv_nonneg.mpr (quad_nonneg zero_le_one hx.2)
    rw [abs_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_right (hB x hx) hnn
  · rw [← Measure.restrict_eq_self_of_ae_mem hae]
    refine ContinuousOn.integrableOn_Icc (hf.div ?_ fun x hx ↦ (quad_pos_of_ne_one hρ hρ1 hx).ne')
    exact (by fun_prop : Continuous fun y : ℝ ↦ 1 - y * ρ + ρ ^ 2).continuousOn

private lemma integrable_withDensity_ofReal {μ : Measure ℝ} {w f : ℝ → ℝ}
    (hw_meas : Measurable w) (hw_nn : ∀ᵐ x ∂μ, 0 ≤ w x)
    (hf_meas : AEStronglyMeasurable f μ)
    (hfw : Integrable (fun x ↦ f x * w x) μ) :
    Integrable f (μ.withDensity (fun x ↦ ENNReal.ofReal (w x))) := by
  refine ⟨hf_meas.mono_ac (withDensity_absolutelyContinuous _ _), ?_⟩
  rw [HasFiniteIntegral,
    lintegral_withDensity_eq_lintegral_mul₀ hw_meas.ennreal_ofReal.aemeasurable hf_meas.eNorm]
  simp only [Pi.mul_apply]
  have hae : (fun x ↦ ENNReal.ofReal (w x) * ‖f x‖ₑ) =ᵐ[μ] fun x ↦ ‖f x * w x‖ₑ := by
    filter_upwards [hw_nn] with x hx
    rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
      ← ENNReal.ofReal_mul hx, abs_mul, abs_of_nonneg hx, mul_comm]
  rw [lintegral_congr_ae hae]
  exact hfw.hasFiniteIntegral

/-- Integration formula for the mixed measure `μ_ρ` (`\label{sec:4}`, lines 999–1010): for `ρ > 0`
and `f` continuous on `[-2, max 2 (ρ + ρ⁻¹)]`,
`∫ x, f x dμ_ρ = ∫ x, f x / (1 - x ρ + ρ^2) d(semicircleReal 0 1)`
`+ max 0 (1 - 1 / ρ^2) f(ρ + ρ⁻¹)`. -/
theorem integral_motzkinMuRho {ρ : ℝ} (hρ : 0 < ρ) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (-2) (max 2 (ρ + ρ⁻¹)))) :
    ∫ x, f x ∂(motzkinMuRho ρ) =
      (∫ x, f x / (1 - x * ρ + ρ ^ 2) ∂(semicircleReal 0 1)) +
        max 0 (1 - 1 / ρ ^ 2) * f (ρ + ρ⁻¹) := by
  let w : ℝ → ℝ := fun x ↦ 1 / (1 - x * ρ + ρ ^ 2)
  let μ₁ : Measure ℝ := (semicircleReal 0 1).withDensity (fun x ↦ ENNReal.ofReal (w x))
  let c : ℝ := max 0 (1 - 1 / ρ ^ 2)
  let μ₂ : Measure ℝ := ENNReal.ofReal c • Measure.dirac (ρ + ρ⁻¹)
  let f₀ : ℝ → ℝ := Set.indicator (Set.Icc (-2) 2) f
  have hf_Icc2 : ContinuousOn f (Set.Icc (-2) 2) :=
    hf.mono (Set.Icc_subset_Icc_right (le_max_left _ _))
  have hw_meas : Measurable w := by unfold w; fun_prop
  have hae_sc : ∀ᵐ x ∂(semicircleReal 0 1), x ∈ Set.Icc (-2 : ℝ) 2 := by
    simpa using ae_mem_Icc_semicircleReal 0 1
  have hw_nn : ∀ᵐ x ∂(semicircleReal 0 1), 0 ≤ w x := by
    filter_upwards [hae_sc] with x hx
    exact one_div_nonneg.mpr (quad_nonneg hρ.le hx.2)
  have hf₀_ae : f =ᵐ[μ₁] f₀ := by
    change ∀ᵐ x ∂μ₁, f x = f₀ x
    rw [ae_withDensity_iff hw_meas.ennreal_ofReal]
    filter_upwards [hae_sc] with x hx _
    exact (Set.indicator_of_mem hx f).symm
  have hfw : Integrable (fun x ↦ f₀ x * w x) (semicircleReal 0 1) := by
    have hdiv : Integrable (fun x ↦ f x * w x) (semicircleReal 0 1) := by
      simpa only [w, div_eq_mul_inv, one_mul] using integrable_div_quad_semicircleReal hρ hf_Icc2
    refine hdiv.congr ?_
    filter_upwards [hae_sc] with x hx
    simp [f₀, hx]
  have hf₀_meas : AEStronglyMeasurable f₀ (semicircleReal 0 1) := by
    rw [← Measure.restrict_eq_self_of_ae_mem hae_sc]
    exact (hf_Icc2.aestronglyMeasurable measurableSet_Icc).indicator measurableSet_Icc
  have hint₁ : Integrable f μ₁ :=
    (integrable_withDensity_ofReal hw_meas hw_nn hf₀_meas hfw).congr hf₀_ae.symm
  have hint₂ : Integrable f μ₂ := by
    dsimp [μ₂]
    exact (integrable_dirac (by simp)).smul_measure (by simp)
  rw [motzkinMuRho_of_pos hρ]
  change ∫ x, f x ∂(μ₁ + μ₂) = _
  rw [integral_add_measure hint₁ hint₂]
  have h_int₁ : ∫ x, f x ∂μ₁ = ∫ x, f x / (1 - x * ρ + ρ ^ 2) ∂(semicircleReal 0 1) := by
    rw [integral_withDensity_eq_integral_toReal_smul hw_meas.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae ?_
    filter_upwards [hw_nn] with x hx
    rw [ENNReal.toReal_ofReal hx, smul_eq_mul]
    simp only [w, div_eq_mul_inv, one_mul, mul_comm]
  have h_int₂ : ∫ x, f x ∂μ₂ = max 0 (1 - 1 / ρ ^ 2) * f (ρ + ρ⁻¹) := by
    dsimp [μ₂, c]
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (le_max_left _ _),
      smul_eq_mul]
  rw [h_int₁, h_int₂]

/-- At the critical parameter `ρ = 1`, `∫ x, (2 - x)⁻¹ d(semicircleReal 0 1)(x) = 1`. -/
theorem integral_inv_sub_two_semicircleReal :
    ∫ x, (2 - x)⁻¹ ∂(semicircleReal 0 1) = 1 := by
  rw [integral_semicircleReal_zero_one_eq_intervalIntegral, smul_eq_mul]
  have hrew : ∫ x in (-2 : ℝ)..2, √(4 - x ^ 2) • (2 - x)⁻¹ =
      ∫ x in (-2 : ℝ)..2, (2 + x) * (√(4 - x ^ 2))⁻¹ := by
    refine intervalIntegral.integral_congr_ae ?_
    have hnull : volume ({-2, 2} : Set ℝ) = 0 := by
      rw [Set.insert_eq, measure_union_null_iff]
      exact ⟨measure_singleton _, measure_singleton _⟩
    filter_upwards [compl_mem_ae_iff.mpr hnull] with x hne hmem
    rw [Set.uIoc_of_le (by norm_num)] at hmem
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hne
    have hx1 : -2 < x := lt_of_le_of_ne hmem.1.le (Ne.symm hne.1)
    have hx2 : x < 2 := lt_of_le_of_ne hmem.2 hne.2
    have h2x : 0 < 2 - x := sub_pos.mpr hx2
    have h2px : 0 < 2 + x := by linarith
    have h4x : 4 - x ^ 2 = (2 - x) * (2 + x) := by ring
    have hsq1 : √(2 - x) ^ 2 = 2 - x := Real.sq_sqrt h2x.le
    have hsq2 : √(2 + x) ^ 2 = 2 + x := Real.sq_sqrt h2px.le
    rw [smul_eq_mul, h4x, Real.sqrt_mul h2x.le, ← hsq1, ← hsq2]
    field_simp [(Real.sqrt_pos.mpr h2x).ne', (Real.sqrt_pos.mpr h2px).ne']
    rw [Real.sqrt_sq (Real.sqrt_nonneg _), Real.sqrt_sq (Real.sqrt_nonneg _)]
  have hcomp : ∫ x in (-2 : ℝ)..2, (2 + x) * (√(4 - x ^ 2))⁻¹ =
      ∫ u in (-1 : ℝ)..1, (2 + 2 * u) * (√(1 - u ^ 2))⁻¹ := by
    have hmul := intervalIntegral.integral_comp_mul_left (a := (-1 : ℝ)) (b := 1)
      (f := fun x ↦ (2 + x) * (√(4 - x ^ 2))⁻¹) (by norm_num : (2 : ℝ) ≠ 0)
    norm_num at hmul
    have hcongr : ∫ u in (-1 : ℝ)..1, (2 + 2 * u) * (√(4 - (2 * u) ^ 2))⁻¹ =
        (1 / 2 : ℝ) * ∫ u in (-1 : ℝ)..1, (2 + 2 * u) * (√(1 - u ^ 2))⁻¹ := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      have hsq : √(4 - (2 * u) ^ 2) = 2 * √(1 - u ^ 2) := by
        rw [show 4 - (2 * u) ^ 2 = 4 * (1 - u ^ 2) by ring, Real.sqrt_mul (by norm_num),
          show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hsq]
      ring
    linarith
  have hint_arcsin : IntervalIntegrable (fun u : ℝ ↦ (√(1 - u ^ 2))⁻¹) volume (-1) 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    have hmeas : AEStronglyMeasurable (fun u : ℝ ↦ (√(1 - u ^ 2))⁻¹)
        (volume.restrict (Set.Ioc (-1) 1)) := by fun_prop
    have hm1 : IntervalIntegrable (fun u : ℝ ↦ (1 + u) ^ (-(1 / 2 : ℝ))) volume (-1) 1 := by
      have h := (intervalIntegral.intervalIntegrable_rpow' (r := -(1 / 2 : ℝ)) (by norm_num)
        (a := -1 + 1) (b := 1 + 1)).comp_add_right 1
      norm_num at h
      simpa only [add_comm _ (1 : ℝ)] using h
    have hm2 : IntervalIntegrable (fun u : ℝ ↦ (1 - u) ^ (-(1 / 2 : ℝ))) volume (-1) 1 := by
      have h := ((intervalIntegral.intervalIntegrable_rpow' (r := -(1 / 2 : ℝ)) (by norm_num)
        (a := 1 - 1) (b := 1 - (-1))).comp_sub_left 1).symm
      norm_num at h
      exact h
    have hsum : IntegrableOn (fun u : ℝ ↦
        (1 + u) ^ (-(1 / 2 : ℝ)) + (1 - u) ^ (-(1 / 2 : ℝ))) (Set.Ioc (-1) 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp (hm1.add hm2)
    refine hsum.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rcases eq_or_lt_of_le hu.2 with rfl | hu2
    · simp only [one_pow, sub_self, Real.sqrt_zero, inv_zero, norm_zero]
      positivity
    · have h1u : 0 < 1 - u := sub_pos.mpr hu2
      have h1pu : 0 < 1 + u := by linarith [hu.1]
      have h1sq : 1 - u ^ 2 = (1 - u) * (1 + u) := by ring
      rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), h1sq,
        Real.sqrt_mul h1u.le, mul_inv_rev]
      have ha : (√(1 - u))⁻¹ = (1 - u) ^ (-(1 / 2 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg h1u.le]
      have hb : (√(1 + u))⁻¹ = (1 + u) ^ (-(1 / 2 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg h1pu.le]
      rw [ha, hb]
      by_cases hle : 1 - u ≤ 1 + u
      · have hge1 : 1 ≤ 1 + u := by linarith
        have hb1 : (1 + u) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hge1 (by norm_num)
        have ha_nn : 0 ≤ (1 - u) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg h1u.le _
        have hb_nn : 0 ≤ (1 + u) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg h1pu.le _
        nlinarith
      · push Not at hle
        have hge1 : 1 ≤ 1 - u := by linarith
        have ha1 : (1 - u) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hge1 (by norm_num)
        have ha_nn : 0 ≤ (1 - u) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg h1u.le _
        have hb_nn : 0 ≤ (1 + u) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg h1pu.le _
        nlinarith
  have hint_odd : IntervalIntegrable (fun u : ℝ ↦ (2 * u) * (√(1 - u ^ 2))⁻¹) volume (-1) 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)] at hint_arcsin ⊢
    refine hint_arcsin.bdd_mul (by fun_prop : Continuous fun u : ℝ ↦ 2 * u).aestronglyMeasurable
      (c := 2) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos two_pos]
    have hu_abs : |u| ≤ 1 := abs_le.mpr ⟨by linarith [hu.1], hu.2⟩
    linarith
  have hval1 : ∫ u in (-1 : ℝ)..1, 2 * (√(1 - u ^ 2))⁻¹ = 2 * Real.pi := by
    rw [intervalIntegral.integral_const_mul]
    have hftc : ∫ u in (-1 : ℝ)..1, (√(1 - u ^ 2))⁻¹ = Real.arcsin 1 - Real.arcsin (-1) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num)
        Real.continuous_arcsin.continuousOn
        (fun u hu ↦ by simpa [one_div] using Real.hasDerivAt_arcsin hu.1.ne' hu.2.ne)
        hint_arcsin
    rw [hftc, Real.arcsin_one, Real.arcsin_neg, Real.arcsin_one]
    ring
  have hval2 : ∫ u in (-1 : ℝ)..1, (2 * u) * (√(1 - u ^ 2))⁻¹ = 0 := by
    have hcomp_neg := intervalIntegral.integral_comp_neg
      (f := fun u : ℝ ↦ (2 * u) * (√(1 - u ^ 2))⁻¹) (a := (-1 : ℝ)) (b := 1)
    norm_num at hcomp_neg
    linarith
  have hsplit : (fun u : ℝ ↦ (2 + 2 * u) * (√(1 - u ^ 2))⁻¹) =
      fun u : ℝ ↦ 2 * (√(1 - u ^ 2))⁻¹ + (2 * u) * (√(1 - u ^ 2))⁻¹ :=
    funext fun u ↦ by ring
  rw [hrew, hcomp, hsplit, intervalIntegral.integral_add (hint_arcsin.const_mul 2) hint_odd,
    hval1, hval2, add_zero]
  field_simp [Real.pi_ne_zero]

/-- Cauchy-Stieltjes identity for `semicircleReal 0 1` off `[-2, 2]`: for `ρ > 0` with `ρ ≠ 1`,
`∫ x, (1 - x ρ + ρ^2)⁻¹ d(semicircleReal 0 1)(x) = min 1 (1 / ρ^2)`. -/
theorem integral_inv_quad_semicircleReal {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≠ 1) :
    ∫ x, (1 - x * ρ + ρ ^ 2)⁻¹ ∂(semicircleReal 0 1) = min 1 (1 / ρ ^ 2) := by
  set z : ℝ := ρ + ρ⁻¹
  have hz_gt : 2 < z := by
    have hsq : 0 < (ρ - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hρ1)
    have hdiff : ρ * (z - 2) = (ρ - 1) ^ 2 := by
      dsimp [z]
      field_simp [hρ.ne']
      ring
    nlinarith
  have hz_notMem : (z : ℂ) ∉ ((↑) : ℝ → ℂ) ''
      Set.Icc ((0 : ℝ) - 2 * √((1 : NNReal) : ℝ)) ((0 : ℝ) + 2 * √((1 : NNReal) : ℝ)) := by
    rintro ⟨x, hx, hxz⟩
    have hx_eq : x = z := Complex.ofReal_inj.mp hxz
    simp only [NNReal.coe_one, Real.sqrt_one, mul_one, zero_add] at hx
    linarith [hx.2]
  have hquad_c := resolventTransform_semicircleReal_quadratic_eq_zero hz_notMem
  simp only [NNReal.coe_one, Complex.ofReal_one, one_mul, Complex.ofReal_zero, sub_zero] at hquad_c
  set I : ℝ := ∫ x : ℝ, (x - z)⁻¹ ∂(semicircleReal 0 1)
  have hres_eq : resolventTransform (semicircleReal 0 1) (z : ℂ) = (I : ℂ) := by
    rw [MeasureTheory.resolventTransform_apply]
    have hae : ∀ᵐ x ∂(semicircleReal 0 1),
        resolvent (z : ℂ) x = (((x - z)⁻¹ : ℝ) : ℂ) := by
      have hIcc : ∀ᵐ x ∂(semicircleReal 0 1), x ∈ Set.Icc (-2 : ℝ) 2 := by
        simpa using ae_mem_Icc_semicircleReal 0 1
      filter_upwards [hIcc] with x hx
      have hne : (x : ℂ) - (z : ℂ) ≠ 0 := by
        intro h0
        have : x = z := Complex.ofReal_inj.mp (sub_eq_zero.mp h0)
        linarith [hx.2]
      dsimp [resolvent]
      rw [Ring.inverse_eq_inv', ← Complex.ofReal_sub, ← Complex.ofReal_inv]
    rw [integral_congr_ae hae, integral_complex_ofReal]
  rw [hres_eq] at hquad_c
  have hquad_r : I ^ 2 + z * I + 1 = 0 := by
    apply Complex.ofReal_inj.mp
    push_cast
    linear_combination hquad_c
  set J : ℝ := ∫ x : ℝ, (z - x)⁻¹ ∂(semicircleReal 0 1)
  have hJ_eq : J = -I := by
    dsimp [J, I]
    rw [← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [← neg_sub x z, neg_inv]
  have hJ_roots : J = ρ ∨ J = ρ⁻¹ := by
    have hfac : (J - ρ) * (J - ρ⁻¹) = 0 := by
      have hz_prod : ρ * ρ⁻¹ = 1 := mul_inv_cancel₀ hρ.ne'
      calc (J - ρ) * (J - ρ⁻¹)
          = J ^ 2 - (ρ + ρ⁻¹) * J + ρ * ρ⁻¹ := by ring
        _ = (-I) ^ 2 - z * (-I) + 1 := by rw [hJ_eq, hz_prod]
        _ = I ^ 2 + z * I + 1 := by ring
        _ = 0 := hquad_r
    exact (mul_eq_zero.mp hfac).imp sub_eq_zero.mp sub_eq_zero.mp
  have hJ_le_one : J ≤ 1 := by
    rw [← integral_inv_sub_two_semicircleReal]
    have hint_z : Integrable (fun x : ℝ ↦ (z - x)⁻¹) (semicircleReal 0 1) := by
      have hrew : (fun x : ℝ ↦ (z - x)⁻¹) = fun x : ℝ ↦ ρ * (1 - x * ρ + ρ ^ 2)⁻¹ :=
        funext fun x ↦ by
          dsimp [z]
          have h1 : 1 - x * ρ + ρ ^ 2 = ρ * (ρ + ρ⁻¹ - x) := by field_simp [hρ.ne']; ring
          rw [h1, mul_inv_rev]
          field_simp [hρ.ne']
      rw [hrew]
      exact (integrable_inv_quad_semicircleReal hρ).const_mul ρ
    refine integral_mono_ae hint_z integrable_inv_sub_two_semicircleReal ?_
    filter_upwards [ae_mem_Ioo_semicircleReal] with x hx
    have h2x : 0 < 2 - x := sub_pos.mpr hx.2
    exact ((inv_lt_inv₀ (by linarith) h2x).mpr (by linarith)).le
  have hJ_min : J = min ρ ρ⁻¹ := by
    rcases lt_or_gt_of_ne hρ1 with hlt | hgt
    · have hinv_gt : 1 < ρ⁻¹ := (one_lt_inv₀ hρ).mpr hlt
      rw [min_eq_left (by linarith)]
      rcases hJ_roots with h | h
      · exact h
      · linarith
    · have hinv_lt : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt
      rw [min_eq_right (by linarith)]
      rcases hJ_roots with h | h
      · linarith
      · exact h
  have hrel : (fun x : ℝ ↦ (1 - x * ρ + ρ ^ 2)⁻¹) = fun x : ℝ ↦ ρ⁻¹ * (z - x)⁻¹ :=
    funext fun x ↦ by
      dsimp [z]
      have h1 : 1 - x * ρ + ρ ^ 2 = ρ * (ρ + ρ⁻¹ - x) := by field_simp [hρ.ne']; ring
      rw [h1, mul_inv_rev, mul_comm]
  rw [hrel, integral_const_mul]
  change ρ⁻¹ * J = _
  rw [hJ_min]
  simp only [one_div]
  rcases lt_or_gt_of_ne hρ1 with hlt | hgt
  · have hinv_gt : 1 < ρ⁻¹ := (one_lt_inv₀ hρ).mpr hlt
    have hsq_gt : 1 < (ρ ^ 2)⁻¹ := by
      rw [← one_div]
      exact (one_lt_div (sq_pos_of_pos hρ)).mpr (by nlinarith)
    rw [min_eq_left (by linarith), inv_mul_cancel₀ hρ.ne', min_eq_left hsq_gt.le]
  · have hinv_lt : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt
    have hsq_lt : (ρ ^ 2)⁻¹ < 1 := by
      rw [← one_div]
      exact (div_lt_one (sq_pos_of_pos hρ)).mpr (by nlinarith)
    rw [min_eq_right (by linarith), ← sq, inv_pow, min_eq_right hsq_lt.le]

/-- `motzkinMuRho ρ` is a probability measure for every `ρ ≥ 0`. -/
theorem isProbabilityMeasure_motzkinMuRho {ρ : ℝ} (hρ : 0 ≤ ρ) :
    IsProbabilityMeasure (motzkinMuRho ρ) := by
  rcases eq_or_lt_of_le hρ with rfl | hρ_pos
  · rw [motzkinMuRho_zero]
    infer_instance
  · have h_int_one : ∫ _ : ℝ, (1 : ℝ) ∂(motzkinMuRho ρ) = 1 := by
      rw [integral_motzkinMuRho hρ_pos continuousOn_const, mul_one]
      simp only [one_div]
      by_cases hρ1 : ρ = 1
      · subst hρ1
        have hfun : (fun x : ℝ ↦ (1 - x * 1 + 1 ^ 2)⁻¹) = fun x : ℝ ↦ (2 - x)⁻¹ :=
          funext fun x ↦ by ring_nf
        rw [hfun, integral_inv_sub_two_semicircleReal]
        norm_num
      · rw [integral_inv_quad_semicircleReal hρ_pos hρ1]
        simp only [one_div]
        rcases lt_or_gt_of_ne hρ1 with hlt | hgt
        · have hsq : 1 ≤ (ρ ^ 2)⁻¹ := by
            rw [← one_div]
            exact (one_le_div (sq_pos_of_pos hρ_pos)).mpr (by nlinarith)
          rw [min_eq_left hsq, max_eq_left (by linarith), add_zero]
        · have hsq : (ρ ^ 2)⁻¹ ≤ 1 := by
            rw [← one_div]
            exact (div_le_one (sq_pos_of_pos hρ_pos)).mpr (by nlinarith)
          rw [min_eq_right hsq, max_eq_right (by linarith), add_sub_cancel]
    have h_fin : (motzkinMuRho ρ) Set.univ ≠ ∞ := by
      rw [motzkinMuRho_of_pos hρ_pos, add_apply, smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
      refine ENNReal.add_ne_top.mpr ⟨?_, ENNReal.ofReal_ne_top⟩
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      have h_int := (integrable_inv_quad_semicircleReal hρ_pos).hasFiniteIntegral
      have hae : (fun x : ℝ ↦ ENNReal.ofReal (1 / (1 - x * ρ + ρ ^ 2))) =ᵐ[semicircleReal 0 1]
          fun x : ℝ ↦ ‖(1 - x * ρ + ρ ^ 2)⁻¹‖ₑ := by
        have hIcc : ∀ᵐ x ∂(semicircleReal 0 1), x ∈ Set.Icc (-2 : ℝ) 2 := by
          simpa using ae_mem_Icc_semicircleReal 0 1
        filter_upwards [hIcc] with x hx
        have hnn : 0 ≤ (1 - x * ρ + ρ ^ 2)⁻¹ := inv_nonneg.mpr (quad_nonneg hρ_pos.le hx.2)
        rw [one_div, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hnn]
      rw [lintegral_congr_ae hae]
      exact h_int.ne
    constructor
    rw [integral_const, smul_eq_mul, mul_one] at h_int_one
    exact (ENNReal.toReal_eq_one_iff _).mp h_int_one

private lemma two_le_add_inv {ρ : ℝ} (hρ : 1 ≤ ρ) : 2 ≤ ρ + ρ⁻¹ := by
  have hρ0 : 0 < ρ := by linarith
  have hdiff : ρ * (ρ + ρ⁻¹ - 2) = (ρ - 1) ^ 2 := by
    field_simp [hρ0.ne']
    ring
  have hsq : 0 ≤ (ρ - 1) ^ 2 := sq_nonneg _
  nlinarith

/-- For `ρ ≥ 1`, the topological support of `motzkinMuRho ρ` is contained in `[-2, ρ + ρ⁻¹]`. -/
theorem support_motzkinMuRho_subset {ρ : ℝ} (hρ : 1 ≤ ρ) :
    (motzkinMuRho ρ).support ⊆ Set.Icc (-2) (ρ + ρ⁻¹) := by
  have hρ0 : 0 < ρ := by linarith
  have h2R : 2 ≤ ρ + ρ⁻¹ := two_le_add_inv hρ
  have hnull_sc : (semicircleReal 0 1) (Set.Icc (-2) 2)ᶜ = 0 :=
    ae_iff.mp (by simpa using ae_mem_Icc_semicircleReal 0 1)
  have hnull_tot : (motzkinMuRho ρ) (Set.Icc (-2) (ρ + ρ⁻¹))ᶜ = 0 := by
    rw [motzkinMuRho_of_pos hρ0, add_apply, smul_apply, smul_eq_mul]
    have h1 : ((semicircleReal 0 1).withDensity
        (fun x ↦ ENNReal.ofReal (1 / (1 - x * ρ + ρ ^ 2)))) (Set.Icc (-2) (ρ + ρ⁻¹))ᶜ = 0 :=
      withDensity_absolutelyContinuous _ _
        (measure_mono_null (Set.compl_subset_compl.mpr (Set.Icc_subset_Icc_right h2R)) hnull_sc)
    have hmem : ρ + ρ⁻¹ ∈ Set.Icc (-2) (ρ + ρ⁻¹) := ⟨by linarith, le_rfl⟩
    have h2 : Measure.dirac (ρ + ρ⁻¹) (Set.Icc (-2) (ρ + ρ⁻¹))ᶜ = 0 := by
      simp [hmem]
    rw [h1, h2, zero_add, mul_zero]
  intro x hx
  by_contra hxs
  have hpos := (MeasureTheory.Measure.mem_support_iff_forall x).mp hx (Set.Icc (-2) (ρ + ρ⁻¹))ᶜ
    ((isOpen_compl_iff.mpr isClosed_Icc).mem_nhds hxs)
  exact hpos.ne' hnull_tot

/-- For `ρ ≥ 1`, the right endpoint `ρ + ρ⁻¹` lies in the topological support of
`motzkinMuRho ρ`. -/
theorem add_inv_mem_support_motzkinMuRho {ρ : ℝ} (hρ : 1 ≤ ρ) :
    ρ + ρ⁻¹ ∈ (motzkinMuRho ρ).support := by
  rw [MeasureTheory.Measure.mem_support_iff_forall]
  intro U hU_nhds
  by_contra! hU0
  rcases Metric.mem_nhds_iff.mp hU_nhds with ⟨ε, hε, hball⟩
  rcases eq_or_lt_of_le hρ with rfl | hgt
  · norm_num at hU0 hball ⊢
    rw [motzkinMuRho_of_pos_le_one zero_lt_one le_rfl] at hU0
    let δ : ℝ := min ε 1
    have hδ : 0 < δ := lt_min hε zero_lt_one
    have hIoo_sub : Set.Ioo (2 - δ) 2 ⊆ U := by
      intro x hx
      refine hball ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hx.2), neg_sub]
      linarith [hx.1, min_le_left ε 1]
    have hIoo_zero : ((semicircleReal 0 1).withDensity
        (fun x ↦ ENNReal.ofReal (1 / (1 - x * 1 + 1 ^ 2)))) (Set.Ioo (2 - δ) 2) = 0 :=
      measure_mono_null hIoo_sub hU0
    have hw_meas : Measurable (fun x : ℝ ↦ ENNReal.ofReal (1 / (1 - x * 1 + 1 ^ 2))) := by
      fun_prop
    rw [withDensity_apply_eq_zero hw_meas] at hIoo_zero
    have hIoo_pos : 0 < (semicircleReal 0 1) (Set.Ioo (2 - δ) 2) := by
      have h2_mem : (2 : ℝ) ∈ (semicircleReal 0 1).support := by simp [support_semicircleReal]
      have hpos := (MeasureTheory.Measure.mem_support_iff_forall 2).mp h2_mem (Set.Ioo (2 - δ) 3)
        (isOpen_Ioo.mem_nhds ⟨by linarith, by norm_num⟩)
      by_contra! h0
      have hsub : Set.Ioo (2 - δ) 3 ⊆ Set.Ioo (2 - δ) 2 ∪ (Set.Ioo (-2) 2)ᶜ := by
        intro x hx
        by_cases hx2 : x < 2
        · exact Or.inl ⟨hx.1, hx2⟩
        · exact Or.inr fun h ↦ hx2 h.2
      have hnull : (semicircleReal 0 1) (Set.Ioo (-2) 2)ᶜ = 0 :=
        ae_iff.mp ae_mem_Ioo_semicircleReal
      have hle : (semicircleReal 0 1) (Set.Ioo (2 - δ) 3) ≤ 0 :=
        (measure_mono hsub).trans ((measure_union_le _ _).trans (by simp [le_bot_iff.mp h0, hnull]))
      exact (lt_of_lt_of_le hpos hle).false
    have hsub_eq : {x : ℝ | ENNReal.ofReal (1 / (1 - x * 1 + 1 ^ 2)) ≠ 0} ∩ Set.Ioo (2 - δ) 2 =
        Set.Ioo (2 - δ) 2 := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, ne_eq, ENNReal.ofReal_eq_zero, not_le,
        and_iff_right_iff_imp]
      intro hx
      have h2x : 0 < 1 - x * 1 + 1 ^ 2 := by linarith [hx.2]
      positivity
    rw [hsub_eq] at hIoo_zero
    exact hIoo_pos.ne' hIoo_zero
  · have hρ0 : 0 < ρ := by linarith
    have hmass : 0 < max 0 (1 - 1 / ρ ^ 2) := by
      have h1 : 1 / ρ ^ 2 < 1 := (div_lt_one (sq_pos_of_pos hρ0)).mpr (by nlinarith)
      exact lt_max_of_lt_right (sub_pos.mpr h1)
    have hball_zero : (motzkinMuRho ρ) (Metric.ball (ρ + ρ⁻¹) ε) = 0 :=
      measure_mono_null hball (le_bot_iff.mp hU0)
    rw [motzkinMuRho_of_pos hρ0, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ Metric.isOpen_ball.measurableSet] at hball_zero
    have hmemB : ρ + ρ⁻¹ ∈ Metric.ball (ρ + ρ⁻¹) ε := Metric.mem_ball_self hε
    simp only [hmemB, Set.indicator_of_mem, Pi.one_apply, mul_one, add_eq_zero,
      ENNReal.ofReal_eq_zero, not_le.mpr hmass, and_false] at hball_zero

/-! ### Section 4: Lemma 4.2 -/

/-- Eventual strict positivity of `∫ x, (x + σ)^L dμ_{ρ₁}` for `σ > 0` and `ρ₁ ≥ 1`
(`\label{L-lim-F-rho}`). -/
theorem eventually_pos_integral_add_pow_motzkinMuRho {σ ρ₁ : ℝ} (hσ : 0 < σ) (hρ₁ : 1 ≤ ρ₁) :
    ∀ᶠ L : ℕ in atTop, 0 < ∫ x, (x + σ) ^ L ∂(motzkinMuRho ρ₁) := by
  have _ := isProbabilityMeasure_motzkinMuRho (by linarith : 0 ≤ ρ₁)
  exact eventually_pos_integral_add_pow_of_support (motzkinMuRho ρ₁) (two_le_add_inv hρ₁) hσ
    (support_motzkinMuRho_subset hρ₁) (add_inv_mem_support_motzkinMuRho hρ₁)

/-- **Lemma 4.2** (`\label{L-lim-F-rho}`, `\eqref{Lim-F-rho}`, lines 1111–1117): for `σ > 0`,
`ρ₁ ≥ 1`, and `F` continuous on `[-2, ρ₁ + ρ₁⁻¹]`,
`lim_{L → ∞} (∫ F(x)(x + σ)^L dμ_{ρ₁}) / (∫ (x + σ)^L dμ_{ρ₁}) = F(ρ₁ + ρ₁⁻¹)`. -/
theorem tendsto_motzkinMuRho_ratio {σ ρ₁ : ℝ} (hσ : 0 < σ) (hρ₁ : 1 ≤ ρ₁) {F : ℝ → ℝ}
    (hF : ContinuousOn F (Set.Icc (-2) (ρ₁ + ρ₁⁻¹))) :
    Tendsto (fun L : ℕ ↦
        (∫ x, F x * (x + σ) ^ L ∂(motzkinMuRho ρ₁)) /
          (∫ x, (x + σ) ^ L ∂(motzkinMuRho ρ₁)))
      atTop (𝓝 (F (ρ₁ + ρ₁⁻¹))) := by
  have _ := isProbabilityMeasure_motzkinMuRho (by linarith : 0 ≤ ρ₁)
  exact tendsto_integral_div_integral_of_support_subset (motzkinMuRho ρ₁) (two_le_add_inv hρ₁) hσ
    (support_motzkinMuRho_subset hρ₁) (add_inv_mem_support_motzkinMuRho hρ₁) hF

/-! ### Section 4: Lemma 4.1 -/

private lemma iterate_tridiagOp_one_apply (σ : ℝ) (L : ℕ) (v : ℕ → ℝ) (m : ℕ) :
    ((tridiagOp σ 1)^[L] v) m =
      ∑ n ∈ Finset.range (m + L + 1),
        motzkinWeightSum (fun _ ↦ σ) (fun _ ↦ 1) L m n * v n := by
  induction L generalizing m with
  | zero =>
    simp only [Function.iterate_zero, id_eq, motzkinWeightSum_zero]
    rw [Finset.sum_eq_single m (fun _ _ hn ↦ by simp [Ne.symm hn])
      (fun hm ↦ absurd (Finset.mem_range.mpr (by omega)) hm)]
    simp
  | succ L ih =>
    rw [Function.iterate_succ_apply', tridiagOp_apply]
    have hsum_eq : ∀ k ≤ m + 1,
        ∑ n ∈ Finset.range (k + L + 1), motzkinWeightSum (fun _ ↦ σ) (fun _ ↦ 1) L k n * v n =
          ∑ n ∈ Finset.range (m + (L + 1) + 1),
            motzkinWeightSum (fun _ ↦ σ) (fun _ ↦ 1) L k n * v n := fun k hk ↦ by
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun n _ hnk ↦ ?_
      rw [Finset.mem_range, not_lt] at hnk
      rw [motzkinWeightSum_const_eq_zero_of_lt σ (by omega), zero_mul]
    simp_rw [motzkinWeightSum_succ_left, one_mul, add_mul, mul_assoc]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [ih (m + 1), hsum_eq (m + 1) le_rfl, ih m, hsum_eq m (by omega)]
    cases m with
    | zero => simp; ring
    | succ m' =>
      simp only [show m' + 1 ≠ 0 by omega, ↓reduceIte, add_tsub_cancel_right, inv_one, one_mul]
      rw [ih m', hsum_eq m' (by omega)]
      ring

private lemma geom_mul_sum_chebyshev_S (ρ x : ℝ) (N : ℕ) :
    (1 - x * ρ + ρ ^ 2) *
        ∑ n ∈ Finset.range N, ρ ^ n * (Polynomial.Chebyshev.S ℝ (n : ℤ)).eval x =
      1 - ρ ^ N * (Polynomial.Chebyshev.S ℝ (N : ℤ)).eval x +
        ρ ^ (N + 1) * (if N = 0 then 0 else
          (Polynomial.Chebyshev.S ℝ ((N - 1 : ℕ) : ℤ)).eval x) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    cases N with
    | zero => simp; ring
    | succ N' =>
      simp only [show N' + 1 ≠ 0 by omega, show N' + 1 + 1 ≠ 0 by omega, ↓reduceIte,
        add_tsub_cancel_right]
      have hrec := congrArg (fun p : Polynomial ℝ ↦ p.eval x)
        (Polynomial.Chebyshev.S_add_two ℝ (N' : ℤ))
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X] at hrec
      rw [show ((N' : ℤ) + 2) = ((N' + 2 : ℕ) : ℤ) by omega,
        show ((N' : ℤ) + 1) = ((N' + 1 : ℕ) : ℤ) by omega] at hrec
      rw [hrec]
      ring

private lemma tsum_geom_chebyshev_S {x ρ : ℝ} (hx : x ∈ Set.Icc (-2 : ℝ) 2) (hρ : |ρ| < 1) :
    (∑' n : ℕ, ρ ^ n * (Polynomial.Chebyshev.S ℝ (n : ℤ)).eval x) =
      (1 - x * ρ + ρ ^ 2)⁻¹ := by
  have hpos : 0 < 1 - x * ρ + ρ ^ 2 := by
    have habs : |x * ρ| ≤ 2 * |ρ| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨hx.1, hx.2⟩) (abs_nonneg ρ)
    have h1 : -(2 * |ρ|) ≤ x * ρ := (abs_le.mp habs).1
    have h2 : x * ρ ≤ 2 * |ρ| := (abs_le.mp habs).2
    have hsq : ρ ^ 2 = |ρ| ^ 2 := (sq_abs ρ).symm
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hρ.ne)]
  have h_n_pow_sum : Summable (fun n : ℕ ↦ (n : ℝ) * |ρ| ^ n) :=
    (hasSum_coe_mul_geometric_of_norm_lt_one (by simpa using hρ)).summable
  have h_pow_sum : Summable (fun n : ℕ ↦ |ρ| ^ n) :=
    summable_geometric_of_lt_one (abs_nonneg ρ) hρ
  have h_n_pow : Tendsto (fun n : ℕ ↦ (n : ℝ) * |ρ| ^ n) atTop (𝓝 0) :=
    h_n_pow_sum.tendsto_atTop_zero
  have h_pow : Tendsto (fun n : ℕ ↦ |ρ| ^ n) atTop (𝓝 0) :=
    h_pow_sum.tendsto_atTop_zero
  have hsumm : Summable (fun n : ℕ ↦ ρ ^ n * (Polynomial.Chebyshev.S ℝ (n : ℤ)).eval x) := by
    refine Summable.of_norm_bounded (h_n_pow_sum.add h_pow_sum) fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    calc |ρ| ^ n * |(Polynomial.Chebyshev.S ℝ (n : ℤ)).eval x|
        ≤ |ρ| ^ n * ((n : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left (abs_chebyshev_S_eval_le hx n) (pow_nonneg (abs_nonneg ρ) n)
      _ = (n : ℝ) * |ρ| ^ n + |ρ| ^ n := by ring
  have ht1 : Tendsto (fun N : ℕ ↦ ρ ^ N * (Polynomial.Chebyshev.S ℝ (N : ℤ)).eval x)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun N ↦ ?_) (by simpa using h_n_pow.add h_pow)
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    calc |ρ| ^ N * |(Polynomial.Chebyshev.S ℝ (N : ℤ)).eval x|
        ≤ |ρ| ^ N * ((N : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left (abs_chebyshev_S_eval_le hx N) (pow_nonneg (abs_nonneg ρ) N)
      _ = (N : ℝ) * |ρ| ^ N + |ρ| ^ N := by ring
  have ht2 : Tendsto (fun N : ℕ ↦ ρ ^ (N + 1) * (if N = 0 then 0 else
      (Polynomial.Chebyshev.S ℝ ((N - 1 : ℕ) : ℤ)).eval x)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun N ↦ ?_) (by simpa using (h_n_pow.add h_pow).const_mul |ρ|)
    rw [Real.norm_eq_abs, abs_mul, abs_pow, pow_succ']
    cases N with
    | zero => simp
    | succ N' =>
      simp only [show N' + 1 ≠ 0 by omega, ↓reduceIte, add_tsub_cancel_right]
      have h1 : |(Polynomial.Chebyshev.S ℝ ((N' : ℕ) : ℤ)).eval x| ≤
          ((N' + 1 : ℕ) : ℝ) + 1 :=
        (abs_chebyshev_S_eval_le hx N').trans (by push_cast; linarith)
      calc |ρ| * |ρ| ^ (N' + 1) * |(Polynomial.Chebyshev.S ℝ ((N' : ℕ) : ℤ)).eval x|
          ≤ |ρ| * |ρ| ^ (N' + 1) * (((N' + 1 : ℕ) : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = |ρ| * (((N' + 1 : ℕ) : ℝ) * |ρ| ^ (N' + 1) + |ρ| ^ (N' + 1)) := by ring
  have hnum : Tendsto (fun N : ℕ ↦ 1 - ρ ^ N * (Polynomial.Chebyshev.S ℝ (N : ℤ)).eval x +
      ρ ^ (N + 1) * (if N = 0 then 0 else
        (Polynomial.Chebyshev.S ℝ ((N - 1 : ℕ) : ℤ)).eval x)) atTop (𝓝 (1 - 0 + 0)) :=
    (tendsto_const_nhds.sub ht1).add ht2
  rw [sub_zero, add_zero] at hnum
  have hdiv := hnum.div_const (1 - x * ρ + ρ ^ 2)
  rw [one_div] at hdiv
  have hlim_part : Tendsto (fun N : ℕ ↦
      ∑ n ∈ Finset.range N, ρ ^ n * (Polynomial.Chebyshev.S ℝ (n : ℤ)).eval x)
      atTop (𝓝 ((1 - x * ρ + ρ ^ 2)⁻¹)) :=
    hdiv.congr fun N ↦ by rw [← geom_mul_sum_chebyshev_S, mul_div_cancel_left₀ _ hpos.ne']
  exact tendsto_nhds_unique hsumm.hasSum.tendsto_sum_nat hlim_part

private lemma iterate_tridiagOp_geom_eq_of_lt_one {σ ρ : ℝ} (hσ : 0 ≤ σ) (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) (L m : ℕ) :
    ((tridiagOp σ 1)^[L] (fun n ↦ ρ ^ n)) m =
      ∫ x, (x + σ) ^ L * (Polynomial.Chebyshev.S ℝ (m : ℤ)).eval x ∂(motzkinMuRho ρ) := by
  let μ : Measure ℝ := semicircleReal 0 1
  let F : ℕ → ℝ → ℝ := fun n x ↦
    ρ ^ n * ((Polynomial.Chebyshev.S ℝ (m : ℤ)).eval x *
      (Polynomial.Chebyshev.S ℝ (n : ℤ)).eval x * (x + σ) ^ L)
  have hae_Icc : ∀ᵐ x ∂μ, x ∈ Set.Icc (-2 : ℝ) 2 := by
    simpa [μ] using ae_mem_Icc_semicircleReal 0 1
  have hF_int : ∀ n : ℕ, Integrable (F n) μ := fun n ↦ by
    rw [← Measure.restrict_eq_self_of_ae_mem hae_Icc]
    exact (by dsimp [F]; fun_prop : Continuous (F n)).continuousOn.integrableOn_Icc
  have hF_norm_le : ∀ n : ℕ, ∫ x, ‖F n x‖ ∂μ ≤
      ((m : ℝ) + 1) * (2 + σ) ^ L * (((n : ℝ) + 1) * ρ ^ n) := fun n ↦ by
    have hpt : ∀ᵐ x ∂μ, ‖F n x‖ ≤ ((m : ℝ) + 1) * (2 + σ) ^ L * (((n : ℝ) + 1) * ρ ^ n) := by
      filter_upwards [hae_Icc] with x hx
      dsimp [F]
      rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, abs_of_pos hρ0]
      have hxσ : |x + σ| ≤ 2 + σ := by
        rw [abs_le]
        constructor <;> linarith [hx.1, hx.2]
      calc ρ ^ n * (|(Polynomial.Chebyshev.S ℝ (m : ℤ)).eval x| *
            |(Polynomial.Chebyshev.S ℝ (n : ℤ)).eval x| * |x + σ| ^ L)
          ≤ ρ ^ n * (((m : ℝ) + 1) * ((n : ℝ) + 1) * (2 + σ) ^ L) := by
            gcongr
            · exact abs_chebyshev_S_eval_le hx m
            · exact abs_chebyshev_S_eval_le hx n
        _ = ((m : ℝ) + 1) * (2 + σ) ^ L * (((n : ℝ) + 1) * ρ ^ n) := by ring
    calc ∫ x, ‖F n x‖ ∂μ
        ≤ ∫ _ : ℝ, ((m : ℝ) + 1) * (2 + σ) ^ L * (((n : ℝ) + 1) * ρ ^ n) ∂μ :=
          integral_mono_ae (hF_int n).norm (integrable_const _) hpt
      _ = ((m : ℝ) + 1) * (2 + σ) ^ L * (((n : ℝ) + 1) * ρ ^ n) := by simp [μ]
  have hsum_norm : Summable (fun n : ℕ ↦ ∫ x, ‖F n x‖ ∂μ) := by
    have hs1 : Summable (fun n : ℕ ↦ ((n : ℝ) + 1) * ρ ^ n) := by
      have ha : Summable (fun n : ℕ ↦ (n : ℝ) * ρ ^ n) :=
        (hasSum_coe_mul_geometric_of_norm_lt_one (by simpa [abs_of_pos hρ0] using hρ1)).summable
      have hb : Summable (fun n : ℕ ↦ ρ ^ n) := summable_geometric_of_lt_one hρ0.le hρ1
      simpa [add_mul] using ha.add hb
    exact Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      hF_norm_le (hs1.mul_left _)
  have h_enorm_lt : ∑' n : ℕ, ∫⁻ x, ‖F n x‖ₑ ∂μ < ∞ := by
    have h_eq : (fun n : ℕ ↦ ∫⁻ x, ‖F n x‖ₑ ∂μ) = fun n : ℕ ↦ ENNReal.ofReal (∫ x, ‖F n x‖ ∂μ) :=
      funext fun n ↦ (ofReal_integral_norm_eq_lintegral_eNorm (hF_int n)).symm
    rw [h_eq, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      hsum_norm]
    exact ENNReal.ofReal_lt_top
  have hae_tsum : ∀ᵐ x ∂μ, (∑' n : ℕ, F n x) =
      ((x + σ) ^ L * (Polynomial.Chebyshev.S ℝ (m : ℤ)).eval x) / (1 - x * ρ + ρ ^ 2) := by
    filter_upwards [hae_Icc] with x hx
    have hrew : (∑' n : ℕ, F n x) =
        ((x + σ) ^ L * (Polynomial.Chebyshev.S ℝ (m : ℤ)).eval x) *
          ∑' n : ℕ, ρ ^ n * (Polynomial.Chebyshev.S ℝ (n : ℤ)).eval x := by
      rw [← tsum_mul_left]
      refine tsum_congr fun n ↦ ?_
      dsimp [F]
      ring
    rw [hrew, tsum_geom_chebyshev_S hx (by simpa only [abs_of_pos hρ0] using hρ1), div_eq_mul_inv]
  have htsum_fin : (∑' n : ℕ, motzkinWeightSum (fun _ ↦ σ) (fun _ ↦ 1) L m n * ρ ^ n) =
      ∑ n ∈ Finset.range (m + L + 1),
        motzkinWeightSum (fun _ ↦ σ) (fun _ ↦ 1) L m n * ρ ^ n :=
    tsum_eq_sum fun n hn ↦ by
      rw [Finset.mem_range, not_lt] at hn
      rw [motzkinWeightSum_const_eq_zero_of_lt σ (by omega), zero_mul]
  rw [iterate_tridiagOp_one_apply, ← htsum_fin]
  have hterm_eq : (fun n : ℕ ↦ motzkinWeightSum (fun _ ↦ σ) (fun _ ↦ 1) L m n * ρ ^ n) =
      fun n : ℕ ↦ ∫ x, F n x ∂μ := by
    ext n
    dsimp [F]
    rw [integral_const_mul, integral_chebyshev_S_mul_add_pow_semicircleReal]
    ring
  rw [hterm_eq, ← MeasureTheory.integral_tsum (fun n ↦ (hF_int n).1) h_enorm_lt.ne,
    integral_congr_ae hae_tsum, integral_motzkinMuRho hρ0 (by fun_prop)]
  have hle : 1 - 1 / ρ ^ 2 ≤ 0 := by
    have h1 : 1 ≤ 1 / ρ ^ 2 := (le_div_iff₀ (sq_pos_of_pos hρ0)).mpr (by nlinarith)
    linarith
  rw [max_eq_left hle, zero_mul, add_zero]

private lemma integral_sum_range_eq {μ : Measure ℝ} [IsFiniteMeasure μ] (n : ℕ)
    (f : ℕ → ℝ → ℝ) (hf : ∀ k, Integrable (f k) μ) :
    ∫ x, ∑ k ∈ Finset.range n, f k x ∂μ = ∑ k ∈ Finset.range n, ∫ x, f k x ∂μ := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp_rw [Finset.sum_range_succ]
    have hsum_int : Integrable (fun x ↦ ∑ k ∈ Finset.range n, f k x) μ := by
      clear ih
      induction n with
      | zero => simp
      | succ m ihm =>
        simp_rw [Finset.sum_range_succ]
        exact ihm.add (hf m)
    rw [integral_add hsum_int (hf n), ih]

private lemma eval_sum_range_eq (n : ℕ) (f : ℕ → Polynomial ℝ) (z : ℝ) :
    (∑ k ∈ Finset.range n, f k).eval z = ∑ k ∈ Finset.range n, (f k).eval z := by
  induction n with
  | zero => simp
  | succ n ih => simp [Finset.sum_range_succ, ih]

private def polyQuoEval (P : Polynomial ℝ) (z x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (P.natDegree + 1),
    P.coeff k * ∑ j ∈ Finset.range k, x ^ j * z ^ (k - 1 - j)

private def polyQuoInt (P : Polynomial ℝ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (P.natDegree + 1),
    Polynomial.C (P.coeff k) * ∑ j ∈ Finset.range k,
      Polynomial.C (∫ x : ℝ, x ^ j ∂(semicircleReal 0 1)) * Polynomial.X ^ (k - 1 - j)

private lemma polyQuoEval_identity (P : Polynomial ℝ) (z x : ℝ) :
    (x - z) * polyQuoEval P z x + P.eval z = P.eval x := by
  dsimp [polyQuoEval]
  rw [Finset.mul_sum]
  have hterm : ∀ k ∈ Finset.range (P.natDegree + 1),
      (x - z) * (P.coeff k * ∑ j ∈ Finset.range k, x ^ j * z ^ (k - 1 - j)) =
        P.coeff k * x ^ k - P.coeff k * z ^ k := fun k _ ↦ by
    calc (x - z) * (P.coeff k * ∑ j ∈ Finset.range k, x ^ j * z ^ (k - 1 - j))
        = P.coeff k * ((∑ j ∈ Finset.range k, x ^ j * z ^ (k - 1 - j)) * (x - z)) := by ring
      _ = P.coeff k * (x ^ k - z ^ k) := by rw [geom_sum₂_mul]
      _ = P.coeff k * x ^ k - P.coeff k * z ^ k := by ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib,
    ← Polynomial.eval_eq_sum_range' (Nat.lt_succ_self _),
    ← Polynomial.eval_eq_sum_range' (Nat.lt_succ_self _)]
  ring

private lemma integral_polyQuoEval (P : Polynomial ℝ) (z : ℝ) :
    ∫ x, polyQuoEval P z x ∂(semicircleReal 0 1) = (polyQuoInt P).eval z := by
  have hae : ∀ᵐ x ∂(semicircleReal 0 1), x ∈ Set.Icc (-2 : ℝ) 2 := by
    simpa using ae_mem_Icc_semicircleReal 0 1
  have hint : ∀ k : ℕ,
      Integrable (fun x : ℝ ↦ P.coeff k * ∑ j ∈ Finset.range k, x ^ j * z ^ (k - 1 - j))
        (semicircleReal 0 1) := fun k ↦ by
    rw [← Measure.restrict_eq_self_of_ae_mem hae]
    exact (by fun_prop : Continuous fun x : ℝ ↦
      P.coeff k * ∑ j ∈ Finset.range k, x ^ j * z ^ (k - 1 - j)).continuousOn.integrableOn_Icc
  dsimp [polyQuoEval, polyQuoInt]
  rw [integral_sum_range_eq _ _ hint, eval_sum_range_eq]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul, Polynomial.eval_mul, Polynomial.eval_C, eval_sum_range_eq]
  congr 1
  have hint_j : ∀ j : ℕ,
      Integrable (fun x : ℝ ↦ x ^ j * z ^ (k - 1 - j)) (semicircleReal 0 1) := fun j ↦ by
    rw [← Measure.restrict_eq_self_of_ae_mem hae]
    exact (by fun_prop : Continuous fun x : ℝ ↦
      x ^ j * z ^ (k - 1 - j)).continuousOn.integrableOn_Icc
  rw [integral_sum_range_eq _ _ hint_j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_mul_const]
  simp

private def laurentLift (d : ℕ) (Q : Polynomial ℝ) : Polynomial ℝ :=
  ∑ i ∈ Finset.range (d + 1),
    Polynomial.C (Q.coeff i) * (Polynomial.X ^ 2 + 1) ^ i * Polynomial.X ^ (d - i)

private lemma laurentLift_eval {d : ℕ} {Q : Polynomial ℝ} (hdeg : Q.natDegree ≤ d)
    {ρ : ℝ} (hρ : ρ ≠ 0) :
    (laurentLift d Q).eval ρ = ρ ^ d * Q.eval (ρ + ρ⁻¹) := by
  dsimp [laurentLift]
  rw [eval_sum_range_eq, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one]
  have hquad : ρ ^ 2 + 1 = ρ * (ρ + ρ⁻¹) := by field_simp [hρ]
  rw [hquad, mul_pow]
  calc Q.coeff i * (ρ ^ i * (ρ + ρ⁻¹) ^ i) * ρ ^ (d - i)
      = Q.coeff i * (ρ + ρ⁻¹) ^ i * (ρ ^ i * ρ ^ (d - i)) := by ring
    _ = Q.coeff i * (ρ + ρ⁻¹) ^ i * ρ ^ (i + (d - i)) := by rw [← pow_add]
    _ = ρ ^ d * (Q.coeff i * (ρ + ρ⁻¹) ^ i) := by rw [Nat.add_sub_of_le hid]; ring

private lemma integral_motzkinMuRho_poly_of_ne_one (P : Polynomial ℝ) {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≠ 1) :
    ∫ x, P.eval x ∂(motzkinMuRho ρ) =
      -ρ⁻¹ * (polyQuoInt P).eval (ρ + ρ⁻¹) + P.eval (ρ + ρ⁻¹) := by
  set z : ℝ := ρ + ρ⁻¹
  rw [integral_motzkinMuRho hρ (Polynomial.continuous P).continuousOn]
  have hae : ∀ᵐ x ∂(semicircleReal 0 1), x ∈ Set.Icc (-2 : ℝ) 2 := by
    simpa using ae_mem_Icc_semicircleReal 0 1
  have hint1 : Integrable (fun x : ℝ ↦ -ρ⁻¹ * polyQuoEval P z x) (semicircleReal 0 1) := by
    rw [← Measure.restrict_eq_self_of_ae_mem hae]
    exact (by dsimp [polyQuoEval]; fun_prop : Continuous fun x : ℝ ↦
      -ρ⁻¹ * polyQuoEval P z x).continuousOn.integrableOn_Icc
  have hint2 : Integrable (fun x : ℝ ↦ (P.eval z * ρ⁻¹) * (1 - x * ρ + ρ ^ 2)⁻¹ * ρ)
      (semicircleReal 0 1) :=
    ((integrable_inv_quad_semicircleReal hρ).const_mul _).mul_const _
  have hae_eq : (fun x : ℝ ↦ P.eval x / (1 - x * ρ + ρ ^ 2)) =ᵐ[semicircleReal 0 1]
      fun x : ℝ ↦ (-ρ⁻¹ * polyQuoEval P z x) +
        (P.eval z * ρ⁻¹) * (1 - x * ρ + ρ ^ 2)⁻¹ * ρ := by
    filter_upwards [hae] with x hx
    have hden : 1 - x * ρ + ρ ^ 2 ≠ 0 := (quad_pos_of_ne_one hρ hρ1 hx).ne'
    have hq : 1 - x * ρ + ρ ^ 2 = -ρ * (x - z) := by
      dsimp [z]
      field_simp [hρ.ne']
      ring
    rw [div_eq_iff hden, add_mul]
    have h1 : (-ρ⁻¹ * polyQuoEval P z x) * (1 - x * ρ + ρ ^ 2) =
        (x - z) * polyQuoEval P z x := by
      rw [hq]
      field_simp [hρ.ne']
    have h2 : (P.eval z * ρ⁻¹ * (1 - x * ρ + ρ ^ 2)⁻¹ * ρ) * (1 - x * ρ + ρ ^ 2) =
        P.eval z := by
      calc (P.eval z * ρ⁻¹ * (1 - x * ρ + ρ ^ 2)⁻¹ * ρ) * (1 - x * ρ + ρ ^ 2)
          = P.eval z * (ρ⁻¹ * ρ) * ((1 - x * ρ + ρ ^ 2)⁻¹ * (1 - x * ρ + ρ ^ 2)) := by ring
        _ = P.eval z := by rw [inv_mul_cancel₀ hρ.ne', inv_mul_cancel₀ hden, mul_one, mul_one]
    rw [h1, h2, polyQuoEval_identity]
  rw [integral_congr_ae hae_eq, integral_add hint1 hint2, integral_const_mul, integral_polyQuoEval,
    integral_mul_const, integral_const_mul, integral_inv_quad_semicircleReal hρ hρ1]
  have hsum_one : min 1 (1 / ρ ^ 2) + max 0 (1 - 1 / ρ ^ 2) = 1 := by
    rcases lt_or_gt_of_ne hρ1 with hlt | hgt
    · have h1 : 1 ≤ 1 / ρ ^ 2 := (one_le_div (sq_pos_of_pos hρ)).mpr (by nlinarith)
      rw [min_eq_left h1, max_eq_left (by linarith), add_zero]
    · have h1 : 1 / ρ ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hρ)).mpr (by nlinarith)
      rw [min_eq_right h1, max_eq_right (by linarith), add_sub_cancel]
  calc -ρ⁻¹ * (polyQuoInt P).eval z +
        P.eval z * ρ⁻¹ * min 1 (1 / ρ ^ 2) * ρ + max 0 (1 - 1 / ρ ^ 2) * P.eval z
      = -ρ⁻¹ * (polyQuoInt P).eval z +
          P.eval z * (min 1 (1 / ρ ^ 2) * (ρ⁻¹ * ρ) + max 0 (1 - 1 / ρ ^ 2)) := by ring
    _ = -ρ⁻¹ * (polyQuoInt P).eval z + P.eval z := by
        rw [inv_mul_cancel₀ hρ.ne', mul_one, hsum_one, mul_one]

private lemma iterate_tridiagOp_geom_eq_of_ne_one {σ ρ₁ : ℝ} (hσ : 0 ≤ σ) (hρ₁ : 0 < ρ₁)
    (hρ₁_ne : ρ₁ ≠ 1) (L m : ℕ) :
    ((tridiagOp σ 1)^[L] (fun n ↦ ρ₁ ^ n)) m =
      ∫ x, (x + σ) ^ L * (Polynomial.Chebyshev.S ℝ (m : ℤ)).eval x ∂(motzkinMuRho ρ₁) := by
  let P : Polynomial ℝ :=
    (Polynomial.X + Polynomial.C σ) ^ L * Polynomial.Chebyshev.S ℝ (m : ℤ)
  have hP_eval : ∀ x : ℝ, P.eval x =
      (x + σ) ^ L * (Polynomial.Chebyshev.S ℝ (m : ℤ)).eval x := fun x ↦ by
    simp [P]
  simp_rw [← hP_eval]
  let d : ℕ := max (m + L) (max P.natDegree (polyQuoInt P).natDegree)
  let lhsPoly : Polynomial ℝ :=
    ∑ n ∈ Finset.range (m + L + 1),
      Polynomial.C (motzkinWeightSum (fun _ ↦ σ) (fun _ ↦ 1) L m n) *
        Polynomial.X ^ (n + 2 * d + 1)
  let rhsPoly : Polynomial ℝ :=
    -Polynomial.X ^ d * laurentLift d (polyQuoInt P) +
      Polynomial.X ^ (d + 1) * laurentLift d P
  have hlhs_eval : ∀ ρ : ℝ, lhsPoly.eval ρ =
      ρ ^ (2 * d + 1) * ((tridiagOp σ 1)^[L] (fun n ↦ ρ ^ n)) m := fun ρ ↦ by
    dsimp [lhsPoly]
    rw [eval_sum_range_eq, iterate_tridiagOp_one_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [show n + 2 * d + 1 = (2 * d + 1) + n by omega, pow_add]
    ring
  have hrhs_eval : ∀ {ρ : ℝ}, 0 < ρ → ρ ≠ 1 →
      rhsPoly.eval ρ = ρ ^ (2 * d + 1) * ∫ x, P.eval x ∂(motzkinMuRho ρ) := fun {ρ} hρ hρ1 ↦ by
    dsimp [rhsPoly]
    rw [integral_motzkinMuRho_poly_of_ne_one P hρ hρ1]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_neg,
      Polynomial.eval_pow, Polynomial.eval_X]
    rw [laurentLift_eval (le_trans (le_max_right _ _) (le_max_right _ _)) hρ.ne',
      laurentLift_eval (le_trans (le_max_left _ _) (le_max_right _ _)) hρ.ne',
      show 2 * d + 1 = d + 1 + d by omega, pow_add ρ (d + 1) d, pow_succ' ρ d]
    have hinv : ρ * ρ⁻¹ = 1 := mul_inv_cancel₀ hρ.ne'
    calc -ρ ^ d * (ρ ^ d * (polyQuoInt P).eval (ρ + ρ⁻¹)) +
          ρ * ρ ^ d * (ρ ^ d * P.eval (ρ + ρ⁻¹))
        = ρ * ρ ^ d * ρ ^ d * (-ρ⁻¹ * (polyQuoInt P).eval (ρ + ρ⁻¹) + P.eval (ρ + ρ⁻¹)) +
            ρ ^ d * ρ ^ d * (ρ * ρ⁻¹ - 1) * (polyQuoInt P).eval (ρ + ρ⁻¹) := by ring
      _ = ρ * ρ ^ d * ρ ^ d * (-ρ⁻¹ * (polyQuoInt P).eval (ρ + ρ⁻¹) + P.eval (ρ + ρ⁻¹)) := by
          rw [hinv, sub_self, mul_zero, zero_mul, add_zero]
  have hpoly_eq : lhsPoly = rhsPoly := by
    refine Polynomial.eq_of_infinite_eval_eq lhsPoly rhsPoly
      ((Set.Ioo_infinite zero_lt_one).mono fun ρ (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) ↦ ?_)
    rw [Set.mem_ofPred_eq, hlhs_eval ρ, hrhs_eval hρ.1 hρ.2.ne]
    congr 1
    have hlt := iterate_tridiagOp_geom_eq_of_lt_one hσ hρ.1 hρ.2 L m
    simpa only [hP_eval] using hlt
  have hval := congrArg (fun q : Polynomial ℝ ↦ q.eval ρ₁) hpoly_eq
  rw [hlhs_eval ρ₁, hrhs_eval hρ₁ hρ₁_ne] at hval
  exact mul_left_cancel₀ (pow_ne_zero (2 * d + 1) hρ₁.ne') hval

/-- **Lemma 4.1** (`\label{L-rho-I}`, `\eqref{VMW2I}`, lines 1010–1108): for `σ ≥ 0`, `ρ₁ > 0`,
and `L, m : ℕ`, `(M_1^L W_{ρ₁}(1))_m = ∫ x, (x + σ)^L S_m(x) dμ_{ρ₁}(x)`. -/
theorem iterate_tridiagOp_geom_eq_integral_motzkinMuRho {σ ρ₁ : ℝ} (hσ : 0 ≤ σ) (hρ₁ : 0 < ρ₁)
    (L m : ℕ) :
    ((tridiagOp σ 1)^[L] (fun n ↦ ρ₁ ^ n)) m =
      ∫ x, (x + σ) ^ L * (Polynomial.Chebyshev.S ℝ (m : ℤ)).eval x ∂(motzkinMuRho ρ₁) := by
  by_cases hρ₁_ne : ρ₁ = 1
  · subst hρ₁_ne
    let μ : Measure ℝ := semicircleReal 0 1
    let g : ℝ → ℝ := fun x ↦ (x + σ) ^ L * (Polynomial.Chebyshev.S ℝ (m : ℤ)).eval x
    let F : ℝ → ℝ → ℝ := fun ρ x ↦ g x * (1 - x * ρ + ρ ^ 2)⁻¹
    let B : ℝ := (2 + σ) ^ L * ((m : ℝ) + 1)
    have hB0 : 0 ≤ B := by positivity
    have hlim_lhs : Tendsto (fun ρ : ℝ ↦ ((tridiagOp σ 1)^[L] (fun n ↦ ρ ^ n)) m)
        (nhdsWithin 1 (Set.Ioi 1)) (𝓝 (((tridiagOp σ 1)^[L] (fun n ↦ (1 : ℝ) ^ n)) m)) := by
      simp_rw [iterate_tridiagOp_one_apply]
      refine tendsto_nhdsWithin_of_tendsto_nhds ?_
      have hcont : Continuous (fun ρ : ℝ ↦ ∑ n ∈ Finset.range (m + L + 1),
          motzkinWeightSum (fun _ ↦ σ) (fun _ ↦ 1) L m n * ρ ^ n) := by fun_prop
      exact hcont.tendsto 1
    have hae_Ioo : ∀ᵐ x ∂μ, x ∈ Set.Ioo (-2 : ℝ) 2 := ae_mem_Ioo_semicircleReal
    have hF_meas : ∀ᶠ ρ : ℝ in nhdsWithin 1 (Set.Ioi 1), AEStronglyMeasurable (F ρ) μ := by
      filter_upwards [self_mem_nhdsWithin] with ρ hρ
      have hρ_gt : 1 < ρ := hρ
      have hρ_pos : 0 < ρ := by linarith
      simpa only [F, div_eq_mul_inv] using
        (integrable_div_quad_semicircleReal hρ_pos
          (by dsimp [g]; fun_prop : Continuous g).continuousOn).aestronglyMeasurable
    have hF_bound : ∀ᶠ ρ : ℝ in nhdsWithin 1 (Set.Ioi 1),
        ∀ᵐ x ∂μ, ‖F ρ x‖ ≤ B * (2 - x)⁻¹ := by
      filter_upwards [self_mem_nhdsWithin] with ρ hρ
      have hρ_gt : 1 < ρ := hρ
      filter_upwards [hae_Ioo] with x hx
      have h2x : 0 < 2 - x := sub_pos.mpr hx.2
      have hquad_ge : 2 - x ≤ 1 - x * ρ + ρ ^ 2 := by
        rw [quad_eq_sq_add_mul]
        nlinarith [sq_nonneg (1 - ρ)]
      have hquad_pos : 0 < 1 - x * ρ + ρ ^ 2 := lt_of_lt_of_le h2x hquad_ge
      have hgx : |g x| ≤ B := by
        dsimp [g, B]
        rw [abs_mul, abs_pow]
        have hxσ : |x + σ| ≤ 2 + σ := by
          rw [abs_le]
          constructor <;> linarith [hx.1, hx.2]
        exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hxσ L)
          (abs_chebyshev_S_eval_le ⟨hx.1.le, hx.2.le⟩ m) (abs_nonneg _) (pow_nonneg (by linarith) L)
      dsimp [F]
      rw [abs_mul, abs_of_pos (inv_pos.mpr hquad_pos)]
      exact mul_le_mul hgx ((inv_le_inv₀ hquad_pos h2x).mpr hquad_ge)
        (inv_nonneg.mpr hquad_pos.le) hB0
    have hF_lim : ∀ᵐ x ∂μ, Tendsto (fun ρ : ℝ ↦ F ρ x) (nhdsWithin 1 (Set.Ioi 1))
        (𝓝 (g x * (2 - x)⁻¹)) := by
      filter_upwards [hae_Ioo] with x hx
      have h2x : 0 < 2 - x := sub_pos.mpr hx.2
      have hcont : ContinuousAt (fun ρ : ℝ ↦ g x * (1 - x * ρ + ρ ^ 2)⁻¹) 1 := by
        refine ContinuousAt.mul continuousAt_const (ContinuousAt.inv₀ ?_ ?_)
        · fun_prop
        · linarith
      have hval : g x * (1 - x * 1 + 1 ^ 2)⁻¹ = g x * (2 - x)⁻¹ := by ring_nf
      rw [← hval]
      exact tendsto_nhdsWithin_of_tendsto_nhds hcont.tendsto
    have hdom : Tendsto (fun ρ : ℝ ↦ ∫ x, F ρ x ∂μ) (nhdsWithin 1 (Set.Ioi 1))
        (𝓝 (∫ x, g x * (2 - x)⁻¹ ∂μ)) :=
      tendsto_integral_filter_of_dominated_convergence (fun x ↦ B * (2 - x)⁻¹)
        hF_meas hF_bound (integrable_inv_sub_two_semicircleReal.const_mul B) hF_lim
    have hatom : Tendsto (fun ρ : ℝ ↦ max 0 (1 - 1 / ρ ^ 2) * g (ρ + ρ⁻¹))
        (nhdsWithin 1 (Set.Ioi 1)) (𝓝 0) := by
      have hcont : ContinuousAt (fun ρ : ℝ ↦ max 0 (1 - 1 / ρ ^ 2) * g (ρ + ρ⁻¹)) 1 := by
        refine ContinuousAt.mul (ContinuousAt.sup continuousAt_const (continuousAt_const.sub ?_))
          ((by dsimp [g]; fun_prop : Continuous g).continuousAt.comp
            (continuousAt_id.add (continuousAt_inv₀ one_ne_zero)))
        exact continuousAt_const.div (by fun_prop) (by norm_num)
      have hval : max (0 : ℝ) (1 - 1 / (1 : ℝ) ^ 2) * g ((1 : ℝ) + (1 : ℝ)⁻¹) = 0 := by norm_num
      simpa [hval] using tendsto_nhdsWithin_of_tendsto_nhds hcont.tendsto
    have hlim_rhs : Tendsto (fun ρ : ℝ ↦ ∫ x, g x ∂(motzkinMuRho ρ))
        (nhdsWithin 1 (Set.Ioi 1)) (𝓝 (∫ x, g x ∂(motzkinMuRho 1))) := by
      have hsum := hdom.add hatom
      rw [add_zero] at hsum
      have h1_eq : ∫ x, g x ∂(motzkinMuRho 1) = ∫ x, g x * (2 - x)⁻¹ ∂μ := by
        rw [integral_motzkinMuRho zero_lt_one (by dsimp [g]; fun_prop : Continuous g).continuousOn]
        norm_num
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        dsimp [g, μ]
        ring_nf
      rw [h1_eq]
      refine hsum.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ρ hρ
      have hρ_pos : 0 < ρ := by linarith [show 1 < ρ from hρ]
      rw [integral_motzkinMuRho hρ_pos (by dsimp [g]; fun_prop : Continuous g).continuousOn]
      simp only [F, μ, div_eq_mul_inv]
    have heq_on : ∀ᶠ ρ : ℝ in nhdsWithin 1 (Set.Ioi 1),
        ((tridiagOp σ 1)^[L] (fun n ↦ ρ ^ n)) m = ∫ x, g x ∂(motzkinMuRho ρ) := by
      filter_upwards [self_mem_nhdsWithin] with ρ hρ
      have hρ_gt : 1 < ρ := hρ
      exact iterate_tridiagOp_geom_eq_of_ne_one hσ (by linarith) hρ_gt.ne' L m
    exact tendsto_nhds_unique hlim_lhs (hlim_rhs.congr' (heq_on.mono fun _ h ↦ h.symm))
  · exact iterate_tridiagOp_geom_eq_of_ne_one hσ hρ₁ hρ₁_ne L m

end Papers.arxiv_2304_00924

end
