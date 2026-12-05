module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soumik Purkayastha, Peter X. -K. Song,
   "Quantification and cross-fitting inference of asymmetric relations under generative exposure
   mapping models", arXiv:2311.04696 (v7), https://arxiv.org/abs/2311.04696. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2311_04696.CrossFittingInference
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Probability.CDF
import Mathlib.Probability.StrongLaw
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Concrete Non-Uniform Bivariate Witness for Cross-Fitting Inference (Sections 5.2–5.3)

Formalization of concrete non-uniform bivariate distribution on `(0, 1] × (0, 1]` with
cosine-modulated densities `cosDensity (1 / 4)` and `cosDensity (1 / 2)` coupled by an explicit
monotone GEM `Y = g(X)` (and an independent identical-marginal null pair for `C_{X → Y} = 0`),
together with the empirical 1-harmonic Fourier series density estimator `cosFourierEst`, proving
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) that all
hypotheses of Theorem 3 (`thm:app_consistency`), Theorem 4 (`them:op-1`, `L²` rate), Corollary 1
(`thm:asymp_c`, `0 < σ_C²`), and Section 5.3 asymptotic size control (both contracting and
expanding one-sided 95% CI tests) hold jointly.
-/

public section
namespace Papers.arxiv_2311_04696
open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory Topology

/-! ### 1. Cosine-modulated densities, quantile coupling, and 1-harmonic estimators -/
section CosineModel

/-- Cosine-modulated probability density `1 + a cos(2π x)` supported on `(0, 1]`. -/
noncomputable def cosDensity (a x : ℝ) : ℝ :=
  if x ∈ Ioc (0 : ℝ) 1 then 1 + a * Real.cos (2 * Real.pi * x) else 0

/-- Unapplied definitional equality for `cosDensity`. -/
theorem cosDensity_def (a : ℝ) : cosDensity a = fun x ↦
    if x ∈ Ioc (0 : ℝ) 1 then 1 + a * Real.cos (2 * Real.pi * x) else 0 := by rfl

/-- Evaluation formula for `cosDensity`. -/
@[simp, grind =] theorem cosDensity_apply (a x : ℝ) : cosDensity a x =
    if x ∈ Ioc (0 : ℝ) 1 then 1 + a * Real.cos (2 * Real.pi * x) else 0 := by rfl

/-- Cumulative distribution function `x + (a / (2π)) sin(2π x)` of `cosDensity a` on `[0, 1]`. -/
noncomputable def cosCdf (a x : ℝ) : ℝ :=
  x + a / (2 * Real.pi) * Real.sin (2 * Real.pi * x)

/-- Unapplied definitional equality for `cosCdf`. -/
theorem cosCdf_def (a : ℝ) : cosCdf a = fun x ↦
    x + a / (2 * Real.pi) * Real.sin (2 * Real.pi * x) := by rfl

/-- Evaluation formula for `cosCdf`. -/
@[simp, grind =] theorem cosCdf_apply (a x : ℝ) :
    cosCdf a x = x + a / (2 * Real.pi) * Real.sin (2 * Real.pi * x) := by rfl

/-- Quantile inverse of `cosCdf a` on `[0, 1]`, extended monotonically to `ℝ`. -/
noncomputable def cosQuantile (a u : ℝ) : ℝ :=
  if u ≤ 0 then 0 else if 1 ≤ u then 1 else sInf {x ∈ Icc (0 : ℝ) 1 | u ≤ cosCdf a x}

/-- Unapplied definitional equality for `cosQuantile`. -/
theorem cosQuantile_def (a : ℝ) : cosQuantile a = fun u ↦
    if u ≤ 0 then 0 else if 1 ≤ u then 1 else sInf {x ∈ Icc (0 : ℝ) 1 | u ≤ cosCdf a x} := by rfl

/-- Evaluation formula for `cosQuantile`. -/
@[simp, grind =] theorem cosQuantile_apply (a u : ℝ) : cosQuantile a u =
    if u ≤ 0 then 0 else if 1 ≤ u then 1 else sInf {x ∈ Icc (0 : ℝ) 1 | u ≤ cosCdf a x} := by rfl

/-- Empirical 1-harmonic Fourier density estimator `1 + (2/n ∑ cos(2π v_j)) cos(2π x)` on
`(0, 1]`. -/
noncomputable def cosFourierEst (n : ℕ) (v : Fin n → ℝ) (x : ℝ) : ℝ :=
  if x ∈ Ioc (0 : ℝ) 1 then
    1 + ((2 / (n : ℝ)) * ∑ j : Fin n, Real.cos (2 * Real.pi * v j)) * Real.cos (2 * Real.pi * x)
  else 0

/-- Unapplied definitional equality for `cosFourierEst`. -/
theorem cosFourierEst_def (n : ℕ) (v : Fin n → ℝ) : cosFourierEst n v = fun x ↦
    if x ∈ Ioc (0 : ℝ) 1 then 1 + ((2 / (n : ℝ)) * ∑ j : Fin n, Real.cos (2 * Real.pi * v j)) *
      Real.cos (2 * Real.pi * x) else 0 := by rfl

/-- Evaluation formula for `cosFourierEst`. -/
@[simp, grind =] theorem cosFourierEst_apply (n : ℕ) (v : Fin n → ℝ) (x : ℝ) :
    cosFourierEst n v x = if x ∈ Ioc (0 : ℝ) 1 then 1 + ((2 / (n : ℝ)) * ∑ j : Fin n,
      Real.cos (2 * Real.pi * v j)) * Real.cos (2 * Real.pi * x) else 0 := by rfl

private lemma intervalIntegral_cos_two_pi_mul_bounds (s t : ℝ) :
    ∫ x in s..t, Real.cos (2 * Real.pi * x) =
      (Real.sin (2 * Real.pi * t) - Real.sin (2 * Real.pi * s)) / (2 * Real.pi) := by
  rw [intervalIntegral.integral_comp_mul_left Real.cos (mul_ne_zero two_ne_zero Real.pi_ne_zero),
    integral_cos]; ring

private lemma intervalIntegral_cos_two_pi_mul_zero_one :
    ∫ x in (0 : ℝ)..1, Real.cos (2 * Real.pi * x) = 0 := by
  rw [intervalIntegral_cos_two_pi_mul_bounds]; simp

private lemma intervalIntegral_cos_two_pi_mul_sq_zero_one :
    ∫ x in (0 : ℝ)..1, Real.cos (2 * Real.pi * x) ^ 2 = 1 / 2 := by
  rw [intervalIntegral.integral_comp_mul_left (fun u ↦ Real.cos u ^ 2)
      (mul_ne_zero two_ne_zero Real.pi_ne_zero), mul_zero, mul_one, integral_cos_sq,
    Real.sin_two_pi, Real.sin_zero, mul_zero, smul_eq_mul]
  field_simp [Real.pi_ne_zero]; ring

/-- Measurability of `cosDensity a`. -/
theorem measurable_cosDensity (a : ℝ) : Measurable (cosDensity a) :=
  Measurable.ite measurableSet_Ioc (by fun_prop) measurable_const

/-- For `|a| < 1`, `cosDensity a` is a genuine probability density bounded in `[1 - |a|, 1 + |a|]`
on `(0, 1]`. -/
theorem isProbabilityDensity_and_bounded_cosDensity {a : ℝ} (ha : |a| < 1) :
    IsProbabilityDensity (cosDensity a) ∧
      IsBoundedAwayFromZeroAndTopOn (cosDensity a) (Ioc (0 : ℝ) 1) := by
  have h1a : 0 < 1 - |a| := sub_pos.mpr ha
  have h_bd : ∀ x ∈ Ioc (0 : ℝ) 1, 1 - |a| ≤ cosDensity a x ∧ cosDensity a x ≤ 1 + |a| := by
    intro x hx; simp only [cosDensity_apply, hx, ite_true]
    have hmul : |a * Real.cos (2 * Real.pi * x)| ≤ |a| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)
    exact ⟨by linarith [(abs_le.mp hmul).1], by linarith [(abs_le.mp hmul).2]⟩
  have h_nn : ∀ x, 0 ≤ cosDensity a x := fun x ↦ by
    by_cases hx : x ∈ Ioc (0 : ℝ) 1
    · exact h1a.le.trans (h_bd x hx).1
    · simp [hx]
  have h_ind : cosDensity a = (Ioc (0 : ℝ) 1).indicator
      (fun x ↦ 1 + a * Real.cos (2 * Real.pi * x)) :=
    funext fun x ↦ by by_cases hx : x ∈ Ioc (0 : ℝ) 1 <;> simp [hx]
  have h_int : Integrable (cosDensity a) volume :=
    h_ind ▸ (integrable_indicator_iff measurableSet_Ioc).mpr
      ((Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  have h_mass : ∫ x, cosDensity a x = 1 := by
    rw [h_ind, integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_add intervalIntegrable_const ((Continuous.intervalIntegrable
        (by fun_prop) 0 1).const_mul _), intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, intervalIntegral_cos_two_pi_mul_zero_one]
    norm_num
  exact ⟨⟨h_nn, h_int, h_mass⟩, (isBoundedAwayFromZeroAndTopOn_iff (cosDensity a)
    (Ioc (0 : ℝ) 1)).mpr ⟨1 - |a|, 1 + |a|, h1a, by linarith [abs_nonneg a], h_bd⟩⟩

private lemma continuous_cosCdf (a : ℝ) : Continuous (cosCdf a) := by
  rw [cosCdf_def]; fun_prop

private lemma hasDerivAt_cosCdf (a x : ℝ) :
    HasDerivAt (cosCdf a) (1 + a * Real.cos (2 * Real.pi * x)) x := by
  have hsin := ((Real.hasDerivAt_sin (2 * Real.pi * x)).comp x
    ((hasDerivAt_id x).const_mul (2 * Real.pi))).const_mul (a / (2 * Real.pi))
  exact ((hasDerivAt_id x).fun_add hsin).congr_deriv (by field_simp [Real.pi_ne_zero])

private lemma strictMonoOn_cosCdf {a : ℝ} (ha : |a| < 1) :
    StrictMonoOn (cosCdf a) (Icc 0 1) :=
  strictMonoOn_of_deriv_pos (convex_Icc 0 1) (continuous_cosCdf a).continuousOn fun x _ ↦ by
    rw [(hasDerivAt_cosCdf a x).deriv]
    have hle : |a * Real.cos (2 * Real.pi * x)| ≤ |a| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)
    linarith [(abs_le.mp hle).1]

private lemma cosCdf_zero (a : ℝ) : cosCdf a 0 = 0 := by simp
private lemma cosCdf_one (a : ℝ) : cosCdf a 1 = 1 := by simp [cosCdf_apply, Real.sin_two_pi]

private lemma cosCdf_mem_Icc {a x : ℝ} (ha : |a| < 1) (hx : x ∈ Icc (0 : ℝ) 1) :
    cosCdf a x ∈ Icc (0 : ℝ) 1 :=
  ⟨cosCdf_zero a ▸ (strictMonoOn_cosCdf ha).monotoneOn ⟨le_rfl, zero_le_one⟩ hx hx.1,
   cosCdf_one a ▸ (strictMonoOn_cosCdf ha).monotoneOn hx ⟨zero_le_one, le_rfl⟩ hx.2⟩

private lemma cosQuantile_mem_Icc {a : ℝ} (u : ℝ) : cosQuantile a u ∈ Icc (0 : ℝ) 1 := by
  by_cases hu0 : u ≤ 0
  · simp [hu0, zero_le_one]
  · by_cases hu1 : 1 ≤ u
    · simp [hu0, hu1, zero_le_one]
    · simp only [cosQuantile_apply, hu0, hu1, ite_false]
      let S : Set ℝ := {x ∈ Icc (0 : ℝ) 1 | u ≤ cosCdf a x}
      have hS_ne : S.Nonempty :=
        ⟨1, ⟨zero_le_one, le_rfl⟩, (cosCdf_one a).symm ▸ (not_le.mp hu1).le⟩
      exact (isClosed_Icc.inter (isClosed_le continuous_const (continuous_cosCdf a))
        |>.csInf_mem hS_ne ⟨0, fun _ hx ↦ hx.1.1⟩).1

private lemma cosQuantile_le_iff {a : ℝ} (ha : |a| < 1) {u t : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) : cosQuantile a u ≤ t ↔ u ≤ cosCdf a t := by
  have h_not_le : ¬ u ≤ 0 := hu.1.not_ge
  have h_not_ge : ¬ 1 ≤ u := hu.2.not_ge
  simp only [cosQuantile_apply, h_not_le, h_not_ge, ite_false]
  let S : Set ℝ := {x ∈ Icc (0 : ℝ) 1 | u ≤ cosCdf a x}
  have hS_ne : S.Nonempty := ⟨1, ⟨zero_le_one, le_rfl⟩, (cosCdf_one a).symm ▸ hu.2.le⟩
  have hS_cl : IsClosed S :=
    isClosed_Icc.inter (isClosed_le continuous_const (continuous_cosCdf a))
  have hS_bd : BddBelow S := ⟨0, fun _ hx ↦ hx.1.1⟩
  refine ⟨fun h ↦ ?_, fun h ↦ csInf_le hS_bd ⟨ht, h⟩⟩
  have hmem := hS_cl.csInf_mem hS_ne hS_bd
  exact hmem.2.trans ((strictMonoOn_cosCdf ha).monotoneOn hmem.1 ht h)

private lemma cosQuantile_ge_of_cdf_le {a : ℝ} (ha : |a| < 1) {u t : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) (hle : cosCdf a t ≤ u) : t ≤ cosQuantile a u := by
  have hmem := cosQuantile_mem_Icc (a := a) u
  have h_cdf : cosCdf a t ≤ cosCdf a (cosQuantile a u) :=
    hle.trans ((cosQuantile_le_iff ha hu hmem).mp le_rfl)
  by_contra! hlt
  linarith [(strictMonoOn_cosCdf ha) hmem ht hlt]

private lemma cosQuantile_pos_of_mem_Ioo {a : ℝ} (ha : |a| < 1) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    0 < cosQuantile a u := by
  by_contra! hle
  have h0 := (cosQuantile_le_iff ha hu ⟨le_rfl, zero_le_one⟩).mp hle
  rw [cosCdf_zero] at h0; linarith [hu.1]

private lemma cosQuantile_mem_Ioc_of_mem_Ioo {a : ℝ} (ha : |a| < 1) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) : cosQuantile a u ∈ Ioc (0 : ℝ) 1 :=
  ⟨cosQuantile_pos_of_mem_Ioo ha hu, (cosQuantile_mem_Icc u).2⟩

private lemma cosCdf_cosQuantile_eq {a : ℝ} (ha : |a| < 1) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    cosCdf a (cosQuantile a u) = u := by
  obtain ⟨x, hx, hxu⟩ := intermediate_value_Icc zero_le_one
    (continuous_cosCdf a).continuousOn
    ⟨(cosCdf_zero a).symm ▸ hu.1.le, (cosCdf_one a).symm ▸ hu.2.le⟩
  have hle : cosQuantile a u ≤ x := (cosQuantile_le_iff ha hu hx).mpr hxu.ge
  have hge : x ≤ cosQuantile a u := cosQuantile_ge_of_cdf_le ha hu hx hxu.le
  rw [le_antisymm hle hge, hxu]

/-- Monotonicity of `cosQuantile a` when `|a| < 1`. -/
theorem monotone_cosQuantile {a : ℝ} (ha : |a| < 1) : Monotone (cosQuantile a) := by
  intro u v huv
  by_cases hu0 : u ≤ 0
  · simp only [cosQuantile_apply, hu0, ite_true]; exact (cosQuantile_mem_Icc v).1
  · by_cases hv1 : 1 ≤ v
    · simp only [cosQuantile_apply, show ¬ v ≤ 0 from (lt_of_lt_of_le zero_lt_one hv1).not_ge,
        hv1, ite_false, ite_true]; exact (cosQuantile_mem_Icc u).2
    · have huI : u ∈ Ioo (0 : ℝ) 1 :=
        ⟨lt_of_not_ge hu0, lt_of_le_of_lt huv (lt_of_not_ge hv1)⟩
      have hvI : v ∈ Ioo (0 : ℝ) 1 := ⟨huI.1.trans_le huv, lt_of_not_ge hv1⟩
      have hmem_v : cosQuantile a v ∈ Icc (0 : ℝ) 1 := cosQuantile_mem_Icc v
      exact (cosQuantile_le_iff ha huI hmem_v).mpr
        (huv.trans ((cosQuantile_le_iff ha hvI hmem_v).mp le_rfl))

private lemma ae_mem_Ioo_uniformZeroOne :
    ∀ᵐ u ∂(TauCeti.Probability.uniformMeasure 0 1), u ∈ Ioo (0 : ℝ) 1 := by
  filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure,
    compl_mem_ae_iff.mpr (by rw [TauCeti.Probability.uniformMeasure_eq_withDensity]; simp :
      TauCeti.Probability.uniformMeasure 0 1 ({1} : Set ℝ) = 0)] with u hu h1
  exact ⟨hu.1, lt_of_le_of_ne hu.2 h1⟩

/-- Pushing forward `uniformMeasure 0 1` by `cosQuantile a` yields the density `cosDensity a`. -/
theorem map_uniformMeasure_cosQuantile {a : ℝ} (ha : |a| < 1) :
    (TauCeti.Probability.uniformMeasure 0 1).map (cosQuantile a) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (cosDensity a x)) := by
  have hpdf := (isProbabilityDensity_and_bounded_cosDensity ha).1
  have _ := hpdf.isProbabilityMeasure_withDensity
  have h_qm : Measurable (cosQuantile a) := (monotone_cosQuantile ha).measurable
  have _ : IsProbabilityMeasure ((TauCeti.Probability.uniformMeasure 0 1).map (cosQuantile a)) :=
    ⟨by rw [Measure.map_apply h_qm MeasurableSet.univ]; simp⟩
  let μ_U := TauCeti.Probability.uniformMeasure 0 1
  let μ_D := volume.withDensity (fun x ↦ ENNReal.ofReal (cosDensity a x))
  refine Measure.eq_of_cdf _ _ (StieltjesFunction.ext fun t ↦ ?_)
  rw [cdf_eq_real, cdf_eq_real, Measure.real, Measure.real,
    Measure.map_apply h_qm measurableSet_Iic]
  rcases lt_or_ge t 0 with ht0 | ht0
  · have h_empty : (cosQuantile a) ⁻¹' Iic t = ∅ := eq_empty_of_forall_notMem fun u hu ↦ by
      linarith [(cosQuantile_mem_Icc (a := a) u).1, mem_Iic.mp (mem_preimage.mp hu)]
    have hD0 : ∫⁻ x in Iic t, ENNReal.ofReal (cosDensity a x) = 0 := by
      rw [lintegral_eq_zero_iff ((measurable_cosDensity a).ennreal_ofReal)]
      filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
      simp [show ¬ x ∈ Ioc (0 : ℝ) 1 from fun h ↦ by linarith [h.1, mem_Iic.mp hx]]
    rw [show (volume.withDensity fun x ↦ ENNReal.ofReal (cosDensity a x)) (Iic t) = 0 from by
        rw [withDensity_apply _ measurableSet_Iic, hD0],
      ENNReal.toReal_zero, h_empty, measure_empty, ENNReal.toReal_zero]
  · rcases le_or_gt 1 t with ht1 | ht1
    · have h_univ : (cosQuantile a) ⁻¹' Iic t = univ := eq_univ_of_forall fun u ↦
        (cosQuantile_mem_Icc u).2.trans ht1
      have hDc : μ_D (Iic t)ᶜ = 0 := by
        rw [withDensity_apply _ measurableSet_Iic.compl,
          lintegral_eq_zero_iff ((measurable_cosDensity a).ennreal_ofReal)]
        filter_upwards [ae_restrict_mem measurableSet_Iic.compl] with x hx
        simp [show ¬ x ∈ Ioc (0 : ℝ) 1 from fun h ↦ hx (h.2.trans ht1)]
      have hsum := measure_add_measure_compl (μ := μ_D) (measurableSet_Iic (a := t))
      rw [hDc, add_zero, measure_univ] at hsum
      rw [show (volume.withDensity fun x ↦ ENNReal.ofReal (cosDensity a x)) (Iic t) = 1 from hsum,
        ENNReal.toReal_one, h_univ, measure_univ, ENNReal.toReal_one]
    · have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht0, ht1.le⟩
      have h_ae : (cosQuantile a ⁻¹' Iic t : Set ℝ) =ᵐ[μ_U] Ioc (0 : ℝ) (cosCdf a t) := by
        filter_upwards [ae_mem_Ioo_uniformZeroOne] with u hu
        simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_Ioc]
        exact (cosQuantile_le_iff ha hu htI).trans ⟨fun h ↦ ⟨hu.1, h⟩, fun h ↦ h.2⟩
      have hcI := cosCdf_mem_Icc ha htI
      have hU_val : μ_U (cosQuantile a ⁻¹' Iic t) = ENNReal.ofReal (cosCdf a t) := by
        rw [measure_congr h_ae, TauCeti.Probability.uniformMeasure_apply,
          inter_eq_self_of_subset_left (Ioc_subset_Ioc_right hcI.2), sub_zero, ENNReal.ofReal_one,
          inv_one, one_mul, volume_Ioc, sub_zero]
      have hD_val : μ_D (Iic t) = ENNReal.ofReal (cosCdf a t) := by
        rw [withDensity_apply _ measurableSet_Iic,
          ← ofReal_integral_eq_lintegral_ofReal hpdf.integrable.integrableOn
            (ae_of_all _ fun _ ↦ hpdf.nonneg _)]
        congr 1
        rw [← integral_indicator measurableSet_Iic,
          show (Iic t).indicator (cosDensity a) = (Ioc (0 : ℝ) t).indicator
            (fun x ↦ 1 + a * Real.cos (2 * Real.pi * x)) from funext fun x ↦ by
            by_cases hx1 : x ∈ Iic t <;> by_cases hx2 : x ∈ Ioc (0 : ℝ) 1
            · simp [hx1, hx2, show x ∈ Ioc (0 : ℝ) t from ⟨hx2.1, hx1⟩]
            · simp [hx1, hx2, show ¬ x ∈ Ioc (0 : ℝ) t from fun h ↦ hx2 ⟨h.1, h.2.trans ht1.le⟩]
            · simp [hx1, show ¬ x ∈ Ioc (0 : ℝ) t from fun h ↦ hx1 h.2]
            · simp [hx1, show ¬ x ∈ Ioc (0 : ℝ) t from fun h ↦ hx1 h.2],
          integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le ht0,
          intervalIntegral.integral_add intervalIntegrable_const ((Continuous.intervalIntegrable
            (by fun_prop) 0 t).const_mul _), intervalIntegral.integral_const,
          intervalIntegral.integral_const_mul, intervalIntegral_cos_two_pi_mul_bounds, mul_zero,
          Real.sin_zero, sub_zero, smul_eq_mul, mul_one, cosCdf_apply]
        field_simp [Real.pi_ne_zero]; ring
      rw [hU_val, hD_val]

end CosineModel

/-! ### 2. Estimator rate properties and strict positivity of `Var[-log(f_X(X)) + log(f_Y(Y))]` -/
section RateAndVariance

private lemma measurable_uncurry_cosFourierEst (n : ℕ) :
    Measurable (Function.uncurry (cosFourierEst n)) := by
  refine Measurable.ite (measurableSet_Ioc.preimage measurable_snd) ?_ measurable_const
  refine measurable_const.add ((measurable_const.mul (Finset.measurable_sum Finset.univ
    fun j _ ↦ Real.measurable_cos.comp (measurable_const.mul ((measurable_pi_apply j).comp
      measurable_fst)))).mul (Real.measurable_cos.comp (measurable_const.mul measurable_snd)))

private lemma setIntegral_cosFourierEst (n : ℕ) (v : Fin n → ℝ) :
    ∫ x in Ioc (0 : ℝ) 1, cosFourierEst n v x = 1 := by
  let c := (2 / (n : ℝ)) * ∑ j : Fin n, Real.cos (2 * Real.pi * v j)
  rw [setIntegral_congr_fun measurableSet_Ioc (g := fun x ↦ 1 + c * Real.cos (2 * Real.pi * x))
      fun x hx ↦ by simp [cosFourierEst_apply, hx, c],
    ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_add
      intervalIntegrable_const ((Continuous.intervalIntegrable (by fun_prop) 0 1).const_mul _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral_cos_two_pi_mul_zero_one]
  norm_num

private lemma integral_sq_cosFourierEst_sub_cosDensity (a : ℝ) (n : ℕ) (v : Fin n → ℝ) :
    ∫ x in Ioc (0 : ℝ) 1, (cosFourierEst n v x - cosDensity a x) ^ 2 =
      (1 / 2 : ℝ) * (((2 / (n : ℝ)) * ∑ j : Fin n, Real.cos (2 * Real.pi * v j)) - a) ^ 2 := by
  let c := (2 / (n : ℝ)) * ∑ j : Fin n, Real.cos (2 * Real.pi * v j)
  rw [setIntegral_congr_fun measurableSet_Ioc (g := fun x ↦ (c - a) ^ 2 * Real.cos
      (2 * Real.pi * x) ^ 2) (fun x hx ↦ by
        simp only [cosFourierEst_apply, cosDensity_apply, hx, ite_true, c]; ring),
    ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_const_mul, intervalIntegral_cos_two_pi_mul_sq_zero_one]
  ring

private lemma integral_two_cos_cosDensity {a : ℝ} (_ha : |a| < 1) :
    ∫ x, (2 * Real.cos (2 * Real.pi * x)) * cosDensity a x = a := by
  have h_ind : (fun x : ℝ ↦ (2 * Real.cos (2 * Real.pi * x)) * cosDensity a x) =
      (Ioc (0 : ℝ) 1).indicator (fun x ↦ 2 * Real.cos (2 * Real.pi * x) +
        2 * a * Real.cos (2 * Real.pi * x) ^ 2) := funext fun x ↦ by
    by_cases hx : x ∈ Ioc (0 : ℝ) 1 <;> simp [cosDensity_apply, hx]; ring
  rw [h_ind, integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_add ((Continuous.intervalIntegrable (by fun_prop) 0 1).const_mul _)
      ((Continuous.intervalIntegrable (by fun_prop) 0 1).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral_cos_two_pi_mul_zero_one, intervalIntegral_cos_two_pi_mul_sq_zero_one]
  ring

private lemma cosFourierEst_rates_of_iid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {V : ℕ → Ω → ℝ} (hV : ∀ k, Measurable (V k))
    (hindep : iIndepFun V P) (hident : ∀ k, IdentDistrib (V k) (V 0) P P) {a : ℝ} (ha : |a| < 1)
    (hmap : P.map (V 0) = volume.withDensity fun x ↦ ENNReal.ofReal (cosDensity a x)) :
    (∀ᵐ ω ∂P, ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ Ioc (0 : ℝ) 1,
      |cosFourierEst n (fun j : Fin n ↦ V j.1 ω) x - cosDensity a x| ≤ ε) ∧
    (∀ᵐ ω ∂P, ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ Ioc (0 : ℝ) 1,
      |cosFourierEst n (fun j : Fin n ↦ V (n + j.1) ω) x - cosDensity a x| ≤ ε) ∧
    (∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real {ω | ∃ x ∈ Ioc (0 : ℝ) 1,
      ε ≤ |cosFourierEst n (fun j : Fin n ↦ V j.1 ω) x - cosDensity a x|}) atTop (𝓝 0)) ∧
    (∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real {ω | ∃ x ∈ Ioc (0 : ℝ) 1,
      ε ≤ |cosFourierEst n (fun j : Fin n ↦ V (n + j.1) ω) x - cosDensity a x|}) atTop (𝓝 0)) ∧
    (∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤ √(n : ℝ) * ∫ x in Ioc (0 : ℝ) 1,
      (cosFourierEst n (fun j : Fin n ↦ V j.1 ω) x - cosDensity a x) ^ 2}) atTop (𝓝 0)) ∧
    (∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤ √(n : ℝ) * ∫ x in Ioc (0 : ℝ) 1,
      (cosFourierEst n (fun j : Fin n ↦ V (n + j.1) ω) x - cosDensity a x) ^ 2}) atTop (𝓝 0)) := by
  have hpdf := (isProbabilityDensity_and_bounded_cosDensity ha).1
  let φ : ℝ → ℝ := fun x ↦ 2 * Real.cos (2 * Real.pi * x)
  have hφ_m : Measurable φ := by dsimp [φ]; fun_prop
  let W : ℕ → Ω → ℝ := fun k ω ↦ φ (V k ω)
  have hW_Lp : ∀ k, MemLp (W k) 2 P := fun k ↦
    MemLp.of_bound (hφ_m.comp (hV k)).aestronglyMeasurable 2 (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, show W k ω = 2 * Real.cos (2 * Real.pi * V k ω) from rfl, abs_mul,
        abs_of_pos two_pos]
      exact mul_le_of_le_one_right two_pos.le (abs_cos_le_one _))
  have hW_mean : ∀ k, P[W k] = a := fun k ↦ by
    change ∫ ω, φ (V k ω) ∂P = a
    have h_eq : (fun x : ℝ ↦ (ENNReal.ofReal (cosDensity a x)).toReal • φ x) =
        fun x ↦ (2 * Real.cos (2 * Real.pi * x)) * cosDensity a x := funext fun x ↦ by
      rw [ENNReal.toReal_ofReal (hpdf.nonneg x), smul_eq_mul, mul_comm]
    rw [← integral_map (hV k).aemeasurable hφ_m.aestronglyMeasurable, (hident k).map_eq, hmap,
      integral_withDensity_eq_integral_toReal_smul (measurable_cosDensity a).ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
      h_eq, integral_two_cos_cosDensity ha]
  have hW_indep : iIndepFun W P := hindep.comp (fun _ ↦ φ) (fun _ ↦ hφ_m)
  have hW_ident : ∀ k, IdentDistrib (W k) (W 0) P P := fun k ↦ (hident k).comp hφ_m
  have hslln := ProbabilityTheory.strong_law_ae_real W ((hW_Lp 0).integrable one_le_two)
    (fun i j hij ↦ hW_indep.indepFun hij) hW_ident
  rw [hW_mean 0] at hslln
  have h_coeff (n : ℕ) (v : Fin n → ℝ) (x : ℝ) (hx : x ∈ Ioc (0 : ℝ) 1) :
      |cosFourierEst n v x - cosDensity a x| ≤
        |(n : ℝ)⁻¹ * (∑ j : Fin n, φ (v j)) - a| := by
    simp only [cosFourierEst_apply, cosDensity_apply, hx, ite_true]
    rw [show 1 + (2 / (n : ℝ) * ∑ j : Fin n, Real.cos (2 * Real.pi * v j)) *
        Real.cos (2 * Real.pi * x) - (1 + a * Real.cos (2 * Real.pi * x)) =
      ((n : ℝ)⁻¹ * (∑ j : Fin n, φ (v j)) - a) * Real.cos (2 * Real.pi * x) by
        simp only [φ, ← Finset.mul_sum]; ring, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)
  have h_ae1 : ∀ᵐ ω ∂P, ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ Ioc (0 : ℝ) 1,
      |cosFourierEst n (fun j : Fin n ↦ V j.1 ω) x - cosDensity a x| ≤ ε := by
    filter_upwards [hslln] with ω hω ε hε
    filter_upwards [(Metric.tendsto_nhds.mp hω) ε hε] with n hn x hx
    refine (h_coeff n _ x hx).trans ?_
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ φ (V j ω)) n, ← div_eq_inv_mul]
    exact (Real.dist_eq _ _ ▸ hn).le
  have h_ae2 : ∀ᵐ ω ∂P, ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ Ioc (0 : ℝ) 1,
      |cosFourierEst n (fun j : Fin n ↦ V (n + j.1) ω) x - cosDensity a x| ≤ ε := by
    filter_upwards [hslln] with ω hω ε hε
    have h2 : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range (2 * n), W k ω) / ((2 * n : ℕ) : ℝ))
        atTop (𝓝 a) := hω.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun _ hk ↦ by omega⟩)
    have hlim : Tendsto (fun n : ℕ ↦ 2 * ((∑ k ∈ Finset.range (2 * n), W k ω) /
        ((2 * n : ℕ) : ℝ)) - (∑ k ∈ Finset.range n, W k ω) / (n : ℝ)) atTop (𝓝 a) := by
      simpa [two_mul] using (h2.const_mul 2).sub hω
    filter_upwards [(Metric.tendsto_nhds.mp hlim) ε hε, eventually_ge_atTop (1 : ℕ)]
      with n hn hn1 x hx
    refine (h_coeff n _ x hx).trans ?_
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have heq : (n : ℝ)⁻¹ * (∑ j : Fin n, φ (V (n + j.1) ω)) =
        2 * ((∑ k ∈ Finset.range (2 * n), W k ω) / ((2 * n : ℕ) : ℝ)) -
          (∑ k ∈ Finset.range n, W k ω) / (n : ℝ) := by
      rw [Fin.sum_univ_eq_sum_range (fun j ↦ φ (V (n + j) ω)) n, show 2 * n = n + n by omega,
        Finset.sum_range_add]
      push_cast; field_simp [hn_ne]; ring
    rw [heq]; exact (Real.dist_eq _ _ ▸ hn).le
  have h_var_shift (s n : ℕ) :
      Var[fun ω ↦ (n : ℝ)⁻¹ * ∑ j : Fin n, W (s + j.1) ω; P] = (n : ℝ)⁻¹ * Var[W 0; P] := by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp only [Nat.cast_zero, inv_zero, zero_mul]
      rw [variance_eq_integral aemeasurable_const]; simp
    · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
      have hsum : Var[fun ω ↦ ∑ j : Fin n, W (s + j.1) ω; P] = (n : ℝ) * Var[W 0; P] := by
        rw [variance_fun_sum' fun j _ ↦ hW_Lp (s + j.1), Finset.sum_congr rfl fun j hj ↦ by
          rw [Finset.sum_eq_single j (fun l _ hne ↦ (hW_indep.indepFun
            (by omega : s + j.1 ≠ s + l.1)).covariance_eq_zero (hW_Lp _) (hW_Lp _)) (absurd hj),
            covariance_self (hW_Lp _).aemeasurable, (hW_ident _).variance_eq]]
        simp
      rw [show (fun ω ↦ (n : ℝ)⁻¹ * ∑ j : Fin n, W (s + j.1) ω) =
          (n : ℝ)⁻¹ • fun ω ↦ ∑ j : Fin n, W (s + j.1) ω from rfl, variance_smul, hsum]
      field_simp [hn_ne]
  have h_sup_of (s : ℕ → ℕ) : ∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real {ω | ∃ x ∈ Ioc (0 : ℝ) 1,
      ε ≤ |cosFourierEst n (fun j : Fin n ↦ V (s n + j.1) ω) x - cosDensity a x|}) atTop (𝓝 0) := by
    intro ε hε
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg)
      (eventually_atTop.mpr ⟨1, fun n hn1 ↦ ?_⟩)
      (by simpa only [zero_mul] using
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const (Var[W 0; P] / ε ^ 2))
    let D (ω : Ω) := (n : ℝ)⁻¹ * ∑ j : Fin n, W (s n + j.1) ω
    have hD_Lp : MemLp D 2 P :=
      (memLp_finsetSum Finset.univ (f := fun j : Fin n ↦ W (s n + j.1)) fun j _ ↦
        hW_Lp (s n + j.1)).const_mul (n : ℝ)⁻¹
    have hD_mean : P[D] = a := by
      dsimp only [D]; rw [integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦
        (hW_Lp _).integrable one_le_two, Finset.sum_congr rfl fun j _ ↦ hW_mean (s n + j.1),
        Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_mul]
    have h_cheb := ProbabilityTheory.meas_ge_le_variance_div_sq hD_Lp hε
    rw [show ∫ x, D x ∂P = a from hD_mean] at h_cheb
    have h_cheb_r : P.real {ω | ε ≤ |D ω - a|} ≤ (n : ℝ)⁻¹ * (Var[W 0; P] / ε ^ 2) := by
      rw [measureReal_def]
      refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top h_cheb).trans ?_
      rw [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _)),
        h_var_shift (s n) n]
      exact le_of_eq (by ring)
    refine (measureReal_mono (s₂ := {ω | ε ≤ |D ω - a|}) ?_).trans h_cheb_r
    rintro ω ⟨x, hx, hle⟩; exact hle.trans (h_coeff n _ x hx)
  have h_L2_of (s : ℕ → ℕ) : ∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤ √(n : ℝ) *
      ∫ x in Ioc (0 : ℝ) 1, (cosFourierEst n (fun j : Fin n ↦ V (s n + j.1) ω) x -
        cosDensity a x) ^ 2}) atTop (𝓝 0) := by
    intro ε hε
    have hlim : Tendsto (fun n : ℕ ↦ Var[W 0; P] / (2 * ε * √(n : ℝ))) atTop (𝓝 0) := by
      rw [show (fun n : ℕ ↦ Var[W 0; P] / (2 * ε * √(n : ℝ))) =
          fun n : ℕ ↦ (Var[W 0; P] / (2 * ε)) * (√(n : ℝ))⁻¹ from funext fun _ ↦ by
            simp only [div_eq_mul_inv, mul_inv]; ring]
      simpa using (tendsto_inv_atTop_zero.comp
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).const_mul _
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg)
      (eventually_atTop.mpr ⟨1, fun n hn1 ↦ ?_⟩) hlim
    have hn_p : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    let D (ω : Ω) := (n : ℝ)⁻¹ * ∑ j : Fin n, W (s n + j.1) ω - a
    have hD_Lp : MemLp D 2 P :=
      ((memLp_finsetSum Finset.univ (f := fun j : Fin n ↦ W (s n + j.1)) fun j _ ↦
        hW_Lp (s n + j.1)).const_mul (n : ℝ)⁻¹).sub (memLp_const a)
    have hD_mean : P[(fun ω ↦ (n : ℝ)⁻¹ * ∑ j : Fin n, W (s n + j.1) ω)] = a := by
      rw [integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦
        (hW_Lp _).integrable one_le_two, Finset.sum_congr rfl fun j _ ↦ hW_mean (s n + j.1),
        Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hn_p.ne',
        one_mul]
    have h_int_sq : ∫ ω, D ω ^ 2 ∂P = (n : ℝ)⁻¹ * Var[W 0; P] := by
      have hvar := variance_eq_integral (μ := P) (X := fun ω ↦ (n : ℝ)⁻¹ * ∑ j : Fin n,
        W (s n + j.1) ω) (((Finset.measurable_sum Finset.univ fun j _ ↦ hφ_m.comp (hV _)).const_mul
          _).aemeasurable)
      rw [hD_mean, h_var_shift (s n) n] at hvar
      exact hvar.symm
    let Q (ω : Ω) := (√(n : ℝ) / 2) * D ω ^ 2
    have hQ_int : Integrable Q P := (hD_Lp.integrable_mul hD_Lp).congr (ae_of_all _ fun ω ↦ by
      simp [sq]) |>.const_mul _
    have h_markov := mul_meas_ge_le_integral_of_nonneg (ae_of_all P fun _ ↦
      mul_nonneg (by positivity) (sq_nonneg _)) hQ_int ε
    have h_eq : ∫ ω, Q ω ∂P = Var[W 0; P] / (2 * √(n : ℝ)) := by
      rw [show (fun ω ↦ Q ω) = fun ω ↦ (√(n : ℝ) / 2) * D ω ^ 2 from rfl, integral_const_mul,
        h_int_sq, show (√(n : ℝ) / 2) * ((n : ℝ)⁻¹ * Var[W 0; P]) =
          (√(n : ℝ) / (2 * (√(n : ℝ) * √(n : ℝ)))) * Var[W 0; P] by
          rw [Real.mul_self_sqrt hn_p.le]; ring]
      field_simp [(Real.sqrt_pos.mpr hn_p).ne']
    have h_set_eq : {ω | ε ≤ √(n : ℝ) * ∫ x in Ioc (0 : ℝ) 1,
        (cosFourierEst n (fun j : Fin n ↦ V (s n + j.1) ω) x - cosDensity a x) ^ 2} =
        {ω | ε ≤ Q ω} := by
      ext ω; simp only [Set.mem_ofPred_eq, integral_sq_cosFourierEst_sub_cosDensity, Q, D, W, φ]
      have h_id : (2 / (n : ℝ)) * ∑ j : Fin n, Real.cos (2 * Real.pi * V (s n + j.1) ω) =
          (n : ℝ)⁻¹ * ∑ j : Fin n, (2 * Real.cos (2 * Real.pi * V (s n + j.1) ω)) := by
        rw [← Finset.mul_sum]; ring
      rw [h_id]; ring_nf
    dsimp only [Q] at h_set_eq
    rw [← h_set_eq, ← le_div_iff₀' hε] at h_markov
    exact h_markov.trans_eq (by rw [h_eq, div_div]; ring)
  exact ⟨h_ae1, h_ae2, fun ε hε ↦ by simpa using h_sup_of (fun _ ↦ 0) ε hε, h_sup_of id,
    fun ε hε ↦ by simpa using h_L2_of (fun _ ↦ 0) ε hε, h_L2_of id⟩

private lemma pos_variance_of_two_sets {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : MemLp Z 2 P) {A B : Set Ω}
    (hA_m : MeasurableSet A) (hB_m : MeasurableSet B) (hA_p : 0 < P.real A) (hB_p : 0 < P.real B)
    {c₁ c₂ : ℝ} (hc : c₁ < c₂) (hA_le : ∀ ω ∈ A, Z ω ≤ c₁) (hB_ge : ∀ ω ∈ B, c₂ ≤ Z ω) :
    0 < Var[Z; P] := by
  let m := P[Z]
  let δ := ((c₂ - c₁) / 2) ^ 2
  have hδ : 0 < δ := sq_pos_of_pos (div_pos (sub_pos.mpr hc) two_pos)
  have hZ_sub : MemLp (fun ω ↦ Z ω - m) 2 P := hZ.sub (memLp_const m)
  have h_sq_int : Integrable (fun ω ↦ (Z ω - m) ^ 2) P :=
    (hZ_sub.integrable_mul hZ_sub).congr (ae_of_all _ fun ω ↦ by simp [sq])
  have h_var : Var[Z; P] = ∫ ω, (Z ω - m) ^ 2 ∂P :=
    variance_eq_integral hZ.aemeasurable
  rw [h_var]
  by_cases hm : m ≤ (c₁ + c₂) / 2
  · have h_on : ∀ ω ∈ B, δ ≤ (Z ω - m) ^ 2 := fun ω hω ↦ by
      have h1 : (c₂ - c₁) / 2 ≤ Z ω - m := by linarith [hB_ge ω hω]
      exact pow_le_pow_left₀ (by linarith [sub_pos.mpr hc]) h1 2
    have h_low : P.real B * δ ≤ ∫ ω in B, (Z ω - m) ^ 2 ∂P := by
      rw [← smul_eq_mul, ← setIntegral_const]
      exact setIntegral_mono_on (integrableOn_const (hs := measure_ne_top P B))
        h_sq_int.integrableOn hB_m h_on
    exact (mul_pos hB_p hδ).trans_le (h_low.trans (setIntegral_le_integral h_sq_int
      (ae_of_all _ fun _ ↦ sq_nonneg _)))
  · have h_on : ∀ ω ∈ A, δ ≤ (Z ω - m) ^ 2 := fun ω hω ↦ by
      have h1 : (c₂ - c₁) / 2 ≤ m - Z ω := by linarith [hA_le ω hω, not_le.mp hm]
      rw [← neg_sub m (Z ω), neg_sq]
      exact pow_le_pow_left₀ (by linarith [sub_pos.mpr hc]) h1 2
    have h_low : P.real A * δ ≤ ∫ ω in A, (Z ω - m) ^ 2 ∂P := by
      rw [← smul_eq_mul, ← setIntegral_const]
      exact setIntegral_mono_on (integrableOn_const (hs := measure_ne_top P A))
        h_sq_int.integrableOn hA_m h_on
    exact (mul_pos hA_p hδ).trans_le (h_low.trans (setIntegral_le_integral h_sq_int
      (ae_of_all _ fun _ ↦ sq_nonneg _)))

private lemma three_div_four_lt_cos_pi_div_six :
    (3 / 4 : ℝ) < Real.cos (Real.pi / 6) := by
  rw [Real.cos_pi_div_six]
  have hsq : ((3 / 2 : ℝ)) ^ 2 < 3 := by norm_num
  have hlt : (3 / 2 : ℝ) < Real.sqrt 3 := (Real.lt_sqrt_of_sq_lt hsq)
  linarith

private lemma cos_two_pi_ge_of_Icc_zero_twelfth {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 12) :
    (3 / 4 : ℝ) ≤ Real.cos (2 * Real.pi * x) := by
  have h_le : 2 * Real.pi * x ≤ Real.pi / 6 := by nlinarith [Real.pi_pos]
  have hcos : Real.cos (Real.pi / 6) ≤ Real.cos (2 * Real.pi * x) :=
    Real.strictAntiOn_cos.antitoneOn ⟨by positivity, by nlinarith [Real.pi_pos]⟩
      ⟨by positivity, by nlinarith [Real.pi_pos]⟩ h_le
  exact three_div_four_lt_cos_pi_div_six.le.trans hcos

private lemma cos_two_pi_le_of_Icc_five_seven_twelfth {x : ℝ} (hx0 : 5 / 12 ≤ x)
    (hx1 : x ≤ 7 / 12) : Real.cos (2 * Real.pi * x) ≤ -(3 / 4 : ℝ) := by
  have h_abs : |2 * Real.pi * x - Real.pi| ≤ Real.pi / 6 := abs_le.mpr
    ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have hcos_abs : Real.cos (Real.pi / 6) ≤ Real.cos (2 * Real.pi * x - Real.pi) := by
    rw [← Real.cos_abs (2 * Real.pi * x - Real.pi)]
    exact Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg _, h_abs.trans (by nlinarith [Real.pi_pos])⟩
      ⟨by positivity, by nlinarith [Real.pi_pos]⟩ h_abs
  have hneg : Real.cos (2 * Real.pi * x - Real.pi) = -Real.cos (2 * Real.pi * x) := by
    rw [Real.cos_sub_pi]
  linarith [three_div_four_lt_cos_pi_div_six]

private lemma cosCdf_one_twelfth_gt {a : ℝ} (ha : 0 < a) : 1 / 12 < cosCdf a (1 / 12) := by
  rw [cosCdf_apply, show 2 * Real.pi * (1 / 12 : ℝ) = Real.pi / 6 by ring, Real.sin_pi_div_six]
  have hpos : 0 < a / (2 * Real.pi) * (1 / 2) := by positivity
  linarith

private lemma cosCdf_five_twelfth_le {a : ℝ} (_ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 2) :
    cosCdf a (5 / 12) ≤ 11 / 24 := by
  rw [cosCdf_apply, show 2 * Real.pi * (5 / 12 : ℝ) = Real.pi - Real.pi / 6 by ring,
    Real.sin_pi_sub, Real.sin_pi_div_six]
  have h3 := Real.pi_gt_three
  have h_mul : a / (2 * Real.pi) * (1 / 2) ≤ (1 / 2 : ℝ) / (2 * 3) * (1 / 2) := by
    gcongr
  linarith

private lemma cosCdf_seven_twelfth_ge {a : ℝ} (_ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 2) :
    (13 / 24 : ℝ) ≤ cosCdf a (7 / 12) := by
  rw [cosCdf_apply, show 2 * Real.pi * (7 / 12 : ℝ) = Real.pi / 6 + Real.pi by ring,
    Real.sin_add_pi, Real.sin_pi_div_six]
  have h3 := Real.pi_gt_three
  have h_mul : a / (2 * Real.pi) * (1 / 2) ≤ (1 / 2 : ℝ) / (2 * 3) * (1 / 2) := by
    gcongr
  linarith

end RateAndVariance

/-! ### 3. Joint non-uniform bivariate witnesses for Theorems 3–4, Corollary 1, and CI tests -/
section ConcreteWitnesses

/-- Concrete non-uniform bivariate GEM witness: for `f_X = cosDensity (1 / 4)` and
`f_Y = cosDensity (1 / 2)` coupled by `Y = g(X)` (`g = cosQuantile (1 / 2) ∘ cosCdf (1 / 4)`)
with 1-harmonic empirical Fourier estimators `cosFourierEst`, all hypotheses of strong
consistency, `L²`-rate negligibility, and asymptotic normality with strictly positive asymptotic
variance `0 < σ_C²` hold unconditionally under standard Lean axioms. -/
theorem exists_nonuniform_gem_crossFitting_witness :
    let P : Measure (ℕ → ℝ) :=
      Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.uniformMeasure 0 1)
    let f_X : ℝ → ℝ := cosDensity (1 / 4)
    let f_Y : ℝ → ℝ := cosDensity (1 / 2)
    let g : ℝ → ℝ := fun x ↦ cosQuantile (1 / 2) (cosCdf (1 / 4) x)
    let Z : ℕ → (ℕ → ℝ) → ℝ × ℝ := fun k ω ↦ (cosQuantile (1 / 4) (ω k), cosQuantile (1 / 2) (ω k))
    let g₁ : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ := cosFourierEst
    let S : Set ℝ := Ioc (0 : ℝ) 1
    let v : ℝ := (1 / 2 : ℝ) *
      Var[fun ω ↦ -Real.log (f_X (Z 0 ω).1) + Real.log (f_Y (Z 0 ω).2); P]
    IsProbabilityMeasure P ∧
      iIndepFun Z P ∧
      (∀ k, IdentDistrib (Z k) (Z 0) P P) ∧
      (∀ k, ∀ᵐ ω ∂P, (Z k ω).2 = g ((Z k ω).1)) ∧
      IsBoundedAwayFromZeroAndTopOn f_X S ∧
      IsBoundedAwayFromZeroAndTopOn f_Y S ∧
      (∃ x₁ x₂ : ℝ, x₁ ∈ S ∧ x₂ ∈ S ∧ f_X x₁ ≠ f_X x₂ ∧ f_Y x₁ ≠ f_Y x₂) ∧
      0 < v ∧
      (∀ᵐ ω ∂P, Tendsto (fun n ↦ crossFittedAsymmetryCoeff
          (g₁ n (fun j : Fin n ↦ (Z j.1 ω).1)) (g₁ n (fun j : Fin n ↦ (Z (n + j.1) ω).1))
          (g₁ n (fun j : Fin n ↦ (Z j.1 ω).2)) (g₁ n (fun j : Fin n ↦ (Z (n + j.1) ω).2))
          (fun k ↦ (Z k ω).1) (fun k ↦ (Z k ω).2) n) atTop
        (𝓝 (asymmetryCoeff (P.map fun ω' ↦ (Z 0 ω').1) (P.map fun ω' ↦ (Z 0 ω').2)))) ∧
      TendstoInMeasure P (fun (n : ℕ) ω ↦ WithLp.toLp 2
        ![√(n : ℝ) * (crossFittedEntropy (g₁ n (fun j : Fin n ↦ (Z j.1 ω).1))
            (g₁ n (fun j : Fin n ↦ (Z (n + j.1) ω).1)) (fun k ↦ (Z k ω).1) n -
            oracleCrossFittedEntropy f_X (fun k ↦ (Z k ω).1) n),
          √(n : ℝ) * (crossFittedEntropy (g₁ n (fun j : Fin n ↦ (Z j.1 ω).2))
            (g₁ n (fun j : Fin n ↦ (Z (n + j.1) ω).2)) (fun k ↦ (Z k ω).2) n -
            oracleCrossFittedEntropy f_Y (fun k ↦ (Z k ω).2) n)]) atTop 0 ∧
      (let _inst : IsProbabilityMeasure (gaussianReal 0 ⟨v, mul_nonneg (by norm_num)
          (variance_nonneg _ _)⟩) := ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 _;
        TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) *
          (crossFittedAsymmetryCoeff (g₁ n (fun j : Fin n ↦ (Z j.1 ω).1))
              (g₁ n (fun j : Fin n ↦ (Z (n + j.1) ω).1))
              (g₁ n (fun j : Fin n ↦ (Z j.1 ω).2))
              (g₁ n (fun j : Fin n ↦ (Z (n + j.1) ω).2))
            (fun k ↦ (Z k ω).1) (fun k ↦ (Z k ω).2) n -
            asymmetryCoeff (P.map fun ω' ↦ (Z 0 ω').1) (P.map fun ω' ↦ (Z 0 ω').2)))
          atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 ⟨v, mul_nonneg (by norm_num)
            (variance_nonneg _ _)⟩)) := by
  intro P f_X f_Y g Z g₁ S v
  have ha14 : |(1 / 4 : ℝ)| < 1 := by norm_num
  have ha12 : |(1 / 2 : ℝ)| < 1 := by norm_num
  have ⟨hpdfX, hbddX⟩ := isProbabilityDensity_and_bounded_cosDensity ha14
  have ⟨hpdfY, hbddY⟩ := isProbabilityDensity_and_bounded_cosDensity ha12
  have hU_m : ∀ k, Measurable (fun ω : ℕ → ℝ ↦ ω k) := fun k ↦ measurable_pi_apply k
  have hU_ind : iIndepFun (fun k (ω : ℕ → ℝ) ↦ ω k) P := iIndepFun_infinitePi fun _ ↦ measurable_id
  have hU_law : ∀ k, HasLaw (fun ω : ℕ → ℝ ↦ ω k) (TauCeti.Probability.uniformMeasure 0 1) P :=
    fun k ↦ ⟨(hU_m k).aemeasurable, Measure.infinitePi_map_eval _ k⟩
  have hqX_m : Measurable (cosQuantile (1 / 4)) := (monotone_cosQuantile ha14).measurable
  have hqY_m : Measurable (cosQuantile (1 / 2)) := (monotone_cosQuantile ha12).measurable
  have hZ_m : ∀ k, Measurable (Z k) := fun k ↦ (hqX_m.comp (hU_m k)).prodMk (hqY_m.comp (hU_m k))
  have hZ_ind : iIndepFun Z P := hU_ind.comp (fun _ u ↦ (cosQuantile (1 / 4) u,
    cosQuantile (1 / 2) u)) (fun _ ↦ hqX_m.prodMk hqY_m)
  have hZ_id : ∀ k, IdentDistrib (Z k) (Z 0) P P := fun k ↦
    ⟨(hZ_m k).aemeasurable, (hZ_m 0).aemeasurable, by
      let fZ : ℝ → ℝ × ℝ := fun u ↦ (cosQuantile (1 / 4) u, cosQuantile (1 / 2) u)
      have hfZ : Measurable fZ := hqX_m.prodMk hqY_m
      rw [show Z k = fZ ∘ fun ω ↦ ω k from rfl, show Z 0 = fZ ∘ fun ω ↦ ω 0 from rfl,
        ← Measure.map_map hfZ (hU_m k), ← Measure.map_map hfZ (hU_m 0),
        (hU_law k).map_eq, (hU_law 0).map_eq]⟩
  have hmapX : P.map (fun ω ↦ (Z 0 ω).1) = volume.withDensity fun x ↦ ENNReal.ofReal (f_X x) := by
    change P.map (cosQuantile (1 / 4) ∘ fun ω ↦ ω 0) = _
    rw [← Measure.map_map hqX_m (hU_m 0), (hU_law 0).map_eq, map_uniformMeasure_cosQuantile ha14]
  have hmapY : P.map (fun ω ↦ (Z 0 ω).2) = volume.withDensity fun y ↦ ENNReal.ofReal (f_Y y) := by
    change P.map (cosQuantile (1 / 2) ∘ fun ω ↦ ω 0) = _
    rw [← Measure.map_map hqY_m (hU_m 0), (hU_law 0).map_eq, map_uniformMeasure_cosQuantile ha12]
  have hmapX_k (k : ℕ) : P.map (fun ω ↦ (Z k ω).1) =
      volume.withDensity fun x ↦ ENNReal.ofReal (f_X x) := by
    rw [show (fun ω : ℕ → ℝ ↦ (Z k ω).1) = Prod.fst ∘ Z k from rfl,
      ← Measure.map_map measurable_fst (hZ_m k), (hZ_id k).map_eq,
      Measure.map_map measurable_fst (hZ_m 0)]
    exact hmapX
  have hmapY_k (k : ℕ) : P.map (fun ω ↦ (Z k ω).2) =
      volume.withDensity fun y ↦ ENNReal.ofReal (f_Y y) := by
    rw [show (fun ω : ℕ → ℝ ↦ (Z k ω).2) = Prod.snd ∘ Z k from rfl,
      ← Measure.map_map measurable_snd (hZ_m k), (hZ_id k).map_eq,
      Measure.map_map measurable_snd (hZ_m 0)]
    exact hmapY
  have hgem : ∀ k, ∀ᵐ ω ∂P, (Z k ω).2 = g ((Z k ω).1) := fun k ↦ by
    filter_upwards [((hU_law k).ae_iff measurableSet_Ioo.mem).mpr ae_mem_Ioo_uniformZeroOne]
      with ω hω
    dsimp only [Z, g]; rw [cosCdf_cosQuantile_eq ha14 hω]
  have hmemX : ∀ᵐ ω ∂P, (Z 0 ω).1 ∈ S := by
    filter_upwards [((hU_law 0).ae_iff measurableSet_Ioo.mem).mpr ae_mem_Ioo_uniformZeroOne]
      with ω hω
    exact cosQuantile_mem_Ioc_of_mem_Ioo ha14 hω
  have hmemY : ∀ᵐ ω ∂P, (Z 0 ω).2 ∈ S := by
    filter_upwards [((hU_law 0).ae_iff measurableSet_Ioo.mem).mpr ae_mem_Ioo_uniformZeroOne]
      with ω hω
    exact cosQuantile_mem_Ioc_of_mem_Ioo ha12 hω
  have h_nonunif : ∃ x₁ x₂ : ℝ, x₁ ∈ S ∧ x₂ ∈ S ∧ f_X x₁ ≠ f_X x₂ ∧ f_Y x₁ ≠ f_Y x₂ := by
    refine ⟨1 / 2, 1, ⟨by norm_num, by norm_num⟩, ⟨zero_lt_one, le_rfl⟩, ?_, ?_⟩
    · simp only [f_X, cosDensity_apply, show (1 / 2 : ℝ) ∈ Ioc 0 1 by norm_num,
        show (1 : ℝ) ∈ Ioc 0 1 by norm_num, ite_true, mul_one,
        show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.cos_pi, Real.cos_two_pi]
      norm_num
    · simp only [f_Y, cosDensity_apply, show (1 / 2 : ℝ) ∈ Ioc 0 1 by norm_num,
        show (1 : ℝ) ∈ Ioc 0 1 by norm_num, ite_true, mul_one,
        show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.cos_pi, Real.cos_two_pi]
      norm_num
  have hLpX := (bounded_support_facts (measurable_fst.comp (hZ_m 0)).aemeasurable hpdfX hmapX
    measurableSet_Ioc hbddX hmemX).2.2
  have hLpY := (bounded_support_facts (measurable_snd.comp (hZ_m 0)).aemeasurable hpdfY hmapY
    measurableSet_Ioc hbddY hmemY).2.2
  have hv_pos : 0 < v := by
    refine mul_pos (by norm_num) (pos_variance_of_two_sets
      ((hLpX.sub hLpY).ae_eq (ae_of_all _ fun _ ↦ sub_neg_eq_add _ _))
      ((measurableSet_Ioo.preimage (hU_m 0) :
        MeasurableSet {ω : ℕ → ℝ | ω 0 ∈ Ioo (11 / 24 : ℝ) (13 / 24)}))
      ((measurableSet_Ioo.preimage (hU_m 0) : MeasurableSet {ω : ℕ → ℝ | ω 0 ∈ Ioo 0 (1 / 12)}))
      ?_ ?_ (Real.log_lt_log (by norm_num) (by norm_num : (5 / 6 : ℝ) < 11 / 10)) ?_ ?_)
    · rw [measureReal_def, ← Measure.map_apply (hU_m 0) measurableSet_Ioo, (hU_law 0).map_eq,
        TauCeti.Probability.uniformMeasure_apply, inter_eq_self_of_subset_left
          (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc (by norm_num) (by norm_num))), sub_zero,
        ENNReal.ofReal_one, inv_one, one_mul, volume_Ioo, ENNReal.toReal_ofReal (by norm_num)]
      norm_num
    · rw [measureReal_def, ← Measure.map_apply (hU_m 0) measurableSet_Ioo, (hU_law 0).map_eq,
        TauCeti.Probability.uniformMeasure_apply, inter_eq_self_of_subset_left
          (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right (by norm_num))), sub_zero,
        ENNReal.ofReal_one, inv_one, one_mul, volume_Ioo, sub_zero, ENNReal.toReal_ofReal
          (by norm_num)]
      norm_num
    · intro ω hω
      have hωI : ω 0 ∈ Ioo (0 : ℝ) 1 := ⟨lt_trans (by norm_num) hω.1, hω.2.trans (by norm_num)⟩
      have hxI := cosQuantile_mem_Ioc_of_mem_Ioo ha14 hωI
      have hyI := cosQuantile_mem_Ioc_of_mem_Ioo ha12 hωI
      have hy5 := cosQuantile_ge_of_cdf_le ha12 hωI ⟨by norm_num, by norm_num⟩
        ((cosCdf_five_twelfth_le (by norm_num) (by norm_num)).trans hω.1.le)
      have hy7 := (cosQuantile_le_iff ha12 hωI ⟨by norm_num, by norm_num⟩).mpr
        (hω.2.le.trans (cosCdf_seven_twelfth_ge (by norm_num) (by norm_num)))
      have hcos_y := cos_two_pi_le_of_Icc_five_seven_twelfth hy5 hy7
      have hfX_lo : (3 / 4 : ℝ) ≤ f_X (Z 0 ω).1 := by
        have h_bd : |(1 / 4 : ℝ) * Real.cos (2 * Real.pi * cosQuantile (1 / 4) (ω 0))| ≤
            1 / 4 := by
          rw [abs_mul]
          exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans_eq (by norm_num)
        simp only [f_X, Z, cosDensity_apply, hxI, ite_true]
        linarith [(abs_le.mp h_bd).1]
      have hfY_lo : 0 < f_Y (Z 0 ω).2 := by
        have h_bd : |(1 / 2 : ℝ) * Real.cos (2 * Real.pi * cosQuantile (1 / 2) (ω 0))| ≤
            1 / 2 := by
          rw [abs_mul]
          exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans_eq (by norm_num)
        simp only [f_Y, Z, cosDensity_apply, hyI, ite_true]
        linarith [(abs_le.mp h_bd).1]
      have hfY_hi : f_Y (Z 0 ω).2 ≤ 5 / 8 := by
        simp only [f_Y, Z, cosDensity_apply, hyI, ite_true]; linarith
      rw [neg_add_eq_sub, ← Real.log_div hfY_lo.ne' (by linarith : (0 : ℝ) < f_X (Z 0 ω).1).ne']
      exact Real.log_le_log (div_pos hfY_lo (by linarith))
        (by rw [div_le_iff₀ (by linarith)]; linarith)
    · intro ω hω
      have hωI : ω 0 ∈ Ioo (0 : ℝ) 1 := ⟨hω.1, hω.2.trans (by norm_num)⟩
      have hxI := cosQuantile_mem_Ioc_of_mem_Ioo ha14 hωI
      have hyI := cosQuantile_mem_Ioc_of_mem_Ioo ha12 hωI
      have hy1 := (cosQuantile_le_iff ha12 hωI ⟨by norm_num, by norm_num⟩).mpr
        (hω.2.le.trans (cosCdf_one_twelfth_gt (by norm_num)).le)
      have hcos_y := cos_two_pi_ge_of_Icc_zero_twelfth hyI.1.le hy1
      have hfX_lo : (3 / 4 : ℝ) ≤ f_X (Z 0 ω).1 := by
        have h_bd : |(1 / 4 : ℝ) * Real.cos (2 * Real.pi * cosQuantile (1 / 4) (ω 0))| ≤
            1 / 4 := by
          rw [abs_mul]
          exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans_eq (by norm_num)
        simp only [f_X, Z, cosDensity_apply, hxI, ite_true]
        linarith [(abs_le.mp h_bd).1]
      have hfX_hi : f_X (Z 0 ω).1 ≤ 5 / 4 := by
        have h_bd : |(1 / 4 : ℝ) * Real.cos (2 * Real.pi * cosQuantile (1 / 4) (ω 0))| ≤
            1 / 4 := by
          rw [abs_mul]
          exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans_eq (by norm_num)
        simp only [f_X, Z, cosDensity_apply, hxI, ite_true]
        linarith [(abs_le.mp h_bd).2]
      have hfY_lo : (11 / 8 : ℝ) ≤ f_Y (Z 0 ω).2 := by
        simp only [f_Y, Z, cosDensity_apply, hyI, ite_true]; linarith
      rw [neg_add_eq_sub, ← Real.log_div (by linarith : (0 : ℝ) < f_Y (Z 0 ω).2).ne'
        (by linarith : (0 : ℝ) < f_X (Z 0 ω).1).ne']
      exact Real.log_le_log (by norm_num) (by rw [le_div_iff₀ (by linarith)]; linarith)
  have hrX := cosFourierEst_rates_of_iid (fun k ↦ measurable_fst.comp (hZ_m k))
    (hZ_ind.comp (fun _ p ↦ p.1) (fun _ ↦ measurable_fst))
    (fun k ↦ (hZ_id k).comp measurable_fst) ha14 hmapX
  have hrY := cosFourierEst_rates_of_iid (fun k ↦ measurable_snd.comp (hZ_m k))
    (hZ_ind.comp (fun _ p ↦ p.2) (fun _ ↦ measurable_snd))
    (fun k ↦ (hZ_id k).comp measurable_snd) ha12 hmapY
  have hcons := crossFittedAsymmetryCoeff_tendsto_ae (fun k ↦ (hZ_m k).aemeasurable) hZ_ind hZ_id
    hpdfX hpdfY hmapX hmapY measurableSet_Ioc measurableSet_Ioc hbddX hbddY hmemX hmemY
    hrX.1 hrX.2.1 hrY.1 hrY.2.1
  have hop1 := tendstoInMeasure_sqrt_mul_crossFittedEntropy_pair_of_L2_rate
    (fun k ↦ (hZ_m k).aemeasurable) hZ_ind hZ_id (measurable_cosDensity _) (measurable_cosDensity _)
    hpdfX hpdfY hmapX hmapY measurableSet_Ioc measurableSet_Ioc hbddX hbddY hmemX hmemY
    g₁ g₁ g₁ g₁ measurable_uncurry_cosFourierEst measurable_uncurry_cosFourierEst
    measurable_uncurry_cosFourierEst measurable_uncurry_cosFourierEst
    (fun n _ ↦ setIntegral_cosFourierEst n) (fun n _ ↦ setIntegral_cosFourierEst n)
    (fun n _ ↦ setIntegral_cosFourierEst n) (fun n _ ↦ setIntegral_cosFourierEst n)
    hrX.2.2.1 hrX.2.2.2.1 hrY.2.2.1 hrY.2.2.2.1 hrX.2.2.2.2.1 hrX.2.2.2.2.2
    hrY.2.2.2.2.1 hrY.2.2.2.2.2
  have _ : IsProbabilityMeasure (gaussianReal 0 ⟨v, mul_nonneg (by norm_num)
      (variance_nonneg _ _)⟩) := ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 _
  have hclt := tendstoInDistribution_sqrt_mul_crossFittedAsymmetryCoeff_sub_of_L2_rate
    (P' := gaussianReal 0 ⟨v, mul_nonneg (by norm_num) (variance_nonneg _ _)⟩) (W_C := id)
    (fun k ↦ (hZ_m k).aemeasurable) hZ_ind hZ_id (measurable_cosDensity _) (measurable_cosDensity _)
    hpdfX hpdfY hmapX hmapY measurableSet_Ioc measurableSet_Ioc hbddX hbddY hmemX hmemY
    g₁ g₁ g₁ g₁ measurable_uncurry_cosFourierEst measurable_uncurry_cosFourierEst
    measurable_uncurry_cosFourierEst measurable_uncurry_cosFourierEst
    (fun n _ ↦ setIntegral_cosFourierEst n) (fun n _ ↦ setIntegral_cosFourierEst n)
    (fun n _ ↦ setIntegral_cosFourierEst n) (fun n _ ↦ setIntegral_cosFourierEst n)
    hrX.2.2.1 hrX.2.2.2.1 hrY.2.2.1 hrY.2.2.2.1 hrX.2.2.2.2.1 hrX.2.2.2.2.2
    hrY.2.2.2.2.1 hrY.2.2.2.2.2 HasLaw.id
  exact ⟨inferInstance, hZ_ind, hZ_id, hgem, hbddX, hbddY, h_nonunif, hv_pos, hcons, hop1, hclt⟩

/-- Concrete null-boundary CI witness: for independent identically distributed cosine-modulated
marginals `cosDensity (1 / 2)` (`C_{X → Y} = 0`, `0 < σ_C²`), both one-sided 95% CI tests
(`oneSidedRejectsNull` and `oneSidedRejectsExpandingNull`) attain asymptotic rejection probability
`1 / 20`. -/
theorem exists_nonuniform_null_crossFitting_witness :
    let P : Measure (ℕ → ℝ × ℝ) := Measure.infinitePi fun _ : ℕ ↦
      (TauCeti.Probability.uniformMeasure 0 1).prod (TauCeti.Probability.uniformMeasure 0 1)
    let f : ℝ → ℝ := cosDensity (1 / 2)
    let Z : ℕ → (ℕ → ℝ × ℝ) → ℝ × ℝ :=
      fun k ω ↦ (cosQuantile (1 / 2) (ω k).1, cosQuantile (1 / 2) (ω k).2)
    let g₁ : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ := cosFourierEst
    let v : ℝ := (1 / 2 : ℝ) *
      Var[fun ω ↦ -Real.log (f (Z 0 ω).1) + Real.log (f (Z 0 ω).2); P]
    IsProbabilityMeasure P ∧
      asymmetryCoeff (P.map fun ω ↦ (Z 0 ω).1) (P.map fun ω ↦ (Z 0 ω).2) = 0 ∧
      0 < v ∧
      Tendsto (fun n : ℕ ↦ P.real {ω | oneSidedRejectsNull (crossFittedAsymmetryCoeff
          (g₁ n (fun j : Fin n ↦ (Z j.1 ω).1)) (g₁ n (fun j : Fin n ↦ (Z (n + j.1) ω).1))
          (g₁ n (fun j : Fin n ↦ (Z j.1 ω).2)) (g₁ n (fun j : Fin n ↦ (Z (n + j.1) ω).2))
          (fun k ↦ (Z k ω).1) (fun k ↦ (Z k ω).2) n) (√v) n}) atTop (𝓝 (1 / 20 : ℝ)) ∧
      Tendsto (fun n : ℕ ↦ P.real {ω | oneSidedRejectsExpandingNull (crossFittedAsymmetryCoeff
          (g₁ n (fun j : Fin n ↦ (Z j.1 ω).1)) (g₁ n (fun j : Fin n ↦ (Z (n + j.1) ω).1))
          (g₁ n (fun j : Fin n ↦ (Z j.1 ω).2)) (g₁ n (fun j : Fin n ↦ (Z (n + j.1) ω).2))
          (fun k ↦ (Z k ω).1) (fun k ↦ (Z k ω).2) n) (√v) n}) atTop (𝓝 (1 / 20 : ℝ)) := by
  intro P f Z g₁ v
  have ha12 : |(1 / 2 : ℝ)| < 1 := by norm_num
  have ⟨hpdf, hbdd⟩ := isProbabilityDensity_and_bounded_cosDensity ha12
  have hU_m : ∀ k, Measurable (fun ω : ℕ → ℝ × ℝ ↦ ω k) := fun k ↦ measurable_pi_apply k
  have hU_ind : iIndepFun (fun k (ω : ℕ → ℝ × ℝ) ↦ ω k) P :=
    iIndepFun_infinitePi fun _ ↦ measurable_id
  have hU_law : ∀ k, HasLaw (fun ω : ℕ → ℝ × ℝ ↦ ω k)
      ((TauCeti.Probability.uniformMeasure 0 1).prod (TauCeti.Probability.uniformMeasure 0 1)) P :=
    fun k ↦ ⟨(hU_m k).aemeasurable, Measure.infinitePi_map_eval _ k⟩
  have hq_m : Measurable (cosQuantile (1 / 2)) := (monotone_cosQuantile ha12).measurable
  have hZ_m : ∀ k, Measurable (Z k) := fun k ↦
    (hq_m.comp (measurable_fst.comp (hU_m k))).prodMk (hq_m.comp (measurable_snd.comp (hU_m k)))
  have hZ_ind : iIndepFun Z P := hU_ind.comp (fun _ p ↦ (cosQuantile (1 / 2) p.1,
    cosQuantile (1 / 2) p.2)) (fun _ ↦ (hq_m.comp measurable_fst).prodMk (hq_m.comp measurable_snd))
  have hZ_id : ∀ k, IdentDistrib (Z k) (Z 0) P P := fun k ↦
    ⟨(hZ_m k).aemeasurable, (hZ_m 0).aemeasurable, by
      let fZ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (cosQuantile (1 / 2) p.1, cosQuantile (1 / 2) p.2)
      have hfZ : Measurable fZ :=
        (hq_m.comp measurable_fst).prodMk (hq_m.comp measurable_snd)
      rw [show Z k = fZ ∘ fun ω ↦ ω k from rfl, show Z 0 = fZ ∘ fun ω ↦ ω 0 from rfl,
        ← Measure.map_map hfZ (hU_m k), ← Measure.map_map hfZ (hU_m 0),
        (hU_law k).map_eq, (hU_law 0).map_eq]⟩
  have hmap1 : P.map (fun ω ↦ (Z 0 ω).1) = volume.withDensity fun x ↦ ENNReal.ofReal (f x) := by
    have hm1 : Measurable (fun ω : ℕ → ℝ × ℝ ↦ (ω 0).1) := measurable_fst.comp (hU_m 0)
    have h1 : P.map (fun ω ↦ (ω 0).1) = TauCeti.Probability.uniformMeasure 0 1 := by
      rw [show (fun ω : ℕ → ℝ × ℝ ↦ (ω 0).1) = Prod.fst ∘ fun ω ↦ ω 0 from rfl,
        ← Measure.map_map measurable_fst (hU_m 0), (hU_law 0).map_eq,
        measurePreserving_fst.map_eq]
    rw [show (fun ω : ℕ → ℝ × ℝ ↦ (Z 0 ω).1) = cosQuantile (1 / 2) ∘ fun ω ↦ (ω 0).1 from rfl,
      ← Measure.map_map hq_m hm1, h1, map_uniformMeasure_cosQuantile ha12]
  have hmap2 : P.map (fun ω ↦ (Z 0 ω).2) = volume.withDensity fun y ↦ ENNReal.ofReal (f y) := by
    have hm2 : Measurable (fun ω : ℕ → ℝ × ℝ ↦ (ω 0).2) := measurable_snd.comp (hU_m 0)
    have h2 : P.map (fun ω ↦ (ω 0).2) = TauCeti.Probability.uniformMeasure 0 1 := by
      rw [show (fun ω : ℕ → ℝ × ℝ ↦ (ω 0).2) = Prod.snd ∘ fun ω ↦ ω 0 from rfl,
        ← Measure.map_map measurable_snd (hU_m 0), (hU_law 0).map_eq,
        measurePreserving_snd.map_eq]
    rw [show (fun ω : ℕ → ℝ × ℝ ↦ (Z 0 ω).2) = cosQuantile (1 / 2) ∘ fun ω ↦ (ω 0).2 from rfl,
      ← Measure.map_map hq_m hm2, h2, map_uniformMeasure_cosQuantile ha12]
  have hnull : asymmetryCoeff (P.map fun ω ↦ (Z 0 ω).1) (P.map fun ω ↦ (Z 0 ω).2) = 0 := by
    rw [hmap1, hmap2, asymmetryCoeff_self]
  have hU1_law : HasLaw (fun ω : ℕ → ℝ × ℝ ↦ (ω 0).1) (TauCeti.Probability.uniformMeasure 0 1) P :=
    ⟨(measurable_fst.comp (hU_m 0)).aemeasurable, by
      change P.map (Prod.fst ∘ fun ω ↦ ω 0) = _
      rw [← Measure.map_map measurable_fst (hU_m 0), (hU_law 0).map_eq,
        measurePreserving_fst.map_eq]⟩
  have hU2_law : HasLaw (fun ω : ℕ → ℝ × ℝ ↦ (ω 0).2) (TauCeti.Probability.uniformMeasure 0 1) P :=
    ⟨(measurable_snd.comp (hU_m 0)).aemeasurable, by
      change P.map (Prod.snd ∘ fun ω ↦ ω 0) = _
      rw [← Measure.map_map measurable_snd (hU_m 0), (hU_law 0).map_eq,
        measurePreserving_snd.map_eq]⟩
  have hmemX : ∀ᵐ ω ∂P, (Z 0 ω).1 ∈ Ioc (0 : ℝ) 1 := by
    filter_upwards [(hU1_law.ae_iff measurableSet_Ioo.mem).mpr ae_mem_Ioo_uniformZeroOne] with ω hω
    exact cosQuantile_mem_Ioc_of_mem_Ioo ha12 hω
  have hmemY : ∀ᵐ ω ∂P, (Z 0 ω).2 ∈ Ioc (0 : ℝ) 1 := by
    filter_upwards [(hU2_law.ae_iff measurableSet_Ioo.mem).mpr ae_mem_Ioo_uniformZeroOne] with ω hω
    exact cosQuantile_mem_Ioc_of_mem_Ioo ha12 hω
  have hLpX := (bounded_support_facts (measurable_fst.comp (hZ_m 0)).aemeasurable hpdf hmap1
    measurableSet_Ioc hbdd hmemX).2.2
  have hLpY := (bounded_support_facts (measurable_snd.comp (hZ_m 0)).aemeasurable hpdf hmap2
    measurableSet_Ioc hbdd hmemY).2.2
  have h_prod_meas (S₁ S₂ : Set ℝ) (hS₁ : MeasurableSet S₁) (hS₂ : MeasurableSet S₂) :
      P.real {ω : ℕ → ℝ × ℝ | (ω 0).1 ∈ S₁ ∧ (ω 0).2 ∈ S₂} =
        (TauCeti.Probability.uniformMeasure 0 1).real S₁ *
        (TauCeti.Probability.uniformMeasure 0 1).real S₂ := by
    rw [measureReal_def, show {ω : ℕ → ℝ × ℝ | (ω 0).1 ∈ S₁ ∧ (ω 0).2 ∈ S₂} =
        (fun ω ↦ ω 0) ⁻¹' (S₁ ×ˢ S₂) by rfl,
      ← Measure.map_apply (hU_m 0) (hS₁.prod hS₂), (hU_law 0).map_eq, Measure.prod_prod,
      ENNReal.toReal_mul, measureReal_def, measureReal_def]
  have hv_pos : 0 < v := by
    let A : Set (ℕ → ℝ × ℝ) := {ω | (ω 0).1 ∈ Ioo 0 (1 / 12) ∧ (ω 0).2 ∈ Ioo (11 / 24) (13 / 24)}
    let B : Set (ℕ → ℝ × ℝ) := {ω | (ω 0).1 ∈ Ioo (11 / 24) (13 / 24) ∧ (ω 0).2 ∈ Ioo 0 (1 / 12)}
    refine mul_pos (by norm_num) (pos_variance_of_two_sets (A := A) (B := B)
      ((hLpX.sub hLpY).ae_eq (ae_of_all _ fun _ ↦ sub_neg_eq_add _ _))
      ((measurableSet_Ioo.preimage (measurable_fst.comp (hU_m 0))).inter
        (measurableSet_Ioo.preimage (measurable_snd.comp (hU_m 0))))
      ((measurableSet_Ioo.preimage (measurable_fst.comp (hU_m 0))).inter
        (measurableSet_Ioo.preimage (measurable_snd.comp (hU_m 0)))) ?_ ?_
      (Real.log_lt_log (by norm_num) (by norm_num : (5 / 11 : ℝ) < 11 / 5)) ?_ ?_)
    · rw [h_prod_meas _ _ measurableSet_Ioo measurableSet_Ioo]
      simp only [TauCeti.Probability.uniformMeasure_apply, measureReal_def, sub_zero,
        ENNReal.ofReal_one, inv_one, one_mul]
      rw [inter_eq_self_of_subset_left (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right
          (by norm_num))),
        inter_eq_self_of_subset_left (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc (by norm_num)
          (by norm_num))), volume_Ioo, volume_Ioo]
      norm_num
    · rw [h_prod_meas _ _ measurableSet_Ioo measurableSet_Ioo]
      simp only [TauCeti.Probability.uniformMeasure_apply, measureReal_def, sub_zero,
        ENNReal.ofReal_one, inv_one, one_mul]
      rw [inter_eq_self_of_subset_left (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc (by norm_num)
          (by norm_num))),
        inter_eq_self_of_subset_left (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right
          (by norm_num))), volume_Ioo, volume_Ioo]
      norm_num
    · intro ω ⟨h1, h2⟩
      have h1I : (ω 0).1 ∈ Ioo (0 : ℝ) 1 := ⟨h1.1, h1.2.trans (by norm_num)⟩
      have h2I : (ω 0).2 ∈ Ioo (0 : ℝ) 1 := ⟨lt_trans (by norm_num) h2.1, h2.2.trans (by norm_num)⟩
      have hxI := cosQuantile_mem_Ioc_of_mem_Ioo ha12 h1I
      have hyI := cosQuantile_mem_Ioc_of_mem_Ioo ha12 h2I
      have hx1 := (cosQuantile_le_iff ha12 h1I ⟨by norm_num, by norm_num⟩).mpr
        (h1.2.le.trans (cosCdf_one_twelfth_gt (by norm_num)).le)
      have hy5 := cosQuantile_ge_of_cdf_le ha12 h2I ⟨by norm_num, by norm_num⟩
        ((cosCdf_five_twelfth_le (by norm_num) (by norm_num)).trans h2.1.le)
      have hy7 := (cosQuantile_le_iff ha12 h2I ⟨by norm_num, by norm_num⟩).mpr
        (h2.2.le.trans (cosCdf_seven_twelfth_ge (by norm_num) (by norm_num)))
      have hx_lo : (11 / 8 : ℝ) ≤ f (Z 0 ω).1 := by
        simp only [f, Z, cosDensity_apply, hxI, ite_true]
        linarith [cos_two_pi_ge_of_Icc_zero_twelfth hxI.1.le hx1]
      have hy_hi : f (Z 0 ω).2 ≤ 5 / 8 := by
        simp only [f, Z, cosDensity_apply, hyI, ite_true]
        linarith [cos_two_pi_le_of_Icc_five_seven_twelfth hy5 hy7]
      have hy_pos : 0 < f (Z 0 ω).2 := by
        have h_bd : |(1 / 2 : ℝ) * Real.cos (2 * Real.pi * cosQuantile (1 / 2) (ω 0).2)| ≤
            1 / 2 := by
          rw [abs_mul]
          exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans_eq (by norm_num)
        simp only [f, Z, cosDensity_apply, hyI, ite_true]
        linarith [(abs_le.mp h_bd).1]
      rw [neg_add_eq_sub, ← Real.log_div hy_pos.ne' (by linarith : (0 : ℝ) < f (Z 0 ω).1).ne']
      exact Real.log_le_log (div_pos hy_pos (by linarith))
        (by rw [div_le_iff₀ (by linarith)]; linarith)
    · intro ω ⟨h1, h2⟩
      have h1I : (ω 0).1 ∈ Ioo (0 : ℝ) 1 := ⟨lt_trans (by norm_num) h1.1, h1.2.trans (by norm_num)⟩
      have h2I : (ω 0).2 ∈ Ioo (0 : ℝ) 1 := ⟨h2.1, h2.2.trans (by norm_num)⟩
      have hxI := cosQuantile_mem_Ioc_of_mem_Ioo ha12 h1I
      have hyI := cosQuantile_mem_Ioc_of_mem_Ioo ha12 h2I
      have hx5 := cosQuantile_ge_of_cdf_le ha12 h1I ⟨by norm_num, by norm_num⟩
        ((cosCdf_five_twelfth_le (by norm_num) (by norm_num)).trans h1.1.le)
      have hx7 := (cosQuantile_le_iff ha12 h1I ⟨by norm_num, by norm_num⟩).mpr
        (h1.2.le.trans (cosCdf_seven_twelfth_ge (by norm_num) (by norm_num)))
      have hy1 := (cosQuantile_le_iff ha12 h2I ⟨by norm_num, by norm_num⟩).mpr
        (h2.2.le.trans (cosCdf_one_twelfth_gt (by norm_num)).le)
      have hx_hi : f (Z 0 ω).1 ≤ 5 / 8 := by
        simp only [f, Z, cosDensity_apply, hxI, ite_true]
        linarith [cos_two_pi_le_of_Icc_five_seven_twelfth hx5 hx7]
      have hx_pos : 0 < f (Z 0 ω).1 := by
        have h_bd : |(1 / 2 : ℝ) * Real.cos (2 * Real.pi * cosQuantile (1 / 2) (ω 0).1)| ≤
            1 / 2 := by
          rw [abs_mul]
          exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans_eq (by norm_num)
        simp only [f, Z, cosDensity_apply, hxI, ite_true]
        linarith [(abs_le.mp h_bd).1]
      have hy_lo : (11 / 8 : ℝ) ≤ f (Z 0 ω).2 := by
        simp only [f, Z, cosDensity_apply, hyI, ite_true]
        linarith [cos_two_pi_ge_of_Icc_zero_twelfth hyI.1.le hy1]
      rw [neg_add_eq_sub, ← Real.log_div (by linarith : (0 : ℝ) < f (Z 0 ω).2).ne' hx_pos.ne']
      exact Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hx_pos]; linarith)
  have hr1 := cosFourierEst_rates_of_iid (fun k ↦ measurable_fst.comp (hZ_m k))
    (hZ_ind.comp (fun _ p ↦ p.1) (fun _ ↦ measurable_fst))
    (fun k ↦ (hZ_id k).comp measurable_fst) ha12 hmap1
  have hr2 := cosFourierEst_rates_of_iid (fun k ↦ measurable_snd.comp (hZ_m k))
    (hZ_ind.comp (fun _ p ↦ p.2) (fun _ ↦ measurable_snd))
    (fun k ↦ (hZ_id k).comp measurable_snd) ha12 hmap2
  have hop1 := tendstoInMeasure_sqrt_mul_crossFittedEntropy_pair_of_L2_rate
    (fun k ↦ (hZ_m k).aemeasurable) hZ_ind hZ_id (measurable_cosDensity _) (measurable_cosDensity _)
    hpdf hpdf hmap1 hmap2 measurableSet_Ioc measurableSet_Ioc hbdd hbdd hmemX hmemY
    g₁ g₁ g₁ g₁ measurable_uncurry_cosFourierEst measurable_uncurry_cosFourierEst
    measurable_uncurry_cosFourierEst measurable_uncurry_cosFourierEst
    (fun n _ ↦ setIntegral_cosFourierEst n) (fun n _ ↦ setIntegral_cosFourierEst n)
    (fun n _ ↦ setIntegral_cosFourierEst n) (fun n _ ↦ setIntegral_cosFourierEst n)
    hr1.2.2.1 hr1.2.2.2.1 hr2.2.2.1 hr2.2.2.2.1 hr1.2.2.2.2.1 hr1.2.2.2.2.2
    hr2.2.2.2.2.1 hr2.2.2.2.2.2
  have hX_am (n : ℕ) : AEMeasurable (fun ω ↦ crossFittedEntropy
      (g₁ n (fun j : Fin n ↦ (Z j.1 ω).1)) (g₁ n (fun j : Fin n ↦ (Z (n + j.1) ω).1))
      (fun k ↦ (Z k ω).1) n) P := by
    have hm1 := Finset.aemeasurable_fun_sum (μ := P) (Finset.range n) fun j _ ↦
      (Real.measurable_log.comp (measurable_uncurry_cosFourierEst n)).comp_aemeasurable
        ((AEMeasurable.of_eval (μ := P) fun l : Fin n ↦
          (measurable_fst.comp (hZ_m (n + l.1))).aemeasurable).prodMk
          (measurable_fst.comp (hZ_m j)).aemeasurable)
    have hm2 := Finset.aemeasurable_fun_sum (μ := P) (Finset.range n) fun j _ ↦
      (Real.measurable_log.comp (measurable_uncurry_cosFourierEst n)).comp_aemeasurable
        ((AEMeasurable.of_eval (μ := P) fun l : Fin n ↦
          (measurable_fst.comp (hZ_m l.1)).aemeasurable).prodMk
          (measurable_fst.comp (hZ_m (n + j))).aemeasurable)
    simp_rw [crossFittedEntropy_apply]
    exact (((hm1.const_mul _).neg).add ((hm2.const_mul _).neg)).div_const 2
  have hY_am (n : ℕ) : AEMeasurable (fun ω ↦ crossFittedEntropy
      (g₁ n (fun j : Fin n ↦ (Z j.1 ω).2)) (g₁ n (fun j : Fin n ↦ (Z (n + j.1) ω).2))
      (fun k ↦ (Z k ω).2) n) P := by
    have hm1 := Finset.aemeasurable_fun_sum (μ := P) (Finset.range n) fun j _ ↦
      (Real.measurable_log.comp (measurable_uncurry_cosFourierEst n)).comp_aemeasurable
        ((AEMeasurable.of_eval (μ := P) fun l : Fin n ↦
          (measurable_snd.comp (hZ_m (n + l.1))).aemeasurable).prodMk
          (measurable_snd.comp (hZ_m j)).aemeasurable)
    have hm2 := Finset.aemeasurable_fun_sum (μ := P) (Finset.range n) fun j _ ↦
      (Real.measurable_log.comp (measurable_uncurry_cosFourierEst n)).comp_aemeasurable
        ((AEMeasurable.of_eval (μ := P) fun l : Fin n ↦
          (measurable_snd.comp (hZ_m l.1)).aemeasurable).prodMk
          (measurable_snd.comp (hZ_m (n + j))).aemeasurable)
    simp_rw [crossFittedEntropy_apply]
    exact (((hm1.const_mul _).neg).add ((hm2.const_mul _).neg)).div_const 2
  have h_var_pos : 0 < Var[fun ω ↦ -Real.log (f (Z 0 ω).1) + Real.log (f (Z 0 ω).2); P] := by
    dsimp only [v] at hv_pos; linarith
  have hsig_const : ∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real {ω : ℕ → ℝ × ℝ | ε ≤ |√v - √((1 / 2 : ℝ) *
      Var[fun ω ↦ -Real.log (f (Z 0 ω).1) + Real.log (f (Z 0 ω).2); P])|}) atTop (𝓝 0) := by
    intro ε hε
    have hsq : √v = √((1 / 2 : ℝ) * Var[fun ω ↦
        -Real.log (cosDensity (1 / 2) (Z 0 ω).1) +
          Real.log (cosDensity (1 / 2) (Z 0 ω).2); P]) := rfl
    have hzero (n : ℕ) : P.real {ω : ℕ → ℝ × ℝ | ε ≤ |√v - √((1 / 2 : ℝ) * Var[fun ω ↦
        -Real.log (cosDensity (1 / 2) (Z 0 ω).1) +
          Real.log (cosDensity (1 / 2) (Z 0 ω).2); P])|} = 0 := by
      rw [hsq, sub_self, abs_zero]
      simp only [hε.not_ge, Set.ofPred_false, measureReal_empty]
    exact tendsto_const_nhds.congr fun n ↦ (hzero n).symm
  exact ⟨inferInstance, hnull, hv_pos,
    tendsto_prob_oneSidedRejectsNull_crossFittedAsymmetryCoeff
      (fun k ↦ (hZ_m k).aemeasurable) hZ_ind hZ_id hpdf hpdf hmap1 hmap2 hLpX hLpY hnull
      h_var_pos hX_am hY_am hop1 (fun _ ↦ aemeasurable_const) hsig_const,
    tendsto_prob_oneSidedRejectsExpandingNull_crossFittedAsymmetryCoeff
      (fun k ↦ (hZ_m k).aemeasurable) hZ_ind hZ_id hpdf hpdf hmap1 hmap2 hLpX hLpY hnull
      h_var_pos hX_am hY_am hop1 (fun _ ↦ aemeasurable_const) hsig_const⟩

end ConcreteWitnesses

end Papers.arxiv_2311_04696
