module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shutian Liu, Quanyan Zhu, "On the Impact of
   Gaslighting on Partially Observed Stochastic Control", arXiv:2304.01134,
   https://arxiv.org/abs/2304.01134. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_01134.RobustnessStealthiness

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2304_01134.InformationStateEquiv

/-!
# Intended-Domain Witnesses and Source Discrepancy Counterexamples

This module constructs genuine, non-degenerate one-dimensional stochastic control systems over
`EuclideanSpace ℝ (Fin 1)` (with `K = 1` and `K = 2`, non-constant drift `b`, observation `h`,
costs `L` and `Φ`, compact stagewise control sets `U_k`, compactly supported uniform densities,
and strictly positive Cauchy densities) witnessing inhabitation of all core problem predicates,
and provides compiling Lean counterexamples for the four compiled-source discrepancies in
`gaslighting.tex` (arXiv:2304.01134v1).

## Main declarations

* `Papers.arxiv_2304_01134.unitUniformDensity`, `skewedUniformDensity`, `unif2Density`,
  `cauchyDensity`, `cauchyPerturbDensity`: benchmark 1D Lebesgue probability densities.
* `Papers.arxiv_2304_01134.cauchyWitnessSys`, `uniformWitnessSys`: non-degenerate 1D
  `ControlSystem`s witnessing `IsControlSystem`, `IsGaslightingEffort`, `IsGaslighterProblem`,
  `dmCost_eq_infoStateCost`, and `IsESSOn` for `K = 1` and `K = 2`.
* `Papers.arxiv_2304_01134.stagewiseExpectedDeviation_smul`,
  `erratum1_erratum2_cauchy_not_isESS_while_isESSOn`,
  `erratum1_uniform_not_isESS_while_isESSOn`: counterexamples to literal `IsESS` by homogeneity
  in `σ`.
* `Papers.arxiv_2304_01134.erratum2_uniform_stealthDivergence_diverges_while_isESSOn`:
  counterexample to Lemma 3 (`\eqref{eq:ESS sufficient condition}`) for compactly supported `φ`.
* `Papers.arxiv_2304_01134.erratum3_missing_i0_term_counterexample`,
  `erratum3_unif2_supportMass_ne_one`, `erratum3_cauchy_mul_inv_not_integrable`: counterexamples
  to Theorem 3.
* `Papers.arxiv_2304_01134.erratum5_estimation_skewed_counterexample`,
  `erratum5_estimation_strict_counterexample`: counterexamples to Theorem 5.

## Source correspondence

* Sections III and IV in `gaslighting.tex`
  (arXiv:2304.01134v1): `\label{def:ESS}`, `\eqref{eq:ESS sufficient condition}`, and
  `\label{thm:estimation}`.

## Formalization Notes

All four compiled-source discrepancies from Sections IV-A and IV-B of `gaslighting.tex`
(arXiv:2304.01134v1) are explicitly refuted on genuine systems in this module.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

namespace Papers.arxiv_2304_01134

noncomputable section

/-! ### 1D Euclidean-space helpers and canonical probability densities -/

/-- Embeds a scalar `r : ℝ` into the 1D Hilbert space `EuclideanSpace ℝ (Fin 1)`. -/
def euclid1 (r : ℝ) : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ r)

@[simp]
lemma euclid1_apply (r : ℝ) (i : Fin 1) : euclid1 r i = r := rfl

lemma continuous_euclid1 : Continuous euclid1 :=
  (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp (continuous_pi fun _ ↦ continuous_id)

lemma measurable_euclid1 : Measurable euclid1 := continuous_euclid1.measurable

/-- Canonical measurable equivalence between `EuclideanSpace ℝ (Fin 1)` and `ℝ`. -/
def euclid1Equiv : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

lemma volume_preserving_euclid1Equiv : MeasurePreserving euclid1Equiv volume volume :=
  (volume_preserving_funUnique (Fin 1) ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))

lemma integral_euclid1 (f : ℝ → ℝ) :
    ∫ x : EuclideanSpace ℝ (Fin 1), f (x 0) = ∫ r : ℝ, f r := by
  have heq : (fun x : EuclideanSpace ℝ (Fin 1) ↦ f (x 0)) = f ∘ euclid1Equiv := rfl
  rw [heq]; exact volume_preserving_euclid1Equiv.integral_comp euclid1Equiv.measurableEmbedding f

lemma integrable_euclid1_iff (f : ℝ → ℝ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ f (x 0)) volume ↔ Integrable f volume := by
  have heq : (fun x : EuclideanSpace ℝ (Fin 1) ↦ f (x 0)) = f ∘ euclid1Equiv := rfl
  rw [heq]
  exact volume_preserving_euclid1Equiv.integrable_comp_emb euclid1Equiv.measurableEmbedding

private lemma integral_mp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {e : α → β} (hmp : MeasurePreserving e μ ν)
    (g : β → ℝ) (hg : AEStronglyMeasurable g ν) :
    ∫ x, g (e x) ∂μ = ∫ y, g y ∂ν :=
  (integral_map hmp.measurable.aemeasurable (hmp.map_eq.symm ▸ hg)).symm.trans
    (by rw [hmp.map_eq])

private lemma measurePreserving_eval0 {α : Type*} [MeasurableSpace α] (μ : Measure α) :
    MeasurePreserving (fun x : Fin 1 → α ↦ x 0) (Measure.pi fun _ : Fin 1 ↦ μ) μ :=
  measurePreserving_funUnique μ (Fin 1)

/-- Lifts a 1D Lebesgue probability density `f : ℝ → ℝ` to `EuclideanSpace ℝ (Fin 1)`. -/
lemma isProbDensity_euclid1 {f : ℝ → ℝ} (hf : IsProbDensity f) :
    IsProbDensity (fun x : EuclideanSpace ℝ (Fin 1) ↦ f (x 0)) := by
  refine ⟨fun x ↦ hf.nonneg (x 0),
    hf.measurable.comp (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable,
    (integrable_euclid1_iff f).mpr hf.integrable, ?_⟩
  rw [integral_euclid1, hf.integral_eq_one]

/-- Coordinate-interval box `{u : EuclideanSpace ℝ (Fin 1) | u 0 ∈ Icc a b}` is compact. -/
lemma isCompact_euclid1_Icc (a b : ℝ) :
    IsCompact {u : EuclideanSpace ℝ (Fin 1) | u 0 ∈ Icc a b} := by
  let e : EuclideanSpace ℝ (Fin 1) ≃ₜ ℝ :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).toHomeomorph.trans
      (Homeomorph.funUnique (Fin 1) ℝ)
  exact e.isCompact_preimage.mpr isCompact_Icc

/-- Uniform probability density on `[-1 / 2, 1 / 2]`. -/
def unitUniformDensity : ℝ → ℝ := Set.indicator (Icc (-1 / 2 : ℝ) (1 / 2)) (fun _ ↦ (1 : ℝ))

lemma unitUniformDensity_of_mem {y : ℝ} (hy : y ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    unitUniformDensity y = 1 := Set.indicator_of_mem hy _

lemma unitUniformDensity_of_notMem {y : ℝ} (hy : y ∉ Icc (-1 / 2 : ℝ) (1 / 2)) :
    unitUniformDensity y = 0 := Set.indicator_of_notMem hy _

lemma unitUniformDensity_nonneg (y : ℝ) : 0 ≤ unitUniformDensity y :=
  Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y

lemma unitUniformDensity_le_one (y : ℝ) : unitUniformDensity y ≤ 1 := by
  by_cases hy : y ∈ Icc (-1 / 2 : ℝ) (1 / 2)
  · rw [unitUniformDensity_of_mem hy]
  · rw [unitUniformDensity_of_notMem hy]; norm_num

lemma unitUniformDensity_measurable : Measurable unitUniformDensity :=
  measurable_const.indicator measurableSet_Icc

lemma unitUniformDensity_ne_zero_iff (y : ℝ) :
    unitUniformDensity y ≠ 0 ↔ y ∈ Icc (-1 / 2 : ℝ) (1 / 2) := by
  by_cases hy : y ∈ Icc (-1 / 2 : ℝ) (1 / 2)
  · rw [unitUniformDensity_of_mem hy]; exact ⟨fun _ ↦ hy, fun _ ↦ one_ne_zero⟩
  · rw [unitUniformDensity_of_notMem hy]; exact ⟨fun h ↦ absurd rfl h, fun h ↦ absurd h hy⟩

lemma isProbDensity_unitUniformDensity : IsProbDensity unitUniformDensity := by
  refine ⟨unitUniformDensity_nonneg, unitUniformDensity_measurable, ?_, ?_⟩
  · refine (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const ?_)
    rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  · unfold unitUniformDensity
    rw [integral_indicator_const (1 : ℝ) measurableSet_Icc, smul_eq_mul, mul_one,
      Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]
    norm_num

lemma supportMass_unitUniformDensity : supportMass unitUniformDensity = 1 := by
  rw [supportMass_def]
  have hset : {y | unitUniformDensity y ≠ 0} = Icc (-1 / 2 : ℝ) (1 / 2) :=
    Set.ext unitUniformDensity_ne_zero_iff
  rw [hset, Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]
  norm_num

/-- Asymmetric piecewise-uniform density on `[-1 / 2, 1 / 2]`: `1 / 2` on `[-1 / 2, 0)` and
`3 / 2` on `[0, 1 / 2]`. -/
def skewedUniformDensity : ℝ → ℝ :=
  fun y ↦ if y ∈ Ico (-1 / 2 : ℝ) 0 then 1 / 2 else if y ∈ Icc (0 : ℝ) (1 / 2) then 3 / 2 else 0

lemma skewedUniformDensity_of_mem_left {y : ℝ} (hy : y ∈ Ico (-1 / 2 : ℝ) 0) :
    skewedUniformDensity y = 1 / 2 := by
  rw [skewedUniformDensity, ite_eq_left_iff]; exact fun h ↦ absurd hy h

lemma skewedUniformDensity_of_mem_right {y : ℝ} (hy : y ∈ Icc (0 : ℝ) (1 / 2)) :
    skewedUniformDensity y = 3 / 2 := by
  have h1 : y ∉ Ico (-1 / 2 : ℝ) 0 := fun h ↦ not_le_of_gt h.2 hy.1
  unfold skewedUniformDensity
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_left_iff.mpr fun h ↦ absurd hy h]

lemma skewedUniformDensity_of_notMem {y : ℝ} (hy : y ∉ Icc (-1 / 2 : ℝ) (1 / 2)) :
    skewedUniformDensity y = 0 := by
  have h1 : y ∉ Ico (-1 / 2 : ℝ) 0 := fun h ↦ hy ⟨h.1, by linarith [h.2]⟩
  have h2 : y ∉ Icc (0 : ℝ) (1 / 2) := fun h ↦ hy ⟨by linarith [h.1], h.2⟩
  unfold skewedUniformDensity
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_right_iff.mpr fun h ↦ absurd h h2]

private lemma piecewise_unif_integrable_and_integral (a b : ℝ) :
    Integrable ((Ico (-1 / 2 : ℝ) 0).indicator (fun _ ↦ a) +
        (Icc (0 : ℝ) (1 / 2)).indicator (fun _ ↦ b)) volume ∧
      ∫ y, ((Ico (-1 / 2 : ℝ) 0).indicator (fun _ ↦ a) +
        (Icc (0 : ℝ) (1 / 2)).indicator (fun _ ↦ b)) y = (a + b) / 2 := by
  have i1 : Integrable ((Ico (-1 / 2 : ℝ) 0).indicator (fun _ ↦ a)) volume :=
    (integrable_indicator_iff measurableSet_Ico).mpr
      (integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top))
  have i2 : Integrable ((Icc (0 : ℝ) (1 / 2)).indicator (fun _ ↦ b)) volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
  refine ⟨i1.add i2, ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add i1 i2, integral_indicator_const _ measurableSet_Ico,
    integral_indicator_const _ measurableSet_Icc, smul_eq_mul, smul_eq_mul, Measure.real_def,
    Measure.real_def, Real.volume_Ico, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num),
    ENNReal.toReal_ofReal (by norm_num)]
  ring

private lemma piecewise_unif_eq (a b : ℝ) (f : ℝ → ℝ)
    (hf1 : ∀ y ∈ Ico (-1 / 2 : ℝ) 0, f y = a) (hf2 : ∀ y ∈ Icc (0 : ℝ) (1 / 2), f y = b)
    (hf0 : ∀ y ∉ Icc (-1 / 2 : ℝ) (1 / 2), f y = 0) :
    f = (Ico (-1 / 2 : ℝ) 0).indicator (fun _ ↦ a) +
      (Icc (0 : ℝ) (1 / 2)).indicator (fun _ ↦ b) := by
  ext y; simp only [Pi.add_apply]
  by_cases h1 : y ∈ Ico (-1 / 2 : ℝ) 0
  · have h2 : y ∉ Icc (0 : ℝ) (1 / 2) := fun h ↦ not_le_of_gt h1.2 h.1
    rw [hf1 y h1, Set.indicator_of_mem h1, Set.indicator_of_notMem h2, add_zero]
  · by_cases h2 : y ∈ Icc (0 : ℝ) (1 / 2)
    · rw [hf2 y h2, Set.indicator_of_notMem h1, Set.indicator_of_mem h2, zero_add]
    · have hu : y ∉ Icc (-1 / 2 : ℝ) (1 / 2) := fun h ↦
        (lt_or_ge y 0).elim (fun hy ↦ h1 ⟨h.1, hy⟩) (fun hy ↦ h2 ⟨hy, h.2⟩)
      rw [hf0 y hu, Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, add_zero]

private lemma skewedUniformDensity_eq_add :
    skewedUniformDensity =
      (Ico (-1 / 2 : ℝ) 0).indicator (fun _ ↦ (1 / 2 : ℝ)) +
        (Icc (0 : ℝ) (1 / 2)).indicator (fun _ ↦ (3 / 2 : ℝ)) :=
  piecewise_unif_eq (1 / 2) (3 / 2) skewedUniformDensity (fun _ ↦ skewedUniformDensity_of_mem_left)
    (fun _ ↦ skewedUniformDensity_of_mem_right) (fun _ ↦ skewedUniformDensity_of_notMem)

lemma skewedUniformDensity_nonneg (y : ℝ) : 0 ≤ skewedUniformDensity y := by
  unfold skewedUniformDensity; split_ifs <;> norm_num

lemma skewedUniformDensity_measurable : Measurable skewedUniformDensity := by
  rw [skewedUniformDensity_eq_add]
  exact (measurable_const.indicator measurableSet_Ico).add
    (measurable_const.indicator measurableSet_Icc)

lemma isProbDensity_skewedUniformDensity : IsProbDensity skewedUniformDensity := by
  refine ⟨skewedUniformDensity_nonneg, skewedUniformDensity_measurable, ?_, ?_⟩
  · rw [skewedUniformDensity_eq_add]; exact (piecewise_unif_integrable_and_integral _ _).1
  · rw [skewedUniformDensity_eq_add, (piecewise_unif_integrable_and_integral _ _).2]; norm_num

lemma skewedUniformDensity_ne_unitUniformDensity :
    skewedUniformDensity ≠ unitUniformDensity := by
  intro h; have h0 := congrFun h 0
  rw [skewedUniformDensity_of_mem_right ⟨le_rfl, by norm_num⟩,
    unitUniformDensity_of_mem ⟨by norm_num, by norm_num⟩] at h0
  norm_num at h0

private lemma unitUniform_mul_obsInvDeviation_skewed_eq :
    (fun y ↦ unitUniformDensity y * obsInvDeviation skewedUniformDensity unitUniformDensity y) =
      (Ico (-1 / 2 : ℝ) 0).indicator (fun _ ↦ (1 : ℝ)) +
        (Icc (0 : ℝ) (1 / 2)).indicator (fun _ ↦ (1 / 3 : ℝ)) := by
  refine piecewise_unif_eq 1 (1 / 3) _ (fun y h1 ↦ ?_) (fun y h2 ↦ ?_) (fun y hu ↦ ?_)
  · rw [obsInvDeviation_def, unitUniformDensity_of_mem ⟨h1.1, by linarith [h1.2]⟩,
      skewedUniformDensity_of_mem_left h1]; norm_num
  · rw [obsInvDeviation_def, unitUniformDensity_of_mem ⟨by linarith [h2.1], h2.2⟩,
      skewedUniformDensity_of_mem_right h2]; norm_num
  · rw [unitUniformDensity_of_notMem hu, zero_mul]

lemma integrable_unitUniform_mul_obsInvDeviation_skewed :
    Integrable (fun y ↦ unitUniformDensity y *
      obsInvDeviation skewedUniformDensity unitUniformDensity y) volume := by
  rw [unitUniform_mul_obsInvDeviation_skewed_eq]
  exact (piecewise_unif_integrable_and_integral _ _).1

lemma integral_unitUniform_mul_obsInvDeviation_skewed :
    ∫ y, unitUniformDensity y * obsInvDeviation skewedUniformDensity unitUniformDensity y =
      2 / 3 := by
  rw [unitUniform_mul_obsInvDeviation_skewed_eq, (piecewise_unif_integrable_and_integral _ _).2]
  norm_num

lemma integral_unitUniform_mul_div_skewed :
    ∫ y, unitUniformDensity y * (unitUniformDensity y / skewedUniformDensity y) = 4 / 3 := by
  have heq : (fun y ↦ unitUniformDensity y * (unitUniformDensity y / skewedUniformDensity y)) =
      (Ico (-1 / 2 : ℝ) 0).indicator (fun _ ↦ (2 : ℝ)) +
        (Icc (0 : ℝ) (1 / 2)).indicator (fun _ ↦ (2 / 3 : ℝ)) := by
    refine piecewise_unif_eq 2 (2 / 3) _ (fun y h1 ↦ ?_) (fun y h2 ↦ ?_) (fun y hu ↦ ?_)
    · rw [unitUniformDensity_of_mem ⟨h1.1, by linarith [h1.2]⟩,
        skewedUniformDensity_of_mem_left h1]; norm_num
    · rw [unitUniformDensity_of_mem ⟨by linarith [h2.1], h2.2⟩,
        skewedUniformDensity_of_mem_right h2]; norm_num
    · rw [unitUniformDensity_of_notMem hu, zero_mul]
  rw [heq, (piecewise_unif_integrable_and_integral _ _).2]; norm_num

/-- Uniform probability density on `[-1, 1]` (`supportMass = 2`). -/
def unif2Density : ℝ → ℝ := Set.indicator (Icc (-1 : ℝ) 1) (fun _ ↦ (1 / 2 : ℝ))

lemma isProbDensity_unif2Density : IsProbDensity unif2Density := by
  refine ⟨fun y ↦ Set.indicator_nonneg (fun _ _ ↦ by norm_num) y,
    measurable_const.indicator measurableSet_Icc, ?_, ?_⟩
  · refine (integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
  · unfold unif2Density; rw [integral_indicator_const _ measurableSet_Icc, smul_eq_mul,
      Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]; norm_num

lemma supportMass_unif2Density : supportMass unif2Density = 2 := by
  rw [supportMass_def]
  have hset : {y | unif2Density y ≠ 0} = Icc (-1 : ℝ) 1 := by
    ext y; change unif2Density y ≠ 0 ↔ y ∈ Icc (-1 : ℝ) 1; unfold unif2Density
    by_cases hy : y ∈ Icc (-1 : ℝ) 1
    · rw [Set.indicator_of_mem hy]; exact ⟨fun _ ↦ hy, fun _ ↦ by norm_num⟩
    · rw [Set.indicator_of_notMem hy]; exact ⟨fun h ↦ absurd rfl h, fun h ↦ absurd h hy⟩
  rw [hset, Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]; norm_num

/-- Standard Cauchy probability density `y ↦ (π * (1 + y^2))⁻¹`, strictly positive everywhere. -/
def cauchyDensity : ℝ → ℝ := fun y ↦ (Real.pi * (1 + y ^ 2))⁻¹

lemma cauchyDensity_pos (y : ℝ) : 0 < cauchyDensity y := by unfold cauchyDensity; positivity

lemma cauchyDensity_nonneg (y : ℝ) : 0 ≤ cauchyDensity y := (cauchyDensity_pos y).le

lemma cauchyDensity_le (y : ℝ) : cauchyDensity y ≤ Real.pi⁻¹ := by
  unfold cauchyDensity; rw [mul_inv_rev, mul_comm]
  have h1 : (1 + y ^ 2)⁻¹ ≤ (1 : ℝ) := inv_le_one_of_one_le₀ (by linarith [sq_nonneg y])
  simpa using mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr Real.pi_pos.le)

lemma cauchyDensity_continuous : Continuous cauchyDensity := by
  unfold cauchyDensity
  exact Continuous.inv₀ (continuous_const.mul (continuous_const.add (continuous_pow 2)))
    fun _ ↦ by positivity

lemma cauchyDensity_measurable : Measurable cauchyDensity := cauchyDensity_continuous.measurable

lemma isProbDensity_cauchyDensity : IsProbDensity cauchyDensity := by
  have heq : cauchyDensity = fun y ↦ Real.pi⁻¹ * (1 + y ^ 2)⁻¹ := by
    ext y; simp [cauchyDensity, mul_inv_rev, mul_comm]
  refine ⟨cauchyDensity_nonneg, cauchyDensity_measurable,
    heq ▸ integrable_inv_one_add_sq.const_mul Real.pi⁻¹, ?_⟩
  rw [heq, integral_const_mul, integral_univ_inv_one_add_sq, inv_mul_cancel₀ Real.pi_ne_zero]

lemma integral_Icc_cauchyDensity : ∫ y in Icc (-1 : ℝ) 1, cauchyDensity y = 1 / 2 := by
  have heq : cauchyDensity = fun y ↦ Real.pi⁻¹ * (1 + y ^ 2)⁻¹ := by
    ext y; simp [cauchyDensity, mul_inv_rev, mul_comm]
  rw [heq, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num),
    intervalIntegral.integral_const_mul, integral_inv_one_add_sq, Real.arctan_neg,
    Real.arctan_one]
  field_simp; ring

/-- Strictly positive perturbation of `cauchyDensity`, replacing it with `1 / 4` on `[-1, 1]`. -/
def cauchyPerturbDensity : ℝ → ℝ :=
  fun y ↦ if y ∈ Icc (-1 : ℝ) 1 then (1 / 4 : ℝ) else cauchyDensity y

lemma cauchyPerturbDensity_of_mem {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) :
    cauchyPerturbDensity y = 1 / 4 := by
  rw [cauchyPerturbDensity, ite_eq_left_iff]; exact fun h ↦ absurd hy h

lemma cauchyPerturbDensity_of_notMem {y : ℝ} (hy : y ∉ Icc (-1 : ℝ) 1) :
    cauchyPerturbDensity y = cauchyDensity y := by
  rw [cauchyPerturbDensity, ite_eq_right_iff]; exact fun h ↦ absurd h hy

lemma cauchyPerturbDensity_pos (y : ℝ) : 0 < cauchyPerturbDensity y := by
  unfold cauchyPerturbDensity; split_ifs
  · norm_num
  · exact cauchyDensity_pos y

lemma cauchyPerturbDensity_nonneg (y : ℝ) : 0 ≤ cauchyPerturbDensity y :=
  (cauchyPerturbDensity_pos y).le

lemma cauchyPerturbDensity_measurable : Measurable cauchyPerturbDensity :=
  Measurable.ite measurableSet_Icc measurable_const cauchyDensity_measurable

lemma cauchyPerturbDensity_ne_cauchyDensity : cauchyPerturbDensity ≠ cauchyDensity := by
  intro h; have h0 := congrFun h 0
  rw [cauchyPerturbDensity_of_mem ⟨by norm_num, by norm_num⟩] at h0
  have hr : cauchyDensity 0 = Real.pi⁻¹ := by simp [cauchyDensity]
  rw [hr] at h0
  have hpi : Real.pi = 4 := by simpa using (congrArg Inv.inv h0).symm
  linarith [Real.pi_lt_four]

private lemma setIntegral_Icc_const (a b c : ℝ) (hab : a ≤ b) :
    ∫ _ in Icc a b, c = c * (b - a) := by
  rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
    ENNReal.toReal_ofReal (by linarith), mul_comm]

lemma isProbDensity_cauchyPerturbDensity : IsProbDensity cauchyPerturbDensity := by
  have heq : cauchyPerturbDensity =
      fun y ↦ cauchyDensity y +
        (Icc (-1 : ℝ) 1).indicator (fun v ↦ 1 / 4 - cauchyDensity v) y := by
    ext y; by_cases hy : y ∈ Icc (-1 : ℝ) 1
    · rw [cauchyPerturbDensity_of_mem hy, Set.indicator_of_mem hy]; ring
    · rw [cauchyPerturbDensity_of_notMem hy, Set.indicator_of_notMem hy, add_zero]
  have hint_ind :
      Integrable ((Icc (-1 : ℝ) 1).indicator (fun v ↦ 1 / 4 - cauchyDensity v)) volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      ((continuous_const.sub cauchyDensity_continuous).continuousOn.integrableOn_Icc)
  refine ⟨cauchyPerturbDensity_nonneg, cauchyPerturbDensity_measurable,
    heq ▸ isProbDensity_cauchyDensity.integrable.add hint_ind, ?_⟩
  rw [heq, integral_add isProbDensity_cauchyDensity.integrable hint_ind,
    isProbDensity_cauchyDensity.integral_eq_one, integral_indicator measurableSet_Icc,
    integral_sub (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
      cauchyDensity_continuous.continuousOn.integrableOn_Icc,
    setIntegral_Icc_const (-1) 1 (1 / 4) (by norm_num), integral_Icc_cauchyDensity]
  norm_num

private lemma cauchy_stealthDivergence_eq_indicator :
    (fun y ↦ |cauchyDensity y / cauchyPerturbDensity y - 1|) =
      (Icc (-1 : ℝ) 1).indicator (fun y ↦ |4 * cauchyDensity y - 1|) := by
  ext y; by_cases hy : y ∈ Icc (-1 : ℝ) 1
  · rw [cauchyPerturbDensity_of_mem hy, Set.indicator_of_mem hy]; ring_nf
  · rw [cauchyPerturbDensity_of_notMem hy, Set.indicator_of_notMem hy,
      div_self (cauchyDensity_pos y).ne', sub_self, abs_zero]

lemma integrable_stealthDivergence_cauchyPerturb :
    Integrable (fun y ↦ |cauchyDensity y / cauchyPerturbDensity y - 1|) volume := by
  rw [cauchy_stealthDivergence_eq_indicator]
  exact (integrable_indicator_iff measurableSet_Icc).mpr ((continuous_abs.comp
    ((continuous_const.mul cauchyDensity_continuous).sub
      continuous_const)).continuousOn.integrableOn_Icc)

lemma stealthDivergence_cauchyPerturb_le_two :
    stealthDivergence cauchyDensity cauchyPerturbDensity ≤ 2 := by
  rw [stealthDivergence_def, cauchy_stealthDivergence_eq_indicator,
    integral_indicator measurableSet_Icc]
  have hint_lhs : IntegrableOn (fun y ↦ |4 * cauchyDensity y - 1|) (Icc (-1 : ℝ) 1) volume :=
    (continuous_abs.comp ((continuous_const.mul cauchyDensity_continuous).sub
      continuous_const)).continuousOn.integrableOn_Icc
  have hle : ∀ y ∈ Icc (-1 : ℝ) 1, |4 * cauchyDensity y - 1| ≤ 1 := fun y _ ↦ by
    have h0 : 0 ≤ 4 * cauchyDensity y := mul_nonneg (by norm_num) (cauchyDensity_nonneg y)
    have hpi : Real.pi⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.pi_gt_three])
    have h2 : 4 * cauchyDensity y ≤ 2 := by
      linarith [mul_le_mul_of_nonneg_left (cauchyDensity_le y) (by norm_num : (0 : ℝ) ≤ 4)]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  calc
    ∫ y in Icc (-1 : ℝ) 1, |4 * cauchyDensity y - 1|
      ≤ ∫ _ in Icc (-1 : ℝ) 1, (1 : ℝ) := setIntegral_mono_on hint_lhs
        (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
        measurableSet_Icc hle
    _ = 2 := by rw [setIntegral_Icc_const (-1) 1 1 (by norm_num)]; norm_num

/-! ### Part (A): Non-degenerate intended-domain witnesses -/

/-- Non-degenerate 1D Cauchy stochastic control system with non-constant `b`, `h`, `L`, `Φ` and
stage-dependent compact control sets `U_k`. -/
def cauchyWitnessSys (K : ℕ) : ControlSystem 1 1 K where
  b := fun x u ↦ x + u
  h := fun x ↦ x 0
  L := fun x u ↦ (1 + (x 0) ^ 2 + (u 0) ^ 2)⁻¹
  Φ := fun z ↦ (1 + (z 0) ^ 2)⁻¹
  μ := 1
  ρ := fun x ↦ cauchyDensity (x 0)
  ψ := fun w ↦ cauchyDensity (w 0)
  φ := cauchyDensity
  U := fun k ↦ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) ((k.1 : ℝ) + 1)

/-- Non-degenerate 1D Uniform[-1/2, 1/2] stochastic control system with non-constant `b`, `h`, `L`,
`Φ` and stage-dependent compact control sets `U_k`. -/
def uniformWitnessSys (K : ℕ) : ControlSystem 1 1 K where
  b := fun x u ↦ x + u
  h := fun x ↦ x 0
  L := fun x u ↦ (1 + (x 0) ^ 2 + (u 0) ^ 2)⁻¹
  Φ := fun z ↦ (1 + (z 0) ^ 2)⁻¹
  μ := 1
  ρ := fun x ↦ unitUniformDensity (x 0)
  ψ := fun w ↦ unitUniformDensity (w 0)
  φ := unitUniformDensity
  U := fun k ↦ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) ((k.1 : ℝ) + 1)

private lemma measurable_witness_b :
    Measurable (Function.uncurry (fun x u : EuclideanSpace ℝ (Fin 1) ↦ x + u)) :=
  (continuous_fst.add continuous_snd).measurable

private lemma measurable_witness_h :
    Measurable (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
  (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable

private lemma measurable_witness_L :
    Measurable (Function.uncurry
      (fun x u : EuclideanSpace ℝ (Fin 1) ↦ (1 + (x 0) ^ 2 + (u 0) ^ 2)⁻¹)) := by
  have hx : Continuous (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ p.1 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp continuous_fst
  have hu : Continuous (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ p.2 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp continuous_snd
  exact (Continuous.inv₀ ((continuous_const.add (hx.pow 2)).add (hu.pow 2))
    fun p ↦ ne_of_gt (by dsimp; linarith [sq_nonneg (p.1 0), sq_nonneg (p.2 0)])).measurable

private lemma measurable_witness_Phi :
    Measurable (fun z : EuclideanSpace ℝ (Fin 1) ↦ (1 + (z 0) ^ 2)⁻¹) := by
  have hz : Continuous (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) :=
    PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0
  exact (Continuous.inv₀ (continuous_const.add (hz.pow 2))
    fun z ↦ ne_of_gt (by dsimp; linarith [sq_nonneg (z 0)])).measurable

lemma isControlSystem_cauchyWitnessSys (K : ℕ) : IsControlSystem (cauchyWitnessSys K) :=
  ⟨zero_lt_one, isProbDensity_euclid1 isProbDensity_cauchyDensity,
    isProbDensity_euclid1 isProbDensity_cauchyDensity, isProbDensity_cauchyDensity,
    fun k ↦ isCompact_closedBall 0 ((k.1 : ℝ) + 1), measurable_witness_b, measurable_witness_h,
    measurable_witness_L, measurable_witness_Phi⟩

lemma isControlSystem_uniformWitnessSys (K : ℕ) : IsControlSystem (uniformWitnessSys K) :=
  ⟨zero_lt_one, isProbDensity_euclid1 isProbDensity_unitUniformDensity,
    isProbDensity_euclid1 isProbDensity_unitUniformDensity, isProbDensity_unitUniformDensity,
    fun k ↦ isCompact_closedBall 0 ((k.1 : ℝ) + 1), measurable_witness_b, measurable_witness_h,
    measurable_witness_L, measurable_witness_Phi⟩

lemma cauchyWitnessSys_nonconstant_components (K : ℕ) :
    (cauchyWitnessSys K).b 0 (euclid1 1) ≠ (cauchyWitnessSys K).b 0 0 ∧
      (cauchyWitnessSys K).h (euclid1 1) ≠ (cauchyWitnessSys K).h 0 ∧
      (cauchyWitnessSys K).L 0 (euclid1 1) ≠ (cauchyWitnessSys K).L 0 0 ∧
      (cauchyWitnessSys K).Φ (euclid1 1) ≠ (cauchyWitnessSys K).Φ 0 := by
  refine ⟨fun h ↦ ?_, by simp [cauchyWitnessSys, euclid1],
    by simp [cauchyWitnessSys, euclid1], by simp [cauchyWitnessSys, euclid1]⟩
  have h0 := congrFun (congrArg WithLp.ofLp h) 0; simp [cauchyWitnessSys, euclid1] at h0

lemma cauchyWitnessSys_exp_L_le (K : ℕ) (x u : EuclideanSpace ℝ (Fin 1)) :
    Real.exp ((cauchyWitnessSys K).μ * (cauchyWitnessSys K).L x u) ≤ Real.exp 1 := by
  simp only [cauchyWitnessSys, one_mul, Real.exp_le_exp]
  exact inv_le_one_of_one_le₀ (by linarith [sq_nonneg (x 0), sq_nonneg (u 0)])

lemma cauchyWitnessSys_exp_Phi_le (K : ℕ) (z : EuclideanSpace ℝ (Fin 1)) :
    Real.exp ((cauchyWitnessSys K).μ * (cauchyWitnessSys K).Φ z) ≤ Real.exp 1 := by
  simp only [cauchyWitnessSys, one_mul, Real.exp_le_exp]
  exact inv_le_one_of_one_le₀ (by linarith [sq_nonneg (z 0)])

lemma uniformWitnessSys_exp_L_le (K : ℕ) (x u : EuclideanSpace ℝ (Fin 1)) :
    Real.exp ((uniformWitnessSys K).μ * (uniformWitnessSys K).L x u) ≤ Real.exp 1 :=
  cauchyWitnessSys_exp_L_le K x u

/-- Non-constant causal observation-feedback control policy `u_k(y_{0..k-1}) = sin(∑ y_i)`. -/
def sinSumControl (K : ℕ) : CausalControl 1 K := fun _ hist ↦ euclid1 (Real.sin (∑ i, hist i))

lemma isAdmissibleControl_sinSumControl_cauchy (K : ℕ) :
    IsAdmissibleControl (cauchyWitnessSys K) (sinSumControl K) := by
  rw [isAdmissibleControl_iff]; intro k
  refine ⟨measurable_euclid1.comp (Real.continuous_sin.measurable.comp
      (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i)), fun hist ↦ ?_⟩
  simp only [cauchyWitnessSys, sinSumControl, Metric.mem_closedBall, dist_zero_right]
  rw [EuclideanSpace.norm_eq, Finset.univ_unique, Finset.sum_singleton, Real.norm_eq_abs,
    Real.sqrt_sq (abs_nonneg _)]
  exact (Real.abs_sin_le_one _).trans (by linarith [Nat.cast_nonneg (α := ℝ) k.1])

/-- Gaslighter problem with non-constant terminal cost `Γ(x) = (1 + (x 0)^2)⁻¹` and `φ`-weighted
reciprocal design cost `H`. -/
def nonconstGaslighterProblem (φ : ℝ → ℝ) : GaslighterProblem 1 where
  Γ := fun x ↦ (1 + (x 0) ^ 2)⁻¹
  H := fun φ' ↦ ∫ y, φ y * obsInvDeviation φ' φ y

lemma isGaslighterProblem_nonconst (K : ℕ) (sys : ControlSystem 1 1 K)
    (hφ : sys.φ = unitUniformDensity ∨ sys.φ = cauchyDensity) :
    IsGaslighterProblem sys (nonconstGaslighterProblem sys.φ) := by
  rw [isGaslighterProblem_iff]; refine ⟨measurable_witness_Phi, fun φo _ ↦ ?_, ?_⟩
  · dsimp only [nonconstGaslighterProblem]
    refine integral_nonneg fun y ↦ mul_nonneg ?_ (obsInvDeviation_nonneg _ _ y)
    rcases hφ with heq | heq <;> rw [heq]
    · exact unitUniformDensity_nonneg y
    · exact cauchyDensity_nonneg y
  · dsimp only [nonconstGaslighterProblem]
    rw [show (fun y ↦ sys.φ y * obsInvDeviation sys.φ sys.φ y) = fun _ ↦ (0 : ℝ) from
      funext fun y ↦ by simp [obsInvDeviation_def], integral_zero]

lemma isGaslightingEffort_cauchyPerturb (K : ℕ) :
    IsGaslightingEffort (fun _ : Fin K ↦ cauchyPerturbDensity) :=
  fun _ ↦ isProbDensity_cauchyPerturbDensity

lemma isGaslightingEffort_skewedUniform (K : ℕ) :
    IsGaslightingEffort (fun _ : Fin K ↦ skewedUniformDensity) :=
  fun _ ↦ isProbDensity_skewedUniformDensity

/-- Non-degenerate `K = 1` witness for `dmCost_eq_infoStateCost` on `cauchyWitnessSys 1`. -/
theorem dmCost_eq_infoStateCost_cauchy_K1 :
    dmCost (cauchyWitnessSys 1) (sinSumControl 1) =
      infoStateCost (cauchyWitnessSys 1) (sinSumControl 1) :=
  dmCost_eq_infoStateCost _ _ (isControlSystem_cauchyWitnessSys 1)
    (fun k ↦ ((isAdmissibleControl_iff _ _).mp (isAdmissibleControl_sinSumControl_cauchy 1) k).1)
    (fun _ y hy ↦ absurd hy (cauchyDensity_pos y).ne')
    cauchyDensity_le (cauchyWitnessSys_exp_L_le 1) (cauchyWitnessSys_exp_Phi_le 1)

/-- Non-degenerate `K = 2` witness for `dmCost_eq_infoStateCost` on `cauchyWitnessSys 2`. -/
theorem dmCost_eq_infoStateCost_cauchy_K2 :
    dmCost (cauchyWitnessSys 2) (sinSumControl 2) =
      infoStateCost (cauchyWitnessSys 2) (sinSumControl 2) :=
  dmCost_eq_infoStateCost _ _ (isControlSystem_cauchyWitnessSys 2)
    (fun k ↦ ((isAdmissibleControl_iff _ _).mp (isAdmissibleControl_sinSumControl_cauchy 2) k).1)
    (fun _ y hy ↦ absurd hy (cauchyDensity_pos y).ne')
    cauchyDensity_le (cauchyWitnessSys_exp_L_le 2) (cauchyWitnessSys_exp_Phi_le 2)

/-- Non-degenerate `IsESSOn` witness on `cauchyWitnessSys 1` and `cauchyWitnessSys 2`. -/
theorem isESSOn_cauchyWitness (K : ℕ) (k : Fin K) :
    IsESSOn (cauchyWitnessSys K) k cauchyPerturbDensity 1 (2 * Real.pi⁻¹ * Real.exp 1) := by
  refine essOn_of_stealthDivergence_le (cauchyWitnessSys K) (isControlSystem_cauchyWitnessSys K)
    k cauchyPerturbDensity_nonneg (fun y hy ↦ absurd hy (cauchyPerturbDensity_pos y).ne')
    cauchyDensity_le (cauchyWitnessSys_exp_L_le K) zero_lt_one (by positivity)
    integrable_stealthDivergence_cauchyPerturb ?_
  rw [show 2 * Real.pi⁻¹ * Real.exp 1 / (Real.pi⁻¹ * Real.exp 1 * 1) = 2 by
    field_simp [Real.pi_ne_zero]]; exact stealthDivergence_cauchyPerturb_le_two

/-- Non-degenerate `IsESSOn` witness on `uniformWitnessSys 1` and `uniformWitnessSys 2`. -/
theorem isESSOn_uniformWitness (K : ℕ) (k : Fin K) :
    IsESSOn (uniformWitnessSys K) k skewedUniformDensity 1 (Real.exp 1) := by
  refine essOn_of_integral_obsInvDeviation_le (uniformWitnessSys K)
    (isControlSystem_uniformWitnessSys K) k skewedUniformDensity_nonneg
    unitUniformDensity_le_one (uniformWitnessSys_exp_L_le K) zero_lt_one (Real.exp_pos 1)
    integrable_unitUniform_mul_obsInvDeviation_skewed ?_
  simp only [uniformWitnessSys, one_mul, mul_one, div_self (Real.exp_pos 1).ne']
  rw [integral_unitUniform_mul_obsInvDeviation_skewed]; norm_num

/-! ### Part (B) — Unbounded ESS and divergence sufficient-condition counterexamples -/

/-- `stagewiseExpectedDeviation` is homogeneous in the information state `σ` of degree `1`,
refuting boundedness of the supremum over all `σ ∈ L¹(ℝⁿ)` whenever any `(u, σ)` gives a
strictly positive expected deviation. -/
theorem stagewiseExpectedDeviation_smul {n m K : ℕ} (sys : ControlSystem n m K)
    (φo : ℝ → ℝ) (u : EuclideanSpace ℝ (Fin m)) (c : ℝ)
    (σ : EuclideanSpace ℝ (Fin n) → ℝ) :
    stagewiseExpectedDeviation sys φo u (fun ξ ↦ c * σ ξ) =
      |c| * stagewiseExpectedDeviation sys φo u σ := by
  have hg : ∀ y z, gaslightUpdate sys φo u y (fun ξ ↦ c * σ ξ) z =
      c * gaslightUpdate sys φo u y σ z := fun y z ↦ by
    simp only [gaslightUpdate_def]; rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun ξ ↦ by ring)
  have hu : ∀ y z, infoStateUpdate sys u y (fun ξ ↦ c * σ ξ) z =
      c * infoStateUpdate sys u y σ z := fun y z ↦ by
    simp only [infoStateUpdate_def]; rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun ξ ↦ by ring)
  have hd : ∀ y, infoStateDist (gaslightUpdate sys φo u y (fun ξ ↦ c * σ ξ))
        (infoStateUpdate sys u y (fun ξ ↦ c * σ ξ)) =
      |c| * infoStateDist (gaslightUpdate sys φo u y σ) (infoStateUpdate sys u y σ) := fun y ↦ by
    simp only [infoStateDist_def, hg, hu]; rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_); dsimp only; rw [← mul_sub, abs_mul]
  simp only [stagewiseExpectedDeviation_def, hd]; rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun y ↦ by ring)

/-- Any system with a stage control `u ∈ U_k` and measurable integrable `σ` achieving strictly
positive `stagewiseExpectedDeviation` violates literal `IsESS sys k φo s` for every `s : ℝ`. -/
theorem not_isESS_of_pos_stagewiseExpectedDeviation {n m K : ℕ} (sys : ControlSystem n m K)
    (k : Fin K) (φo : ℝ → ℝ) {u : EuclideanSpace ℝ (Fin m)} (hu : u ∈ sys.U k)
    {σ : EuclideanSpace ℝ (Fin n) → ℝ} (hσ_meas : Measurable σ) (hσ_int : Integrable σ volume)
    (hpos : 0 < stagewiseExpectedDeviation sys φo u σ) (s : ℝ) :
    ¬ IsESS sys k φo s := by
  rw [isESS_iff]; rintro ⟨_, hbound⟩
  let c := (s + 1) / stagewiseExpectedDeviation sys φo u σ
  have hc_pos : 0 < c := div_pos (by linarith) hpos
  have hle := hbound u hu (fun ξ ↦ c * σ ξ) (measurable_const.mul hσ_meas) (hσ_int.const_mul c)
  rw [stagewiseExpectedDeviation_smul, abs_of_pos hc_pos, div_mul_cancel₀ _ hpos.ne'] at hle
  linarith

private lemma lintegral_psi_sub_mul_const_eq {n : ℕ} (ψ : EuclideanSpace ℝ (Fin n) → ℝ)
    (hψ : IsProbDensity ψ) (v : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    ∫⁻ z, ENNReal.ofReal (ψ (z - v)) * ENNReal.ofReal c ∂volume = ENNReal.ofReal c := by
  have hmψ : Measurable (fun z : EuclideanSpace ℝ (Fin n) ↦ ENNReal.ofReal (ψ (z - v))) :=
    (hψ.measurable.comp (measurable_sub_const v)).ennreal_ofReal
  have hs : ∫⁻ z, ENNReal.ofReal (ψ (z - v)) ∂volume = ∫⁻ w, ENNReal.ofReal (ψ w) ∂volume := by
    simpa [sub_eq_add_neg] using lintegral_add_right_eq_self (fun w ↦ ENNReal.ofReal (ψ w)) (-v)
  rw [lintegral_mul_const _ hmψ, hs,
    ← ofReal_integral_eq_lintegral_ofReal hψ.integrable (ae_of_all _ hψ.nonneg),
    hψ.integral_eq_one, ENNReal.ofReal_one, one_mul]

private lemma integrable_prod_infoStateKernel_nonneg {n m K : ℕ} (sys : ControlSystem n m K)
    (hsys : IsControlSystem sys) {φHat l : ℝ} (hφHat : ∀ v, sys.φ v ≤ φHat)
    (hl : ∀ x v, Real.exp (sys.μ * sys.L x v) ≤ l)
    (u : EuclideanSpace ℝ (Fin m)) (y : ℝ) {σ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hσ_nn : ∀ ξ, 0 ≤ σ ξ) (hσ_meas : Measurable σ) (hσ_int : Integrable σ volume) :
    Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      infoStateKernel sys u y p.1 p.2 * σ p.2) (volume.prod volume) := by
  have hm : Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      infoStateKernel sys u y p.1 p.2 * σ p.2) := by
    simp only [infoStateKernel_def]
    exact (((hsys.2.2.1.measurable.comp (measurable_fst.sub
      (hsys.2.2.2.2.2.1.comp (measurable_snd.prodMk measurable_const)))).mul
      ((measurable_const.mul (hsys.2.2.2.2.2.2.2.1.comp
        (measurable_snd.prodMk measurable_const))).exp)).mul
      (hsys.2.2.2.1.measurable.comp (measurable_const.sub
        (hsys.2.2.2.2.2.2.1.comp measurable_snd)))).mul (hσ_meas.comp measurable_snd)
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ hm.eNorm.aemeasurable,
    lintegral_lintegral_swap hm.eNorm.aemeasurable]
  have hinner : ∀ ξ, ∫⁻ z, ‖infoStateKernel sys u y z ξ * σ ξ‖ₑ ∂volume =
      ENNReal.ofReal (infoStateKernelMarginal sys u y ξ * σ ξ) := fun ξ ↦ by
    have hfac : (fun z ↦ ‖infoStateKernel sys u y z ξ * σ ξ‖ₑ) =
        fun z ↦ ENNReal.ofReal (sys.ψ (z - sys.b ξ u)) *
          ENNReal.ofReal (infoStateKernelMarginal sys u y ξ * σ ξ) := funext fun z ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg
        (infoStateKernel_nonneg sys hsys.2.2.1.nonneg hsys.2.2.2.1.nonneg u y z ξ) (hσ_nn ξ))]
      simp only [infoStateKernel_def, infoStateKernelMarginal_def]
      rw [← ENNReal.ofReal_mul (hsys.2.2.1.nonneg _)]; congr 1; ring
    rw [hfac, lintegral_psi_sub_mul_const_eq sys.ψ hsys.2.2.1 _ _]
  simp_rw [hinner]
  have hl_nn : 0 ≤ l := le_trans (Real.exp_pos _).le (hl 0 0)
  have hφHat_nn : 0 ≤ φHat := le_trans (hsys.2.2.2.1.nonneg 0) (hφHat 0)
  have hle : ∀ ξ, ENNReal.ofReal (infoStateKernelMarginal sys u y ξ * σ ξ) ≤
      ENNReal.ofReal (φHat * l) * ENNReal.ofReal (σ ξ) := fun ξ ↦ by
    rw [← ENNReal.ofReal_mul (mul_nonneg hφHat_nn hl_nn)]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (hσ_nn ξ))
    rw [infoStateKernelMarginal_def, mul_comm φHat l]
    exact mul_le_mul (hl ξ u) (hφHat _) (hsys.2.2.2.1.nonneg _) hl_nn
  calc
    ∫⁻ ξ, ENNReal.ofReal (infoStateKernelMarginal sys u y ξ * σ ξ) ∂volume
      ≤ ∫⁻ ξ, ENNReal.ofReal (φHat * l) * ENNReal.ofReal (σ ξ) ∂volume := lintegral_mono hle
    _ = ENNReal.ofReal (φHat * l) * ∫⁻ ξ, ENNReal.ofReal (σ ξ) ∂volume :=
        lintegral_const_mul _ hσ_meas.ennreal_ofReal
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by
        rw [← ofReal_integral_eq_lintegral_ofReal hσ_int (ae_of_all _ hσ_nn)]
        exact ENNReal.ofReal_lt_top)

private lemma infoStateDist_gaslight_nonneg_eq {n m K : ℕ} (sys : ControlSystem n m K)
    (hsys : IsControlSystem sys) {φHat l : ℝ} (hφHat : ∀ v, sys.φ v ≤ φHat)
    (hl : ∀ x v, Real.exp (sys.μ * sys.L x v) ≤ l) (φo : ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin m)) (y : ℝ) {σ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hσ_nn : ∀ ξ, 0 ≤ σ ξ) (hσ_meas : Measurable σ) (hσ_int : Integrable σ volume) :
    infoStateDist (gaslightUpdate sys φo u y σ) (infoStateUpdate sys u y σ) =
      obsInvDeviation φo sys.φ y * ∫ ξ, infoStateKernelMarginal sys u y ξ * σ ξ := by
  rw [infoStateDist_def, obsInvDeviation_def]
  have heq : (fun z ↦ |gaslightUpdate sys φo u y σ z - infoStateUpdate sys u y σ z|) =
      fun z ↦ |(φo y)⁻¹ - (sys.φ y)⁻¹| * ∫ ξ, infoStateKernel sys u y z ξ * σ ξ := by
    ext z
    rw [gaslightUpdate_eq_div_kernel, infoStateUpdate_eq_div_kernel, ← sub_mul, abs_mul,
      abs_of_nonneg (integral_nonneg fun ξ ↦ mul_nonneg
        (infoStateKernel_nonneg sys hsys.2.2.1.nonneg hsys.2.2.2.1.nonneg u y z ξ) (hσ_nn ξ))]
  rw [heq, integral_const_mul]; congr 1
  rw [integral_integral_swap (integrable_prod_infoStateKernel_nonneg sys hsys hφHat hl u y
    hσ_nn hσ_meas hσ_int)]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  dsimp only; rw [integral_mul_const, integral_infoStateKernel sys hsys.2.2.1]

private lemma integrable_stagewiseExpectedDeviation_integrand {n m K : ℕ}
    (sys : ControlSystem n m K) (hsys : IsControlSystem sys) {φo : ℝ → ℝ}
    (hφo_nn : ∀ v, 0 ≤ φo v) {φHat l ζ : ℝ} (hφHat : ∀ v, sys.φ v ≤ φHat)
    (hl : ∀ x v, Real.exp (sys.μ * sys.L x v) ≤ l) (u : EuclideanSpace ℝ (Fin m))
    {σ : EuclideanSpace ℝ (Fin n) → ℝ} (hσ_meas : Measurable σ) (hσ_int : Integrable σ volume)
    (hζ : ∫ ξ, |σ ξ| ≤ ζ)
    (hint : Integrable (fun y ↦ sys.φ y * obsInvDeviation φo sys.φ y) volume) :
    Integrable (fun y ↦ sys.φ y *
      infoStateDist (gaslightUpdate sys φo u y σ) (infoStateUpdate sys u y σ)) volume := by
  have hm_z : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
      |∫ ξ, infoStateKernel sys u p.1 p.2 ξ * σ ξ|) := by
    have hm_j : Measurable (fun q : (ℝ × EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) ↦
        infoStateKernel sys u q.1.1 q.1.2 q.2 * σ q.2) := by
      simp only [infoStateKernel_def]
      exact (((hsys.2.2.1.measurable.comp ((measurable_snd.comp measurable_fst).sub
        (hsys.2.2.2.2.2.1.comp (measurable_snd.prodMk measurable_const)))).mul
        ((measurable_const.mul (hsys.2.2.2.2.2.2.2.1.comp
          (measurable_snd.prodMk measurable_const))).exp)).mul
        (hsys.2.2.2.1.measurable.comp ((measurable_fst.comp measurable_fst).sub
          (hsys.2.2.2.2.2.2.1.comp measurable_snd)))).mul (hσ_meas.comp measurable_snd)
    exact continuous_abs.measurable.comp
      (hm_j.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  have hm_fac : Measurable (fun y : ℝ ↦ ∫ z, |∫ ξ, infoStateKernel sys u y z ξ * σ ξ|) :=
    (hm_z.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  have hm_lhs : AEStronglyMeasurable (fun y ↦
      sys.φ y * infoStateDist (gaslightUpdate sys φo u y σ) (infoStateUpdate sys u y σ))
      volume := by
    have heq : (fun y ↦
          sys.φ y * infoStateDist (gaslightUpdate sys φo u y σ) (infoStateUpdate sys u y σ)) =
        fun y ↦ (sys.φ y * obsInvDeviation φo sys.φ y) *
          ∫ z, |∫ ξ, infoStateKernel sys u y z ξ * σ ξ| := by
      ext y; rw [infoStateDist_def, obsInvDeviation_def, mul_assoc]; congr 1
      rw [← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      dsimp only
      rw [gaslightUpdate_eq_div_kernel, infoStateUpdate_eq_div_kernel, ← sub_mul, abs_mul]
    rw [heq]; exact hint.aestronglyMeasurable.mul hm_fac.aestronglyMeasurable
  refine (hint.const_mul (φHat * l * ζ)).mono' hm_lhs (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (hsys.2.2.2.1.nonneg y) (infoStateDist_nonneg _ _))]
  have hstep := infoStateUpdate_robustness_fix_sigma sys hsys hφo_nn hφHat hl u y
    hσ_meas hσ_int hζ
  rw [← obsInvDeviation_def] at hstep
  calc
    sys.φ y * infoStateDist (gaslightUpdate sys φo u y σ) (infoStateUpdate sys u y σ)
      ≤ sys.φ y * (φHat * l * ζ * obsInvDeviation φo sys.φ y) :=
        mul_le_mul_of_nonneg_left hstep (hsys.2.2.2.1.nonneg y)
    _ = φHat * l * ζ * (sys.φ y * obsInvDeviation φo sys.φ y) := by ring

private lemma stagewiseExpectedDeviation_pos_of_interval_lb {n m K : ℕ}
    (sys : ControlSystem n m K) (hsys : IsControlSystem sys) {φo : ℝ → ℝ}
    (hφo_nn : ∀ v, 0 ≤ φo v) {φHat l ζ : ℝ} (hφHat : ∀ v, sys.φ v ≤ φHat)
    (hl : ∀ x v, Real.exp (sys.μ * sys.L x v) ≤ l) (u : EuclideanSpace ℝ (Fin m))
    {σ : EuclideanSpace ℝ (Fin n) → ℝ} (hσ_meas : Measurable σ) (hσ_int : Integrable σ volume)
    (hζ : ∫ ξ, |σ ξ| ≤ ζ)
    (hint : Integrable (fun y ↦ sys.φ y * obsInvDeviation φo sys.φ y) volume)
    {a b δ : ℝ} (hab : a < b) (hδ : 0 < δ)
    (hlb : ∀ y ∈ Icc a b,
      δ ≤ sys.φ y * infoStateDist (gaslightUpdate sys φo u y σ) (infoStateUpdate sys u y σ)) :
    0 < stagewiseExpectedDeviation sys φo u σ := by
  have hint_full := integrable_stagewiseExpectedDeviation_integrand sys hsys hφo_nn hφHat hl u
    hσ_meas hσ_int hζ hint
  have h1 : 0 < ∫ _ in Icc a b, δ := by
    rw [setIntegral_Icc_const a b δ hab.le]; exact mul_pos hδ (by linarith)
  have h2 := setIntegral_mono_on
    (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
    hint_full.integrableOn measurableSet_Icc hlb
  have h3 : ∫ y in Icc a b,
      sys.φ y * infoStateDist (gaslightUpdate sys φo u y σ) (infoStateUpdate sys u y σ) ≤
      stagewiseExpectedDeviation sys φo u σ := by
    rw [stagewiseExpectedDeviation_def]
    exact setIntegral_le_integral hint_full
      (ae_of_all _ fun y ↦ mul_nonneg (hsys.2.2.2.1.nonneg y) (infoStateDist_nonneg _ _))
  linarith

private lemma kernelMarginal_1d_interval_lb {f : ℝ → ℝ} (hf_prob : IsProbDensity f)
    (y a b m : ℝ) (hab : a ≤ b)
    (hm_nn : ∀ r, 0 ≤ Real.exp ((1 + r ^ 2)⁻¹) * f (y - r) * f r)
    (hm_ub : ∃ C, ∀ r, Real.exp ((1 + r ^ 2)⁻¹) * f (y - r) * f r ≤ C * f r)
    (hm_meas : Measurable (fun r : ℝ ↦ Real.exp ((1 + r ^ 2)⁻¹) * f (y - r) * f r))
    (hlb : ∀ r ∈ Icc a b, m ≤ Real.exp ((1 + r ^ 2)⁻¹) * f (y - r) * f r) :
    m * (b - a) ≤ ∫ r : ℝ, Real.exp ((1 + r ^ 2)⁻¹) * f (y - r) * f r := by
  rcases hm_ub with ⟨C, hC⟩
  have hint_r : Integrable (fun r : ℝ ↦ Real.exp ((1 + r ^ 2)⁻¹) * f (y - r) * f r) volume :=
    (hf_prob.integrable.const_mul C).mono' hm_meas.aestronglyMeasurable
      (ae_of_all _ fun r ↦ by rw [Real.norm_of_nonneg (hm_nn r)]; exact hC r)
  have hset := setIntegral_mono_on
    (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
    hint_r.integrableOn measurableSet_Icc hlb
  have hconst := setIntegral_Icc_const a b m hab
  have hfull : ∫ r in Icc a b, Real.exp ((1 + r ^ 2)⁻¹) * f (y - r) * f r ≤
      ∫ r : ℝ, Real.exp ((1 + r ^ 2)⁻¹) * f (y - r) * f r :=
    setIntegral_le_integral hint_r (ae_of_all _ hm_nn)
  linarith

private lemma integrable_cauchy_mul_obsInvDeviation_perturb :
    Integrable (fun y ↦ cauchyDensity y * obsInvDeviation cauchyPerturbDensity cauchyDensity y)
      volume := by
  have heq : (fun y ↦ cauchyDensity y * obsInvDeviation cauchyPerturbDensity cauchyDensity y) =
      {y | cauchyDensity y ≠ 0}.indicator
        (fun y ↦ |cauchyDensity y / cauchyPerturbDensity y - 1|) :=
    funext fun y ↦ mul_obsInvDeviation_eq_indicator cauchyDensity_nonneg
      (fun v hv ↦ absurd hv (cauchyPerturbDensity_pos v).ne') y
  rw [heq, show {y | cauchyDensity y ≠ 0} = Set.univ from
    Set.eq_univ_of_forall fun y ↦ (cauchyDensity_pos y).ne', Set.indicator_univ]
  exact integrable_stealthDivergence_cauchyPerturb

lemma pos_stagewiseExpectedDeviation_cauchy :
    0 < stagewiseExpectedDeviation (cauchyWitnessSys 1) cauchyPerturbDensity 0
      (cauchyWitnessSys 1).ρ := by
  let sys := cauchyWitnessSys 1
  have hsys := isControlSystem_cauchyWitnessSys 1
  have hζ : ∫ ξ, |sys.ρ ξ| ≤ 1 := by
    rw [show (fun ξ ↦ |sys.ρ ξ|) = sys.ρ from funext fun ξ ↦ abs_of_nonneg (hsys.2.1.nonneg ξ),
      hsys.2.1.integral_eq_one]
  refine stagewiseExpectedDeviation_pos_of_interval_lb sys hsys cauchyPerturbDensity_nonneg
    cauchyDensity_le (cauchyWitnessSys_exp_L_le 1) 0 hsys.2.1.measurable hsys.2.1.integrable hζ
    integrable_cauchy_mul_obsInvDeviation_perturb (a := -1 / 4) (b := 1 / 4)
    (δ := (1 / 4) * (1 / 2) * (6 * Real.pi ^ 2)⁻¹) (by norm_num) (by positivity) ?_
  intro y hy
  rw [infoStateDist_gaslight_nonneg_eq sys hsys cauchyDensity_le (cauchyWitnessSys_exp_L_le 1)
    cauchyPerturbDensity 0 y hsys.2.1.nonneg hsys.2.1.measurable hsys.2.1.integrable]
  have hy1 : y ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hysq : y ^ 2 ≤ 1 / 16 := by
    have habs : |y| ≤ 1 / 4 := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
    nlinarith [abs_nonneg y, sq_abs y]
  have hpi_ub : Real.pi * (1 + y ^ 2) < 3.5 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have hphi_lb : (1 / 4 : ℝ) ≤ sys.φ y := by
    change (1 / 4 : ℝ) ≤ (Real.pi * (1 + y ^ 2))⁻¹
    rw [← one_div]; exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hobs_lb : (1 / 2 : ℝ) ≤ obsInvDeviation cauchyPerturbDensity sys.φ y := by
    rw [obsInvDeviation_def, cauchyPerturbDensity_of_mem hy1,
      show (sys.φ y)⁻¹ = Real.pi * (1 + y ^ 2) from by
        change (cauchyDensity y)⁻¹ = _; simp [cauchyDensity]]
    exact (by linarith : (1 / 2 : ℝ) ≤ (1 / 4 : ℝ)⁻¹ - Real.pi * (1 + y ^ 2)).trans
      (le_abs_self _)
  have hmarg_lb : (6 * Real.pi ^ 2)⁻¹ ≤ ∫ ξ, infoStateKernelMarginal sys 0 y ξ * sys.ρ ξ := by
    have heq_r : ∫ ξ, infoStateKernelMarginal sys 0 y ξ * sys.ρ ξ =
        ∫ r : ℝ, Real.exp ((1 + r ^ 2)⁻¹) * cauchyDensity (y - r) * cauchyDensity r := by
      rw [← integral_euclid1]; refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
      simp [sys, infoStateKernelMarginal_def, cauchyWitnessSys]
    rw [heq_r]
    have hlb_c := kernelMarginal_1d_interval_lb isProbDensity_cauchyDensity y 0 1
      ((6 * Real.pi ^ 2)⁻¹) (by norm_num)
      (fun r ↦ mul_nonneg (mul_nonneg (Real.exp_pos _).le (cauchyDensity_nonneg _))
        (cauchyDensity_nonneg _))
      ⟨Real.exp 1 * Real.pi⁻¹, fun r ↦ mul_le_mul_of_nonneg_right (mul_le_mul (Real.exp_le_exp.mpr
        (inv_le_one_of_one_le₀ (by linarith [sq_nonneg r]))) (cauchyDensity_le _)
        (cauchyDensity_nonneg _) (Real.exp_pos 1).le) (cauchyDensity_nonneg _)⟩
      ((((measurable_const.add (measurable_id.pow_const 2)).inv).exp.mul
        (cauchyDensity_measurable.comp (measurable_const.sub measurable_id))).mul
        cauchyDensity_measurable)
      (fun r hr ↦ by
        have hexp : 1 ≤ Real.exp ((1 + r ^ 2)⁻¹) := Real.one_le_exp (inv_nonneg.mpr (by positivity))
        have hyr : (y - r) ^ 2 ≤ 2 := by
          have hlo : -5 / 4 ≤ y - r := by linarith [hy.1, hr.2]
          have hhi : y - r ≤ 1 / 4 := by linarith [hy.2, hr.1]
          nlinarith
        have h1 : (3 * Real.pi)⁻¹ ≤ cauchyDensity (y - r) :=
          inv_anti₀ (by positivity) (by nlinarith [Real.pi_pos])
        have hr2 : r ^ 2 ≤ 1 := by nlinarith [hr.1, hr.2]
        have h2 : (2 * Real.pi)⁻¹ ≤ cauchyDensity r :=
          inv_anti₀ (by positivity) (by nlinarith [Real.pi_pos])
        rw [← show (3 * Real.pi)⁻¹ * (2 * Real.pi)⁻¹ = (6 * Real.pi ^ 2)⁻¹ by field_simp; ring,
          ← one_mul ((3 * Real.pi)⁻¹ * (2 * Real.pi)⁻¹), mul_assoc]
        exact mul_le_mul hexp (mul_le_mul h1 h2 (by positivity) (cauchyDensity_nonneg _))
          (by positivity) (by positivity))
    simpa using hlb_c
  have hmul : (1 / 4 : ℝ) * (1 / 2) * (6 * Real.pi ^ 2)⁻¹ ≤
      sys.φ y * (obsInvDeviation cauchyPerturbDensity sys.φ y *
        ∫ ξ, infoStateKernelMarginal sys 0 y ξ * sys.ρ ξ) := by
    rw [mul_assoc]
    exact mul_le_mul hphi_lb (mul_le_mul hobs_lb hmarg_lb (by positivity) (by positivity))
      (by positivity) (by positivity)
  linarith

/-- **Cauchy `IsESS` counterexample**: on `cauchyWitnessSys 1` with `cauchyPerturbDensity`,
the global divergence `stealthDivergence` is integrable and bounded by `2 ≤ s / (φHat * l * ζ)`
(with `s = 2 * Real.pi⁻¹ * Real.exp 1`, `φHat = Real.pi⁻¹`, `l = Real.exp 1`, `ζ = 1`) and
`IsESSOn` holds, yet literal `IsESS` fails for every `s : ℝ`. -/
theorem erratum1_erratum2_cauchy_not_isESS_while_isESSOn :
    IsControlSystem (cauchyWitnessSys 1) ∧
    IsGaslightingEffort (fun _ : Fin 1 ↦ cauchyPerturbDensity) ∧
    cauchyPerturbDensity ≠ (cauchyWitnessSys 1).φ ∧
    Integrable (fun y ↦ |(cauchyWitnessSys 1).φ y / cauchyPerturbDensity y - 1|) volume ∧
    stealthDivergence (cauchyWitnessSys 1).φ cauchyPerturbDensity ≤
      (2 * Real.pi⁻¹ * Real.exp 1) / (Real.pi⁻¹ * Real.exp 1 * 1) ∧
    IsESSOn (cauchyWitnessSys 1) 0 cauchyPerturbDensity 1 (2 * Real.pi⁻¹ * Real.exp 1) ∧
    ∀ s : ℝ, ¬ IsESS (cauchyWitnessSys 1) 0 cauchyPerturbDensity s := by
  refine ⟨isControlSystem_cauchyWitnessSys 1, isGaslightingEffort_cauchyPerturb 1,
    cauchyPerturbDensity_ne_cauchyDensity, integrable_stealthDivergence_cauchyPerturb, ?_,
    isESSOn_cauchyWitness 1 0, fun s ↦ ?_⟩
  · rw [show (2 * Real.pi⁻¹ * Real.exp 1) / (Real.pi⁻¹ * Real.exp 1 * 1) = 2 by
      field_simp [Real.pi_ne_zero]]; exact stealthDivergence_cauchyPerturb_le_two
  · have h0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ (cauchyWitnessSys 1).U 0 := by
      simp [cauchyWitnessSys]
    exact not_isESS_of_pos_stagewiseExpectedDeviation (cauchyWitnessSys 1) 0 cauchyPerturbDensity
      h0 (isControlSystem_cauchyWitnessSys 1).2.1.measurable
      (isControlSystem_cauchyWitnessSys 1).2.1.integrable pos_stagewiseExpectedDeviation_cauchy s

lemma pos_stagewiseExpectedDeviation_uniform :
    0 < stagewiseExpectedDeviation (uniformWitnessSys 1) skewedUniformDensity 0
      (uniformWitnessSys 1).ρ := by
  let sys := uniformWitnessSys 1
  have hsys := isControlSystem_uniformWitnessSys 1
  have hζ : ∫ ξ, |sys.ρ ξ| ≤ 1 := by
    rw [show (fun ξ ↦ |sys.ρ ξ|) = sys.ρ from funext fun ξ ↦ abs_of_nonneg (hsys.2.1.nonneg ξ),
      hsys.2.1.integral_eq_one]
  refine stagewiseExpectedDeviation_pos_of_interval_lb sys hsys skewedUniformDensity_nonneg
    unitUniformDensity_le_one (uniformWitnessSys_exp_L_le 1) 0 hsys.2.1.measurable
    hsys.2.1.integrable hζ integrable_unitUniform_mul_obsInvDeviation_skewed
    (a := -1 / 4) (b := -1 / 8) (δ := 1 / 4) (by norm_num) (by norm_num) ?_
  intro y hy
  rw [infoStateDist_gaslight_nonneg_eq sys hsys unitUniformDensity_le_one
    (uniformWitnessSys_exp_L_le 1) skewedUniformDensity 0 y hsys.2.1.nonneg hsys.2.1.measurable
    hsys.2.1.integrable]
  have hphi_eq : sys.φ y = 1 :=
    unitUniformDensity_of_mem ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hobs_eq : obsInvDeviation skewedUniformDensity sys.φ y = 1 := by
    rw [obsInvDeviation_def, hphi_eq,
      skewedUniformDensity_of_mem_left ⟨by linarith [hy.1], by linarith [hy.2]⟩]; norm_num
  have hmarg_lb : (1 / 4 : ℝ) ≤ ∫ ξ, infoStateKernelMarginal sys 0 y ξ * sys.ρ ξ := by
    have heq_r : ∫ ξ, infoStateKernelMarginal sys 0 y ξ * sys.ρ ξ =
        ∫ r : ℝ, Real.exp ((1 + r ^ 2)⁻¹) *
          unitUniformDensity (y - r) * unitUniformDensity r := by
      rw [← integral_euclid1]; refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
      simp [sys, infoStateKernelMarginal_def, uniformWitnessSys]
    rw [heq_r]
    have hlb_u := kernelMarginal_1d_interval_lb isProbDensity_unitUniformDensity y 0 (1 / 4) 1
      (by norm_num) (fun r ↦ mul_nonneg (mul_nonneg (Real.exp_pos _).le
        (unitUniformDensity_nonneg _)) (unitUniformDensity_nonneg _))
      ⟨Real.exp 1 * 1, fun r ↦ mul_le_mul_of_nonneg_right (mul_le_mul (Real.exp_le_exp.mpr
        (inv_le_one_of_one_le₀ (by linarith [sq_nonneg r]))) (unitUniformDensity_le_one _)
        (unitUniformDensity_nonneg _) (Real.exp_pos 1).le) (unitUniformDensity_nonneg _)⟩
      ((((measurable_const.add (measurable_id.pow_const 2)).inv).exp.mul
        (unitUniformDensity_measurable.comp (measurable_const.sub measurable_id))).mul
        unitUniformDensity_measurable)
      (fun r hr ↦ by
        rw [unitUniformDensity_of_mem ⟨by linarith [hy.1, hr.2], by linarith [hy.2, hr.1]⟩,
          unitUniformDensity_of_mem ⟨by linarith [hr.1], by linarith [hr.2]⟩, mul_one, mul_one]
        exact Real.one_le_exp (inv_nonneg.mpr (by positivity)))
    linarith
  rw [hphi_eq, hobs_eq, one_mul, one_mul]; exact hmarg_lb

/-- **Uniform `IsESS` counterexample**: on `uniformWitnessSys 1` with `skewedUniformDensity ≠ φ`,
`IsESSOn` holds while literal `IsESS` fails for every `s : ℝ`. -/
theorem erratum1_uniform_not_isESS_while_isESSOn :
    IsControlSystem (uniformWitnessSys 1) ∧
    IsGaslightingEffort (fun _ : Fin 1 ↦ skewedUniformDensity) ∧
    skewedUniformDensity ≠ (uniformWitnessSys 1).φ ∧
    IsESSOn (uniformWitnessSys 1) 0 skewedUniformDensity 1 (Real.exp 1) ∧
    ∀ s : ℝ, ¬ IsESS (uniformWitnessSys 1) 0 skewedUniformDensity s := by
  refine ⟨isControlSystem_uniformWitnessSys 1, isGaslightingEffort_skewedUniform 1,
    skewedUniformDensity_ne_unitUniformDensity, isESSOn_uniformWitness 1 0, fun s ↦ ?_⟩
  have h0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ (uniformWitnessSys 1).U 0 := by
    simp [uniformWitnessSys]
  exact not_isESS_of_pos_stagewiseExpectedDeviation (uniformWitnessSys 1) 0 skewedUniformDensity
    h0 (isControlSystem_uniformWitnessSys 1).2.1.measurable
    (isControlSystem_uniformWitnessSys 1).2.1.integrable pos_stagewiseExpectedDeviation_uniform s

private lemma unitUniform_mul_obsInvDeviation_cauchy_eq :
    (fun y ↦ (uniformWitnessSys 1).φ y *
        obsInvDeviation cauchyDensity (uniformWitnessSys 1).φ y) =
      (Icc (-1 / 2 : ℝ) (1 / 2)).indicator (fun y ↦ |Real.pi * (1 + y ^ 2) - 1|) := by
  ext y; change unitUniformDensity y * obsInvDeviation cauchyDensity unitUniformDensity y = _
  rw [mul_obsInvDeviation_eq_indicator unitUniformDensity_nonneg
    (fun v hv ↦ absurd hv (cauchyDensity_pos v).ne')]
  rw [show {v | unitUniformDensity v ≠ 0} = Icc (-1 / 2 : ℝ) (1 / 2) from
    Set.ext unitUniformDensity_ne_zero_iff]
  by_cases hy : y ∈ Icc (-1 / 2 : ℝ) (1 / 2)
  · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, unitUniformDensity_of_mem hy]
    simp [cauchyDensity]
  · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy]

private lemma integrable_unitUniform_mul_obsInvDeviation_cauchy :
    Integrable (fun y ↦ (uniformWitnessSys 1).φ y *
      obsInvDeviation cauchyDensity (uniformWitnessSys 1).φ y) volume := by
  rw [unitUniform_mul_obsInvDeviation_cauchy_eq]
  exact (integrable_indicator_iff measurableSet_Icc).mpr ((continuous_abs.comp
    ((continuous_const.mul (continuous_const.add (continuous_pow 2))).sub
      continuous_const)).continuousOn.integrableOn_Icc)

/-- **Compact support vs full-line `stealthDivergence`**: when `φ = unitUniformDensity` and
`φo = cauchyDensity`, the full-line integrand `|φ(y)/φo(y) - 1|` equals `1` outside
`[-1/2, 1/2]` and is not integrable, while `φ * obsInvDeviation` is integrable and `IsESSOn`
holds. -/
theorem erratum2_uniform_stealthDivergence_diverges_while_isESSOn :
    IsControlSystem (uniformWitnessSys 1) ∧
    IsGaslightingEffort (fun _ : Fin 1 ↦ cauchyDensity) ∧
    ¬ Integrable (fun y ↦ |(uniformWitnessSys 1).φ y / cauchyDensity y - 1|) volume ∧
    Integrable (fun y ↦
      (uniformWitnessSys 1).φ y * obsInvDeviation cauchyDensity (uniformWitnessSys 1).φ y)
      volume ∧
    IsESSOn (uniformWitnessSys 1) 0 cauchyDensity 1 (4 * Real.exp 1) := by
  refine ⟨isControlSystem_uniformWitnessSys 1, fun _ ↦ isProbDensity_cauchyDensity, ?_,
    integrable_unitUniform_mul_obsInvDeviation_cauchy, ?_⟩
  · intro hint
    have hcongr : ∀ y ∈ Ici (1 : ℝ),
        |(uniformWitnessSys 1).φ y / cauchyDensity y - 1| = (1 : ℝ) := fun y hy ↦ by
      have hnot : y ∉ Icc (-1 / 2 : ℝ) (1 / 2) := fun h ↦ by linarith [mem_Ici.mp hy, h.2]
      change |unitUniformDensity y / cauchyDensity y - 1| = 1
      rw [unitUniformDensity_of_notMem hnot, zero_div, zero_sub, abs_neg, abs_one]
    rcases (integrableOn_const_iff (C := (1 : ℝ))).mp
      (hint.integrableOn.congr_fun hcongr measurableSet_Ici) with h0 | hvol
    · simp at h0
    · rw [Real.volume_Ici] at hvol; exact lt_irrefl _ hvol
  · have hle_four : ∫ y, (uniformWitnessSys 1).φ y *
        obsInvDeviation cauchyDensity (uniformWitnessSys 1).φ y ≤ 4 := by
      rw [unitUniform_mul_obsInvDeviation_cauchy_eq, integral_indicator measurableSet_Icc]
      have hint_on : IntegrableOn (fun y ↦ |Real.pi * (1 + y ^ 2) - 1|)
          (Icc (-1 / 2 : ℝ) (1 / 2)) volume := (continuous_abs.comp ((continuous_const.mul
        (continuous_const.add (continuous_pow 2))).sub
          continuous_const)).continuousOn.integrableOn_Icc
      have hpt : ∀ y ∈ Icc (-1 / 2 : ℝ) (1 / 2), |Real.pi * (1 + y ^ 2) - 1| ≤ 4 := fun y hy ↦ by
        have hysq : y ^ 2 ≤ 1 / 4 := by
          have habs : |y| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
          nlinarith [abs_nonneg y, sq_abs y]
        have h1 : 1 ≤ Real.pi * (1 + y ^ 2) := by nlinarith [Real.pi_gt_three, sq_nonneg y]
        have h2 : Real.pi * (1 + y ^ 2) ≤ 5 := by nlinarith [Real.pi_lt_four, Real.pi_pos]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      calc
        ∫ y in Icc (-1 / 2 : ℝ) (1 / 2), |Real.pi * (1 + y ^ 2) - 1|
          ≤ ∫ _ in Icc (-1 / 2 : ℝ) (1 / 2), (4 : ℝ) := setIntegral_mono_on hint_on
            (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
            measurableSet_Icc hpt
        _ = 4 := by rw [setIntegral_Icc_const (-1 / 2) (1 / 2) 4 (by norm_num)]; norm_num
    refine essOn_of_integral_obsInvDeviation_le (uniformWitnessSys 1)
      (isControlSystem_uniformWitnessSys 1) 0 cauchyDensity_nonneg unitUniformDensity_le_one
      (uniformWitnessSys_exp_L_le 1) zero_lt_one (by positivity)
      integrable_unitUniform_mul_obsInvDeviation_cauchy ?_
    rw [show (4 * Real.exp 1) / (1 * Real.exp 1 * 1) = 4 by field_simp]; exact hle_four

/-! ### Part (B) — Explicit `K = 1` systems, reduced robustness, and cost lower-bound errata -/

private lemma integral_psi_sub_mul_rho_eq_one {n : ℕ} (sys_ρ sys_ψ : EuclideanSpace ℝ (Fin n) → ℝ)
    (hρ : IsProbDensity sys_ρ) (hψ : IsProbDensity sys_ψ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (hf : Measurable f) :
    (∫ z, ∫ ξ, sys_ψ (z - f ξ) * sys_ρ ξ) = 1 := by
  have hm : Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      sys_ψ (p.1 - f p.2) * sys_ρ p.2) :=
    (hψ.measurable.comp (measurable_fst.sub (hf.comp measurable_snd))).mul
      (hρ.measurable.comp measurable_snd)
  have hint : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      sys_ψ (p.1 - f p.2) * sys_ρ p.2) (volume.prod volume) := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ hm.eNorm.aemeasurable,
      lintegral_lintegral_swap hm.eNorm.aemeasurable]
    have hξ : ∀ ξ, ∫⁻ z, ‖sys_ψ (z - f ξ) * sys_ρ ξ‖ₑ ∂volume = ENNReal.ofReal (sys_ρ ξ) :=
        fun ξ ↦ by
      rw [show (fun z ↦ ‖sys_ψ (z - f ξ) * sys_ρ ξ‖ₑ) =
          fun z ↦ ENNReal.ofReal (sys_ψ (z - f ξ)) * ENNReal.ofReal (sys_ρ ξ) from funext fun z ↦ by
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg (hψ.nonneg _) (hρ.nonneg _)),
          ENNReal.ofReal_mul (hψ.nonneg _)], lintegral_psi_sub_mul_const_eq sys_ψ hψ _ _]
    simp_rw [hξ]
    rw [← ofReal_integral_eq_lintegral_ofReal hρ.integrable (ae_of_all _ hρ.nonneg),
      hρ.integral_eq_one, ENNReal.ofReal_one]
    exact ENNReal.one_lt_top
  rw [integral_integral_swap hint]
  simp_rw [show ∀ ξ, ∫ z, sys_ψ (z - f ξ) * sys_ρ ξ = sys_ρ ξ from fun ξ ↦ by
    rw [integral_mul_const, show ∫ z, sys_ψ (z - f ξ) = 1 from by
      simpa [sub_eq_add_neg] using
        (integral_add_right_eq_self sys_ψ (-f ξ)).trans hψ.integral_eq_one, one_mul]]
  exact hρ.integral_eq_one

private lemma gaslightDMCost_K1_eq_of_h_L_Phi_zero (sys : ControlSystem 1 1 1)
    (hsys : IsControlSystem sys) (hh : sys.h = fun _ ↦ 0) (hL : sys.L = fun _ _ ↦ 0)
    (hΦ : sys.Φ = fun _ ↦ 0) (φo : GaslightingEffort 1) (hφo_meas : Measurable (φo 0))
    (u : CausalControl 1 1) :
    gaslightDMCost sys φo u = ∫ y : ℝ, sys.φ y * (sys.φ y / φo 0 y) := by
  have hinner_y : ∀ y : Fin 1 → ℝ,
      (∫ z, gaslightSeq sys φo u y 1 z * Real.exp (sys.μ * sys.Φ z)) =
        sys.φ (y 0) / φo 0 (y 0) := fun y ↦ by
    let u₀ := u 0 (obsPrefix y 0)
    have hseq : ∀ z, gaslightSeq sys φo u y 1 z * Real.exp (sys.μ * sys.Φ z) =
        (sys.φ (y 0) / φo 0 (y 0)) * ∫ ξ, sys.ψ (z - sys.b ξ u₀) * sys.ρ ξ := fun z ↦ by
      rw [gaslightSeq_succ_of_lt sys φo u y zero_lt_one, gaslightSeq_zero, gaslightUpdate_def,
        hΦ, mul_zero, Real.exp_zero, mul_one, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
      simp only [gaslightLikelihoodRatio_def, hh, hL, sub_zero, mul_zero, Real.exp_zero, mul_one]
      change sys.ψ (z - sys.b ξ u₀) * (sys.φ (y 0) / φo 0 (y 0)) * sys.ρ ξ =
        (sys.φ (y 0) / φo 0 (y 0)) * (sys.ψ (z - sys.b ξ u₀) * sys.ρ ξ); ring
    simp_rw [hseq, integral_const_mul]
    rw [integral_psi_sub_mul_rho_eq_one sys.ρ sys.ψ hsys.2.1 hsys.2.2.1 (fun ξ ↦ sys.b ξ u₀)
      (hsys.2.2.2.2.2.1.comp (measurable_id.prodMk measurable_const)), mul_one]
  rw [gaslightDMCost_def]; simp_rw [hinner_y]
  have := hsys.2.1.isProbabilityMeasure_withDensity
  have := hsys.2.2.1.isProbabilityMeasure_withDensity
  have := hsys.2.2.2.1.isProbabilityMeasure_withDensity
  let φM := volume.withDensity fun y ↦ ENNReal.ofReal (sys.φ y)
  rw [integral_mp (show MeasurePreserving (fun ω : ControlSpace 1 1 ↦ ω.2.2 0)
        (refMeasure sys) φM from by rw [refMeasure_def]; exact
        (measurePreserving_eval0 φM).comp (measurePreserving_snd.comp measurePreserving_snd))
      (fun y : ℝ ↦ sys.φ y / φo 0 y)
      (hsys.2.2.2.1.measurable.div hφo_meas).aestronglyMeasurable,
    hsys.2.2.2.1.integral_withDensity]
  simp only [smul_eq_mul]

private lemma infoStateCost_K1_eq_one_of_h_L_Phi_zero (sys : ControlSystem 1 1 1)
    (hsys : IsControlSystem sys) (hh : sys.h = fun _ ↦ 0) (hL : sys.L = fun _ _ ↦ 0)
    (hΦ : sys.Φ = fun _ ↦ 0) (u : CausalControl 1 1) :
    infoStateCost sys u = 1 := by
  rw [← gaslightDMCost_eq_infoStateCost,
    gaslightDMCost_K1_eq_of_h_L_Phi_zero sys hsys hh hL hΦ _ hsys.2.2.2.1.measurable u]
  rw [show (fun y ↦ sys.φ y * (sys.φ y / sys.φ y)) = sys.φ from
    funext fun y ↦ by by_cases hy : sys.φ y = 0 <;> simp [hy], hsys.2.2.2.1.integral_eq_one]

/-- Explicit `K = 1` uniform control system for the missing-initial-step value-bound
counterexample. -/
def thm3CounterexampleSys : ControlSystem 1 1 1 where
  b := fun x u ↦ x + u
  h := fun _ ↦ 0
  L := fun _ _ ↦ 0
  Φ := fun _ ↦ 0
  μ := 1
  ρ := fun x ↦ unitUniformDensity (x 0)
  ψ := fun w ↦ unitUniformDensity (w 0)
  φ := unitUniformDensity
  U := fun _ ↦ {u : EuclideanSpace ℝ (Fin 1) | u 0 ∈ Icc (0 : ℝ) 1}

lemma isControlSystem_thm3CounterexampleSys : IsControlSystem thm3CounterexampleSys :=
  ⟨zero_lt_one, isProbDensity_euclid1 isProbDensity_unitUniformDensity,
    isProbDensity_euclid1 isProbDensity_unitUniformDensity, isProbDensity_unitUniformDensity,
    fun _ ↦ isCompact_euclid1_Icc 0 1, measurable_witness_b, measurable_const, measurable_const,
    measurable_const⟩

/-- **Missing `i = 0` term counterexample**: explicit `K = 1` system with
`φ = unitUniformDensity`, `supportMass φ = 1`, `φHat = 1`, `l = 1`, `eΦ = 1`, `μ = 1`, `ζ = 1`,
`s = 2 / 3`, and `φo = fun _ ↦ skewedUniformDensity`. Every standing assumption
(`IsControlSystem`, `hφ_abs`, `IsGaslightingEffort`, `IsESSOn`,
`∫ φ * obsInvDeviation ≤ s / (φHat * l * ζ)`, and `∫_{φ ≠ 0} |φ / φo - 1| ≤ s / (φHat * l * ζ)`)
holds, yet `gaslightDMCost - infoStateCost = 1 / 3 > 0`, refuting the `∑_{i=1}^{K-1}` bound. -/
theorem erratum3_missing_i0_term_counterexample :
    let sys := thm3CounterexampleSys
    let φo : GaslightingEffort 1 := fun _ ↦ skewedUniformDensity
    let u : CausalControl 1 1 := fun _ _ ↦ 0
    IsControlSystem sys ∧
    (∀ x y, sys.φ y = 0 → sys.φ (y - sys.h x) = 0) ∧
    supportMass sys.φ = 1 ∧
    IsGaslightingEffort φo ∧
    IsAdmissibleControl sys u ∧
    IsESSOn sys 0 (φo 0) 1 (2 / 3) ∧
    ∫ y, sys.φ y * obsInvDeviation (φo 0) sys.φ y ≤ (2 / 3 : ℝ) / (1 * 1 * 1) ∧
    (∫ y in {y | sys.φ y ≠ 0}, |sys.φ y / φo 0 y - 1|) ≤ (2 / 3 : ℝ) / (1 * 1 * 1) ∧
    gaslightDMCost sys φo u - infoStateCost sys u = 1 / 3 ∧
    (1 : ℝ) * ((1 * 1) ^ 1 * 0 + (2 / 3) * ∑ i ∈ Finset.Ico 1 1, (1 * 1 : ℝ) ^ i) = 0 ∧
    (1 : ℝ) * ((1 * 1) ^ 1 * 0 + (2 / 3) * ∑ i ∈ Finset.Ico 1 1, (1 * 1 : ℝ) ^ i) <
      gaslightDMCost sys φo u - infoStateCost sys u := by
  intro sys φo u
  have hsys := isControlSystem_thm3CounterexampleSys
  have hess : IsESSOn sys 0 (φo 0) 1 (2 / 3) := by
    refine essOn_of_integral_obsInvDeviation_le sys hsys 0 skewedUniformDensity_nonneg
      unitUniformDensity_le_one (l := 1) (fun _ _ ↦ by simp [sys, thm3CounterexampleSys])
      zero_lt_one (by norm_num) integrable_unitUniform_mul_obsInvDeviation_skewed ?_
    simpa [sys, thm3CounterexampleSys, φo] using
      integral_unitUniform_mul_obsInvDeviation_skewed.le
  have hsupp_eq : (∫ y in {y | sys.φ y ≠ 0}, |sys.φ y / φo 0 y - 1|) = 2 / 3 := by
    have hm_supp : MeasurableSet {y | sys.φ y ≠ 0} :=
      (hsys.2.2.2.1.measurable (measurableSet_singleton 0)).compl
    have heq : (fun y ↦ sys.φ y * obsInvDeviation (φo 0) sys.φ y) =
        {y | sys.φ y ≠ 0}.indicator fun y ↦ |sys.φ y / φo 0 y - 1| := by
      ext y; refine mul_obsInvDeviation_eq_indicator unitUniformDensity_nonneg (fun v hv ↦ ?_) y
      by_contra hne
      have hv_mem := (unitUniformDensity_ne_zero_iff v).mp hne
      rcases lt_or_ge v 0 with hlt | hge
      · have hval : φo 0 v = 1 / 2 := skewedUniformDensity_of_mem_left ⟨hv_mem.1, hlt⟩; linarith
      · have hval : φo 0 v = 3 / 2 := skewedUniformDensity_of_mem_right ⟨hge, hv_mem.2⟩; linarith
    rw [← integral_indicator hm_supp, ← heq]
    exact integral_unitUniform_mul_obsInvDeviation_skewed
  have hdm : gaslightDMCost sys φo u = 4 / 3 := by
    rw [gaslightDMCost_K1_eq_of_h_L_Phi_zero sys hsys rfl rfl rfl φo
      skewedUniformDensity_measurable u]; exact integral_unitUniform_mul_div_skewed
  have his : infoStateCost sys u = 1 :=
    infoStateCost_K1_eq_one_of_h_L_Phi_zero sys hsys rfl rfl rfl u
  refine ⟨hsys, fun _ _ hy ↦ by simpa [sys, thm3CounterexampleSys] using hy,
    supportMass_unitUniformDensity, isGaslightingEffort_skewedUniform 1,
    fun _ ↦ ⟨measurable_const, fun _ ↦ by simp [sys, thm3CounterexampleSys, u]⟩, hess,
    by simpa [sys, thm3CounterexampleSys, φo] using
      integral_unitUniform_mul_obsInvDeviation_skewed.le,
    by rw [hsupp_eq]; norm_num, by rw [hdm, his]; norm_num, by simp,
    by rw [hdm, his]; norm_num⟩

/-- **Non-unit support mass counterexample**: for
`unif2Density = Set.indicator (Icc (-1) 1) (1 / 2)`, `IsProbDensity unif2Density` and
`supportMass unif2Density = 2 ≠ 1`, so `∫ y, unif2Density y * (c / unif2Density y) = 2 * c ≠ c`
whenever `c ≠ 0`. -/
theorem erratum3_unif2_supportMass_ne_one :
    IsProbDensity unif2Density ∧
    supportMass unif2Density = 2 ∧
    supportMass unif2Density ≠ 1 ∧
    ∀ c : ℝ, ∫ y, unif2Density y * (c / unif2Density y) = 2 * c ∧
      (c ≠ 0 → ∫ y, unif2Density y * (c / unif2Density y) ≠ c) := by
  refine ⟨isProbDensity_unif2Density, supportMass_unif2Density, ?_, fun c ↦ ?_⟩
  · rw [supportMass_unif2Density]; norm_num
  · have hid : ∫ y, unif2Density y * (c / unif2Density y) = 2 * c := by
      rw [integral_mul_div_self isProbDensity_unif2Density.measurable c, supportMass_unif2Density]
      ring
    exact ⟨hid, fun hc heq ↦ hc (by rw [hid] at heq; linarith)⟩

/-- **Strictly positive density counterexample**: for `cauchyDensity > 0` everywhere,
`cauchyDensity y * (1 / cauchyDensity y) = 1` is not integrable on `ℝ`, refuting finiteness of
`𝔼_φ[c / φ(y)]` for strictly positive densities. -/
theorem erratum3_cauchy_mul_inv_not_integrable :
    IsProbDensity cauchyDensity ∧
    ¬ Integrable (fun y ↦ cauchyDensity y * (1 / cauchyDensity y)) volume := by
  refine ⟨isProbDensity_cauchyDensity, fun hint ↦ ?_⟩
  rw [show (fun y ↦ cauchyDensity y * (1 / cauchyDensity y)) = fun _ ↦ (1 : ℝ) from
    funext fun y ↦ mul_div_cancel₀ 1 (cauchyDensity_pos y).ne'] at hint
  rcases (integrableOn_const_iff (C := (1 : ℝ))).mp (hint.integrableOn (s := Ici (0 : ℝ))) with
    h0 | hvol
  · simp at h0
  · rw [Real.volume_Ici] at hvol; exact lt_irrefl _ hvol

/-- Explicit `K = 1` control system for the Stackelberg estimation-bound counterexample. -/
def thm5CounterexampleSys : ControlSystem 1 1 1 where
  b := fun _ u ↦ u
  h := fun _ ↦ 0
  L := fun _ _ ↦ 0
  Φ := fun _ ↦ 0
  μ := 1
  ρ := fun x ↦ unitUniformDensity (x 0)
  ψ := fun w ↦ unitUniformDensity (w 0)
  φ := unitUniformDensity
  U := fun _ ↦ {u : EuclideanSpace ℝ (Fin 1) | u 0 ∈ Icc (0 : ℝ) 1}

/-- Explicit gaslighter problem (`Γ(x) = 1_{x_0 > 1/2}`, `H = t * ∫ φ * obsInvDeviation` with
`t = 1`) for the Stackelberg estimation-bound counterexample. -/
def thm5CounterexampleProblem : GaslighterProblem 1 where
  Γ := fun x ↦ if (1 / 2 : ℝ) < x 0 then 1 else 0
  H := fun φ' ↦ 1 * ∫ y, unitUniformDensity y * obsInvDeviation φ' unitUniformDensity y

/-- Baseline DM policy `u_base ≡ 1 ∈ U_0`. -/
def thm5ControlBase : CausalControl 1 1 := fun _ _ ↦ euclid1 1

/-- Gaslighted DM policy `uo ≡ 0 ∈ U_0`. -/
def thm5ControlGaslight : CausalControl 1 1 := fun _ _ ↦ 0

lemma isControlSystem_thm5CounterexampleSys : IsControlSystem thm5CounterexampleSys :=
  ⟨zero_lt_one, isProbDensity_euclid1 isProbDensity_unitUniformDensity,
    isProbDensity_euclid1 isProbDensity_unitUniformDensity, isProbDensity_unitUniformDensity,
    fun _ ↦ isCompact_euclid1_Icc 0 1, continuous_snd.measurable, measurable_const,
    measurable_const, measurable_const⟩

lemma isGaslighterProblem_thm5Counterexample :
    IsGaslighterProblem thm5CounterexampleSys thm5CounterexampleProblem := by
  rw [isGaslighterProblem_iff]
  have hΓ_meas : Measurable thm5CounterexampleProblem.Γ :=
    Measurable.ite (measurableSet_lt measurable_const measurable_witness_h) measurable_const
      measurable_const
  refine ⟨hΓ_meas, fun φo _ ↦ ?_, ?_⟩
  · dsimp only [thm5CounterexampleProblem]
    exact mul_nonneg zero_le_one (integral_nonneg fun y ↦
      mul_nonneg (unitUniformDensity_nonneg y) (obsInvDeviation_nonneg _ _ y))
  · dsimp only [thm5CounterexampleProblem]
    have h0 : (fun y ↦ unitUniformDensity y *
        obsInvDeviation thm5CounterexampleSys.φ unitUniformDensity y) = fun _ ↦ (0 : ℝ) :=
      funext fun y ↦ by simp [thm5CounterexampleSys, obsInvDeviation_def]
    rw [h0, integral_zero, mul_zero]

lemma isAdmissibleControl_thm5ControlBase :
    IsAdmissibleControl thm5CounterexampleSys thm5ControlBase := by
  rw [isAdmissibleControl_iff]
  intro _; refine ⟨measurable_const, fun _ ↦ ?_⟩
  change (euclid1 1) 0 ∈ Icc (0 : ℝ) 1; simp only [euclid1_apply, mem_Icc]; norm_num

lemma isAdmissibleControl_thm5ControlGaslight :
    IsAdmissibleControl thm5CounterexampleSys thm5ControlGaslight := by
  rw [isAdmissibleControl_iff]
  intro _; refine ⟨measurable_const, fun _ ↦ ?_⟩
  change (0 : EuclideanSpace ℝ (Fin 1)) 0 ∈ Icc (0 : ℝ) 1
  simp only [PiLp.zero_apply, mem_Icc]; norm_num

private lemma integral_controlledMeasure_eq {n m K : ℕ} (sys : ControlSystem n m K)
    (u : CausalControl m K) (hsys : IsControlSystem sys) (hu : ∀ k, Measurable (u k))
    (f : ControlSpace n K → ℝ) :
    ∫ ω, f ω ∂(controlledMeasure sys u) =
      ∫ ω, radonNikodymFactor sys u ω K * f ω ∂(refMeasure sys) := by
  have hm : AEMeasurable (fun ω ↦ radonNikodymFactor sys u ω K) (refMeasure sys) :=
    (measurable_radonNikodymFactor sys u hsys.2.2.2.2.2.1 hsys.2.2.2.2.2.2.1
      hsys.2.2.2.1.measurable hu K).aemeasurable
  have hnn : 0 ≤ᵐ[refMeasure sys] fun ω ↦ radonNikodymFactor sys u ω K :=
    ae_of_all _ fun ω ↦ radonNikodymFactor_nonneg sys u hsys.2.2.2.1.nonneg ω K
  exact (TauCeti.Probability.integral_withDensity_ofReal hm hnn f).trans
    (by simp only [smul_eq_mul])

private lemma integral_controlledMeasure_thm5_const (c : ℝ) :
    ∫ ω, Real.exp (thm5CounterexampleSys.μ * thm5CounterexampleProblem.Γ
        (stateTraj thm5CounterexampleSys (fun _ _ ↦ euclid1 c) ω (Fin.last 1)))
      ∂(controlledMeasure thm5CounterexampleSys (fun _ _ ↦ euclid1 c)) =
      ∫ r : ℝ, unitUniformDensity r * Real.exp (if (1 / 2 : ℝ) < c + r then 1 else 0) := by
  let sys := thm5CounterexampleSys
  let u : CausalControl 1 1 := fun _ _ ↦ euclid1 c
  have hsys := isControlSystem_thm5CounterexampleSys
  rw [integral_controlledMeasure_eq sys u hsys (fun _ ↦ measurable_const)]
  have hst : ∀ ω : ControlSpace 1 1, stateTraj sys u ω (Fin.last 1) = euclid1 c + ω.2.1 0 :=
    fun ω ↦ by rw [show (Fin.last 1 : Fin 2) = (0 : Fin 1).succ from rfl, stateTraj_succ]; rfl
  have hrn : ∀ ω : ControlSpace 1 1,
      radonNikodymFactor sys u ω 1 = sys.φ (ω.2.2 0) / sys.φ (ω.2.2 0) := fun ω ↦ by
    rw [radonNikodymFactor_succ sys u ω zero_lt_one, radonNikodymFactor_zero, one_mul,
      likelihoodRatio_def]; simp [sys, thm5CounterexampleSys]
  have heq : (fun ω : ControlSpace 1 1 ↦ radonNikodymFactor sys u ω 1 *
        Real.exp (sys.μ * thm5CounterexampleProblem.Γ (stateTraj sys u ω (Fin.last 1)))) =
      fun ω ↦ Real.exp (if (1 / 2 : ℝ) < c + ω.2.1 0 0 then 1 else 0) *
        (sys.φ (ω.2.2 0) / sys.φ (ω.2.2 0)) := by
    ext ω; rw [hst ω, hrn ω, mul_comm]
    change Real.exp (1 * if 1 / 2 < (euclid1 c + ω.2.1 0) 0 then 1 else 0) * _ = _
    rw [one_mul]; rfl
  rw [heq]
  have := hsys.2.1.isProbabilityMeasure_withDensity
  have := hsys.2.2.1.isProbabilityMeasure_withDensity
  have := hsys.2.2.2.1.isProbabilityMeasure_withDensity
  let ψM := volume.withDensity fun w ↦ ENNReal.ofReal (sys.ψ w)
  let φM := volume.withDensity fun y ↦ ENNReal.ofReal (sys.φ y)
  have hm_y : Measurable (fun q : (Fin 1 → EuclideanSpace ℝ (Fin 1)) × (Fin 1 → ℝ) ↦
      sys.φ (q.2 0) / sys.φ (q.2 0)) :=
    (hsys.2.2.2.1.measurable.comp ((measurable_pi_apply 0).comp measurable_snd)).div
      (hsys.2.2.2.1.measurable.comp ((measurable_pi_apply 0).comp measurable_snd))
  have hm_w0 : Measurable (fun w : EuclideanSpace ℝ (Fin 1) ↦
      Real.exp (if (1 / 2 : ℝ) < c + w 0 then 1 else 0)) :=
    (Measurable.ite (measurableSet_lt measurable_const (measurable_const.add measurable_witness_h))
      measurable_const measurable_const).exp
  have hm_wy : Measurable (fun q : (Fin 1 → EuclideanSpace ℝ (Fin 1)) × (Fin 1 → ℝ) ↦
      Real.exp (if (1 / 2 : ℝ) < c + q.1 0 0 then 1 else 0) *
        (sys.φ (q.2 0) / sys.φ (q.2 0))) :=
    (hm_w0.comp ((measurable_pi_apply 0).comp measurable_fst)).mul hm_y
  rw [integral_mp (show MeasurePreserving (fun ω : ControlSpace 1 1 ↦ ω.2) (refMeasure sys)
        ((Measure.pi fun _ : Fin 1 ↦ ψM).prod (Measure.pi fun _ : Fin 1 ↦ φM)) from by
        rw [refMeasure_def]; exact measurePreserving_snd) _ hm_wy.aestronglyMeasurable,
    integral_prod_mul (f := fun w : Fin 1 → EuclideanSpace ℝ (Fin 1) ↦
      Real.exp (if (1 / 2 : ℝ) < c + w 0 0 then 1 else 0))
      (g := fun y : Fin 1 → ℝ ↦ sys.φ (y 0) / sys.φ (y 0))]
  have hfac2 : (∫ y : Fin 1 → ℝ, sys.φ (y 0) / sys.φ (y 0) ∂(Measure.pi fun _ ↦ φM)) = 1 := by
    rw [integral_mp (measurePreserving_eval0 φM) (fun y : ℝ ↦ sys.φ y / sys.φ y)
        (hsys.2.2.2.1.measurable.div hsys.2.2.2.1.measurable).aestronglyMeasurable,
      hsys.2.2.2.1.integral_withDensity,
      show (fun y : ℝ ↦ sys.φ y • (sys.φ y / sys.φ y)) = sys.φ from
        funext fun y ↦ by rw [smul_eq_mul]; by_cases hy : sys.φ y = 0 <;> simp [hy],
      hsys.2.2.2.1.integral_eq_one]
  rw [hfac2, mul_one, integral_mp (measurePreserving_eval0 ψM) _ hm_w0.aestronglyMeasurable,
    hsys.2.2.1.integral_withDensity]
  simp only [smul_eq_mul]
  exact integral_euclid1
    (fun r ↦ unitUniformDensity r * Real.exp (if (1 / 2 : ℝ) < c + r then 1 else 0))

private lemma gammaNorm_thm5_base :
    gammaNorm thm5CounterexampleSys thm5CounterexampleProblem.Γ thm5ControlBase = Real.exp 1 := by
  rw [gammaNorm_def, show thm5ControlBase = fun _ _ ↦ euclid1 1 from rfl,
    integral_controlledMeasure_thm5_const 1]
  have heq_ind :
      (fun r : ℝ ↦ unitUniformDensity r * Real.exp (if (1 / 2 : ℝ) < 1 + r then 1 else 0)) =
        (Icc (-1 / 2 : ℝ) (1 / 2)).indicator
          (fun r ↦ Real.exp (if (1 / 2 : ℝ) < 1 + r then 1 else 0)) := by
    ext r; by_cases hr : r ∈ Icc (-1 / 2 : ℝ) (1 / 2)
    · rw [unitUniformDensity_of_mem hr, one_mul, Set.indicator_of_mem hr]
    · rw [unitUniformDensity_of_notMem hr, zero_mul, Set.indicator_of_notMem hr]
  rw [heq_ind, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc]
  have hcon : ∫ r in Ioc (-1 / 2 : ℝ) (1 / 2),
      Real.exp (if (1 / 2 : ℝ) < 1 + r then 1 else 0) =
      ∫ _ in Ioc (-1 / 2 : ℝ) (1 / 2), Real.exp 1 :=
    setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ by
      have hgt : (2⁻¹ : ℝ) < 1 + r := by linarith [hr.1]
      simp [hgt]
  rw [hcon, setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc,
    ENNReal.toReal_ofReal (by norm_num)]; norm_num

private lemma integral_controlledMeasure_thm5_gaslight :
    ∫ ω, Real.exp (thm5CounterexampleSys.μ * thm5CounterexampleProblem.Γ
        (stateTraj thm5CounterexampleSys thm5ControlGaslight ω (Fin.last 1)))
      ∂(controlledMeasure thm5CounterexampleSys thm5ControlGaslight) = 1 := by
  rw [show thm5ControlGaslight = fun _ _ ↦ euclid1 0 from by ext _ _ _; simp [thm5ControlGaslight],
    integral_controlledMeasure_thm5_const 0]
  have heq : (fun r : ℝ ↦ unitUniformDensity r * Real.exp (if (1 / 2 : ℝ) < 0 + r then 1 else 0)) =
      unitUniformDensity := by
    ext r; by_cases hr : r ∈ Icc (-1 / 2 : ℝ) (1 / 2)
    · have hnot : ¬ ((1 / 2 : ℝ) < 0 + r) := by linarith [hr.2]
      rw [unitUniformDensity_of_mem hr, one_mul, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot),
        Real.exp_zero]
    · rw [unitUniformDensity_of_notMem hr, zero_mul]
  rw [heq, isProbDensity_unitUniformDensity.integral_eq_one]

private lemma thm5_gaslighterCost_eq (φo : GaslightingEffort 1) :
    gaslighterCost thm5CounterexampleSys thm5CounterexampleProblem.Γ
      thm5CounterexampleProblem.H thm5ControlGaslight thm5ControlBase φo =
      1 - Real.exp 1 + 1 * ∫ y, unitUniformDensity y *
        obsInvDeviation (φo 0) unitUniformDensity y := by
  rw [gaslighterCost_def, Fin.sum_univ_one, integral_controlledMeasure_thm5_gaslight,
    gammaNorm_thm5_base]; rfl

private lemma thm5_dm_opt (φo : GaslightingEffort 1) (hm : Measurable (φo 0)) :
    (∀ u, Measurable (u 0) → gaslightDMCost thm5CounterexampleSys φo thm5ControlGaslight ≤
        gaslightDMCost thm5CounterexampleSys φo u) ∧
      (∀ u, Measurable (u 0) → infoStateCost thm5CounterexampleSys thm5ControlBase ≤
        infoStateCost thm5CounterexampleSys u) := by
  have hsys := isControlSystem_thm5CounterexampleSys
  refine ⟨fun u _ ↦ ?_, fun u _ ↦ ?_⟩
  · rw [gaslightDMCost_K1_eq_of_h_L_Phi_zero _ hsys rfl rfl rfl φo hm thm5ControlGaslight,
      gaslightDMCost_K1_eq_of_h_L_Phi_zero _ hsys rfl rfl rfl φo hm u]
  · rw [infoStateCost_K1_eq_one_of_h_L_Phi_zero _ hsys rfl rfl rfl thm5ControlBase,
      infoStateCost_K1_eq_one_of_h_L_Phi_zero _ hsys rfl rfl rfl u]

/-- **Stackelberg estimation-bound counterexample (`φo = skewedUniformDensity`)**: explicit `K = 1`
counterexample with `supportMass = 1`, `d₀ = 0`, `H = t * ∫ φ * obsInvDeviation` (`t = 1`),
`u_base ≡ 1`, `uo ≡ 0`, and `φo ≡ skewedUniformDensity`, satisfying all standing assumptions and
DM optimality, yet `gaslighterCost = 1 - Real.exp 1 + 2 / 3 < 2 / 3`. -/
theorem erratum5_estimation_skewed_counterexample :
    let sys := thm5CounterexampleSys
    let gp := thm5CounterexampleProblem
    let φo : GaslightingEffort 1 := fun _ ↦ skewedUniformDensity
    IsControlSystem sys ∧
    IsGaslighterProblem sys gp ∧
    IsGaslightingEffort φo ∧
    IsAdmissibleControl sys thm5ControlBase ∧
    IsAdmissibleControl sys thm5ControlGaslight ∧
    (∀ u, Measurable (u 0) → gaslightDMCost sys φo thm5ControlGaslight ≤ gaslightDMCost sys φo u) ∧
    (∀ u, Measurable (u 0) → infoStateCost sys thm5ControlBase ≤ infoStateCost sys u) ∧
    (∫ y, sys.φ y * obsInvDeviation (φo 0) sys.φ y = 2 / 3) ∧
    gaslighterCost sys gp.Γ gp.H thm5ControlGaslight thm5ControlBase φo =
      1 - Real.exp 1 + 2 / 3 ∧
    gaslighterCost sys gp.Γ gp.H thm5ControlGaslight thm5ControlBase φo < 2 / 3 := by
  intro sys gp φo
  have hexp : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have hopt := thm5_dm_opt φo skewedUniformDensity_measurable
  have hcost : gaslighterCost sys gp.Γ gp.H thm5ControlGaslight thm5ControlBase φo =
      1 - Real.exp 1 + 2 / 3 := by
    dsimp only [sys, gp, φo]; rw [thm5_gaslighterCost_eq,
      integral_unitUniform_mul_obsInvDeviation_skewed, one_mul]
  exact ⟨isControlSystem_thm5CounterexampleSys, isGaslighterProblem_thm5Counterexample,
    isGaslightingEffort_skewedUniform 1, isAdmissibleControl_thm5ControlBase,
    isAdmissibleControl_thm5ControlGaslight, hopt.1, hopt.2,
    integral_unitUniform_mul_obsInvDeviation_skewed, hcost, by linarith⟩

/-- **Stackelberg estimation-bound counterexample (strict `< sBar` case)**: when
`φo ≡ unitUniformDensity` (`H = 0`), for every `sBar > 0` the stealthiness condition holds
strictly (`0 < sBar`), yet `gaslighterCost = 1 - Real.exp 1 < 0 < 1 * 1 * sBar`. -/
theorem erratum5_estimation_strict_counterexample (sBar : ℝ) (hsBar : 0 < sBar) :
    let sys := thm5CounterexampleSys
    let gp := thm5CounterexampleProblem
    let φo : GaslightingEffort 1 := fun _ ↦ unitUniformDensity
    IsControlSystem sys ∧
    IsGaslighterProblem sys gp ∧
    IsGaslightingEffort φo ∧
    IsAdmissibleControl sys thm5ControlBase ∧
    IsAdmissibleControl sys thm5ControlGaslight ∧
    (∀ u, Measurable (u 0) → gaslightDMCost sys φo thm5ControlGaslight ≤ gaslightDMCost sys φo u) ∧
    (∀ u, Measurable (u 0) → infoStateCost sys thm5ControlBase ≤ infoStateCost sys u) ∧
    (∫ y, sys.φ y * obsInvDeviation (φo 0) sys.φ y < sBar) ∧
    gaslighterCost sys gp.Γ gp.H thm5ControlGaslight thm5ControlBase φo = 1 - Real.exp 1 ∧
    gaslighterCost sys gp.Γ gp.H thm5ControlGaslight thm5ControlBase φo < 1 * 1 * sBar := by
  intro sys gp φo
  have hexp : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have hopt := thm5_dm_opt φo unitUniformDensity_measurable
  have hzero : ∫ y, sys.φ y * obsInvDeviation (φo 0) sys.φ y = 0 := by
    rw [show (fun y ↦ sys.φ y * obsInvDeviation (φo 0) sys.φ y) = fun _ ↦ (0 : ℝ) from
      funext fun y ↦ by dsimp only [sys, thm5CounterexampleSys, φo]; simp [obsInvDeviation_def],
      integral_zero]
  have hcost : gaslighterCost sys gp.Γ gp.H thm5ControlGaslight thm5ControlBase φo =
      1 - Real.exp 1 := by
    dsimp only [sys, gp, φo]; rw [thm5_gaslighterCost_eq]
    rw [show ∫ y, unitUniformDensity y *
        obsInvDeviation unitUniformDensity unitUniformDensity y = 0 from hzero, mul_zero, add_zero]
  exact ⟨isControlSystem_thm5CounterexampleSys, isGaslighterProblem_thm5Counterexample,
    fun _ ↦ isProbDensity_unitUniformDensity, isAdmissibleControl_thm5ControlBase,
    isAdmissibleControl_thm5ControlGaslight, hopt.1, hopt.2, by linarith, hcost, by linarith⟩

end

end Papers.arxiv_2304_01134
