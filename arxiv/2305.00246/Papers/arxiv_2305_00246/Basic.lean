module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michel Dekking, Karoly Simon, Balazs
   Szekely, Nora Szekeres, "The interior of randomly perturbed self-similar sets on the line",
   arXiv:2305.00246, https://arxiv.org/abs/2305.00246, DOI:
   https://doi.org/10.1016/j.aim.2024.109724. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.IteratedFunctionSystem.ExponentialSeparation
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.ProductMeasure

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Order.IntermediateValue

/-!
# Random Iterated Function Systems on the Line

Foundational formalization of Section 2 (and the subsystem construction of Section 3) of
Michel Dekking, Károly Simon, Balázs Székely, and Nóra Szekeres,
*The interior of randomly perturbed self-similar sets on the line* (`arXiv:2305.00246`).

## Main declarations and source correspondence

- `Papers.arxiv_2305_00246.IsOpenIntervalDensity`,
  `Papers.arxiv_2305_00246.densityConv`: open-interval densities closed under scaling,
  translation, and convolution.
- `\label{def:RIFS}`, `\label{Probspace}`: `RandomIFS`, `SampleSpace`, `RandomIFS.probMeasure`,
  `RandomIFS.rWord`, `RandomIFS.TWord`, `RandomIFS.iterMap`.
- `\label{y84}`, `\label{y83}`: `RandomIFS.IsSupportingInterval`,
  `RandomIFS.exists_isSupportingInterval`, `RandomIFS.codingMap`, `RandomIFS.attractor`,
  `RandomIFS.attractorOn`, `RandomIFS.attractor_eq_attractorOn`.
- `\label{eq:S_dim}`: `RandomIFS.simDim`, `RandomIFS.sum_abs_r_rpow_simDim`,
  `RandomIFS.simDim_eq_dynamics`.
- `\label{def:nthorder}`, `\label{y90}`:
  `RandomIFS.prefixFreeSystem`, `RandomIFS.nthOrder`, `RandomIFS.subsystem`,
  `RandomIFS.exists_positive_subRIFS`, and the concrete witness `uniformTwoThirdsRIFS`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal Topology

namespace Papers.arxiv_2305_00246

/-! ### Open-interval probability densities -/

/-- A function `φ : ℝ → ℝ` is an open-interval probability density centered at `t` with
half-width `θ > 0` if it is strictly positive, bounded, and continuous on `(t - θ, t + θ)`,
vanishes outside `(t - θ, t + θ)`, and integrates to `1`. -/
def IsOpenIntervalDensity (φ : ℝ → ℝ) (t θ : ℝ) : Prop :=
  0 < θ ∧ (∀ x ∈ Ioo (t - θ) (t + θ), 0 < φ x) ∧ (∀ x ∉ Ioo (t - θ) (t + θ), φ x = 0) ∧
  ContinuousOn φ (Ioo (t - θ) (t + θ)) ∧ BddAbove (range φ) ∧ ∫ x, φ x = 1

lemma isOpenIntervalDensity_def (φ : ℝ → ℝ) (t θ : ℝ) :
    IsOpenIntervalDensity φ t θ ↔
      0 < θ ∧ (∀ x ∈ Ioo (t - θ) (t + θ), 0 < φ x) ∧ (∀ x ∉ Ioo (t - θ) (t + θ), φ x = 0) ∧
      ContinuousOn φ (Ioo (t - θ) (t + θ)) ∧ BddAbove (range φ) ∧ ∫ x, φ x = 1 := Iff.rfl

/-- Convolution of two real functions on `ℝ` with respect to Lebesgue measure. -/
noncomputable def densityConv (φ₁ φ₂ : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y, φ₁ (x - y) * φ₂ y

lemma densityConv_def (φ₁ φ₂ : ℝ → ℝ) (x : ℝ) :
    densityConv φ₁ φ₂ x = ∫ y, φ₁ (x - y) * φ₂ y := rfl

private lemma mem_Ioo_iff_abs_sub_lt {x t θ : ℝ} : x ∈ Ioo (t - θ) (t + θ) ↔ |x - t| < θ :=
  ⟨fun ⟨h1, h2⟩ ↦ abs_lt.2 ⟨by linarith, by linarith⟩,
   fun h ↦ let ⟨h1, h2⟩ := abs_lt.1 h; ⟨by linarith, by linarith⟩⟩

namespace IsOpenIntervalDensity

variable {φ φ₁ φ₂ : ℝ → ℝ} {t θ t₁ θ₁ t₂ θ₂ : ℝ}

lemma θ_pos (h : IsOpenIntervalDensity φ t θ) : 0 < θ := h.1
lemma pos_of_mem (h : IsOpenIntervalDensity φ t θ) {x : ℝ} (hx : x ∈ Ioo (t - θ) (t + θ)) :
    0 < φ x := h.2.1 x hx
lemma eq_zero_of_not_mem (h : IsOpenIntervalDensity φ t θ) {x : ℝ}
    (hx : x ∉ Ioo (t - θ) (t + θ)) : φ x = 0 := h.2.2.1 x hx
lemma continuousOn (h : IsOpenIntervalDensity φ t θ) : ContinuousOn φ (Ioo (t - θ) (t + θ)) :=
  h.2.2.2.1
lemma bddAbove (h : IsOpenIntervalDensity φ t θ) : BddAbove (range φ) := h.2.2.2.2.1
lemma integral_eq_one (h : IsOpenIntervalDensity φ t θ) : ∫ x, φ x = 1 := h.2.2.2.2.2

lemma nonneg (h : IsOpenIntervalDensity φ t θ) (x : ℝ) : 0 ≤ φ x := by
  by_cases hx : x ∈ Ioo (t - θ) (t + θ)
  · exact (h.pos_of_mem hx).le
  · simp [h.eq_zero_of_not_mem hx]
lemma eq_indicator (h : IsOpenIntervalDensity φ t θ) : φ = (Ioo (t - θ) (t + θ)).indicator φ := by
  ext x; by_cases hx : x ∈ Ioo (t - θ) (t + θ) <;> simp [hx, h.eq_zero_of_not_mem]
lemma measurable (h : IsOpenIntervalDensity φ t θ) : Measurable φ := by
  classical
  have hpw : φ = (Ioo (t - θ) (t + θ)).piecewise φ 0 := by
    ext x; by_cases hx : x ∈ Ioo (t - θ) (t + θ) <;> simp [Set.piecewise, hx, h.eq_zero_of_not_mem]
  exact hpw ▸ h.continuousOn.measurable_piecewise continuous_zero.continuousOn measurableSet_Ioo
lemma integrable (h : IsOpenIntervalDensity φ t θ) : Integrable φ := by
  obtain ⟨M, hM⟩ := h.bddAbove
  rw [h.eq_indicator, integrable_indicator_iff measurableSet_Ioo]
  refine (integrableOn_const (C := max M 0) (by simp)).mono'
    h.measurable.aestronglyMeasurable.restrict (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (h.nonneg x)]; exact le_trans (hM ⟨x, rfl⟩) (le_max_left M 0)
lemma lintegral_ofReal_eq_one (h : IsOpenIntervalDensity φ t θ) :
    ∫⁻ x, ENNReal.ofReal (φ x) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal h.integrable (ae_of_all _ h.nonneg),
    h.integral_eq_one, ENNReal.ofReal_one]
lemma isProbabilityMeasure_withDensity (h : IsOpenIntervalDensity φ t θ) :
    IsProbabilityMeasure (volume.withDensity (fun x ↦ ENNReal.ofReal (φ x))) :=
  ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact h.lintegral_ofReal_eq_one⟩
lemma withDensity_compl_Ioo_eq_zero (h : IsOpenIntervalDensity φ t θ) :
    volume.withDensity (fun x ↦ ENNReal.ofReal (φ x)) (Ioo (t - θ) (t + θ))ᶜ = 0 := by
  rw [withDensity_apply _ measurableSet_Ioo.compl,
    setLIntegral_congr_fun measurableSet_Ioo.compl
      (fun x hx ↦ by rw [h.eq_zero_of_not_mem hx, ENNReal.ofReal_zero]), lintegral_zero]
lemma withDensity_Ioo_eq_one (h : IsOpenIntervalDensity φ t θ) :
    volume.withDensity (fun x ↦ ENNReal.ofReal (φ x)) (Ioo (t - θ) (t + θ)) = 1 := by
  have _ := h.isProbabilityMeasure_withDensity
  exact (prob_compl_eq_zero_iff measurableSet_Ioo).1 h.withDensity_compl_Ioo_eq_zero

private lemma map_withDensity_of_inv {ψ : ℝ → ℝ} (hφ : Measurable φ) (hψ : Measurable ψ)
    {e g : ℝ → ℝ} (he : Measurable e) (hg : Measurable g) (hge : ∀ x, g (e x) = x) (c : ℝ≥0∞)
    (hmap : volume.map e = c • volume)
    (hEq : ∀ y, c * ENNReal.ofReal (φ (g y)) = ENNReal.ofReal (ψ y)) :
    (volume.withDensity fun x ↦ ENNReal.ofReal (φ x)).map e =
      volume.withDensity fun x ↦ ENNReal.ofReal (ψ x) := by
  refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
  have hmg : Measurable fun y ↦ ENNReal.ofReal (φ (g y)) * f y := (hφ.comp hg).ennreal_ofReal.mul hf
  rw [lintegral_map hf he,
    show ∫⁻ a, f (e a) ∂(volume.withDensity fun x ↦ ENNReal.ofReal (φ x)) =
      ∫⁻ a, ENNReal.ofReal (φ a) * f (e a) from
      lintegral_withDensity_eq_lintegral_mul _ hφ.ennreal_ofReal (hf.comp he),
    show ∫⁻ a, f a ∂(volume.withDensity fun x ↦ ENNReal.ofReal (ψ x)) =
      ∫⁻ a, ENNReal.ofReal (ψ a) * f a from
      lintegral_withDensity_eq_lintegral_mul _ hψ.ennreal_ofReal hf,
    show ∫⁻ x, ENNReal.ofReal (φ x) * f (e x) =
      ∫⁻ y, ENNReal.ofReal (φ (g y)) * f y ∂(volume.map e) by
      rw [lintegral_map hmg he]; exact lintegral_congr fun x ↦ by rw [hge],
    hmap, lintegral_smul_measure, smul_eq_mul, ← lintegral_const_mul _ hmg]
  exact lintegral_congr fun y ↦ by rw [← mul_assoc, hEq]

/-- Scaling a density by `r ≠ 0` yields an open-interval density on `(r * t, |r| * θ)`. -/
lemma scale (h : IsOpenIntervalDensity φ t θ) {r : ℝ} (hr : r ≠ 0) :
    IsOpenIntervalDensity (fun x ↦ |r|⁻¹ * φ (x / r)) (r * t) (|r| * θ) := by
  have habs : 0 < |r| := abs_pos.2 hr
  have hmem : ∀ x, x ∈ Ioo (r * t - |r| * θ) (r * t + |r| * θ) ↔
      x / r ∈ Ioo (t - θ) (t + θ) := fun x ↦ by
    rw [mem_Ioo_iff_abs_sub_lt, mem_Ioo_iff_abs_sub_lt,
      show x / r - t = (x - r * t) / r by field_simp, abs_div, div_lt_iff₀ habs, mul_comm θ]
  refine ⟨mul_pos habs h.θ_pos, fun x hx ↦ mul_pos (inv_pos.2 habs) (h.pos_of_mem ((hmem x).1 hx)),
    fun x hx ↦ by simp [h.eq_zero_of_not_mem (fun h' ↦ hx ((hmem x).2 h'))],
    ContinuousOn.mul continuousOn_const
      (h.continuousOn.comp (continuous_id.div_const r).continuousOn fun x hx ↦ (hmem x).1 hx),
    ?_, by rw [integral_const_mul, Measure.integral_comp_div φ r, smul_eq_mul, h.integral_eq_one,
      mul_one, inv_mul_cancel₀ habs.ne']⟩
  obtain ⟨M, hM⟩ := h.bddAbove
  exact ⟨|r|⁻¹ * max M 0, fun _ ⟨x, hx⟩ ↦ hx ▸ mul_le_mul_of_nonneg_left
    (le_trans (hM ⟨x / r, rfl⟩) (le_max_left M 0)) (inv_nonneg.2 habs.le)⟩

/-- Pushing forward a measure with density `φ` by `(r * ·)` scales its density. -/
lemma map_mul_withDensity (h : IsOpenIntervalDensity φ t θ) {r : ℝ} (hr : r ≠ 0) :
    (volume.withDensity (fun x ↦ ENNReal.ofReal (φ x))).map (r * ·) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (|r|⁻¹ * φ (x / r))) :=
  map_withDensity_of_inv h.measurable (h.scale hr).measurable (measurable_const_mul r)
    (measurable_id.div_const r) (fun x ↦ mul_div_cancel_left₀ x hr) (ENNReal.ofReal |r⁻¹|)
    (by simpa [smul_eq_mul, Module.finrank_self] using
      Measure.map_addHaar_smul (volume : Measure ℝ) hr)
    fun y ↦ by dsimp only [id]; rw [← ENNReal.ofReal_mul (abs_nonneg _), abs_inv]

/-- Translating a density by `c` yields an open-interval density on `(t + c, θ)`. -/
lemma translate (h : IsOpenIntervalDensity φ t θ) (c : ℝ) :
    IsOpenIntervalDensity (fun x ↦ φ (x - c)) (t + c) θ := by
  have hmem : ∀ x, x ∈ Ioo (t + c - θ) (t + c + θ) ↔ x - c ∈ Ioo (t - θ) (t + θ) := fun x ↦ by
    rw [mem_Ioo_iff_abs_sub_lt, mem_Ioo_iff_abs_sub_lt, sub_add_eq_sub_sub, sub_right_comm]
  refine ⟨h.θ_pos, fun x hx ↦ h.pos_of_mem ((hmem x).1 hx),
    fun x hx ↦ h.eq_zero_of_not_mem (fun h' ↦ hx ((hmem x).2 h')),
    h.continuousOn.comp (continuous_id.sub continuous_const).continuousOn
      (fun x hx ↦ (hmem x).1 hx), ?_, by rw [integral_sub_right_eq_self φ c, h.integral_eq_one]⟩
  obtain ⟨M, hM⟩ := h.bddAbove; exact ⟨M, fun _ ⟨x, hx⟩ ↦ hx ▸ hM ⟨x - c, rfl⟩⟩

/-- Pushing forward a measure with density `φ` by `(· + c)` translates its density. -/
lemma map_add_withDensity (h : IsOpenIntervalDensity φ t θ) (c : ℝ) :
    (volume.withDensity (fun x ↦ ENNReal.ofReal (φ x))).map (· + c) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (φ (x - c))) :=
  map_withDensity_of_inv h.measurable (h.translate c).measurable (measurable_add_const c)
    (measurable_sub_const c) (fun x ↦ add_sub_cancel_right x c) 1
    (by rw [one_smul]; exact map_add_right_eq_self volume c) fun _ ↦ one_mul _

private lemma integrable_mul_shift (h₁ : IsOpenIntervalDensity φ₁ t₁ θ₁)
    (h₂ : IsOpenIntervalDensity φ₂ t₂ θ₂) (x : ℝ) : Integrable (fun y ↦ φ₁ (x - y) * φ₂ y) := by
  obtain ⟨M₁, hM₁⟩ := h₁.bddAbove
  refine (h₂.integrable.const_mul (max M₁ 0)).mono'
    (((h₁.measurable.comp (measurable_const.sub measurable_id)).mul h₂.measurable)
      |>.aestronglyMeasurable) (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (h₁.nonneg _) (h₂.nonneg _))]
  exact mul_le_mul_of_nonneg_right (le_trans (hM₁ ⟨x - y, rfl⟩) (le_max_left M₁ 0)) (h₂.nonneg y)

/-- The convolution `densityConv φ₁ φ₂` of two open-interval densities is continuous on `ℝ`. -/
lemma continuous_densityConv (h₁ : IsOpenIntervalDensity φ₁ t₁ θ₁)
    (h₂ : IsOpenIntervalDensity φ₂ t₂ θ₂) : Continuous (densityConv φ₁ φ₂) := by
  obtain ⟨M₁, hM₁⟩ := h₁.bddAbove; rw [continuous_iff_continuousAt]; intro x₀
  refine continuousAt_of_dominated (F := fun x y ↦ φ₁ (x - y) * φ₂ y)
    (bound := fun y ↦ max M₁ 0 * φ₂ y)
    (Eventually.of_forall fun x ↦ ((h₁.measurable.comp (measurable_const.sub measurable_id)).mul
      h₂.measurable).aestronglyMeasurable) (Eventually.of_forall fun x ↦ ae_of_all _ fun y ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (h₁.nonneg _) (h₂.nonneg _))]
      exact mul_le_mul_of_nonneg_right (le_trans (hM₁ ⟨x - y, rfl⟩) (le_max_left M₁ 0))
        (h₂.nonneg y)) (h₂.integrable.const_mul _) ?_
  have hfin : ({x₀ - (t₁ - θ₁), x₀ - (t₁ + θ₁)} : Set ℝ).Finite := (Set.finite_singleton _).insert _
  filter_upwards [compl_mem_ae_iff.2 (hfin.measure_zero volume)] with y hy
  simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hy
  refine ContinuousAt.mul ?_ continuousAt_const
  by_cases hmem : x₀ - y ∈ Ioo (t₁ - θ₁) (t₁ + θ₁)
  · exact ContinuousAt.comp (g := φ₁) (f := fun x ↦ x - y)
      (h₁.continuousOn.continuousAt (isOpen_Ioo.mem_nhds hmem))
      (continuous_id.sub continuous_const).continuousAt
  · have hcompl : x₀ - y ∈ (Icc (t₁ - θ₁) (t₁ + θ₁))ᶜ := fun hIcc ↦
      hmem ⟨lt_of_le_of_ne hIcc.1 fun h ↦ hy.1 (by linarith),
        lt_of_le_of_ne hIcc.2 fun h ↦ hy.2 (by linarith)⟩
    refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [(isClosed_Icc.isOpen_compl.preimage
      (continuous_id.sub continuous_const)).mem_nhds hcompl] with x hx
    exact (h₁.eq_zero_of_not_mem fun h' ↦ hx (Ioo_subset_Icc_self h')).symm

/-- Convolution preserves open-interval densities, adding centers and half-widths. -/
lemma conv (h₁ : IsOpenIntervalDensity φ₁ t₁ θ₁) (h₂ : IsOpenIntervalDensity φ₂ t₂ θ₂) :
    IsOpenIntervalDensity (densityConv φ₁ φ₂) (t₁ + t₂) (θ₁ + θ₂) := by
  obtain ⟨M₁, hM₁⟩ := h₁.bddAbove
  refine ⟨add_pos h₁.θ_pos h₂.θ_pos, ?_, ?_, (h₁.continuous_densityConv h₂).continuousOn, ?_, ?_⟩
  · intro x hx
    rw [densityConv_def, integral_pos_iff_support_of_nonneg
      (fun y ↦ mul_nonneg (h₁.nonneg _) (h₂.nonneg _)) (h₁.integrable_mul_shift h₂ x)]
    have ha_lt_b : max (t₂ - θ₂) (x - (t₁ + θ₁)) < min (t₂ + θ₂) (x - (t₁ - θ₁)) := by
      simp only [max_lt_iff, lt_min_iff]; have := h₁.θ_pos; have := h₂.θ_pos; rcases hx with ⟨_, _⟩
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    refine lt_of_lt_of_le (by rw [Real.volume_Ioo, ENNReal.ofReal_pos]; exact sub_pos.2 ha_lt_b)
      (measure_mono fun y hy ↦ ?_)
    simp only [mem_Ioo, max_lt_iff, lt_min_iff] at hy
    exact (mul_pos (h₁.pos_of_mem ⟨by linarith, by linarith⟩) (h₂.pos_of_mem ⟨hy.1.1, hy.2.1⟩)).ne'
  · intro x hx; rw [densityConv_def]
    have hzero : ∀ y, φ₁ (x - y) * φ₂ y = 0 := fun y ↦ by
      by_cases hy : y ∈ Ioo (t₂ - θ₂) (t₂ + θ₂)
      · have hxy : x - y ∉ Ioo (t₁ - θ₁) (t₁ + θ₁) := fun hxy ↦
          hx ⟨by linarith [hxy.1, hy.1], by linarith [hxy.2, hy.2]⟩
        simp [h₁.eq_zero_of_not_mem hxy]
      · simp [h₂.eq_zero_of_not_mem hy]
    simp [hzero]
  · refine ⟨max M₁ 0, fun _ ⟨x, hx⟩ ↦ hx ▸ ?_⟩; rw [densityConv_def]
    calc ∫ y, φ₁ (x - y) * φ₂ y ≤ ∫ y, max M₁ 0 * φ₂ y :=
      integral_mono (h₁.integrable_mul_shift h₂ x) (h₂.integrable.const_mul _) fun y ↦
        mul_le_mul_of_nonneg_right (le_trans (hM₁ ⟨x - y, rfl⟩) (le_max_left M₁ 0))
          (h₂.nonneg y)
      _ = max M₁ 0 := by rw [integral_const_mul, h₂.integral_eq_one, mul_one]
  · have hmp : MeasurePreserving (fun p : ℝ × ℝ ↦ (p.1 - p.2, p.2))
        (volume.prod volume) (volume.prod volume) := by
      have hswap := (MeasurePreserving.id (μ := (volume : Measure ℝ))).prod
        (Measure.measurePreserving_neg (volume : Measure ℝ))
      convert (hswap.comp (measurePreserving_add_prod (volume : Measure ℝ)
        (volume : Measure ℝ))).comp hswap using 1; ext ⟨a, b⟩ <;> simp [sub_eq_add_neg]
    have hprod : Integrable (Function.uncurry fun x y : ℝ ↦ φ₁ (x - y) * φ₂ y)
        (volume.prod volume) :=
      hmp.integrable_comp_of_integrable (h₁.integrable.mul_prod h₂.integrable)
    rw [show ∫ x, densityConv φ₁ φ₂ x = ∫ x, ∫ y, φ₁ (x - y) * φ₂ y from rfl,
      integral_integral_swap hprod]
    simp_rw [integral_mul_const, integral_sub_right_eq_self φ₁ _, h₁.integral_eq_one, one_mul]
    exact h₂.integral_eq_one

/-- Additive convolution of measures with densities `φ₁`, `φ₂` has density `densityConv φ₁ φ₂`. -/
lemma conv_withDensity (h₁ : IsOpenIntervalDensity φ₁ t₁ θ₁)
    (h₂ : IsOpenIntervalDensity φ₂ t₂ θ₂) :
    volume.withDensity (fun x ↦ ENNReal.ofReal (φ₁ x)) ∗
      volume.withDensity (fun x ↦ ENNReal.ofReal (φ₂ x)) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (densityConv φ₁ φ₂ x)) := by
  rw [conv_withDensity_eq_lconvolution h₁.measurable.ennreal_ofReal h₂.measurable.ennreal_ofReal]
  congr 1; ext x; rw [lconvolution_def]
  simp_rw [show ∀ y, ENNReal.ofReal (φ₁ y) * ENNReal.ofReal (φ₂ (-y + x)) =
    ENNReal.ofReal (φ₁ y * φ₂ (x - y)) from fun y ↦ by
    rw [neg_add_eq_sub, ENNReal.ofReal_mul (h₁.nonneg y)]]
  have hmp : MeasurePreserving (fun y : ℝ ↦ x - y) volume volume := by
    rw [show (fun y : ℝ ↦ x - y) = (fun y ↦ x + y) ∘ (fun y ↦ -y) by ext y; simp [sub_eq_add_neg]]
    exact (measurePreserving_add_left volume x).comp (Measure.measurePreserving_neg volume)
  have hmg : Measurable (fun y : ℝ ↦ ENNReal.ofReal (φ₁ y * φ₂ (x - y))) :=
    (h₁.measurable.mul (h₂.measurable.comp (measurable_const.sub measurable_id))).ennreal_ofReal
  rw [show ∫⁻ y, ENNReal.ofReal (φ₁ y * φ₂ (x - y)) = ∫⁻ y, ENNReal.ofReal (φ₁ (x - y) * φ₂ y) by
      rw [← hmp.lintegral_comp hmg]; exact lintegral_congr fun y ↦ by simp [sub_sub_cancel],
    ← ofReal_integral_eq_lintegral_ofReal (h₁.integrable_mul_shift h₂ x)
      (ae_of_all _ fun y ↦ mul_nonneg (h₁.nonneg _) (h₂.nonneg _)), densityConv_def]

/-- If `X`, `Y` are independent with densities `φ₁`, `φ₂`, then `X + Y` has density
`densityConv φ₁ φ₂`. -/
lemma map_add_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y) (hInd : IndepFun X Y μ)
    (h₁ : IsOpenIntervalDensity φ₁ t₁ θ₁) (h₂ : IsOpenIntervalDensity φ₂ t₂ θ₂)
    (hlawX : μ.map X = volume.withDensity (fun x ↦ ENNReal.ofReal (φ₁ x)))
    (hlawY : μ.map Y = volume.withDensity (fun x ↦ ENNReal.ofReal (φ₂ x))) :
    μ.map (fun ω ↦ X ω + Y ω) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (densityConv φ₁ φ₂ x)) := by
  change μ.map (X + Y) = _
  rw [hInd.map_add_eq_map_conv_map hX hY, hlawX, hlawY, h₁.conv_withDensity h₂]

/-- Negating a density `φ` yields an open-interval density `y ↦ φ (-y)` centered at `-t`. -/
lemma neg (h : IsOpenIntervalDensity φ t θ) : IsOpenIntervalDensity (fun y ↦ φ (-y)) (-t) θ := by
  have hsc := h.scale (r := -1) (by norm_num)
  rw [show (fun x : ℝ ↦ |(-1 : ℝ)|⁻¹ * φ (x / -1)) = fun y ↦ φ (-y) by ext y; simp [div_neg]] at hsc
  simpa using hsc

/-- If `X`, `Y` are independent with densities `φ₁`, `φ₂`, then `X - Y` has density
`densityConv φ₁ (fun y ↦ φ₂ (-y))`. -/
lemma map_sub_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y) (hInd : IndepFun X Y μ)
    (h₁ : IsOpenIntervalDensity φ₁ t₁ θ₁) (h₂ : IsOpenIntervalDensity φ₂ t₂ θ₂)
    (hlawX : μ.map X = volume.withDensity (fun x ↦ ENNReal.ofReal (φ₁ x)))
    (hlawY : μ.map Y = volume.withDensity (fun x ↦ ENNReal.ofReal (φ₂ x))) :
    μ.map (fun ω ↦ X ω - Y ω) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (densityConv φ₁ (fun y ↦ φ₂ (-y)) x)) := by
  have hnegY : μ.map (fun ω ↦ -Y ω) = volume.withDensity (fun x ↦ ENNReal.ofReal (φ₂ (-x))) := by
    rw [show (fun ω ↦ -Y ω) = (fun x : ℝ ↦ (-1 : ℝ) * x) ∘ Y by ext ω; simp,
      ← Measure.map_map (measurable_const_mul (-1 : ℝ)) hY, hlawY,
      h₂.map_mul_withDensity (r := -1) (by norm_num)]
    congr 1; ext x; simp [div_neg]
  rw [show (fun ω ↦ X ω - Y ω) = (fun ω ↦ X ω + (-Y ω)) by ext ω; ring]
  exact h₁.map_add_of_indepFun hX hY.neg hInd.neg_right h₂.neg hlawX hnegY

end IsOpenIntervalDensity

/-! ### Random Iterated Function Systems -/

/-- A Random Iterated Function System (RIFS) of size `L` on `ℝ`. -/
structure RandomIFS (L : ℕ) where
  /-- Deterministic contraction ratios `r_1, ..., r_L ∈ (-1, 1) \ {0}`. -/
  r : Fin L → ℝ
  /-- Centers `t_1, ..., t_L` of the translation density support intervals. -/
  t : Fin L → ℝ
  /-- Positive half-widths `θ_1, ..., θ_L` of the translation density support intervals. -/
  θ : Fin L → ℝ
  /-- Marginal translation density functions `φ_1, ..., φ_L`. -/
  φ : Fin L → ℝ → ℝ
  /-- Joint distribution of the translation vector `(D_1, ..., D_L)`. -/
  law : Measure (Fin L → ℝ)
  /-- `law` is a probability measure. -/
  isProb_law : IsProbabilityMeasure law
  /-- Every contraction ratio is nonzero. -/
  r_ne_zero : ∀ i, r i ≠ 0
  /-- Every contraction ratio satisfies `|r_i| < 1`. -/
  abs_r_lt_one : ∀ i, |r i| < 1
  /-- Each `φ_i` is an open-interval density on `(t_i - θ_i, t_i + θ_i)`. -/
  isDensity : ∀ i, IsOpenIntervalDensity (φ i) (t i) (θ i)
  /-- The `i`-th marginal of `law` has density `φ_i`. -/
  marginal_law : ∀ i, law.map (fun v ↦ v i) = volume.withDensity (fun x ↦ ENNReal.ofReal (φ i x))

/-- Ambient sample space `Ω = (ℝ^L)^𝒯` indexed by finite words. -/
abbrev SampleSpace (L : ℕ) : Type := List (Fin L) → (Fin L → ℝ)

/-- Subtree shift on the sample space: `(shiftSample ω w) u = ω (w ++ u)`. -/
def shiftSample {L : ℕ} (ω : SampleSpace L) (w : List (Fin L)) : SampleSpace L := fun u ↦ ω (w ++ u)
lemma shiftSample_def {L : ℕ} (ω : SampleSpace L) (w u : List (Fin L)) :
    shiftSample ω w u = ω (w ++ u) := rfl
@[simp] lemma shiftSample_nil {L : ℕ} (ω : SampleSpace L) : shiftSample ω [] = ω := rfl
@[simp] lemma shiftSample_append {L : ℕ} (ω : SampleSpace L) (u v : List (Fin L)) :
    shiftSample (shiftSample ω u) v = shiftSample ω (u ++ v) := by
  ext w i; simp [shiftSample, List.append_assoc]
lemma measurable_shiftSample {L : ℕ} (w : List (Fin L)) :
    Measurable (fun ω : SampleSpace L ↦ shiftSample ω w) :=
  measurable_pi_iff.2 fun u ↦ measurable_pi_apply (w ++ u)

namespace RandomIFS

variable {L : ℕ} (F : RandomIFS L)

/-- The translation law of `F` is a probability measure. -/
instance instIsProbabilityMeasureLaw : IsProbabilityMeasure F.law := F.isProb_law

/-- Ambient product probability measure `ℙ = ∏_{w ∈ 𝒯} law`. -/
noncomputable def probMeasure : Measure (SampleSpace L) :=
  Measure.infinitePi (fun _ : List (Fin L) ↦ F.law)
lemma probMeasure_def : F.probMeasure = Measure.infinitePi (fun _ : List (Fin L) ↦ F.law) := rfl

/-- `F.probMeasure` is a probability measure. -/
instance instIsProbabilityMeasureProbMeasure : IsProbabilityMeasure F.probMeasure := by
  rw [probMeasure_def]; infer_instance

/-- Shifting the sample tree by any word `w` preserves `F.probMeasure`. -/
lemma measurePreserving_shiftSample (w : List (Fin L)) :
    MeasurePreserving (fun ω : SampleSpace L ↦ shiftSample ω w) F.probMeasure F.probMeasure :=
  ⟨measurable_shiftSample w, by
    rw [probMeasure_def]
    exact Measure.map_infinitePi_infinitePi_of_inj (f := (w ++ ·)) (List.append_right_injective w)⟩

/-- The full-measure event where every translation `ω w i` lies in `(t i - θ i, t i + θ i)`. -/
def goodSampleSet : Set (SampleSpace L) :=
  {ω | ∀ w i, ω w i ∈ Ioo (F.t i - F.θ i) (F.t i + F.θ i)}
lemma goodSampleSet_def :
    F.goodSampleSet = {ω | ∀ w i, ω w i ∈ Ioo (F.t i - F.θ i) (F.t i + F.θ i)} := rfl
lemma shiftSample_mem_goodSampleSet {ω : SampleSpace L} (hω : ω ∈ F.goodSampleSet)
    (w : List (Fin L)) : shiftSample ω w ∈ F.goodSampleSet := fun u i ↦ hω (w ++ u) i

/-- The good sample set has probability `1`. -/
lemma probMeasure_goodSampleSet_eq_one : F.probMeasure F.goodSampleSet = 1 := by
  let box : Set (Fin L → ℝ) := {v | ∀ i, v i ∈ Ioo (F.t i - F.θ i) (F.t i + F.θ i)}
  have hmeas : MeasurableSet box := by
    rw [show box = ⋂ i : Fin L, (fun v : Fin L → ℝ ↦ v i) ⁻¹' Ioo (F.t i - F.θ i) (F.t i + F.θ i)
      by ext v; simp [box]]
    exact MeasurableSet.iInter fun i ↦ measurableSet_Ioo.preimage (measurable_pi_apply i)
  have hbox : F.law box = 1 := by
    rw [← prob_compl_eq_zero_iff hmeas, show boxᶜ = ⋃ i : Fin L,
      {v : Fin L → ℝ | v i ∉ Ioo (F.t i - F.θ i) (F.t i + F.θ i)} by ext v; simp [box]]
    refine measure_iUnion_null fun i ↦ (prob_compl_eq_zero_iff
      (measurableSet_Ioo.preimage (measurable_pi_apply i))).2 ?_
    change F.law ((fun v : Fin L → ℝ ↦ v i) ⁻¹' Ioo (F.t i - F.θ i) (F.t i + F.θ i)) = 1
    rw [← Measure.map_apply (measurable_pi_apply i) measurableSet_Ioo, F.marginal_law i,
      (F.isDensity i).withDensity_Ioo_eq_one]
  rw [show F.goodSampleSet = Set.univ.pi (fun _ : List (Fin L) ↦ box) by ext ω; simp [goodSampleSet,
      box], probMeasure_def, Measure.infinitePi_pi_univ _ (fun _ ↦ hmeas)]
  simp only [hbox, tprod_one]

/-! ### Word contraction ratios, translations, and iterated maps -/

/-- Contraction ratio `r_w = r_{i_1} ⋯ r_{i_n}` along a word `w : List (Fin L)`. -/
def rWord (w : List (Fin L)) : ℝ := (w.map F.r).prod
lemma rWord_def (w : List (Fin L)) : F.rWord w = (w.map F.r).prod := rfl
@[simp] lemma rWord_nil : F.rWord [] = 1 := rfl
@[simp] lemma rWord_cons (i : Fin L) (w : List (Fin L)) :
    F.rWord (i :: w) = F.r i * F.rWord w := by simp [rWord]
@[simp] lemma rWord_append (u v : List (Fin L)) :
    F.rWord (u ++ v) = F.rWord u * F.rWord v := by simp [rWord, List.prod_append]
lemma rWord_ne_zero (w : List (Fin L)) : F.rWord w ≠ 0 := by
  induction w with | nil => simp | cons i w ih => simp [mul_ne_zero (F.r_ne_zero i) ih]

lemma abs_rWord_le_one (w : List (Fin L)) : |F.rWord w| ≤ 1 := by
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [rWord_cons, abs_mul]
    exact le_trans (mul_le_mul_of_nonneg_left ih (abs_nonneg _))
      (by simpa using (F.abs_r_lt_one i).le)
lemma abs_rWord_lt_one {w : List (Fin L)} (hw : w ≠ []) : |F.rWord w| < 1 := by
  cases w with
  | nil => exact absurd rfl hw
  | cons i w =>
    rw [rWord_cons, abs_mul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (F.abs_rWord_le_one w) (abs_nonneg _))
      (by simpa using F.abs_r_lt_one i)

/-- Random translation `T_w(ω)` of the iterated contraction `f_w`. -/
def TWord (ω : SampleSpace L) : List (Fin L) → ℝ
  | [] => 0
  | i :: w => ω [] i + F.r i * TWord (shiftSample ω [i]) w
@[simp] lemma TWord_nil (ω : SampleSpace L) : F.TWord ω [] = 0 := rfl
@[simp] lemma TWord_cons (ω : SampleSpace L) (i : Fin L) (w : List (Fin L)) :
    F.TWord ω (i :: w) = ω [] i + F.r i * F.TWord (shiftSample ω [i]) w := rfl
lemma TWord_append (ω : SampleSpace L) (u v : List (Fin L)) :
    F.TWord ω (u ++ v) = F.TWord ω u + F.rWord u * F.TWord (shiftSample ω u) v := by
  induction u generalizing ω with
  | nil => simp
  | cons i u ih =>
    simp only [List.cons_append, TWord_cons, rWord_cons, ih]
    rw [shiftSample_append, List.singleton_append]; ring

/-- Center `t_w` of the support interval of `T_w`. -/
def tWord : List (Fin L) → ℝ | [] => 0 | i :: w => F.t i + F.r i * tWord w
@[simp] lemma tWord_nil : F.tWord [] = 0 := rfl
@[simp] lemma tWord_cons (i : Fin L) (w : List (Fin L)) :
    F.tWord (i :: w) = F.t i + F.r i * F.tWord w := rfl

/-- Half-width `θ_w` of the support interval of `T_w`. -/
def θWord : List (Fin L) → ℝ | [] => 0 | i :: w => F.θ i + |F.r i| * θWord w
@[simp] lemma θWord_nil : F.θWord [] = 0 := rfl
@[simp] lemma θWord_cons (i : Fin L) (w : List (Fin L)) :
    F.θWord (i :: w) = F.θ i + |F.r i| * F.θWord w := rfl
lemma θWord_pos {w : List (Fin L)} (hw : w ≠ []) : 0 < F.θWord w := by
  induction w with
  | nil => exact absurd rfl hw
  | cons i w ih =>
    rw [θWord_cons]; have := (F.isDensity i).θ_pos
    have hnn : 0 ≤ |F.r i| * F.θWord w := by
      cases w with | nil => simp | cons j u => exact mul_nonneg (abs_nonneg _) (ih (by simp)).le
    linarith

lemma TWord_mem_Ioo {ω : SampleSpace L} (hω : ω ∈ F.goodSampleSet) {w : List (Fin L)}
    (hw : w ≠ []) : F.TWord ω w ∈ Ioo (F.tWord w - F.θWord w) (F.tWord w + F.θWord w) := by
  induction w generalizing ω with
  | nil => exact absurd rfl hw
  | cons i w ih =>
    rw [TWord_cons, tWord_cons, θWord_cons]; have hi := mem_Ioo_iff_abs_sub_lt.1 (hω [] i)
    cases w with
    | nil => simpa using hω [] i
    | cons j u =>
      have hw' := mem_Ioo_iff_abs_sub_lt.1
        (ih (F.shiftSample_mem_goodSampleSet hω [i]) (List.cons_ne_nil j u))
      rw [mem_Ioo_iff_abs_sub_lt, show (ω [] i + F.r i * F.TWord (shiftSample ω [i]) (j :: u)) -
          (F.t i + F.r i * F.tWord (j :: u)) =
          (ω [] i - F.t i) + F.r i * (F.TWord (shiftSample ω [i]) (j :: u) - F.tWord (j :: u))
          by ring]
      exact lt_of_le_of_lt (abs_add_le _ _) (by
        rw [abs_mul]; exact add_lt_add hi (mul_lt_mul_of_pos_left hw' (abs_pos.2 (F.r_ne_zero i))))

lemma measurable_TWord (w : List (Fin L)) : Measurable (fun ω : SampleSpace L ↦ F.TWord ω w) := by
  induction w with
  | nil => exact measurable_const
  | cons i w ih =>
    have h1 : Measurable fun ω : SampleSpace L ↦ ω [] i :=
      (measurable_pi_apply i).comp (measurable_pi_apply [])
    have h2 : Measurable fun ω : SampleSpace L ↦ F.TWord (shiftSample ω [i]) w :=
      ih.comp (measurable_shiftSample [i])
    exact h1.add (h2.const_mul (F.r i))

private lemma TWord_eq_of_strictPrefixes (w : List (Fin L)) {ω₁ ω₂ : SampleSpace L}
    (h : ∀ u, u <+: w → u.length < w.length → ω₁ u = ω₂ u) : F.TWord ω₁ w = F.TWord ω₂ w := by
  induction w generalizing ω₁ ω₂ with
  | nil => rfl
  | cons i w ih =>
    simp only [TWord_cons, h [] List.nil_prefix (by simp)]
    exact congrArg (ω₂ [] i + F.r i * ·)
      (ih fun u hu hlen ↦ h (i :: u) (List.cons_prefix_cons.2 ⟨rfl, hu⟩) (by simpa using hlen))

/-- Iterated random similarity `f_w(x) = r_w * x + T_w(ω)`. -/
def iterMap (ω : SampleSpace L) (w : List (Fin L)) (x : ℝ) : ℝ := F.rWord w * x + F.TWord ω w
lemma iterMap_def (ω : SampleSpace L) (w : List (Fin L)) (x : ℝ) :
    F.iterMap ω w x = F.rWord w * x + F.TWord ω w := rfl
@[simp] lemma iterMap_nil (ω : SampleSpace L) (x : ℝ) : F.iterMap ω [] x = x := by simp [iterMap]
lemma iterMap_append (ω : SampleSpace L) (u v : List (Fin L)) (x : ℝ) :
    F.iterMap ω (u ++ v) x = F.iterMap ω u (F.iterMap (shiftSample ω u) v x) := by
  simp only [iterMap, rWord_append, TWord_append]; ring

/-! ### Supporting intervals -/

/-- A closed interval `[α, β]` (`α < β`) mapped into itself by every contraction. -/
def IsSupportingInterval (α β : ℝ) : Prop :=
  α < β ∧ ∀ i, ∀ d ∈ Ioo (F.t i - F.θ i) (F.t i + F.θ i),
    F.r i * α + d ∈ Icc α β ∧ F.r i * β + d ∈ Icc α β
lemma isSupportingInterval_def (α β : ℝ) :
    F.IsSupportingInterval α β ↔
      α < β ∧ ∀ i, ∀ d ∈ Ioo (F.t i - F.θ i) (F.t i + F.θ i),
        F.r i * α + d ∈ Icc α β ∧ F.r i * β + d ∈ Icc α β := Iff.rfl
lemma IsSupportingInterval.map_mem {F : RandomIFS L} {α β : ℝ} (hS : F.IsSupportingInterval α β)
    {i : Fin L} {d : ℝ} (hd : d ∈ Ioo (F.t i - F.θ i) (F.t i + F.θ i))
    {x : ℝ} (hx : x ∈ Icc α β) : F.r i * x + d ∈ Icc α β := by
  obtain ⟨hα, hβ⟩ := hS.2 i d hd
  rcases le_total 0 (F.r i) with hr | hr
  · exact ⟨by nlinarith [hα.1, hx.1], by nlinarith [hβ.2, hx.2]⟩
  · exact ⟨by nlinarith [hβ.1, hx.2], by nlinarith [hα.2, hx.1]⟩
lemma IsSupportingInterval.iterMap_mapsTo {F : RandomIFS L} {α β : ℝ}
    (hS : F.IsSupportingInterval α β) {ω : SampleSpace L} (hω : ω ∈ F.goodSampleSet)
    (w : List (Fin L)) : MapsTo (F.iterMap ω w) (Icc α β) (Icc α β) := by
  induction w generalizing ω with
  | nil => intro x hx; simpa using hx
  | cons i w ih =>
    intro x hx
    rw [show F.iterMap ω (i :: w) x = F.r i * (F.iterMap (shiftSample ω [i]) w x) + ω [] i by
      simpa [iterMap] using F.iterMap_append ω [i] w x]
    exact hS.map_mem (hω [] i) (ih (F.shiftSample_mem_goodSampleSet hω [i]) hx)

private lemma exists_max_bounds (hL : 0 < L) :
    ∃ rmax dmax : ℝ, 0 ≤ rmax ∧ rmax < 1 ∧ 0 ≤ dmax ∧
      (∀ i, |F.r i| ≤ rmax) ∧ (∀ i, |F.t i| + F.θ i ≤ dmax) := by
  have _ : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  refine ⟨Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |F.r i|),
    Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |F.t i| + F.θ i),
    le_trans (abs_nonneg _) (Finset.le_sup' (f := fun i ↦ |F.r i|) (Finset.mem_univ ⟨0, hL⟩)),
    (Finset.sup'_lt_iff Finset.univ_nonempty).2 fun i _ ↦ F.abs_r_lt_one i,
    le_trans (add_nonneg (abs_nonneg _) (F.isDensity ⟨0, hL⟩).θ_pos.le)
      (Finset.le_sup' (f := fun i ↦ |F.t i| + F.θ i) (Finset.mem_univ ⟨0, hL⟩)),
    fun i ↦ Finset.le_sup' (f := fun j ↦ |F.r j|) (Finset.mem_univ i),
    fun i ↦ Finset.le_sup' (f := fun j ↦ |F.t j| + F.θ j) (Finset.mem_univ i)⟩

/-- Every `RandomIFS` admits a supporting interval `[α, β]`. -/
theorem exists_isSupportingInterval : ∃ α β, F.IsSupportingInterval α β := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · exact ⟨0, 1, zero_lt_one, fun i ↦ Fin.elim0 i⟩
  · obtain ⟨rmax, dmax, -, hrmax_lt, hdmax_nn, hri_le, hdi_le⟩ := F.exists_max_bounds hL
    let M : ℝ := (dmax + 1) / (1 - rmax)
    have hM_pos : 0 < M := div_pos (by linarith) (sub_pos.2 hrmax_lt)
    refine ⟨-M, M, by linarith, fun i d hd ↦ ?_⟩
    have hdi : |d| ≤ dmax := le_trans (abs_le.2 ⟨by linarith [hd.1, neg_abs_le (F.t i)],
      by linarith [hd.2, le_abs_self (F.t i)]⟩) (hdi_le i)
    have hbound : |F.r i| * M + |d| ≤ M := by
      have h1 : (1 - rmax) * M = dmax + 1 := mul_div_cancel₀ _ (sub_ne_zero.2 hrmax_lt.ne')
      have := hri_le i; nlinarith
    exact ⟨abs_le.1 (le_trans (abs_add_le _ _) (by
        rw [abs_mul, abs_neg, abs_of_pos hM_pos]; exact hbound)),
      abs_le.1 (le_trans (abs_add_le _ _) (by rw [abs_mul, abs_of_pos hM_pos]; exact hbound))⟩

/-! ### Coding map and random attractor -/

/-- Length-`k` prefix of an infinite sequence `seq : ℕ → Fin L`. -/
def seqPrefix (seq : ℕ → Fin L) (k : ℕ) : List (Fin L) := List.ofFn (fun j : Fin k ↦ seq j.1)
lemma seqPrefix_def (seq : ℕ → Fin L) (k : ℕ) :
    seqPrefix seq k = List.ofFn (fun j : Fin k ↦ seq j.1) := rfl
@[simp] lemma seqPrefix_zero (seq : ℕ → Fin L) : seqPrefix seq 0 = [] := rfl
lemma seqPrefix_add (seq : ℕ → Fin L) (a b : ℕ) :
    seqPrefix seq (a + b) = seqPrefix seq a ++ seqPrefix (fun j ↦ seq (a + j)) b := by
  refine List.ext_getElem (by simp [seqPrefix]) fun m _ _ ↦ ?_
  rw [List.getElem_append]; split_ifs with hlt
  · simp only [seqPrefix, List.getElem_ofFn]
  · simp only [seqPrefix, List.length_ofFn, List.getElem_ofFn] at hlt ⊢; congr 1; omega
lemma seqPrefix_succ (seq : ℕ → Fin L) (k : ℕ) :
    seqPrefix seq (k + 1) = seqPrefix seq k ++ [seq k] := by
  simpa [seqPrefix] using seqPrefix_add seq k 1

/-- Coding map `π_ω(seq) = ∑_{k=0}^∞ r_{seq|_k} ω(seq|_k, seq k)`. -/
noncomputable def codingMap (ω : SampleSpace L) (seq : ℕ → Fin L) : ℝ :=
  ∑' k : ℕ, F.rWord (seqPrefix seq k) * ω (seqPrefix seq k) (seq k)
lemma codingMap_def (ω : SampleSpace L) (seq : ℕ → Fin L) :
    F.codingMap ω seq = ∑' k : ℕ, F.rWord (seqPrefix seq k) * ω (seqPrefix seq k) (seq k) := rfl
lemma sum_range_codingMap_eq_TWord (ω : SampleSpace L) (seq : ℕ → Fin L) (n : ℕ) :
    ∑ k ∈ Finset.range n, F.rWord (seqPrefix seq k) * ω (seqPrefix seq k) (seq k) =
      F.TWord ω (seqPrefix seq n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, seqPrefix_succ, F.TWord_append]
    simp [TWord_cons, TWord_nil, shiftSample]

private lemma abs_rWord_seqPrefix_le (seq : ℕ → Fin L) (rmax : ℝ)
    (hrmax : ∀ i : Fin L, |F.r i| ≤ rmax) (n : ℕ) : |F.rWord (seqPrefix seq n)| ≤ rmax ^ n := by
  have hrmax_nn : 0 ≤ rmax := le_trans (abs_nonneg _) (hrmax (seq 0))
  induction n with
  | zero => simp
  | succ k ih =>
    rw [seqPrefix_succ, F.rWord_append, abs_mul, pow_succ]
    exact mul_le_mul ih (by simpa [rWord] using hrmax (seq k)) (abs_nonneg _)
      (pow_nonneg hrmax_nn k)

lemma summable_codingMap_terms {ω : SampleSpace L} (hω : ω ∈ F.goodSampleSet) (seq : ℕ → Fin L) :
    Summable (fun k : ℕ ↦ F.rWord (seqPrefix seq k) * ω (seqPrefix seq k) (seq k)) := by
  obtain ⟨rmax, dmax, hrmax_nn, hrmax_lt, -, hrmax_ge, hdmax_ge⟩ := F.exists_max_bounds (seq 0).pos
  refine Summable.of_norm_bounded (g := fun k ↦ dmax * rmax ^ k)
    ((summable_geometric_of_lt_one hrmax_nn hrmax_lt).mul_left dmax) fun k ↦ ?_
  have hmem := hω (seqPrefix seq k) (seq k)
  have hd : |ω (seqPrefix seq k) (seq k)| ≤ dmax := le_trans (abs_le.2
    ⟨by linarith [hmem.1, neg_abs_le (F.t (seq k))],
      by linarith [hmem.2, le_abs_self (F.t (seq k))]⟩) (hdmax_ge (seq k))
  rw [Real.norm_eq_abs, abs_mul, mul_comm dmax]
  exact mul_le_mul (F.abs_rWord_seqPrefix_le seq rmax hrmax_ge k) hd (abs_nonneg _)
    (pow_nonneg hrmax_nn k)

lemma codingMap_eq_iterMap {ω : SampleSpace L} (hω : ω ∈ F.goodSampleSet)
    (seq : ℕ → Fin L) (n : ℕ) :
    F.codingMap ω seq =
      F.iterMap ω (seqPrefix seq n)
        (F.codingMap (shiftSample ω (seqPrefix seq n)) (fun k ↦ seq (n + k))) := by
  rw [F.codingMap_def, ((F.summable_codingMap_terms hω seq).sum_add_tsum_nat_add n).symm,
    F.sum_range_codingMap_eq_TWord, F.iterMap_def, add_comm]
  congr 1; rw [F.codingMap_def, ← tsum_mul_left]; congr 1; ext k
  rw [Nat.add_comm k n, seqPrefix_add, F.rWord_append, shiftSample_def]; ring

/-- The random Cantor set attractor `C_F(ω)` defined as the range of `codingMap ω`. -/
noncomputable def attractor (ω : SampleSpace L) : Set ℝ := range (F.codingMap ω)
lemma attractor_def (ω : SampleSpace L) : F.attractor ω = range (F.codingMap ω) := rfl

/-- The cylinder-intersection attractor `⋂ n, ⋃_{|w|=n} f_w([α, β])`. -/
def attractorOn (α β : ℝ) (ω : SampleSpace L) : Set ℝ :=
  ⋂ n : ℕ, ⋃ w : Fin n → Fin L, F.iterMap ω (List.ofFn w) '' Icc α β
lemma attractorOn_def (α β : ℝ) (ω : SampleSpace L) :
    F.attractorOn α β ω = ⋂ n : ℕ, ⋃ w : Fin n → Fin L, F.iterMap ω (List.ofFn w) '' Icc α β := rfl

lemma codingMap_mem_Icc {α β : ℝ} (hS : F.IsSupportingInterval α β)
    {ω : SampleSpace L} (hω : ω ∈ F.goodSampleSet) (seq : ℕ → Fin L) :
    F.codingMap ω seq ∈ Icc α β := by
  obtain ⟨rmax, -, hrmax_nn, hrmax_lt, -, hrmax_ge, -⟩ := F.exists_max_bounds (seq 0).pos
  have hr_tendsto : Tendsto (fun n ↦ F.rWord (seqPrefix seq n) * α) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.2 (squeeze_zero (g := fun n ↦ rmax ^ n * |α|)
      (fun _ ↦ norm_nonneg _) (fun n ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (F.abs_rWord_seqPrefix_le seq rmax hrmax_ge n)
          (abs_nonneg _))
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hrmax_nn hrmax_lt).mul_const |α|))
  have ht_tendsto :
      Tendsto (fun n ↦ F.TWord ω (seqPrefix seq n)) atTop (𝓝 (F.codingMap ω seq)) := by
    simp_rw [← F.sum_range_codingMap_eq_TWord]
    exact (F.summable_codingMap_terms hω seq).hasSum.tendsto_sum_nat
  exact isClosed_Icc.mem_of_tendsto (by simpa [iterMap_def] using hr_tendsto.add ht_tendsto)
    (Eventually.of_forall fun n ↦ hS.iterMap_mapsTo hω (seqPrefix seq n) (left_mem_Icc.2 hS.1.le))

/-- On `goodSampleSet`, `F.attractor ω = F.attractorOn α β ω` for every supporting interval
`[α, β]`. -/
theorem attractor_eq_attractorOn {α β : ℝ} (hS : F.IsSupportingInterval α β)
    {ω : SampleSpace L} (hω : ω ∈ F.goodSampleSet) : F.attractor ω = F.attractorOn α β ω := by
  ext x; constructor
  · rintro ⟨seq, rfl⟩; simp only [attractorOn, mem_iInter, mem_iUnion]
    intro n; refine ⟨fun j : Fin n ↦ seq j.1, ?_⟩
    rw [F.codingMap_eq_iterMap hω seq n]
    exact ⟨_, F.codingMap_mem_Icc hS (F.shiftSample_mem_goodSampleSet hω _) _, rfl⟩
  · intro hx; simp only [attractorOn, mem_iInter, mem_iUnion] at hx
    rcases Nat.eq_zero_or_pos L with rfl | hL
    · obtain ⟨w, -, -⟩ := hx 1; exact Fin.elim0 (w ⟨0, zero_lt_one⟩)
    · obtain ⟨rmax, -, hrmax_nn, hrmax_lt, -, hrmax_ge, -⟩ := F.exists_max_bounds hL
      have hgood_inf : ∀ w : List (Fin L),
          (∀ m, ∃ u : List (Fin L), u.length = m ∧ x ∈ F.iterMap ω (w ++ u) '' Icc α β) →
          ∃ i : Fin L, ∀ m, ∃ u : List (Fin L), u.length = m ∧
            x ∈ F.iterMap ω ((w ++ [i]) ++ u) '' Icc α β := by
        intro w hw; by_contra hnone; push Not at hnone; choose m hm using hnone
        obtain ⟨u, hlen, y, hy, hyx⟩ := hw (Finset.univ.sup m + 1)
        cases u with
        | nil => simp at hlen
        | cons i u' =>
          have hle : m i ≤ Finset.univ.sup m := Finset.le_sup (f := m) (Finset.mem_univ i)
          have hlen' : u'.length = Finset.univ.sup m := by simpa using hlen
          refine hm i (u'.take (m i)) (by simp [hlen', hle]) ?_
          rw [List.append_assoc, List.singleton_append]
          refine ⟨F.iterMap (shiftSample ω (w ++ i :: u'.take (m i))) (u'.drop (m i)) y,
            hS.iterMap_mapsTo (F.shiftSample_mem_goodSampleSet hω _) _ hy, ?_⟩
          rwa [← F.iterMap_append, List.append_assoc, List.cons_append, List.take_append_drop]
      let build : ℕ → {w : List (Fin L) //
          ∀ m, ∃ u : List (Fin L), u.length = m ∧ x ∈ F.iterMap ω (w ++ u) '' Icc α β} :=
        Nat.rec ⟨[], fun m ↦ let ⟨w, hw⟩ := hx m; ⟨List.ofFn w, by simp, by simpa using hw⟩⟩
          fun _ cur ↦ ⟨cur.1 ++ [Classical.choose (hgood_inf cur.1 cur.2)],
            Classical.choose_spec (hgood_inf cur.1 cur.2)⟩
      let seq : ℕ → Fin L := fun n ↦ Classical.choose (hgood_inf (build n).1 (build n).2)
      have hbuild_eq : ∀ n, (build n).1 = seqPrefix seq n := fun n ↦ by
        induction n with | zero => rfl | succ n ih => rw [seqPrefix_succ, ← ih]
      refine ⟨seq, eq_of_forall_dist_le fun ε hε ↦ ?_⟩
      obtain ⟨N, hN⟩ : ∃ N, rmax ^ N * (β - α) < ε :=
        ((tendsto_order.1 (by simpa using
          (tendsto_pow_atTop_nhds_zero_of_lt_one hrmax_nn hrmax_lt).mul_const (β - α))).2
          ε hε).exists
      obtain ⟨u, hlen, hu⟩ := (build N).2 0
      obtain ⟨y₁, hy₁, hy₁x⟩ : x ∈ F.iterMap ω (seqPrefix seq N) '' Icc α β := by
        simpa [hbuild_eq N, List.eq_nil_of_length_eq_zero hlen] using hu
      have hy₂ := F.codingMap_mem_Icc hS (F.shiftSample_mem_goodSampleSet hω (seqPrefix seq N))
        (fun k ↦ seq (N + k))
      refine le_trans ?_ hN.le
      rw [F.codingMap_eq_iterMap hω seq N, ← hy₁x, iterMap_def, iterMap_def, Real.dist_eq,
        add_sub_add_right_eq_sub, ← mul_sub, abs_mul]
      exact mul_le_mul (F.abs_rWord_seqPrefix_le seq rmax hrmax_ge N)
        (abs_le.2 ⟨by linarith [hy₂.1, hy₁.2], by linarith [hy₂.2, hy₁.1]⟩)
        (abs_nonneg _) (pow_nonneg hrmax_nn N)

/-- Membership characterization of `F.attractor ω` via level-`n` cylinder intervals. -/
theorem mem_attractor_iff {α β : ℝ} (hS : F.IsSupportingInterval α β)
    {ω : SampleSpace L} (hω : ω ∈ F.goodSampleSet) (x : ℝ) :
    x ∈ F.attractor ω ↔
      ∀ n : ℕ, ∃ w : Fin n → Fin L, x ∈ F.iterMap ω (List.ofFn w) '' Icc α β := by
  rw [F.attractor_eq_attractorOn hS hω, attractorOn_def]; simp

/-! ### Similarity dimension -/

/-- The Moran pressure function `Φ_F(s) = ∑_{i=1}^L |r_i|^s`. -/
noncomputable def moranSum (s : ℝ) : ℝ := ∑ i : Fin L, |F.r i| ^ s
lemma moranSum_def (s : ℝ) : F.moranSum s = ∑ i : Fin L, |F.r i| ^ s := rfl
lemma continuous_moranSum : Continuous F.moranSum := continuous_finsetSum _ fun i _ ↦
  continuous_const.rpow continuous_id (fun _ ↦ Or.inl (abs_pos.2 (F.r_ne_zero i)).ne')
lemma strictAnti_moranSum (hL : 0 < L) : StrictAnti F.moranSum := fun _ _ hs ↦
  Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.2 ⟨⟨0, hL⟩⟩) fun i _ ↦
    Real.rpow_lt_rpow_of_exponent_gt (abs_pos.2 (F.r_ne_zero i)) (F.abs_r_lt_one i) hs
lemma exists_simDim (hL : 0 < L) : ∃ s : ℝ, 0 ≤ s ∧ F.moranSum s = 1 := by
  have h0 : (1 : ℝ) ≤ F.moranSum 0 := by
    simp only [moranSum, Real.rpow_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]; exact_mod_cast hL
  have hlim : Tendsto F.moranSum atTop (𝓝 0) := by
    have hsum : Tendsto (fun s : ℝ ↦ ∑ i : Fin L, |F.r i| ^ s) atTop (𝓝 (∑ _i : Fin L, (0 : ℝ))) :=
      tendsto_finsetSum _ fun i _ ↦ (Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg
        (Real.log_neg (abs_pos.2 (F.r_ne_zero i)) (F.abs_r_lt_one i)) tendsto_id)).congr
        fun s ↦ (Real.rpow_def_of_pos (abs_pos.2 (F.r_ne_zero i)) s).symm
    rwa [Finset.sum_const_zero] at hsum
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.1 ((tendsto_order.1 hlim).2 1 zero_lt_one)
  obtain ⟨s, hsIcc, hs⟩ := intermediate_value_Icc' (le_max_right B 0)
    F.continuous_moranSum.continuousOn ⟨(hB _ (le_max_left B 0)).le, h0⟩
  exact ⟨s, hsIcc.1, hs⟩

/-- The similarity dimension `s(F)` solving `∑_i |r_i|^s = 1`. -/
noncomputable def simDim : ℝ := if hL : 0 < L then Classical.choose (F.exists_simDim hL) else 0
lemma simDim_nonneg : 0 ≤ F.simDim := by
  unfold simDim; split_ifs with hL; exacts [(Classical.choose_spec (F.exists_simDim hL)).1, le_rfl]

/-- Defining equation `∑_i |r_i|^{s(F)} = 1` for `0 < L`. -/
theorem sum_abs_r_rpow_simDim (hL : 0 < L) : ∑ i : Fin L, |F.r i| ^ F.simDim = 1 := by
  rw [show F.simDim = Classical.choose (F.exists_simDim hL) from dite_eq_left hL]
  exact (Classical.choose_spec (F.exists_simDim hL)).2

/-- Uniqueness of the similarity dimension. -/
theorem simDim_unique (hL : 0 < L) {s : ℝ} (hs : ∑ i : Fin L, |F.r i| ^ s = 1) : s = F.simDim :=
  (F.strictAnti_moranSum hL).injective
    (by rw [moranSum_def, moranSum_def, hs, F.sum_abs_r_rpow_simDim hL])
theorem lt_simDim_iff (hL : 0 < L) {s : ℝ} : s < F.simDim ↔ 1 < ∑ i : Fin L, |F.r i| ^ s := by
  rw [← F.sum_abs_r_rpow_simDim hL]
  exact ((F.strictAnti_moranSum hL).lt_iff_gt (a := F.simDim) (b := s)).symm
theorem simDim_lt_iff (hL : 0 < L) {s : ℝ} : F.simDim < s ↔ ∑ i : Fin L, |F.r i| ^ s < 1 := by
  rw [← F.sum_abs_r_rpow_simDim hL]
  exact ((F.strictAnti_moranSum hL).lt_iff_gt (a := s) (b := F.simDim)).symm

/-- Closed-form similarity dimension for a homogeneous RIFS with common ratio `|r_i| = a`. -/
theorem simDim_eq_neg_log_div_log (hL : 0 < L) {a : ℝ} (ha : ∀ i, |F.r i| = a) :
    F.simDim = -Real.log L / Real.log a := by
  have ha_pos : 0 < a := by rw [← ha ⟨0, hL⟩]; exact abs_pos.2 (F.r_ne_zero ⟨0, hL⟩)
  have ha_lt : a < 1 := by rw [← ha ⟨0, hL⟩]; exact F.abs_r_lt_one ⟨0, hL⟩
  symm; refine F.simDim_unique hL ?_
  simp only [ha, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Real.rpow_def_of_pos ha_pos, mul_div_cancel₀ _ (Real.log_neg ha_pos ha_lt).ne, Real.exp_neg,
    Real.exp_log (Nat.cast_pos.2 hL), mul_inv_cancel₀ (Nat.cast_ne_zero.2 hL.ne')]

/-! ### Marginal density of `TWord` -/

/-- For every nonempty word `w`, the marginal law of `ω ↦ F.TWord ω w` under `F.probMeasure`
admits an open-interval density centered at `F.tWord w` with half-width `F.θWord w`. -/
theorem exists_density_TWord {w : List (Fin L)} (hw : w ≠ []) :
    ∃ ψ : ℝ → ℝ, IsOpenIntervalDensity ψ (F.tWord w) (F.θWord w) ∧
      F.probMeasure.map (fun ω ↦ F.TWord ω w) =
        volume.withDensity (fun x ↦ ENNReal.ofReal (ψ x)) := by
  induction w with
  | nil => exact absurd rfl hw
  | cons i w ih =>
    have hlaw_root : F.probMeasure.map (fun ω : SampleSpace L ↦ ω [] i) =
        volume.withDensity (fun x ↦ ENNReal.ofReal (F.φ i x)) := by
      change F.probMeasure.map ((fun v : Fin L → ℝ ↦ v i) ∘ (fun ω : SampleSpace L ↦ ω [])) = _
      rw [← Measure.map_map (measurable_pi_apply i) (measurable_pi_apply []),
        probMeasure_def, Measure.infinitePi_map_eval, F.marginal_law i]
    cases w with
    | nil =>
      refine ⟨F.φ i, by simpa using F.isDensity i, ?_⟩
      simpa [TWord_cons, TWord_nil] using hlaw_root
    | cons j u =>
      obtain ⟨ψ₀, hψ₀, hlaw₀⟩ := ih (List.cons_ne_nil j u)
      let X : SampleSpace L → ℝ := fun ω ↦ ω [] i
      let Y : SampleSpace L → ℝ := fun ω ↦ F.r i * F.TWord (shiftSample ω [i]) (j :: u)
      have hX_meas : Measurable X := (measurable_pi_apply i).comp (measurable_pi_apply [])
      have hY_meas : Measurable Y :=
        measurable_const.mul ((F.measurable_TWord (j :: u)).comp (measurable_shiftSample [i]))
      have hInd : IndepFun X Y F.probMeasure := by
        have hind_all :
            iIndepFun (fun (v : List (Fin L)) (ω : SampleSpace L) ↦ ω v) F.probMeasure :=
          F.probMeasure_def ▸ iIndepFun_infinitePi (X := fun _ x ↦ x) (fun _ ↦ measurable_id)
        have hind_set := hind_all.indepFun_set ({[]} : Set (List (Fin L)))
          {v : List (Fin L) | [i] <+: v} (by rw [Set.disjoint_singleton_left]; simp)
          (fun v ↦ measurable_pi_apply v)
        have hf₁ : Measurable (fun g : ({[]} : Set (List (Fin L))) → (Fin L → ℝ) ↦
            g ⟨[], mem_singleton []⟩ i) := (measurable_pi_apply i).comp
          (measurable_pi_apply (⟨[], mem_singleton []⟩ : ({[]} : Set (List (Fin L)))))
        have hlift₂ : Measurable (fun (g : ({v : List (Fin L) | [i] <+: v}) → (Fin L → ℝ))
            (v : List (Fin L)) ↦ g ⟨i :: v, ⟨v, rfl⟩⟩) := measurable_pi_iff.2 fun v ↦
          measurable_pi_apply (⟨i :: v, ⟨v, rfl⟩⟩ : {v : List (Fin L) | [i] <+: v})
        exact hind_set.comp hf₁ (measurable_const.mul ((F.measurable_TWord (j :: u)).comp hlift₂))
      have hlawY : F.probMeasure.map Y =
          volume.withDensity (fun x ↦ ENNReal.ofReal (|F.r i|⁻¹ * ψ₀ (x / F.r i))) := by
        change F.probMeasure.map ((fun x ↦ F.r i * x) ∘
          ((fun ω ↦ F.TWord ω (j :: u)) ∘ (fun ω ↦ shiftSample ω [i]))) = _
        rw [← Measure.map_map (measurable_const_mul _)
            ((F.measurable_TWord (j :: u)).comp (measurable_shiftSample [i])),
          ← Measure.map_map (F.measurable_TWord (j :: u)) (measurable_shiftSample [i]),
          (F.measurePreserving_shiftSample [i]).map_eq, hlaw₀,
          hψ₀.map_mul_withDensity (F.r_ne_zero i)]
      refine ⟨densityConv (F.φ i) (fun x ↦ |F.r i|⁻¹ * ψ₀ (x / F.r i)),
        by simpa [tWord_cons, θWord_cons] using (F.isDensity i).conv (hψ₀.scale (F.r_ne_zero i)),
        ?_⟩
      rw [show (fun ω : SampleSpace L ↦ F.TWord ω (i :: j :: u)) = fun ω ↦ X ω + Y ω by rfl]
      exact (F.isDensity i).map_add_of_indepFun hX_meas hY_meas hInd
        (hψ₀.scale (F.r_ne_zero i)) hlaw_root hlawY

/-- Canonical open-interval density function of `TWord ω w` for a nonempty word `w`. -/
noncomputable def φWord {w : List (Fin L)} (hw : w ≠ []) : ℝ → ℝ :=
  Classical.choose (F.exists_density_TWord hw)
lemma isDensity_φWord {w : List (Fin L)} (hw : w ≠ []) :
    IsOpenIntervalDensity (F.φWord hw) (F.tWord w) (F.θWord w) :=
  (Classical.choose_spec (F.exists_density_TWord hw)).1
lemma map_TWord_eq_withDensity {w : List (Fin L)} (hw : w ≠ []) :
    F.probMeasure.map (fun ω ↦ F.TWord ω w) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (F.φWord hw x)) :=
  (Classical.choose_spec (F.exists_density_TWord hw)).2

/-! ### Prefix-free subtree RIFS, `n`-th order RIFS, subsystems, and positive reduction -/

/-- A family of words is prefix-free if no word is a prefix of a distinct word in the family. -/
def IsPrefixFree {M : ℕ} (words : Fin M → List (Fin L)) : Prop := ∀ i j, words i <+: words j → i = j
lemma isPrefixFree_def {M : ℕ} (words : Fin M → List (Fin L)) :
    IsPrefixFree words ↔ ∀ i j, words i <+: words j → i = j := Iff.rfl

/-- Concatenation of `words` along a word `u : List (Fin M)`. -/
def concatWords {M : ℕ} (words : Fin M → List (Fin L)) (u : List (Fin M)) : List (Fin L) :=
  (u.map words).flatten
@[simp] lemma concatWords_nil {M : ℕ} (words : Fin M → List (Fin L)) : concatWords words [] = [] :=
  rfl
@[simp] lemma concatWords_cons {M : ℕ} (words : Fin M → List (Fin L)) (j : Fin M)
    (u : List (Fin M)) : concatWords words (j :: u) = words j ++ concatWords words u := rfl
@[simp] lemma concatWords_append {M : ℕ} (words : Fin M → List (Fin L)) (u v : List (Fin M)) :
    concatWords words (u ++ v) = concatWords words u ++ concatWords words v := by simp [concatWords]

private lemma prefixFree_decomp_unique {M : ℕ} {words : Fin M → List (Fin L)}
    (hpf : IsPrefixFree words) {u v : List (Fin M)} {p q : List (Fin L)}
    {i j : Fin M} (hp : p <+: words i) (hplen : p.length < (words i).length)
    (hq : q <+: words j) (hqlen : q.length < (words j).length)
    (heq : concatWords words u ++ p = concatWords words v ++ q) : u = v ∧ p = q := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => exact ⟨rfl, by simpa using heq⟩
    | cons b v' =>
      have hwb : words b <+: p :=
        ⟨concatWords words v' ++ q, by simpa [List.append_assoc] using heq.symm⟩
      have := hpf b i (hwb.trans hp); subst this; have := hwb.length_le; omega
  | cons a u' ih =>
    cases v with
    | nil =>
      have hwa : words a <+: q :=
        ⟨concatWords words u' ++ p, by simpa [List.append_assoc] using heq⟩
      have := hpf a j (hwa.trans hq); subst this; have := hwa.length_le; omega
    | cons b v' =>
      simp only [concatWords_cons, List.append_assoc] at heq
      have hab : a = b := by
        rcases List.append_eq_append_iff.1 heq with ⟨c, hc, _⟩ | ⟨c, hc, _⟩
        · exact hpf a b ⟨c, hc.symm⟩
        · exact (hpf b a ⟨c, hc.symm⟩).symm
      subst hab; obtain ⟨rfl, rfl⟩ := ih (List.append_cancel_left heq); exact ⟨rfl, rfl⟩

/-- Subtree coupling map `SampleSpace L → SampleSpace M` associated with `words`. -/
def subtreeMap {M : ℕ} (words : Fin M → List (Fin L)) (ω : SampleSpace L) : SampleSpace M :=
  fun u j ↦ F.TWord (shiftSample ω (concatWords words u)) (words j)
lemma subtreeMap_def {M : ℕ} (words : Fin M → List (Fin L)) (ω : SampleSpace L)
    (u : List (Fin M)) (j : Fin M) :
    F.subtreeMap words ω u j = F.TWord (shiftSample ω (concatWords words u)) (words j) := rfl
lemma measurable_subtreeMap {M : ℕ} (words : Fin M → List (Fin L)) :
    Measurable (F.subtreeMap words) :=
  measurable_pi_iff.2 fun u ↦ measurable_pi_iff.2 fun j ↦
    (F.measurable_TWord (words j)).comp (measurable_shiftSample (concatWords words u))

/-- Induced `RandomIFS M` obtained from a prefix-free family of nonempty words. -/
noncomputable def prefixFreeSystem {M : ℕ} (words : Fin M → List (Fin L))
    (hne : ∀ j, words j ≠ []) : RandomIFS M :=
  { r := fun j ↦ F.rWord (words j), t := fun j ↦ F.tWord (words j),
    θ := fun j ↦ F.θWord (words j), φ := fun j ↦ F.φWord (hne j),
    law := F.probMeasure.map (fun ω j ↦ F.TWord ω (words j)), isProb_law := inferInstance,
    r_ne_zero := fun j ↦ F.rWord_ne_zero (words j),
    abs_r_lt_one := fun j ↦ F.abs_rWord_lt_one (hne j),
    isDensity := fun j ↦ F.isDensity_φWord (hne j),
    marginal_law := fun j ↦ by
      rw [Measure.map_map (measurable_pi_apply j)
        (measurable_pi_iff.2 fun k ↦ F.measurable_TWord (words k))]
      exact F.map_TWord_eq_withDensity (hne j) }

/-- The subtree coupling pushes `F.probMeasure` forward to
`(F.prefixFreeSystem words hne).probMeasure` whenever `words` is prefix-free. -/
theorem map_subtreeMap_eq_probMeasure {M : ℕ} (words : Fin M → List (Fin L))
    (hne : ∀ j, words j ≠ []) (hpf : IsPrefixFree words) :
    F.probMeasure.map (F.subtreeMap words) = (F.prefixFreeSystem words hne).probMeasure := by
  classical
  let S : Set (List (Fin L)) := {p | ∃ j : Fin M, p <+: words j ∧ p.length < (words j).length}
  let emb : List (Fin M) × S → List (Fin L) := fun q ↦ concatWords words q.1 ++ q.2.1
  have hemb_inj : Function.Injective emb := by
    rintro ⟨u, p, i, hp, hplen⟩ ⟨v, q, j, hq, hqlen⟩ heq
    obtain ⟨rfl, hpq⟩ := prefixFree_decomp_unique hpf hp hplen hq hqlen heq
    exact Prod.ext rfl (Subtype.ext hpq)
  let extS : (S → (Fin L → ℝ)) → SampleSpace L := fun f x ↦ if hx : x ∈ S then f ⟨x, hx⟩ else 0
  have hextS_meas : Measurable extS := measurable_pi_iff.2 fun x ↦ by
    by_cases hx : x ∈ S
    · simpa [extS, hx] using measurable_pi_apply (⟨x, hx⟩ : S)
    · simp [extS, hx]
  let evalBlock : (S → (Fin L → ℝ)) → (Fin M → ℝ) := fun f j ↦ F.TWord (extS f) (words j)
  have heval_meas : Measurable evalBlock :=
    measurable_pi_iff.2 fun j ↦ (F.measurable_TWord (words j)).comp hextS_meas
  let curryMap : SampleSpace L → List (Fin M) → S → (Fin L → ℝ) := fun ω u p ↦ ω (emb (u, p))
  have hcurry_meas : Measurable curryMap :=
    measurable_pi_iff.2 fun u ↦ measurable_pi_iff.2 fun p ↦ measurable_pi_apply (emb (u, p))
  have hcurry_law : F.probMeasure.map curryMap =
      Measure.infinitePi (fun _ : List (Fin M) ↦ Measure.infinitePi (fun _ : S ↦ F.law)) := by
    change F.probMeasure.map ((MeasurableEquiv.curry (List (Fin M)) S (Fin L → ℝ)) ∘
      (fun ω q ↦ ω (emb q))) = _
    rw [← Measure.map_map (MeasurableEquiv.curry _ _ _).measurable
        (measurable_pi_iff.2 fun q ↦ measurable_pi_apply (emb q)),
      probMeasure_def, Measure.map_infinitePi_infinitePi_of_inj hemb_inj]
    exact Measure.infinitePi_map_curry (fun (_ : List (Fin M)) (_ : S) ↦ F.law)
  have hfactor : F.subtreeMap words = (fun g u ↦ evalBlock (g u)) ∘ curryMap := by
    ext ω u j; refine F.TWord_eq_of_strictPrefixes (words j) fun p hp hplen ↦ ?_
    have hmem : p ∈ S := ⟨j, hp, hplen⟩; simp [shiftSample, extS, hmem, curryMap, emb]
  have hlaw_block : (Measure.infinitePi (fun _ : S ↦ F.law)).map evalBlock =
      (F.prefixFreeSystem words hne).law := by
    have h0 : (fun ω ↦ F.subtreeMap words ω []) = fun ω j ↦ F.TWord ω (words j) := by
      ext ω j; simp [subtreeMap_def]
    rw [show (F.prefixFreeSystem words hne).law =
        F.probMeasure.map (fun ω ↦ F.subtreeMap words ω []) by rw [h0]; rfl,
      show (fun ω ↦ F.subtreeMap words ω []) =
        evalBlock ∘ ((fun g : List (Fin M) → S → (Fin L → ℝ) ↦ g []) ∘ curryMap) by
        ext ω j; exact congrFun (congrFun (congrFun hfactor ω) []) j,
      ← Measure.map_map heval_meas ((measurable_pi_apply []).comp hcurry_meas),
      ← Measure.map_map (measurable_pi_apply []) hcurry_meas, hcurry_law,
      Measure.infinitePi_map_eval]
  have hpi_meas : Measurable (fun (g : List (Fin M) → S → (Fin L → ℝ)) u ↦ evalBlock (g u)) :=
    measurable_pi_iff.2 fun u ↦ heval_meas.comp (measurable_pi_apply u)
  rw [hfactor, ← Measure.map_map hpi_meas hcurry_meas, hcurry_law,
    Measure.infinitePi_map_pi _ (fun _ ↦ heval_meas),
    (F.prefixFreeSystem words hne).probMeasure_def]
  simp_rw [hlaw_block]

lemma prefixFreeSystem_rWord {M : ℕ} (words : Fin M → List (Fin L)) (hne : ∀ j, words j ≠ [])
    (u : List (Fin M)) :
    (F.prefixFreeSystem words hne).rWord u = F.rWord (concatWords words u) := by
  induction u with
  | nil => simp
  | cons j u ih => rw [rWord_cons, ih, concatWords_cons, rWord_append]; rfl
lemma prefixFreeSystem_TWord {M : ℕ} (words : Fin M → List (Fin L)) (hne : ∀ j, words j ≠ [])
    (ω : SampleSpace L) (u : List (Fin M)) :
    (F.prefixFreeSystem words hne).TWord (F.subtreeMap words ω) u =
      F.TWord ω (concatWords words u) := by
  induction u generalizing ω with
  | nil => simp
  | cons j u ih =>
    rw [TWord_cons, concatWords_cons, F.TWord_append,
      show shiftSample (F.subtreeMap words ω) [j] = F.subtreeMap words (shiftSample ω (words j)) by
        ext v k; simp [shiftSample, subtreeMap, concatWords], ih]
    simp [subtreeMap_def, prefixFreeSystem]
lemma subtreeMap_mem_goodSampleSet {M : ℕ} (words : Fin M → List (Fin L))
    (hne : ∀ j, words j ≠ []) {ω : SampleSpace L} (hω : ω ∈ F.goodSampleSet) :
    F.subtreeMap words ω ∈ (F.prefixFreeSystem words hne).goodSampleSet := fun u j ↦
  F.TWord_mem_Ioo (F.shiftSample_mem_goodSampleSet hω (concatWords words u)) (hne j)
lemma length_concatWords_seqPrefix_ge {M : ℕ} (words : Fin M → List (Fin L))
    (hne : ∀ j, words j ≠ []) (seq : ℕ → Fin M) (k : ℕ) :
    k ≤ (concatWords words (seqPrefix seq k)).length := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [seqPrefix_succ, concatWords_append, List.length_append,
      show concatWords words [seq k] = words (seq k) by simp [concatWords]]
    have := List.length_pos_iff_ne_nil.2 (hne (seq k)); omega

/-- Concatenate an infinite sequence of nonempty words into an infinite sequence over `Fin L`. -/
def concatSeq {M : ℕ} (words : Fin M → List (Fin L)) (hne : ∀ j, words j ≠ [])
    (seq : ℕ → Fin M) (m : ℕ) : Fin L :=
  (concatWords words (seqPrefix seq (m + 1)))[m]'(lt_of_lt_of_le (Nat.lt_succ_self m)
    (length_concatWords_seqPrefix_ge words hne seq (m + 1)))

private lemma list_getElem_eq_of_eq {α : Type*} {l₁ l₂ : List α} (h : l₁ = l₂) {m : ℕ}
    (hm₁ : m < l₁.length) (hm₂ : m < l₂.length) : l₁[m]'hm₁ = l₂[m]'hm₂ := by subst h; rfl

private lemma seqPrefix_concatSeq {M : ℕ} (words : Fin M → List (Fin L))
    (hne : ∀ j, words j ≠ []) (seq : ℕ → Fin M) (k : ℕ) :
    seqPrefix (concatSeq words hne seq) (concatWords words (seqPrefix seq k)).length =
      concatWords words (seqPrefix seq k) := by
  have hpref_mono : ∀ a b, a ≤ b →
      concatWords words (seqPrefix seq a) <+: concatWords words (seqPrefix seq b) := fun a b hab ↦
    ⟨concatWords words (seqPrefix (fun j ↦ seq (a + j)) (b - a)), by
      rw [← concatWords_append, ← seqPrefix_add, Nat.add_sub_cancel' hab]⟩
  refine List.ext_getElem (by simp [seqPrefix]) fun m _ hm2 ↦ ?_
  simp only [seqPrefix, List.getElem_ofFn]; dsimp only [concatSeq]
  have hm_lt : m < (concatWords words (seqPrefix seq (m + 1))).length :=
    lt_of_lt_of_le (Nat.lt_succ_self m) (length_concatWords_seqPrefix_ge words hne seq (m + 1))
  rcases le_total k (m + 1) with hle | hle
  · obtain ⟨t, ht⟩ := hpref_mono k (m + 1) hle
    exact (list_getElem_eq_of_eq ht.symm hm_lt (by rw [ht]; exact hm_lt)).trans
      (List.getElem_append_left hm2)
  · obtain ⟨t, ht⟩ := hpref_mono (m + 1) k hle
    exact ((list_getElem_eq_of_eq ht.symm hm2 (by rw [ht]; exact hm2)).trans
      (List.getElem_append_left hm_lt)).symm

lemma prefixFreeSystem_codingMap {M : ℕ} (words : Fin M → List (Fin L))
    (hne : ∀ j, words j ≠ []) {ω : SampleSpace L} (hω : ω ∈ F.goodSampleSet) (seq : ℕ → Fin M) :
    (F.prefixFreeSystem words hne).codingMap (F.subtreeMap words ω) seq =
      F.codingMap ω (concatSeq words hne seq) := by
  let F' := F.prefixFreeSystem words hne; let ω' := F.subtreeMap words ω
  have htend' :
      Tendsto (fun k ↦ F'.TWord ω' (seqPrefix seq k)) atTop (𝓝 (F'.codingMap ω' seq)) := by
    simp_rw [← F'.sum_range_codingMap_eq_TWord]
    exact (F'.summable_codingMap_terms (F.subtreeMap_mem_goodSampleSet words hne hω) seq).hasSum
      |>.tendsto_sum_nat
  have htend : Tendsto (fun m ↦ F.TWord ω (seqPrefix (concatSeq words hne seq) m)) atTop
      (𝓝 (F.codingMap ω (concatSeq words hne seq))) := by
    simp_rw [← F.sum_range_codingMap_eq_TWord]
    exact (F.summable_codingMap_terms hω (concatSeq words hne seq)).hasSum.tendsto_sum_nat
  refine tendsto_nhds_unique htend' ((htend.comp (tendsto_atTop_mono
    (length_concatWords_seqPrefix_ge words hne seq) tendsto_id)).congr fun k ↦ ?_)
  simp only [Function.comp_apply, seqPrefix_concatSeq, F', ω', F.prefixFreeSystem_TWord]

/-- The attractor of `F.prefixFreeSystem words hne` at `subtreeMap words ω` lies in
`F.attractor ω`. -/
theorem prefixFreeSystem_attractor_subset {M : ℕ} (words : Fin M → List (Fin L))
    (hne : ∀ j, words j ≠ []) {ω : SampleSpace L} (hω : ω ∈ F.goodSampleSet) :
    (F.prefixFreeSystem words hne).attractor (F.subtreeMap words ω) ⊆ F.attractor ω :=
  fun _ ⟨s, hx⟩ ↦ ⟨concatSeq words hne s, hx ▸ (F.prefixFreeSystem_codingMap words hne hω s).symm⟩

/-! ### The `n`-th order RIFS -/

/-- The `n`-th order RIFS `F^n`, for `n ≥ 1`. -/
noncomputable def nthOrder (n : ℕ) (hn : 0 < n) : RandomIFS (L ^ n) :=
  F.prefixFreeSystem (fun j : Fin (L ^ n) ↦ List.ofFn (finFunctionFinEquiv.symm j))
    (fun j ↦ by simp [hn.ne'])
/-- Subtree coupling for the `n`-th order RIFS. -/
def nthOrderMap (n : ℕ) (ω : SampleSpace L) : SampleSpace (L ^ n) :=
  F.subtreeMap (fun j : Fin (L ^ n) ↦ List.ofFn (finFunctionFinEquiv.symm j)) ω
lemma isPrefixFree_ofFn (n : ℕ) :
    IsPrefixFree (L := L) (fun j : Fin (L ^ n) ↦ List.ofFn (finFunctionFinEquiv.symm j)) :=
  fun _ _ hij ↦
    finFunctionFinEquiv.symm.injective (List.ofFn_injective (hij.eq_of_length (by simp)))
/-- The `n`-th order coupling pushes `F.probMeasure` forward to `(F.nthOrder n hn).probMeasure`. -/
theorem map_nthOrderMap_eq_probMeasure (n : ℕ) (hn : 0 < n) :
    F.probMeasure.map (F.nthOrderMap n) = (F.nthOrder n hn).probMeasure :=
  F.map_subtreeMap_eq_probMeasure _ _ (isPrefixFree_ofFn n)

private lemma sum_abs_rWord_ofFn_rpow (n : ℕ) (s : ℝ) :
    ∑ j : Fin (L ^ n), |F.rWord (List.ofFn (finFunctionFinEquiv.symm j))| ^ s =
      (∑ i : Fin L, |F.r i| ^ s) ^ n := by
  rw [Fintype.sum_equiv finFunctionFinEquiv.symm _ (fun w ↦ |F.rWord (List.ofFn w)| ^ s)
    (fun _ ↦ rfl)]
  have hprod : ∀ w : Fin n → Fin L, |F.rWord (List.ofFn w)| ^ s = ∏ k : Fin n, |F.r (w k)| ^ s := by
    intro w
    rw [show F.rWord (List.ofFn w) = ∏ k : Fin n, F.r (w k) by simp [rWord, List.prod_ofFn],
      Finset.abs_prod]
    classical
    refine Finset.induction_on Finset.univ (by simp) fun a t ha ih ↦ ?_
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (abs_nonneg _) (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _), ih]
  simp_rw [hprod]
  simpa using (Fintype.prod_sum (fun (_ : Fin n) (i : Fin L) ↦ |F.r i| ^ s)).symm

/-- The `n`-th order RIFS has the same similarity dimension as `F`. -/
theorem nthOrder_simDim (hL : 0 < L) (n : ℕ) (hn : 0 < n) :
    (F.nthOrder n hn).simDim = F.simDim := by
  symm; refine (F.nthOrder n hn).simDim_unique (pow_pos hL n) ?_
  change ∑ j : Fin (L ^ n), |F.rWord (List.ofFn (finFunctionFinEquiv.symm j))| ^ F.simDim = 1
  rw [F.sum_abs_rWord_ofFn_rpow n F.simDim, F.sum_abs_r_rpow_simDim hL, one_pow]

/-- The attractor of `F.nthOrder n hn` at `nthOrderMap n ω` coincides with `F.attractor ω`. -/
theorem nthOrder_attractor (n : ℕ) (hn : 0 < n) {ω : SampleSpace L} (hω : ω ∈ F.goodSampleSet) :
    (F.nthOrder n hn).attractor (F.nthOrderMap n ω) = F.attractor ω := by
  refine Subset.antisymm (F.prefixFreeSystem_attractor_subset _ _ hω) ?_
  rintro x ⟨seq, rfl⟩
  let words : Fin (L ^ n) → List (Fin L) := fun j ↦ List.ofFn (finFunctionFinEquiv.symm j)
  have hne : ∀ j, words j ≠ [] := fun j ↦ by simp [words, hn.ne']
  let blockSeq : ℕ → Fin (L ^ n) := fun k ↦ finFunctionFinEquiv (fun j : Fin n ↦ seq (k * n + j.1))
  have hcat_eq : ∀ k, concatWords words (seqPrefix blockSeq k) = seqPrefix seq (k * n) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [seqPrefix_succ, concatWords_append, ih, Nat.succ_mul, seqPrefix_add]
      simp [concatWords, words, blockSeq, seqPrefix]
  have hseq_eq : concatSeq words hne blockSeq = seq := funext fun m ↦ by
    have hlt_len : m < (seqPrefix seq ((m + 1) * n)).length := by
      simpa only [seqPrefix, List.length_ofFn] using (by nlinarith : m < (m + 1) * n)
    have hm_lt : m < (concatWords words (seqPrefix blockSeq (m + 1))).length :=
      lt_of_lt_of_le (Nat.lt_succ_self m) (length_concatWords_seqPrefix_ge words hne blockSeq _)
    dsimp only [concatSeq]
    exact (list_getElem_eq_of_eq (hcat_eq (m + 1)) hm_lt hlt_len).trans
      (by simp only [seqPrefix, List.getElem_ofFn])
  refine ⟨blockSeq, ?_⟩
  rw [nthOrder, nthOrderMap, F.prefixFreeSystem_codingMap words hne hω, hseq_eq]

/-! ### Level-`n` subsystems -/

/-- Subsystem `F_U` generated by `U : Finset (Fin n → Fin L)` for `n ≥ 1`. -/
noncomputable def subsystem (n : ℕ) (hn : 0 < n) (U : Finset (Fin n → Fin L)) : RandomIFS U.card :=
  F.prefixFreeSystem (fun j : Fin U.card ↦ List.ofFn ((U.equivFin.symm j).1))
    (fun j ↦ by simp [hn.ne'])
/-- Subtree coupling for the subsystem `F_U`. -/
noncomputable def subsystemMap (n : ℕ) (U : Finset (Fin n → Fin L)) (ω : SampleSpace L) :
    SampleSpace U.card :=
  F.subtreeMap (fun j : Fin U.card ↦ List.ofFn ((U.equivFin.symm j).1)) ω
lemma isPrefixFree_subsystem (n : ℕ) (U : Finset (Fin n → Fin L)) :
    IsPrefixFree (L := L) (fun j : Fin U.card ↦ List.ofFn ((U.equivFin.symm j).1)) :=
  fun _ _ hij ↦
    U.equivFin.symm.injective (Subtype.ext (List.ofFn_injective (hij.eq_of_length (by simp))))
/-- The subsystem coupling pushes `F.probMeasure` forward to `(F.subsystem n hn U).probMeasure`. -/
theorem map_subsystemMap_eq_probMeasure (n : ℕ) (hn : 0 < n) (U : Finset (Fin n → Fin L)) :
    F.probMeasure.map (F.subsystemMap n U) = (F.subsystem n hn U).probMeasure :=
  F.map_subtreeMap_eq_probMeasure _ _ (isPrefixFree_subsystem n U)
/-- The attractor of `F.subsystem n hn U` at `subsystemMap n U ω` lies in `F.attractor ω`. -/
theorem subsystem_attractor_subset (n : ℕ) (hn : 0 < n) (U : Finset (Fin n → Fin L))
    {ω : SampleSpace L} (hω : ω ∈ F.goodSampleSet) :
    (F.subsystem n hn U).attractor (F.subsystemMap n U ω) ⊆ F.attractor ω :=
  F.prefixFreeSystem_attractor_subset _ _ hω

/-! ### Reduction to positive contraction ratios -/

/-- For every `ε > 0`, there exists an RIFS `F'` with positive contraction ratios, a
measure-preserving coupling `π` with `F'.attractor (π ω) ⊆ F.attractor ω`, and
`F'.simDim > F.simDim - ε`. -/
theorem exists_positive_subRIFS (hL : 0 < L) {ε : ℝ} (hε : 0 < ε) :
    ∃ (M : ℕ) (F' : RandomIFS M) (π : SampleSpace L → SampleSpace M),
      0 < M ∧ Measurable π ∧ F.probMeasure.map π = F'.probMeasure ∧ (∀ j, 0 < F'.r j) ∧
      (∀ ω ∈ F.goodSampleSet, F'.attractor (π ω) ⊆ F.attractor ω) ∧
      F.simDim - ε < F'.simDim := by
  by_cases hpos : ∀ i, 0 < F.r i
  · exact ⟨L, F, id, hL, measurable_id, Measure.map_id, hpos, fun _ _ ↦ Subset.rfl, by linarith⟩
  · push Not at hpos; obtain ⟨i₀, hi₀_le⟩ := hpos
    have hi₀_neg : F.r i₀ < 0 := lt_of_le_of_ne hi₀_le (F.r_ne_zero i₀)
    by_cases hsneg : F.simDim - ε < 0
    · let words : Fin 1 → List (Fin L) := fun _ ↦ [i₀, i₀]
      have hne : ∀ j, words j ≠ [] := fun _ ↦ List.cons_ne_nil _ _
      let F' := F.prefixFreeSystem words hne
      refine ⟨1, F', F.subtreeMap words, zero_lt_one, F.measurable_subtreeMap words,
        F.map_subtreeMap_eq_probMeasure words hne (fun i j _ ↦ Subsingleton.elim i j), fun _ ↦ by
          simpa [F', prefixFreeSystem, words, rWord] using mul_pos_of_neg_of_neg hi₀_neg hi₀_neg,
        fun ω hω ↦ F.prefixFreeSystem_attractor_subset words hne hω,
        lt_of_lt_of_le hsneg F'.simDim_nonneg⟩
    · push Not at hsneg
      let C : ℝ := ∑ i : Fin L, |F.r i| ^ (F.simDim - ε)
      have hsum_gt : 1 < C := (F.lt_simDim_iff hL).1 (by linarith)
      have hr₀_pos : 0 < |F.r i₀| ^ (F.simDim - ε) :=
        Real.rpow_pos_of_pos (abs_pos.2 (F.r_ne_zero i₀)) _
      obtain ⟨n₀, hn₀⟩ : ∃ n₀ : ℕ, (|F.r i₀| ^ (F.simDim - ε))⁻¹ < C ^ n₀ :=
        ((tendsto_pow_atTop_atTop_of_one_lt hsum_gt).eventually_gt_atTop _).exists
      let n : ℕ := n₀ + 1
      have hCn : (|F.r i₀| ^ (F.simDim - ε))⁻¹ < C ^ n := lt_of_lt_of_le hn₀
        (by rw [pow_succ]; have := pow_nonneg (by linarith : (0 : ℝ) ≤ C) n₀; nlinarith)
      classical
      let words : Fin (L ^ n) → List (Fin L) := fun j ↦
        let w := List.ofFn (finFunctionFinEquiv.symm j); if 0 < F.rWord w then w else w ++ [i₀]
      have hne : ∀ j, words j ≠ [] := fun j ↦ by dsimp only [words, n]; split_ifs <;> simp
      have hpf : IsPrefixFree words := fun j₁ j₂ ⟨t, ht⟩ ↦ by
        have htake : ∀ j, (words j).take n = List.ofFn (finFunctionFinEquiv.symm j) := fun j ↦ by
          dsimp only [words]; split_ifs
          · simp [n]
          · rw [List.take_append_of_le_length (by simp [n])]; simp [n]
        have hlen_le : n ≤ (words j₁).length := by dsimp only [words]; split_ifs <;> simp [n]
        have heq : (words j₁).take n = (words j₂).take n := by
          rw [← ht, List.take_append_of_le_length hlen_le]
        rw [htake j₁, htake j₂] at heq
        exact finFunctionFinEquiv.symm.injective (List.ofFn_injective heq)
      let F' := F.prefixFreeSystem words hne; have hLn_pos : 0 < L ^ n := pow_pos hL n
      refine ⟨L ^ n, F', F.subtreeMap words, hLn_pos, F.measurable_subtreeMap words,
        F.map_subtreeMap_eq_probMeasure words hne hpf, fun j ↦ ?_,
        fun ω hω ↦ F.prefixFreeSystem_attractor_subset words hne hω, ?_⟩
      · dsimp only [F', prefixFreeSystem, words]; split_ifs with hr
        · exact hr
        · rw [F.rWord_append, show F.rWord [i₀] = F.r i₀ by simp [rWord]]
          exact mul_pos_of_neg_of_neg (lt_of_le_of_ne (not_lt.1 hr) (F.rWord_ne_zero _)) hi₀_neg
      · rw [F'.lt_simDim_iff hLn_pos]
        have hr₀_le_one : |F.r i₀| ^ (F.simDim - ε) ≤ 1 :=
          Real.rpow_le_one (abs_nonneg _) (F.abs_r_lt_one i₀).le hsneg
        have hsum_le : |F.r i₀| ^ (F.simDim - ε) * C ^ n ≤
            ∑ j : Fin (L ^ n), |F'.r j| ^ (F.simDim - ε) := by
          rw [← F.sum_abs_rWord_ofFn_rpow n (F.simDim - ε), Finset.mul_sum]
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hbase := Real.rpow_pos_of_pos (abs_pos.2 (F.rWord_ne_zero
            (List.ofFn (finFunctionFinEquiv.symm j)))) (F.simDim - ε)
          dsimp only [F', prefixFreeSystem, words]; split_ifs
          · nlinarith
          · rw [F.rWord_append, show F.rWord [i₀] = F.r i₀ by simp [rWord], abs_mul,
              Real.mul_rpow (abs_nonneg _) (abs_nonneg _), mul_comm]
        exact lt_of_lt_of_le (by have h := mul_lt_mul_of_pos_left hCn hr₀_pos
                                 rwa [mul_inv_cancel₀ hr₀_pos.ne'] at h) hsum_le

end RandomIFS

/-! ### Concrete nontrivial witness -/

/-- Uniform density `2 · 1_{(-1/4, 1/4)}` on `(-1/4, 1/4)`. -/
noncomputable def uniformQuarterDensity (x : ℝ) : ℝ :=
  (Ioo (-(1 / 4 : ℝ)) (1 / 4)).indicator (fun _ ↦ (2 : ℝ)) x
lemma uniformQuarterDensity_def (x : ℝ) :
    uniformQuarterDensity x = (Ioo (-(1 / 4 : ℝ)) (1 / 4)).indicator (fun _ ↦ (2 : ℝ)) x := rfl

lemma isOpenIntervalDensity_uniformQuarterDensity :
    IsOpenIntervalDensity uniformQuarterDensity 0 (1 / 4) := by
  have hIoo : Ioo ((0 : ℝ) - 1 / 4) (0 + 1 / 4) = Ioo (-(1 / 4 : ℝ)) (1 / 4) := by simp
  rw [isOpenIntervalDensity_def, hIoo]
  refine ⟨by norm_num,
    fun x hx ↦ by rw [uniformQuarterDensity_def, Set.indicator_of_mem hx]; norm_num,
    fun x hx ↦ by rw [uniformQuarterDensity_def, Set.indicator_of_notMem hx],
    (continuousOn_const (c := (2 : ℝ))).congr fun x hx ↦ by
      rw [uniformQuarterDensity_def, Set.indicator_of_mem hx],
    ⟨2, fun _ ⟨x, hx⟩ ↦ hx ▸ by
      by_cases h : x ∈ Ioo (-(1 / 4 : ℝ)) (1 / 4)
      · rw [uniformQuarterDensity_def, Set.indicator_of_mem h]
      · rw [uniformQuarterDensity_def, Set.indicator_of_notMem h]; norm_num⟩, by
    rw [show uniformQuarterDensity = (Ioo (-(1 / 4 : ℝ)) (1 / 4)).indicator (fun _ ↦ (2 : ℝ))
        from rfl, integral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul,
      Real.volume_real_Ioo_of_le (by norm_num)]; norm_num⟩

/-- Concrete nontrivial `RandomIFS 2` with contraction ratios `2/3` and independent
`Uniform(-1/4, 1/4)` translations, having similarity dimension `log 2 / log (3/2) > 1`. -/
noncomputable def uniformTwoThirdsRIFS : RandomIFS 2 :=
  { r := fun _ ↦ 2 / 3, t := fun _ ↦ 0, θ := fun _ ↦ 1 / 4, φ := fun _ ↦ uniformQuarterDensity,
    law := Measure.pi (fun _ : Fin 2 ↦
      volume.withDensity (fun x ↦ ENNReal.ofReal (uniformQuarterDensity x))),
    isProb_law := by
      have _ := isOpenIntervalDensity_uniformQuarterDensity.isProbabilityMeasure_withDensity
      infer_instance,
    r_ne_zero := fun _ ↦ by norm_num, abs_r_lt_one := fun _ ↦ by norm_num,
    isDensity := fun _ ↦ isOpenIntervalDensity_uniformQuarterDensity,
    marginal_law := fun i ↦ by
      have _ := isOpenIntervalDensity_uniformQuarterDensity.isProbabilityMeasure_withDensity
      exact (measurePreserving_eval _ i).map_eq }

/-- The witness `uniformTwoThirdsRIFS` has similarity dimension strictly greater than `1`. -/
theorem one_lt_simDim_uniformTwoThirdsRIFS : 1 < uniformTwoThirdsRIFS.simDim := by
  rw [uniformTwoThirdsRIFS.lt_simDim_iff (by norm_num)]; simp [uniformTwoThirdsRIFS]; norm_num

/-- `F.simDim` agrees with the canonical `Dynamics.similarityDim (fun i ↦ |F.r i|)`. -/
theorem RandomIFS.simDim_eq_dynamics {L : ℕ} (F : RandomIFS L) :
    F.simDim = Dynamics.similarityDim (fun i ↦ |F.r i|) := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · have hnot : ¬ ((Finset.univ : Finset (Fin 0)).Nonempty ∧
        (∀ i : Fin 0, 0 < |F.r i|) ∧ (∀ i : Fin 0, |F.r i| < 1)) := fun h ↦ by simp at h
    rw [RandomIFS.simDim, dite_eq_right (fun h ↦ False.elim ((lt_irrefl 0) h)),
      Dynamics.similarityDim_def, dite_eq_right (fun h ↦ False.elim (hnot h))]
  · have _ : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
    exact Dynamics.eq_similarityDim_of_sum_rpow_eq_one
      (fun i ↦ abs_pos.2 (F.r_ne_zero i)) F.abs_r_lt_one F.simDim_nonneg
      (F.sum_abs_r_rpow_simDim hL)

end Papers.arxiv_2305_00246
