module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfred Kume, Tomonari Sei, Andrew T. A.
   Wood, "A branch cut approach to the probability density and distribution functions of a
   linear combination of central and non-central Chi-square random variables", arXiv:2305.07434
   (v1), https://arxiv.org/abs/2305.07434. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_07434.BromwichInversion
public import Papers.arxiv_2305_07434.DifferenceChiSquaresDensity

import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Probability.Density

/-!
# Continuity, Exponential Tilt, and Bromwich Inversion for `Z = X - Y` (`§4`)

Establishes regularity, exponential-tilt integrability, Fourier transform, and symmetric
principal-value Bromwich inversion (`Theorem:diff`) for `chiSquaredDiffPDFReal`
(`Univariate_integral_reduced.tex:1334-1370, 1771-1804`):

* Continuity of `chiSquaredDiffPDFReal` on `(0, ∞)` and at `0` (when `2 < ∑ n₁ + ∑ n₂`), and
  global Borel measurability.
* Exponential tilt integrability and Fourier transform inside the open strip
  `∀ i, -θ₁ i < t₀` and `∀ j, t₀ < θ₂ j`.
* Symmetric principal-value Bromwich representation
  `tendsto_bromwich_integral_chiSquaredDiffPDFReal` for all `n₁ i ≥ 1`, `n₂ j ≥ 1`, and `z > 0`,
  plus `L¹` inversion at `z = 0` when `2 < ∑ n₁ + ∑ n₂`.

## Main declarations

* `Papers.«arxiv-2305.07434».continuousOn_chiSquaredDiffPDFReal_Ioi`,
  `Papers.«arxiv-2305.07434».continuousAt_chiSquaredDiffPDFReal_zero`
* `Papers.«arxiv-2305.07434».measurable_chiSquaredDiffPDFReal`
* `Papers.«arxiv-2305.07434».integrable_exp_neg_mul_chiSquaredDiffPDFReal`,
  `Papers.«arxiv-2305.07434».fourier_tilted_chiSquaredDiffPDFReal`
* `Papers.«arxiv-2305.07434».tendsto_bromwich_integral_chiSquaredDiffPDFReal`,
  `Papers.«arxiv-2305.07434».tendsto_bromwich_integral_chiSquaredDiffPDFReal_zero`

## Source correspondence

* `Univariate_integral_reduced.tex:1348-1370` (`Theorem:diff`), `1771-1804`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Metric Real Set
open scoped ENNReal NNReal Topology FourierTransform ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2305_07434

/-! ### 1. Continuity, Measurability, Exponential Tilt, and Fourier Transform -/

section ContinuityAndFourier

private lemma integrable_chiSquaredLinCombPDFReal {ι : Type*} [Fintype ι] [Nonempty ι]
    {θ : ι → ℝ} (hθ : ∀ i, 0 < θ i) {n : ι → ℕ} (hn : ∀ i, 0 < n i) (γ : ι → ℝ) :
    Integrable (chiSquaredLinCombPDFReal θ n γ) := by
  have : IsProbabilityMeasure (chiSquaredLinCombMeasure θ (fun i ↦ (n i : ℝ))
      (fun i ↦ ⟨γ i ^ 2 / (2 * θ i), div_nonneg (sq_nonneg _) (mul_pos two_pos (hθ i)).le⟩)) :=
    isProbabilityMeasure_chiSquaredLinCombMeasure θ (fun i ↦ Nat.cast_nonneg _) _
  exact TauCeti.Probability.integrable_of_eq_withDensity
    (chiSquaredLinCombMeasure_eq_withDensity hθ hn γ)
    (measurable_chiSquaredLinCombPDFReal θ n γ).aemeasurable
    (Filter.Eventually.of_forall (chiSquaredLinCombPDFReal_nonneg _ _ _))

/-- Continuity of `chiSquaredDiffPDFReal` on `(0, ∞)`. -/
theorem continuousOn_chiSquaredDiffPDFReal_Ioi {ι κ : Type*} [Fintype ι] [Nonempty ι]
    [Fintype κ] [Nonempty κ] {θ₁ : ι → ℝ} (hθ₁ : ∀ i, 0 < θ₁ i) {n₁ : ι → ℕ}
    (hn₁ : ∀ i, 0 < n₁ i) (γ₁ : ι → ℝ) {θ₂ : κ → ℝ} (hθ₂ : ∀ j, 0 < θ₂ j) {n₂ : κ → ℕ}
    (hn₂ : ∀ j, 0 < n₂ j) (γ₂ : κ → ℝ) :
    ContinuousOn (chiSquaredDiffPDFReal θ₁ n₁ γ₁ θ₂ n₂ γ₂) (Ioi 0) := fun z₀ hz₀ ↦ by
  have hz₀_pos : 0 < z₀ := mem_Ioi.mp hz₀
  let a : ℝ := z₀ / 2
  have ha : 0 < a := by positivity
  obtain ⟨M₁, _, hM₁⟩ := chiSquaredLinCombPDFReal_bddAbove_Ici hθ₁ hn₁ γ₁ ha
  have hint₂ := integrable_chiSquaredLinCombPDFReal hθ₂ hn₂ γ₂
  let F : ℝ → ℝ → ℝ := fun z y ↦
    chiSquaredLinCombPDFReal θ₁ n₁ γ₁ (z + y) * chiSquaredLinCombPDFReal θ₂ n₂ γ₂ y
  have hF_meas : ∀ z : ℝ, AEStronglyMeasurable (F z) (volume.restrict (Ioi 0)) := fun z ↦
    ((measurable_conv_integrand θ₁ n₁ γ₁ θ₂ n₂ γ₂).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable.restrict
  have hF_bd : ∀ᶠ z in 𝓝 z₀, ∀ᵐ y ∂(volume.restrict (Ioi 0)),
      ‖F z y‖ ≤ M₁ * chiSquaredLinCombPDFReal θ₂ n₂ γ₂ y := by
    filter_upwards [Ioi_mem_nhds (by dsimp [a]; linarith : a < z₀)] with z (hz : a < z)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
    dsimp only [F]
    rw [Real.norm_of_nonneg (mul_nonneg (chiSquaredLinCombPDFReal_nonneg _ _ _ _)
      (chiSquaredLinCombPDFReal_nonneg _ _ _ _))]
    exact mul_le_mul_of_nonneg_right (hM₁ (z + y) (by linarith))
      (chiSquaredLinCombPDFReal_nonneg _ _ _ _)
  have hF_lim : ∀ᵐ y ∂(volume.restrict (Ioi 0)),
      Tendsto (fun z : ℝ ↦ F z y) (𝓝 z₀) (𝓝 (F z₀ y)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
    have hadd : ContinuousAt (fun z : ℝ ↦ z + y) z₀ := continuousAt_id.add continuousAt_const
    have hcont₁ : ContinuousAt (fun z : ℝ ↦ chiSquaredLinCombPDFReal θ₁ n₁ γ₁ (z + y)) z₀ :=
      ContinuousAt.comp (g := chiSquaredLinCombPDFReal θ₁ n₁ γ₁)
        ((continuousOn_chiSquaredLinCombPDFReal_Ioi θ₁ n₁ γ₁).continuousAt
          (Ioi_mem_nhds (by linarith : 0 < z₀ + y))) hadd
    exact hcont₁.mul_const _
  have htend := tendsto_integral_filter_of_dominated_convergence
    (bound := fun y ↦ M₁ * chiSquaredLinCombPDFReal θ₂ n₂ γ₂ y)
    (Filter.Eventually.of_forall hF_meas) hF_bd (hint₂.const_mul M₁).integrableOn hF_lim
  have hFz₀ : ∫ y in Ioi (0 : ℝ), F z₀ y = chiSquaredDiffPDFReal θ₁ n₁ γ₁ θ₂ n₂ γ₂ z₀ := by
    simp only [chiSquaredDiffPDFReal_def, max_eq_left (neg_nonpos.mpr hz₀_pos.le), F]
  rw [hFz₀] at htend
  have hcont_at : ContinuousAt (chiSquaredDiffPDFReal θ₁ n₁ γ₁ θ₂ n₂ γ₂) z₀ := by
    refine htend.congr' ?_
    filter_upwards [Ioi_mem_nhds hz₀_pos] with z (hz : 0 < z)
    simp only [chiSquaredDiffPDFReal_def, max_eq_left (neg_nonpos.mpr hz.le), F]
  exact hcont_at.continuousWithinAt

private lemma continuousWithinAt_chiSquaredDiffPDFReal_Ici_zero {ι κ : Type*}
    [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]
    {θ₁ : ι → ℝ} (hθ₁ : ∀ i, 0 < θ₁ i) {n₁ : ι → ℕ} (hn₁ : ∀ i, 0 < n₁ i) (γ₁ : ι → ℝ)
    {θ₂ : κ → ℝ} (hθ₂ : ∀ j, 0 < θ₂ j) {n₂ : κ → ℕ} (hn₂ : ∀ j, 0 < n₂ j) (γ₂ : κ → ℝ)
    (hdeg : 2 < (∑ i : ι, n₁ i) + ∑ j : κ, n₂ j) :
    ContinuousWithinAt (chiSquaredDiffPDFReal θ₁ n₁ γ₁ θ₂ n₂ γ₂) (Ici 0) 0 := by
  obtain ⟨B, hB_int, hB_bd⟩ := integrableOn_conv_dom_nonneg hθ₁ hn₁ γ₁ hθ₂ hn₂ γ₂ hdeg
  let F : ℝ → ℝ → ℝ := fun z y ↦
    chiSquaredLinCombPDFReal θ₁ n₁ γ₁ (z + y) * chiSquaredLinCombPDFReal θ₂ n₂ γ₂ y
  have hF_meas : ∀ z : ℝ, AEStronglyMeasurable (F z) (volume.restrict (Ioi 0)) := fun z ↦
    ((measurable_conv_integrand θ₁ n₁ γ₁ θ₂ n₂ γ₂).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable.restrict
  have hF_bd : ∀ᶠ z in 𝓝[Ici (0 : ℝ)] 0, ∀ᵐ y ∂(volume.restrict (Ioi 0)), ‖F z y‖ ≤ B y := by
    filter_upwards [self_mem_nhdsWithin] with z (hz : 0 ≤ z)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact hB_bd z hz y hy
  have hF_lim : ∀ᵐ y ∂(volume.restrict (Ioi 0)),
      Tendsto (fun z : ℝ ↦ F z y) (𝓝[Ici (0 : ℝ)] 0) (𝓝 (F 0 y)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
    have hadd : ContinuousAt (fun z : ℝ ↦ z + y) 0 := continuousAt_id.add continuousAt_const
    have hcont₁ : ContinuousAt (fun z : ℝ ↦ chiSquaredLinCombPDFReal θ₁ n₁ γ₁ (z + y)) 0 :=
      ContinuousAt.comp (g := chiSquaredLinCombPDFReal θ₁ n₁ γ₁)
        ((continuousOn_chiSquaredLinCombPDFReal_Ioi θ₁ n₁ γ₁).continuousAt
          (Ioi_mem_nhds (by linarith : 0 < 0 + y))) hadd
    exact (hcont₁.mul_const _).continuousWithinAt
  have htend := tendsto_integral_filter_of_dominated_convergence (bound := B)
    (Filter.Eventually.of_forall hF_meas) hF_bd hB_int hF_lim
  have hF0 : ∫ y in Ioi (0 : ℝ), F 0 y = chiSquaredDiffPDFReal θ₁ n₁ γ₁ θ₂ n₂ γ₂ 0 := by
    simp only [chiSquaredDiffPDFReal_def, neg_zero, max_self, F]
  rw [hF0] at htend
  refine htend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z (hz : 0 ≤ z)
  simp only [chiSquaredDiffPDFReal_def, max_eq_left (neg_nonpos.mpr hz), F]

/-- Continuity of `chiSquaredDiffPDFReal` at `z = 0` whenever `2 < ∑ n₁ + ∑ n₂`. -/
theorem continuousAt_chiSquaredDiffPDFReal_zero {ι κ : Type*} [Fintype ι] [Nonempty ι]
    [Fintype κ] [Nonempty κ] {θ₁ : ι → ℝ} (hθ₁ : ∀ i, 0 < θ₁ i) {n₁ : ι → ℕ}
    (hn₁ : ∀ i, 0 < n₁ i) (γ₁ : ι → ℝ) {θ₂ : κ → ℝ} (hθ₂ : ∀ j, 0 < θ₂ j) {n₂ : κ → ℕ}
    (hn₂ : ∀ j, 0 < n₂ j) (γ₂ : κ → ℝ) (hdeg : 2 < (∑ i : ι, n₁ i) + ∑ j : κ, n₂ j) :
    ContinuousAt (chiSquaredDiffPDFReal θ₁ n₁ γ₁ θ₂ n₂ γ₂) 0 := by
  refine continuousAt_iff_continuous_left_right.mpr ⟨?_, ?_⟩
  · have hright := continuousWithinAt_chiSquaredDiffPDFReal_Ici_zero hθ₂ hn₂ γ₂ hθ₁ hn₁ γ₁
      (by omega)
    have hright' : ContinuousWithinAt (chiSquaredDiffPDFReal θ₂ n₂ γ₂ θ₁ n₁ γ₁)
        (Ici (0 : ℝ)) (-0) := by simpa using hright
    have hneg : ContinuousWithinAt (fun z : ℝ ↦ -z) (Iic (0 : ℝ)) 0 :=
      continuous_neg.continuousWithinAt
    have hmap : MapsTo (fun z : ℝ ↦ -z) (Iic (0 : ℝ)) (Ici (0 : ℝ)) := fun z hz ↦
      mem_Ici.mpr (neg_nonneg.mpr (mem_Iic.mp hz))
    have hcomp : ContinuousWithinAt (chiSquaredDiffPDFReal θ₁ n₁ γ₁ θ₂ n₂ γ₂) (Iic (0 : ℝ)) 0 :=
      (hright'.comp hneg hmap).congr
        (fun z _ ↦ chiSquaredDiffPDFReal_neg θ₁ n₁ γ₁ θ₂ n₂ γ₂ z)
        (chiSquaredDiffPDFReal_neg θ₁ n₁ γ₁ θ₂ n₂ γ₂ 0)
    exact hcomp
  · exact continuousWithinAt_chiSquaredDiffPDFReal_Ici_zero hθ₁ hn₁ γ₁ hθ₂ hn₂ γ₂ hdeg

/-- Measurability of `chiSquaredDiffPDFReal` on `ℝ`. -/
theorem measurable_chiSquaredDiffPDFReal {ι κ : Type*} [Fintype ι] [Nonempty ι]
    [Fintype κ] [Nonempty κ] {θ₁ : ι → ℝ} (hθ₁ : ∀ i, 0 < θ₁ i) {n₁ : ι → ℕ}
    (hn₁ : ∀ i, 0 < n₁ i) (γ₁ : ι → ℝ) {θ₂ : κ → ℝ} (hθ₂ : ∀ j, 0 < θ₂ j) {n₂ : κ → ℕ}
    (hn₂ : ∀ j, 0 < n₂ j) (γ₂ : κ → ℝ) :
    Measurable (chiSquaredDiffPDFReal θ₁ n₁ γ₁ θ₂ n₂ γ₂) := by
  let f := chiSquaredDiffPDFReal θ₁ n₁ γ₁ θ₂ n₂ γ₂
  have hpos : ContinuousOn f (Ioi 0) :=
    continuousOn_chiSquaredDiffPDFReal_Ioi hθ₁ hn₁ γ₁ hθ₂ hn₂ γ₂
  have hneg : ContinuousOn f (Iio 0) := by
    have hcomp := (continuousOn_chiSquaredDiffPDFReal_Ioi hθ₂ hn₂ γ₂ hθ₁ hn₁ γ₁).comp
      continuous_neg.continuousOn (fun x hx ↦ mem_Ioi.mpr (neg_pos.mpr (mem_Iio.mp hx)))
    exact hcomp.congr fun x _ ↦ chiSquaredDiffPDFReal_neg θ₁ n₁ γ₁ θ₂ n₂ γ₂ x
  refine measurable_of_isOpen fun U hU ↦ ?_
  have hunion : f ⁻¹' U = (Ioi 0 ∩ f ⁻¹' U) ∪ (Iio 0 ∩ f ⁻¹' U) ∪ ({0} ∩ f ⁻¹' U) := by
    ext x; rcases lt_trichotomy x 0 with h | h | h
    · simp [h, h.ne]
    · simp [h]
    · simp [h, h.ne']
  rw [hunion]
  have h1 : IsOpen (Ioi 0 ∩ f ⁻¹' U) := by
    have hpre : IsOpen (((Ioi (0 : ℝ)).domRestrict f) ⁻¹' U) :=
      (continuousOn_iff_continuous_domRestrict.mp hpos).isOpen_preimage U hU
    have him : Subtype.val '' (((Ioi (0 : ℝ)).domRestrict f) ⁻¹' U) = Ioi 0 ∩ f ⁻¹' U := by
      ext x; simp [and_comm]
    rw [← him]
    exact isOpen_Ioi.isOpenMap_subtype_val _ hpre
  have h2 : IsOpen (Iio 0 ∩ f ⁻¹' U) := by
    have hpre : IsOpen (((Iio (0 : ℝ)).domRestrict f) ⁻¹' U) :=
      (continuousOn_iff_continuous_domRestrict.mp hneg).isOpen_preimage U hU
    have him : Subtype.val '' (((Iio (0 : ℝ)).domRestrict f) ⁻¹' U) = Iio 0 ∩ f ⁻¹' U := by
      ext x; simp [and_comm]
    rw [← him]
    exact isOpen_Iio.isOpenMap_subtype_val _ hpre
  have h3 : MeasurableSet ({0} ∩ f ⁻¹' U) := by
    by_cases h0 : f 0 ∈ U
    · simp [h0]
    · simp [h0]
  exact (h1.measurableSet.union h2.measurableSet).union h3

/-- Exponential-tilt integrability `z ↦ exp (-t₀ * z) * f_{X - Y}(z)` on `ℝ` whenever
`∀ i, -(θ₁ i) < t₀` and `∀ j, t₀ < θ₂ j`. -/
theorem integrable_exp_neg_mul_chiSquaredDiffPDFReal {ι κ : Type*} [Fintype ι] [Nonempty ι]
    [Fintype κ] [Nonempty κ] {θ₁ : ι → ℝ} (hθ₁ : ∀ i, 0 < θ₁ i) {n₁ : ι → ℕ}
    (hn₁ : ∀ i, 0 < n₁ i) (γ₁ : ι → ℝ) {θ₂ : κ → ℝ} (hθ₂ : ∀ j, 0 < θ₂ j) {n₂ : κ → ℕ}
    (hn₂ : ∀ j, 0 < n₂ j) (γ₂ : κ → ℝ) {t₀ : ℝ}
    (ht₀₁ : ∀ i, -(θ₁ i) < t₀) (ht₀₂ : ∀ j, t₀ < θ₂ j) :
    Integrable (fun z : ℝ ↦
      Real.exp (-t₀ * z) * chiSquaredDiffPDFReal θ₁ n₁ γ₁ θ₂ n₂ γ₂ z) := by
  let l₁ : ι → ℝ≥0 :=
    fun i ↦ ⟨γ₁ i ^ 2 / (2 * θ₁ i), div_nonneg (sq_nonneg _) (mul_pos two_pos (hθ₁ i)).le⟩
  let l₂ : κ → ℝ≥0 :=
    fun j ↦ ⟨γ₂ j ^ 2 / (2 * θ₂ j), div_nonneg (sq_nonneg _) (mul_pos two_pos (hθ₂ j)).le⟩
  let μ₁ := chiSquaredLinCombMeasure θ₁ (fun i ↦ (n₁ i : ℝ)) l₁
  let μ₂ := chiSquaredLinCombMeasure θ₂ (fun j ↦ (n₂ j : ℝ)) l₂
  have : IsProbabilityMeasure μ₁ :=
    isProbabilityMeasure_chiSquaredLinCombMeasure θ₁ (fun i ↦ Nat.cast_nonneg _) _
  have : IsProbabilityMeasure μ₂ :=
    isProbabilityMeasure_chiSquaredLinCombMeasure θ₂ (fun j ↦ Nat.cast_nonneg _) _
  have hint₁ : Integrable (fun x : ℝ ↦ Real.exp (-t₀ * x)) μ₁ :=
    integrable_exp_neg_mul_chiSquaredLinCombMeasure hθ₁ (fun i ↦ Nat.cast_nonneg _) l₁ ht₀₁
  have hint₂ : Integrable (fun y : ℝ ↦ Real.exp (-(-t₀) * y)) μ₂ :=
    integrable_exp_neg_mul_chiSquaredLinCombMeasure hθ₂ (fun j ↦ Nat.cast_nonneg _) l₂
      (fun j ↦ by linarith [ht₀₂ j])
  have hprod : Integrable (fun p : ℝ × ℝ ↦ Real.exp (-t₀ * (p.1 - p.2))) (μ₁.prod μ₂) := by
    refine (hint₁.mul_prod hint₂).congr (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only
    rw [← Real.exp_add]
    congr 1
    ring
  have hmap : Integrable (fun z : ℝ ↦ Real.exp (-t₀ * z))
      (chiSquaredDiffMeasure θ₁ (fun i ↦ (n₁ i : ℝ)) l₁ θ₂ (fun j ↦ (n₂ j : ℝ)) l₂) := by
    rw [chiSquaredDiffMeasure_def]
    exact (integrable_map_measure
      (by fun_prop : Continuous fun z : ℝ ↦ Real.exp (-t₀ * z)).aestronglyMeasurable
      (measurable_fst.sub measurable_snd).aemeasurable).mpr hprod
  rw [chiSquaredDiffMeasure_eq_withDensity hθ₁ hn₁ γ₁ hθ₂ hn₂ γ₂,
    TauCeti.Probability.integrable_withDensity_ofReal_iff
      (measurable_chiSquaredDiffPDFReal hθ₁ hn₁ γ₁ hθ₂ hn₂ γ₂).aemeasurable
      (Filter.Eventually.of_forall (chiSquaredDiffPDFReal_nonneg _ _ _ _ _ _))] at hmap
  exact hmap.congr (Filter.Eventually.of_forall fun z ↦ by simp [smul_eq_mul, mul_comm])

/-- Fourier transform of the exponentially tilted difference density
`z ↦ exp (-t₀ * z) * f_{X - Y}(z)` inside the convergence strip `∀ i, -θ₁ i < t₀` and
`∀ j, t₀ < θ₂ j`. -/
theorem fourier_tilted_chiSquaredDiffPDFReal {ι κ : Type*} [Fintype ι] [Nonempty ι]
    [Fintype κ] [Nonempty κ] {θ₁ : ι → ℝ} (hθ₁ : ∀ i, 0 < θ₁ i) {n₁ : ι → ℕ}
    (hn₁ : ∀ i, 0 < n₁ i) (γ₁ : ι → ℝ) {θ₂ : κ → ℝ} (hθ₂ : ∀ j, 0 < θ₂ j) {n₂ : κ → ℕ}
    (hn₂ : ∀ j, 0 < n₂ j) (γ₂ : κ → ℝ) {t₀ : ℝ}
    (ht₀₁ : ∀ i, -(θ₁ i) < t₀) (ht₀₂ : ∀ j, t₀ < θ₂ j) (ξ : ℝ) :
    𝓕 (fun z : ℝ ↦
        ((Real.exp (-t₀ * z) * chiSquaredDiffPDFReal θ₁ n₁ γ₁ θ₂ n₂ γ₂ z : ℝ) : ℂ)) ξ =
      (kappa θ₁ n₁ γ₁ : ℂ) * (kappa θ₂ n₂ γ₂ : ℂ) *
        naiveIntegrand θ₁ n₁ γ₁ (t₀ + Complex.I * (2 * Real.pi * ξ)) *
        naiveIntegrand θ₂ n₂ γ₂ (-(t₀ + Complex.I * (2 * Real.pi * ξ))) := by
  let w : ℂ := (t₀ : ℂ) + Complex.I * (2 * Real.pi * ξ)
  let l₁ : ι → ℝ≥0 :=
    fun i ↦ ⟨γ₁ i ^ 2 / (2 * θ₁ i), div_nonneg (sq_nonneg _) (mul_pos two_pos (hθ₁ i)).le⟩
  let l₂ : κ → ℝ≥0 :=
    fun j ↦ ⟨γ₂ j ^ 2 / (2 * θ₂ j), div_nonneg (sq_nonneg _) (mul_pos two_pos (hθ₂ j)).le⟩
  let μ₁ := chiSquaredLinCombMeasure θ₁ (fun i ↦ (n₁ i : ℝ)) l₁
  let μ₂ := chiSquaredLinCombMeasure θ₂ (fun j ↦ (n₂ j : ℝ)) l₂
  have : IsProbabilityMeasure μ₁ :=
    isProbabilityMeasure_chiSquaredLinCombMeasure θ₁ (fun i ↦ Nat.cast_nonneg _) _
  have : IsProbabilityMeasure μ₂ :=
    isProbabilityMeasure_chiSquaredLinCombMeasure θ₂ (fun j ↦ Nat.cast_nonneg _) _
  have hf_meas : AEMeasurable (chiSquaredDiffPDFReal θ₁ n₁ γ₁ θ₂ n₂ γ₂) volume :=
    (measurable_chiSquaredDiffPDFReal hθ₁ hn₁ γ₁ hθ₂ hn₂ γ₂).aemeasurable
  have hf_nn : 0 ≤ᵐ[volume] chiSquaredDiffPDFReal θ₁ n₁ γ₁ θ₂ n₂ γ₂ :=
    Filter.Eventually.of_forall (chiSquaredDiffPDFReal_nonneg _ _ _ _ _ _)
  have hL : 𝓕 (fun z : ℝ ↦
        ((Real.exp (-t₀ * z) * chiSquaredDiffPDFReal θ₁ n₁ γ₁ θ₂ n₂ γ₂ z : ℝ) : ℂ)) ξ =
      ∫ z : ℝ, Complex.exp (-w * z) ∂(chiSquaredDiffMeasure θ₁ (fun i ↦ (n₁ i : ℝ)) l₁
        θ₂ (fun j ↦ (n₂ j : ℝ)) l₂) := by
    rw [Real.fourier_real_eq_integral_exp_smul,
      chiSquaredDiffMeasure_eq_withDensity hθ₁ hn₁ γ₁ hθ₂ hn₂ γ₂,
      TauCeti.Probability.integral_withDensity_ofReal hf_meas hf_nn]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [smul_eq_mul, Complex.real_smul,
      Complex.ofReal_mul (Real.exp (-t₀ * z)) (chiSquaredDiffPDFReal θ₁ n₁ γ₁ θ₂ n₂ γ₂ z),
      Complex.ofReal_exp, ← mul_assoc, ← Complex.exp_add,
      mul_comm (chiSquaredDiffPDFReal _ _ _ _ _ _ z : ℂ)]
    congr 2; push_cast; simp only [w]; ring
  rw [hL, chiSquaredDiffMeasure_def,
    MeasureTheory.integral_map (φ := fun p : ℝ × ℝ ↦ p.1 - p.2)
      (measurable_fst.sub measurable_snd).aemeasurable
      (by fun_prop : Continuous fun z : ℝ ↦ Complex.exp (-w * z)).aestronglyMeasurable]
  have hexp_split : (fun p : ℝ × ℝ ↦ Complex.exp (-w * ((p.1 - p.2 : ℝ) : ℂ))) =
      fun p : ℝ × ℝ ↦ Complex.exp (-w * p.1) * Complex.exp (-(-w) * p.2) := funext fun p ↦ by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp_split, integral_prod_mul (L := ℂ)
    (fun x : ℝ ↦ Complex.exp (-w * x)) (fun y : ℝ ↦ Complex.exp (-(-w) * y))]
  have h1 : ∫ x : ℝ, Complex.exp (-w * x) ∂μ₁ =
      (kappa θ₁ n₁ γ₁ : ℂ) * naiveIntegrand θ₁ n₁ γ₁ w := by
    dsimp only [μ₁]
    rw [chiSquaredLinCombMeasure_eq_withDensity hθ₁ hn₁ γ₁,
      TauCeti.Probability.integral_withDensity_ofReal
        (measurable_chiSquaredLinCombPDFReal θ₁ n₁ γ₁).aemeasurable
        (Filter.Eventually.of_forall (chiSquaredLinCombPDFReal_nonneg _ _ _))]
    have hrew : (fun x : ℝ ↦ chiSquaredLinCombPDFReal θ₁ n₁ γ₁ x • Complex.exp (-w * x)) =
        fun x : ℝ ↦ Complex.exp (-w * x) * (chiSquaredLinCombPDFReal θ₁ n₁ γ₁ x : ℂ) :=
      funext fun x ↦ by rw [Complex.real_smul, mul_comm]
    rw [hrew, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (0 : ℝ)) fun x hx ↦ by
      simp [chiSquaredLinCombPDFReal_of_nonpos θ₁ n₁ γ₁ (not_lt.mp (by simpa [mem_Ioi] using hx))]]
    exact integral_Ioi_cexp_neg_mul_chiSquaredLinCombPDFReal hθ₁ hn₁ γ₁ fun i ↦ by
      simpa [w] using ht₀₁ i
  have h2 : ∫ y : ℝ, Complex.exp (-(-w) * y) ∂μ₂ =
      (kappa θ₂ n₂ γ₂ : ℂ) * naiveIntegrand θ₂ n₂ γ₂ (-w) := by
    dsimp only [μ₂]
    rw [chiSquaredLinCombMeasure_eq_withDensity hθ₂ hn₂ γ₂,
      TauCeti.Probability.integral_withDensity_ofReal
        (measurable_chiSquaredLinCombPDFReal θ₂ n₂ γ₂).aemeasurable
        (Filter.Eventually.of_forall (chiSquaredLinCombPDFReal_nonneg _ _ _))]
    have hrew : (fun y : ℝ ↦ chiSquaredLinCombPDFReal θ₂ n₂ γ₂ y • Complex.exp (-(-w) * y)) =
        fun y : ℝ ↦ Complex.exp (-(-w) * y) * (chiSquaredLinCombPDFReal θ₂ n₂ γ₂ y : ℂ) :=
      funext fun y ↦ by rw [Complex.real_smul, mul_comm]
    rw [hrew, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (0 : ℝ)) fun y hy ↦ by
      simp [chiSquaredLinCombPDFReal_of_nonpos θ₂ n₂ γ₂ (not_lt.mp (by simpa [mem_Ioi] using hy))]]
    exact integral_Ioi_cexp_neg_mul_chiSquaredLinCombPDFReal hθ₂ hn₂ γ₂ fun j ↦ by
      simpa [w] using ht₀₂ j
  rw [h1, h2]; ring

end ContinuityAndFourier

/-! ### 2. Symmetric Principal-Value Bromwich Inversion (`Theorem:diff`) -/

section DiffBromwich

private lemma tendsto_bromwich_of_fourier_damped {f : ℝ → ℝ} {G G' : ℝ → ℂ}
    {C_flat A₀ A₁ z : ℝ} (hA₀ : 0 ≤ A₀) (hA₁ : 0 ≤ A₁) (hz : 0 < z)
    (hf_int : Integrable fun x : ℝ ↦ (f x : ℂ))
    (hcont_f : ContinuousAt (fun x : ℝ ↦ (f x : ℂ)) z)
    (hFf : ∀ ξ : ℝ, 𝓕 (fun x : ℝ ↦ (f x : ℂ)) ξ = G (2 * Real.pi * ξ))
    (hG_deriv : ∀ y : ℝ, HasDerivAt G (G' y) y)
    (hG'_cont : Continuous G')
    (hG_le : ∀ y : ℝ, ‖G y‖ ≤ C_flat)
    (hG_bd : ∀ y : ℝ, 1 ≤ |y| → ‖G y‖ ≤ A₀ * |y| ^ (-(1 / 2 : ℝ)))
    (hG'_bd : ∀ y : ℝ, 1 ≤ |y| → ‖G' y‖ ≤ A₁ * |y| ^ (-(3 / 2 : ℝ))) :
    Tendsto (fun R : ℝ ↦ (2 * Real.pi : ℂ)⁻¹ *
      ∫ y in (-R)..R, Complex.exp (Complex.I * z * y) * G y) atTop (𝓝 (f z : ℂ)) := by
  have hG_cont : Continuous G := continuous_iff_continuousAt.mpr fun y ↦ (hG_deriv y).continuousAt
  let C_tail_tot : ℝ := 2 * ((3 * A₀ + 2 * A₁) / z)
  let K : ℝ → ℝ → ℂ := fun d y ↦
    Complex.exp (-((d⁻¹ : ℝ) : ℂ) * (y : ℂ) ^ 2 + Complex.I * z * y) * G y
  have hK_cont : ∀ d : ℝ, Continuous (K d) := fun d ↦
    (by fun_prop : Continuous fun y : ℝ ↦
      Complex.exp (-((d⁻¹ : ℝ) : ℂ) * (y : ℂ) ^ 2 + Complex.I * z * y)).mul hG_cont
  have hK_int : ∀ d > 0, Integrable (K d) := fun d hd ↦ by
    have hre : (0 : ℝ) < ((d⁻¹ : ℝ) : ℂ).re := by simpa using inv_pos.mpr hd
    have hg : Integrable fun y : ℝ ↦
        Complex.exp (-((d⁻¹ : ℝ) : ℂ) * (y : ℂ) ^ 2 + Complex.I * z * y) := by
      rw [show (fun y : ℝ ↦ Complex.exp (-((d⁻¹ : ℝ) : ℂ) * (y : ℂ) ^ 2 + Complex.I * z * y)) =
        fun v : ℝ ↦ Complex.exp (-((d⁻¹ : ℝ) : ℂ) * ‖v‖ ^ 2 + (Complex.I * z) * ⟪(1 : ℝ), v⟫_ℝ) from
        funext fun v ↦ by
          simp only [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, mul_one]; congr 2
          rw [← Complex.ofReal_pow v 2, ← Complex.ofReal_pow |v| 2, sq_abs]]
      exact GaussianFourier.integrable_cexp_neg_mul_sq_norm_add hre (Complex.I * z) (1 : ℝ)
    refine (hg.norm.const_mul C_flat).mono' (hK_cont d).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y ↦ ?_)
    rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hG_le y) (norm_nonneg _)
  have htail_unif : ∀ R ≥ 1, ∀ d > 0,
      ‖(∫ y : ℝ, K d y) - ∫ y in (-R)..R, K d y‖ ≤ C_tail_tot * R ^ (-(1 / 2 : ℝ)) := by
    intro R hR d hd
    refine le_of_tendsto ((intervalIntegral_tendsto_integral (hK_int d hd)
      tendsto_neg_atTop_atBot tendsto_id).sub_const _).norm ?_
    filter_upwards [Ici_mem_atTop R] with T (hRT : R ≤ T)
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      ((hK_cont d).intervalIntegrable (μ := volume) (-T) (-R))
      ((hK_cont d).intervalIntegrable (μ := volume) (-R) R)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      ((hK_cont d).intervalIntegrable (μ := volume) (-T) R)
      ((hK_cont d).intervalIntegrable (μ := volume) R T)
    dsimp only [id_eq]
    rw [show (∫ y in (-T)..T, K d y) - ∫ y in (-R)..R, K d y =
      (∫ y in (-T)..(-R), K d y) + ∫ y in R..T, K d y from by rw [← h2, ← h1]; ring]
    have hpos_tail : ‖∫ y in R..T, K d y‖ ≤ (3 * A₀ + 2 * A₁) / z * R ^ (-(1 / 2 : ℝ)) := by
      change ‖∫ y in R..T,
        Complex.exp (-((d⁻¹ : ℝ) : ℂ) * (y : ℂ) ^ 2 + Complex.I * z * y) * G y‖ ≤ _
      simpa [abs_of_pos hz] using norm_intervalIntegral_gaussian_damped_tail_le hA₀ hA₁ hz.ne' hR
        hRT hd (fun y _ ↦ hG_deriv y) hG'_cont.continuousOn
        (fun y hy ↦ by have hy0 : 0 ≤ y := by linarith [mem_Ici.mp hy]
                       simpa [abs_of_nonneg hy0] using hG_bd y (by rwa [abs_of_nonneg hy0]))
        (fun y hy ↦ by have hy0 : 0 ≤ y := by linarith [mem_Ici.mp hy]
                       simpa [abs_of_nonneg hy0] using hG'_bd y (by rwa [abs_of_nonneg hy0]))
    have hneg_rew : ∫ y in (-T)..(-R), K d y = ∫ y in R..T,
        Complex.exp (-((d⁻¹ : ℝ) : ℂ) * (y : ℂ) ^ 2 +
          Complex.I * ((-z : ℝ) : ℂ) * y) * G (-y) := by
      rw [← intervalIntegral.integral_comp_neg]
      exact intervalIntegral.integral_congr fun y _ ↦ by
        simp only [K, Complex.ofReal_neg]; congr 2; ring
    have hneg_tail : ‖∫ y in (-T)..(-R), K d y‖ ≤ (3 * A₀ + 2 * A₁) / z * R ^ (-(1 / 2 : ℝ)) := by
      have hn := norm_intervalIntegral_gaussian_damped_tail_le
        (F := fun y : ℝ ↦ G (-y)) (F' := fun y : ℝ ↦ -(G' (-y))) hA₀ hA₁
        (neg_ne_zero.mpr hz.ne') hR hRT hd
        (fun y _ ↦ by simpa [Function.comp_def] using
          HasDerivAt.scomp (g₁ := G) y (hG_deriv (-y)) (hasDerivAt_neg y))
        ((hG'_cont.comp continuous_neg).neg).continuousOn
        (fun y hy ↦ by have hy0 : 0 ≤ y := by linarith [mem_Ici.mp hy]
                       simpa [abs_neg, abs_of_nonneg hy0] using
                         hG_bd (-y) (by simpa [abs_of_nonneg hy0]))
        (fun y hy ↦ by have hy0 : 0 ≤ y := by linarith [mem_Ici.mp hy]
                       simpa [norm_neg, abs_neg, abs_of_nonneg hy0] using
                         hG'_bd (-y) (by simpa [abs_of_nonneg hy0]))
      rwa [← hneg_rew, abs_neg, abs_of_pos hz] at hn
    exact (norm_add_le _ _).trans ((add_le_add hneg_tail hpos_tail).trans_eq
      (by simp only [C_tail_tot]; ring))
  have hfull_lim : Tendsto (fun d : ℝ ↦ (2 * Real.pi : ℂ)⁻¹ * ∫ y : ℝ, K d y)
      atTop (𝓝 (f z : ℂ)) := by
    refine ((Real.tendsto_integral_gaussian_smul' hf_int hcont_f).comp
      (tendsto_id.atTop_div_const (by positivity : 0 < 4 * Real.pi ^ 2))).congr' ?_
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with d (hd : 0 < d)
    let c : ℝ := d / (4 * Real.pi ^ 2)
    have hc : 0 < c := div_pos hd (by positivity)
    have hre : (0 : ℝ) < ((c⁻¹ : ℝ) : ℂ).re := by simpa using inv_pos.mpr hc
    have hJ : Integrable fun w : ℝ ↦ Complex.exp (-((c⁻¹ : ℝ) : ℂ) * ‖w‖ ^ 2 +
        2 * Real.pi * Complex.I * ⟪z, w⟫_ℝ) := by
      simpa [mul_assoc] using
        GaussianFourier.integrable_cexp_neg_mul_sq_norm_add hre (2 * Real.pi * Complex.I) z
    have hflip := (VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
      Real.continuous_fourierChar continuous_inner hJ hf_int).symm
    rw [show (innerₗ ℝ).flip = innerₗ ℝ from
      LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ real_inner_comm x y] at hflip
    simp_rw [show ∀ (g : ℝ → ℂ) (w : ℝ),
      VectorFourier.fourierIntegral 𝐞 volume (innerₗ ℝ) g w = 𝓕 g w from fun _ _ ↦ rfl] at hflip
    have hfg : ∀ w : ℝ, 𝓕 (fun x : ℝ ↦ Complex.exp (-((c⁻¹ : ℝ) : ℂ) * ‖x‖ ^ 2 +
        2 * Real.pi * Complex.I * ⟪z, x⟫_ℝ)) w =
        (Real.pi * c : ℂ) ^ (Module.finrank ℝ ℝ / 2 : ℂ) *
          Complex.exp (-Real.pi ^ 2 * c * ‖z - w‖ ^ 2) := fun w ↦ by
      rw [fourier_gaussian_innerProductSpace' hre z w]
      congr 2 <;> [simp; (push_cast; field_simp [Real.pi_ne_zero, hc.ne'])]
    have hrew_comp : (fun ξ : ℝ ↦ Complex.exp (-((c⁻¹ : ℝ) : ℂ) * ‖ξ‖ ^ 2 +
        2 * Real.pi * Complex.I * ⟪z, ξ⟫_ℝ) • 𝓕 (fun x : ℝ ↦ (f x : ℂ)) ξ) =
        fun ξ : ℝ ↦ K d (2 * Real.pi * ξ) := funext fun ξ ↦ by
      rw [smul_eq_mul, hFf ξ]
      have hnorm_sq : ((‖ξ‖ : ℂ) ^ 2) = (ξ : ℂ) ^ 2 := by
        rw [Real.norm_eq_abs, ← Complex.ofReal_pow, sq_abs]; push_cast; rfl
      have hc_eq : c⁻¹ = d⁻¹ * (4 * Real.pi ^ 2) := by
        simp only [c]; field_simp [Real.pi_ne_zero, hd.ne']
      simp only [K, RCLike.inner_apply, conj_trivial]
      rw [hnorm_sq, hc_eq]; congr 2; push_cast; ring
    have hlhs_eq := hflip.symm
    simp_rw [hfg] at hlhs_eq
    simp only [Function.comp_apply, id_eq]
    change ∫ w : ℝ, _ = (2 * Real.pi : ℂ)⁻¹ * ∫ y : ℝ, K d y
    rw [hlhs_eq, hrew_comp, Measure.integral_comp_mul_left (K d) (2 * Real.pi),
      abs_of_nonneg (by positivity : 0 ≤ (2 * Real.pi)⁻¹),
      Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [Metric.tendsto_atTop]; intro ε hε
  let K_const : ℝ := (2 * Real.pi)⁻¹ * C_tail_tot
  have hK_nn : 0 ≤ K_const := by positivity
  obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp
    (((show Tendsto (fun R : ℝ ↦ K_const * R ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) from by
      simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul
        K_const).eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 3))).and
      (Ici_mem_atTop (1 : ℝ)))
  refine ⟨R₀, fun R hR ↦ ?_⟩
  have hR1 : 1 ≤ R := (hR₀ R₀ le_rfl).2.trans hR
  have htrunc_lim : Tendsto (fun d : ℝ ↦ (2 * Real.pi : ℂ)⁻¹ * ∫ y in (-R)..R, K d y)
      atTop (𝓝 ((2 * Real.pi : ℂ)⁻¹ *
        ∫ y in (-R)..R, Complex.exp (Complex.I * z * y) * G y)) := by
    refine Tendsto.const_mul _ ?_
    simp_rw [intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (bound := fun _ ↦ C_flat)
      (Filter.Eventually.of_forall fun d ↦ (hK_cont d).aestronglyMeasurable.restrict)
      ?_ (integrableOn_const (by simp)) ?_
    · filter_upwards [Ioi_mem_atTop (0 : ℝ)] with d (hd : 0 < d)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y _
      have hexp1 : ‖Complex.exp (-((d⁻¹ : ℝ) : ℂ) * (y : ℂ) ^ 2 + Complex.I * z * y)‖ ≤ 1 := by
        rw [Complex.norm_exp, show (-((d⁻¹ : ℝ) : ℂ) * (y : ℂ) ^ 2 + Complex.I * z * y).re =
          -d⁻¹ * y ^ 2 by norm_cast; simp [sq], Real.exp_le_one_iff]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (inv_nonneg.mpr hd.le)) (sq_nonneg y)
      rw [norm_mul]
      exact (mul_le_mul hexp1 (hG_le y) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y _
      have harg0 : Tendsto (fun d : ℝ ↦ -((d⁻¹ : ℝ) : ℂ) * (y : ℂ) ^ 2) atTop (𝓝 0) := by
        simpa using (tendsto_inv_atTop_zero.ofReal.neg).mul_const ((y : ℂ) ^ 2)
      simpa [K] using ((Complex.continuous_exp.tendsto _).comp
        (harg0.add (tendsto_const_nhds (x := Complex.I * z * y)))).mul_const (G y)
  obtain ⟨d, hd, h1d, h2d⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    ((htrunc_lim.eventually (Metric.ball_mem_nhds _ (by positivity : (0 : ℝ) < ε / 3))).and
      (hfull_lim.eventually (Metric.ball_mem_nhds _ (by positivity : (0 : ℝ) < ε / 3))))).exists
  have h3d : dist ((2 * Real.pi : ℂ)⁻¹ * ∫ y : ℝ, K d y)
      ((2 * Real.pi : ℂ)⁻¹ * ∫ y in (-R)..R, K d y) < ε / 3 := by
    rw [dist_eq_norm, ← mul_sub, norm_mul, norm_inv, Complex.norm_mul,
      Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    have hle := (mul_le_mul_of_nonneg_left (htail_unif R hR1 d hd) (by positivity)).trans
      (show (2 * Real.pi)⁻¹ * (C_tail_tot * R ^ (-(1 / 2 : ℝ))) ≤
        K_const * R₀ ^ (-(1 / 2 : ℝ)) by
        simpa [K_const, mul_assoc] using mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le (hR₀ R₀ le_rfl).2) hR
            (by norm_num)) hK_nn)
    have hR₀_lt : K_const * R₀ ^ (-(1 / 2 : ℝ)) < ε / 3 := by simpa using (hR₀ R₀ le_rfl).1
    linarith
  rw [dist_comm] at h1d
  linarith [dist_triangle4 ((2 * Real.pi : ℂ)⁻¹ * ∫ y in (-R)..R,
    Complex.exp (Complex.I * z * y) * G y) ((2 * Real.pi : ℂ)⁻¹ * ∫ y in (-R)..R, K d y)
    ((2 * Real.pi : ℂ)⁻¹ * ∫ y : ℝ, K d y) (f z : ℂ),
    show dist ((2 * Real.pi : ℂ)⁻¹ * ∫ y in (-R)..R, K d y)
      ((2 * Real.pi : ℂ)⁻¹ * ∫ y : ℝ, K d y) < ε / 3 by rwa [dist_comm]]

private lemma diff_vertical_deriv_bounds {ι κ : Type*} [Fintype ι] [Nonempty ι]
    [Fintype κ] [Nonempty κ] (θ₁ : ι → ℝ) {n₁ : ι → ℕ} (hn₁ : ∀ i, 0 < n₁ i) (γ₁ : ι → ℝ)
    (θ₂ : κ → ℝ) {n₂ : κ → ℕ} (hn₂ : ∀ j, 0 < n₂ j) (γ₂ : κ → ℝ)
    {t₀ : ℝ} (ht₀₁ : ∀ i, -(θ₁ i) < t₀) (ht₀₂ : ∀ j, t₀ < θ₂ j) :
    let G₁ : ℝ → ℂ := fun y ↦ naiveIntegrand θ₁ n₁ γ₁ (t₀ + Complex.I * y)
    let G₂ : ℝ → ℂ := fun y ↦ naiveIntegrand θ₂ n₂ γ₂ (-(t₀ + Complex.I * y))
    let G : ℝ → ℂ := fun y ↦ G₁ y * G₂ y
    ∃ G' : ℝ → ℂ, ∃ C_flat C_tail A₁ : ℝ, 0 < C_flat ∧ 0 < C_tail ∧ 0 ≤ A₁ ∧
      (∀ y : ℝ, HasDerivAt G (G' y) y) ∧ Continuous G' ∧
      (∀ y : ℝ, ‖G y‖ ≤ C_flat) ∧
      (∀ y : ℝ, 1 ≤ |y| → ‖G y‖ ≤
        C_tail * |y| ^ (-(((∑ i : ι, (n₁ i : ℝ)) + ∑ j : κ, (n₂ j : ℝ)) / 2))) ∧
      (∀ y : ℝ, 1 ≤ |y| → ‖G' y‖ ≤ A₁ * |y| ^ (-(3 / 2 : ℝ))) := by
  intro G₁ G₂ G
  have ht₀₂' : ∀ j : κ, -(θ₂ j) < -t₀ := fun j ↦ by linarith [ht₀₂ j]
  let S₁ : ℝ → ℂ := fun y ↦
    -∑ i : ι, (((γ₁ i : ℂ) ^ 2) / (4 * ((θ₁ i : ℂ) + (t₀ + Complex.I * y)) ^ 2) +
      ((n₁ i : ℂ) / (2 * ((θ₁ i : ℂ) + (t₀ + Complex.I * y)))))
  let S₂ : ℝ → ℂ := fun y ↦
    -∑ j : κ, (((γ₂ j : ℂ) ^ 2) / (4 * ((θ₂ j : ℂ) + (-t₀ + Complex.I * (-y))) ^ 2) +
      ((n₂ j : ℂ) / (2 * ((θ₂ j : ℂ) + (-t₀ + Complex.I * (-y))))))
  let G' : ℝ → ℂ := fun y ↦ (Complex.I * G₁ y * S₁ y) * G₂ y + G₁ y * (-(Complex.I * G₂ y * S₂ y))
  have hG₁_deriv : ∀ y : ℝ, HasDerivAt G₁ (Complex.I * G₁ y * S₁ y) y :=
    hasDerivAt_naiveIntegrand_vertical n₁ γ₁ ht₀₁
  have hG₂_deriv : ∀ y : ℝ, HasDerivAt G₂ (-(Complex.I * G₂ y * S₂ y)) y := fun y ↦ by
    have h2 := (hasDerivAt_naiveIntegrand_vertical n₂ γ₂ ht₀₂' (-y)).scomp y (hasDerivAt_neg y)
    have hrew : ((fun x : ℝ ↦ naiveIntegrand θ₂ n₂ γ₂ ((-t₀ : ℝ) + Complex.I * (x : ℂ))) ∘
        Neg.neg) = G₂ :=
      funext fun x ↦ by dsimp [G₂]; congr 1; push_cast; ring
    rw [hrew] at h2
    refine h2.congr_deriv ?_
    have hpt : (-↑t₀ + -(Complex.I * ↑y) : ℂ) = -(t₀ + Complex.I * y) := by ring
    simp only [G₂, S₂, Complex.ofReal_neg, mul_neg, neg_smul, one_smul, hpt]
  have hG₁_cont : Continuous G₁ :=
    continuous_iff_continuousAt.mpr fun y ↦ (hG₁_deriv y).continuousAt
  have hG₂_cont : Continuous G₂ :=
    continuous_iff_continuousAt.mpr fun y ↦ (hG₂_deriv y).continuousAt
  have hS₁_cont : Continuous S₁ := by
    have hne : ∀ i : ι, ∀ y : ℝ, (θ₁ i : ℂ) + (t₀ + Complex.I * y) ≠ 0 := fun i y ↦
      Complex.slitPlane_ne_zero (Or.inl (by simp; linarith [ht₀₁ i]))
    exact Continuous.neg (continuous_finsetSum _ fun i _ ↦
      (continuous_const.div (by fun_prop) fun y ↦ mul_ne_zero (by norm_num)
        (pow_ne_zero 2 (hne i y))).add (continuous_const.div (by fun_prop)
        fun y ↦ mul_ne_zero (by norm_num) (hne i y)))
  have hS₂_cont : Continuous S₂ := by
    have hne : ∀ j : κ, ∀ y : ℝ, (θ₂ j : ℂ) + (-t₀ + Complex.I * (-y)) ≠ 0 := fun j y ↦
      Complex.slitPlane_ne_zero (Or.inl (by simp; linarith [ht₀₂ j]))
    exact Continuous.neg (continuous_finsetSum _ fun j _ ↦
      (continuous_const.div (by fun_prop) fun y ↦ mul_ne_zero (by norm_num)
        (pow_ne_zero 2 (hne j y))).add (continuous_const.div (by fun_prop)
        fun y ↦ mul_ne_zero (by norm_num) (hne j y)))
  rcases norm_naiveIntegrand_le θ₁ n₁ γ₁ ht₀₁ with ⟨C₁f, C₁t, hC₁f, hC₁t, hflat₁, htail₁⟩
  rcases norm_naiveIntegrand_le θ₂ n₂ γ₂ ht₀₂' with ⟨C₂f, C₂t, hC₂f, hC₂t, hflat₂, htail₂⟩
  have hG₂_le : ∀ y : ℝ, ‖G₂ y‖ ≤ C₂f := fun y ↦ by
    have hrew : G₂ y = naiveIntegrand θ₂ n₂ γ₂ (((-t₀ : ℝ) : ℂ) + Complex.I * ((-y : ℝ) : ℂ)) := by
      dsimp [G₂]; congr 1; push_cast; ring
    rw [hrew]
    exact hflat₂ (-y)
  have hG₂_tail : ∀ y : ℝ, 1 ≤ |y| →
      ‖G₂ y‖ ≤ C₂t * |y| ^ (-((∑ j : κ, (n₂ j : ℝ)) / 2)) := fun y hy ↦ by
    have hrew : G₂ y = naiveIntegrand θ₂ n₂ γ₂ (((-t₀ : ℝ) : ℂ) + Complex.I * ((-y : ℝ) : ℂ)) := by
      dsimp [G₂]; congr 1; push_cast; ring
    rw [hrew]
    simpa [abs_neg] using htail₂ (-y) (by simpa [abs_neg] using hy)
  let K₁ : ℝ := ∑ i : ι, (γ₁ i ^ 2 / 4 + (n₁ i : ℝ) / 2)
  let K₂ : ℝ := ∑ j : κ, (γ₂ j ^ 2 / 4 + (n₂ j : ℝ) / 2)
  have hS₁_bd : ∀ y : ℝ, 1 ≤ |y| → ‖S₁ y‖ ≤ K₁ * |y| ^ (-1 : ℝ) := fun y hy ↦ by
    have hypos : 0 < |y| := lt_of_lt_of_le zero_lt_one hy
    rw [show K₁ * |y| ^ (-1 : ℝ) = ∑ i : ι, (γ₁ i ^ 2 / 4 + (n₁ i : ℝ) / 2) * |y| ^ (-1 : ℝ) from
      Finset.sum_mul _ _ _]
    dsimp only [S₁]
    rw [norm_neg]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    have hw : |y| ≤ ‖(θ₁ i : ℂ) + (t₀ + Complex.I * y)‖ := by
      simpa using Complex.abs_im_le_norm ((θ₁ i : ℂ) + (t₀ + Complex.I * y))
    have hw2 : |y| ≤ ‖(θ₁ i : ℂ) + (t₀ + Complex.I * y)‖ ^ 2 :=
      (le_mul_of_one_le_right hypos.le hy).trans_eq (sq |y|).symm |>.trans (by gcongr)
    rw [add_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_div, norm_pow, norm_mul, norm_pow, Complex.norm_real, Complex.norm_ofNat,
        Real.norm_eq_abs, sq_abs]
      exact (by gcongr : γ₁ i ^ 2 / (4 * ‖(θ₁ i : ℂ) + (t₀ + Complex.I * y)‖ ^ 2) ≤
        γ₁ i ^ 2 / (4 * |y|)).trans_eq (by rw [Real.rpow_neg_one]; ring)
    · rw [norm_div, norm_mul, Complex.norm_natCast, Complex.norm_ofNat]
      exact (by gcongr : (n₁ i : ℝ) / (2 * ‖(θ₁ i : ℂ) + (t₀ + Complex.I * y)‖) ≤
        (n₁ i : ℝ) / (2 * |y|)).trans_eq (by rw [Real.rpow_neg_one]; ring)
  have hS₂_bd : ∀ y : ℝ, 1 ≤ |y| → ‖S₂ y‖ ≤ K₂ * |y| ^ (-1 : ℝ) := fun y hy ↦ by
    have hypos : 0 < |y| := lt_of_lt_of_le zero_lt_one hy
    rw [show K₂ * |y| ^ (-1 : ℝ) = ∑ j : κ, (γ₂ j ^ 2 / 4 + (n₂ j : ℝ) / 2) * |y| ^ (-1 : ℝ) from
      Finset.sum_mul _ _ _]
    dsimp only [S₂]
    rw [norm_neg]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    have hw : |y| ≤ ‖(θ₂ j : ℂ) + (-t₀ + Complex.I * (-y))‖ := by
      simpa [abs_neg] using Complex.abs_im_le_norm ((θ₂ j : ℂ) + (-t₀ + Complex.I * (-y)))
    have hw2 : |y| ≤ ‖(θ₂ j : ℂ) + (-t₀ + Complex.I * (-y))‖ ^ 2 :=
      (le_mul_of_one_le_right hypos.le hy).trans_eq (sq |y|).symm |>.trans (by gcongr)
    rw [add_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_div, norm_pow, norm_mul, norm_pow, Complex.norm_real, Complex.norm_ofNat,
        Real.norm_eq_abs, sq_abs]
      exact (by gcongr : γ₂ j ^ 2 / (4 * ‖(θ₂ j : ℂ) + (-t₀ + Complex.I * (-y))‖ ^ 2) ≤
        γ₂ j ^ 2 / (4 * |y|)).trans_eq (by rw [Real.rpow_neg_one]; ring)
    · rw [norm_div, norm_mul, Complex.norm_natCast, Complex.norm_ofNat]
      exact (by gcongr : (n₂ j : ℝ) / (2 * ‖(θ₂ j : ℂ) + (-t₀ + Complex.I * (-y))‖) ≤
        (n₂ j : ℝ) / (2 * |y|)).trans_eq (by rw [Real.rpow_neg_one]; ring)
  let A₁ : ℝ := C₁t * C₂t * (K₁ + K₂)
  refine ⟨G', C₁f * C₂f, C₁t * C₂t, A₁, mul_pos hC₁f hC₂f, mul_pos hC₁t hC₂t, by positivity,
    fun y ↦ (hG₁_deriv y).mul (hG₂_deriv y),
    (((continuous_const.mul hG₁_cont).mul hS₁_cont).mul hG₂_cont).add
      (hG₁_cont.mul ((continuous_const.mul hG₂_cont).mul hS₂_cont).neg),
    fun y ↦ ?_, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · change ‖G₁ y * G₂ y‖ ≤ C₁f * C₂f
    rw [norm_mul]
    exact mul_le_mul (hflat₁ y) (hG₂_le y) (norm_nonneg _) hC₁f.le
  · have hypos : 0 < |y| := lt_of_lt_of_le zero_lt_one hy
    change ‖G₁ y * G₂ y‖ ≤ _
    rw [norm_mul]
    refine (mul_le_mul (htail₁ y hy) (hG₂_tail y hy) (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [show (C₁t * |y| ^ (-((∑ i : ι, (n₁ i : ℝ)) / 2))) *
          (C₂t * |y| ^ (-((∑ j : κ, (n₂ j : ℝ)) / 2))) =
        (C₁t * C₂t) * (|y| ^ (-((∑ i : ι, (n₁ i : ℝ)) / 2)) *
          |y| ^ (-((∑ j : κ, (n₂ j : ℝ)) / 2))) by ring, ← Real.rpow_add hypos]
    congr 2; ring
  · have hypos : 0 < |y| := lt_of_lt_of_le zero_lt_one hy
    have hsum₁ : (1 / 2 : ℝ) ≤ (∑ i : ι, (n₁ i : ℝ)) / 2 := by
      let i₀ := Classical.arbitrary ι
      have hge : (1 : ℝ) ≤ ∑ i : ι, (n₁ i : ℝ) := by
        exact_mod_cast le_trans (Nat.succ_le_of_lt (hn₁ i₀))
          (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀))
      linarith
    have hsum₂ : (1 / 2 : ℝ) ≤ (∑ j : κ, (n₂ j : ℝ)) / 2 := by
      let j₀ := Classical.arbitrary κ
      have hge : (1 : ℝ) ≤ ∑ j : κ, (n₂ j : ℝ) := by
        exact_mod_cast le_trans (Nat.succ_le_of_lt (hn₂ j₀))
          (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j₀))
      linarith
    have hG₁_bd : ‖G₁ y‖ ≤ C₁t * |y| ^ (-(1 / 2 : ℝ)) :=
      (htail₁ y hy).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hy (by linarith)) hC₁t.le)
    have hG₂_bd : ‖G₂ y‖ ≤ C₂t * |y| ^ (-(1 / 2 : ℝ)) :=
      (hG₂_tail y hy).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hy (by linarith)) hC₂t.le)
    have hpow_le : |y| ^ (-(2 : ℝ)) ≤ |y| ^ (-(3 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hy (by norm_num)
    have ht1 : ‖(Complex.I * G₁ y * S₁ y) * G₂ y‖ ≤ C₁t * C₂t * K₁ * |y| ^ (-(3 / 2 : ℝ)) := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul]
      calc ‖G₁ y‖ * ‖S₁ y‖ * ‖G₂ y‖
          ≤ (C₁t * |y| ^ (-(1 / 2 : ℝ))) * (K₁ * |y| ^ (-1 : ℝ)) *
              (C₂t * |y| ^ (-(1 / 2 : ℝ))) :=
            mul_le_mul (mul_le_mul hG₁_bd (hS₁_bd y hy) (norm_nonneg _) (by positivity))
              hG₂_bd (norm_nonneg _) (by positivity)
        _ = C₁t * C₂t * K₁ * |y| ^ (-(2 : ℝ)) := by
            rw [show |y| ^ (-(2 : ℝ)) =
                |y| ^ (-(1 / 2 : ℝ)) * |y| ^ (-1 : ℝ) * |y| ^ (-(1 / 2 : ℝ)) from by
              rw [← Real.rpow_add hypos, ← Real.rpow_add hypos]; congr 1; norm_num]
            ring
        _ ≤ C₁t * C₂t * K₁ * |y| ^ (-(3 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
    have ht2 : ‖G₁ y * (-(Complex.I * G₂ y * S₂ y))‖ ≤ C₁t * C₂t * K₂ * |y| ^ (-(3 / 2 : ℝ)) := by
      rw [norm_mul, norm_neg, norm_mul, norm_mul, Complex.norm_I, one_mul]
      calc ‖G₁ y‖ * (‖G₂ y‖ * ‖S₂ y‖)
          ≤ (C₁t * |y| ^ (-(1 / 2 : ℝ))) * ((C₂t * |y| ^ (-(1 / 2 : ℝ))) *
              (K₂ * |y| ^ (-1 : ℝ))) :=
            mul_le_mul hG₁_bd (mul_le_mul hG₂_bd (hS₂_bd y hy) (norm_nonneg _) (by positivity))
              (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
        _ = C₁t * C₂t * K₂ * |y| ^ (-(2 : ℝ)) := by
            rw [show |y| ^ (-(2 : ℝ)) =
                |y| ^ (-(1 / 2 : ℝ)) * (|y| ^ (-(1 / 2 : ℝ)) * |y| ^ (-1 : ℝ)) from by
              rw [← Real.rpow_add hypos, ← Real.rpow_add hypos]; congr 1; norm_num]
            ring
        _ ≤ C₁t * C₂t * K₂ * |y| ^ (-(3 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
    exact (norm_add_le _ _).trans ((add_le_add ht1 ht2).trans_eq (by dsimp [A₁]; ring))

/-- **Theorem 3 (`Theorem:diff`), symmetric principal-value Bromwich inversion**: for all positive
integer degrees `n₁ i ≥ 1`, `n₂ j ≥ 1`, all `z > 0`, and any vertical line `t₀` in the open
convergence strip `∀ i, -θ₁ i < t₀` and `∀ j, t₀ < θ₂ j`, the symmetric Bromwich cutoff integral
converges to `chiSquaredDiffPDFReal θ₁ n₁ γ₁ θ₂ n₂ γ₂ z` (`Univariate_integral_reduced.tex:1354,
1778`). -/
theorem tendsto_bromwich_integral_chiSquaredDiffPDFReal {ι κ : Type*} [Fintype ι] [Nonempty ι]
    [Fintype κ] [Nonempty κ] {θ₁ : ι → ℝ} (hθ₁ : ∀ i, 0 < θ₁ i) {n₁ : ι → ℕ}
    (hn₁ : ∀ i, 0 < n₁ i) (γ₁ : ι → ℝ) {θ₂ : κ → ℝ} (hθ₂ : ∀ j, 0 < θ₂ j) {n₂ : κ → ℕ}
    (hn₂ : ∀ j, 0 < n₂ j) (γ₂ : κ → ℝ) {t₀ : ℝ}
    (ht₀₁ : ∀ i, -(θ₁ i) < t₀) (ht₀₂ : ∀ j, t₀ < θ₂ j) {z : ℝ} (hz : 0 < z) :
    Tendsto (fun R : ℝ ↦ ((kappa θ₁ n₁ γ₁ * kappa θ₂ n₂ γ₂ : ℝ) : ℂ) / (2 * Real.pi * Complex.I) *
      ∫ y in (-R)..R, naiveIntegrand θ₁ n₁ γ₁ (t₀ + Complex.I * y) *
        naiveIntegrand θ₂ n₂ γ₂ (-(t₀ + Complex.I * y)) *
        Complex.exp (z * (t₀ + Complex.I * y)) * Complex.I)
      atTop (𝓝 (chiSquaredDiffPDFReal θ₁ n₁ γ₁ θ₂ n₂ γ₂ z : ℂ)) := by
  let K₀ : ℝ := kappa θ₁ n₁ γ₁ * kappa θ₂ n₂ γ₂
  have hK₀ : 0 < K₀ := mul_pos (kappa_pos hθ₁ n₁ γ₁) (kappa_pos hθ₂ n₂ γ₂)
  have hK₀C : (K₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hK₀.ne'
  let G₀ : ℝ → ℂ := fun y ↦
    naiveIntegrand θ₁ n₁ γ₁ (t₀ + Complex.I * y) *
      naiveIntegrand θ₂ n₂ γ₂ (-(t₀ + Complex.I * y))
  obtain ⟨G₀', C_flat, C_tail, A₁, hC_flat, hC_tail, hA₁, hG₀_deriv, hG₀'_cont, hG₀_le, hG₀_bd,
    hG₀'_bd⟩ := diff_vertical_deriv_bounds θ₁ hn₁ γ₁ θ₂ hn₂ γ₂ ht₀₁ ht₀₂
  let G : ℝ → ℂ := fun y ↦ (K₀ : ℂ) * G₀ y
  have hsum_ge : (1 : ℝ) ≤ ((∑ i : ι, (n₁ i : ℝ)) + ∑ j : κ, (n₂ j : ℝ)) / 2 := by
    let i₀ := Classical.arbitrary ι
    let j₀ := Classical.arbitrary κ
    have h1 : (1 : ℝ) ≤ ∑ i : ι, (n₁ i : ℝ) := by
      exact_mod_cast le_trans (Nat.succ_le_of_lt (hn₁ i₀))
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀))
    have h2 : (1 : ℝ) ≤ ∑ j : κ, (n₂ j : ℝ) := by
      exact_mod_cast le_trans (Nat.succ_le_of_lt (hn₂ j₀))
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j₀))
    linarith
  let f_t0 : ℝ → ℝ := fun x ↦ Real.exp (-t₀ * x) * chiSquaredDiffPDFReal θ₁ n₁ γ₁ θ₂ n₂ γ₂ x
  have hf_int : Integrable fun x : ℝ ↦ (f_t0 x : ℂ) := Complex.ofRealCLM.integrable_comp
    (integrable_exp_neg_mul_chiSquaredDiffPDFReal hθ₁ hn₁ γ₁ hθ₂ hn₂ γ₂ ht₀₁ ht₀₂)
  have hcont_f : ContinuousAt (fun x : ℝ ↦ (f_t0 x : ℂ)) z :=
    Complex.continuous_ofReal.continuousAt.comp
      (((Real.continuous_exp.comp (continuous_const_mul (-t₀))).continuousAt).mul
        ((continuousOn_chiSquaredDiffPDFReal_Ioi hθ₁ hn₁ γ₁ hθ₂ hn₂ γ₂).continuousAt
          (Ioi_mem_nhds hz)))
  have hFf : ∀ ξ : ℝ, 𝓕 (fun x : ℝ ↦ (f_t0 x : ℂ)) ξ = G (2 * Real.pi * ξ) := fun ξ ↦ by
    simpa [f_t0, G, G₀, K₀, Complex.ofReal_mul, mul_assoc] using
      fourier_tilted_chiSquaredDiffPDFReal hθ₁ hn₁ γ₁ hθ₂ hn₂ γ₂ ht₀₁ ht₀₂ ξ
  have hG_bd : ∀ y : ℝ, 1 ≤ |y| → ‖G y‖ ≤ (K₀ * C_tail) * |y| ^ (-(1 / 2 : ℝ)) := fun y hy ↦ by
    change ‖(K₀ : ℂ) * G₀ y‖ ≤ (K₀ * C_tail) * |y| ^ (-(1 / 2 : ℝ))
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hK₀.le]
    have hle : ‖G₀ y‖ ≤ C_tail * |y| ^ (-(1 / 2 : ℝ)) :=
      (hG₀_bd y hy).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hy (by linarith)) hC_tail.le)
    exact (mul_le_mul_of_nonneg_left hle hK₀.le).trans_eq (by ring)
  have hinner := tendsto_bromwich_of_fourier_damped (mul_nonneg hK₀.le hC_tail.le)
    (mul_nonneg hK₀.le hA₁) hz hf_int hcont_f hFf (fun y ↦ (hG₀_deriv y).const_mul (K₀ : ℂ))
    (continuous_const.mul hG₀'_cont)
    (fun y ↦ by change ‖(K₀ : ℂ) * G₀ y‖ ≤ K₀ * C_flat
                rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hK₀.le]
                exact mul_le_mul_of_nonneg_left (hG₀_le y) hK₀.le)
    hG_bd
    (fun y hy ↦ by change ‖(K₀ : ℂ) * G₀' y‖ ≤ K₀ * A₁ * |y| ^ (-(3 / 2 : ℝ))
                   rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hK₀.le]
                   exact (mul_le_mul_of_nonneg_left (hG₀'_bd y hy) hK₀.le).trans_eq (by ring))
  have houter := hinner.const_mul (Complex.exp ((t₀ * z : ℝ) : ℂ))
  have hcancel : Complex.exp ((t₀ * z : ℝ) : ℂ) * (f_t0 z : ℂ) =
      (chiSquaredDiffPDFReal θ₁ n₁ γ₁ θ₂ n₂ γ₂ z : ℂ) := by
    simp only [f_t0, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg]
    rw [← mul_assoc, ← Complex.exp_add, show (t₀ : ℂ) * z + -(t₀ : ℂ) * z = 0 by ring,
      Complex.exp_zero, one_mul]
  rw [hcancel] at houter
  refine houter.congr fun R ↦ ?_
  rw [intervalIntegral.integral_mul_const Complex.I]
  have hpull : (∫ y in (-R)..R, G₀ y * Complex.exp (z * (t₀ + Complex.I * y))) =
      Complex.exp ((t₀ * z : ℝ) : ℂ) * (K₀ : ℂ)⁻¹ *
        ∫ y in (-R)..R, Complex.exp (Complex.I * z * y) * G y := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    simp only [G]
    rw [show Complex.exp ((z : ℂ) * ((t₀ : ℂ) + Complex.I * (y : ℂ))) =
      Complex.exp ((t₀ * z : ℝ) : ℂ) * Complex.exp (Complex.I * z * y) by
      rw [← Complex.exp_add]; congr 1; push_cast; ring]
    field_simp [hK₀C]
  rw [show (∫ y in (-R)..R, naiveIntegrand θ₁ n₁ γ₁ (t₀ + Complex.I * y) *
      naiveIntegrand θ₂ n₂ γ₂ (-(t₀ + Complex.I * y)) *
      Complex.exp (z * (t₀ + Complex.I * y))) =
    ∫ y in (-R)..R, G₀ y * Complex.exp (z * (t₀ + Complex.I * y)) from rfl, hpull]
  dsimp only [K₀] at hK₀C ⊢
  field_simp [Complex.I_ne_zero, hK₀C]

/-- **Theorem 3 (`Theorem:diff`) at `z = 0`**: when `2 < ∑ n₁ + ∑ n₂`, the vertical-line
Bromwich integrand is Lebesgue integrable on `ℝ` and its symmetric cutoff converges to
`chiSquaredDiffPDFReal θ₁ n₁ γ₁ θ₂ n₂ γ₂ 0`. -/
theorem tendsto_bromwich_integral_chiSquaredDiffPDFReal_zero {ι κ : Type*}
    [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]
    {θ₁ : ι → ℝ} (hθ₁ : ∀ i, 0 < θ₁ i) {n₁ : ι → ℕ} (hn₁ : ∀ i, 0 < n₁ i) (γ₁ : ι → ℝ)
    {θ₂ : κ → ℝ} (hθ₂ : ∀ j, 0 < θ₂ j) {n₂ : κ → ℕ} (hn₂ : ∀ j, 0 < n₂ j) (γ₂ : κ → ℝ)
    (hdeg : 2 < (∑ i : ι, n₁ i) + ∑ j : κ, n₂ j) {t₀ : ℝ}
    (ht₀₁ : ∀ i, -(θ₁ i) < t₀) (ht₀₂ : ∀ j, t₀ < θ₂ j) :
    Integrable (fun y : ℝ ↦
      naiveIntegrand θ₁ n₁ γ₁ (t₀ + Complex.I * y) *
        naiveIntegrand θ₂ n₂ γ₂ (-(t₀ + Complex.I * y))) ∧
      Tendsto (fun R : ℝ ↦ ((kappa θ₁ n₁ γ₁ * kappa θ₂ n₂ γ₂ : ℝ) : ℂ) /
          (2 * Real.pi * Complex.I) *
        ∫ y in (-R)..R, naiveIntegrand θ₁ n₁ γ₁ (t₀ + Complex.I * y) *
          naiveIntegrand θ₂ n₂ γ₂ (-(t₀ + Complex.I * y)) * Complex.I)
        atTop (𝓝 (chiSquaredDiffPDFReal θ₁ n₁ γ₁ θ₂ n₂ γ₂ 0 : ℂ)) := by
  let G₀ : ℝ → ℂ := fun y ↦
    naiveIntegrand θ₁ n₁ γ₁ (t₀ + Complex.I * y) *
      naiveIntegrand θ₂ n₂ γ₂ (-(t₀ + Complex.I * y))
  obtain ⟨_, C_flat, C_tail, _, hC_flat, hC_tail, _, hG₀_deriv, _, hG₀_le, hG₀_bd, _⟩ :=
    diff_vertical_deriv_bounds θ₁ hn₁ γ₁ θ₂ hn₂ γ₂ ht₀₁ ht₀₂
  have hG₀_cont : Continuous G₀ :=
    continuous_iff_continuousAt.mpr fun y ↦ (hG₀_deriv y).continuousAt
  have hG₀_int : Integrable G₀ := by
    let B₁ : ℝ → ℝ := (Icc (-1 : ℝ) 1).indicator fun _ ↦ C_flat
    let B₂ : ℝ → ℝ := (Ioi (1 : ℝ)).indicator fun y ↦ C_tail * y ^ (-(3 / 2 : ℝ))
    have hB₁ : Integrable B₁ :=
      (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc
    have hB₂ : Integrable B₂ := IntegrableOn.integrable_indicator
      ((integrableOn_Ioi_rpow_of_lt (a := -(3 / 2 : ℝ)) (by norm_num) zero_lt_one).const_mul
        C_tail) measurableSet_Ioi
    refine ((hB₁.add hB₂).add hB₂.comp_neg).mono' hG₀_cont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y ↦ ?_)
    have hb1 : 0 ≤ B₁ y := Set.indicator_nonneg (fun _ _ ↦ hC_flat.le) y
    have hb2 : ∀ w, 0 ≤ B₂ w := fun w ↦ Set.indicator_nonneg (fun x hx ↦
      mul_nonneg hC_tail.le (Real.rpow_nonneg (zero_le_one.trans (mem_Ioi.mp hx).le) _)) w
    change ‖G₀ y‖ ≤ B₁ y + B₂ y + B₂ (-y)
    by_cases hy : |y| ≤ 1
    · have := Set.indicator_of_mem (mem_Icc.mpr (abs_le.mp hy)) (fun _ : ℝ ↦ C_flat)
      have hG := hG₀_le y
      change ‖G₀ y‖ ≤ C_flat at hG
      linarith [hb2 y, hb2 (-y)]
    · have hy1 : 1 < |y| := lt_of_not_ge hy
      have hexp : -(((∑ i : ι, (n₁ i : ℝ)) + ∑ j : κ, (n₂ j : ℝ)) / 2) ≤ -(3 / 2 : ℝ) := by
        have : (3 : ℝ) ≤ (∑ i : ι, (n₁ i : ℝ)) + ∑ j : κ, (n₂ j : ℝ) := by exact_mod_cast hdeg
        linarith
      have htail' := (hG₀_bd y hy1.le).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hy1.le hexp) hC_tail.le)
      change ‖G₀ y‖ ≤ C_tail * |y| ^ (-(3 / 2 : ℝ)) at htail'
      rcases le_total 0 y with hy0 | hy0
      · have hmem : y ∈ Ioi (1 : ℝ) := by rwa [abs_of_nonneg hy0] at hy1
        have hB : C_tail * |y| ^ (-(3 / 2 : ℝ)) ≤ B₂ y + B₂ (-y) := by
          simpa [B₂, hmem, abs_of_nonneg hy0] using le_add_of_nonneg_right (a := B₂ y) (hb2 (-y))
        linarith [hb1]
      · have hyneg : y < 0 := by
          by_contra h0
          have : y = 0 := le_antisymm hy0 (not_lt.mp h0)
          subst this; exact absurd (by simpa using hy1) (by norm_num)
        have hmem : -y ∈ Ioi (1 : ℝ) := by rwa [abs_of_neg hyneg] at hy1
        have hB : C_tail * |y| ^ (-(3 / 2 : ℝ)) ≤ B₂ y + B₂ (-y) := by
          simpa [B₂, hmem, abs_of_neg hyneg] using le_add_of_nonneg_left (a := B₂ (-y)) (hb2 y)
        linarith [hb1]
  refine ⟨hG₀_int, ?_⟩
  let f_t0 : ℝ → ℂ := fun x ↦
    ((Real.exp (-t₀ * x) * chiSquaredDiffPDFReal θ₁ n₁ γ₁ θ₂ n₂ γ₂ x : ℝ) : ℂ)
  have hf_int : Integrable f_t0 := Complex.ofRealCLM.integrable_comp
    (integrable_exp_neg_mul_chiSquaredDiffPDFReal hθ₁ hn₁ γ₁ hθ₂ hn₂ γ₂ ht₀₁ ht₀₂)
  have hFf_eq : 𝓕 f_t0 = fun ξ : ℝ ↦
      ((kappa θ₁ n₁ γ₁ * kappa θ₂ n₂ γ₂ : ℝ) : ℂ) * G₀ (2 * Real.pi * ξ) := funext fun ξ ↦ by
    simpa [f_t0, G₀, Complex.ofReal_mul, mul_assoc] using
      fourier_tilted_chiSquaredDiffPDFReal hθ₁ hn₁ γ₁ hθ₂ hn₂ γ₂ ht₀₁ ht₀₂ ξ
  have hFf_int : Integrable (𝓕 f_t0) := by
    rw [hFf_eq]
    simpa [Complex.ofReal_mul] using
      (hG₀_int.comp_mul_left' (mul_ne_zero two_ne_zero Real.pi_ne_zero)).const_mul _
  have hcont_f : ContinuousAt f_t0 0 := Complex.continuous_ofReal.continuousAt.comp
    (((Real.continuous_exp.comp (continuous_const_mul (-t₀))).continuousAt).mul
      (continuousAt_chiSquaredDiffPDFReal_zero hθ₁ hn₁ γ₁ hθ₂ hn₂ γ₂ hdeg))
  have hinv := hf_int.fourierInv_fourier_eq hFf_int hcont_f
  rw [Real.fourierInv_eq'] at hinv
  simp only [RCLike.inner_apply, conj_trivial, mul_zero, Complex.ofReal_zero, zero_mul,
    Complex.exp_zero, one_smul, f_t0, Real.exp_zero, one_mul] at hinv
  rw [hFf_eq, integral_const_mul] at hinv
  have hmc := Measure.integral_comp_mul_left G₀ (2 * Real.pi)
  rw [hmc, abs_of_nonneg (by positivity : 0 ≤ (2 * Real.pi)⁻¹), Complex.real_smul] at hinv
  have htend :=
    (intervalIntegral_tendsto_integral hG₀_int tendsto_neg_atTop_atBot tendsto_id).const_mul
      (((kappa θ₁ n₁ γ₁ * kappa θ₂ n₂ γ₂ : ℝ) : ℂ) / (2 * Real.pi))
  have hlim_eq : (((kappa θ₁ n₁ γ₁ * kappa θ₂ n₂ γ₂ : ℝ) : ℂ) / (2 * Real.pi)) *
      ∫ y : ℝ, G₀ y = (chiSquaredDiffPDFReal θ₁ n₁ γ₁ θ₂ n₂ γ₂ 0 : ℂ) := by
    rw [← hinv]
    have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
      mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    push_cast; field_simp [hpi]
  rw [hlim_eq] at htend
  refine htend.congr fun R ↦ ?_
  dsimp only [id_eq, G₀]
  rw [intervalIntegral.integral_mul_const Complex.I]
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  field_simp [Complex.I_ne_zero, hpi]

end DiffBromwich

end Papers.arxiv_2305_07434
