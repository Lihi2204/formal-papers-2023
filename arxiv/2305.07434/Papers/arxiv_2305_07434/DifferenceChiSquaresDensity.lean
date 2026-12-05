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

public import Papers.arxiv_2305_07434.Defs

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Density

/-!
# Convolution Density, Positivity, and Reflection Symmetry for `Z = X - Y` (`§4`)

Establishes the exact Lebesgue convolution density `chiSquaredDiffPDFReal` of
`chiSquaredDiffMeasure` (`Univariate_integral_reduced.tex:1334-1370`), absence of atoms,
reflection symmetry `f_{X - Y}(z) = f_{Y - X}(-z)`, pointwise exponential-polynomial upper bounds
and dominated convolution bounds, and strict positivity on `ℝ \ {0}` (and at `0` when
`2 < ∑ n₁ + ∑ n₂`).

## Main declarations

* `Papers.«arxiv-2305.07434».chiSquaredDiffMeasure_eq_withDensity`
* `Papers.«arxiv-2305.07434».noAtoms_chiSquaredDiffMeasure`,
  `Papers.«arxiv-2305.07434».chiSquaredDiffMeasure_Iio_eq_Iic`
* `Papers.«arxiv-2305.07434».chiSquaredDiffPDFReal_neg`
* `Papers.«arxiv-2305.07434».chiSquaredDiffPDFReal_pos_of_ne_zero`,
  `Papers.«arxiv-2305.07434».chiSquaredDiffPDFReal_pos_zero`

## Source correspondence

* `Univariate_integral_reduced.tex:1334-1370` (`Theorem:diff`), `1771-1804`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Metric Real Set
open scoped ENNReal NNReal Topology InnerProductSpace

namespace Papers.arxiv_2305_07434

/-! ### 1. Convolution Density and Reflection Symmetry -/

section ConvolutionAndBounds

/-- Measurability of the convolution integrand `(z, y) ↦ f₁ (z + y) * f₂ y` on `ℝ × ℝ`. -/
theorem measurable_conv_integrand {ι κ : Type*} [Fintype ι] [Fintype κ]
    (θ₁ : ι → ℝ) (n₁ : ι → ℕ) (γ₁ : ι → ℝ)
    (θ₂ : κ → ℝ) (n₂ : κ → ℕ) (γ₂ : κ → ℝ) :
    Measurable fun p : ℝ × ℝ ↦
      chiSquaredLinCombPDFReal θ₁ n₁ γ₁ (p.1 + p.2) *
        chiSquaredLinCombPDFReal θ₂ n₂ γ₂ p.2 :=
  ((measurable_chiSquaredLinCombPDFReal θ₁ n₁ γ₁).comp
    (measurable_fst.add measurable_snd)).mul
    ((measurable_chiSquaredLinCombPDFReal θ₂ n₂ γ₂).comp measurable_snd)

/-- For fixed `z`, the support of `y ↦ f₁ (z + y) * f₂ y` is contained in `Ioi (max 0 (-z))`. -/
private lemma conv_integrand_eq_zero_of_notMem_Ioi {ι κ : Type*} [Fintype ι] [Fintype κ]
    (θ₁ : ι → ℝ) (n₁ : ι → ℕ) (γ₁ : ι → ℝ)
    (θ₂ : κ → ℝ) (n₂ : κ → ℕ) (γ₂ : κ → ℝ) (z y : ℝ)
    (hy : y ∉ Ioi (max 0 (-z))) :
    chiSquaredLinCombPDFReal θ₁ n₁ γ₁ (z + y) * chiSquaredLinCombPDFReal θ₂ n₂ γ₂ y = 0 := by
  simp only [mem_Ioi, max_lt_iff, not_and_or, not_lt] at hy
  rcases hy with hy0 | hyz
  · simp [chiSquaredLinCombPDFReal_of_nonpos θ₂ n₂ γ₂ hy0]
  · simp [chiSquaredLinCombPDFReal_of_nonpos θ₁ n₁ γ₁ (by linarith : z + y ≤ 0)]

/-- Exact Lebesgue density presentation of `chiSquaredDiffMeasure` via `chiSquaredDiffPDFReal`. -/
theorem chiSquaredDiffMeasure_eq_withDensity {ι κ : Type*} [Fintype ι] [Nonempty ι]
    [Fintype κ] [Nonempty κ] {θ₁ : ι → ℝ} (hθ₁ : ∀ i, 0 < θ₁ i) {n₁ : ι → ℕ}
    (hn₁ : ∀ i, 0 < n₁ i) (γ₁ : ι → ℝ) {θ₂ : κ → ℝ} (hθ₂ : ∀ j, 0 < θ₂ j) {n₂ : κ → ℕ}
    (hn₂ : ∀ j, 0 < n₂ j) (γ₂ : κ → ℝ) :
    chiSquaredDiffMeasure θ₁ (fun i ↦ (n₁ i : ℝ))
        (fun i ↦ ⟨γ₁ i ^ 2 / (2 * θ₁ i), div_nonneg (sq_nonneg _) (mul_pos two_pos (hθ₁ i)).le⟩)
        θ₂ (fun j ↦ (n₂ j : ℝ))
        (fun j ↦ ⟨γ₂ j ^ 2 / (2 * θ₂ j), div_nonneg (sq_nonneg _) (mul_pos two_pos (hθ₂ j)).le⟩) =
      volume.withDensity fun z ↦ ENNReal.ofReal (chiSquaredDiffPDFReal θ₁ n₁ γ₁ θ₂ n₂ γ₂ z) := by
  let f₁ := chiSquaredLinCombPDFReal θ₁ n₁ γ₁
  let f₂ := chiSquaredLinCombPDFReal θ₂ n₂ γ₂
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
  have hμ₁ : μ₁ = volume.withDensity fun x ↦ ENNReal.ofReal (f₁ x) :=
    chiSquaredLinCombMeasure_eq_withDensity hθ₁ hn₁ γ₁
  have hμ₂ : μ₂ = volume.withDensity fun y ↦ ENNReal.ofReal (f₂ y) :=
    chiSquaredLinCombMeasure_eq_withDensity hθ₂ hn₂ γ₂
  let K : ℝ × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (f₁ (p.1 + p.2) * f₂ p.2)
  have hK_meas : Measurable K := (measurable_conv_integrand θ₁ n₁ γ₁ θ₂ n₂ γ₂).ennreal_ofReal
  let g : ℝ → ℝ≥0∞ := fun z ↦ ∫⁻ y : ℝ, K (z, y)
  have hg_meas : Measurable g := hK_meas.lintegral_prod_right
  have hg_int : ∫⁻ z : ℝ, g z = 1 := by
    rw [show ∫⁻ z : ℝ, g z = ∫⁻ z : ℝ, ∫⁻ y : ℝ, K (z, y) from rfl,
      lintegral_lintegral_swap hK_meas.aemeasurable]
    have hinner : ∀ y : ℝ, (∫⁻ z : ℝ, K (z, y)) = ENNReal.ofReal (f₂ y) := fun y ↦ by
      have hm_z : Measurable fun z : ℝ ↦ ENNReal.ofReal (f₁ z * f₂ y) :=
        ((measurable_chiSquaredLinCombPDFReal θ₁ n₁ γ₁).mul measurable_const).ennreal_ofReal
      have hrew : (fun z : ℝ ↦ K (z, y)) = fun z ↦ ENNReal.ofReal (f₁ (z + y) * f₂ y) := rfl
      rw [hrew, (measurePreserving_add_right (volume : Measure ℝ) y).lintegral_comp hm_z]
      have hsplit : (fun z : ℝ ↦ ENNReal.ofReal (f₁ z * f₂ y)) =
          fun z ↦ ENNReal.ofReal (f₁ z) * ENNReal.ofReal (f₂ y) := funext fun z ↦
        ENNReal.ofReal_mul (chiSquaredLinCombPDFReal_nonneg _ _ _ _)
      rw [hsplit,
        lintegral_mul_const _ (measurable_chiSquaredLinCombPDFReal θ₁ n₁ γ₁).ennreal_ofReal]
      have h1 : (∫⁻ z : ℝ, ENNReal.ofReal (f₁ z)) = 1 := by
        have := congrArg (fun m : Measure ℝ ↦ m univ) hμ₁
        simpa [measure_univ, withDensity_apply _ MeasurableSet.univ] using this.symm
      rw [h1, one_mul]
    simp_rw [hinner]
    have h2 : (∫⁻ y : ℝ, ENNReal.ofReal (f₂ y)) = 1 := by
      have := congrArg (fun m : Measure ℝ ↦ m univ) hμ₂
      simpa [measure_univ, withDensity_apply _ MeasurableSet.univ] using this.symm
    exact h2
  have hg_lt_top : ∀ᵐ z : ℝ ∂volume, g z < ⊤ :=
    ae_lt_top hg_meas (by rw [hg_int]; exact ENNReal.one_ne_top)
  have hg_eq_ae :
      g =ᵐ[volume] fun z ↦ ENNReal.ofReal (chiSquaredDiffPDFReal θ₁ n₁ γ₁ θ₂ n₂ γ₂ z) := by
    filter_upwards [hg_lt_top] with z hz
    have hm_y : AEStronglyMeasurable (fun y : ℝ ↦ f₁ (z + y) * f₂ y)
        (volume.restrict (Ioi (max 0 (-z)))) :=
      ((measurable_conv_integrand θ₁ n₁ γ₁ θ₂ n₂ γ₂).comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable.restrict
    have hnn_y : 0 ≤ᵐ[volume.restrict (Ioi (max 0 (-z)))] fun y : ℝ ↦ f₁ (z + y) * f₂ y :=
      Filter.Eventually.of_forall fun y ↦ mul_nonneg (chiSquaredLinCombPDFReal_nonneg _ _ _ _)
        (chiSquaredLinCombPDFReal_nonneg _ _ _ _)
    have hIoi_eq : (∫⁻ y in Ioi (max 0 (-z)), ENNReal.ofReal (f₁ (z + y) * f₂ y)) = g z := by
      dsimp [g, K]
      rw [← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      by_cases hy : y ∈ Ioi (max 0 (-z))
      · rw [Set.indicator_of_mem hy]
      · rw [Set.indicator_of_notMem hy]
        dsimp only
        rw [conv_integrand_eq_zero_of_notMem_Ioi θ₁ n₁ γ₁ θ₂ n₂ γ₂ z y hy, ENNReal.ofReal_zero]
    rw [chiSquaredDiffPDFReal_def, integral_eq_lintegral_of_nonneg_ae hnn_y hm_y, hIoi_eq,
      ENNReal.ofReal_toReal hz.ne]
  have hwith_eq : chiSquaredDiffMeasure θ₁ (fun i ↦ (n₁ i : ℝ)) l₁ θ₂ (fun j ↦ (n₂ j : ℝ)) l₂ =
      volume.withDensity g := by
    ext B hB
    have hm_sub : Measurable fun p : ℝ × ℝ ↦ p.1 - p.2 := measurable_fst.sub measurable_snd
    rw [chiSquaredDiffMeasure_def, Measure.map_apply hm_sub hB,
      withDensity_apply _ hB, ← lintegral_indicator hB,
      ← lintegral_indicator_one (hB.preimage hm_sub)]
    have hm1 : AEMeasurable (fun p : ℝ × ℝ ↦
        ((fun p : ℝ × ℝ ↦ p.1 - p.2) ⁻¹' B).indicator (1 : ℝ × ℝ → ℝ≥0∞) p) (μ₁.prod μ₂) :=
      (measurable_const.indicator (hB.preimage hm_sub)).aemeasurable
    change ∫⁻ p : ℝ × ℝ, ((fun p : ℝ × ℝ ↦ p.1 - p.2) ⁻¹' B).indicator 1 p ∂(μ₁.prod μ₂) = _
    rw [lintegral_prod_symm _ hm1]
    have hinner : ∀ y : ℝ, (∫⁻ x : ℝ, B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x - y) ∂μ₁) =
        ∫⁻ z : ℝ, ENNReal.ofReal (f₁ (z + y)) * B.indicator (fun _ ↦ 1) z := fun y ↦ by
      have hm_x : Measurable fun x : ℝ ↦ B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x - y) :=
        (measurable_const.indicator hB).comp (measurable_sub_const y)
      rw [hμ₁, lintegral_withDensity_eq_lintegral_mul₀
        (measurable_chiSquaredLinCombPDFReal θ₁ n₁ γ₁).ennreal_ofReal.aemeasurable
        hm_x.aemeasurable]
      let φ : ℝ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (f₁ (z + y)) * B.indicator (fun _ ↦ 1) z
      have hφ : Measurable φ :=
        (((measurable_chiSquaredLinCombPDFReal θ₁ n₁ γ₁).comp
          (measurable_add_const y)).ennreal_ofReal).mul (measurable_const.indicator hB)
      change (∫⁻ x : ℝ, ENNReal.ofReal (f₁ x) *
            B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x - y)) = _
      have hrew : (fun x : ℝ ↦ ENNReal.ofReal (f₁ x) *
            B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x - y)) =
          fun x : ℝ ↦ φ (x - y) := funext fun x ↦ by
        simp [φ, sub_add_cancel]
      rw [hrew]
      exact (measurePreserving_sub_right (volume : Measure ℝ) y).lintegral_comp hφ
    have hm_out : Measurable fun y : ℝ ↦
        ∫⁻ x : ℝ, B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x - y) ∂μ₁ :=
      Measurable.lintegral_prod_left ((measurable_const.indicator hB).comp hm_sub)
    change (∫⁻ y : ℝ, ∫⁻ x : ℝ, B.indicator (fun _ ↦ 1) (x - y) ∂μ₁ ∂μ₂) = _
    rw [hμ₂, lintegral_withDensity_eq_lintegral_mul₀
      (measurable_chiSquaredLinCombPDFReal θ₂ n₂ γ₂).ennreal_ofReal.aemeasurable
      hm_out.aemeasurable]
    change (∫⁻ y : ℝ, ENNReal.ofReal (f₂ y) *
          ∫⁻ x : ℝ, B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x - y) ∂μ₁) = _
    simp_rw [hinner]
    have hswap : (∫⁻ y : ℝ, ENNReal.ofReal (f₂ y) *
          ∫⁻ z : ℝ, ENNReal.ofReal (f₁ (z + y)) * B.indicator (fun _ ↦ 1) z) =
        ∫⁻ y : ℝ, ∫⁻ z : ℝ, K (z, y) * B.indicator (fun _ ↦ 1) z := by
      refine lintegral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      dsimp only
      have hm_z : Measurable fun z : ℝ ↦
          ENNReal.ofReal (f₁ (z + y)) * B.indicator (fun _ ↦ (1 : ℝ≥0∞)) z :=
        (((measurable_chiSquaredLinCombPDFReal θ₁ n₁ γ₁).comp
          (measurable_add_const y)).ennreal_ofReal).mul (measurable_const.indicator hB)
      rw [← lintegral_const_mul _ hm_z]
      refine lintegral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
      dsimp only
      rw [show K (z, y) = ENNReal.ofReal (f₁ (z + y)) * ENNReal.ofReal (f₂ y) from
        ENNReal.ofReal_mul (chiSquaredLinCombPDFReal_nonneg _ _ _ _)]
      ring
    have hK_swap : Measurable fun p : ℝ × ℝ ↦
        K (p.2, p.1) * B.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.2 :=
      (hK_meas.comp (measurable_snd.prodMk measurable_fst)).mul
        ((measurable_const.indicator hB).comp measurable_snd)
    rw [hswap, lintegral_lintegral_swap hK_swap.aemeasurable]
    refine lintegral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only
    have hm_Kz : Measurable fun x : ℝ ↦ K (z, x) :=
      hK_meas.comp (measurable_const.prodMk measurable_id)
    rw [lintegral_mul_const _ hm_Kz]
    by_cases hzB : z ∈ B <;> simp [g, hzB]
  exact hwith_eq.trans (withDensity_congr_ae hg_eq_ae)

/-- The difference measure `chiSquaredDiffMeasure` has no atoms when `θ₁, n₁, θ₂, n₂ > 0`. -/
theorem noAtoms_chiSquaredDiffMeasure {ι κ : Type*} [Fintype ι] [Nonempty ι]
    [Fintype κ] [Nonempty κ] {θ₁ : ι → ℝ} (hθ₁ : ∀ i, 0 < θ₁ i) {n₁ : ι → ℕ}
    (hn₁ : ∀ i, 0 < n₁ i) (γ₁ : ι → ℝ) {θ₂ : κ → ℝ} (hθ₂ : ∀ j, 0 < θ₂ j) {n₂ : κ → ℕ}
    (hn₂ : ∀ j, 0 < n₂ j) (γ₂ : κ → ℝ) :
    NullSingletonClass (chiSquaredDiffMeasure θ₁ (fun i ↦ (n₁ i : ℝ))
      (fun i ↦ ⟨γ₁ i ^ 2 / (2 * θ₁ i), div_nonneg (sq_nonneg _) (mul_pos two_pos (hθ₁ i)).le⟩)
      θ₂ (fun j ↦ (n₂ j : ℝ))
      (fun j ↦ ⟨γ₂ j ^ 2 / (2 * θ₂ j),
        div_nonneg (sq_nonneg _) (mul_pos two_pos (hθ₂ j)).le⟩)) := by
  rw [chiSquaredDiffMeasure_eq_withDensity hθ₁ hn₁ γ₁ hθ₂ hn₂ γ₂]
  exact nullSingletonClass_withDensity _

/-- Equality of open and closed half-line measures `P(Z < z) = P(Z ≤ z)` for
`chiSquaredDiffMeasure`. -/
theorem chiSquaredDiffMeasure_Iio_eq_Iic {ι κ : Type*} [Fintype ι] [Nonempty ι]
    [Fintype κ] [Nonempty κ] {θ₁ : ι → ℝ} (hθ₁ : ∀ i, 0 < θ₁ i) {n₁ : ι → ℕ}
    (hn₁ : ∀ i, 0 < n₁ i) (γ₁ : ι → ℝ) {θ₂ : κ → ℝ} (hθ₂ : ∀ j, 0 < θ₂ j) {n₂ : κ → ℕ}
    (hn₂ : ∀ j, 0 < n₂ j) (γ₂ : κ → ℝ) (z : ℝ) :
    chiSquaredDiffMeasure θ₁ (fun i ↦ (n₁ i : ℝ))
        (fun i ↦ ⟨γ₁ i ^ 2 / (2 * θ₁ i), div_nonneg (sq_nonneg _) (mul_pos two_pos (hθ₁ i)).le⟩)
        θ₂ (fun j ↦ (n₂ j : ℝ))
        (fun j ↦ ⟨γ₂ j ^ 2 / (2 * θ₂ j), div_nonneg (sq_nonneg _) (mul_pos two_pos (hθ₂ j)).le⟩)
        (Iio z) =
      chiSquaredDiffMeasure θ₁ (fun i ↦ (n₁ i : ℝ))
        (fun i ↦ ⟨γ₁ i ^ 2 / (2 * θ₁ i), div_nonneg (sq_nonneg _) (mul_pos two_pos (hθ₁ i)).le⟩)
        θ₂ (fun j ↦ (n₂ j : ℝ))
        (fun j ↦ ⟨γ₂ j ^ 2 / (2 * θ₂ j), div_nonneg (sq_nonneg _) (mul_pos two_pos (hθ₂ j)).le⟩)
        (Iic z) := by
  have := noAtoms_chiSquaredDiffMeasure hθ₁ hn₁ γ₁ hθ₂ hn₂ γ₂
  rw [show Iic z = Iio z ∪ {z} from by ext x; simp [le_iff_lt_or_eq],
    measure_union (by simp) (measurableSet_singleton z), measure_singleton, add_zero]

/-- Reflection symmetry `f_{X - Y}(z) = f_{Y - X}(-z)` for `chiSquaredDiffPDFReal` at all
`z : ℝ`. -/
theorem chiSquaredDiffPDFReal_neg {ι κ : Type*} [Fintype ι] [Fintype κ]
    (θ₁ : ι → ℝ) (n₁ : ι → ℕ) (γ₁ : ι → ℝ)
    (θ₂ : κ → ℝ) (n₂ : κ → ℕ) (γ₂ : κ → ℝ) (z : ℝ) :
    chiSquaredDiffPDFReal θ₁ n₁ γ₁ θ₂ n₂ γ₂ z =
      chiSquaredDiffPDFReal θ₂ n₂ γ₂ θ₁ n₁ γ₁ (-z) := by
  rw [chiSquaredDiffPDFReal_def, chiSquaredDiffPDFReal_def]
  let φ : ℝ → ℝ := (Ioi (max 0 z)).indicator fun u : ℝ ↦
    chiSquaredLinCombPDFReal θ₂ n₂ γ₂ (-z + u) * chiSquaredLinCombPDFReal θ₁ n₁ γ₁ u
  have hrew : (Ioi (max 0 (-z))).indicator (fun y : ℝ ↦
      chiSquaredLinCombPDFReal θ₁ n₁ γ₁ (z + y) * chiSquaredLinCombPDFReal θ₂ n₂ γ₂ y) =
      fun y : ℝ ↦ φ (z + y) := funext fun y ↦ by
    by_cases hy : y ∈ Ioi (max 0 (-z))
    · have hu : z + y ∈ Ioi (max 0 z) := by
        rw [mem_Ioi, max_lt_iff] at hy ⊢; exact ⟨by linarith [hy.2], by linarith [hy.1]⟩
      simp only [Set.indicator_of_mem hy, φ, Set.indicator_of_mem hu, neg_add_cancel_left,
        mul_comm]
    · have hu : z + y ∉ Ioi (max 0 z) := fun h ↦ hy (by
        rw [mem_Ioi, max_lt_iff] at h ⊢; exact ⟨by linarith [h.2], by linarith [h.1]⟩)
      simp only [Set.indicator_of_notMem hy, φ, Set.indicator_of_notMem hu]
  rw [← integral_indicator measurableSet_Ioi, hrew,
    integral_add_left_eq_self φ z]
  simpa [φ, neg_neg] using integral_indicator (μ := volume)
    (f := fun u : ℝ ↦
      chiSquaredLinCombPDFReal θ₂ n₂ γ₂ (-z + u) * chiSquaredLinCombPDFReal θ₁ n₁ γ₁ u)
    measurableSet_Ioi

/-- Exponential-polynomial pointwise upper bound on `chiSquaredLinCombPDFReal` for all `s > 0`. -/
private lemma chiSquaredLinCombPDFReal_le_rpow_exp {ι : Type*} [Fintype ι] [Nonempty ι]
    {θ : ι → ℝ} (hθ : ∀ i, 0 < θ i) {n : ι → ℕ} (hn : ∀ i, 0 < n i) (γ : ι → ℝ) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∀ s : ℝ, 0 < s →
      chiSquaredLinCombPDFReal θ n γ s ≤
        C * s ^ ((∑ i : ι, (n i : ℝ)) / 2 - 1) * Real.exp (-α * s) := by
  classical
  let κ := Σ i : ι, Fin (n i)
  let A : Matrix κ κ ℝ := Matrix.diagonal fun p : κ ↦ θ p.1
  let m : EuclideanSpace ℝ κ :=
    WithLp.toLp 2 fun p : κ ↦ γ p.1 / (2 * θ p.1 * Real.sqrt (n p.1))
  let θmin : ℝ := Finset.univ.inf' Finset.univ_nonempty θ
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty θ
  have hθmin : 0 < θmin := by dsimp [θmin]; rw [hi₀]; exact hθ i₀
  let B : ℝ := 2 * ‖A.toEuclideanLin m‖
  have hB : 0 ≤ B := by positivity
  let M_exp : ℝ := Real.exp (B ^ 2 / (2 * θmin))
  let S_area : ℝ := ((volume : Measure (EuclideanSpace ℝ κ)).toSphere Set.univ).toReal
  let C₀ : ℝ := (Real.pi ^ (-((∑ i : ι, (n i : ℝ)) / 2)) / 2) *
    (∏ i : ι, (θ i) ^ ((n i : ℝ) / 2)) * Real.exp (-∑ i : ι, γ i ^ 2 / (4 * θ i))
  have hC₀ : 0 < C₀ :=
    mul_pos (mul_pos (div_pos (Real.rpow_pos_of_pos Real.pi_pos _) two_pos)
      (Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (hθ i) _)) (Real.exp_pos _)
  have hS : 0 ≤ S_area := ENNReal.toReal_nonneg
  refine ⟨C₀ * (S_area * M_exp) + 1, θmin / 2, by positivity, by positivity, fun s hs ↦ ?_⟩
  have hmat : s • A = Matrix.diagonal fun p : κ ↦ s * θ p.1 := by
    ext p q; by_cases hpq : p = q <;> simp [A, hpq]
  have hvec : (2 * Real.sqrt s) • A.toEuclideanLin m =
      WithLp.toLp 2 fun p : κ ↦ Real.sqrt s * γ p.1 / Real.sqrt (n p.1) := by
    ext p
    simp only [A, m, PiLp.smul_apply, smul_eq_mul, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
    field_simp [(hθ p.1).ne']
  rw [chiSquaredLinCombPDFReal_eq_fisherBinghamConst hθ hn γ hs, ← hmat, ← hvec]
  have hpt : ∀ x : sphere (0 : EuclideanSpace ℝ κ) 1,
      Real.exp (fisherBinghamWeight (s • A) ((2 * Real.sqrt s) • A.toEuclideanLin m)
        (x : EuclideanSpace ℝ κ)) ≤
        M_exp * Real.exp (-(θmin / 2) * s) := fun x ↦ by
    have hx : ‖(x : EuclideanSpace ℝ κ)‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
    have hquad : θmin * s ≤ ⟪(x : EuclideanSpace ℝ κ),
        (s • A).toEuclideanLin (x : EuclideanSpace ℝ κ)⟫_ℝ := by
      have hre := Matrix.re_inner_toEuclideanLin_diagonal_apply_self (𝕜 := ℝ)
        (fun p : κ ↦ s * θ p.1) (x : EuclideanSpace ℝ κ)
      simp only [RCLike.re_to_real] at hre
      rw [hmat, real_inner_comm]
      change θmin * s ≤
        ⟪(Matrix.diagonal fun p : κ ↦ algebraMap ℝ ℝ (s * θ p.1)).toEuclideanLin
          (x : EuclideanSpace ℝ κ), (x : EuclideanSpace ℝ κ)⟫_ℝ
      rw [hre]
      have hnorm_sq : ∑ p : κ, ‖(x : EuclideanSpace ℝ κ) p‖ ^ 2 = 1 := by
        simp_rw [Real.norm_eq_abs, sq_abs]
        rw [← EuclideanSpace.real_norm_sq_eq, hx, one_pow]
      calc θmin * s = ∑ p : κ, ‖(x : EuclideanSpace ℝ κ) p‖ ^ 2 * (s * θmin) := by
            rw [← Finset.sum_mul, hnorm_sq, one_mul, mul_comm]
        _ ≤ ∑ p : κ, ‖(x : EuclideanSpace ℝ κ) p‖ ^ 2 * (s * θ p.1) := by
            refine Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (Finset.inf'_le θ (Finset.mem_univ p.1)) hs.le)
              (sq_nonneg _)
    have hlin : ⟪(2 * Real.sqrt s) • A.toEuclideanLin m, (x : EuclideanSpace ℝ κ)⟫_ℝ ≤
        B * Real.sqrt s := by
      rw [inner_smul_left, starRingEnd_apply, star_trivial]
      calc (2 * Real.sqrt s) * ⟪A.toEuclideanLin m, (x : EuclideanSpace ℝ κ)⟫_ℝ
          ≤ (2 * Real.sqrt s) * (‖A.toEuclideanLin m‖ * ‖(x : EuclideanSpace ℝ κ)‖) :=
            mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) (by positivity)
        _ = B * Real.sqrt s := by rw [hx, mul_one]; dsimp [B]; ring
    have hwt : fisherBinghamWeight (s • A) ((2 * Real.sqrt s) • A.toEuclideanLin m)
        (x : EuclideanSpace ℝ κ) ≤ B ^ 2 / (2 * θmin) + -(θmin / 2) * s := by
      rw [fisherBinghamWeight_def]
      have hsq_nonneg : 0 ≤ (θmin * Real.sqrt s - B) ^ 2 := sq_nonneg _
      have hr2 : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs.le
      have hsq : 0 ≤ θmin ^ 2 * s - 2 * θmin * B * Real.sqrt s + B ^ 2 := by
        simpa [sub_sq, mul_pow, hr2, mul_assoc, mul_left_comm, mul_comm] using hsq_nonneg
      have hcs : -(θmin * s) + B * Real.sqrt s ≤ B ^ 2 / (2 * θmin) + -(θmin / 2) * s := by
        have hmul : 2 * θmin * (-(θmin * s) + B * Real.sqrt s) ≤
            2 * θmin * (B ^ 2 / (2 * θmin) + -(θmin / 2) * s) := by
          have hdiv : 2 * θmin * (B ^ 2 / (2 * θmin)) = B ^ 2 := by field_simp [hθmin.ne']
          linarith [hsq, hdiv]
        exact le_of_mul_le_mul_left hmul (by positivity)
      linarith
    calc Real.exp (fisherBinghamWeight (s • A) ((2 * Real.sqrt s) • A.toEuclideanLin m)
          (x : EuclideanSpace ℝ κ))
        ≤ Real.exp (B ^ 2 / (2 * θmin) + -(θmin / 2) * s) := Real.exp_le_exp.mpr hwt
      _ = M_exp * Real.exp (-(θmin / 2) * s) := by rw [Real.exp_add]
  have : IsFiniteMeasure (volume : Measure (EuclideanSpace ℝ κ)).toSphere := by
    constructor; rw [TauCeti.toSphere_volume_apply_univ]; exact ENNReal.ofReal_lt_top
  have hfb_le : fisherBinghamConst (s • A) ((2 * Real.sqrt s) • A.toEuclideanLin m) ≤
      S_area * M_exp * Real.exp (-(θmin / 2) * s) := by
    rw [fisherBinghamConst_def]
    calc ∫ x : sphere (0 : EuclideanSpace ℝ κ) 1,
          Real.exp (fisherBinghamWeight (s • A) ((2 * Real.sqrt s) • A.toEuclideanLin m)
            (x : EuclideanSpace ℝ κ)) ∂(volume : Measure (EuclideanSpace ℝ κ)).toSphere
        ≤ ∫ _ : sphere (0 : EuclideanSpace ℝ κ) 1,
          M_exp * Real.exp (-(θmin / 2) * s) ∂(volume : Measure (EuclideanSpace ℝ κ)).toSphere := by
          refine integral_mono ?_ (integrable_const _) fun x ↦ hpt x
          have hcont : Continuous fun x : sphere (0 : EuclideanSpace ℝ κ) 1 ↦
              Real.exp (fisherBinghamWeight (s • A) ((2 * Real.sqrt s) • A.toEuclideanLin m)
                (x : EuclideanSpace ℝ κ)) := by
            simp_rw [fisherBinghamWeight_def]; fun_prop
          have : CompactSpace (sphere (0 : EuclideanSpace ℝ κ) 1) :=
            isCompact_iff_compactSpace.mp (isCompact_sphere _ 1)
          exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      _ = S_area * M_exp * Real.exp (-(θmin / 2) * s) := by
          rw [integral_const, smul_eq_mul, Measure.real_def]; dsimp [S_area]; ring
  have hpow_nn : 0 ≤ s ^ ((∑ i : ι, (n i : ℝ)) / 2 - 1) := Real.rpow_nonneg hs.le _
  dsimp only [C₀]
  calc C₀ * s ^ ((∑ i : ι, (n i : ℝ)) / 2 - 1) *
        fisherBinghamConst (s • A) ((2 * Real.sqrt s) • A.toEuclideanLin m)
      ≤ C₀ * s ^ ((∑ i : ι, (n i : ℝ)) / 2 - 1) * (S_area * M_exp * Real.exp (-(θmin / 2) * s)) :=
        mul_le_mul_of_nonneg_left hfb_le (mul_nonneg hC₀.le hpow_nn)
    _ ≤ (C₀ * (S_area * M_exp) + 1) * s ^ ((∑ i : ι, (n i : ℝ)) / 2 - 1) *
          Real.exp (-(θmin / 2) * s) := by
        have hexp_nn : 0 ≤ Real.exp (-(θmin / 2) * s) := (Real.exp_pos _).le
        nlinarith [mul_nonneg hpow_nn hexp_nn]

/-- Uniform upper bound on `s ^ k * Real.exp (-α * s)` for `0 ≤ k` and `0 < α` on `s > 0`. -/
private lemma rpow_mul_exp_neg_le {k α : ℝ} (hk : 0 ≤ k) (hα : 0 < α) :
    ∃ M : ℝ, 0 < M ∧ ∀ s : ℝ, 0 < s → s ^ k * Real.exp (-α * s) ≤ M := by
  let m : ℕ := Nat.ceil k
  have hkm : k ≤ (m : ℝ) := Nat.le_ceil k
  let M : ℝ := max 1 ((m.factorial : ℝ) * α⁻¹ ^ m)
  refine ⟨M, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun s hs ↦ ?_⟩
  rcases le_or_gt s 1 with hs1 | hs1
  · have hp : s ^ k ≤ 1 := Real.rpow_le_one hs.le hs1 hk
    have he : Real.exp (-α * s) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα.le) hs.le)
    exact ((mul_le_of_le_one_left (Real.exp_pos _).le hp).trans he).trans (le_max_left _ _)
  · have hp : s ^ k ≤ s ^ (m : ℝ) := Real.rpow_le_rpow_of_exponent_le hs1.le hkm
    have hf := Real.pow_div_factorial_le_exp (α * s) (mul_nonneg hα.le hs.le) m
    have hsm : s ^ (m : ℝ) = s ^ m := Real.rpow_natCast s m
    have hbd : s ^ m * Real.exp (-α * s) ≤ (m.factorial : ℝ) * α⁻¹ ^ m := by
      have h1 : α ^ m * s ^ m ≤ Real.exp (α * s) * (m.factorial : ℝ) := by
        rw [← mul_pow]; exact (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m))).mp hf
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-α * s)).le
      have hexp_c : Real.exp (α * s) * (m.factorial : ℝ) * Real.exp (-α * s) = m.factorial := by
        rw [mul_right_comm, ← Real.exp_add, show α * s + -α * s = 0 by ring,
          Real.exp_zero, one_mul]
      rw [hexp_c] at h2
      have hαm : 0 < α ^ m := pow_pos hα m
      calc s ^ m * Real.exp (-α * s)
          = α⁻¹ ^ m * (α ^ m * s ^ m * Real.exp (-α * s)) := by
            rw [inv_pow, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hαm.ne', one_mul]
        _ ≤ α⁻¹ ^ m * (m.factorial : ℝ) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = (m.factorial : ℝ) * α⁻¹ ^ m := mul_comm _ _
    exact ((mul_le_mul_of_nonneg_right (hp.trans_eq hsm) (Real.exp_pos _).le).trans hbd).trans
      (le_max_right _ _)

/-- Global boundedness of `chiSquaredLinCombPDFReal` on `ℝ` when `2 ≤ ∑ i, n i`. -/
private lemma chiSquaredLinCombPDFReal_bddAbove_of_two_le {ι : Type*} [Fintype ι] [Nonempty ι]
    {θ : ι → ℝ} (hθ : ∀ i, 0 < θ i) {n : ι → ℕ} (hn : ∀ i, 0 < n i) (γ : ι → ℝ)
    (hsum : 2 ≤ ∑ i : ι, n i) :
    ∃ M : ℝ, 0 < M ∧ ∀ s : ℝ, chiSquaredLinCombPDFReal θ n γ s ≤ M := by
  rcases chiSquaredLinCombPDFReal_le_rpow_exp hθ hn γ with ⟨C, α, hC, hα, hbd⟩
  have hk : 0 ≤ (∑ i : ι, (n i : ℝ)) / 2 - 1 := by
    have : (2 : ℝ) ≤ ∑ i : ι, (n i : ℝ) := by exact_mod_cast hsum
    linarith
  rcases rpow_mul_exp_neg_le hk hα with ⟨M, hM, hMbd⟩
  refine ⟨C * M, mul_pos hC hM, fun s ↦ ?_⟩
  rcases le_or_gt s 0 with hs | hs
  · rw [chiSquaredLinCombPDFReal_of_nonpos θ n γ hs]; positivity
  · exact (hbd s hs).trans (by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hMbd s hs) hC.le)

/-- Uniform upper bound on `chiSquaredLinCombPDFReal` on `Ici a` for any `a > 0`. -/
theorem chiSquaredLinCombPDFReal_bddAbove_Ici {ι : Type*} [Fintype ι] [Nonempty ι]
    {θ : ι → ℝ} (hθ : ∀ i, 0 < θ i) {n : ι → ℕ} (hn : ∀ i, 0 < n i) (γ : ι → ℝ)
    {a : ℝ} (ha : 0 < a) :
    ∃ M : ℝ, 0 < M ∧ ∀ s : ℝ, a ≤ s → chiSquaredLinCombPDFReal θ n γ s ≤ M := by
  by_cases hsum : 2 ≤ ∑ i : ι, n i
  · obtain ⟨M, hM, hbd⟩ := chiSquaredLinCombPDFReal_bddAbove_of_two_le hθ hn γ hsum
    exact ⟨M, hM, fun s _ ↦ hbd s⟩
  · have hsum1 : ∑ i : ι, n i = 1 := by
      let i₀ := Classical.arbitrary ι
      have hge : 1 ≤ ∑ i : ι, n i := le_trans (hn i₀)
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀))
      omega
    rcases chiSquaredLinCombPDFReal_le_rpow_exp hθ hn γ with ⟨C, α, hC, hα, hbd⟩
    refine ⟨C * a ^ (-(1 / 2 : ℝ)), mul_pos hC (Real.rpow_pos_of_pos ha _), fun s hs ↦ ?_⟩
    have hs0 : 0 < s := ha.trans_le hs
    have hexp : Real.exp (-α * s) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα.le) hs0.le)
    have hrpow : s ^ ((∑ i : ι, (n i : ℝ)) / 2 - 1) ≤ a ^ (-(1 / 2 : ℝ)) := by
      rw [show (∑ i : ι, (n i : ℝ)) / 2 - 1 = -(1 / 2 : ℝ) from by
        have : (∑ i : ι, (n i : ℝ)) = 1 := by exact_mod_cast hsum1
        linarith]
      exact Real.rpow_le_rpow_of_nonpos ha hs (by norm_num)
    calc chiSquaredLinCombPDFReal θ n γ s
        ≤ C * s ^ ((∑ i : ι, (n i : ℝ)) / 2 - 1) * Real.exp (-α * s) := hbd s hs0
      _ ≤ C * a ^ (-(1 / 2 : ℝ)) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hrpow hC.le) hexp
            (Real.exp_pos _).le (by positivity)
      _ = C * a ^ (-(1 / 2 : ℝ)) := mul_one _

/-- Integrability of the convolution integrand `y ↦ f₁ (z + y) * f₂ y` on `Ioi 0` when `0 < z`. -/
private lemma integrableOn_conv_of_pos {ι κ : Type*} [Fintype ι] [Nonempty ι]
    [Fintype κ] [Nonempty κ] {θ₁ : ι → ℝ} (hθ₁ : ∀ i, 0 < θ₁ i) {n₁ : ι → ℕ}
    (hn₁ : ∀ i, 0 < n₁ i) (γ₁ : ι → ℝ) {θ₂ : κ → ℝ} (hθ₂ : ∀ j, 0 < θ₂ j) {n₂ : κ → ℕ}
    (hn₂ : ∀ j, 0 < n₂ j) (γ₂ : κ → ℝ) {z : ℝ} (hz : 0 < z) :
    IntegrableOn (fun y : ℝ ↦
      chiSquaredLinCombPDFReal θ₁ n₁ γ₁ (z + y) * chiSquaredLinCombPDFReal θ₂ n₂ γ₂ y)
      (Ioi 0) := by
  obtain ⟨M₁, hM₁_pos, hM₁⟩ := chiSquaredLinCombPDFReal_bddAbove_Ici hθ₁ hn₁ γ₁ hz
  have : IsProbabilityMeasure (chiSquaredLinCombMeasure θ₂ (fun j ↦ (n₂ j : ℝ))
      (fun j ↦ ⟨γ₂ j ^ 2 / (2 * θ₂ j), div_nonneg (sq_nonneg _) (mul_pos two_pos (hθ₂ j)).le⟩)) :=
    isProbabilityMeasure_chiSquaredLinCombMeasure θ₂ (fun j ↦ Nat.cast_nonneg _) _
  have hint₂ : Integrable (chiSquaredLinCombPDFReal θ₂ n₂ γ₂) :=
    TauCeti.Probability.integrable_of_eq_withDensity
      (chiSquaredLinCombMeasure_eq_withDensity hθ₂ hn₂ γ₂)
      (measurable_chiSquaredLinCombPDFReal θ₂ n₂ γ₂).aemeasurable
      (Filter.Eventually.of_forall (chiSquaredLinCombPDFReal_nonneg _ _ _))
  refine (hint₂.const_mul M₁).integrableOn.mono'
    (((measurable_conv_integrand θ₁ n₁ γ₁ θ₂ n₂ γ₂).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable.restrict) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have hy0 : 0 < y := mem_Ioi.mp hy
  rw [Real.norm_of_nonneg (mul_nonneg (chiSquaredLinCombPDFReal_nonneg _ _ _ _)
    (chiSquaredLinCombPDFReal_nonneg _ _ _ _))]
  exact mul_le_mul_of_nonneg_right (hM₁ (z + y) (by linarith))
    (chiSquaredLinCombPDFReal_nonneg _ _ _ _)

/-- Uniformly dominated integrability on `Ioi 0` at `z ≥ 0` when `2 < (∑ i, n₁ i) + ∑ j, n₂ j`. -/
theorem integrableOn_conv_dom_nonneg {ι κ : Type*} [Fintype ι] [Nonempty ι]
    [Fintype κ] [Nonempty κ] {θ₁ : ι → ℝ} (hθ₁ : ∀ i, 0 < θ₁ i) {n₁ : ι → ℕ}
    (hn₁ : ∀ i, 0 < n₁ i) (γ₁ : ι → ℝ) {θ₂ : κ → ℝ} (hθ₂ : ∀ j, 0 < θ₂ j) {n₂ : κ → ℕ}
    (hn₂ : ∀ j, 0 < n₂ j) (γ₂ : κ → ℝ) (hdeg : 2 < (∑ i : ι, n₁ i) + ∑ j : κ, n₂ j) :
    ∃ B : ℝ → ℝ, IntegrableOn B (Ioi 0) ∧
      ∀ z : ℝ, 0 ≤ z → ∀ y ∈ Ioi (0 : ℝ),
        ‖chiSquaredLinCombPDFReal θ₁ n₁ γ₁ (z + y) * chiSquaredLinCombPDFReal θ₂ n₂ γ₂ y‖ ≤
          B y := by
  have : IsProbabilityMeasure (chiSquaredLinCombMeasure θ₂ (fun j ↦ (n₂ j : ℝ))
      (fun j ↦ ⟨γ₂ j ^ 2 / (2 * θ₂ j), div_nonneg (sq_nonneg _) (mul_pos two_pos (hθ₂ j)).le⟩)) :=
    isProbabilityMeasure_chiSquaredLinCombMeasure θ₂ (fun j ↦ Nat.cast_nonneg _) _
  have hint₂ : Integrable (chiSquaredLinCombPDFReal θ₂ n₂ γ₂) :=
    TauCeti.Probability.integrable_of_eq_withDensity
      (chiSquaredLinCombMeasure_eq_withDensity hθ₂ hn₂ γ₂)
      (measurable_chiSquaredLinCombPDFReal θ₂ n₂ γ₂).aemeasurable
      (Filter.Eventually.of_forall (chiSquaredLinCombPDFReal_nonneg _ _ _))
  by_cases hsum₁ : 2 ≤ ∑ i : ι, n₁ i
  · obtain ⟨M₁, hM₁_pos, hM₁⟩ := chiSquaredLinCombPDFReal_bddAbove_of_two_le hθ₁ hn₁ γ₁ hsum₁
    refine ⟨fun y ↦ M₁ * chiSquaredLinCombPDFReal θ₂ n₂ γ₂ y,
      (hint₂.const_mul M₁).integrableOn, fun z _ y _ ↦ ?_⟩
    rw [Real.norm_of_nonneg (mul_nonneg (chiSquaredLinCombPDFReal_nonneg _ _ _ _)
      (chiSquaredLinCombPDFReal_nonneg _ _ _ _))]
    exact mul_le_mul_of_nonneg_right (hM₁ (z + y)) (chiSquaredLinCombPDFReal_nonneg _ _ _ _)
  · have hsum₁_eq : ∑ i : ι, n₁ i = 1 := by
      let i₀ := Classical.arbitrary ι
      have hge : 1 ≤ ∑ i : ι, n₁ i := le_trans (hn₁ i₀)
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀))
      omega
    have hsum₂ : 2 ≤ ∑ j : κ, n₂ j := by omega
    obtain ⟨C₁, α₁, hC₁, hα₁, hbd₁⟩ := chiSquaredLinCombPDFReal_le_rpow_exp hθ₁ hn₁ γ₁
    obtain ⟨M₂, hM₂_pos, hM₂⟩ := chiSquaredLinCombPDFReal_bddAbove_of_two_le hθ₂ hn₂ γ₂ hsum₂
    let B : ℝ → ℝ := fun y ↦
      (Ioc (0 : ℝ) 1).indicator (fun t ↦ C₁ * M₂ * t ^ (-(1 / 2 : ℝ))) y +
        (Ioi (1 : ℝ)).indicator (fun t ↦ C₁ * chiSquaredLinCombPDFReal θ₂ n₂ γ₂ t) y
    have hB_int : IntegrableOn B (Ioi 0) := by
      have hi1 : IntegrableOn (fun t : ℝ ↦ C₁ * M₂ * t ^ (-(1 / 2 : ℝ))) (Ioc 0 1) :=
        ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
          (by norm_num : (-1 : ℝ) < -(1 / 2))).1).const_mul _
      have hi2 : IntegrableOn (fun t : ℝ ↦ C₁ * chiSquaredLinCombPDFReal θ₂ n₂ γ₂ t) (Ioi 1) :=
        (hint₂.const_mul C₁).integrableOn
      exact (hi1.integrable_indicator measurableSet_Ioc).integrableOn.add
        (hi2.integrable_indicator measurableSet_Ioi).integrableOn
    refine ⟨B, hB_int, fun z hz y hy ↦ ?_⟩
    have hy0 : 0 < y := mem_Ioi.mp hy
    have hzy : 0 < z + y := by linarith
    have hexp1 : Real.exp (-α₁ * (z + y)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα₁.le) hzy.le)
    have hrpow1 : (z + y) ^ ((∑ i : ι, (n₁ i : ℝ)) / 2 - 1) ≤ y ^ (-(1 / 2 : ℝ)) := by
      rw [show (∑ i : ι, (n₁ i : ℝ)) / 2 - 1 = -(1 / 2 : ℝ) from by
        have : (∑ i : ι, (n₁ i : ℝ)) = 1 := by exact_mod_cast hsum₁_eq
        linarith]
      exact Real.rpow_le_rpow_of_nonpos hy0 (by linarith) (by norm_num)
    have hf₁_le : chiSquaredLinCombPDFReal θ₁ n₁ γ₁ (z + y) ≤ C₁ * y ^ (-(1 / 2 : ℝ)) :=
      (hbd₁ (z + y) hzy).trans (by
        calc C₁ * (z + y) ^ ((∑ i : ι, (n₁ i : ℝ)) / 2 - 1) * Real.exp (-α₁ * (z + y))
            ≤ C₁ * y ^ (-(1 / 2 : ℝ)) * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hrpow1 hC₁.le) hexp1
                (Real.exp_pos _).le (by positivity)
          _ = C₁ * y ^ (-(1 / 2 : ℝ)) := mul_one _)
    rw [Real.norm_of_nonneg (mul_nonneg (chiSquaredLinCombPDFReal_nonneg _ _ _ _)
      (chiSquaredLinCombPDFReal_nonneg _ _ _ _))]
    rcases le_or_gt y 1 with hy1 | hy1
    · have hm1 : y ∈ Ioc (0 : ℝ) 1 := ⟨hy0, hy1⟩
      have hm2 : y ∉ Ioi (1 : ℝ) := not_lt.mpr hy1
      have hterm := mul_le_mul hf₁_le (hM₂ y) (chiSquaredLinCombPDFReal_nonneg θ₂ n₂ γ₂ y)
        (by positivity)
      simpa [B, hm1, hm2, mul_assoc, mul_comm M₂, mul_left_comm] using hterm
    · have hm1 : y ∉ Ioc (0 : ℝ) 1 := fun h ↦ absurd h.2 (not_le.mpr hy1)
      have hm2 : y ∈ Ioi (1 : ℝ) := hy1
      have hpow_le : y ^ (-(1 / 2 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hy1.le (by norm_num)
      have hf₁_le' : chiSquaredLinCombPDFReal θ₁ n₁ γ₁ (z + y) ≤ C₁ :=
        hf₁_le.trans (by simpa using mul_le_mul_of_nonneg_left hpow_le hC₁.le)
      have hterm := mul_le_mul_of_nonneg_right hf₁_le' (chiSquaredLinCombPDFReal_nonneg θ₂ n₂ γ₂ y)
      simpa [B, hm1, hm2] using hterm

private lemma chiSquaredDiffPDFReal_pos_of_integrable {ι κ : Type*} [Fintype ι] [Nonempty ι]
    [Fintype κ] [Nonempty κ] {θ₁ : ι → ℝ} (hθ₁ : ∀ i, 0 < θ₁ i) {n₁ : ι → ℕ}
    (hn₁ : ∀ i, 0 < n₁ i) (γ₁ : ι → ℝ) {θ₂ : κ → ℝ} (hθ₂ : ∀ j, 0 < θ₂ j) {n₂ : κ → ℕ}
    (hn₂ : ∀ j, 0 < n₂ j) (γ₂ : κ → ℝ) {z : ℝ} (hz : 0 ≤ z)
    (hint : IntegrableOn (fun y : ℝ ↦
      chiSquaredLinCombPDFReal θ₁ n₁ γ₁ (z + y) * chiSquaredLinCombPDFReal θ₂ n₂ γ₂ y)
      (Ioi 0)) :
    0 < chiSquaredDiffPDFReal θ₁ n₁ γ₁ θ₂ n₂ γ₂ z := by
  let g : ℝ → ℝ := fun y ↦
    chiSquaredLinCombPDFReal θ₁ n₁ γ₁ (z + y) * chiSquaredLinCombPDFReal θ₂ n₂ γ₂ y
  have hsub : Icc (1 : ℝ) 2 ⊆ Ioi 0 := fun y hy ↦ mem_Ioi.mpr (by linarith [(mem_Icc.mp hy).1])
  have hf₁ : ContinuousOn (fun y : ℝ ↦ chiSquaredLinCombPDFReal θ₁ n₁ γ₁ (z + y)) (Icc 1 2) :=
    (continuousOn_chiSquaredLinCombPDFReal_Ioi θ₁ n₁ γ₁).comp
      (continuous_const.add continuous_id).continuousOn
      fun y hy ↦ mem_Ioi.mpr (by linarith [(mem_Icc.mp hy).1])
  have hf₂ : ContinuousOn (chiSquaredLinCombPDFReal θ₂ n₂ γ₂) (Icc 1 2) :=
    (continuousOn_chiSquaredLinCombPDFReal_Ioi θ₂ n₂ γ₂).mono hsub
  have hg_cont : ContinuousOn g (Icc 1 2) := hf₁.mul hf₂
  have hg_pos : ∀ y ∈ Icc (1 : ℝ) 2, 0 < g y := fun y hy ↦ mul_pos
    (chiSquaredLinCombPDFReal_pos hθ₁ hn₁ γ₁ (by linarith [(mem_Icc.mp hy).1]))
    (chiSquaredLinCombPDFReal_pos hθ₂ hn₂ γ₂ (by linarith [(mem_Icc.mp hy).1]))
  rcases isCompact_Icc.exists_isMinOn ⟨1, left_mem_Icc.mpr (by norm_num)⟩ hg_cont with
    ⟨y₀, hy₀, hle⟩
  have hIcc_pos : 0 < ∫ y in Icc (1 : ℝ) 2, g y := by
    have hconst : ∫ _ in Icc (1 : ℝ) 2, g y₀ ≤ ∫ y in Icc (1 : ℝ) 2, g y :=
      setIntegral_mono_on (integrableOn_const (by simp)) hg_cont.integrableOn_Icc
        measurableSet_Icc hle
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by norm_num)] at hconst
    linarith [hg_pos y₀ hy₀]
  rw [chiSquaredDiffPDFReal_def, max_eq_left (neg_nonpos.mpr hz)]
  exact hIcc_pos.trans_le (setIntegral_mono_set hint
    (ae_restrict_of_forall_mem measurableSet_Ioi fun y _ ↦
      mul_nonneg (chiSquaredLinCombPDFReal_nonneg _ _ _ _)
        (chiSquaredLinCombPDFReal_nonneg _ _ _ _))
    hsub.eventuallySubset)

/-- Strict positivity of `chiSquaredDiffPDFReal` for all `z ≠ 0`. -/
theorem chiSquaredDiffPDFReal_pos_of_ne_zero {ι κ : Type*} [Fintype ι] [Nonempty ι]
    [Fintype κ] [Nonempty κ] {θ₁ : ι → ℝ} (hθ₁ : ∀ i, 0 < θ₁ i) {n₁ : ι → ℕ}
    (hn₁ : ∀ i, 0 < n₁ i) (γ₁ : ι → ℝ) {θ₂ : κ → ℝ} (hθ₂ : ∀ j, 0 < θ₂ j) {n₂ : κ → ℕ}
    (hn₂ : ∀ j, 0 < n₂ j) (γ₂ : κ → ℝ) {z : ℝ} (hz : z ≠ 0) :
    0 < chiSquaredDiffPDFReal θ₁ n₁ γ₁ θ₂ n₂ γ₂ z := by
  rcases lt_or_gt_of_ne hz with h | h
  · rw [chiSquaredDiffPDFReal_neg]
    exact chiSquaredDiffPDFReal_pos_of_integrable hθ₂ hn₂ γ₂ hθ₁ hn₁ γ₁
      (neg_pos.mpr h).le (integrableOn_conv_of_pos hθ₂ hn₂ γ₂ hθ₁ hn₁ γ₁ (neg_pos.mpr h))
  · exact chiSquaredDiffPDFReal_pos_of_integrable hθ₁ hn₁ γ₁ hθ₂ hn₂ γ₂ h.le
      (integrableOn_conv_of_pos hθ₁ hn₁ γ₁ hθ₂ hn₂ γ₂ h)

/-- Strict positivity of `chiSquaredDiffPDFReal` at `z = 0` when `2 < ∑ n₁ + ∑ n₂`. -/
theorem chiSquaredDiffPDFReal_pos_zero {ι κ : Type*} [Fintype ι] [Nonempty ι]
    [Fintype κ] [Nonempty κ] {θ₁ : ι → ℝ} (hθ₁ : ∀ i, 0 < θ₁ i) {n₁ : ι → ℕ}
    (hn₁ : ∀ i, 0 < n₁ i) (γ₁ : ι → ℝ) {θ₂ : κ → ℝ} (hθ₂ : ∀ j, 0 < θ₂ j) {n₂ : κ → ℕ}
    (hn₂ : ∀ j, 0 < n₂ j) (γ₂ : κ → ℝ) (hdeg : 2 < (∑ i : ι, n₁ i) + ∑ j : κ, n₂ j) :
    0 < chiSquaredDiffPDFReal θ₁ n₁ γ₁ θ₂ n₂ γ₂ 0 := by
  obtain ⟨B, hB_int, hB_bd⟩ := integrableOn_conv_dom_nonneg hθ₁ hn₁ γ₁ hθ₂ hn₂ γ₂ hdeg
  exact chiSquaredDiffPDFReal_pos_of_integrable hθ₁ hn₁ γ₁ hθ₂ hn₂ γ₂ le_rfl
    (hB_int.mono' (((measurable_conv_integrand θ₁ n₁ γ₁ θ₂ n₂ γ₂).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable.restrict)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy ↦ hB_bd 0 le_rfl y hy))

end ConvolutionAndBounds

end Papers.arxiv_2305_07434
