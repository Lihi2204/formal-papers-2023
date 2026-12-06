module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sébastien Ott, "A note on the
   renormalization group approach to the Central Limit Theorem", arXiv:2303.13905,
   https://arxiv.org/abs/2303.13905. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2303_13905.FourierMetric
public import TauCeti.MeasureTheory.Group.Convolution.Power

import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import TauCeti.Probability.Independence.ConvolutionPower

/-!
# Renormalization Group Approach to the Central Limit Theorem

Formalization of the renormalization group transformation, moment stability, Gaussian fixed point,
contraction in `d_3`, and Central Limit Theorem from Sections 1.2–1.3 of Sébastien Ott,
*"A note on the renormalization group approach to the Central Limit Theorem"* (`arXiv:2303.13905`).

## Main declarations

* `Papers.arxiv_2303_13905.scaleMeasure`, `Papers.arxiv_2303_13905.scaleProb`: measure rescaling
  `[ν]_λ` given by pushforward under `x ↦ λ * x`.
* `Papers.arxiv_2303_13905.renormMeasure`, `Papers.arxiv_2303_13905.renormProb`: the
  renormalization group transformation `T ν = [ν ∗ ν]_{2^{-1/2}}` and its continuity.
* `Papers.arxiv_2303_13905.renormQTwo`, `Papers.arxiv_2303_13905.renormQThree`: stability of
  `QSpace 2` and `QSpace 3` under `T`, together with moment identities and the third-moment bound.
* `Papers.arxiv_2303_13905.renormMeasure_stdGaussian`,
  `Papers.arxiv_2303_13905.renormQThree_stdGaussian`: fixed-point property `T γ = γ`.
* `Papers.arxiv_2303_13905.renormMeasure_iterate_eq`,
  `Papers.arxiv_2303_13905.iIndepFun.hasLaw_dyadic_sum_renorm`: identification of `T^n ν` with the
  law of `2^{-n/2} ∑_{k < 2^n} X_k`.
* `Papers.arxiv_2303_13905.fourierDist_three_renorm_le`,
  `Papers.arxiv_2303_13905.fourierDist_three_iterate_stdGaussian_le`: contraction of `T` on
  `(QSpace 3, d_3)` with constant `2^{-1/2}`.
* `Papers.arxiv_2303_13905.fourierDist_three_conv_le`,
  `Papers.arxiv_2303_13905.fourierDist_three_normalized_sum_le`,
  `Papers.arxiv_2303_13905.tendsto_renormQThree_iterate`,
  `Papers.arxiv_2303_13905.tendsto_normalized_convolutionPower`,
  `Papers.arxiv_2303_13905.iIndepFun.tendstoInDistribution_normalized_sum_of_qSpaceThree`: ideal
  metric properties of `d_3` and the Central Limit Theorem for both dyadic iterates and general
  normalized sums.

## Source correspondence

* Section 1.2:
  `scaleMeasure`, `renormMeasure`, `renormQThree`, `renormMeasure_integral_id`,
  `renormMeasure_integral_sq`, `renormMeasure_integral_abs_pow_three_le`,
  `renormMeasure_stdGaussian`, `renormMeasure_iterate_eq`, `iIndepFun.hasLaw_dyadic_sum_renorm`.
* Section 1.3:
  `fourierDist_three_renorm_le`, `fourierDist_three_iterate_stdGaussian_le`,
  `fourierDist_three_conv_le`, `fourierDist_scaleMeasure_le`, `stdGaussian_convolutionPower_scale`,
  `fourierDist_three_normalized_sum_le`, `tendsto_renormQThree_iterate`,
  `tendsto_normalized_convolutionPower`,
  `iIndepFun.tendstoInDistribution_normalized_sum_of_qSpaceThree`.

## Formalization Notes

None in this module (in equation (9) of the source, the second argument of `d_3([ν]_λ, [ν]_λ)` is
a typographical slip for `[μ]_λ`; the intended inequality is formalized below).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2303_13905

/-! ### 1. Scaling and Renormalization Operators -/

/-- Rescaling of a measure on `ℝ` by `lam`: `[μ]_lam` is the pushforward of `μ` under
`x ↦ lam * x`. -/
noncomputable def scaleMeasure (lam : ℝ) (μ : Measure ℝ) : Measure ℝ :=
  μ.map (fun x : ℝ ↦ lam * x)

/-- Unfolding equation for `scaleMeasure`. -/
theorem scaleMeasure_def (lam : ℝ) (μ : Measure ℝ) :
    scaleMeasure lam μ = μ.map (fun x : ℝ ↦ lam * x) := by
  rw [scaleMeasure]

/-- Rescaling preserves probability measures. -/
instance isProbabilityMeasure_scaleMeasure (lam : ℝ) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] : IsProbabilityMeasure (scaleMeasure lam μ) :=
  ⟨by rw [scaleMeasure_def, Measure.map_apply (measurable_const_mul lam) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

/-- Rescaling preserves finite measures. -/
instance isFiniteMeasure_scaleMeasure (lam : ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    IsFiniteMeasure (scaleMeasure lam μ) :=
  Measure.isFiniteMeasure_map μ (fun x : ℝ ↦ lam * x)

/-- Rescaling preserves s-finite measures. -/
instance sfinite_scaleMeasure (lam : ℝ) (μ : Measure ℝ) [SFinite μ] :
    SFinite (scaleMeasure lam μ) := by rw [scaleMeasure_def]; infer_instance

/-- The characteristic function of a rescaled measure satisfies
`charFun (scaleMeasure lam μ) ξ = charFun μ (lam * ξ)`. -/
@[simp]
theorem charFun_scaleMeasure (lam : ℝ) (μ : Measure ℝ) (ξ : ℝ) :
    charFun (scaleMeasure lam μ) ξ = charFun μ (lam * ξ) :=
  charFun_map_mul lam ξ

/-- Rescaling by `1` leaves a measure unchanged. -/
@[simp]
theorem scaleMeasure_one (μ : Measure ℝ) : scaleMeasure 1 μ = μ := by
  simp [scaleMeasure_def]

/-- Repeated rescaling multiplies the scaling factors. -/
theorem scaleMeasure_mul (a b : ℝ) (μ : Measure ℝ) :
    scaleMeasure a (scaleMeasure b μ) = scaleMeasure (a * b) μ := by
  rw [scaleMeasure_def, scaleMeasure_def, Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  ext x
  simp [mul_assoc]

/-- Rescaling a probability measure by `0` produces the Dirac mass at `0`. -/
@[simp]
theorem scaleMeasure_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    scaleMeasure 0 μ = Measure.dirac 0 := by
  simp [scaleMeasure_def]

/-- Rescaling distributes over convolution of measures. -/
theorem scaleMeasure_conv (lam : ℝ) (μ ν : Measure ℝ) [SFinite ν] :
    scaleMeasure lam (μ ∗ ν) = scaleMeasure lam μ ∗ scaleMeasure lam ν := by
  simpa [scaleMeasure_def] using Measure.map_conv_addMonoidHom (μ := μ) (ν := ν)
    (AddMonoidHom.mulLeft lam) (measurable_const_mul lam)

/-- Rescaling commutes with convolution powers. -/
theorem scaleMeasure_convolutionPower (lam : ℝ) (μ : Measure ℝ) [SFinite μ] (n : ℕ) :
    scaleMeasure lam (μ.convolutionPower n) = (scaleMeasure lam μ).convolutionPower n := by
  simpa [scaleMeasure_def] using
    Measure.map_convolutionPower μ (AddMonoidHom.mulLeft lam) (measurable_const_mul lam) n

/-- Scaling a random variable scales its law by the same factor. -/
theorem hasLaw_scaleMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    {μ : Measure ℝ} (hX : HasLaw X μ P) (lam : ℝ) :
    HasLaw (fun ω ↦ lam * X ω) (scaleMeasure lam μ) P :=
  HasLaw.fun_comp ⟨(measurable_const_mul lam).aemeasurable, rfl⟩ hX

/-- Rescaling on `ProbabilityMeasure ℝ`. -/
noncomputable def scaleProb (lam : ℝ) (ν : ProbabilityMeasure ℝ) : ProbabilityMeasure ℝ :=
  ⟨scaleMeasure lam (ν : Measure ℝ), inferInstance⟩

/-- Underlying measure of `scaleProb lam ν`. -/
@[simp]
theorem toMeasure_scaleProb (lam : ℝ) (ν : ProbabilityMeasure ℝ) :
    (scaleProb lam ν : Measure ℝ) = scaleMeasure lam (ν : Measure ℝ) := by
  rw [scaleProb]; rfl

/-- Unfolding equation for `scaleProb`. -/
theorem scaleProb_def (lam : ℝ) (ν : ProbabilityMeasure ℝ) :
    scaleProb lam ν = ν.map (fun x : ℝ ↦ lam * x) := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [toMeasure_scaleProb, scaleMeasure_def]; rfl

/-- Rescaling by a fixed factor is continuous for weak convergence. -/
theorem continuous_scaleProb (lam : ℝ) : Continuous (scaleProb lam) :=
  ProbabilityMeasure.continuous_map (continuous_const.mul continuous_id)

/-- The renormalization transformation on measures on `ℝ`:
`T μ = [μ ∗ μ]_{2^{-1/2}}`. -/
noncomputable def renormMeasure (μ : Measure ℝ) : Measure ℝ :=
  scaleMeasure (Real.sqrt 2)⁻¹ (μ ∗ μ)

/-- Unfolding equation for `renormMeasure`. -/
theorem renormMeasure_def (μ : Measure ℝ) :
    renormMeasure μ = scaleMeasure (Real.sqrt 2)⁻¹ (μ ∗ μ) := by
  rw [renormMeasure]

/-- Equivalent expression of `renormMeasure` using `(2 : ℝ) ^ (-(1 / 2 : ℝ))`. -/
theorem renormMeasure_eq_scale_conv (μ : Measure ℝ) :
    renormMeasure μ = scaleMeasure ((2 : ℝ) ^ (-(1 / 2 : ℝ))) (μ ∗ μ) := by
  rw [renormMeasure_def, Real.rpow_neg zero_le_two, ← Real.sqrt_eq_rpow]

/-- Expression of `renormMeasure μ` as the pushforward of `μ.prod μ` under
`(x, y) ↦ (x + y) / √2`. -/
theorem renormMeasure_eq_map_prod (μ : Measure ℝ) :
    renormMeasure μ = (μ.prod μ).map (fun p : ℝ × ℝ ↦ (p.1 + p.2) / Real.sqrt 2) := by
  rw [renormMeasure_def, scaleMeasure_def, Measure.conv,
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  ext p
  simp [div_eq_inv_mul]

/-- Renormalization preserves probability measures. -/
instance isProbabilityMeasure_renormMeasure (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (renormMeasure μ) := by rw [renormMeasure_def]; infer_instance

/-- Renormalization preserves finite measures. -/
instance isFiniteMeasure_renormMeasure (μ : Measure ℝ) [IsFiniteMeasure μ] :
    IsFiniteMeasure (renormMeasure μ) := by rw [renormMeasure_def]; infer_instance

/-- Renormalization preserves s-finite measures. -/
instance sfinite_renormMeasure (μ : Measure ℝ) [SFinite μ] :
    SFinite (renormMeasure μ) := by rw [renormMeasure_def]; infer_instance

/-- The characteristic function under renormalization satisfies
`charFun (renormMeasure μ) ξ = charFun μ ((Real.sqrt 2)⁻¹ * ξ) ^ 2`. -/
@[simp]
theorem charFun_renormMeasure (μ : Measure ℝ) [IsFiniteMeasure μ] (ξ : ℝ) :
    charFun (renormMeasure μ) ξ = charFun μ ((Real.sqrt 2)⁻¹ * ξ) ^ 2 := by
  rw [renormMeasure_def, charFun_scaleMeasure, charFun_conv, sq]

/-- Integrability of a function with respect to `renormMeasure μ` expressed on the product
measure `μ.prod μ`. -/
theorem integrable_renormMeasure_iff {F : Type*} [NormedAddCommGroup F] {μ : Measure ℝ}
    {f : ℝ → F} (hf : AEStronglyMeasurable f (renormMeasure μ)) :
    Integrable f (renormMeasure μ) ↔
      Integrable (fun p : ℝ × ℝ ↦ f ((p.1 + p.2) / Real.sqrt 2)) (μ.prod μ) := by
  rw [renormMeasure_eq_map_prod] at hf ⊢
  exact integrable_map_measure hf (by fun_prop)

/-- Integration against `renormMeasure μ` expressed as an integral over `μ.prod μ`. -/
theorem integral_renormMeasure {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure ℝ} {f : ℝ → F} (hf : AEStronglyMeasurable f (renormMeasure μ)) :
    ∫ x : ℝ, f x ∂(renormMeasure μ) =
      ∫ p : ℝ × ℝ, f ((p.1 + p.2) / Real.sqrt 2) ∂(μ.prod μ) := by
  rw [renormMeasure_eq_map_prod] at hf ⊢
  exact integral_map (by fun_prop) hf

/-- The renormalization transformation on `ProbabilityMeasure ℝ`. -/
noncomputable def renormProb (ν : ProbabilityMeasure ℝ) : ProbabilityMeasure ℝ :=
  ⟨renormMeasure (ν : Measure ℝ), inferInstance⟩

/-- Underlying measure of `renormProb ν`. -/
@[simp]
theorem toMeasure_renormProb (ν : ProbabilityMeasure ℝ) :
    (renormProb ν : Measure ℝ) = renormMeasure (ν : Measure ℝ) := by
  rw [renormProb]; rfl

/-- Unfolding equation for `renormProb`. -/
theorem renormProb_def (ν : ProbabilityMeasure ℝ) :
    renormProb ν = ⟨renormMeasure (ν : Measure ℝ), inferInstance⟩ := by
  rw [renormProb]

/-- The renormalization operator `renormProb` is continuous for weak convergence. -/
theorem renormProb_continuous : Continuous renormProb := by
  rw [continuous_iff_seqContinuous]
  intro νs ν hν
  rw [ProbabilityMeasure.tendsto_iff_tendsto_charFun] at hν ⊢
  intro ξ
  simpa [charFun_renormMeasure] using (hν ((Real.sqrt 2)⁻¹ * ξ)).pow 2

/-! ### 2. Moment Preservation and Operators on `QSpace 2` and `QSpace 3` -/

private lemma integral_prod_fst_prob {μ : Measure ℝ} [IsProbabilityMeasure μ] (f : ℝ → ℝ) :
    ∫ p : ℝ × ℝ, f p.1 ∂(μ.prod μ) = ∫ x : ℝ, f x ∂μ := by
  simpa using integral_fun_fst (μ := μ) (ν := μ) f

private lemma integral_prod_snd_prob {μ : Measure ℝ} [IsProbabilityMeasure μ] (f : ℝ → ℝ) :
    ∫ p : ℝ × ℝ, f p.2 ∂(μ.prod μ) = ∫ y : ℝ, f y ∂μ := by
  simpa using integral_fun_snd (μ := μ) (ν := μ) f

/-- Renormalization preserves integrability of the first moment. -/
theorem renormMeasure_integrable_id {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable (fun x : ℝ ↦ x) μ) :
    Integrable (fun x : ℝ ↦ x) (renormMeasure μ) := by
  rw [integrable_renormMeasure_iff (by fun_prop)]
  exact ((hμ.comp_fst μ).add (hμ.comp_snd μ)).div_const (Real.sqrt 2)

/-- First moment under renormalization: `∫ x d(T μ) = √2 * ∫ x dμ`. -/
theorem renormMeasure_integral_id {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable (fun x : ℝ ↦ x) μ) :
    ∫ x : ℝ, x ∂(renormMeasure μ) = Real.sqrt 2 * ∫ x : ℝ, x ∂μ := by
  rw [integral_renormMeasure (by fun_prop)]
  have h1 : Integrable (fun p : ℝ × ℝ ↦ p.1) (μ.prod μ) := hμ.comp_fst μ
  have h2 : Integrable (fun p : ℝ × ℝ ↦ p.2) (μ.prod μ) := hμ.comp_snd μ
  rw [integral_div, integral_add h1 h2, integral_prod_fst_prob (fun x : ℝ ↦ x),
    integral_prod_snd_prob (fun x : ℝ ↦ x)]
  have hsq : Real.sqrt 2 ≠ 0 := by positivity
  field_simp [hsq]
  rw [← two_mul, Real.sq_sqrt zero_le_two]
  ring

private lemma integrable_id_of_integrable_sq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ2 : Integrable (fun x : ℝ ↦ x ^ 2) μ) :
    Integrable (fun x : ℝ ↦ x) μ := by
  refine ((integrable_const (1 : ℝ)).add hμ2).mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs]
  nlinarith [abs_nonneg x, sq_abs x]

/-- Renormalization preserves integrability of the second moment. -/
theorem renormMeasure_integrable_sq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ2 : Integrable (fun x : ℝ ↦ x ^ 2) μ) :
    Integrable (fun x : ℝ ↦ x ^ 2) (renormMeasure μ) := by
  rw [integrable_renormMeasure_iff (by fun_prop)]
  have hμ1 := integrable_id_of_integrable_sq hμ2
  have hpow : (fun p : ℝ × ℝ ↦ ((p.1 + p.2) / Real.sqrt 2) ^ 2) =
      fun p : ℝ × ℝ ↦ (p.1 ^ 2 + 2 * (p.1 * p.2) + p.2 ^ 2) / 2 := by
    ext p
    rw [div_pow, Real.sq_sqrt zero_le_two]
    ring
  rw [hpow]
  exact (((hμ2.comp_fst μ).add ((hμ1.mul_prod hμ1).const_mul 2)).add (hμ2.comp_snd μ)).div_const 2

/-- Second moment under renormalization:
`∫ x^2 d(T μ) = ∫ x^2 dμ + (∫ x dμ)^2`. -/
theorem renormMeasure_integral_sq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ2 : Integrable (fun x : ℝ ↦ x ^ 2) μ) :
    ∫ x : ℝ, x ^ 2 ∂(renormMeasure μ) =
      ∫ x : ℝ, x ^ 2 ∂μ + (∫ x : ℝ, x ∂μ) ^ 2 := by
  rw [integral_renormMeasure (by fun_prop)]
  have hμ1 := integrable_id_of_integrable_sq hμ2
  have h1sq : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 2) (μ.prod μ) := hμ2.comp_fst μ
  have h2sq : Integrable (fun p : ℝ × ℝ ↦ p.2 ^ 2) (μ.prod μ) := hμ2.comp_snd μ
  have h12 : Integrable (fun p : ℝ × ℝ ↦ p.1 * p.2) (μ.prod μ) := hμ1.mul_prod hμ1
  have h1_12 : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 2 + 2 * (p.1 * p.2)) (μ.prod μ) :=
    h1sq.add (h12.const_mul 2)
  have hpow : (fun p : ℝ × ℝ ↦ ((p.1 + p.2) / Real.sqrt 2) ^ 2) =
      fun p : ℝ × ℝ ↦ (p.1 ^ 2 + 2 * (p.1 * p.2) + p.2 ^ 2) / 2 := by
    ext p
    rw [div_pow, Real.sq_sqrt zero_le_two]
    ring
  rw [hpow, integral_div, integral_add h1_12 h2sq, integral_add h1sq (h12.const_mul 2),
    integral_const_mul, integral_prod_fst_prob (fun x : ℝ ↦ x ^ 2),
    integral_prod_snd_prob (fun x : ℝ ↦ x ^ 2)]
  have hprod_id : ∫ p : ℝ × ℝ, p.1 * p.2 ∂(μ.prod μ) = (∫ x : ℝ, x ∂μ) * ∫ y : ℝ, y ∂μ :=
    integral_prod_mul (μ := μ) (ν := μ) id id
  rw [hprod_id]
  ring

/-- Centered probability measures with finite second moment have their second moment preserved
by renormalization. -/
theorem renormMeasure_integral_sq_of_integral_eq_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ2 : Integrable (fun x : ℝ ↦ x ^ 2) μ) (hmean : ∫ x : ℝ, x ∂μ = 0) :
    ∫ x : ℝ, x ^ 2 ∂(renormMeasure μ) = ∫ x : ℝ, x ^ 2 ∂μ := by
  rw [renormMeasure_integral_sq hμ2, hmean]
  ring

private lemma sqrt_two_pow_three : (Real.sqrt 2) ^ (3 : ℕ) = (2 : ℝ) ^ (3 / 2 : ℝ) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((2 : ℝ) ^ (1 / 2 : ℝ)) 3,
    ← Real.rpow_mul zero_le_two]
  norm_num

private lemma abs_add_div_sqrt_two_pow_three_le (x y : ℝ) :
    |(x + y) / Real.sqrt 2| ^ 3 ≤ (8 / (2 : ℝ) ^ (3 / 2 : ℝ)) * (|x| ^ 3 + |y| ^ 3) := by
  have hs : 0 < Real.sqrt 2 := by positivity
  rw [abs_div, abs_of_pos hs, div_pow, sqrt_two_pow_three]
  have h1 : |x + y| ^ 3 ≤ (|x| + |y|) ^ 3 :=
    pow_le_pow_left₀ (abs_nonneg _) (abs_add_le x y) 3
  have hnonneg1 : 0 ≤ (|x| + |y|) * (|x| - |y|) ^ 2 :=
    mul_nonneg (add_nonneg (abs_nonneg x) (abs_nonneg y)) (sq_nonneg _)
  have hnonneg2 : 0 ≤ |x| ^ 3 + |y| ^ 3 :=
    add_nonneg (pow_nonneg (abs_nonneg x) 3) (pow_nonneg (abs_nonneg y) 3)
  have h2 : (|x| + |y|) ^ 3 ≤ 8 * (|x| ^ 3 + |y| ^ 3) := by linarith
  calc |x + y| ^ 3 / (2 : ℝ) ^ (3 / 2 : ℝ)
      ≤ (8 * (|x| ^ 3 + |y| ^ 3)) / (2 : ℝ) ^ (3 / 2 : ℝ) := by gcongr; exact h1.trans h2
    _ = (8 / (2 : ℝ) ^ (3 / 2 : ℝ)) * (|x| ^ 3 + |y| ^ 3) := by ring

/-- Renormalization preserves integrability of the third absolute moment. -/
theorem renormMeasure_integrable_abs_pow_three {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ3 : Integrable (fun x : ℝ ↦ |x| ^ 3) μ) :
    Integrable (fun x : ℝ ↦ |x| ^ 3) (renormMeasure μ) := by
  rw [integrable_renormMeasure_iff (by fun_prop)]
  have hdom : Integrable (fun p : ℝ × ℝ ↦
      (8 / (2 : ℝ) ^ (3 / 2 : ℝ)) * (|p.1| ^ 3 + |p.2| ^ 3)) (μ.prod μ) :=
    ((hμ3.comp_fst μ).add (hμ3.comp_snd μ)).const_mul _
  refine hdom.mono' (by fun_prop) (ae_of_all _ fun p ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) 3)]
  exact abs_add_div_sqrt_two_pow_three_le p.1 p.2

/-- Explicit third absolute moment bound under renormalization:
`∫ |x|^3 d(T μ) ≤ (16 / 2^{3/2}) * ∫ |x|^3 dμ`. -/
theorem renormMeasure_integral_abs_pow_three_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ3 : Integrable (fun x : ℝ ↦ |x| ^ 3) μ) :
    ∫ x : ℝ, |x| ^ 3 ∂(renormMeasure μ) ≤
      (16 / (2 : ℝ) ^ (3 / 2 : ℝ)) * ∫ x : ℝ, |x| ^ 3 ∂μ := by
  rw [integral_renormMeasure (by fun_prop)]
  have h1 : Integrable (fun p : ℝ × ℝ ↦ |p.1| ^ 3) (μ.prod μ) := hμ3.comp_fst μ
  have h2 : Integrable (fun p : ℝ × ℝ ↦ |p.2| ^ 3) (μ.prod μ) := hμ3.comp_snd μ
  have hdom : Integrable (fun p : ℝ × ℝ ↦
      (8 / (2 : ℝ) ^ (3 / 2 : ℝ)) * (|p.1| ^ 3 + |p.2| ^ 3)) (μ.prod μ) :=
    (h1.add h2).const_mul _
  have hint : Integrable (fun p : ℝ × ℝ ↦ |(p.1 + p.2) / Real.sqrt 2| ^ 3) (μ.prod μ) :=
    (integrable_renormMeasure_iff (by fun_prop)).mp
      (renormMeasure_integrable_abs_pow_three hμ3)
  calc ∫ p : ℝ × ℝ, |(p.1 + p.2) / Real.sqrt 2| ^ 3 ∂(μ.prod μ)
      ≤ ∫ p : ℝ × ℝ, (8 / (2 : ℝ) ^ (3 / 2 : ℝ)) * (|p.1| ^ 3 + |p.2| ^ 3) ∂(μ.prod μ) :=
        integral_mono hint hdom (fun p ↦ abs_add_div_sqrt_two_pow_three_le p.1 p.2)
    _ = (8 / (2 : ℝ) ^ (3 / 2 : ℝ)) *
          ((∫ p : ℝ × ℝ, |p.1| ^ 3 ∂(μ.prod μ)) + ∫ p : ℝ × ℝ, |p.2| ^ 3 ∂(μ.prod μ)) := by
        rw [integral_const_mul, integral_add h1 h2]
    _ = (16 / (2 : ℝ) ^ (3 / 2 : ℝ)) * ∫ x : ℝ, |x| ^ 3 ∂μ := by
        rw [integral_prod_fst_prob (fun x : ℝ ↦ |x| ^ 3),
          integral_prod_snd_prob (fun x : ℝ ↦ |x| ^ 3)]
        ring

/-- Renormalization operator on `QSpace 2`. -/
noncomputable def renormQTwo (ν : QSpace 2) : QSpace 2 where
  toProb := renormProb ν.toProb
  integrable_abs_rpow := by
    simpa only [Real.rpow_two, sq_abs, toMeasure_renormProb] using
      renormMeasure_integrable_sq ν.integrable_sq
  integral_id := by
    rw [toMeasure_renormProb, renormMeasure_integral_id ν.integrable_id, ν.integral_id, mul_zero]
  integral_sq := by
    rw [toMeasure_renormProb, renormMeasure_integral_sq_of_integral_eq_zero ν.integrable_sq
      ν.integral_id, ν.integral_sq]

/-- Underlying probability measure of `renormQTwo ν`. -/
@[simp]
theorem toProb_renormQTwo (ν : QSpace 2) : (renormQTwo ν).toProb = renormProb ν.toProb := by
  rw [renormQTwo]

/-- Unfolding equation for `renormQTwo`. -/
theorem renormQTwo_def (ν : QSpace 2) : (renormQTwo ν).toProb = renormProb ν.toProb := by
  rw [renormQTwo]

/-- The renormalization operator is continuous on `QSpace 2`. -/
theorem continuous_renormQTwo : Continuous renormQTwo := by
  rw [(isInducing_toProb 2).continuous_iff]
  exact renormProb_continuous.comp (isInducing_toProb 2).continuous

/-- Iterates of `renormQTwo` commute with projection to `ProbabilityMeasure ℝ`. -/
@[simp]
theorem toProb_renormQTwo_iterate (ν : QSpace 2) (n : ℕ) :
    (renormQTwo^[n] ν).toProb = renormProb^[n] ν.toProb := by
  induction n generalizing ν with
  | zero => rfl
  | succ n ih => simp [Function.iterate_succ_apply, ih]

/-- Renormalization operator on `QSpace 3`. -/
noncomputable def renormQThree (ν : QSpace 3) : QSpace 3 where
  toProb := renormProb ν.toProb
  integrable_abs_rpow := by
    simpa only [← Real.rpow_natCast, Nat.cast_ofNat, toMeasure_renormProb] using
      renormMeasure_integrable_abs_pow_three ν.integrable_abs_pow_three
  integral_id := by
    rw [toMeasure_renormProb, renormMeasure_integral_id ν.integrable_id, ν.integral_id, mul_zero]
  integral_sq := by
    rw [toMeasure_renormProb, renormMeasure_integral_sq_of_integral_eq_zero ν.integrable_sq
      ν.integral_id, ν.integral_sq]

/-- Underlying probability measure of `renormQThree ν`. -/
@[simp]
theorem toProb_renormQThree (ν : QSpace 3) :
    (renormQThree ν).toProb = renormProb ν.toProb := by
  rw [renormQThree]

/-- Unfolding equation for `renormQThree`. -/
theorem renormQThree_def (ν : QSpace 3) :
    (renormQThree ν).toProb = renormProb ν.toProb := by
  rw [renormQThree]

/-- Renormalization commutes with the coercion from `QSpace 3` to `QSpace 2`. -/
@[simp]
theorem toTwo_renormQThree (ν : QSpace 3) :
    (renormQThree ν).toTwo = renormQTwo ν.toTwo :=
  QSpace.ext (by simp)

/-- The renormalization operator is continuous on `QSpace 3`. -/
theorem continuous_renormQThree : Continuous renormQThree := by
  rw [(isInducing_toProb 3).continuous_iff]
  exact renormProb_continuous.comp (isInducing_toProb 3).continuous

/-- Explicit third absolute moment bound for `renormQThree ν`. -/
theorem renormQThree_integral_abs_pow_three_le (ν : QSpace 3) :
    ∫ x : ℝ, |x| ^ 3 ∂((renormQThree ν).toProb : Measure ℝ) ≤
      (16 / (2 : ℝ) ^ (3 / 2 : ℝ)) * ∫ x : ℝ, |x| ^ 3 ∂(ν.toProb : Measure ℝ) :=
  renormMeasure_integral_abs_pow_three_le ν.integrable_abs_pow_three

/-- Iterates of `renormProb` commute with coercion to `Measure ℝ`. -/
@[simp]
theorem toMeasure_renormProb_iterate (ν : ProbabilityMeasure ℝ) (n : ℕ) :
    (renormProb^[n] ν : Measure ℝ) = renormMeasure^[n] (ν : Measure ℝ) := by
  induction n generalizing ν with
  | zero => rfl
  | succ n ih => simp [Function.iterate_succ_apply, ih]

/-- Iterates of `renormQThree` commute with projection to `ProbabilityMeasure ℝ`. -/
@[simp]
theorem toProb_renormQThree_iterate (ν : QSpace 3) (n : ℕ) :
    (renormQThree^[n] ν).toProb = renormProb^[n] ν.toProb := by
  induction n generalizing ν with
  | zero => rfl
  | succ n ih => simp [Function.iterate_succ_apply, ih]

/-! ### 3. Gaussian Fixed Point and Normalized Sums -/

/-- Stability of the standard normal distribution under `n`-fold convolution and `n^{-1/2}`
rescaling for every `n ≥ 1`. -/
theorem stdGaussian_convolutionPower_scale (n : ℕ) (hn : 1 ≤ n) :
    scaleMeasure ((n : ℝ).sqrt)⁻¹ ((stdGaussian : Measure ℝ).convolutionPower n) =
      (stdGaussian : Measure ℝ) := by
  refine Measure.ext_of_charFun (funext fun ξ ↦ ?_)
  rw [charFun_scaleMeasure, Measure.charFun_convolutionPower, charFun_stdGaussian,
    charFun_stdGaussian, ← Complex.exp_nat_mul]
  congr 1
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast
  rw [mul_pow, inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  simp only [Complex.ofReal_natCast]
  field_simp [hn0]

/-- The standard normal distribution is a fixed point of `renormMeasure`. -/
theorem renormMeasure_stdGaussian :
    renormMeasure (stdGaussian : Measure ℝ) = (stdGaussian : Measure ℝ) := by
  rw [renormMeasure_def]
  simpa [Measure.convolutionPower_succ, Measure.convolutionPower_one] using
    stdGaussian_convolutionPower_scale 2 (by norm_num)

/-- The standard normal distribution is a fixed point of `renormProb`. -/
@[simp]
theorem renormProb_stdGaussian : renormProb stdGaussian = stdGaussian :=
  Subtype.ext renormMeasure_stdGaussian

/-- The standard normal distribution is a fixed point of `renormQThree`. -/
@[simp]
theorem renormQThree_stdGaussian :
    renormQThree (stdGaussianQ 3 (by norm_num)) = stdGaussianQ 3 (by norm_num) :=
  QSpace.ext (by simp)

/-- The standard normal distribution is a fixed point of `renormQTwo`. -/
@[simp]
theorem renormQTwo_stdGaussian :
    renormQTwo (stdGaussianQ 2 (by norm_num)) = stdGaussianQ 2 (by norm_num) :=
  QSpace.ext (by simp)

/-- Identification of the `n`-th iterate `renormMeasure^[n] μ` with the `2^n`-fold convolution
power rescaled by `2^{-n/2}`. -/
theorem renormMeasure_iterate_eq (μ : Measure ℝ) [SFinite μ] (n : ℕ) :
    renormMeasure^[n] μ = scaleMeasure ((2 ^ n : ℝ).sqrt)⁻¹ (μ.convolutionPower (2 ^ n)) := by
  induction n with
  | zero => simp [Measure.convolutionPower_one]
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih, renormMeasure_def, ← scaleMeasure_conv,
        scaleMeasure_mul, ← Measure.convolutionPower_add, ← two_mul]
      have hpow : 2 * 2 ^ n = 2 ^ (n + 1) := by ring
      rw [hpow]
      congr 1
      have hsqrt : Real.sqrt (2 * 2 ^ n) = Real.sqrt 2 * Real.sqrt (2 ^ n) :=
        Real.sqrt_mul zero_le_two (2 ^ n)
      rw [← mul_inv, ← hsqrt]
      congr 2
      ring

/-- Characteristic function of the `n`-th renormalization iterate. -/
@[simp]
theorem charFun_renormMeasure_iterate (μ : Measure ℝ) [IsFiniteMeasure μ] (n : ℕ) (ξ : ℝ) :
    charFun (renormMeasure^[n] μ) ξ = charFun μ (((2 ^ n : ℝ).sqrt)⁻¹ * ξ) ^ (2 ^ n) := by
  rw [renormMeasure_iterate_eq, charFun_scaleMeasure, Measure.charFun_convolutionPower]

/-- The law of a normalized finite sum of i.i.d. real random variables is the rescaled
convolution power of their common law. -/
theorem iIndepFun.hasLaw_normalized_finset_sum {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} {X : ι → Ω → ℝ} (hindep : iIndepFun X P) (hX : ∀ i, HasLaw (X i) μ P)
    (s : Finset ι) :
    HasLaw (fun ω ↦ (s.card : ℝ).sqrt⁻¹ * ∑ i ∈ s, X i ω)
      (scaleMeasure ((s.card : ℝ).sqrt)⁻¹ (μ.convolutionPower s.card)) P := by
  have hsum := hindep.hasLaw_finset_sum_convolutionPower hX s
  simpa only [Finset.sum_apply] using hasLaw_scaleMeasure hsum ((s.card : ℝ).sqrt)⁻¹

/-- The law of the normalized prefix sum `N^{-1/2} ∑_{k < N} X_k` of an i.i.d. sequence is
`scaleMeasure ((N : ℝ).sqrt)⁻¹ (μ.convolutionPower N)`. -/
theorem iIndepFun.hasLaw_normalized_sum_convolutionPower {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μ : Measure ℝ} {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hX : ∀ k, HasLaw (X k) μ P) (N : ℕ) :
    HasLaw (fun ω ↦ (N : ℝ).sqrt⁻¹ * ∑ k ∈ Finset.range N, X k ω)
      (scaleMeasure ((N : ℝ).sqrt)⁻¹ (μ.convolutionPower N)) P := by
  simpa using iIndepFun.hasLaw_normalized_finset_sum hindep hX (Finset.range N)

/-- The law of the normalized `Fin N` sum `N^{-1/2} ∑_{k : Fin N} X_k` of an i.i.d. family is
`scaleMeasure ((N : ℝ).sqrt)⁻¹ (μ.convolutionPower N)`. -/
theorem iIndepFun.hasLaw_normalized_fin_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} {N : ℕ} {X : Fin N → Ω → ℝ} (hindep : iIndepFun X P)
    (hX : ∀ k, HasLaw (X k) μ P) :
    HasLaw (fun ω ↦ (N : ℝ).sqrt⁻¹ * ∑ k : Fin N, X k ω)
      (scaleMeasure ((N : ℝ).sqrt)⁻¹ (μ.convolutionPower N)) P := by
  simpa using iIndepFun.hasLaw_normalized_finset_sum hindep hX Finset.univ

/-- The `n`-th renormalization iterate `renormMeasure^[n] μ` is the law of
`2^{-n/2} ∑_{k < 2^n} X_k` for an i.i.d. sequence `(X_k)` of common law `μ`. -/
theorem iIndepFun.hasLaw_dyadic_sum_renorm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P) (hX : ∀ k, HasLaw (X k) μ P)
    (n : ℕ) :
    HasLaw (fun ω ↦ (2 ^ n : ℝ).sqrt⁻¹ * ∑ k ∈ Finset.range (2 ^ n), X k ω)
      (renormMeasure^[n] μ) P := by
  have := hindep.isProbabilityMeasure
  have := (hX 0).isProbabilityMeasure_iff.mp ‹IsProbabilityMeasure P›
  rw [renormMeasure_iterate_eq]
  simpa using iIndepFun.hasLaw_normalized_sum_convolutionPower hindep hX (2 ^ n)

/-! ### 4. Ideal Metric Properties and Contraction Principle -/

/-- Exact scaling homogeneity of `fourierEDist` for nonzero scaling factors:
`d_r([μ]_lam, [ν]_lam) = |lam|^r * d_r(μ, ν)`. -/
theorem fourierEDist_scaleMeasure (r lam : ℝ) (hlam : lam ≠ 0) (μ ν : Measure ℝ) :
    fourierEDist r (scaleMeasure lam μ) (scaleMeasure lam ν) =
      ENNReal.ofReal (|lam| ^ r) * fourierEDist r μ ν := by
  have hlam_pos : 0 < |lam| ^ r := Real.rpow_pos_of_pos (abs_pos.mpr hlam) r
  rw [fourierEDist_def, fourierEDist_def, ENNReal.mul_iSup]
  refine le_antisymm (iSup_le fun ξ ↦ ?_) (iSup_le fun η ↦ ?_)
  · let η : {x : ℝ // x ≠ 0} := ⟨lam * ξ.1, mul_ne_zero hlam ξ.2⟩
    have hpow : |lam * ξ.1| ^ r = |lam| ^ r * |ξ.1| ^ r := by
      rw [abs_mul, Real.mul_rpow (abs_nonneg lam) (abs_nonneg ξ.1)]
    have h_eq : ‖charFun (scaleMeasure lam μ) ξ.1 - charFun (scaleMeasure lam ν) ξ.1‖ /
        |ξ.1| ^ r = |lam| ^ r * (‖charFun μ η.1 - charFun ν η.1‖ / |η.1| ^ r) := by
      simp only [η, charFun_scaleMeasure]; rw [hpow]; field_simp [hlam_pos.ne']
    rw [h_eq, ENNReal.ofReal_mul hlam_pos.le]
    exact le_iSup (fun y : {x : ℝ // x ≠ 0} ↦
      ENNReal.ofReal (|lam| ^ r) * ENNReal.ofReal (‖charFun μ y.1 - charFun ν y.1‖ / |y.1| ^ r)) η
  · let ξ : {x : ℝ // x ≠ 0} := ⟨lam⁻¹ * η.1, mul_ne_zero (inv_ne_zero hlam) η.2⟩
    have hmul : lam * ξ.1 = η.1 := by simp [ξ, mul_inv_cancel_left₀ hlam]
    have hpow : |η.1| ^ r = |lam| ^ r * |ξ.1| ^ r := by
      rw [← hmul, abs_mul, Real.mul_rpow (abs_nonneg lam) (abs_nonneg ξ.1)]
    have h_eq : |lam| ^ r * (‖charFun μ η.1 - charFun ν η.1‖ / |η.1| ^ r) =
        ‖charFun (scaleMeasure lam μ) ξ.1 - charFun (scaleMeasure lam ν) ξ.1‖ / |ξ.1| ^ r := by
      simp only [charFun_scaleMeasure, hmul]; rw [hpow]; field_simp [hlam_pos.ne']
    rw [← ENNReal.ofReal_mul hlam_pos.le, h_eq]
    exact le_iSup (fun y : {x : ℝ // x ≠ 0} ↦
      ENNReal.ofReal (‖charFun (scaleMeasure lam μ) y.1 -
        charFun (scaleMeasure lam ν) y.1‖ / |y.1| ^ r)) ξ

/-- Scaling inequality for `fourierEDist` for all `lam : ℝ` and probability measures `μ, ν`. -/
theorem fourierEDist_scaleMeasure_le (r lam : ℝ) (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    fourierEDist r (scaleMeasure lam μ) (scaleMeasure lam ν) ≤
      ENNReal.ofReal (|lam| ^ r) * fourierEDist r μ ν := by
  by_cases hlam : lam = 0
  · subst hlam; simp
  · exact (fourierEDist_scaleMeasure r lam hlam μ ν).le

/-- Scaling inequality for `fourierDist` when `fourierEDist r μ ν ≠ ⊤`. -/
theorem fourierDist_scaleMeasure_le {r : ℝ} (lam : ℝ) {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hfin : fourierEDist r μ ν ≠ ⊤) :
    fourierDist r (scaleMeasure lam μ) (scaleMeasure lam ν) ≤
      |lam| ^ r * fourierDist r μ ν := by
  have hle := fourierEDist_scaleMeasure_le r lam μ ν
  have htop : ENNReal.ofReal (|lam| ^ r) * fourierEDist r μ ν ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
  rw [fourierDist_def, fourierDist_def]
  refine (ENNReal.toReal_mono htop hle).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg (abs_nonneg lam) r)]

/-- Subadditivity of `fourierEDist` under convolution of probability measures. -/
theorem fourierEDist_conv_le (r : ℝ) (ν₁ ν₂ μ₁ μ₂ : Measure ℝ)
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    fourierEDist r (ν₁ ∗ ν₂) (μ₁ ∗ μ₂) ≤
      fourierEDist r ν₁ μ₁ + fourierEDist r ν₂ μ₂ := by
  rw [fourierEDist_def]
  refine iSup_le fun ξ ↦ ?_
  have hnorm : ‖charFun (ν₁ ∗ ν₂) ξ.1 - charFun (μ₁ ∗ μ₂) ξ.1‖ ≤
      ‖charFun ν₁ ξ.1 - charFun μ₁ ξ.1‖ + ‖charFun ν₂ ξ.1 - charFun μ₂ ξ.1‖ := by
    rw [charFun_conv, charFun_conv]
    have hsplit : charFun ν₁ ξ.1 * charFun ν₂ ξ.1 - charFun μ₁ ξ.1 * charFun μ₂ ξ.1 =
        (charFun ν₁ ξ.1 - charFun μ₁ ξ.1) * charFun ν₂ ξ.1 +
          charFun μ₁ ξ.1 * (charFun ν₂ ξ.1 - charFun μ₂ ξ.1) := by ring
    rw [hsplit]
    calc ‖(charFun ν₁ ξ.1 - charFun μ₁ ξ.1) * charFun ν₂ ξ.1 +
          charFun μ₁ ξ.1 * (charFun ν₂ ξ.1 - charFun μ₂ ξ.1)‖
        ≤ ‖charFun ν₁ ξ.1 - charFun μ₁ ξ.1‖ * ‖charFun ν₂ ξ.1‖ +
            ‖charFun μ₁ ξ.1‖ * ‖charFun ν₂ ξ.1 - charFun μ₂ ξ.1‖ := by
          simpa only [norm_mul] using norm_add_le
            ((charFun ν₁ ξ.1 - charFun μ₁ ξ.1) * charFun ν₂ ξ.1)
            (charFun μ₁ ξ.1 * (charFun ν₂ ξ.1 - charFun μ₂ ξ.1))
      _ ≤ ‖charFun ν₁ ξ.1 - charFun μ₁ ξ.1‖ * 1 + 1 * ‖charFun ν₂ ξ.1 - charFun μ₂ ξ.1‖ := by
          gcongr <;> exact norm_charFun_le_one ξ.1
      _ = ‖charFun ν₁ ξ.1 - charFun μ₁ ξ.1‖ + ‖charFun ν₂ ξ.1 - charFun μ₂ ξ.1‖ := by ring
  have hdiv : ‖charFun (ν₁ ∗ ν₂) ξ.1 - charFun (μ₁ ∗ μ₂) ξ.1‖ / |ξ.1| ^ r ≤
      ‖charFun ν₁ ξ.1 - charFun μ₁ ξ.1‖ / |ξ.1| ^ r +
        ‖charFun ν₂ ξ.1 - charFun μ₂ ξ.1‖ / |ξ.1| ^ r := by rw [← add_div]; gcongr
  calc ENNReal.ofReal (‖charFun (ν₁ ∗ ν₂) ξ.1 - charFun (μ₁ ∗ μ₂) ξ.1‖ / |ξ.1| ^ r)
      ≤ ENNReal.ofReal (‖charFun ν₁ ξ.1 - charFun μ₁ ξ.1‖ / |ξ.1| ^ r) +
          ENNReal.ofReal (‖charFun ν₂ ξ.1 - charFun μ₂ ξ.1‖ / |ξ.1| ^ r) :=
        (ENNReal.ofReal_le_ofReal hdiv).trans ENNReal.ofReal_add_le
    _ ≤ fourierEDist r ν₁ μ₁ + fourierEDist r ν₂ μ₂ := by
        rw [fourierEDist_def, fourierEDist_def]
        exact add_le_add (le_iSup (fun η : {x : ℝ // x ≠ 0} ↦
          ENNReal.ofReal (‖charFun ν₁ η.1 - charFun μ₁ η.1‖ / |η.1| ^ r)) ξ)
          (le_iSup (fun η : {x : ℝ // x ≠ 0} ↦
            ENNReal.ofReal (‖charFun ν₂ η.1 - charFun μ₂ η.1‖ / |η.1| ^ r)) ξ)

/-- Real-valued subadditivity of `fourierDist` under convolution when both distances are finite. -/
theorem fourierDist_conv_le {r : ℝ} {ν₁ ν₂ μ₁ μ₂ : Measure ℝ}
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h1 : fourierEDist r ν₁ μ₁ ≠ ⊤) (h2 : fourierEDist r ν₂ μ₂ ≠ ⊤) :
    fourierDist r (ν₁ ∗ ν₂) (μ₁ ∗ μ₂) ≤ fourierDist r ν₁ μ₁ + fourierDist r ν₂ μ₂ := by
  rw [fourierDist_def, fourierDist_def, fourierDist_def, ← ENNReal.toReal_add h1 h2]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h1, h2⟩)
    (fourierEDist_conv_le r ν₁ ν₂ μ₁ μ₂)

/-- Subadditivity of `d_3` under convolution on `QSpace 3`. -/
theorem fourierDist_three_conv_le (ν₁ ν₂ μ₁ μ₂ : QSpace 3) :
    fourierDist 3 ((ν₁.toProb : Measure ℝ) ∗ ν₂.toProb) ((μ₁.toProb : Measure ℝ) ∗ μ₂.toProb) ≤
      fourierDist 3 ν₁.toProb μ₁.toProb + fourierDist 3 ν₂.toProb μ₂.toProb :=
  fourierDist_conv_le (fourierEDist_three_ne_top ν₁ μ₁) (fourierEDist_three_ne_top ν₂ μ₂)

/-- Subadditivity of `fourierEDist` for `n`-fold convolution powers. -/
theorem fourierEDist_convolutionPower_le (r : ℝ) (ν μ : Measure ℝ)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (n : ℕ) :
    fourierEDist r (ν.convolutionPower n) (μ.convolutionPower n) ≤
      (n : ℝ≥0∞) * fourierEDist r ν μ := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Measure.convolutionPower_succ, Measure.convolutionPower_succ, Nat.cast_succ, add_mul,
        one_mul]
      refine (fourierEDist_conv_le r (ν.convolutionPower n) ν (μ.convolutionPower n) μ).trans ?_
      gcongr

/-- General `fourierEDist` bound for one step of `renormMeasure`. -/
theorem fourierEDist_renormMeasure_le (r : ℝ) (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    fourierEDist r (renormMeasure μ) (renormMeasure ν) ≤
      ENNReal.ofReal (2 / (Real.sqrt 2) ^ r) * fourierEDist r μ ν := by
  rw [fourierEDist_def]
  have hs : 0 < Real.sqrt 2 := by positivity
  have hC : 0 < 2 / (Real.sqrt 2) ^ r := div_pos zero_lt_two (Real.rpow_pos_of_pos hs r)
  refine iSup_le fun ξ ↦ ?_
  let η : {x : ℝ // x ≠ 0} := ⟨(Real.sqrt 2)⁻¹ * ξ.1, mul_ne_zero (inv_ne_zero hs.ne') ξ.2⟩
  have hξ_eq : ξ.1 = Real.sqrt 2 * η.1 := by simp [η]
  have hpow : |ξ.1| ^ r = (Real.sqrt 2) ^ r * |η.1| ^ r := by
    rw [hξ_eq, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _), abs_of_pos hs]
  have hnorm : ‖charFun (renormMeasure μ) ξ.1 - charFun (renormMeasure ν) ξ.1‖ ≤
      2 * ‖charFun μ η.1 - charFun ν η.1‖ := by
    simp only [charFun_renormMeasure]
    change ‖charFun μ η.1 ^ 2 - charFun ν η.1 ^ 2‖ ≤ 2 * ‖charFun μ η.1 - charFun ν η.1‖
    have hfact : charFun μ η.1 ^ 2 - charFun ν η.1 ^ 2 =
        (charFun μ η.1 - charFun ν η.1) * (charFun μ η.1 + charFun ν η.1) := by ring
    rw [hfact, norm_mul]
    calc ‖charFun μ η.1 - charFun ν η.1‖ * ‖charFun μ η.1 + charFun ν η.1‖
        ≤ ‖charFun μ η.1 - charFun ν η.1‖ * (‖charFun μ η.1‖ + ‖charFun ν η.1‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)
      _ ≤ ‖charFun μ η.1 - charFun ν η.1‖ * (1 + 1) :=
          mul_le_mul_of_nonneg_left
            (add_le_add (norm_charFun_le_one η.1) (norm_charFun_le_one η.1)) (norm_nonneg _)
      _ = 2 * ‖charFun μ η.1 - charFun ν η.1‖ := by ring
  have hdiv : ‖charFun (renormMeasure μ) ξ.1 - charFun (renormMeasure ν) ξ.1‖ / |ξ.1| ^ r ≤
      (2 / (Real.sqrt 2) ^ r) * (‖charFun μ η.1 - charFun ν η.1‖ / |η.1| ^ r) := by
    rw [hpow]
    calc ‖charFun (renormMeasure μ) ξ.1 - charFun (renormMeasure ν) ξ.1‖ /
          ((Real.sqrt 2) ^ r * |η.1| ^ r)
        ≤ (2 * ‖charFun μ η.1 - charFun ν η.1‖) / ((Real.sqrt 2) ^ r * |η.1| ^ r) := by gcongr
      _ = (2 / (Real.sqrt 2) ^ r) * (‖charFun μ η.1 - charFun ν η.1‖ / |η.1| ^ r) := by ring
  calc ENNReal.ofReal (‖charFun (renormMeasure μ) ξ.1 - charFun (renormMeasure ν) ξ.1‖ /
        |ξ.1| ^ r)
      ≤ ENNReal.ofReal (2 / (Real.sqrt 2) ^ r) *
          ENNReal.ofReal (‖charFun μ η.1 - charFun ν η.1‖ / |η.1| ^ r) :=
        (ENNReal.ofReal_le_ofReal hdiv).trans_eq (ENNReal.ofReal_mul hC.le)
    _ ≤ ENNReal.ofReal (2 / (Real.sqrt 2) ^ r) * fourierEDist r μ ν := by
        gcongr
        rw [fourierEDist_def]
        exact le_iSup (fun y : {x : ℝ // x ≠ 0} ↦
          ENNReal.ofReal (‖charFun μ y.1 - charFun ν y.1‖ / |y.1| ^ r)) η

private lemma two_div_sqrt_two_rpow_three :
    2 / (Real.sqrt 2) ^ (3 : ℝ) = (Real.sqrt 2)⁻¹ := by
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    show (Real.sqrt 2) ^ (3 : ℕ) = Real.sqrt 2 * (Real.sqrt 2) ^ 2 by ring,
    Real.sq_sqrt zero_le_two]
  field_simp [hs]

/-- Contraction of `renormQThree` on `(QSpace 3, d_3)` with contraction factor `2^{-1/2}`. -/
theorem fourierDist_three_renorm_le (ν μ : QSpace 3) :
    fourierDist 3 (renormQThree ν).toProb (renormQThree μ).toProb ≤
      (Real.sqrt 2)⁻¹ * fourierDist 3 ν.toProb μ.toProb := by
  have hle := fourierEDist_renormMeasure_le 3 (ν.toProb : Measure ℝ) (μ.toProb : Measure ℝ)
  rw [two_div_sqrt_two_rpow_three] at hle
  have htop : ENNReal.ofReal (Real.sqrt 2)⁻¹ *
      fourierEDist 3 (ν.toProb : Measure ℝ) (μ.toProb : Measure ℝ) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (fourierEDist_three_ne_top ν μ)
  rw [fourierDist_def, fourierDist_def]
  refine (ENNReal.toReal_mono htop ?_).trans_eq ?_
  · simpa [toProb_renormQThree, toMeasure_renormProb] using hle
  · rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]

/-- Non-expansiveness of `renormQTwo` on `(QSpace 2, d_2)`. -/
theorem fourierDist_two_renorm_le (ν μ : QSpace 2) :
    fourierDist 2 (renormQTwo ν).toProb (renormQTwo μ).toProb ≤
      fourierDist 2 ν.toProb μ.toProb := by
  have hle := fourierEDist_renormMeasure_le 2 (ν.toProb : Measure ℝ) (μ.toProb : Measure ℝ)
  have hc : 2 / (Real.sqrt 2) ^ (2 : ℝ) = 1 := by
    rw [Real.rpow_two, Real.sq_sqrt zero_le_two]
    norm_num
  rw [hc, ENNReal.ofReal_one, one_mul] at hle
  rw [fourierDist_def, fourierDist_def]
  exact ENNReal.toReal_mono (fourierEDist_two_ne_top ν μ)
    (by simpa [toProb_renormQTwo, toMeasure_renormProb] using hle)

/-- Iterated contraction of `renormQThree` on `(QSpace 3, d_3)`. -/
theorem fourierDist_three_iterate_le (ν μ : QSpace 3) (n : ℕ) :
    fourierDist 3 (renormQThree^[n] ν).toProb (renormQThree^[n] μ).toProb ≤
      (Real.sqrt 2)⁻¹ ^ n * fourierDist 3 ν.toProb μ.toProb := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ', mul_assoc]
      exact (fourierDist_three_renorm_le (renormQThree^[n] ν) (renormQThree^[n] μ)).trans
        (mul_le_mul_of_nonneg_left ih (by positivity))

/-- Exponential convergence rate in `d_3` towards the standard normal distribution under
iterates of `renormQThree`. -/
theorem fourierDist_three_iterate_stdGaussian_le (ν : QSpace 3) (n : ℕ) :
    fourierDist 3 (renormQThree^[n] ν).toProb (stdGaussian : Measure ℝ) ≤
      (Real.sqrt 2)⁻¹ ^ n * fourierDist 3 ν.toProb (stdGaussian : Measure ℝ) := by
  have hfix : renormQThree^[n] (stdGaussianQ 3 (by norm_num)) = stdGaussianQ 3 (by norm_num) :=
    Function.iterate_fixed renormQThree_stdGaussian n
  have h := fourierDist_three_iterate_le ν (stdGaussianQ 3 (by norm_num)) n
  simpa [hfix, stdGaussianQ_toProb] using h

private lemma inv_sqrt_two_pow_eq_rpow (n : ℕ) :
    (Real.sqrt 2)⁻¹ ^ n = (2 : ℝ) ^ (-(n : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg zero_le_two,
    ← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / 2 : ℝ))) n, ← Real.rpow_mul zero_le_two]
  congr 1
  ring

/-- Exponential convergence rate in `d_3` written with `(2 : ℝ) ^ (-(n : ℝ) / 2)`. -/
theorem fourierDist_three_iterate_stdGaussian_le_rpow (ν : QSpace 3) (n : ℕ) :
    fourierDist 3 (renormQThree^[n] ν).toProb (stdGaussian : Measure ℝ) ≤
      (2 : ℝ) ^ (-(n : ℝ) / 2) * fourierDist 3 ν.toProb (stdGaussian : Measure ℝ) := by
  rw [← inv_sqrt_two_pow_eq_rpow]
  exact fourierDist_three_iterate_stdGaussian_le ν n

/-! ### 5. General `N` Bounds and Central Limit Theorem -/

/-- Extended Fourier distance bound for rescaled `N`-fold convolution powers. -/
theorem fourierEDist_convolutionPower_scale_le (r : ℝ) (ν μ : Measure ℝ)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (N : ℕ) :
    fourierEDist r (scaleMeasure ((N : ℝ).sqrt)⁻¹ (ν.convolutionPower N))
        (scaleMeasure ((N : ℝ).sqrt)⁻¹ (μ.convolutionPower N)) ≤
      ENNReal.ofReal (|(N : ℝ).sqrt⁻¹| ^ r * (N : ℝ)) * fourierEDist r ν μ := by
  have h1 := fourierEDist_scaleMeasure_le r ((N : ℝ).sqrt)⁻¹
    (ν.convolutionPower N) (μ.convolutionPower N)
  have h2 := fourierEDist_convolutionPower_le r ν μ N
  calc fourierEDist r (scaleMeasure ((N : ℝ).sqrt)⁻¹ (ν.convolutionPower N))
          (scaleMeasure ((N : ℝ).sqrt)⁻¹ (μ.convolutionPower N))
      ≤ ENNReal.ofReal (|(N : ℝ).sqrt⁻¹| ^ r) * ((N : ℝ≥0∞) * fourierEDist r ν μ) :=
        h1.trans (by gcongr)
    _ = ENNReal.ofReal (|(N : ℝ).sqrt⁻¹| ^ r * (N : ℝ)) * fourierEDist r ν μ := by
        rw [← ENNReal.ofReal_natCast N, ← mul_assoc,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) r)]

private lemma fourierEDist_three_normalized_sum_le_ofReal (ν : QSpace 3) (N : ℕ) (hN : 1 ≤ N) :
    fourierEDist 3 (scaleMeasure ((N : ℝ).sqrt)⁻¹ ((ν.toProb : Measure ℝ).convolutionPower N))
        (stdGaussian : Measure ℝ) ≤
      ENNReal.ofReal (fourierDist 3 ν.toProb (stdGaussian : Measure ℝ) / Real.sqrt N) := by
  have hNpos : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
  have hcoeff : |(N : ℝ).sqrt⁻¹| ^ (3 : ℝ) * (N : ℝ) = (Real.sqrt N)⁻¹ := by
    have hNsq : (N : ℝ) = (Real.sqrt N) ^ 2 := (Real.sq_sqrt hNpos.le).symm
    rw [abs_of_pos (inv_pos.mpr hsqrt_pos), show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
    nth_rw 2 [hNsq]
    field_simp [hsqrt_pos.ne']
  have hle := fourierEDist_convolutionPower_scale_le 3 (ν.toProb : Measure ℝ)
    (stdGaussian : Measure ℝ) N
  rw [stdGaussian_convolutionPower_scale N hN, hcoeff] at hle
  have hfin : fourierEDist 3 (ν.toProb : Measure ℝ) (stdGaussian : Measure ℝ) ≠ ⊤ := by
    simpa using fourierEDist_three_ne_top ν (stdGaussianQ 3 (by norm_num))
  refine hle.trans_eq ?_
  rw [← ENNReal.ofReal_toReal hfin, ← fourierDist_def,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hsqrt_pos.le), mul_comm, ← div_eq_mul_inv]

/-- Explicit `O(N^{-1/2})` rate in `d_3` for the `N`-fold normalized convolution power of any
`ν ∈ QSpace 3` (`N ≥ 1`). -/
theorem fourierDist_three_normalized_sum_le (ν : QSpace 3) (N : ℕ) (hN : 1 ≤ N) :
    fourierDist 3 (scaleMeasure ((N : ℝ).sqrt)⁻¹ ((ν.toProb : Measure ℝ).convolutionPower N))
        (stdGaussian : Measure ℝ) ≤
      fourierDist 3 ν.toProb (stdGaussian : Measure ℝ) / Real.sqrt N := by
  have hnonneg : 0 ≤ fourierDist 3 ν.toProb (stdGaussian : Measure ℝ) / Real.sqrt N :=
    div_nonneg (fourierDist_nonneg _ _ _) (Real.sqrt_nonneg N)
  rw [fourierDist_def]
  exact ENNReal.toReal_le_of_le_ofReal hnonneg
    (fourierEDist_three_normalized_sum_le_ofReal ν N hN)

/-- Convergence in `d_3` to zero for dyadic renormalization iterates of `ν ∈ QSpace 3`. -/
theorem tendsto_fourierDist_three_renorm_iterate (ν : QSpace 3) :
    Tendsto (fun n ↦ fourierDist 3 (renormQThree^[n] ν).toProb (stdGaussian : Measure ℝ))
      atTop (𝓝 0) := by
  have hlt : (Real.sqrt 2)⁻¹ < 1 :=
    (inv_lt_one_iff₀).mpr (Or.inr (Real.lt_sqrt_of_sq_lt (by norm_num)))
  have hpow : Tendsto (fun n : ℕ ↦ (Real.sqrt 2)⁻¹ ^ n *
      fourierDist 3 ν.toProb (stdGaussian : Measure ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hlt).mul_const
      (fourierDist 3 ν.toProb (stdGaussian : Measure ℝ))
  exact squeeze_zero (fun _ ↦ fourierDist_nonneg _ _ _)
    (fun n ↦ fourierDist_three_iterate_stdGaussian_le ν n) hpow

/-- Dyadic Central Limit Theorem in `QSpace 3`: `renormQThree^[n] ν → stdGaussian` weakly. -/
theorem tendsto_renormQThree_iterate (ν : QSpace 3) :
    Tendsto (fun n ↦ renormQThree^[n] ν) atTop (𝓝 (stdGaussianQ 3 (by norm_num))) :=
  tendsto_of_tendsto_fourierDist_three (by simpa using tendsto_fourierDist_three_renorm_iterate ν)

/-- Convergence in `d_3` to zero for all `N → ∞` of the normalized `N`-fold convolution powers
of `ν ∈ QSpace 3`. -/
theorem tendsto_fourierDist_three_normalized_sum (ν : QSpace 3) :
    Tendsto (fun N : ℕ ↦
        fourierDist 3 (scaleMeasure ((N : ℝ).sqrt)⁻¹ ((ν.toProb : Measure ℝ).convolutionPower N))
          (stdGaussian : Measure ℝ))
      atTop (𝓝 0) := by
  have hlim : Tendsto (fun N : ℕ ↦
      fourierDist 3 ν.toProb (stdGaussian : Measure ℝ) / Real.sqrt N) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds
      (x := fourierDist 3 ν.toProb (stdGaussian : Measure ℝ))).mul
      (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ fourierDist_nonneg _ _ _) ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  exact fourierDist_three_normalized_sum_le ν N hN

/-- Convergence in `fourierDist r` to `0` (with eventually finite `fourierEDist r`) implies
weak convergence of probability measures on `ℝ`. -/
theorem tendsto_probabilityMeasure_of_tendsto_fourierDist {r : ℝ}
    {μs : ℕ → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (hfin : ∀ᶠ n in atTop, fourierEDist r (μs n : Measure ℝ) (μ : Measure ℝ) ≠ ⊤)
    (h : Tendsto (fun n ↦ fourierDist r (μs n : Measure ℝ) (μ : Measure ℝ)) atTop (𝓝 0)) :
    Tendsto μs atTop (𝓝 μ) := by
  rw [ProbabilityMeasure.tendsto_iff_tendsto_charFun]
  intro ξ
  by_cases hξ : ξ = 0
  · subst hξ; simp
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have h0 : Tendsto (fun n ↦ |ξ| ^ r * fourierDist r (μs n : Measure ℝ) (μ : Measure ℝ))
        atTop (𝓝 0) := by simpa using (tendsto_const_nhds (x := |ξ| ^ r)).mul h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [hfin] with n hn
    exact norm_charFun_sub_le_fourierDist hn ξ hξ

/-- Weak convergence of the normalized `N`-fold convolution powers of `ν ∈ QSpace 3` to the
standard normal distribution. -/
theorem tendsto_normalized_convolutionPower (ν : QSpace 3) :
    Tendsto (fun N : ℕ ↦
        scaleProb ((N : ℝ).sqrt)⁻¹ ⟨(ν.toProb : Measure ℝ).convolutionPower N, inferInstance⟩)
      atTop (𝓝 stdGaussian) := by
  refine tendsto_probabilityMeasure_of_tendsto_fourierDist (r := 3) ?_
    (tendsto_fourierDist_three_normalized_sum ν)
  filter_upwards [eventually_ge_atTop 1] with N hN
  exact ((fourierEDist_three_normalized_sum_le_ofReal ν N hN).trans_lt ENNReal.ofReal_lt_top).ne

/-- Explicit `d_3` rate `O(2^{-n/2})` for the dyadic normalized sum of i.i.d. random variables
with law `ν ∈ QSpace 3`. -/
theorem iIndepFun.fourierDist_three_dyadic_sum_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (ν : QSpace 3) (hindep : iIndepFun X P)
    (hX : ∀ k, HasLaw (X k) (ν.toProb : Measure ℝ) P) (n : ℕ) :
    fourierDist 3 (P.map (fun ω ↦ (2 ^ n : ℝ).sqrt⁻¹ * ∑ k ∈ Finset.range (2 ^ n), X k ω))
        (stdGaussian : Measure ℝ) ≤
      (Real.sqrt 2)⁻¹ ^ n * fourierDist 3 ν.toProb (stdGaussian : Measure ℝ) := by
  have hlaw := iIndepFun.hasLaw_dyadic_sum_renorm hindep hX n
  rw [hlaw.map_eq, ← toMeasure_renormProb_iterate, ← toProb_renormQThree_iterate]
  exact fourierDist_three_iterate_stdGaussian_le ν n

/-- Explicit `d_3` rate `O(N^{-1/2})` for the normalized prefix sum of i.i.d. random variables
with law `ν ∈ QSpace 3` (`N ≥ 1`). -/
theorem iIndepFun.fourierDist_three_normalized_sum_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} (ν : QSpace 3) (hindep : iIndepFun X P)
    (hX : ∀ k, HasLaw (X k) (ν.toProb : Measure ℝ) P) (N : ℕ) (hN : 1 ≤ N) :
    fourierDist 3 (P.map (fun ω ↦ (N : ℝ).sqrt⁻¹ * ∑ k ∈ Finset.range N, X k ω))
        (stdGaussian : Measure ℝ) ≤
      fourierDist 3 ν.toProb (stdGaussian : Measure ℝ) / Real.sqrt N := by
  have hlaw := iIndepFun.hasLaw_normalized_sum_convolutionPower hindep hX N
  rw [hlaw.map_eq]
  exact Papers.arxiv_2303_13905.fourierDist_three_normalized_sum_le ν N hN

/-- Convergence in `d_3` to the standard normal distribution for the normalized prefix sums of an
i.i.d. sequence with common law `ν ∈ QSpace 3`. -/
theorem iIndepFun.tendsto_fourierDist_three_normalized_sum {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} (ν : QSpace 3) (hindep : iIndepFun X P)
    (hX : ∀ k, HasLaw (X k) (ν.toProb : Measure ℝ) P) :
    Tendsto (fun N : ℕ ↦
        fourierDist 3 (P.map (fun ω ↦ (N : ℝ).sqrt⁻¹ * ∑ k ∈ Finset.range N, X k ω))
          (stdGaussian : Measure ℝ))
      atTop (𝓝 0) := by
  have h_eq (N : ℕ) : P.map (fun ω ↦ (N : ℝ).sqrt⁻¹ * ∑ k ∈ Finset.range N, X k ω) =
      scaleMeasure ((N : ℝ).sqrt)⁻¹ ((ν.toProb : Measure ℝ).convolutionPower N) :=
    (iIndepFun.hasLaw_normalized_sum_convolutionPower hindep hX N).map_eq
  simp_rw [h_eq]
  exact Papers.arxiv_2303_13905.tendsto_fourierDist_three_normalized_sum ν

/-- **Central Limit Theorem via the renormalization group**: if `(X_k)` is an i.i.d. sequence
with common law `ν ∈ QSpace 3`, then `N^{-1/2} ∑_{k < N} X_k` converges in distribution to any
standard normal random variable `Z`. -/
theorem iIndepFun.tendstoInDistribution_normalized_sum_of_qSpaceThree {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {X : ℕ → Ω → ℝ} {Z : Ω' → ℝ}
    (ν : QSpace 3) (hindep : iIndepFun X P)
    (hX : ∀ k, HasLaw (X k) (ν.toProb : Measure ℝ) P)
    (hZ : HasLaw Z (stdGaussian : Measure ℝ) P') :
    TendstoInDistribution (fun (N : ℕ) ω ↦ (N : ℝ).sqrt⁻¹ * ∑ k ∈ Finset.range N, X k ω)
      atTop Z (fun _ ↦ P) P' where
  forall_aemeasurable N :=
    (iIndepFun.hasLaw_normalized_sum_convolutionPower hindep hX N).aemeasurable
  aemeasurable_limit := hZ.aemeasurable
  tendsto := by
    have hlim := tendsto_normalized_convolutionPower ν
    have hlaw_eq : (fun N : ℕ ↦
        (⟨P.map (fun ω ↦ (N : ℝ).sqrt⁻¹ * ∑ k ∈ Finset.range N, X k ω),
          inferInstance⟩ : ProbabilityMeasure ℝ)) =
        fun N : ℕ ↦
          scaleProb ((N : ℝ).sqrt)⁻¹
            ⟨(ν.toProb : Measure ℝ).convolutionPower N, inferInstance⟩ := by
      funext N
      exact Subtype.ext (iIndepFun.hasLaw_normalized_sum_convolutionPower hindep hX N).map_eq
    have hZprob : (⟨P'.map Z, inferInstance⟩ : ProbabilityMeasure ℝ) = stdGaussian :=
      Subtype.ext hZ.map_eq
    rw [hlaw_eq, hZprob]
    exact hlim

end Papers.arxiv_2303_13905
