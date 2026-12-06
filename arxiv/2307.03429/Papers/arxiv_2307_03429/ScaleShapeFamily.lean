
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muneya Matsui, Simos Meintanis,
   "Mle-equivariance, data transformations and invariant tests of fit", arXiv:2307.03429,
   https://arxiv.org/abs/2307.03429. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.Frechet
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Exponential
public import TauCeti.Probability.Distributions.GeneralizedGamma.Basic
public import TauCeti.Probability.Distributions.Pareto.Basic
public import TauCeti.Probability.Distributions.Weibull.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Scale–Shape Distribution Families and Root-Type Transformations

This module formalizes the two-parameter scale–shape distribution families on `(0, ∞)` and their
family-preserving root-type variable transformations from Sections 1 and 2 of Matsui and Meintanis
(`arXiv:2307.03429v1`).

## Main declarations

* `rootTransform`, `invRootTransform`, `paramAction`, `invParamAction`: the root-type data
  transformation `x ↦ a * x ^ b⁻¹` and induced parameter action `(c, κ) ↦ (a * c ^ b⁻¹, b * κ)`.
* `scaleShapeCDF`, `scaleShapePDF`: the scale–shape distribution function `F_{c,κ}(x) = F₀((x/c)^κ)`
  and Lebesgue density `f_{c,κ}(x) = (κ/c) * (x/c)^(κ - 1) * f₀((x/c)^κ)`, with chain-rule
  derivation `hasDerivAt_scaleShapeCDF`.
* `cdf_map_rootTransform_eq_scaleShapeCDF`, `scaleShapeMeasure_map_rootTransform`, and
  `hasLaw_rootTransform`: exact distribution-preserving property `X ~ F_{c,κ} ⟹ a X^{1/b} ~
  F_{a c^{1/b}, b κ}` for `μ_{c,κ} = μ₀.map (rootTransform c κ)`.
* Concrete instantiations on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers: Weibull
  (`TauCeti.Probability.weibullMeasure`), Pareto type I (`ProbabilityTheory.paretoMeasure`),
  Fréchet (`ProbabilityTheory.frechetScaleMeasure`), Burr type XII (`burrXIICDF`), exponentiated
  Weibull (`expWeibullCDF`), and generalized gamma (`TauCeti.Probability.generalizedGammaMeasure`).

## Source correspondence

`GOF_Weibull_arxiv.tex` (`arXiv:2307.03429v1`):
* Eq. (1.1) (Section 1, line 136): `scaleShapeCDF`.
* Section 1 items 1–3 (lines 138–140): `cdf_weibullMeasure_eq_scaleShapeCDF`,
  `cdf_paretoMeasure_eq_scaleShapeCDF`, `cdf_frechetScaleMeasure_eq_scaleShapeCDF`.
* Eq. (2.1) (Section 2, line 150): `scaleShapeCDF_rootTransform`,
  `scaleShapeMeasure_map_rootTransform`, `hasLaw_rootTransform`.
* Eq. (2.2) (Section 2, lines 168–172): `scaleShapePDF`, `hasDerivAt_scaleShapeCDF`.
* Section 2 extensions (lines 210–213): `burrXIICDF`, `burrXIICDF_rootTransform`, `expWeibullCDF`,
  `expWeibullCDF_rootTransform`, `generalizedGammaKernelPDF_eq`,
  `generalizedGammaMeasure_map_rootTransform`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Topology

namespace Papers.arxiv_2307_03429

/-! ### Root-Type Variable and Parameter Transformations -/

/-- The root-type data transformation `x ↦ a * x ^ b⁻¹` for positive parameters `a, b > 0`. -/
@[nolint defsWithUnderscore]
noncomputable def rootTransform (a b x : ℝ) : ℝ :=
  a * x ^ b⁻¹

theorem rootTransform_def (a b x : ℝ) :
    rootTransform a b x = a * x ^ b⁻¹ := by
  unfold rootTransform; rfl

/-- The inverse root-type transformation `y ↦ (y / a) ^ b` on `(0, ∞)`. -/
@[nolint defsWithUnderscore]
noncomputable def invRootTransform (a b y : ℝ) : ℝ :=
  (y / a) ^ b

theorem invRootTransform_def (a b y : ℝ) :
    invRootTransform a b y = (y / a) ^ b := by
  unfold invRootTransform; rfl

/-- The root-type transformation preserves positivity on `(0, ∞)`. -/
theorem rootTransform_pos {a b x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    0 < rootTransform a b x := by
  rw [rootTransform_def]
  exact mul_pos ha (rpow_pos_of_pos hx _)

/-- The inverse root-type transformation preserves positivity on `(0, ∞)`. -/
theorem invRootTransform_pos {a b y : ℝ} (ha : 0 < a) (hy : 0 < y) :
    0 < invRootTransform a b y := by
  rw [invRootTransform_def]
  exact rpow_pos_of_pos (div_pos hy ha) _

/-- `rootTransform a b` is a right inverse to `invRootTransform a b` on `(0, ∞)`. -/
theorem rootTransform_invRootTransform {a b y : ℝ} (ha : 0 < a) (hb : b ≠ 0) (hy : 0 < y) :
    rootTransform a b (invRootTransform a b y) = y := by
  rw [rootTransform_def, invRootTransform_def,
    rpow_rpow_inv (div_nonneg hy.le ha.le) hb, mul_div_cancel₀ _ ha.ne']

/-- `invRootTransform a b` is a left inverse to `rootTransform a b` on `(0, ∞)`. -/
theorem invRootTransform_rootTransform {a b x : ℝ} (ha : 0 < a) (hb : b ≠ 0) (hx : 0 < x) :
    invRootTransform a b (rootTransform a b x) = x := by
  rw [invRootTransform_def, rootTransform_def, mul_div_cancel_left₀ _ ha.ne',
    rpow_inv_rpow hx.le hb]

/-- Characterization of the sublevel set `{x > 0 | rootTransform a b x ≤ y}` for `y > 0`. -/
theorem rootTransform_le_iff_of_pos {a b x y : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (hy : 0 < y) :
    rootTransform a b x ≤ y ↔ x ≤ invRootTransform a b y := by
  rw [rootTransform_def, invRootTransform_def]
  constructor
  · intro h
    have h1 : x ^ b⁻¹ ≤ y / a := (le_div_iff₀' ha).mpr h
    calc
      x = (x ^ b⁻¹) ^ b := (rpow_inv_rpow hx.le hb.ne').symm
      _ ≤ (y / a) ^ b := rpow_le_rpow (rpow_nonneg hx.le _) h1 hb.le
  · intro h
    have h1 : x ^ b⁻¹ ≤ ((y / a) ^ b) ^ b⁻¹ :=
      rpow_le_rpow hx.le h (inv_nonneg.mpr hb.le)
    rw [rpow_rpow_inv (div_nonneg hy.le ha.le) hb.ne'] at h1
    exact (le_div_iff₀' ha).mp h1

/-- `rootTransform a b` is measurable on `ℝ`. -/
theorem measurable_rootTransform (a b : ℝ) : Measurable (rootTransform a b) :=
  measurable_const.mul (measurable_id.pow_const b⁻¹)

/-- Composition of two root-type transformations on `(0, ∞)`. -/
theorem rootTransform_comp {a₁ b₁ a₂ b₂ x : ℝ}
    (ha₁ : 0 < a₁) (hx : 0 < x) :
    rootTransform a₂ b₂ (rootTransform a₁ b₁ x) =
      rootTransform (a₂ * a₁ ^ b₂⁻¹) (b₁ * b₂) x := by
  rw [rootTransform_def, rootTransform_def, rootTransform_def,
    mul_rpow ha₁.le (rpow_nonneg hx.le _), ← rpow_mul hx.le,
    mul_inv_rev, mul_comm b₁⁻¹ b₂⁻¹, mul_assoc]

/-- The induced parameter action `(c, κ) ↦ (a * c ^ b⁻¹, b * κ)` on `(0, ∞) × (0, ∞)`. -/
@[nolint defsWithUnderscore]
noncomputable def paramAction (a b : ℝ) (θ : ℝ × ℝ) : ℝ × ℝ :=
  (a * θ.1 ^ b⁻¹, b * θ.2)

theorem paramAction_def (a b : ℝ) (θ : ℝ × ℝ) :
    paramAction a b θ = (a * θ.1 ^ b⁻¹, b * θ.2) := by
  unfold paramAction; rfl

/-- The inverse parameter action `(d, η) ↦ ((d / a) ^ b, η / b)`. -/
@[nolint defsWithUnderscore]
noncomputable def invParamAction (a b : ℝ) (ϑ : ℝ × ℝ) : ℝ × ℝ :=
  ((ϑ.1 / a) ^ b, ϑ.2 / b)

theorem invParamAction_def (a b : ℝ) (ϑ : ℝ × ℝ) :
    invParamAction a b ϑ = ((ϑ.1 / a) ^ b, ϑ.2 / b) := by
  unfold invParamAction; rfl

/-- Positivity of the transformed parameters when `a, b, c, κ > 0`. -/
theorem paramAction_pos {a b c κ : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hκ : 0 < κ) :
    0 < (paramAction a b (c, κ)).1 ∧ 0 < (paramAction a b (c, κ)).2 := by
  rw [paramAction_def]
  exact ⟨mul_pos ha (rpow_pos_of_pos hc _), mul_pos hb hκ⟩

/-- Positivity of the inverse-transformed parameters when `a, b, d, η > 0`. -/
theorem invParamAction_pos {a b d η : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (hη : 0 < η) :
    0 < (invParamAction a b (d, η)).1 ∧ 0 < (invParamAction a b (d, η)).2 := by
  rw [invParamAction_def]
  exact ⟨rpow_pos_of_pos (div_pos hd ha) _, div_pos hη hb⟩

/-- Left inverse property of `invParamAction` on `(0, ∞) × (0, ∞)`. -/
theorem invParamAction_paramAction {a b c κ : ℝ} (ha : 0 < a) (hb : b ≠ 0) (hc : 0 < c) :
    invParamAction a b (paramAction a b (c, κ)) = (c, κ) := by
  rw [paramAction_def, invParamAction_def]
  ext
  · exact invRootTransform_rootTransform ha hb hc
  · exact mul_div_cancel_left₀ κ hb

/-- Right inverse property of `invParamAction` on `(0, ∞) × (0, ∞)`. -/
theorem paramAction_invParamAction {a b d η : ℝ} (ha : 0 < a) (hb : b ≠ 0) (hd : 0 < d) :
    paramAction a b (invParamAction a b (d, η)) = (d, η) := by
  rw [paramAction_def, invParamAction_def]
  ext
  · exact rootTransform_invRootTransform ha hb hd
  · exact mul_div_cancel₀ η hb

/-! ### Scale–Shape Distribution Functions, Densities, and Pushforward Laws -/

/-- The scale–shape distribution function `F_{c,κ}(x) = F₀((x / c) ^ κ)` for `x > 0`,
totalized to `0` for `x ≤ 0` (Eq. (1.1)). -/
@[nolint defsWithUnderscore]
noncomputable def scaleShapeCDF (F₀ : ℝ → ℝ) (c κ x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else F₀ ((x / c) ^ κ)

theorem scaleShapeCDF_def (F₀ : ℝ → ℝ) (c κ x : ℝ) :
    scaleShapeCDF F₀ c κ x = if x ≤ 0 then 0 else F₀ ((x / c) ^ κ) := by
  unfold scaleShapeCDF; rfl

theorem scaleShapeCDF_of_pos (F₀ : ℝ → ℝ) {c κ x : ℝ} (hx : 0 < x) :
    scaleShapeCDF F₀ c κ x = F₀ ((x / c) ^ κ) := by
  rw [scaleShapeCDF_def, ite_eq_right (not_le.mpr hx)]

theorem scaleShapeCDF_of_nonpos (F₀ : ℝ → ℝ) {c κ x : ℝ} (hx : x ≤ 0) :
    scaleShapeCDF F₀ c κ x = 0 := by
  rw [scaleShapeCDF_def, ite_eq_left hx]

/-- The scale–shape density `f_{c,κ}(x) = (κ / c) * (x / c) ^ (κ - 1) * f₀((x / c) ^ κ)`
(Eq. (2.2)). -/
@[nolint defsWithUnderscore]
noncomputable def scaleShapePDF (f₀ : ℝ → ℝ) (c κ x : ℝ) : ℝ :=
  (κ / c) * (x / c) ^ (κ - 1) * f₀ ((x / c) ^ κ)

theorem scaleShapePDF_def (f₀ : ℝ → ℝ) (c κ x : ℝ) :
    scaleShapePDF f₀ c κ x = (κ / c) * (x / c) ^ (κ - 1) * f₀ ((x / c) ^ κ) := by
  unfold scaleShapePDF; rfl

/-- Chain-rule derivation of `scaleShapePDF` from `scaleShapeCDF` on `(0, ∞)` (Eq. (2.2)). -/
theorem hasDerivAt_scaleShapeCDF {F₀ f₀ : ℝ → ℝ} {c κ x : ℝ}
    (hc : 0 < c) (hx : 0 < x)
    (hF₀ : HasDerivAt F₀ (f₀ ((x / c) ^ κ)) ((x / c) ^ κ)) :
    HasDerivAt (scaleShapeCDF F₀ c κ) (scaleShapePDF f₀ c κ x) x := by
  have hdiv : HasDerivAt (fun t : ℝ ↦ t / c) (1 / c) x := (hasDerivAt_id x).div_const c
  have hpow : HasDerivAt (fun t : ℝ ↦ (t / c) ^ κ) ((1 / c) * κ * (x / c) ^ (κ - 1)) x :=
    HasDerivAt.rpow_const hdiv (Or.inl (div_pos hx hc).ne')
  have hcomp : HasDerivAt (fun t : ℝ ↦ F₀ ((t / c) ^ κ))
      (f₀ ((x / c) ^ κ) * ((1 / c) * κ * (x / c) ^ (κ - 1))) x :=
    hF₀.comp x hpow
  have hev : scaleShapeCDF F₀ c κ =ᶠ[nhds x] fun t : ℝ ↦ F₀ ((t / c) ^ κ) := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    exact scaleShapeCDF_of_pos F₀ ht
  have hderiv := hcomp.congr_of_eventuallyEq hev
  convert hderiv using 1
  rw [scaleShapePDF_def]
  ring

/-- Algebraic invariance of the standardized argument `(x / c) ^ κ` under the root-type
transformation `y = a * x ^ b⁻¹` and parameter action `(d, η) = (a * c ^ b⁻¹, b * κ)`. -/
theorem standardizedArg_rootTransform {a b c κ y : ℝ}
    (ha : 0 < a) (hb : b ≠ 0) (hc : 0 < c) (hy : 0 < y) :
    ((y / (a * c ^ b⁻¹)) ^ (b * κ)) = (((y / a) ^ b) / c) ^ κ := by
  have hy_a : 0 < y / a := div_pos hy ha
  have hc_b : 0 < c ^ b⁻¹ := rpow_pos_of_pos hc _
  have h1 : y / (a * c ^ b⁻¹) = (y / a) / c ^ b⁻¹ := (div_div y a (c ^ b⁻¹)).symm
  have hnum : (y / a) ^ (b * κ) = ((y / a) ^ b) ^ κ := rpow_mul hy_a.le b κ
  have hden : (c ^ b⁻¹) ^ (b * κ) = c ^ κ := by
    rw [← rpow_mul hc.le b⁻¹ (b * κ), inv_mul_cancel_left₀ hb]
  rw [h1, div_rpow hy_a.le hc_b.le, hnum, hden, div_rpow (rpow_nonneg hy_a.le _) hc.le]

/-- CDF transformation identity `F_{c,κ}((y / a) ^ b) = F_{a c^{1/b}, b κ}(y)` (Eq. (2.1)). -/
theorem scaleShapeCDF_rootTransform (F₀ : ℝ → ℝ) {a b c κ y : ℝ}
    (ha : 0 < a) (hb : b ≠ 0) (hc : 0 < c) (hy : 0 < y) :
    scaleShapeCDF F₀ c κ (invRootTransform a b y) =
      scaleShapeCDF F₀ (a * c ^ b⁻¹) (b * κ) y := by
  rw [scaleShapeCDF_of_pos F₀ (invRootTransform_pos ha hy), scaleShapeCDF_of_pos F₀ hy,
    invRootTransform_def, standardizedArg_rootTransform ha hb hc hy]

private lemma isProbabilityMeasure_map_of_measurable {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hf : Measurable f) : IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ, preimage_univ, measure_univ]⟩

/-- General pushforward CDF formula: if a probability measure `μ` on `ℝ` satisfies `μ (Iic 0) = 0`,
then for `a, b > 0`, `cdf (μ.map (rootTransform a b)) x` equals `0` for `x ≤ 0` and
`cdf μ ((x / a) ^ b)` for `x > 0`. -/
theorem cdf_map_rootTransform_of_measure_Iic_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Iic 0) = 0) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : ℝ) :
    cdf (μ.map (rootTransform a b)) x = if x ≤ 0 then 0 else cdf μ ((x / a) ^ b) := by
  have hm : Measurable (rootTransform a b) := measurable_rootTransform a b
  have hp : IsProbabilityMeasure (μ.map (rootTransform a b)) :=
    isProbabilityMeasure_map_of_measurable hm
  rw [cdf_eq_real, measureReal_def, Measure.map_apply hm measurableSet_Iic]
  split_ifs with hx
  · have hsub : rootTransform a b ⁻¹' Iic x ⊆ Iic 0 := by
      intro t ht
      by_contra ht0
      exact not_lt.mpr (ht.trans hx) (rootTransform_pos ha (not_le.mp ht0))
    rw [measure_mono_null hsub hμ, ENNReal.toReal_zero]
  · have hx_pos : 0 < x := not_le.mp hx
    have hsub_eq : (rootTransform a b ⁻¹' Iic x) \ Iic 0 = Iic ((x / a) ^ b) \ Iic 0 := by
      ext t
      simp only [Set.mem_sdiff, mem_preimage, mem_Iic, not_le]
      constructor
      · rintro ⟨ht_le, ht_pos⟩
        exact ⟨(rootTransform_le_iff_of_pos ha hb ht_pos hx_pos).mp ht_le, ht_pos⟩
      · rintro ⟨ht_le, ht_pos⟩
        exact ⟨(rootTransform_le_iff_of_pos ha hb ht_pos hx_pos).mpr ht_le, ht_pos⟩
    have hmeas_eq : μ (rootTransform a b ⁻¹' Iic x) = μ (Iic ((x / a) ^ b)) := by
      rw [← measure_sdiff_null hμ, hsub_eq, measure_sdiff_null hμ]
    rw [hmeas_eq, ← measureReal_def, ← cdf_eq_real]

/-- Nullity of `(-∞, 0]` under `μ.map (rootTransform a b)` when `μ (Iic 0) = 0` and `a > 0`. -/
theorem map_rootTransform_Iic_zero {μ : Measure ℝ} (hμ : μ (Iic 0) = 0)
    {a : ℝ} (ha : 0 < a) (b : ℝ) :
    (μ.map (rootTransform a b)) (Iic 0) = 0 := by
  rw [Measure.map_apply (measurable_rootTransform a b) measurableSet_Iic]
  apply measure_mono_null _ hμ
  intro t ht
  by_contra ht0
  exact not_lt.mpr ht (rootTransform_pos ha (not_le.mp ht0))

/-- For a probability measure `μ₀` concentrated on `(0, ∞)`, pushing `μ₀` forward by
`rootTransform c κ` (`u ↦ c * u ^ κ⁻¹`) produces a probability measure whose CDF on `(0, ∞)` is
`scaleShapeCDF (cdf μ₀) c κ`. -/
theorem cdf_map_rootTransform_eq_scaleShapeCDF {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    (hμ₀ : μ₀ (Iic 0) = 0) {c κ x : ℝ} (hc : 0 < c) (hκ : 0 < κ) (hx : 0 < x) :
    cdf (μ₀.map (rootTransform c κ)) x = scaleShapeCDF (cdf μ₀) c κ x := by
  rw [cdf_map_rootTransform_of_measure_Iic_zero hμ₀ hc hκ,
    ite_eq_right (not_le.mpr hx), scaleShapeCDF_of_pos _ hx]

/-- Vanishing of the CDF on `(-∞, 0]` for the pushforward of a positive probability measure. -/
theorem cdf_map_rootTransform_of_nonpos {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    (hμ₀ : μ₀ (Iic 0) = 0) {c κ x : ℝ} (hc : 0 < c) (hκ : 0 < κ) (hx : x ≤ 0) :
    cdf (μ₀.map (rootTransform c κ)) x = 0 := by
  rw [cdf_map_rootTransform_of_measure_Iic_zero hμ₀ hc hκ, ite_eq_left hx]

/-- Distribution-preserving property (Eq. (2.1)): pushing `μ₀.map (rootTransform c κ)`
forward by `rootTransform a b` yields `μ₀.map (rootTransform (a * c ^ b⁻¹) (b * κ))`. -/
theorem scaleShapeMeasure_map_rootTransform {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    (hμ₀ : μ₀ (Iic 0) = 0) {a b c κ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hκ : 0 < κ) :
    (μ₀.map (rootTransform c κ)).map (rootTransform a b) =
      μ₀.map (rootTransform (a * c ^ b⁻¹) (b * κ)) := by
  have hp1 : IsProbabilityMeasure (μ₀.map (rootTransform c κ)) :=
    isProbabilityMeasure_map_of_measurable (measurable_rootTransform c κ)
  have hp2 : IsProbabilityMeasure ((μ₀.map (rootTransform c κ)).map (rootTransform a b)) :=
    isProbabilityMeasure_map_of_measurable (measurable_rootTransform a b)
  have hp3 : IsProbabilityMeasure (μ₀.map (rootTransform (a * c ^ b⁻¹) (b * κ))) :=
    isProbabilityMeasure_map_of_measurable (measurable_rootTransform (a * c ^ b⁻¹) (b * κ))
  have hnull1 : (μ₀.map (rootTransform c κ)) (Iic 0) = 0 :=
    map_rootTransform_Iic_zero hμ₀ hc κ
  apply Measure.eq_of_cdf
  ext x
  rw [cdf_map_rootTransform_of_measure_Iic_zero hnull1 ha hb,
    cdf_map_rootTransform_of_measure_Iic_zero hμ₀
      (mul_pos ha (rpow_pos_of_pos hc _)) (mul_pos hb hκ)]
  split_ifs with hx
  · rfl
  · have hx_pos : 0 < x := not_le.mp hx
    rw [cdf_map_rootTransform_eq_scaleShapeCDF hμ₀ hc hκ
        (rpow_pos_of_pos (div_pos hx_pos ha) _),
      ← invRootTransform_def, scaleShapeCDF_rootTransform (cdf μ₀) ha hb.ne' hc hx_pos,
      scaleShapeCDF_of_pos _ hx_pos]

/-- Random-variable `HasLaw` version of Eq. (2.1): if `X` has law
`μ₀.map (rootTransform c κ)`, then `a * X ^ b⁻¹` has law
`μ₀.map (rootTransform (a * c ^ b⁻¹) (b * κ))`. -/
theorem hasLaw_rootTransform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀] (hμ₀ : μ₀ (Iic 0) = 0)
    {X : Ω → ℝ} {a b c κ : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hκ : 0 < κ)
    (hX : HasLaw X (μ₀.map (rootTransform c κ)) P) :
    HasLaw (fun ω ↦ rootTransform a b (X ω))
      (μ₀.map (rootTransform (a * c ^ b⁻¹) (b * κ))) P := by
  have hm := measurable_rootTransform a b
  have hf : HasLaw (rootTransform a b)
      ((μ₀.map (rootTransform c κ)).map (rootTransform a b)) (μ₀.map (rootTransform c κ)) :=
    ⟨hm.aemeasurable, rfl⟩
  have hcomp : HasLaw (rootTransform a b ∘ X)
      ((μ₀.map (rootTransform c κ)).map (rootTransform a b)) P :=
    HasLaw.comp hf hX
  simpa [Function.comp_def, scaleShapeMeasure_map_rootTransform hμ₀ ha hb hc hκ] using hcomp

/-! ### Concrete Distribution Families Satisfying `F_{c,κ}(x) = F₀((x / c) ^ κ)` -/

/-- 1. **Weibull family** (`TauCeti.Probability.weibullMeasure κ c`): on `(0, ∞)`, its CDF is
`scaleShapeCDF (cdf (expMeasure 1)) c κ`. -/
theorem cdf_weibullMeasure_eq_scaleShapeCDF {c κ x : ℝ} (hc : 0 < c) (hκ : 0 < κ) (hx : 0 < x) :
    cdf (TauCeti.Probability.weibullMeasure κ c) x =
      scaleShapeCDF (cdf (expMeasure 1)) c κ x := by
  rw [TauCeti.Probability.cdf_weibullMeasure_eq hκ hc, ite_eq_right (not_le.mpr hx),
    scaleShapeCDF_of_pos _ hx, cdf_expMeasure_eq zero_lt_one,
    ite_eq_left (rpow_nonneg (div_nonneg hx.le hc.le) _), one_mul]

/-- The Weibull density matches `scaleShapePDF (exponentialPDFReal 1) c κ` on `(0, ∞)`. -/
theorem weibullPDFReal_eq_scaleShapePDF {c κ x : ℝ} (hc : 0 < c) (hκ : 0 < κ) (hx : 0 < x) :
    TauCeti.Probability.weibullPDFReal κ c x =
      scaleShapePDF (exponentialPDFReal 1) c κ x := by
  rw [TauCeti.Probability.weibullPDFReal_of_pos hκ hc hx, scaleShapePDF_def,
    exponentialPDFReal, gammaPDFReal,
    ite_eq_left (rpow_nonneg (div_nonneg hx.le hc.le) _),
    Real.Gamma_one, div_one, one_rpow, sub_self, rpow_zero, one_mul, one_mul, one_mul]

/-- The Weibull family is closed under `rootTransform a b`:
`(weibullMeasure κ c).map (rootTransform a b) = weibullMeasure (b * κ) (a * c ^ b⁻¹)`. -/
theorem weibullMeasure_map_rootTransform {a b c κ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hκ : 0 < κ) :
    (TauCeti.Probability.weibullMeasure κ c).map (rootTransform a b) =
      TauCeti.Probability.weibullMeasure (b * κ) (a * c ^ b⁻¹) := by
  have hp1 : IsProbabilityMeasure (TauCeti.Probability.weibullMeasure κ c) :=
    TauCeti.Probability.isProbabilityMeasure_weibullMeasure hκ hc
  have hp2 : IsProbabilityMeasure
      ((TauCeti.Probability.weibullMeasure κ c).map (rootTransform a b)) :=
    isProbabilityMeasure_map_of_measurable (measurable_rootTransform a b)
  have hp3 : IsProbabilityMeasure
      (TauCeti.Probability.weibullMeasure (b * κ) (a * c ^ b⁻¹)) :=
    TauCeti.Probability.isProbabilityMeasure_weibullMeasure
      (mul_pos hb hκ) (mul_pos ha (rpow_pos_of_pos hc _))
  apply Measure.eq_of_cdf
  ext x
  rw [cdf_map_rootTransform_of_measure_Iic_zero (TauCeti.Probability.weibullMeasure_Iic_zero κ c)
    ha hb]
  split_ifs with hx
  · rw [TauCeti.Probability.cdf_weibullMeasure_eq
      (mul_pos hb hκ) (mul_pos ha (rpow_pos_of_pos hc _)), ite_eq_left hx]
  · have hx_pos : 0 < x := not_le.mp hx
    rw [cdf_weibullMeasure_eq_scaleShapeCDF hc hκ (rpow_pos_of_pos (div_pos hx_pos ha) _),
      ← invRootTransform_def, scaleShapeCDF_rootTransform (cdf (expMeasure 1)) ha hb.ne' hc hx_pos,
      ← cdf_weibullMeasure_eq_scaleShapeCDF
        (mul_pos ha (rpow_pos_of_pos hc _)) (mul_pos hb hκ) hx_pos]

/-- 2. **Pareto type I family** (`ProbabilityTheory.paretoMeasure c κ`): on `(0, ∞)`, its CDF is
`scaleShapeCDF (cdf (ProbabilityTheory.paretoMeasure 1 1)) c κ`. -/
theorem cdf_paretoMeasure_eq_scaleShapeCDF {c κ x : ℝ} (hc : 0 < c) (hκ : 0 < κ) (hx : 0 < x) :
    cdf (paretoMeasure c κ) x =
      scaleShapeCDF (cdf (paretoMeasure 1 1)) c κ x := by
  rw [TauCeti.Probability.cdf_paretoMeasure_eq hc hκ, scaleShapeCDF_of_pos _ hx,
    TauCeti.Probability.cdf_paretoMeasure_eq zero_lt_one zero_lt_one]
  have hlt_iff : x < c ↔ (x / c) ^ κ < 1 := by
    rw [← one_rpow κ]
    exact ⟨fun h ↦ rpow_lt_rpow (div_nonneg hx.le hc.le) ((div_lt_one hc).mpr h) hκ,
      fun h ↦ (div_lt_one hc).mp ((rpow_lt_rpow_iff (div_nonneg hx.le hc.le) zero_le_one hκ).mp h)⟩
  by_cases hxc : x < c
  · rw [ite_eq_left hxc, ite_eq_left (hlt_iff.mp hxc)]
  · rw [ite_eq_right hxc, ite_eq_right (mt hlt_iff.mpr hxc), rpow_one, one_div,
      div_rpow hx.le hc.le, div_rpow hc.le hx.le, inv_div]

/-- The Pareto type I family is closed under `rootTransform a b`:
`(paretoMeasure c κ).map (rootTransform a b) = paretoMeasure (a * c ^ b⁻¹) (b * κ)`. -/
theorem paretoMeasure_map_rootTransform {a b c κ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hκ : 0 < κ) :
    (paretoMeasure c κ).map (rootTransform a b) =
      paretoMeasure (a * c ^ b⁻¹) (b * κ) := by
  have hp1 : IsProbabilityMeasure (paretoMeasure c κ) :=
    isProbabilityMeasure_paretoMeasure hc hκ
  have hp2 : IsProbabilityMeasure ((paretoMeasure c κ).map (rootTransform a b)) :=
    isProbabilityMeasure_map_of_measurable (measurable_rootTransform a b)
  have hp3 : IsProbabilityMeasure (paretoMeasure (a * c ^ b⁻¹) (b * κ)) :=
    isProbabilityMeasure_paretoMeasure (mul_pos ha (rpow_pos_of_pos hc _)) (mul_pos hb hκ)
  have hnull0 : (paretoMeasure c κ) (Iic 0) = 0 :=
    measure_mono_null (fun t (ht : t ≤ 0) ↦ not_le.mpr (ht.trans_lt hc))
      (ae_iff.mp (TauCeti.Probability.ae_paretoMeasure_mem_Ici c κ))
  apply Measure.eq_of_cdf
  ext x
  rw [cdf_map_rootTransform_of_measure_Iic_zero hnull0 ha hb]
  split_ifs with hx
  · rw [TauCeti.Probability.cdf_paretoMeasure_eq
      (mul_pos ha (rpow_pos_of_pos hc _)) (mul_pos hb hκ),
      ite_eq_left (hx.trans_lt (mul_pos ha (rpow_pos_of_pos hc _)))]
  · have hx_pos : 0 < x := not_le.mp hx
    rw [cdf_paretoMeasure_eq_scaleShapeCDF hc hκ (rpow_pos_of_pos (div_pos hx_pos ha) _),
      ← invRootTransform_def,
      scaleShapeCDF_rootTransform (cdf (paretoMeasure 1 1)) ha hb.ne' hc hx_pos,
      ← cdf_paretoMeasure_eq_scaleShapeCDF
        (mul_pos ha (rpow_pos_of_pos hc _)) (mul_pos hb hκ) hx_pos]

/-- 3. **Fréchet family** (`ProbabilityTheory.frechetScaleMeasure κ c`): on `(0, ∞)`, its CDF is
`scaleShapeCDF (cdf (ProbabilityTheory.frechetScaleMeasure 1 1)) c κ`. -/
theorem cdf_frechetScaleMeasure_eq_scaleShapeCDF {c κ x : ℝ}
    (hc : 0 < c) (hκ : 0 < κ) (hx : 0 < x) :
    cdf (frechetScaleMeasure κ c) x =
      scaleShapeCDF (cdf (frechetScaleMeasure 1 1)) c κ x := by
  have hpow_pos : 0 < (x / c) ^ κ := rpow_pos_of_pos (div_pos hx hc) _
  rw [cdf_frechetScaleMeasure_of_pos hκ hc hx, scaleShapeCDF_of_pos _ hx,
    cdf_frechetScaleMeasure_of_pos zero_lt_one zero_lt_one hpow_pos,
    div_one, ← rpow_mul (div_nonneg hx.le hc.le), mul_neg_one]

/-- The Fréchet family is closed under `rootTransform a b`:
`(frechetScaleMeasure κ c).map (rootTransform a b) = frechetScaleMeasure (b * κ) (a * c ^ b⁻¹)`. -/
theorem frechetScaleMeasure_map_rootTransform {a b c κ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hκ : 0 < κ) :
    (frechetScaleMeasure κ c).map (rootTransform a b) =
      frechetScaleMeasure (b * κ) (a * c ^ b⁻¹) := by
  have hp1 : IsProbabilityMeasure (frechetScaleMeasure κ c) :=
    isProbabilityMeasure_frechetScaleMeasure hκ hc
  have hp2 : IsProbabilityMeasure ((frechetScaleMeasure κ c).map (rootTransform a b)) :=
    isProbabilityMeasure_map_of_measurable (measurable_rootTransform a b)
  have hp3 : IsProbabilityMeasure (frechetScaleMeasure (b * κ) (a * c ^ b⁻¹)) :=
    isProbabilityMeasure_frechetScaleMeasure (mul_pos hb hκ) (mul_pos ha (rpow_pos_of_pos hc _))
  apply Measure.eq_of_cdf
  ext x
  rw [cdf_map_rootTransform_of_measure_Iic_zero (frechetScaleMeasure_Iic_zero κ c) ha hb]
  split_ifs with hx
  · rw [cdf_frechetScaleMeasure_of_nonpos (mul_pos hb hκ) (mul_pos ha (rpow_pos_of_pos hc _)) hx]
  · have hx_pos : 0 < x := not_le.mp hx
    rw [cdf_frechetScaleMeasure_eq_scaleShapeCDF hc hκ (rpow_pos_of_pos (div_pos hx_pos ha) _),
      ← invRootTransform_def,
      scaleShapeCDF_rootTransform (cdf (frechetScaleMeasure 1 1)) ha hb.ne' hc hx_pos,
      ← cdf_frechetScaleMeasure_eq_scaleShapeCDF
        (mul_pos ha (rpow_pos_of_pos hc _)) (mul_pos hb hκ) hx_pos]

/-- 4. **Burr type XII kernel distribution function** `F₀(x) = 1 - (1 + x) ^ (-ξ)` on `(0, ∞)`. -/
@[nolint defsWithUnderscore]
noncomputable def burrXIIKernelCDF (ξ x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else 1 - (1 + x) ^ (-ξ)

/-- The Burr type XII distribution function `F_{c,κ,ξ}(x) = 1 - (1 + (x / c) ^ κ) ^ (-ξ)` for
`x > 0` (and `0` for `x ≤ 0`). -/
@[nolint defsWithUnderscore]
noncomputable def burrXIICDF (c κ ξ x : ℝ) : ℝ :=
  scaleShapeCDF (burrXIIKernelCDF ξ) c κ x

theorem burrXIICDF_of_nonpos {c κ ξ x : ℝ} (hx : x ≤ 0) :
    burrXIICDF c κ ξ x = 0 :=
  scaleShapeCDF_of_nonpos (burrXIIKernelCDF ξ) hx

theorem burrXIICDF_of_pos {c κ ξ x : ℝ} (hc : 0 < c) (hx : 0 < x) :
    burrXIICDF c κ ξ x = 1 - (1 + (x / c) ^ κ) ^ (-ξ) := by
  rw [burrXIICDF, scaleShapeCDF_of_pos _ hx, burrXIIKernelCDF,
    ite_eq_right (not_le.mpr (rpow_pos_of_pos (div_pos hx hc) _))]

/-- Burr type XII CDF transformation `(c, κ, ξ) ↦ (a * c ^ b⁻¹, b * κ, ξ)` under
`invRootTransform`. -/
theorem burrXIICDF_rootTransform {a b c κ ξ y : ℝ}
    (ha : 0 < a) (hb : b ≠ 0) (hc : 0 < c) (hy : 0 < y) :
    burrXIICDF c κ ξ (invRootTransform a b y) =
      burrXIICDF (a * c ^ b⁻¹) (b * κ) ξ y :=
  scaleShapeCDF_rootTransform (burrXIIKernelCDF ξ) ha hb hc hy

/-- 5. **Exponentiated Weibull kernel distribution function** `F₀(x) = (1 - exp (-x)) ^ ξ` on
`(0, ∞)`. -/
@[nolint defsWithUnderscore]
noncomputable def expWeibullKernelCDF (ξ x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else (1 - Real.exp (-x)) ^ ξ

/-- The exponentiated Weibull distribution function
`F_{c,κ,ξ}(x) = (1 - exp (-(x / c) ^ κ)) ^ ξ` for `x > 0` (and `0` for `x ≤ 0`). -/
@[nolint defsWithUnderscore]
noncomputable def expWeibullCDF (c κ ξ x : ℝ) : ℝ :=
  scaleShapeCDF (expWeibullKernelCDF ξ) c κ x

theorem expWeibullCDF_of_nonpos {c κ ξ x : ℝ} (hx : x ≤ 0) :
    expWeibullCDF c κ ξ x = 0 :=
  scaleShapeCDF_of_nonpos (expWeibullKernelCDF ξ) hx

theorem expWeibullCDF_of_pos {c κ ξ x : ℝ} (hc : 0 < c) (hx : 0 < x) :
    expWeibullCDF c κ ξ x = (1 - Real.exp (-((x / c) ^ κ))) ^ ξ := by
  rw [expWeibullCDF, scaleShapeCDF_of_pos _ hx, expWeibullKernelCDF,
    ite_eq_right (not_le.mpr (rpow_pos_of_pos (div_pos hx hc) _))]

/-- Exponentiated Weibull CDF transformation `(c, κ, ξ) ↦ (a * c ^ b⁻¹, b * κ, ξ)`. -/
theorem expWeibullCDF_rootTransform {a b c κ ξ y : ℝ}
    (ha : 0 < a) (hb : b ≠ 0) (hc : 0 < c) (hy : 0 < y) :
    expWeibullCDF c κ ξ (invRootTransform a b y) =
      expWeibullCDF (a * c ^ b⁻¹) (b * κ) ξ y :=
  scaleShapeCDF_rootTransform (expWeibullKernelCDF ξ) ha hb hc hy

/-- 6. **Generalized gamma kernel density** (Eq. (2.2) with `f₀(x) = Γ(ξ)⁻¹ x^{ξ - 1} e^{-x}`):
matches `ProbabilityTheory.gammaPDFReal ξ 1 x` on `(0, ∞)`. -/
theorem generalizedGammaKernelPDF_eq {ξ x : ℝ} (hx : 0 < x) :
    gammaPDFReal ξ 1 x = (Real.Gamma ξ)⁻¹ * x ^ (ξ - 1) * Real.exp (-x) := by
  rw [gammaPDFReal, ite_eq_left hx.le, one_rpow, one_div, one_mul]

/-- The generalized gamma law (`TauCeti.Probability.generalizedGammaMeasure ξ κ c`) is preserved
under `rootTransform a b`, mapping `(c, κ, ξ)` to `(a * c ^ b⁻¹, b * κ, ξ)`. -/
theorem generalizedGammaMeasure_map_rootTransform {ξ a b c κ : ℝ}
    (hξ : 0 < ξ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hκ : 0 < κ) :
    (TauCeti.Probability.generalizedGammaMeasure ξ κ c).map (rootTransform a b) =
      TauCeti.Probability.generalizedGammaMeasure ξ (b * κ) (a * c ^ b⁻¹) := by
  have hm := measurable_rootTransform a b
  have hm_c : Measurable (fun u : ℝ ↦ c * u ^ κ⁻¹) :=
    measurable_const.mul (measurable_id.pow_const κ⁻¹)
  rw [TauCeti.Probability.generalizedGammaMeasure_of_valid hξ hκ.ne' hc,
    TauCeti.Probability.generalizedGammaMeasure_of_valid hξ (mul_pos hb hκ).ne'
      (mul_pos ha (rpow_pos_of_pos hc _)),
    Measure.map_map hm hm_c]
  have hae : ∀ᵐ u ∂gammaMeasure ξ 1, 0 < u := by
    rw [ae_iff]
    change (gammaMeasure ξ 1) (Ioi 0)ᶜ = 0
    rw [gammaMeasure, withDensity_apply _ measurableSet_Ioi.compl]
    have hsplit : (Ioi (0 : ℝ))ᶜ = Iio 0 ∪ {0} := by
      ext u; simp [le_iff_lt_or_eq]
    have h1 : ∫⁻ u in Iio 0, gammaPDF ξ 1 u = 0 :=
      (setLIntegral_congr_fun measurableSet_Iio fun u hu ↦ gammaPDF_of_neg hu).trans
        (lintegral_zero_fun (μ := volume.restrict (Iio 0)))
    have h2 : ∫⁻ u in ({0} : Set ℝ), gammaPDF ξ 1 u = 0 :=
      setLIntegral_measure_zero _ _ (measure_singleton 0)
    rw [hsplit]
    refine le_antisymm ?_ bot_le
    calc
      ∫⁻ u in Iio 0 ∪ {0}, gammaPDF ξ 1 u
        ≤ ∫⁻ u, gammaPDF ξ 1 u ∂(volume.restrict (Iio 0) + volume.restrict {0}) :=
          lintegral_mono' (Measure.restrict_union_le _ _) le_rfl
      _ = (∫⁻ u in Iio 0, gammaPDF ξ 1 u) + ∫⁻ u in ({0} : Set ℝ), gammaPDF ξ 1 u :=
          lintegral_add_measure _ _ _
      _ = 0 := by rw [h1, h2, add_zero]
  apply Measure.map_congr
  filter_upwards [hae] with u hu
  change rootTransform a b (c * u ^ κ⁻¹) = a * c ^ b⁻¹ * u ^ (b * κ)⁻¹
  rw [← rootTransform_def c κ u, ← rootTransform_def (a * c ^ b⁻¹) (b * κ) u, mul_comm b κ]
  exact rootTransform_comp hc hu

end Papers.arxiv_2307_03429
