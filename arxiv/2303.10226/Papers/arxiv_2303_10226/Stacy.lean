module

/- Source paper attribution (adapted work):
   Adapted from: Pavlina K. Jordanova, Mladen Savov, Assen Tchorbadjieff, and Milan Stehlík,
   "Mixed Poisson process with Stacy mixing variable - Working version",
   arXiv:2303.10226 (v1), https://arxiv.org/abs/2303.10226.
   Copyright (c) 2023 Pavlina K. Jordanova, Mladen Savov, Assen Tchorbadjieff, Milan Stehlík,
   licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
   https://creativecommons.org/licenses/by/4.0/
   https://creativecommons.org/licenses/by/4.0/legalcode
   Disclaimer of warranties: provided "as-is" without warranties of any kind (CC BY 4.0, Sec. 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors or licensors is implied.
-/

public import PaperLib.Analysis.SpecialFunctions.KratzelFunction.Basic
public import PaperLib.Analysis.SpecialFunctions.KratzelFunction.MellinLaplace
public import TauCeti.Probability.Distributions.GeneralizedGamma.PDF
public import TauCeti.Probability.Distributions.GeneralizedGamma.Relations
public import TauCeti.Probability.Distributions.GeneralizedGamma.Transforms

/-!
# Stacy Distribution, Transformations, Moments, CDF, and Krätzel Laplace–Stieltjes Transform

Formalization of Section 1 (*Description of the Model and Preliminaries*) of Jordanova, Savov,
Tchorbadjieff, and Stehlík, *Mixed Poisson process with Stacy mixing variable - Working version*
(`arXiv:2303.10226v1`).

For shape parameter `α > 0`, reciprocal-scale parameter `β > 0`, and nonzero power parameter
`c ≠ 0`, the Stacy distribution `Stacy(α, β; c)` has probability density function
`P_ξ(x) = |c| * β^(c * α) / Γ(α) * x^(c * α - 1) * exp (-((β * x)^c))` on `(0, ∞)`, coinciding
with `TauCeti.Probability.generalizedGammaMeasure α c β⁻¹`. This module develops its measure and
density interfaces, closure under power transformations and positive/negative scaling, exact
equivalence with powers of Gamma random variables, Weibull (`c > 0`) and Fréchet (`c < 0`)
specializations at `α = 1`, sharp raw real-power moment convergence and closed-form evaluation
(together with divergence outside `-α < δ / c`), cumulative distribution function formulas in
terms of the lower incomplete Gamma function `γ(s, x)`, and Laplace–Stieltjes transform in terms
of Krätzel's integral function `Z_{-c}^{-c * α}(t / β)`.

## Main declarations

* `Papers.«arxiv-2303.10226».stacyPDFReal`, `Papers.«arxiv-2303.10226».stacyPDFReal_def`,
  `Papers.«arxiv-2303.10226».stacyPDFReal_of_pos`,
  `Papers.«arxiv-2303.10226».stacyPDFReal_of_nonpos`,
  `Papers.«arxiv-2303.10226».stacyPDFReal_of_not_valid`,
  `Papers.«arxiv-2303.10226».stacyPDFReal_nonneg`,
  `Papers.«arxiv-2303.10226».measurable_stacyPDFReal`, `Papers.«arxiv-2303.10226».stacyPDF`,
  `Papers.«arxiv-2303.10226».stacyPDF_def`, `Papers.«arxiv-2303.10226».stacyMeasure`,
  `Papers.«arxiv-2303.10226».stacyMeasure_def`: Stacy density and measure on `ℝ`.
* `Papers.«arxiv-2303.10226».stacyPDFReal_eq_generalizedGammaPDFReal`,
  `Papers.«arxiv-2303.10226».stacyPDF_eq_generalizedGammaPDF`,
  `Papers.«arxiv-2303.10226».stacyMeasure_eq_withDensity`,
  `Papers.«arxiv-2303.10226».isProbabilityMeasure_stacyMeasure`,
  `Papers.«arxiv-2303.10226».ae_pos_stacyMeasure`,
  `Papers.«arxiv-2303.10226».hasPDF_of_hasLaw_stacyMeasure`,
  `Papers.«arxiv-2303.10226».pdf_eq_stacyPDF_of_hasLaw_stacyMeasure`: generalized Gamma bridge,
  `withDensity` presentation, atomlessness (`NullSingletonClass`), and `HasPDF` / `pdf` API.
* `Papers.«arxiv-2303.10226».stacyMeasure_map_rpow`,
  `Papers.«arxiv-2303.10226».hasLaw_rpow_of_hasLaw_stacyMeasure`,
  `Papers.«arxiv-2303.10226».stacyMeasure_map_const_mul`,
  `Papers.«arxiv-2303.10226».hasLaw_const_mul_of_hasLaw_stacyMeasure`,
  `Papers.«arxiv-2303.10226».ae_neg_const_mul_of_hasLaw_stacyMeasure`,
  `Papers.«arxiv-2303.10226».stacyMeasure_map_const_mul_of_neg`: power transformations and positive
  /
  negative scaling laws.
* `Papers.«arxiv-2303.10226».stacyMeasure_one_right`,
  `Papers.«arxiv-2303.10226».stacyMeasure_eq_map_gammaMeasure`,
  `Papers.«arxiv-2303.10226».stacyMeasure_map_rpow_self`,
  `Papers.«arxiv-2303.10226».hasLaw_rpow_one_div_stacyMeasure_iff`,
  `Papers.«arxiv-2303.10226».hasLaw_stacyMeasure_iff_hasLaw_rpow_gammaMeasure`,
  `Papers.«arxiv-2303.10226».hasLaw_stacyMeasure_iff_exists_gammaMeasure`,
  `Papers.«arxiv-2303.10226».stacyMeasure_one_left_eq_weibullMeasure`,
  `Papers.«arxiv-2303.10226».stacyMeasure_one_left_eq_frechet`,
  `Papers.«arxiv-2303.10226».cdf_stacyMeasure_one_left_of_neg`: Gamma characterization and Weibull /
  Fréchet specializations at `α = 1`.
* `Papers.«arxiv-2303.10226».integrable_rpow_stacyMeasure_iff`,
  `Papers.«arxiv-2303.10226».integrable_rpow_of_hasLaw_stacyMeasure_iff`,
  `Papers.«arxiv-2303.10226».integral_rpow_stacyMeasure`,
  `Papers.«arxiv-2303.10226».integral_rpow_of_hasLaw_stacyMeasure`,
  `Papers.«arxiv-2303.10226».lintegral_rpow_stacyMeasure_eq_top`,
  `Papers.«arxiv-2303.10226».lintegral_rpow_eq_top_of_hasLaw_stacyMeasure`: sharp real-power moment
  criterion, closed-form Gamma ratio, and divergence outside `-α < δ / c`.
* `Papers.«arxiv-2303.10226».measureReal_lt_eq_cdf_stacyMeasure`,
  `Papers.«arxiv-2303.10226».cdf_stacyMeasure_eq`,
  `Papers.«arxiv-2303.10226».measureReal_lt_of_hasLaw_stacyMeasure_of_pos`,
  `Papers.«arxiv-2303.10226».measureReal_lt_of_hasLaw_stacyMeasure_of_neg`,
  `Papers.«arxiv-2303.10226».measureReal_lt_of_hasLaw_stacyMeasure_of_nonpos`,
  `Papers.«arxiv-2303.10226».measureReal_le_zero_of_hasLaw_stacyMeasure`: cumulative distribution
  function
  via `TauCeti.lowerIncompleteGamma`.
* `Papers.«arxiv-2303.10226».stacy_laplace_integral_eq_kratzel`,
  `Papers.«arxiv-2303.10226».integrable_exp_neg_mul_stacyMeasure`,
  `Papers.«arxiv-2303.10226».integral_exp_neg_mul_stacyMeasure`,
  `Papers.«arxiv-2303.10226».integral_exp_neg_mul_stacyMeasure_of_nonneg`,
  `Papers.«arxiv-2303.10226».integrable_exp_neg_mul_of_hasLaw_stacyMeasure`,
  `Papers.«arxiv-2303.10226».integral_exp_neg_mul_of_hasLaw_stacyMeasure`,
  `Papers.«arxiv-2303.10226».integral_exp_neg_mul_of_hasLaw_stacyMeasure_of_nonneg`:
  Laplace–Stieltjes
  transform via `Real.kratzel`.

## Source correspondence

* `arXiv_2023.tex` (`arXiv:2303.10226v1`, Section 1, lines 33–91):
  - `\label{pdfStacy}` (lines 36–39): `Papers.«arxiv-2303.10226».stacyPDFReal`,
    `Papers.«arxiv-2303.10226».stacyPDF`, `Papers.«arxiv-2303.10226».stacyMeasure`,
    `Papers.«arxiv-2303.10226».stacyPDFReal_eq_generalizedGammaPDFReal`,
    `Papers.«arxiv-2303.10226».stacyMeasure_eq_withDensity`,
    `Papers.«arxiv-2303.10226».isProbabilityMeasure_stacyMeasure`,
    `Papers.«arxiv-2303.10226».hasPDF_of_hasLaw_stacyMeasure`,
    `Papers.«arxiv-2303.10226».pdf_eq_stacyPDF_of_hasLaw_stacyMeasure`.
  - Power transformation, scaling, `\label{StacyGamma}`, and Weibull / Fréchet cases (lines 39–52):
    `Papers.«arxiv-2303.10226».stacyMeasure_map_rpow`,
    `Papers.«arxiv-2303.10226».hasLaw_rpow_of_hasLaw_stacyMeasure`,
    `Papers.«arxiv-2303.10226».stacyMeasure_map_const_mul`,
    `Papers.«arxiv-2303.10226».hasLaw_const_mul_of_hasLaw_stacyMeasure`,
    `Papers.«arxiv-2303.10226».ae_neg_const_mul_of_hasLaw_stacyMeasure`,
    `Papers.«arxiv-2303.10226».stacyMeasure_map_const_mul_of_neg`,
    `Papers.«arxiv-2303.10226».stacyMeasure_one_right`,
    `Papers.«arxiv-2303.10226».stacyMeasure_eq_map_gammaMeasure`,
    `Papers.«arxiv-2303.10226».stacyMeasure_map_rpow_self`,
    `Papers.«arxiv-2303.10226».hasLaw_rpow_one_div_stacyMeasure_iff`,
    `Papers.«arxiv-2303.10226».hasLaw_stacyMeasure_iff_hasLaw_rpow_gammaMeasure`,
    `Papers.«arxiv-2303.10226».hasLaw_stacyMeasure_iff_exists_gammaMeasure`,
    `Papers.«arxiv-2303.10226».stacyMeasure_one_left_eq_weibullMeasure`,
    `Papers.«arxiv-2303.10226».stacyMeasure_one_left_eq_frechet`,
    `Papers.«arxiv-2303.10226».cdf_stacyMeasure_one_left_of_neg`.
  - `\label{moments}` (lines 53–57): `Papers.«arxiv-2303.10226».integrable_rpow_stacyMeasure_iff`,
    `Papers.«arxiv-2303.10226».integrable_rpow_of_hasLaw_stacyMeasure_iff`,
    `Papers.«arxiv-2303.10226».integral_rpow_stacyMeasure`,
    `Papers.«arxiv-2303.10226».integral_rpow_of_hasLaw_stacyMeasure`,
    `Papers.«arxiv-2303.10226».lintegral_rpow_stacyMeasure_eq_top`,
    `Papers.«arxiv-2303.10226».lintegral_rpow_eq_top_of_hasLaw_stacyMeasure`.
  - `\label{cdf}` (lines 58–65): `Papers.«arxiv-2303.10226».measureReal_lt_eq_cdf_stacyMeasure`,
    `Papers.«arxiv-2303.10226».cdf_stacyMeasure_eq`,
    `Papers.«arxiv-2303.10226».measureReal_lt_of_hasLaw_stacyMeasure_of_pos`,
    `Papers.«arxiv-2303.10226».measureReal_lt_of_hasLaw_stacyMeasure_of_neg`,
    `Papers.«arxiv-2303.10226».measureReal_lt_of_hasLaw_stacyMeasure_of_nonpos`,
    `Papers.«arxiv-2303.10226».measureReal_le_zero_of_hasLaw_stacyMeasure`.
  - `\label{Kratzel}` (lines 69–81): `Complex.kratzel`, `Real.kratzel`,
    `Complex.kratzel_eq_integral_inv`, `Real.kratzel_eq_integral_inv`,
    `Complex.kratzelIntegrable_iff_of_pos`, `Real.kratzelIntegrable_iff_of_pos`,
    `Real.kratzel_zero`, `Complex.kratzel_zero_left`, `Complex.kratzel_neg_one_left` (imported from
    `PaperLib.Analysis.SpecialFunctions.KratzelFunction.Basic` and
    `PaperLib.Analysis.SpecialFunctions.KratzelFunction.MellinLaplace`).
  - `\label{StacyMGF}` (lines 83–86): `Papers.«arxiv-2303.10226».stacy_laplace_integral_eq_kratzel`,
    `Papers.«arxiv-2303.10226».integrable_exp_neg_mul_stacyMeasure`,
    `Papers.«arxiv-2303.10226».integral_exp_neg_mul_stacyMeasure`,
    `Papers.«arxiv-2303.10226».integral_exp_neg_mul_stacyMeasure_of_nonneg`,
    `Papers.«arxiv-2303.10226».integrable_exp_neg_mul_of_hasLaw_stacyMeasure`,
    `Papers.«arxiv-2303.10226».integral_exp_neg_mul_of_hasLaw_stacyMeasure`,
    `Papers.«arxiv-2303.10226».integral_exp_neg_mul_of_hasLaw_stacyMeasure_of_nonneg`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2303_10226

open ProbabilityTheory

/-! ### 1. Stacy probability density function and measure -/

/-- Real-valued probability density function of the Stacy distribution `Stacy(α, β; c)`:
`P_ξ(x) = |c| * β^(c * α) / Γ(α) * x^(c * α - 1) * exp (-((β * x)^c))` for `0 < α`, `0 < β`,
`c ≠ 0`, and `0 < x`, extended by `0` outside its support and valid parameter domain. -/
@[pp_nodot]
def stacyPDFReal (α β c x : ℝ) : ℝ :=
  if 0 < α ∧ 0 < β ∧ c ≠ 0 ∧ 0 < x then
    |c| * β ^ (c * α) / Real.Gamma α * x ^ (c * α - 1) * Real.exp (-((β * x) ^ c))
  else 0

/-- Unfolds `Papers.«arxiv-2303.10226».stacyPDFReal` to its piecewise formula. -/
theorem stacyPDFReal_def (α β c x : ℝ) :
    stacyPDFReal α β c x =
      if 0 < α ∧ 0 < β ∧ c ≠ 0 ∧ 0 < x then
        |c| * β ^ (c * α) / Real.Gamma α * x ^ (c * α - 1) * Real.exp (-((β * x) ^ c))
      else 0 := by rfl

/-- Closed-form Stacy density at valid parameters and positive argument `0 < x`. -/
@[simp, grind =]
theorem stacyPDFReal_of_pos {α β c x : ℝ} (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0) (hx : 0 < x) :
    stacyPDFReal α β c x =
      |c| * β ^ (c * α) / Real.Gamma α * x ^ (c * α - 1) * Real.exp (-((β * x) ^ c)) := by
  simp [stacyPDFReal_def, hα, hβ, hc, hx]

/-- `Papers.«arxiv-2303.10226».stacyPDFReal` vanishes on `(-∞, 0]`. -/
@[simp, grind =]
theorem stacyPDFReal_of_nonpos {α β c x : ℝ} (hx : x ≤ 0) : stacyPDFReal α β c x = 0 := by
  simp [stacyPDFReal_def, not_lt.mpr hx]

/-- `Papers.«arxiv-2303.10226».stacyPDFReal` vanishes outside the valid parameter domain
`0 < α ∧ 0 < β ∧ c ≠ 0`. -/
@[simp, grind =]
theorem stacyPDFReal_of_not_valid {α β c : ℝ} (h : ¬ (0 < α ∧ 0 < β ∧ c ≠ 0)) (x : ℝ) :
    stacyPDFReal α β c x = 0 := by
  rw [stacyPDFReal_def]
  split_ifs with hx
  · exact (h ⟨hx.1, hx.2.1, hx.2.2.1⟩).elim
  · rfl

/-- Exact identification of `Papers.«arxiv-2303.10226».stacyPDFReal α β c x` with
`TauCeti.Probability.generalizedGammaPDFReal α c β⁻¹ x` for all real arguments and parameters. -/
theorem stacyPDFReal_eq_generalizedGammaPDFReal (α β c x : ℝ) :
    stacyPDFReal α β c x = TauCeti.Probability.generalizedGammaPDFReal α c β⁻¹ x := by
  by_cases hval : 0 < α ∧ 0 < β ∧ c ≠ 0
  · obtain ⟨hα, hβ, hc⟩ := hval
    have hs : 0 < β⁻¹ := inv_pos.mpr hβ
    by_cases hx : 0 < x
    · rw [stacyPDFReal_of_pos hα hβ hc hx,
        TauCeti.Probability.generalizedGammaPDFReal_of_pos hα hc hs hx,
        div_inv_eq_mul, mul_comm x β, mul_comm α c, Real.mul_rpow hβ.le hx.le (z := c * α - 1)]
      have hbpow : β ^ (c * α) = β * β ^ (c * α - 1) := by
        calc β ^ (c * α)
            = β ^ (1 + (c * α - 1)) := by congr 1; ring
          _ = β * β ^ (c * α - 1) := by rw [Real.rpow_add hβ, Real.rpow_one]
      rw [hbpow]
      field_simp [hβ.ne', (Real.Gamma_pos_of_pos hα).ne']
    · rw [stacyPDFReal_of_nonpos (le_of_not_gt hx),
        TauCeti.Probability.generalizedGammaPDFReal_of_nonpos (le_of_not_gt hx)]
  · have hval' : ¬ (0 < α ∧ c ≠ 0 ∧ 0 < β⁻¹) := by
      intro ⟨hα, hc, hs⟩
      exact hval ⟨hα, inv_pos.mp hs, hc⟩
    rw [stacyPDFReal_of_not_valid hval,
      TauCeti.Probability.generalizedGammaPDFReal_of_not_valid hval']

/-- `Papers.«arxiv-2303.10226».stacyPDFReal` is nonnegative everywhere. -/
theorem stacyPDFReal_nonneg (α β c x : ℝ) : 0 ≤ stacyPDFReal α β c x := by
  rw [stacyPDFReal_eq_generalizedGammaPDFReal]
  exact TauCeti.Probability.generalizedGammaPDFReal_nonneg α c β⁻¹ x

/-- Measurability of `x ↦ Papers.«arxiv-2303.10226».stacyPDFReal α β c x`. -/
@[fun_prop]
theorem measurable_stacyPDFReal (α β c : ℝ) : Measurable (stacyPDFReal α β c) := by
  have heq : stacyPDFReal α β c = TauCeti.Probability.generalizedGammaPDFReal α c β⁻¹ :=
    funext (stacyPDFReal_eq_generalizedGammaPDFReal α β c)
  rw [heq]
  exact TauCeti.Probability.measurable_generalizedGammaPDFReal α c β⁻¹

/-- Extended nonnegative density `ENNReal.ofReal (stacyPDFReal α β c x)` of `Stacy(α, β; c)`. -/
@[pp_nodot]
def stacyPDF (α β c x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (stacyPDFReal α β c x)

/-- Unfolds `Papers.«arxiv-2303.10226».stacyPDF` to `ENNReal.ofReal (stacyPDFReal α β c x)`. -/
theorem stacyPDF_def (α β c x : ℝ) :
    stacyPDF α β c x = ENNReal.ofReal (stacyPDFReal α β c x) := by rfl

/-- Exact identification of `Papers.«arxiv-2303.10226».stacyPDF α β c x` with
`TauCeti.Probability.generalizedGammaPDF α c β⁻¹ x`. -/
theorem stacyPDF_eq_generalizedGammaPDF (α β c x : ℝ) :
    stacyPDF α β c x = TauCeti.Probability.generalizedGammaPDF α c β⁻¹ x := by
  rw [stacyPDF_def, TauCeti.Probability.generalizedGammaPDF_eq_ofReal,
    stacyPDFReal_eq_generalizedGammaPDFReal]

/-- Measurability of `x ↦ Papers.«arxiv-2303.10226».stacyPDF α β c x`. -/
@[fun_prop]
theorem measurable_stacyPDF (α β c : ℝ) : Measurable (stacyPDF α β c) :=
  (measurable_stacyPDFReal α β c).ennreal_ofReal

/-- Probability measure of the Stacy distribution `Stacy(α, β; c)` on `ℝ`, defined as the
generalized Gamma measure `TauCeti.Probability.generalizedGammaMeasure α c β⁻¹`. -/
@[pp_nodot]
def stacyMeasure (α β c : ℝ) : Measure ℝ :=
  TauCeti.Probability.generalizedGammaMeasure α c β⁻¹

/-- Unfolds `Papers.«arxiv-2303.10226».stacyMeasure` to
`TauCeti.Probability.generalizedGammaMeasure α c β⁻¹`. -/
theorem stacyMeasure_def (α β c : ℝ) :
    stacyMeasure α β c = TauCeti.Probability.generalizedGammaMeasure α c β⁻¹ := by rfl

/-- Outside `0 < α ∧ 0 < β ∧ c ≠ 0`, `stacyMeasure α β c` is the zero measure. -/
@[simp, grind =]
theorem stacyMeasure_of_not_valid {α β c : ℝ} (h : ¬ (0 < α ∧ 0 < β ∧ c ≠ 0)) :
    stacyMeasure α β c = 0 := by
  rw [stacyMeasure_def]
  refine TauCeti.Probability.generalizedGammaMeasure_of_not_valid fun ⟨hα, hc, hs⟩ ↦ ?_
  exact h ⟨hα, inv_pos.mp hs, hc⟩

/-- `stacyMeasure α β c` is given by `volume.withDensity (stacyPDF α β c)` for all parameters. -/
theorem stacyMeasure_eq_withDensity (α β c : ℝ) :
    stacyMeasure α β c = volume.withDensity (stacyPDF α β c) := by
  rw [stacyMeasure_def, TauCeti.Probability.generalizedGammaMeasure_eq_withDensity,
    funext (stacyPDF_eq_generalizedGammaPDF α β c)]

/-- Every totalized Stacy measure is finite. -/
instance instIsFiniteMeasureStacyMeasure (α β c : ℝ) : IsFiniteMeasure (stacyMeasure α β c) := by
  rw [stacyMeasure_def]
  infer_instance

/-- Every Stacy measure is atomless (`NullSingletonClass`), including at invalid parameters. -/
instance instNullSingletonClassStacyMeasure (α β c : ℝ) :
    NullSingletonClass (stacyMeasure α β c) := by
  rw [stacyMeasure_def]
  infer_instance

/-- For `0 < α`, `0 < β`, and `c ≠ 0`, `stacyMeasure α β c` is a probability measure. -/
theorem isProbabilityMeasure_stacyMeasure {α β c : ℝ} (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0) :
    IsProbabilityMeasure (stacyMeasure α β c) := by
  rw [stacyMeasure_def]
  exact TauCeti.Probability.isProbabilityMeasure_generalizedGammaMeasure hα hc (inv_pos.mpr hβ)

/-- Sharp characterization of when `stacyMeasure α β c` is a probability measure. -/
@[simp, grind =]
theorem isProbabilityMeasure_stacyMeasure_iff {α β c : ℝ} :
    IsProbabilityMeasure (stacyMeasure α β c) ↔ 0 < α ∧ 0 < β ∧ c ≠ 0 := by
  rw [stacyMeasure_def, TauCeti.Probability.isProbabilityMeasure_generalizedGammaMeasure_iff,
    inv_pos]
  tauto

/-- Almost every sample from `stacyMeasure α β c` lies in `(0, ∞)`. -/
theorem ae_pos_stacyMeasure (α β c : ℝ) : ∀ᵐ x ∂stacyMeasure α β c, 0 < x := by
  rw [stacyMeasure_def]
  exact TauCeti.Probability.ae_pos_generalizedGammaMeasure α c β⁻¹

section DensityBridge

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Ω → ℝ}

/-- A random variable `ξ` with law `stacyMeasure α β c` has a Lebesgue probability density. -/
theorem hasPDF_of_hasLaw_stacyMeasure {α β c : ℝ} (hξ : HasLaw ξ (stacyMeasure α β c) P) :
    HasPDF ξ P := by
  rw [stacyMeasure_def] at hξ
  exact TauCeti.Probability.hasPDF_of_hasLaw_generalizedGammaMeasure hξ

/-- If `HasLaw ξ (stacyMeasure α β c) P`, then `pdf ξ P` agrees almost everywhere with
`stacyPDF α β c`. -/
theorem pdf_eq_stacyPDF_of_hasLaw_stacyMeasure {α β c : ℝ}
    (hξ : HasLaw ξ (stacyMeasure α β c) P) :
    pdf ξ P =ᵐ[volume] stacyPDF α β c := by
  rw [stacyMeasure_def] at hξ
  filter_upwards [TauCeti.Probability.pdf_eq_generalizedGammaPDF_of_hasLaw_generalizedGammaMeasure
    hξ] with x hx
  rw [hx, stacyPDF_eq_generalizedGammaPDF]

/-- A Stacy random variable is almost surely strictly positive. -/
theorem ae_pos_of_hasLaw_stacyMeasure {α β c : ℝ} (hξ : HasLaw ξ (stacyMeasure α β c) P) :
    ∀ᵐ ω ∂P, 0 < ξ ω :=
  (hξ.ae_iff (measurableSet_Ioi.mem)).mpr (ae_pos_stacyMeasure α β c)

end DensityBridge

/-! ### 2. Power transformations, scaling, Gamma characterization, and Weibull / Fréchet cases -/

/-- Closure of `stacyMeasure` under nonzero real power transformations: for `0 < α`, `0 < β`,
`c ≠ 0`, and `δ ≠ 0`, pushing `Stacy(α, β; c)` forward along `x ↦ x ^ δ` yields
`Stacy(α, β ^ δ; c / δ)`. -/
theorem stacyMeasure_map_rpow {α β c δ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0) (hδ : δ ≠ 0) :
    (stacyMeasure α β c).map (fun x : ℝ ↦ x ^ δ) = stacyMeasure α (β ^ δ) (c / δ) := by
  have hs : 0 < β⁻¹ := inv_pos.mpr hβ
  have hbδ : 0 < (β ^ δ)⁻¹ := inv_pos.mpr (Real.rpow_pos_of_pos hβ δ)
  rw [stacyMeasure_def, stacyMeasure_def,
    TauCeti.Probability.generalizedGammaMeasure_of_valid hα hc hs,
    TauCeti.Probability.generalizedGammaMeasure_of_valid hα (div_ne_zero hc hδ) hbδ,
    Measure.map_map (by fun_prop) (by fun_prop)]
  refine Measure.map_congr ?_
  filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure α 1] with y hy
  dsimp only [Function.comp_apply]
  rw [Real.mul_rpow hs.le (Real.rpow_nonneg hy.le _), Real.inv_rpow hβ.le, ← Real.rpow_mul hy.le]
  congr 2
  field_simp [hc, hδ]

/-- Random-variable power transformation: if `ξ` has law `Stacy(α, β; c)` and `δ ≠ 0`, then
`ξ ^ δ` has law `Stacy(α, β ^ δ; c / δ)`. -/
theorem hasLaw_rpow_of_hasLaw_stacyMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Ω → ℝ} {α β c δ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0) (hδ : δ ≠ 0)
    (hξ : HasLaw ξ (stacyMeasure α β c) P) :
    HasLaw (fun ω ↦ ξ ω ^ δ) (stacyMeasure α (β ^ δ) (c / δ)) P := by
  rw [← stacyMeasure_map_rpow hα hβ hc hδ]
  exact (hasLaw_map (X := fun x : ℝ ↦ x ^ δ) (by fun_prop)).fun_comp hξ

/-- Positive scaling of `stacyMeasure`: for `0 < lam`, pushing `Stacy(α, β; c)` forward along
`x ↦ lam * x` yields `Stacy(α, β / lam; c)`. -/
@[simp, grind =]
theorem stacyMeasure_map_const_mul (α β c : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    (stacyMeasure α β c).map (fun x : ℝ ↦ lam * x) = stacyMeasure α (β / lam) c := by
  rw [stacyMeasure_def, stacyMeasure_def,
    TauCeti.Probability.generalizedGammaMeasure_map_const_mul hlam]
  congr 1
  field_simp [hlam.ne']

/-- Random-variable positive scaling: if `ξ` has law `Stacy(α, β; c)` and `0 < lam`, then
`lam * ξ` has law `Stacy(α, β / lam; c)`. -/
theorem hasLaw_const_mul_of_hasLaw_stacyMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Ω → ℝ} {α β c lam : ℝ} (hlam : 0 < lam) (hξ : HasLaw ξ (stacyMeasure α β c) P) :
    HasLaw (fun ω ↦ lam * ξ ω) (stacyMeasure α (β / lam) c) P := by
  rw [← stacyMeasure_map_const_mul α β c hlam]
  exact (hasLaw_map (X := fun x : ℝ ↦ lam * x) (by fun_prop)).fun_comp hξ

/-- Negative scaling switches a Stacy random variable almost surely to the negative half-axis
`(-∞, 0)`. -/
theorem ae_neg_const_mul_of_hasLaw_stacyMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Ω → ℝ} {α β c lam : ℝ} (hlam : lam < 0) (hξ : HasLaw ξ (stacyMeasure α β c) P) :
    ∀ᵐ ω ∂P, lam * ξ ω < 0 := by
  filter_upwards [ae_pos_of_hasLaw_stacyMeasure hξ] with ω hω
  exact mul_neg_of_neg_of_pos hlam hω

/-- Negative scaling measure identity: for `lam < 0`, pushing `Stacy(α, β; c)` forward along
`x ↦ lam * x` reflects `Stacy(α, β / |lam|; c)` to the negative half-line. -/
theorem stacyMeasure_map_const_mul_of_neg (α β c : ℝ) {lam : ℝ} (hlam : lam < 0) :
    (stacyMeasure α β c).map (fun x : ℝ ↦ lam * x) =
      (stacyMeasure α (β / |lam|) c).map Neg.neg := by
  have hcomp : (fun x : ℝ ↦ lam * x) = Neg.neg ∘ fun x : ℝ ↦ |lam| * x := by
    ext x
    simp [abs_of_neg hlam]
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    stacyMeasure_map_const_mul α β c (abs_pos.mpr hlam.ne)]

/-- At `c = 1`, `Stacy(α, β; 1)` coincides with `Gamma(α, β)` (`gammaMeasure α β`). -/
@[simp, grind =]
theorem stacyMeasure_one_right {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    stacyMeasure α β 1 = gammaMeasure α β := by
  rw [stacyMeasure_def, TauCeti.Probability.generalizedGammaMeasure_one hα (inv_pos.mpr hβ),
    inv_inv]

/-- Gamma pushforward representation: for `0 < α`, `0 < β`, and `c ≠ 0`, `Stacy(α, β; c)` is the
pushforward of `Gamma(α, β ^ c)` along `y ↦ y ^ (1 / c)`. -/
theorem stacyMeasure_eq_map_gammaMeasure {α β c : ℝ} (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0) :
    stacyMeasure α β c = (gammaMeasure α (β ^ c)).map (fun y : ℝ ↦ y ^ (1 / c)) := by
  have hs : 0 < β⁻¹ := inv_pos.mpr hβ
  have hbc : 0 < (β ^ c)⁻¹ := inv_pos.mpr (Real.rpow_pos_of_pos hβ c)
  have hgamma : (gammaMeasure α 1).map ((β ^ c)⁻¹ * ·) = gammaMeasure α (β ^ c) := by
    simpa [div_inv_eq_mul] using
      TauCeti.Probability.gammaMeasure_map_const_mul (a := α) (r := 1) hbc
  rw [stacyMeasure_def, TauCeti.Probability.generalizedGammaMeasure_of_valid hα hc hs, ← hgamma,
    Measure.map_map (by fun_prop) (by fun_prop)]
  refine Measure.map_congr ?_
  filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure α 1] with x hx
  dsimp only [Function.comp_apply]
  rw [Real.mul_rpow hbc.le hx.le, Real.inv_rpow (Real.rpow_pos_of_pos hβ c).le,
    ← Real.rpow_mul hβ.le, mul_one_div_cancel hc, Real.rpow_one, one_div]

/-- Pushing `Stacy(α, β; c)` forward along `x ↦ x ^ c` recovers `Gamma(α, β ^ c)`. -/
@[simp]
theorem stacyMeasure_map_rpow_self {α β c : ℝ} (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0) :
    (stacyMeasure α β c).map (fun x : ℝ ↦ x ^ c) = gammaMeasure α (β ^ c) := by
  rw [stacyMeasure_map_rpow hα hβ hc hc, div_self hc,
    stacyMeasure_one_right hα (Real.rpow_pos_of_pos hβ c)]

/-- Gamma characterization on almost-surely positive random variables: for `0 < α`, `0 < β`,
`c ≠ 0`, and `∀ᵐ ω ∂P, 0 < η ω`, `η ^ (1 / c)` has law `Stacy(α, β; c)` if and only if `η` has law
`Gamma(α, β ^ c)`. -/
theorem hasLaw_rpow_one_div_stacyMeasure_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η : Ω → ℝ} {α β c : ℝ} (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0)
    (hη_pos : ∀ᵐ ω ∂P, 0 < η ω) :
    HasLaw (fun ω ↦ η ω ^ (1 / c)) (stacyMeasure α β c) P ↔
      HasLaw η (gammaMeasure α (β ^ c)) P := by
  refine ⟨fun h ↦ ?_, fun hη ↦ ?_⟩
  · have hpow : HasLaw (fun ω ↦ (η ω ^ (1 / c)) ^ c) (gammaMeasure α (β ^ c)) P := by
      rw [← stacyMeasure_map_rpow_self hα hβ hc]
      exact (hasLaw_map (X := fun x : ℝ ↦ x ^ c) (by fun_prop)).fun_comp h
    refine hpow.congr ?_
    filter_upwards [hη_pos] with ω hω
    rw [← Real.rpow_mul hω.le, one_div_mul_cancel hc, Real.rpow_one]
  · rw [stacyMeasure_eq_map_gammaMeasure hα hβ hc]
    exact (hasLaw_map (X := fun y : ℝ ↦ y ^ (1 / c)) (by fun_prop)).fun_comp hη

/-- Random-variable Gamma characterization (`\label{StacyGamma}`): for `0 < α`, `0 < β`, and
`c ≠ 0`, `ξ` has law `Stacy(α, β; c)` if and only if `ξ > 0` a.e. and `ξ ^ c` has law
`Gamma(α, β ^ c)`. -/
theorem hasLaw_stacyMeasure_iff_hasLaw_rpow_gammaMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ : Ω → ℝ} {α β c : ℝ} (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0) :
    HasLaw ξ (stacyMeasure α β c) P ↔
      (∀ᵐ ω ∂P, 0 < ξ ω) ∧ HasLaw (fun ω ↦ ξ ω ^ c) (gammaMeasure α (β ^ c)) P := by
  refine ⟨fun hξ ↦ ⟨ae_pos_of_hasLaw_stacyMeasure hξ, ?_⟩, fun ⟨hpos, hγ⟩ ↦ ?_⟩
  · rw [← stacyMeasure_map_rpow_self hα hβ hc]
    exact (hasLaw_map (X := fun x : ℝ ↦ x ^ c) (by fun_prop)).fun_comp hξ
  · have hpow : HasLaw (fun ω ↦ (ξ ω ^ c) ^ (1 / c)) (stacyMeasure α β c) P := by
      rw [stacyMeasure_eq_map_gammaMeasure hα hβ hc]
      exact (hasLaw_map (X := fun y : ℝ ↦ y ^ (1 / c)) (by fun_prop)).fun_comp hγ
    refine hpow.congr ?_
    filter_upwards [hpos] with ω hω
    rw [← Real.rpow_mul hω.le, mul_one_div_cancel hc, Real.rpow_one]

/-- Existential Gamma representation (`\label{StacyGamma}`): `ξ` has law `Stacy(α, β; c)` if and
only if there exists `η` with law `Gamma(α, β ^ c)` such that `ξ =ᵐ[P] η ^ (1 / c)`. -/
theorem hasLaw_stacyMeasure_iff_exists_gammaMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ : Ω → ℝ} {α β c : ℝ} (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0) :
    HasLaw ξ (stacyMeasure α β c) P ↔
      ∃ η : Ω → ℝ, HasLaw η (gammaMeasure α (β ^ c)) P ∧ ξ =ᵐ[P] fun ω ↦ η ω ^ (1 / c) := by
  refine ⟨fun hξ ↦ ?_, fun ⟨η, hη, heq⟩ ↦ ?_⟩
  · obtain ⟨hpos, hγ⟩ := (hasLaw_stacyMeasure_iff_hasLaw_rpow_gammaMeasure hα hβ hc).mp hξ
    refine ⟨fun ω ↦ ξ ω ^ c, hγ, ?_⟩
    filter_upwards [hpos] with ω hω
    rw [← Real.rpow_mul hω.le, mul_one_div_cancel hc, Real.rpow_one]
  · have hpow : HasLaw (fun ω ↦ η ω ^ (1 / c)) (stacyMeasure α β c) P := by
      rw [stacyMeasure_eq_map_gammaMeasure hα hβ hc]
      exact (hasLaw_map (X := fun y : ℝ ↦ y ^ (1 / c)) (by fun_prop)).fun_comp hη
    exact hpow.congr heq

/-- Weibull specialization at `α = 1` and `0 < c`: `Stacy(1, β; c)` coincides with
`TauCeti.Probability.weibullMeasure c β⁻¹`. -/
theorem stacyMeasure_one_left_eq_weibullMeasure (β : ℝ) {c : ℝ} (hc : 0 < c) :
    stacyMeasure 1 β c = TauCeti.Probability.weibullMeasure c β⁻¹ := by
  rw [stacyMeasure_def, TauCeti.Probability.generalizedGammaMeasure_one_shape_eq_weibullMeasure hc]

/-- Fréchet specialization at `α = 1` and `c < 0`: `Stacy(1, β; c)` coincides with the Fréchet law
represented in GEV parameterization by
`TauCeti.Probability.generalizedExtremeValueMeasure β⁻¹ (β⁻¹ / (-c)) (-c)⁻¹`. -/
theorem stacyMeasure_one_left_eq_frechet (β : ℝ) {c : ℝ} (hc : c < 0) :
    stacyMeasure 1 β c =
      TauCeti.Probability.generalizedExtremeValueMeasure β⁻¹ (β⁻¹ / (-c)) (-c)⁻¹ := by
  simpa [stacyMeasure_def] using
    TauCeti.Probability.generalizedGammaMeasure_one_shape_neg_eq_generalizedExtremeValueMeasure
      (s := β⁻¹) (neg_pos.mpr hc)

/-- Fréchet cumulative distribution function at `α = 1`, `0 < β`, `c < 0`, and `0 < x`:
`cdf (stacyMeasure 1 β c) x = exp (-((β * x) ^ c))`. -/
theorem cdf_stacyMeasure_one_left_of_neg {β c x : ℝ} (hβ : 0 < β) (hc : c < 0) (hx : 0 < x) :
    cdf (stacyMeasure 1 β c) x = Real.exp (-((β * x) ^ c)) := by
  rw [stacyMeasure_one_left_eq_frechet β hc,
    TauCeti.Probability.cdf_generalizedExtremeValueMeasure_frechet (neg_pos.mpr hc)
      (inv_pos.mpr hβ) x,
    ite_eq_right (not_le.mpr hx), neg_neg, div_inv_eq_mul, mul_comm x β]

/-! ### 3. Raw real-power moments and sharp divergence -/

/-- Sharp real-power moment integrability for `Stacy(α, β; c)`: for `0 < α`, `0 < β`, and `c ≠ 0`,
`x ↦ x ^ δ` is integrable under `stacyMeasure α β c` if and only if `-α < δ / c`. -/
@[simp]
theorem integrable_rpow_stacyMeasure_iff {α β c : ℝ} (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0)
    (δ : ℝ) :
    Integrable (fun x : ℝ ↦ x ^ δ) (stacyMeasure α β c) ↔ -α < δ / c := by
  rw [stacyMeasure_eq_map_gammaMeasure hα hβ hc, integrable_map_measure (by fun_prop) (by fun_prop)]
  have hae : ((fun x : ℝ ↦ x ^ δ) ∘ fun y : ℝ ↦ y ^ (1 / c)) =ᵐ[gammaMeasure α (β ^ c)]
      fun y : ℝ ↦ y ^ (δ / c) := by
    filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure α (β ^ c)] with y hy
    dsimp only [Function.comp_apply]
    rw [← Real.rpow_mul hy.le, one_div_mul_eq_div]
  rw [integrable_congr hae,
    TauCeti.Probability.integrable_rpow_gammaMeasure_iff hα (Real.rpow_pos_of_pos hβ c)]

/-- Random-variable real-power moment integrability: for `HasLaw ξ (stacyMeasure α β c) P` with
`0 < α`, `0 < β`, and `c ≠ 0`, `ξ ^ δ` is `P`-integrable if and only if `-α < δ / c`. -/
theorem integrable_rpow_of_hasLaw_stacyMeasure_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Ω → ℝ} {α β c δ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0)
    (hξ : HasLaw ξ (stacyMeasure α β c) P) :
    Integrable (fun ω ↦ ξ ω ^ δ) P ↔ -α < δ / c := by
  rw [← integrable_rpow_stacyMeasure_iff hα hβ hc δ, ← hξ.map_eq,
    integrable_map_measure (by fun_prop) hξ.aemeasurable]
  rfl

/-- Measure-level raw moment formula (`\label{moments}`): for `0 < α`, `0 < β`, `c ≠ 0`, and
`-α < δ / c`, `∫ x, x ^ δ ∂stacyMeasure α β c = Γ(α + δ / c) / (β ^ δ * Γ(α))`. -/
theorem integral_rpow_stacyMeasure {α β c δ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0)
    (hδ : -α < δ / c) :
    ∫ x, x ^ δ ∂stacyMeasure α β c = Real.Gamma (α + δ / c) / (β ^ δ * Real.Gamma α) := by
  rw [stacyMeasure_def, TauCeti.Probability.integral_rpow_generalizedGammaMeasure hα hc
    (inv_pos.mpr hβ) (by linarith), Real.inv_rpow hβ.le]
  field_simp [(Real.rpow_pos_of_pos hβ δ).ne', (Real.Gamma_pos_of_pos hα).ne']

/-- Random-variable raw moment formula (`\label{moments}`): if `ξ` has law `Stacy(α, β; c)` with
`0 < α`, `0 < β`, `c ≠ 0`, and `-α < δ / c`, then
`𝔼[ξ ^ δ] = Γ(α + δ / c) / (β ^ δ * Γ(α))`. -/
theorem integral_rpow_of_hasLaw_stacyMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Ω → ℝ} {α β c δ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0)
    (hξ : HasLaw ξ (stacyMeasure α β c) P) (hδ : -α < δ / c) :
    ∫ ω, ξ ω ^ δ ∂P = Real.Gamma (α + δ / c) / (β ^ δ * Real.Gamma α) := by
  have hcomp := hξ.integral_comp (f := fun x : ℝ ↦ x ^ δ)
    (by fun_prop : Measurable fun x : ℝ ↦ x ^ δ).aestronglyMeasurable
  exact hcomp.trans (integral_rpow_stacyMeasure hα hβ hc hδ)

/-- Measure-level moment divergence (`\label{moments}`): when `δ / c ≤ -α`, the lower Lebesgue
integral `∫⁻ x, ENNReal.ofReal (x ^ δ) ∂stacyMeasure α β c` equals `⊤`. -/
theorem lintegral_rpow_stacyMeasure_eq_top {α β c δ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0)
    (hδ : δ / c ≤ -α) :
    ∫⁻ x, ENNReal.ofReal (x ^ δ) ∂stacyMeasure α β c = ⊤ := by
  by_contra hne
  have hlt : ∫⁻ x, ENNReal.ofReal (x ^ δ) ∂stacyMeasure α β c < ⊤ := lt_top_iff_ne_top.mpr hne
  have hfin : HasFiniteIntegral (fun x : ℝ ↦ x ^ δ) (stacyMeasure α β c) := by
    rw [hasFiniteIntegral_iff_eNorm]
    refine (lintegral_congr_ae ?_).trans_lt hlt
    filter_upwards [ae_pos_stacyMeasure α β c] with x hx
    exact Real.eNorm_eq_ofReal (Real.rpow_pos_of_pos hx δ).le
  have hint : Integrable (fun x : ℝ ↦ x ^ δ) (stacyMeasure α β c) :=
    ⟨(by fun_prop : Measurable fun x : ℝ ↦ x ^ δ).aestronglyMeasurable, hfin⟩
  have hgt := (integrable_rpow_stacyMeasure_iff hα hβ hc δ).mp hint
  linarith

/-- Random-variable moment divergence (`\label{moments}`): if `ξ` has law `Stacy(α, β; c)` and
`δ / c ≤ -α`, then `∫⁻ ω, ENNReal.ofReal (ξ ω ^ δ) ∂P = ⊤`. -/
theorem lintegral_rpow_eq_top_of_hasLaw_stacyMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ : Ω → ℝ} {α β c δ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0)
    (hξ : HasLaw ξ (stacyMeasure α β c) P) (hδ : δ / c ≤ -α) :
    ∫⁻ ω, ENNReal.ofReal (ξ ω ^ δ) ∂P = ⊤ := by
  rw [hξ.lintegral_comp (f := fun x : ℝ ↦ ENNReal.ofReal (x ^ δ)) (by fun_prop),
    lintegral_rpow_stacyMeasure_eq_top hα hβ hc hδ]

/-! ### 4. Cumulative distribution function (`\label{cdf}`) -/

/-- Closed-form cumulative distribution function of `stacyMeasure α β c` in terms of
`TauCeti.lowerIncompleteGamma`. -/
theorem cdf_stacyMeasure_eq {α β c : ℝ} (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0) (x : ℝ) :
    cdf (stacyMeasure α β c) x =
      if x ≤ 0 then 0
      else if 0 < c then TauCeti.lowerIncompleteGamma α ((β * x) ^ c) / Real.Gamma α
      else 1 - TauCeti.lowerIncompleteGamma α ((β * x) ^ c) / Real.Gamma α := by
  rw [stacyMeasure_def, TauCeti.Probability.cdf_generalizedGammaMeasure_eq hα hc (inv_pos.mpr hβ),
    div_inv_eq_mul, mul_comm x β, TauCeti.regularizedGamma_eq_div]

/-- Because `stacyMeasure` is atomless (`NullSingletonClass`), the strict tail probability
`P.real {ω | ξ ω < x}` equals `cdf (stacyMeasure α β c) x`. -/
theorem measureReal_lt_eq_cdf_stacyMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Ω → ℝ} {α β c : ℝ} (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0)
    (hξ : HasLaw ξ (stacyMeasure α β c) P) (x : ℝ) :
    P.real {ω | ξ ω < x} = cdf (stacyMeasure α β c) x := by
  have hprob : IsProbabilityMeasure (stacyMeasure α β c) :=
    isProbabilityMeasure_stacyMeasure hα hβ hc
  rw [hξ.measureReal_eq (p := fun y : ℝ ↦ y < x) measurableSet_Iio, Set.Iio_def,
    measureReal_congr Iio_ae_eq_Iic, ← cdf_eq_real]

/-- Stacy CDF for `0 < c` and `0 ≤ x` (`\label{cdf}`, first branch):
`P.real {ω | ξ ω < x} = γ(α, (β * x) ^ c) / Γ(α)`. -/
theorem measureReal_lt_of_hasLaw_stacyMeasure_of_pos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ : Ω → ℝ} {α β c x : ℝ} (hα : 0 < α) (hβ : 0 < β) (hc : 0 < c)
    (hξ : HasLaw ξ (stacyMeasure α β c) P) (hx : 0 ≤ x) :
    P.real {ω | ξ ω < x} = TauCeti.lowerIncompleteGamma α ((β * x) ^ c) / Real.Gamma α := by
  rw [measureReal_lt_eq_cdf_stacyMeasure hα hβ hc.ne' hξ x, cdf_stacyMeasure_eq hα hβ hc.ne' x]
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp [Real.zero_rpow hc.ne']
  · simp [not_le.mpr hx_pos, hc]

/-- Stacy CDF for `c < 0` and `0 < x` (`\label{cdf}`, second branch):
`P.real {ω | ξ ω < x} = 1 - γ(α, (β * x) ^ c) / Γ(α)`. -/
theorem measureReal_lt_of_hasLaw_stacyMeasure_of_neg {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ : Ω → ℝ} {α β c x : ℝ} (hα : 0 < α) (hβ : 0 < β) (hc : c < 0)
    (hξ : HasLaw ξ (stacyMeasure α β c) P) (hx : 0 < x) :
    P.real {ω | ξ ω < x} = 1 - TauCeti.lowerIncompleteGamma α ((β * x) ^ c) / Real.Gamma α := by
  rw [measureReal_lt_eq_cdf_stacyMeasure hα hβ hc.ne hξ x, cdf_stacyMeasure_eq hα hβ hc.ne x,
    ite_eq_right (not_le.mpr hx), ite_eq_right (not_lt.mpr hc.le)]

/-- Below the support (`x ≤ 0`), `P.real {ω | ξ ω < x} = 0`. -/
theorem measureReal_lt_of_hasLaw_stacyMeasure_of_nonpos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ : Ω → ℝ} {α β c x : ℝ} (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0)
    (hξ : HasLaw ξ (stacyMeasure α β c) P) (hx : x ≤ 0) :
    P.real {ω | ξ ω < x} = 0 := by
  rw [measureReal_lt_eq_cdf_stacyMeasure hα hβ hc hξ x, cdf_stacyMeasure_eq hα hβ hc x,
    ite_eq_left hx]

/-- Nonpositive event mass vanishes (`P.real {ω | ξ ω ≤ 0} = 0`). -/
theorem measureReal_le_zero_of_hasLaw_stacyMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Ω → ℝ} {α β c : ℝ} (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0)
    (hξ : HasLaw ξ (stacyMeasure α β c) P) :
    P.real {ω | ξ ω ≤ 0} = 0 := by
  have hprob : IsProbabilityMeasure (stacyMeasure α β c) :=
    isProbabilityMeasure_stacyMeasure hα hβ hc
  rw [hξ.measureReal_eq (p := fun y : ℝ ↦ y ≤ 0) measurableSet_Iic, Set.Iic_def, ← cdf_eq_real,
    cdf_stacyMeasure_eq hα hβ hc 0, ite_eq_left le_rfl]

/-! ### 5. Laplace–Stieltjes transform via Krätzel's function (`\label{StacyMGF}`) -/

/-- Integral form of the Stacy Laplace–Stieltjes identity (`\label{StacyMGF}`): for `0 < α`,
`0 < β`, `c ≠ 0`, and `0 < t`,
`|c| * β ^ (c * α) / Γ(α) * ∫ x in Ioi 0, x ^ (c * α - 1) * exp (-((β * x) ^ c) - t * x) =
  |c| / Γ(α) * Real.kratzel (-c) (-c * α) (t / β)`. -/
theorem stacy_laplace_integral_eq_kratzel {α β c t : ℝ} (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0)
    (ht : 0 < t) :
    |c| * β ^ (c * α) / Real.Gamma α *
        ∫ x in Ioi (0 : ℝ), x ^ (c * α - 1) * Real.exp (-((β * x) ^ c) - t * x) =
      |c| / Real.Gamma α * Real.kratzel (-c) (-c * α) (t / β) := by
  have hint := Real.integral_Ioi_stacy_laplace_nat hα hβ hc 0 ht
  simp only [Nat.cast_zero, add_zero, sub_zero] at hint
  rw [hint]
  have hbp : β ^ (c * α) * β ^ (-(c * α)) = 1 := by
    rw [← Real.rpow_add hβ, add_neg_cancel, Real.rpow_zero]
  linear_combination |c| / Real.Gamma α * Real.kratzel (-c) (-c * α) (t / β) * hbp

/-- Measure-level Laplace–Stieltjes integrability: for `0 ≤ t`, `x ↦ exp (-(t * x))` is integrable
with respect to `stacyMeasure α β c`. -/
theorem integrable_exp_neg_mul_stacyMeasure (α β c : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun x : ℝ ↦ Real.exp (-(t * x))) (stacyMeasure α β c) := by
  simpa [stacyMeasure_def, neg_mul] using
    TauCeti.Probability.integrable_exp_mul_id_generalizedGammaMeasure_of_nonpos α c β⁻¹
      (neg_nonpos.mpr ht)

/-- Measure-level Laplace–Stieltjes transform of `Stacy(α, β; c)` (`\label{StacyMGF}`): for
`0 < α`, `0 < β`, `c ≠ 0`, and `0 < t`,
`∫ x, exp (-(t * x)) ∂stacyMeasure α β c = |c| / Γ(α) * Real.kratzel (-c) (-c * α) (t / β)`. -/
theorem integral_exp_neg_mul_stacyMeasure {α β c t : ℝ} (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0)
    (ht : 0 < t) :
    ∫ x, Real.exp (-(t * x)) ∂stacyMeasure α β c =
      |c| / Real.Gamma α * Real.kratzel (-c) (-c * α) (t / β) := by
  rw [stacyMeasure_eq_withDensity, funext (stacyPDF_def α β c)]
  have hwd := TauCeti.Probability.integral_withDensity_ofReal (μ := volume)
    (measurable_stacyPDFReal α β c).aemeasurable
    (ae_of_all _ (stacyPDFReal_nonneg α β c))
    (fun x : ℝ ↦ Real.exp (-(t * x)))
  have hcompl : ∀ x ∉ Ioi (0 : ℝ), stacyPDFReal α β c x • Real.exp (-(t * x)) = 0 := by
    intro x hx
    rw [stacyPDFReal_of_nonpos (not_lt.mp hx), zero_smul]
  have hIoi : ∫ x in Ioi (0 : ℝ), stacyPDFReal α β c x • Real.exp (-(t * x)) =
      |c| * β ^ (c * α) / Real.Gamma α *
        ∫ x in Ioi (0 : ℝ), x ^ (c * α - 1) * Real.exp (-((β * x) ^ c) - t * x) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
    rw [smul_eq_mul, stacyPDFReal_of_pos hα hβ hc hx, mul_assoc, mul_assoc, ← Real.exp_add,
      ← sub_eq_add_neg]
  rw [hwd, ← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl, hIoi,
    stacy_laplace_integral_eq_kratzel hα hβ hc ht]

/-- Extended measure-level Laplace–Stieltjes transform valid for all `0 ≤ t` (including `t = 0`). -/
theorem integral_exp_neg_mul_stacyMeasure_of_nonneg {α β c t : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hc : c ≠ 0) (ht : 0 ≤ t) :
    ∫ x, Real.exp (-(t * x)) ∂stacyMeasure α β c =
      |c| / Real.Gamma α * Real.kratzel (-c) (-c * α) (t / β) := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · have hprob : IsProbabilityMeasure (stacyMeasure α β c) :=
      isProbabilityMeasure_stacyMeasure hα hβ hc
    have hmul : 0 < (-c) * (-c * α) := by
      have hc2 : 0 < c * c := mul_self_pos.mpr hc
      have hprod : 0 < (c * c) * α := mul_pos hc2 hα
      linarith
    have hdiv : (-c * α) / (-c) = α := by
      field_simp [neg_ne_zero.mpr hc]
    simp only [zero_mul, neg_zero, Real.exp_zero, zero_div, integral_const, probReal_univ, one_smul]
    rw [Real.kratzel_zero hmul, abs_neg, hdiv]
    field_simp [(abs_pos.mpr hc).ne', (Real.Gamma_pos_of_pos hα).ne']
  · exact integral_exp_neg_mul_stacyMeasure hα hβ hc ht_pos

/-- Random-variable Laplace–Stieltjes integrability: if `HasLaw ξ (stacyMeasure α β c) P` and
`0 ≤ t`, then `ω ↦ exp (-(t * ξ ω))` is `P`-integrable. -/
theorem integrable_exp_neg_mul_of_hasLaw_stacyMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ : Ω → ℝ} {α β c t : ℝ} (ht : 0 ≤ t)
    (hξ : HasLaw ξ (stacyMeasure α β c) P) :
    Integrable (fun ω ↦ Real.exp (-(t * ξ ω))) P :=
  hξ.integrable_fun_comp (integrable_exp_neg_mul_stacyMeasure α β c ht)

/-- Random-variable Laplace–Stieltjes transform (`\label{StacyMGF}`): if `ξ` has law
`Stacy(α, β; c)` with `0 < α`, `0 < β`, `c ≠ 0`, and `0 < t`, then
`𝔼[exp (-(t * ξ))] = |c| / Γ(α) * Real.kratzel (-c) (-c * α) (t / β)`. -/
theorem integral_exp_neg_mul_of_hasLaw_stacyMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Ω → ℝ} {α β c t : ℝ} (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0)
    (hξ : HasLaw ξ (stacyMeasure α β c) P) (ht : 0 < t) :
    ∫ ω, Real.exp (-(t * ξ ω)) ∂P =
      |c| / Real.Gamma α * Real.kratzel (-c) (-c * α) (t / β) := by
  have hcomp := hξ.integral_comp (f := fun x : ℝ ↦ Real.exp (-(t * x)))
    (by fun_prop : Measurable fun x : ℝ ↦ Real.exp (-(t * x))).aestronglyMeasurable
  exact hcomp.trans (integral_exp_neg_mul_stacyMeasure hα hβ hc ht)

/-- Random-variable Laplace–Stieltjes transform for all `0 ≤ t`. -/
theorem integral_exp_neg_mul_of_hasLaw_stacyMeasure_of_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ : Ω → ℝ} {α β c t : ℝ} (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0)
    (hξ : HasLaw ξ (stacyMeasure α β c) P) (ht : 0 ≤ t) :
    ∫ ω, Real.exp (-(t * ξ ω)) ∂P =
      |c| / Real.Gamma α * Real.kratzel (-c) (-c * α) (t / β) := by
  have hcomp := hξ.integral_comp (f := fun x : ℝ ↦ Real.exp (-(t * x)))
    (by fun_prop : Measurable fun x : ℝ ↦ Real.exp (-(t * x))).aestronglyMeasurable
  exact hcomp.trans (integral_exp_neg_mul_stacyMeasure_of_nonneg hα hβ hc ht)

/-! ### 6. Concrete non-vacuity and specialization benchmarks -/

/-- Unit-parameter specialization: `Stacy(1, 1; 1)` coincides with the standard exponential law
`expMeasure 1`. -/
theorem stacyMeasure_one_one_one : stacyMeasure 1 1 1 = expMeasure 1 := by
  rw [stacyMeasure_one_right zero_lt_one zero_lt_one]
  rfl

/-- Concrete first-moment check: `∫ x, x ∂stacyMeasure 1 1 1 = 1`. -/
theorem integral_id_stacyMeasure_one_one_one : ∫ x, x ∂stacyMeasure 1 1 1 = 1 := by
  simp

/-- Concrete divergence check: `∫⁻ x, ENNReal.ofReal (x ^ (-1 : ℝ)) ∂stacyMeasure 1 1 1 = ⊤`. -/
theorem lintegral_inv_stacyMeasure_one_one_one :
    ∫⁻ x, ENNReal.ofReal (x ^ (-1 : ℝ)) ∂stacyMeasure 1 1 1 = ⊤ :=
  lintegral_rpow_stacyMeasure_eq_top zero_lt_one zero_lt_one one_ne_zero (by norm_num)

end Papers.arxiv_2303_10226

end
