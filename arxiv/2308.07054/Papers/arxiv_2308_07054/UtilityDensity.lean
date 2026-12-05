module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Price, Colm Connaughton,
   "Distinguishing Risk Preferences using Repeated Gambles", arXiv:2308.07054 (v1),
   https://arxiv.org/abs/2308.07054. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_07054.YeoJohnson
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Pushforward Utility Density for the Risky Option

Formalizes Appendix A (`\label{appendixA}`, lines 502–529) of Price and Connaughton
(`arXiv:2308.07054v1`):
- The risky-option next-period utility transformation
  `g(w) = Ψ_η(Ψ_γ⁻¹(Ψ_γ(x) + w))` and its explicit two-sided inverse
  `g⁻¹(y) = Ψ_γ(Ψ_η⁻¹(y)) - Ψ_γ(x)` for `γ, η ∈ [-1, 1]`.
- Bundled order isomorphism `ℝ ≃o ℝ`, homeomorphism `ℝ ≃ₜ ℝ`, and measurable equivalence
  `ℝ ≃ᵐ ℝ` induced by `g`, together with the everywhere-positive derivative of `g⁻¹`.
- The pushforward Lebesgue probability density `f_Y(y)` of next-period utility `Y = g(Π)` under
  a Gaussian payoff `Π ~ Normal(μ, v)` (`v ≠ 0`), proving `f_Y ≥ 0`, `∫ f_Y = 1`, the
  pushforward measure identity `(gaussianReal μ v).map g = volume.withDensity (ofReal ∘ f_Y)`,
  and the expected utility identity `𝔼[g(Π)] = ∫ y * f_Y(y) dy`.
- Decomposition of the conditional expected utility change `𝔼[Ψ_η(X_{t+1}) - Ψ_η(X_t) | X_t = x]`
  and its specialization `μ` for the growth-rate maximizing agent (`η = γ`).

## Main declarations
- `riskyUtilityMap`, `riskyUtilityMapInv`: the next-period utility map `g` and its inverse `g⁻¹`.
- `riskyUtilityMapOrderIso`, `riskyUtilityMapHomeomorph`, `riskyUtilityMapMeasurableEquiv`:
  bundled equivalences on `ℝ` for `γ, η ∈ [-1, 1]`.
- `hasDerivAt_riskyUtilityMapInv`, `riskyUtilityMapInvDeriv_pos`: derivative and strict
  positivity of `(g⁻¹)'(y) = Ψ'_γ(Ψ_η⁻¹(y)) / Ψ'_η(Ψ_η⁻¹(y))`.
- `riskyUtilityPDF`: pushforward Lebesgue density `f_Y(y)` of transformed utility.
- `gaussianReal_map_riskyUtilityMap_apply`, `gaussianReal_map_riskyUtilityMap_eq_withDensity`:
  exact pushforward distribution of `g(Π)` under `Π ~ gaussianReal μ v`.
- `integral_riskyUtilityMap_eq_integral_mul_pdf`: expectation of transformed utility as a
  Lebesgue integral against `riskyUtilityPDF`.
- `expectedRiskyUtilityChange`, `expectedRiskyUtilityChange_eq_sub`: conditional expected
  utility change for the risky option.

## Source correspondence
- Appendix A (`\label{appendixA}`), lines 502–529, including the change-of-variables density
  formula on line 525.
-/

public section

namespace Papers.arxiv_2308_07054

open MeasureTheory ProbabilityTheory Filter Topology Set

/-! ### Risky-Option Utility Transformation and Inverse -/

/-- Next-period utility transformation `g(w) = Ψ_η(Ψ_γ⁻¹(Ψ_γ(x) + w))` when an agent with
risk preference `η` and current wealth `x` chooses the risky option under dynamics `γ`. -/
noncomputable def riskyUtilityMap (γ η x w : ℝ) : ℝ :=
  yeoJohnson η (yeoJohnsonInv γ (yeoJohnson γ x + w))

/-- Definitional unfolding of `riskyUtilityMap`. -/
theorem riskyUtilityMap_def (γ η x w : ℝ) :
    riskyUtilityMap γ η x w = yeoJohnson η (yeoJohnsonInv γ (yeoJohnson γ x + w)) := by
  unfold riskyUtilityMap
  rfl

/-- Evaluation of `riskyUtilityMap`. -/
@[simp]
theorem riskyUtilityMap_apply (γ η x w : ℝ) :
    riskyUtilityMap γ η x w = yeoJohnson η (yeoJohnsonInv γ (yeoJohnson γ x + w)) :=
  riskyUtilityMap_def γ η x w

/-- For the growth-rate maximizing agent (`η = γ ∈ [-1, 1]`), `riskyUtilityMap` shifts the
current utility `Ψ_γ(x)` additively by `w`. -/
theorem riskyUtilityMap_self {γ : ℝ} (hγ : γ ∈ Icc (-1 : ℝ) 1) (x w : ℝ) :
    riskyUtilityMap γ γ x w = yeoJohnson γ x + w := by
  simp only [riskyUtilityMap_apply, yeoJohnson_yeoJohnsonInv hγ]

/-- At zero shock `w = 0`, `riskyUtilityMap` returns the current utility `Ψ_η(x)` for
`γ ∈ [-1, 1]`. -/
theorem riskyUtilityMap_zero {γ : ℝ} (hγ : γ ∈ Icc (-1 : ℝ) 1) (η x : ℝ) :
    riskyUtilityMap γ η x 0 = yeoJohnson η x := by
  simp only [riskyUtilityMap_apply, add_zero, yeoJohnsonInv_yeoJohnson hγ]

/-- Inverse of the risky-option utility transformation:
`g⁻¹(y) = Ψ_γ(Ψ_η⁻¹(y)) - Ψ_γ(x)`. -/
noncomputable def riskyUtilityMapInv (γ η x y : ℝ) : ℝ :=
  yeoJohnson γ (yeoJohnsonInv η y) - yeoJohnson γ x

/-- Definitional unfolding of `riskyUtilityMapInv`. -/
theorem riskyUtilityMapInv_def (γ η x y : ℝ) :
    riskyUtilityMapInv γ η x y = yeoJohnson γ (yeoJohnsonInv η y) - yeoJohnson γ x := by
  unfold riskyUtilityMapInv
  rfl

/-- Evaluation of `riskyUtilityMapInv`. -/
@[simp]
theorem riskyUtilityMapInv_apply (γ η x y : ℝ) :
    riskyUtilityMapInv γ η x y = yeoJohnson γ (yeoJohnsonInv η y) - yeoJohnson γ x :=
  riskyUtilityMapInv_def γ η x y

/-- Left inverse identity `g⁻¹(g(w)) = w` for `γ, η ∈ [-1, 1]`. -/
theorem riskyUtilityMapInv_riskyUtilityMap {γ η : ℝ}
    (hγ : γ ∈ Icc (-1 : ℝ) 1) (hη : η ∈ Icc (-1 : ℝ) 1) (x w : ℝ) :
    riskyUtilityMapInv γ η x (riskyUtilityMap γ η x w) = w := by
  simp only [riskyUtilityMapInv_apply, riskyUtilityMap_apply,
    yeoJohnsonInv_yeoJohnson hη, yeoJohnson_yeoJohnsonInv hγ, add_sub_cancel_left]

/-- Right inverse identity `g(g⁻¹(y)) = y` for `γ, η ∈ [-1, 1]`. -/
theorem riskyUtilityMap_riskyUtilityMapInv {γ η : ℝ}
    (hγ : γ ∈ Icc (-1 : ℝ) 1) (hη : η ∈ Icc (-1 : ℝ) 1) (x y : ℝ) :
    riskyUtilityMap γ η x (riskyUtilityMapInv γ η x y) = y := by
  simp only [riskyUtilityMap_apply, riskyUtilityMapInv_apply, add_sub_cancel,
    yeoJohnsonInv_yeoJohnson hγ, yeoJohnson_yeoJohnsonInv hη]

/-- For `γ ∈ [-1, 1]`, `riskyUtilityMap γ η x` is strictly increasing on `ℝ`. -/
theorem riskyUtilityMap_strictMono {γ : ℝ} (hγ : γ ∈ Icc (-1 : ℝ) 1) (η x : ℝ) :
    StrictMono (riskyUtilityMap γ η x) := by
  have hshift : StrictMono (fun w : ℝ ↦ yeoJohnson γ x + w) := strictMono_id.const_add _
  have hcomp : StrictMono (yjComposite γ η ∘ fun w : ℝ ↦ yeoJohnson γ x + w) :=
    (yjComposite_strictMono hγ η).comp hshift
  convert hcomp using 1
  ext w
  simp only [riskyUtilityMap_apply, Function.comp_apply, yjComposite_def]

/-- For `γ, η ∈ [-1, 1]`, `riskyUtilityMap γ η x` is bijective on `ℝ`. -/
theorem riskyUtilityMap_bijective {γ η : ℝ}
    (hγ : γ ∈ Icc (-1 : ℝ) 1) (hη : η ∈ Icc (-1 : ℝ) 1) (x : ℝ) :
    Function.Bijective (riskyUtilityMap γ η x) :=
  ⟨(riskyUtilityMap_strictMono hγ η x).injective,
    fun y ↦ ⟨riskyUtilityMapInv γ η x y, riskyUtilityMap_riskyUtilityMapInv hγ hη x y⟩⟩

/-- Bundled order isomorphism `ℝ ≃o ℝ` induced by `riskyUtilityMap γ η x` for `γ, η ∈ [-1, 1]`. -/
noncomputable def riskyUtilityMapOrderIso {γ η : ℝ}
    (hγ : γ ∈ Icc (-1 : ℝ) 1) (hη : η ∈ Icc (-1 : ℝ) 1) (x : ℝ) : ℝ ≃o ℝ where
  toFun := riskyUtilityMap γ η x
  invFun := riskyUtilityMapInv γ η x
  left_inv := riskyUtilityMapInv_riskyUtilityMap hγ hη x
  right_inv := riskyUtilityMap_riskyUtilityMapInv hγ hη x
  map_rel_iff' := (riskyUtilityMap_strictMono hγ η x).le_iff_le

/-- Bundled homeomorphism `ℝ ≃ₜ ℝ` induced by `riskyUtilityMap γ η x` for `γ, η ∈ [-1, 1]`. -/
noncomputable def riskyUtilityMapHomeomorph {γ η : ℝ}
    (hγ : γ ∈ Icc (-1 : ℝ) 1) (hη : η ∈ Icc (-1 : ℝ) 1) (x : ℝ) : ℝ ≃ₜ ℝ :=
  (riskyUtilityMapOrderIso hγ hη x).toHomeomorph

/-- Coercion of `riskyUtilityMapHomeomorph` to a function is `riskyUtilityMap`. -/
@[simp]
theorem coe_riskyUtilityMapHomeomorph {γ η : ℝ}
    (hγ : γ ∈ Icc (-1 : ℝ) 1) (hη : η ∈ Icc (-1 : ℝ) 1) (x : ℝ) :
    (riskyUtilityMapHomeomorph hγ hη x : ℝ → ℝ) = riskyUtilityMap γ η x := by
  unfold riskyUtilityMapHomeomorph riskyUtilityMapOrderIso
  rfl

/-- Coercion of `(riskyUtilityMapHomeomorph ...).symm` to a function is `riskyUtilityMapInv`. -/
@[simp]
theorem coe_riskyUtilityMapHomeomorph_symm {γ η : ℝ}
    (hγ : γ ∈ Icc (-1 : ℝ) 1) (hη : η ∈ Icc (-1 : ℝ) 1) (x : ℝ) :
    ((riskyUtilityMapHomeomorph hγ hη x).symm : ℝ → ℝ) = riskyUtilityMapInv γ η x := by
  unfold riskyUtilityMapHomeomorph riskyUtilityMapOrderIso
  rfl

/-- Bundled measurable equivalence `ℝ ≃ᵐ ℝ` induced by `riskyUtilityMap γ η x`
for `γ, η ∈ [-1, 1]`. -/
noncomputable def riskyUtilityMapMeasurableEquiv {γ η : ℝ}
    (hγ : γ ∈ Icc (-1 : ℝ) 1) (hη : η ∈ Icc (-1 : ℝ) 1) (x : ℝ) : ℝ ≃ᵐ ℝ :=
  (riskyUtilityMapHomeomorph hγ hη x).toMeasurableEquiv

/-- Coercion of `riskyUtilityMapMeasurableEquiv` to a function is `riskyUtilityMap`. -/
@[simp]
theorem coe_riskyUtilityMapMeasurableEquiv {γ η : ℝ}
    (hγ : γ ∈ Icc (-1 : ℝ) 1) (hη : η ∈ Icc (-1 : ℝ) 1) (x : ℝ) :
    (riskyUtilityMapMeasurableEquiv hγ hη x : ℝ → ℝ) = riskyUtilityMap γ η x := by
  unfold riskyUtilityMapMeasurableEquiv riskyUtilityMapHomeomorph riskyUtilityMapOrderIso
  rfl

/-- Coercion of `(riskyUtilityMapMeasurableEquiv ...).symm` to a function is
`riskyUtilityMapInv`. -/
@[simp]
theorem coe_riskyUtilityMapMeasurableEquiv_symm {γ η : ℝ}
    (hγ : γ ∈ Icc (-1 : ℝ) 1) (hη : η ∈ Icc (-1 : ℝ) 1) (x : ℝ) :
    ((riskyUtilityMapMeasurableEquiv hγ hη x).symm : ℝ → ℝ) = riskyUtilityMapInv γ η x := by
  unfold riskyUtilityMapMeasurableEquiv riskyUtilityMapHomeomorph riskyUtilityMapOrderIso
  rfl

/-- Derivative of `riskyUtilityMap γ η x` at `w` for `γ ∈ [-1, 1]`:
`g'(w) = Ψ'_η(Ψ_γ⁻¹(Ψ_γ(x) + w)) / Ψ'_γ(Ψ_γ⁻¹(Ψ_γ(x) + w))`. -/
theorem hasDerivAt_riskyUtilityMap {γ : ℝ} (hγ : γ ∈ Icc (-1 : ℝ) 1) (η x w : ℝ) :
    HasDerivAt (riskyUtilityMap γ η x)
      (yeoJohnsonDeriv η (yeoJohnsonInv γ (yeoJohnson γ x + w)) /
        yeoJohnsonDeriv γ (yeoJohnsonInv γ (yeoJohnson γ x + w))) w := by
  have hd1 : HasDerivAt (fun t : ℝ ↦ yeoJohnson γ x + t) 1 w :=
    (hasDerivAt_id w).const_add (yeoJohnson γ x)
  have hd2 := (hasDerivAt_yjComposite hγ η (yeoJohnson γ x + w)).comp w hd1
  convert hd2 using 1
  · ext t
    simp only [riskyUtilityMap_apply, Function.comp_apply, yjComposite_def]
  · ring

/-- Derivative of the inverse transformation `riskyUtilityMapInv γ η x` at `y` via the inverse
function theorem for `γ, η ∈ [-1, 1]`:
`(g⁻¹)'(y) = Ψ'_γ(Ψ_η⁻¹(y)) / Ψ'_η(Ψ_η⁻¹(y))`. -/
theorem hasDerivAt_riskyUtilityMapInv {γ η : ℝ}
    (hγ : γ ∈ Icc (-1 : ℝ) 1) (hη : η ∈ Icc (-1 : ℝ) 1) (x y : ℝ) :
    HasDerivAt (riskyUtilityMapInv γ η x)
      (yeoJohnsonDeriv γ (yeoJohnsonInv η y) / yeoJohnsonDeriv η (yeoJohnsonInv η y)) y := by
  let w := riskyUtilityMapInv γ η x y
  have hd : HasDerivAt (riskyUtilityMap γ η x)
      (yeoJohnsonDeriv η (yeoJohnsonInv γ (yeoJohnson γ x + w)) /
        yeoJohnsonDeriv γ (yeoJohnsonInv γ (yeoJohnson γ x + w))) w :=
    hasDerivAt_riskyUtilityMap hγ η x w
  have hu : yeoJohnsonInv γ (yeoJohnson γ x + w) = yeoJohnsonInv η y := by
    simp [w, riskyUtilityMapInv_apply, add_sub_cancel, yeoJohnsonInv_yeoJohnson hγ]
  rw [hu] at hd
  have hd_ne : yeoJohnsonDeriv η (yeoJohnsonInv η y) / yeoJohnsonDeriv γ (yeoJohnsonInv η y) ≠ 0 :=
    ne_of_gt (div_pos (yeoJohnsonDeriv_pos η _) (yeoJohnsonDeriv_pos γ _))
  have hinv := hd.of_local_left_inverse
    (riskyUtilityMapHomeomorph hγ hη x).continuous_symm.continuousAt
    hd_ne
    (Filter.Eventually.of_forall (riskyUtilityMap_riskyUtilityMapInv hγ hη x))
  rw [coe_riskyUtilityMapHomeomorph_symm hγ hη x, inv_div] at hinv
  exact hinv

/-- Strict positivity of the inverse Jacobian factor
`Ψ'_γ(Ψ_η⁻¹(y)) / Ψ'_η(Ψ_η⁻¹(y))` everywhere on `ℝ`. -/
theorem riskyUtilityMapInvDeriv_pos (γ η y : ℝ) :
    0 < yeoJohnsonDeriv γ (yeoJohnsonInv η y) / yeoJohnsonDeriv η (yeoJohnsonInv η y) :=
  div_pos (yeoJohnsonDeriv_pos γ _) (yeoJohnsonDeriv_pos η _)

/-! ### Pushforward Lebesgue Density of Transformed Utility -/

/-- Pushforward Lebesgue density `f_Y(y)` of next-period utility `Y = g(Π)` under
`Π ~ Normal(μ, v)`:
`f_Y(y) = |Ψ'_γ(Ψ_η⁻¹(y)) / Ψ'_η(Ψ_η⁻¹(y))| * φ_{μ,v}(g⁻¹(y))`. -/
noncomputable def riskyUtilityPDF (μ : ℝ) (v : NNReal) (γ η x y : ℝ) : ℝ :=
  |yeoJohnsonDeriv γ (yeoJohnsonInv η y) / yeoJohnsonDeriv η (yeoJohnsonInv η y)| *
    gaussianPDFReal μ v (riskyUtilityMapInv γ η x y)

/-- Definitional unfolding of `riskyUtilityPDF`. -/
theorem riskyUtilityPDF_def (μ : ℝ) (v : NNReal) (γ η x y : ℝ) :
    riskyUtilityPDF μ v γ η x y =
      |yeoJohnsonDeriv γ (yeoJohnsonInv η y) / yeoJohnsonDeriv η (yeoJohnsonInv η y)| *
        gaussianPDFReal μ v (riskyUtilityMapInv γ η x y) := by
  unfold riskyUtilityPDF
  rfl

/-- Evaluation of `riskyUtilityPDF`. -/
@[simp]
theorem riskyUtilityPDF_apply (μ : ℝ) (v : NNReal) (γ η x y : ℝ) :
    riskyUtilityPDF μ v γ η x y =
      |yeoJohnsonDeriv γ (yeoJohnsonInv η y) / yeoJohnsonDeriv η (yeoJohnsonInv η y)| *
        gaussianPDFReal μ v (riskyUtilityMapInv γ η x y) :=
  riskyUtilityPDF_def μ v γ η x y

/-- `riskyUtilityPDF` is everywhere nonnegative on `ℝ`. -/
theorem riskyUtilityPDF_nonneg (μ : ℝ) (v : NNReal) (γ η x y : ℝ) :
    0 ≤ riskyUtilityPDF μ v γ η x y :=
  mul_nonneg (abs_nonneg _) (gaussianPDFReal_nonneg μ v _)

/-- For nonzero variance `v ≠ 0`, `riskyUtilityPDF` is strictly positive everywhere on `ℝ`. -/
theorem riskyUtilityPDF_pos {v : NNReal} (hv : v ≠ 0) (μ γ η x y : ℝ) :
    0 < riskyUtilityPDF μ v γ η x y :=
  mul_pos (abs_pos.mpr (ne_of_gt (riskyUtilityMapInvDeriv_pos γ η y)))
    (gaussianPDFReal_pos μ v _ hv)

/-- Since `Ψ'_γ / Ψ'_η > 0`, `riskyUtilityPDF` equals the unsigned Jacobian ratio times the
Gaussian density at `g⁻¹(y)`. -/
theorem riskyUtilityPDF_eq_deriv_mul_gaussianPDFReal (μ : ℝ) (v : NNReal) (γ η x y : ℝ) :
    riskyUtilityPDF μ v γ η x y =
      (yeoJohnsonDeriv γ (yeoJohnsonInv η y) / yeoJohnsonDeriv η (yeoJohnsonInv η y)) *
        gaussianPDFReal μ v (riskyUtilityMapInv γ η x y) := by
  rw [riskyUtilityPDF_apply, abs_of_pos (riskyUtilityMapInvDeriv_pos γ η y)]

/-- For a growth-rate maximizing agent (`η = γ ∈ [-1, 1]`), next-period utility has a shifted
Gaussian density with mean `μ + Ψ_γ(x)` and variance `v`. -/
theorem riskyUtilityPDF_self (μ : ℝ) (v : NNReal) {γ : ℝ} (hγ : γ ∈ Icc (-1 : ℝ) 1) (x y : ℝ) :
    riskyUtilityPDF μ v γ γ x y = gaussianPDFReal (μ + yeoJohnson γ x) v y := by
  rw [riskyUtilityPDF_eq_deriv_mul_gaussianPDFReal,
    div_self (ne_of_gt (yeoJohnsonDeriv_pos γ _)), one_mul, riskyUtilityMapInv_apply,
    yeoJohnson_yeoJohnsonInv hγ, gaussianPDFReal_sub]

/-- Measurability of `riskyUtilityPDF μ v γ η x` for `γ, η ∈ [-1, 1]`. -/
theorem measurable_riskyUtilityPDF (μ : ℝ) (v : NNReal) {γ η : ℝ}
    (hγ : γ ∈ Icc (-1 : ℝ) 1) (hη : η ∈ Icc (-1 : ℝ) 1) (x : ℝ) :
    Measurable (riskyUtilityPDF μ v γ η x) := by
  have hinv_η : Continuous (yeoJohnsonInv η) :=
    continuous_iff_continuousAt.mpr fun z ↦ (hasDerivAt_yeoJohnsonInv hη z).continuousAt
  have hd_γ : Continuous (yeoJohnsonDeriv γ) :=
    continuous_iff_continuousAt.mpr fun z ↦ (hasDerivAt_yeoJohnsonDeriv γ z).continuousAt
  have hd_η : Continuous (yeoJohnsonDeriv η) :=
    continuous_iff_continuousAt.mpr fun z ↦ (hasDerivAt_yeoJohnsonDeriv η z).continuousAt
  have hjac : Measurable (fun y : ℝ ↦
      |yeoJohnsonDeriv γ (yeoJohnsonInv η y) / yeoJohnsonDeriv η (yeoJohnsonInv η y)|) :=
    (((hd_γ.comp hinv_η).div (hd_η.comp hinv_η)
      (fun y ↦ ne_of_gt (yeoJohnsonDeriv_pos η _))).abs).measurable
  have h_inv_meas : Measurable (riskyUtilityMapInv γ η x) := by
    rw [← coe_riskyUtilityMapMeasurableEquiv_symm hγ hη x]
    exact (riskyUtilityMapMeasurableEquiv hγ hη x).symm.measurable
  have hg : Measurable (fun y : ℝ ↦ gaussianPDFReal μ v (riskyUtilityMapInv γ η x y)) :=
    (measurable_gaussianPDFReal μ v).comp h_inv_meas
  exact hjac.mul hg

/-- Lower Lebesgue integral of `ENNReal.ofReal (riskyUtilityPDF μ v γ η x y)` over `ℝ` equals `1`
when `v ≠ 0` and `γ, η ∈ [-1, 1]`. -/
theorem lintegral_riskyUtilityPDF_eq_one {μ : ℝ} {v : NNReal} (hv : v ≠ 0)
    {γ η : ℝ} (hγ : γ ∈ Icc (-1 : ℝ) 1) (hη : η ∈ Icc (-1 : ℝ) 1) (x : ℝ) :
    ∫⁻ y, ENNReal.ofReal (riskyUtilityPDF μ v γ η x y) = 1 := by
  have h_surj : Function.Surjective (riskyUtilityMapInv γ η x) := by
    rw [← coe_riskyUtilityMapHomeomorph_symm hγ hη x]
    exact (riskyUtilityMapHomeomorph hγ hη x).symm.surjective
  have h_inj : Function.Injective (riskyUtilityMapInv γ η x) := by
    rw [← coe_riskyUtilityMapHomeomorph_symm hγ hη x]
    exact (riskyUtilityMapHomeomorph hγ hη x).symm.injective
  have h_img : (riskyUtilityMapInv γ η x) '' univ = univ := by
    rw [image_univ]
    exact h_surj.range_eq
  have h_cov := MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul
    (f := riskyUtilityMapInv γ η x)
    (f' := fun y ↦ yeoJohnsonDeriv γ (yeoJohnsonInv η y) / yeoJohnsonDeriv η (yeoJohnsonInv η y))
    MeasurableSet.univ
    (fun y _ ↦ (hasDerivAt_riskyUtilityMapInv hγ hη x y).hasDerivWithinAt)
    h_inj.injOn
    (fun w ↦ ENNReal.ofReal (gaussianPDFReal μ v w))
  rw [h_img, Measure.restrict_univ, lintegral_gaussianPDFReal_eq_one μ hv] at h_cov
  rw [h_cov]
  refine lintegral_congr fun y ↦ ?_
  rw [riskyUtilityPDF_apply, ENNReal.ofReal_mul (abs_nonneg _)]

/-- For `v ≠ 0` and `γ, η ∈ [-1, 1]`, `riskyUtilityPDF μ v γ η x` is Lebesgue integrable on `ℝ`. -/
theorem integrable_riskyUtilityPDF {μ : ℝ} {v : NNReal} (hv : v ≠ 0)
    {γ η : ℝ} (hγ : γ ∈ Icc (-1 : ℝ) 1) (hη : η ∈ Icc (-1 : ℝ) 1) (x : ℝ) :
    Integrable (riskyUtilityPDF μ v γ η x) := by
  rw [← MeasureTheory.lintegral_ofReal_ne_top_iff_integrable
    (measurable_riskyUtilityPDF μ v hγ hη x).aestronglyMeasurable
    (ae_of_all _ (riskyUtilityPDF_nonneg μ v γ η x)),
    lintegral_riskyUtilityPDF_eq_one hv hγ hη x]
  exact ENNReal.one_ne_top

/-- Normalization of the pushforward density: `∫ y, riskyUtilityPDF μ v γ η x y = 1`. -/
theorem integral_riskyUtilityPDF_eq_one {μ : ℝ} {v : NNReal} (hv : v ≠ 0)
    {γ η : ℝ} (hγ : γ ∈ Icc (-1 : ℝ) 1) (hη : η ∈ Icc (-1 : ℝ) 1) (x : ℝ) :
    ∫ y, riskyUtilityPDF μ v γ η x y = 1 := by
  have h := MeasureTheory.ofReal_integral_eq_lintegral_ofReal
    (integrable_riskyUtilityPDF hv hγ hη x)
    (ae_of_all _ (riskyUtilityPDF_nonneg μ v γ η x))
  rw [lintegral_riskyUtilityPDF_eq_one hv hγ hη x] at h
  exact ENNReal.ofReal_eq_one.mp h

/-- Measure of any measurable set `s : Set ℝ` under the pushforward of `gaussianReal μ v` along
`riskyUtilityMap γ η x` equals `ENNReal.ofReal (∫ y in s, riskyUtilityPDF μ v γ η x y)`. -/
theorem gaussianReal_map_riskyUtilityMap_apply {μ : ℝ} {v : NNReal} (hv : v ≠ 0)
    {γ η : ℝ} (hγ : γ ∈ Icc (-1 : ℝ) 1) (hη : η ∈ Icc (-1 : ℝ) 1) (x : ℝ)
    {s : Set ℝ} (hs : MeasurableSet s) :
    ((gaussianReal μ v).map (riskyUtilityMap γ η x)) s =
      ENNReal.ofReal (∫ y in s, riskyUtilityPDF μ v γ η x y) := by
  have hderiv : ∀ y, HasDerivAt ((riskyUtilityMapMeasurableEquiv hγ hη x).symm)
      (yeoJohnsonDeriv γ (yeoJohnsonInv η y) / yeoJohnsonDeriv η (yeoJohnsonInv η y)) y := by
    intro y
    rw [coe_riskyUtilityMapMeasurableEquiv_symm hγ hη x]
    exact hasDerivAt_riskyUtilityMapInv hγ hη x y
  have h := MeasurableEquiv.gaussianReal_map_symm_apply (μ := μ) hv
    (riskyUtilityMapMeasurableEquiv hγ hη x).symm hderiv hs
  simpa [MeasurableEquiv.symm_symm, coe_riskyUtilityMapMeasurableEquiv hγ hη x,
    coe_riskyUtilityMapMeasurableEquiv_symm hγ hη x, riskyUtilityPDF_def] using h

/-- Pushforward measure identity: `(gaussianReal μ v).map (riskyUtilityMap γ η x)` is absolutely
continuous with respect to Lebesgue measure with density `riskyUtilityPDF μ v γ η x`. -/
theorem gaussianReal_map_riskyUtilityMap_eq_withDensity {μ : ℝ} {v : NNReal} (hv : v ≠ 0)
    {γ η : ℝ} (hγ : γ ∈ Icc (-1 : ℝ) 1) (hη : η ∈ Icc (-1 : ℝ) 1) (x : ℝ) :
    (gaussianReal μ v).map (riskyUtilityMap γ η x) =
      volume.withDensity (fun y ↦ ENNReal.ofReal (riskyUtilityPDF μ v γ η x y)) := by
  ext s hs
  rw [gaussianReal_map_riskyUtilityMap_apply hv hγ hη x hs,
    MeasureTheory.withDensity_apply _ hs,
    ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal
      (integrable_riskyUtilityPDF hv hγ hη x).integrableOn
      (ae_of_all _ (riskyUtilityPDF_nonneg μ v γ η x))]

/-- Integrability equivalence: `riskyUtilityMap γ η x` is integrable under `gaussianReal μ v`
if and only if `y ↦ y * riskyUtilityPDF μ v γ η x y` is Lebesgue integrable on `ℝ`. -/
theorem integrable_riskyUtilityMap_iff_integrable_mul_pdf {μ : ℝ} {v : NNReal} (hv : v ≠ 0)
    {γ η : ℝ} (hγ : γ ∈ Icc (-1 : ℝ) 1) (hη : η ∈ Icc (-1 : ℝ) 1) (x : ℝ) :
    Integrable (riskyUtilityMap γ η x) (gaussianReal μ v) ↔
      Integrable (fun y : ℝ ↦ y * riskyUtilityPDF μ v γ η x y) := by
  have h_meas : Measurable (riskyUtilityMap γ η x) := by
    rw [← coe_riskyUtilityMapMeasurableEquiv hγ hη x]
    exact (riskyUtilityMapMeasurableEquiv hγ hη x).measurable
  have heq : riskyUtilityMap γ η x = id ∘ (riskyUtilityMap γ η x) := rfl
  rw [heq, ← MeasureTheory.integrable_map_measure aestronglyMeasurable_id h_meas.aemeasurable,
    gaussianReal_map_riskyUtilityMap_eq_withDensity hv hγ hη x,
    MeasureTheory.integrable_withDensity_iff
      ((measurable_riskyUtilityPDF μ v hγ hη x).ennreal_ofReal)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integrable_congr (ae_of_all _ fun y ↦ ?_)
  simp only [id_eq, ENNReal.toReal_ofReal (riskyUtilityPDF_nonneg μ v γ η x y)]

/-- Expected transformed utility under `gaussianReal μ v` equals the Lebesgue integral of
`y * riskyUtilityPDF μ v γ η x y` over `ℝ`. -/
theorem integral_riskyUtilityMap_eq_integral_mul_pdf {μ : ℝ} {v : NNReal} (hv : v ≠ 0)
    {γ η : ℝ} (hγ : γ ∈ Icc (-1 : ℝ) 1) (hη : η ∈ Icc (-1 : ℝ) 1) (x : ℝ) :
    ∫ w, riskyUtilityMap γ η x w ∂(gaussianReal μ v) =
      ∫ y, y * riskyUtilityPDF μ v γ η x y := by
  have h_meas : Measurable (riskyUtilityMap γ η x) := by
    rw [← coe_riskyUtilityMapMeasurableEquiv hγ hη x]
    exact (riskyUtilityMapMeasurableEquiv hγ hη x).measurable
  have hid := MeasureTheory.integral_map (μ := gaussianReal μ v)
    h_meas.aemeasurable (aestronglyMeasurable_id (α := ℝ))
  simp only [id_eq] at hid
  rw [← hid, gaussianReal_map_riskyUtilityMap_eq_withDensity hv hγ hη x,
    integral_withDensity_eq_integral_toReal_smul
      ((measurable_riskyUtilityPDF μ v hγ hη x).ennreal_ofReal)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  simp only [ENNReal.toReal_ofReal (riskyUtilityPDF_nonneg μ v γ η x y), smul_eq_mul, mul_comm]

/-! ### Expected Change in Utility for the Risky Option -/

/-- Expected change in utility `𝔼[Ψ_η(X_{t+1}) - Ψ_η(X_t) | X_t = x]` when an agent with risk
preference `η` and current wealth `x` selects the risky option under dynamics `γ` and Gaussian
shock `Π ~ Normal(μ, v)`. -/
noncomputable def expectedRiskyUtilityChange (μ : ℝ) (v : NNReal) (γ η x : ℝ) : ℝ :=
  ∫ w, (riskyUtilityMap γ η x w - yeoJohnson η x) ∂(gaussianReal μ v)

/-- Definitional unfolding of `expectedRiskyUtilityChange`. -/
theorem expectedRiskyUtilityChange_def (μ : ℝ) (v : NNReal) (γ η x : ℝ) :
    expectedRiskyUtilityChange μ v γ η x =
      ∫ w, (riskyUtilityMap γ η x w - yeoJohnson η x) ∂(gaussianReal μ v) := by
  unfold expectedRiskyUtilityChange
  rfl

/-- Decomposition of expected utility change as expected next-period utility minus current
utility `Ψ_η(x)` whenever `riskyUtilityMap γ η x` is integrable under `gaussianReal μ v`. -/
theorem expectedRiskyUtilityChange_eq_sub {μ : ℝ} {v : NNReal}
    {γ η x : ℝ} (hint : Integrable (riskyUtilityMap γ η x) (gaussianReal μ v)) :
    expectedRiskyUtilityChange μ v γ η x =
      (∫ w, riskyUtilityMap γ η x w ∂(gaussianReal μ v)) - yeoJohnson η x := by
  rw [expectedRiskyUtilityChange_def, MeasureTheory.integral_sub hint (integrable_const _)]
  simp

/-- Density-integral representation of the expected risky-option utility change:
`𝔼[Ψ_η(X_{t+1}) - Ψ_η(X_t) | X_t = x] = (∫ y, y * f_Y(y) dy) - Ψ_η(x)`. -/
theorem expectedRiskyUtilityChange_eq_integral_mul_pdf_sub {μ : ℝ} {v : NNReal} (hv : v ≠ 0)
    {γ η : ℝ} (hγ : γ ∈ Icc (-1 : ℝ) 1) (hη : η ∈ Icc (-1 : ℝ) 1) (x : ℝ)
    (hint : Integrable (fun y : ℝ ↦ y * riskyUtilityPDF μ v γ η x y)) :
    expectedRiskyUtilityChange μ v γ η x =
      (∫ y, y * riskyUtilityPDF μ v γ η x y) - yeoJohnson η x := by
  rw [expectedRiskyUtilityChange_eq_sub
      ((integrable_riskyUtilityMap_iff_integrable_mul_pdf hv hγ hη x).mpr hint),
    integral_riskyUtilityMap_eq_integral_mul_pdf hv hγ hη x]

/-- For the growth-rate maximizing agent (`η = γ ∈ [-1, 1]`), the expected utility change
equals the mean shock `μ`. -/
theorem expectedRiskyUtilityChange_self (μ : ℝ) (v : NNReal)
    {γ : ℝ} (hγ : γ ∈ Icc (-1 : ℝ) 1) (x : ℝ) :
    expectedRiskyUtilityChange μ v γ γ x = μ := by
  rw [expectedRiskyUtilityChange_def]
  have heq : ∀ w, riskyUtilityMap γ γ x w - yeoJohnson γ x = w := fun w ↦ by
    rw [riskyUtilityMap_self hγ]
    ring
  simp_rw [heq]
  exact ProbabilityTheory.integral_id_gaussianReal

end Papers.arxiv_2308_07054
