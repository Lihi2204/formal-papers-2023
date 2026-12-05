module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gourab Kumar Sar, Kevin O'Keeffe, Dibakar
   Ghosh, "Swarmalators on a ring with uncorrelated pinning", arXiv:2312.07014 (v1),
   https://arxiv.org/abs/2312.07014v1, DOI: https://doi.org/10.1063/5.0177024. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Continuum Swarmalator Model and Order Parameters

Formalization under standard Lean axioms of the $N \to \infty$ continuum swarmalator model on
the ring with uncorrelated pinning, its continuum order parameters and velocity fields, their
complex and polar reformulations, and shared $(0, 2\pi)$ measure, integrability, and dominated
differentiation helpers used by the downstream fixed-point and variational stability modules.

## Main declarations

- **Continuum order parameters and velocity fields**: `contOrderMeanPlus`, `contOrderMeanMinus`,
  `contOrderParamPlus`, `contOrderParamMinus`, `contXVel`, `contThetaVel`, together with
  unfolding `_def` and evaluation `_apply` lemmas.
- **Order-parameter bounds and reformulations**: `contOrderParamPlus_nonneg`,
  `contOrderParamMinus_nonneg`, `contOrderParamPlus_le_one`, `contOrderParamMinus_le_one`,
  `contXVel_eq_complex`, `contThetaVel_eq_complex`, `contOrderMeanPlus_polar_arg`,
  `contOrderMeanMinus_polar_arg`, `contXVel_eq_polar`, and `contThetaVel_eq_polar`.
- **Shared `(0, 2π)` measure and differentiation helpers**: `isFiniteMeasure_Ioc_two_pi`,
  `intervalIntegrable_of_aestronglyMeasurable_norm_le`, `intervalIntegrable_exp_I_ofReal`,
  `intervalIntegrable_sin_of_aestronglyMeasurable`, `aestronglyMeasurable_of_intervalIntegrable`,
  `integrable_Ioc_of_intervalIntegrable`, `integrable_of_aestronglyMeasurable_sq`,
  `intervalIntegrable_of_aestronglyMeasurable_sq`, `integrable_prod_Ioc_of_bound`,
  `double_intervalIntegral_eq_prod`, `hasDerivAt_intervalIntegral_two_pi_of_dominated`, and
  `hasDerivAt_prodIntegral_two_pi_of_dominated`.

## Source correspondence

Corresponds to `revision-clean.tex` (`arXiv:2312.07014v1`),
Section 3.1, lines 210--221:
- Eqs. `(8)`--`(9)` (lines 212--215): `contXVel`, `contThetaVel`, `contXVel_eq_complex`,
  `contThetaVel_eq_complex`, `contXVel_eq_polar`, and `contThetaVel_eq_polar`.
- Eq. `(10)` (`\eqref{order-par-inf}`, lines 219--220): `contOrderMeanPlus`,
  `contOrderMeanMinus`, `contOrderParamPlus`, `contOrderParamMinus`,
  `contOrderMeanPlus_polar_arg`, `contOrderMeanMinus_polar_arg`, and the `[0, 1]` bounds.
-/

public section

namespace Papers.arxiv_2312_07014

open MeasureTheory

/-! ### 1. Continuum Order Parameters and Velocity Fields -/

/-- Continuum complex mean field $W_+ = \frac{1}{2\pi} \int_0^{2\pi}
e^{i(x_\alpha + \theta_\alpha)}\,d\alpha$. -/
noncomputable def contOrderMeanPlus (x θ : ℝ → ℝ) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ *
    (∫ α in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * ((x α + θ α : ℝ) : ℂ)))

/-- Continuum complex mean field $W_- = \frac{1}{2\pi} \int_0^{2\pi}
e^{i(x_\alpha - \theta_\alpha)}\,d\alpha$. -/
noncomputable def contOrderMeanMinus (x θ : ℝ → ℝ) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ *
    (∫ α in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * ((x α - θ α : ℝ) : ℂ)))

/-- Continuum scalar order parameter $S_+ = |W_+|$. -/
noncomputable def contOrderParamPlus (x θ : ℝ → ℝ) : ℝ :=
  ‖contOrderMeanPlus x θ‖

/-- Continuum scalar order parameter $S_- = |W_-|$. -/
noncomputable def contOrderParamMinus (x θ : ℝ → ℝ) : ℝ :=
  ‖contOrderMeanMinus x θ‖

/-- Continuum spatial velocity field $\dot{x}_\alpha$ at pinning site $\alpha$ with unit
pinning strength and symmetric coupling $K$. -/
noncomputable def contXVel (E K : ℝ) (x θ : ℝ → ℝ) (α : ℝ) : ℝ :=
  E + Real.sin (α - x α) +
    (K / (2 * Real.pi)) *
      (∫ β in (0 : ℝ)..(2 * Real.pi), Real.sin (x β - x α) * Real.cos (θ β - θ α))

/-- Continuum phase velocity field $\dot{\theta}_\alpha$ at pinning site $\Gamma(\alpha)$ with
unit pinning strength and symmetric coupling $K$. -/
noncomputable def contThetaVel (E K : ℝ) (Γ x θ : ℝ → ℝ) (α : ℝ) : ℝ :=
  E + Real.sin (Γ α - θ α) +
    (K / (2 * Real.pi)) *
      (∫ β in (0 : ℝ)..(2 * Real.pi), Real.sin (θ β - θ α) * Real.cos (x β - x α))

/-- Definitional unfolding of `contOrderMeanPlus`. -/
theorem contOrderMeanPlus_def :
    contOrderMeanPlus = fun x θ : ℝ → ℝ ↦
      (2 * Real.pi : ℂ)⁻¹ *
        (∫ α in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * ((x α + θ α : ℝ) : ℂ))) :=
  (rfl)

/-- Pointwise evaluation of `contOrderMeanPlus`. -/
@[simp]
theorem contOrderMeanPlus_apply (x θ : ℝ → ℝ) :
    contOrderMeanPlus x θ =
      (2 * Real.pi : ℂ)⁻¹ *
        (∫ α in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * ((x α + θ α : ℝ) : ℂ))) :=
  (rfl)

/-- Definitional unfolding of `contOrderMeanMinus`. -/
theorem contOrderMeanMinus_def :
    contOrderMeanMinus = fun x θ : ℝ → ℝ ↦
      (2 * Real.pi : ℂ)⁻¹ *
        (∫ α in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * ((x α - θ α : ℝ) : ℂ))) :=
  (rfl)

/-- Pointwise evaluation of `contOrderMeanMinus`. -/
@[simp]
theorem contOrderMeanMinus_apply (x θ : ℝ → ℝ) :
    contOrderMeanMinus x θ =
      (2 * Real.pi : ℂ)⁻¹ *
        (∫ α in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * ((x α - θ α : ℝ) : ℂ))) :=
  (rfl)

/-- Definitional unfolding of `contOrderParamPlus`. -/
theorem contOrderParamPlus_def :
    contOrderParamPlus = fun x θ : ℝ → ℝ ↦ ‖contOrderMeanPlus x θ‖ :=
  (rfl)

/-- Pointwise evaluation of `contOrderParamPlus`. -/
@[simp]
theorem contOrderParamPlus_apply (x θ : ℝ → ℝ) :
    contOrderParamPlus x θ = ‖contOrderMeanPlus x θ‖ :=
  (rfl)

/-- Definitional unfolding of `contOrderParamMinus`. -/
theorem contOrderParamMinus_def :
    contOrderParamMinus = fun x θ : ℝ → ℝ ↦ ‖contOrderMeanMinus x θ‖ :=
  (rfl)

/-- Pointwise evaluation of `contOrderParamMinus`. -/
@[simp]
theorem contOrderParamMinus_apply (x θ : ℝ → ℝ) :
    contOrderParamMinus x θ = ‖contOrderMeanMinus x θ‖ :=
  (rfl)

/-- Definitional unfolding of `contXVel`. -/
theorem contXVel_def (E K : ℝ) (x θ : ℝ → ℝ) :
    contXVel E K x θ = fun α ↦
      E + Real.sin (α - x α) +
        (K / (2 * Real.pi)) *
          (∫ β in (0 : ℝ)..(2 * Real.pi), Real.sin (x β - x α) * Real.cos (θ β - θ α)) :=
  (rfl)

/-- Pointwise evaluation of `contXVel`. -/
@[simp]
theorem contXVel_apply (E K : ℝ) (x θ : ℝ → ℝ) (α : ℝ) :
    contXVel E K x θ α =
      E + Real.sin (α - x α) +
        (K / (2 * Real.pi)) *
          (∫ β in (0 : ℝ)..(2 * Real.pi), Real.sin (x β - x α) * Real.cos (θ β - θ α)) :=
  (rfl)

/-- Definitional unfolding of `contThetaVel`. -/
theorem contThetaVel_def (E K : ℝ) (Γ x θ : ℝ → ℝ) :
    contThetaVel E K Γ x θ = fun α ↦
      E + Real.sin (Γ α - θ α) +
        (K / (2 * Real.pi)) *
          (∫ β in (0 : ℝ)..(2 * Real.pi), Real.sin (θ β - θ α) * Real.cos (x β - x α)) :=
  (rfl)

/-- Pointwise evaluation of `contThetaVel`. -/
@[simp]
theorem contThetaVel_apply (E K : ℝ) (Γ x θ : ℝ → ℝ) (α : ℝ) :
    contThetaVel E K Γ x θ α =
      E + Real.sin (Γ α - θ α) +
        (K / (2 * Real.pi)) *
          (∫ β in (0 : ℝ)..(2 * Real.pi), Real.sin (θ β - θ α) * Real.cos (x β - x α)) :=
  (rfl)

/-! ### 2. Shared `(0, 2π)` Measure, Integrability, and Differentiation Helpers -/

private lemma norm_exp_I_ofReal (t : ℝ) :
    ‖Complex.exp (Complex.I * (t : ℂ))‖ = 1 := by
  rw [mul_comm]
  exact Complex.norm_exp_ofReal_mul_I t

private lemma exp_I_ofReal_im (t : ℝ) :
    (Complex.exp (Complex.I * (t : ℂ))).im = Real.sin t := by
  rw [mul_comm, Complex.exp_mul_I, Complex.add_im, Complex.mul_im]
  simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im]

/-- Finiteness of the restricted Lebesgue measure on `(0, 2π]`. -/
theorem isFiniteMeasure_Ioc_two_pi :
    IsFiniteMeasure (volume.restrict (Set.Ioc 0 (2 * Real.pi))) :=
  MeasureTheory.isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne

/-- Any a.e. strongly measurable function on `(0, 2π]` with uniform norm bound is interval
integrable on `[0, 2π]`. -/
theorem intervalIntegrable_of_aestronglyMeasurable_norm_le {E' : Type*}
    [NormedAddCommGroup E'] {f : ℝ → E'} (C : ℝ)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Ioc 0 (2 * Real.pi))))
    (hC : ∀ t, ‖f t‖ ≤ C) :
    IntervalIntegrable f volume 0 (2 * Real.pi) := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le]
  have hfin : IsFiniteMeasure (volume.restrict (Set.Ioc 0 (2 * Real.pi))) :=
    isFiniteMeasure_Ioc_two_pi
  exact Integrable.of_bound hf_meas C (Filter.Eventually.of_forall hC)

/-- Complex exponential `α ↦ exp (i * f α)` is interval integrable on `[0, 2π]` whenever `f` is
a.e. strongly measurable on `(0, 2π]`. -/
theorem intervalIntegrable_exp_I_ofReal {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Set.Ioc 0 (2 * Real.pi)))) :
    IntervalIntegrable (fun α ↦ Complex.exp (Complex.I * (f α : ℂ))) volume 0 (2 * Real.pi) := by
  refine intervalIntegrable_of_aestronglyMeasurable_norm_le 1 ?_ fun t ↦ ?_
  · have hcont : Continuous fun r : ℝ ↦ Complex.exp (Complex.I * (r : ℂ)) := by fun_prop
    exact hcont.comp_aestronglyMeasurable hf
  · rw [norm_exp_I_ofReal]

/-- Sine composition `α ↦ sin (f α)` is interval integrable on `[0, 2π]` whenever `f` is a.e.
strongly measurable on `(0, 2π]`. -/
theorem intervalIntegrable_sin_of_aestronglyMeasurable {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Set.Ioc 0 (2 * Real.pi)))) :
    IntervalIntegrable (fun α ↦ Real.sin (f α)) volume 0 (2 * Real.pi) :=
  intervalIntegrable_of_aestronglyMeasurable_norm_le 1
    (Real.continuous_sin.comp_aestronglyMeasurable hf) fun t ↦ Real.abs_sin_le_one (f t)

/-- Extract a.e. strong measurability on `(0, 2π]` from interval integrability on `[0, 2π]`. -/
theorem aestronglyMeasurable_of_intervalIntegrable {E' : Type*} [NormedAddCommGroup E']
    {f : ℝ → E'} (hf : IntervalIntegrable f volume 0 (2 * Real.pi)) :
    AEStronglyMeasurable f (volume.restrict (Set.Ioc 0 (2 * Real.pi))) := by
  rw [← Set.uIoc_of_le Real.two_pi_pos.le]
  exact hf.aestronglyMeasurable_restrict_uIoc

/-- Extract Bochner integrability on `(0, 2π]` from interval integrability on `[0, 2π]`. -/
theorem integrable_Ioc_of_intervalIntegrable {E' : Type*} [NormedAddCommGroup E']
    {f : ℝ → E'} (hf : IntervalIntegrable f volume 0 (2 * Real.pi)) :
    Integrable f (volume.restrict (Set.Ioc 0 (2 * Real.pi))) :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp hf

/-- Any a.e. strongly measurable square-integrable real function on `(0, 2π]` is Bochner
integrable on `(0, 2π]`. -/
theorem integrable_of_aestronglyMeasurable_sq {η : ℝ → ℝ}
    (hη_meas : AEStronglyMeasurable η (volume.restrict (Set.Ioc 0 (2 * Real.pi))))
    (hη_sq : IntervalIntegrable (fun α ↦ η α ^ 2) volume 0 (2 * Real.pi)) :
    Integrable η (volume.restrict (Set.Ioc 0 (2 * Real.pi))) := by
  have hfin : IsFiniteMeasure (volume.restrict (Set.Ioc 0 (2 * Real.pi))) :=
    isFiniteMeasure_Ioc_two_pi
  have hsq : Integrable (fun α ↦ η α ^ 2) (volume.restrict (Set.Ioc 0 (2 * Real.pi))) :=
    integrable_Ioc_of_intervalIntegrable hη_sq
  have hdom : Integrable (fun α ↦ (1 : ℝ) + η α ^ 2)
      (volume.restrict (Set.Ioc 0 (2 * Real.pi))) :=
    (integrable_const 1).add hsq
  refine hdom.mono' hη_meas (Filter.Eventually.of_forall fun α ↦ ?_)
  rw [Real.norm_eq_abs]
  nlinarith [sq_abs (η α), sq_nonneg (|η α| - 1)]

/-- Any a.e. strongly measurable square-integrable real function on `(0, 2π]` is interval
integrable on `[0, 2π]`. -/
theorem intervalIntegrable_of_aestronglyMeasurable_sq {η : ℝ → ℝ}
    (hη_meas : AEStronglyMeasurable η (volume.restrict (Set.Ioc 0 (2 * Real.pi))))
    (hη_sq : IntervalIntegrable (fun α ↦ η α ^ 2) volume 0 (2 * Real.pi)) :
    IntervalIntegrable η volume 0 (2 * Real.pi) :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mpr
    (integrable_of_aestronglyMeasurable_sq hη_meas hη_sq)

/-- Any a.e. strongly measurable bounded function on `(0, 2π] × (0, 2π]` is product
integrable. -/
theorem integrable_prod_Ioc_of_bound {E' : Type*} [NormedAddCommGroup E']
    {f : ℝ × ℝ → E'} (C : ℝ)
    (hf_meas : AEStronglyMeasurable f
      ((volume.restrict (Set.Ioc 0 (2 * Real.pi))).prod
        (volume.restrict (Set.Ioc 0 (2 * Real.pi)))))
    (hC : ∀ p, ‖f p‖ ≤ C) :
    Integrable f
      ((volume.restrict (Set.Ioc 0 (2 * Real.pi))).prod
        (volume.restrict (Set.Ioc 0 (2 * Real.pi)))) := by
  have hfin : IsFiniteMeasure (volume.restrict (Set.Ioc 0 (2 * Real.pi))) :=
    isFiniteMeasure_Ioc_two_pi
  exact Integrable.of_bound hf_meas C (Filter.Eventually.of_forall hC)

/-- Iterated interval integral on `[0, 2π]` equals the product-measure integral on
`(0, 2π] × (0, 2π]` for product-integrable functions. -/
theorem double_intervalIntegral_eq_prod {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {f : ℝ × ℝ → E'}
    (hf : Integrable f
      ((volume.restrict (Set.Ioc 0 (2 * Real.pi))).prod
        (volume.restrict (Set.Ioc 0 (2 * Real.pi))))) :
    (∫ β in (0 : ℝ)..(2 * Real.pi), ∫ α in (0 : ℝ)..(2 * Real.pi), f (β, α)) =
      ∫ p : ℝ × ℝ, f p ∂((volume.restrict (Set.Ioc 0 (2 * Real.pi))).prod
        (volume.restrict (Set.Ioc 0 (2 * Real.pi)))) := by
  simp only [intervalIntegral.integral_of_le Real.two_pi_pos.le]
  exact (MeasureTheory.integral_prod f hf).symm

/-- Global dominated differentiation under the interval integral on `[0, 2π]`. -/
theorem hasDerivAt_intervalIntegral_two_pi_of_dominated
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {F F' : ℝ → ℝ → E'} {bound : ℝ → ℝ} {ε₀ : ℝ}
    (hF_meas : ∀ ε : ℝ, AEStronglyMeasurable (F ε) (volume.restrict (Set.Ioc 0 (2 * Real.pi))))
    (hF_int : IntervalIntegrable (F ε₀) volume 0 (2 * Real.pi))
    (hF'_meas : AEStronglyMeasurable (F' ε₀) (volume.restrict (Set.Ioc 0 (2 * Real.pi))))
    (h_bound : ∀ ε α : ℝ, ‖F' ε α‖ ≤ bound α)
    (hbound_int : IntervalIntegrable bound volume 0 (2 * Real.pi))
    (h_diff : ∀ ε α : ℝ, HasDerivAt (fun t ↦ F t α) (F' ε α) ε) :
    HasDerivAt (fun ε ↦ ∫ α in (0 : ℝ)..(2 * Real.pi), F ε α)
      (∫ α in (0 : ℝ)..(2 * Real.pi), F' ε₀ α) ε₀ := by
  have hres := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := 0) (b := 2 * Real.pi) (x₀ := ε₀) (s := Set.univ)
    (F := F) (F' := F') (bound := bound)
    Filter.univ_mem
    (Filter.Eventually.of_forall fun ε ↦ by
      rw [Set.uIoc_of_le Real.two_pi_pos.le]
      exact hF_meas ε)
    hF_int
    (by
      rw [Set.uIoc_of_le Real.two_pi_pos.le]
      exact hF'_meas)
    (Filter.Eventually.of_forall fun α _ ε _ ↦ h_bound ε α)
    hbound_int
    (Filter.Eventually.of_forall fun α _ ε _ ↦ h_diff ε α)
  exact hres.2

/-- Global dominated differentiation under the product-measure integral on
`(0, 2π] × (0, 2π]`. -/
theorem hasDerivAt_prodIntegral_two_pi_of_dominated
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {F F' : ℝ → ℝ × ℝ → E'} {bound : ℝ × ℝ → ℝ} {ε₀ : ℝ}
    (hF_meas : ∀ ε : ℝ, AEStronglyMeasurable (F ε)
      ((volume.restrict (Set.Ioc 0 (2 * Real.pi))).prod
        (volume.restrict (Set.Ioc 0 (2 * Real.pi)))))
    (hF_int : Integrable (F ε₀)
      ((volume.restrict (Set.Ioc 0 (2 * Real.pi))).prod
        (volume.restrict (Set.Ioc 0 (2 * Real.pi)))))
    (hF'_meas : AEStronglyMeasurable (F' ε₀)
      ((volume.restrict (Set.Ioc 0 (2 * Real.pi))).prod
        (volume.restrict (Set.Ioc 0 (2 * Real.pi)))))
    (h_bound : ∀ ε : ℝ, ∀ p : ℝ × ℝ, ‖F' ε p‖ ≤ bound p)
    (hbound_int : Integrable bound
      ((volume.restrict (Set.Ioc 0 (2 * Real.pi))).prod
        (volume.restrict (Set.Ioc 0 (2 * Real.pi)))))
    (h_diff : ∀ ε : ℝ, ∀ p : ℝ × ℝ, HasDerivAt (fun t ↦ F t p) (F' ε p) ε) :
    HasDerivAt
      (fun ε ↦ ∫ p : ℝ × ℝ, F ε p ∂((volume.restrict (Set.Ioc 0 (2 * Real.pi))).prod
        (volume.restrict (Set.Ioc 0 (2 * Real.pi)))))
      (∫ p : ℝ × ℝ, F' ε₀ p ∂((volume.restrict (Set.Ioc 0 (2 * Real.pi))).prod
        (volume.restrict (Set.Ioc 0 (2 * Real.pi)))))
      ε₀ :=
  (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (x₀ := ε₀) (s := Set.univ) (F := F) (F' := F') (bound := bound)
    Filter.univ_mem
    (Filter.Eventually.of_forall hF_meas)
    hF_int
    hF'_meas
    (Filter.Eventually.of_forall fun p ε _ ↦ h_bound ε p)
    hbound_int
    (Filter.Eventually.of_forall fun p ε _ ↦ h_diff ε p)).2

/-! ### 3. Order Parameter Bounds and Velocity Reformulations -/

private lemma norm_inv_two_pi_mul_integral_le_one (f : ℝ → ℂ) (hf : ∀ t, ‖f t‖ = 1) :
    ‖(2 * Real.pi : ℂ)⁻¹ * ∫ α in (0 : ℝ)..(2 * Real.pi), f α‖ ≤ 1 := by
  by_cases hInt : IntervalIntegrable f volume 0 (2 * Real.pi)
  · have hpi : (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
    rw [hpi, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.two_pi_pos]
    have hnorm := intervalIntegral.norm_integral_le_integral_norm
      (f := f) (μ := volume) Real.two_pi_pos.le
    have hcongr : ∫ α in (0 : ℝ)..(2 * Real.pi), ‖f α‖ = 2 * Real.pi := by
      simp [hf]
    rw [hcongr] at hnorm
    calc
      (2 * Real.pi)⁻¹ * ‖∫ α in (0 : ℝ)..(2 * Real.pi), f α‖
          ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi) := by gcongr
      _ = 1 := inv_mul_cancel₀ Real.two_pi_pos.ne'
  · rw [intervalIntegral.integral_undef hInt, mul_zero, norm_zero]
    exact zero_le_one

/-- Nonnegativity of `contOrderParamPlus`. -/
theorem contOrderParamPlus_nonneg (x θ : ℝ → ℝ) :
    0 ≤ contOrderParamPlus x θ :=
  norm_nonneg _

/-- Nonnegativity of `contOrderParamMinus`. -/
theorem contOrderParamMinus_nonneg (x θ : ℝ → ℝ) :
    0 ≤ contOrderParamMinus x θ :=
  norm_nonneg _

/-- Upper bound `S_+ ≤ 1` for the continuum order parameter. -/
theorem contOrderParamPlus_le_one (x θ : ℝ → ℝ) :
    contOrderParamPlus x θ ≤ 1 := by
  rw [contOrderParamPlus_apply, contOrderMeanPlus_apply]
  exact norm_inv_two_pi_mul_integral_le_one _ fun α ↦ norm_exp_I_ofReal (x α + θ α)

/-- Upper bound `S_- ≤ 1` for the continuum order parameter. -/
theorem contOrderParamMinus_le_one (x θ : ℝ → ℝ) :
    contOrderParamMinus x θ ≤ 1 := by
  rw [contOrderParamMinus_apply, contOrderMeanMinus_apply]
  exact norm_inv_two_pi_mul_integral_le_one _ fun α ↦ norm_exp_I_ofReal (x α - θ α)

private lemma im_inv_two_pi_integral_exp_sub (f : ℝ → ℝ) (c : ℝ)
    (hf : AEStronglyMeasurable f (volume.restrict (Set.Ioc 0 (2 * Real.pi)))) :
    (((2 * Real.pi : ℂ)⁻¹ *
        ∫ β in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (f β : ℂ))) *
        Complex.exp (-Complex.I * (c : ℂ))).im =
      (2 * Real.pi)⁻¹ * ∫ β in (0 : ℝ)..(2 * Real.pi), Real.sin (f β - c) := by
  have hInt : IntervalIntegrable (fun β ↦ Complex.exp (Complex.I * (f β : ℂ)))
      volume 0 (2 * Real.pi) :=
    intervalIntegrable_exp_I_ofReal hf
  rw [mul_assoc, ← intervalIntegral.integral_mul_const]
  have hcongr :
      (∫ β in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (Complex.I * (f β : ℂ)) * Complex.exp (-Complex.I * (c : ℂ))) =
        ∫ β in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * ((f β - c : ℝ) : ℂ)) := by
    refine intervalIntegral.integral_congr fun β _ ↦ ?_
    rw [← Complex.exp_add, Complex.ofReal_sub]
    ring_nf
  have hIntSub : IntervalIntegrable (fun β ↦ Complex.exp (Complex.I * ((f β - c : ℝ) : ℂ)))
      volume 0 (2 * Real.pi) :=
    intervalIntegrable_exp_I_ofReal (hf.sub aestronglyMeasurable_const)
  rw [hcongr]
  have hreal : (2 * Real.pi : ℂ)⁻¹ = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hreal, Complex.im_ofReal_mul]
  have him :
      (∫ β in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * ((f β - c : ℝ) : ℂ))).im =
        ∫ β in (0 : ℝ)..(2 * Real.pi), Real.sin (f β - c) := by
    have hcomm := (intervalIntegral.intervalIntegral_im (f := fun β ↦
      Complex.exp (Complex.I * ((f β - c : ℝ) : ℂ))) (μ := volume) (a := 0)
      (b := 2 * Real.pi) hIntSub).symm
    change (∫ β in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (Complex.I * ((f β - c : ℝ) : ℂ))).im =
      ∫ β in (0 : ℝ)..(2 * Real.pi), (Complex.exp (Complex.I * ((f β - c : ℝ) : ℂ))).im at hcomm
    rw [hcomm]
    refine intervalIntegral.integral_congr fun β _ ↦ ?_
    exact exp_I_ofReal_im (f β - c)
  rw [him]

/-- Complex mean-field reformulation of the continuum spatial velocity field `contXVel`. -/
theorem contXVel_eq_complex (E K : ℝ) {x θ : ℝ → ℝ}
    (hx : AEStronglyMeasurable x (volume.restrict (Set.Ioc 0 (2 * Real.pi))))
    (hθ : AEStronglyMeasurable θ (volume.restrict (Set.Ioc 0 (2 * Real.pi))))
    (α : ℝ) :
    contXVel E K x θ α =
      E + Real.sin (α - x α) +
        (K / 2) *
          ((contOrderMeanPlus x θ * Complex.exp (-Complex.I * ((x α + θ α : ℝ) : ℂ))).im +
            (contOrderMeanMinus x θ * Complex.exp (-Complex.I * ((x α - θ α : ℝ) : ℂ))).im) := by
  rw [contXVel_apply, contOrderMeanPlus_apply, contOrderMeanMinus_apply,
    im_inv_two_pi_integral_exp_sub (fun β ↦ x β + θ β) (x α + θ α) (hx.add hθ),
    im_inv_two_pi_integral_exp_sub (fun β ↦ x β - θ β) (x α - θ α) (hx.sub hθ)]
  have h1 : IntervalIntegrable (fun β ↦ Real.sin ((x β + θ β) - (x α + θ α)))
      volume 0 (2 * Real.pi) :=
    intervalIntegrable_sin_of_aestronglyMeasurable ((hx.add hθ).sub aestronglyMeasurable_const)
  have h2 : IntervalIntegrable (fun β ↦ Real.sin ((x β - θ β) - (x α - θ α)))
      volume 0 (2 * Real.pi) :=
    intervalIntegrable_sin_of_aestronglyMeasurable ((hx.sub hθ).sub aestronglyMeasurable_const)
  have htrig :
      (∫ β in (0 : ℝ)..(2 * Real.pi), Real.sin (x β - x α) * Real.cos (θ β - θ α)) =
        (1 / 2) * ∫ β in (0 : ℝ)..(2 * Real.pi),
          (Real.sin ((x β + θ β) - (x α + θ α)) + Real.sin ((x β - θ β) - (x α - θ α))) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun β _ ↦ ?_
    have hmul := Real.two_mul_sin_mul_cos (x β - x α) (θ β - θ α)
    have hsub : (x β - x α) - (θ β - θ α) = (x β - θ β) - (x α - θ α) := by ring
    have hadd : (x β - x α) + (θ β - θ α) = (x β + θ β) - (x α + θ α) := by ring
    rw [hsub, hadd] at hmul
    linarith
  rw [htrig, intervalIntegral.integral_add h1 h2]
  ring

/-- Complex mean-field reformulation of the continuum phase velocity field `contThetaVel`. -/
theorem contThetaVel_eq_complex (E K : ℝ) (Γ : ℝ → ℝ) {x θ : ℝ → ℝ}
    (hx : AEStronglyMeasurable x (volume.restrict (Set.Ioc 0 (2 * Real.pi))))
    (hθ : AEStronglyMeasurable θ (volume.restrict (Set.Ioc 0 (2 * Real.pi))))
    (α : ℝ) :
    contThetaVel E K Γ x θ α =
      E + Real.sin (Γ α - θ α) +
        (K / 2) *
          ((contOrderMeanPlus x θ * Complex.exp (-Complex.I * ((x α + θ α : ℝ) : ℂ))).im -
            (contOrderMeanMinus x θ * Complex.exp (-Complex.I * ((x α - θ α : ℝ) : ℂ))).im) := by
  rw [contThetaVel_apply, contOrderMeanPlus_apply, contOrderMeanMinus_apply,
    im_inv_two_pi_integral_exp_sub (fun β ↦ x β + θ β) (x α + θ α) (hx.add hθ),
    im_inv_two_pi_integral_exp_sub (fun β ↦ x β - θ β) (x α - θ α) (hx.sub hθ)]
  have h1 : IntervalIntegrable (fun β ↦ Real.sin ((x β + θ β) - (x α + θ α)))
      volume 0 (2 * Real.pi) :=
    intervalIntegrable_sin_of_aestronglyMeasurable ((hx.add hθ).sub aestronglyMeasurable_const)
  have h2 : IntervalIntegrable (fun β ↦ Real.sin ((x β - θ β) - (x α - θ α)))
      volume 0 (2 * Real.pi) :=
    intervalIntegrable_sin_of_aestronglyMeasurable ((hx.sub hθ).sub aestronglyMeasurable_const)
  have htrig :
      (∫ β in (0 : ℝ)..(2 * Real.pi), Real.sin (θ β - θ α) * Real.cos (x β - x α)) =
        (1 / 2) * ∫ β in (0 : ℝ)..(2 * Real.pi),
          (Real.sin ((x β + θ β) - (x α + θ α)) - Real.sin ((x β - θ β) - (x α - θ α))) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun β _ ↦ ?_
    have hmul := Real.two_mul_sin_mul_cos (θ β - θ α) (x β - x α)
    have hsub : (θ β - θ α) - (x β - x α) = -((x β - θ β) - (x α - θ α)) := by ring
    have hadd : (θ β - θ α) + (x β - x α) = (x β + θ β) - (x α + θ α) := by ring
    rw [hsub, hadd, Real.sin_neg] at hmul
    linarith
  rw [htrig, intervalIntegral.integral_sub h1 h2]
  ring

/-- Polar factorization of `contOrderMeanPlus` using `Complex.arg`. -/
theorem contOrderMeanPlus_polar_arg (x θ : ℝ → ℝ) :
    contOrderMeanPlus x θ =
      (contOrderParamPlus x θ : ℂ) *
        Complex.exp (Complex.I * ((contOrderMeanPlus x θ).arg : ℂ)) := by
  rw [contOrderParamPlus_apply, mul_comm Complex.I]
  exact (Complex.norm_mul_exp_arg_mul_I (contOrderMeanPlus x θ)).symm

/-- Polar factorization of `contOrderMeanMinus` using `Complex.arg`. -/
theorem contOrderMeanMinus_polar_arg (x θ : ℝ → ℝ) :
    contOrderMeanMinus x θ =
      (contOrderParamMinus x θ : ℂ) *
        Complex.exp (Complex.I * ((contOrderMeanMinus x θ).arg : ℂ)) := by
  rw [contOrderParamMinus_apply, mul_comm Complex.I]
  exact (Complex.norm_mul_exp_arg_mul_I (contOrderMeanMinus x θ)).symm

private lemma im_polar_mul_exp_neg (S Φ ψ : ℝ) :
    ((S : ℂ) * Complex.exp (Complex.I * (Φ : ℂ)) *
        Complex.exp (-Complex.I * (ψ : ℂ))).im =
      S * Real.sin (Φ - ψ) := by
  have hexp :
      Complex.exp (Complex.I * (Φ : ℂ)) * Complex.exp (-Complex.I * (ψ : ℂ)) =
        Complex.exp (Complex.I * ((Φ - ψ : ℝ) : ℂ)) := by
    rw [← Complex.exp_add, Complex.ofReal_sub]
    ring_nf
  rw [mul_assoc, hexp, Complex.im_ofReal_mul, exp_I_ofReal_im]

/-- Polar order-parameter reformulation of `contXVel` for any choice of polar angles
$\Phi_+, \Phi_-$ representing $W_\pm = S_\pm e^{i\Phi_\pm}$. -/
theorem contXVel_eq_polar (E K : ℝ) {x θ : ℝ → ℝ}
    (hx : AEStronglyMeasurable x (volume.restrict (Set.Ioc 0 (2 * Real.pi))))
    (hθ : AEStronglyMeasurable θ (volume.restrict (Set.Ioc 0 (2 * Real.pi))))
    {Φ_plus Φ_minus : ℝ}
    (hplus :
      contOrderMeanPlus x θ =
        (contOrderParamPlus x θ : ℂ) * Complex.exp (Complex.I * (Φ_plus : ℂ)))
    (hminus :
      contOrderMeanMinus x θ =
        (contOrderParamMinus x θ : ℂ) * Complex.exp (Complex.I * (Φ_minus : ℂ)))
    (α : ℝ) :
    contXVel E K x θ α =
      E + Real.sin (α - x α) +
        (K / 2) * contOrderParamPlus x θ * Real.sin (Φ_plus - (x α + θ α)) +
        (K / 2) * contOrderParamMinus x θ * Real.sin (Φ_minus - (x α - θ α)) := by
  rw [contXVel_eq_complex E K hx hθ α, hplus, hminus, im_polar_mul_exp_neg, im_polar_mul_exp_neg]
  ring

/-- Polar order-parameter reformulation of `contThetaVel` for any choice of polar angles
$\Phi_+, \Phi_-$ representing $W_\pm = S_\pm e^{i\Phi_\pm}$. -/
theorem contThetaVel_eq_polar (E K : ℝ) (Γ : ℝ → ℝ) {x θ : ℝ → ℝ}
    (hx : AEStronglyMeasurable x (volume.restrict (Set.Ioc 0 (2 * Real.pi))))
    (hθ : AEStronglyMeasurable θ (volume.restrict (Set.Ioc 0 (2 * Real.pi))))
    {Φ_plus Φ_minus : ℝ}
    (hplus :
      contOrderMeanPlus x θ =
        (contOrderParamPlus x θ : ℂ) * Complex.exp (Complex.I * (Φ_plus : ℂ)))
    (hminus :
      contOrderMeanMinus x θ =
        (contOrderParamMinus x θ : ℂ) * Complex.exp (Complex.I * (Φ_minus : ℂ)))
    (α : ℝ) :
    contThetaVel E K Γ x θ α =
      E + Real.sin (Γ α - θ α) +
        (K / 2) * contOrderParamPlus x θ * Real.sin (Φ_plus - (x α + θ α)) -
        (K / 2) * contOrderParamMinus x θ * Real.sin (Φ_minus - (x α - θ α)) := by
  rw [contThetaVel_eq_complex E K Γ hx hθ α, hplus, hminus, im_polar_mul_exp_neg,
    im_polar_mul_exp_neg]
  ring

end Papers.arxiv_2312_07014
