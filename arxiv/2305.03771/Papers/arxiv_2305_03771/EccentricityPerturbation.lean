module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayak Datta, "Horizon fluxes of binary
   black holes in eccentric orbits", arXiv:2305.03771 (v2), https://arxiv.org/abs/2305.03771v2.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.Monotone

/-!
# Perturbative Eccentricity Evolution

Formalization of Section 5A (Equations (22)–(27)) of Sayak Datta,
*Horizon fluxes of binary black holes in eccentric orbits* (`arXiv:2305.03771v2`), under
standard Lean axioms: integrating factors (`eccFactorA`, `eccFactorA2`, `eccFactorBSub`),
exact logarithmic integral equation, closed-form and $\mathcal{O}(e_0^5)$ truncated Bernoulli
solutions, two-sided real Grönwall inequalities, uniform $\mathcal{O}(e_0)$ bounds and
positivity for the perturbed ODE, and $\mathcal{O}(e_0^3)$, $\mathcal{O}(e_0^5)$, and
$\mathcal{O}(e_0^4)$ asymptotic expansions.
-/

public section

namespace Papers.arxiv_2305_03771

open Filter MeasureTheory Set
open scoped Topology

/-! ## Integrating Factors -/

/-- First integrating factor `A(ξ) = exp (F₁ ξ)` in the perturbative eccentricity expansion. -/
noncomputable def eccFactorA (F₁ : ℝ → ℝ) (ξ : ℝ) : ℝ := Real.exp (F₁ ξ)

/-- Definitional equality for `eccFactorA`. -/
theorem eccFactorA_def : eccFactorA = fun F₁ ξ ↦ Real.exp (F₁ ξ) := by rfl

/-- Pointwise evaluation of `eccFactorA`. -/
@[simp, grind =]
theorem eccFactorA_apply (F₁ : ℝ → ℝ) (ξ : ℝ) : eccFactorA F₁ ξ = Real.exp (F₁ ξ) := by rfl

/-- Positivity of `eccFactorA`. -/
theorem eccFactorA_pos (F₁ : ℝ → ℝ) (ξ : ℝ) : 0 < eccFactorA F₁ ξ := Real.exp_pos _

/-- Non-vanishing of `eccFactorA`. -/
theorem eccFactorA_ne_zero (F₁ : ℝ → ℝ) (ξ : ℝ) : eccFactorA F₁ ξ ≠ 0 :=
  (eccFactorA_pos F₁ ξ).ne'

/-- Second integrating factor `A₂(ξ) = exp (2 * F₁ ξ)`. -/
noncomputable def eccFactorA2 (F₁ : ℝ → ℝ) (ξ : ℝ) : ℝ := Real.exp (2 * F₁ ξ)

/-- Definitional equality for `eccFactorA2`. -/
theorem eccFactorA2_def : eccFactorA2 = fun F₁ ξ ↦ Real.exp (2 * F₁ ξ) := by rfl

/-- Pointwise evaluation of `eccFactorA2`. -/
@[simp, grind =]
theorem eccFactorA2_apply (F₁ : ℝ → ℝ) (ξ : ℝ) :
    eccFactorA2 F₁ ξ = Real.exp (2 * F₁ ξ) := by rfl

/-- Positivity of `eccFactorA2`. -/
theorem eccFactorA2_pos (F₁ : ℝ → ℝ) (ξ : ℝ) : 0 < eccFactorA2 F₁ ξ := Real.exp_pos _

/-- Non-vanishing of `eccFactorA2`. -/
theorem eccFactorA2_ne_zero (F₁ : ℝ → ℝ) (ξ : ℝ) : eccFactorA2 F₁ ξ ≠ 0 :=
  (eccFactorA2_pos F₁ ξ).ne'

/-- Relation `A₂(ξ) = A(ξ)²`. -/
theorem eccFactorA2_eq_sq (F₁ : ℝ → ℝ) (ξ : ℝ) : eccFactorA2 F₁ ξ = eccFactorA F₁ ξ ^ 2 := by
  rw [eccFactorA2_apply, eccFactorA_apply, two_mul, Real.exp_add, sq]

/-- Definite integral increment `∫ s in ξ₀..ξ, exp (2 * F₁ s) * f₃ s` for `B(ξ) - B(ξ₀)`. -/
noncomputable def eccFactorBSub (F₁ f₃ : ℝ → ℝ) (ξ₀ ξ : ℝ) : ℝ :=
  ∫ s in ξ₀..ξ, Real.exp (2 * F₁ s) * f₃ s

/-- Definitional equality for `eccFactorBSub`. -/
theorem eccFactorBSub_def :
    eccFactorBSub = fun F₁ f₃ ξ₀ ξ ↦ ∫ s in ξ₀..ξ, Real.exp (2 * F₁ s) * f₃ s := by rfl

/-- Pointwise evaluation of `eccFactorBSub`. -/
@[simp, grind =]
theorem eccFactorBSub_apply (F₁ f₃ : ℝ → ℝ) (ξ₀ ξ : ℝ) :
    eccFactorBSub F₁ f₃ ξ₀ ξ = ∫ s in ξ₀..ξ, Real.exp (2 * F₁ s) * f₃ s := by rfl

/-- Vanishing of `eccFactorBSub` when the endpoints coincide. -/
theorem eccFactorBSub_self (F₁ f₃ : ℝ → ℝ) (ξ : ℝ) : eccFactorBSub F₁ f₃ ξ ξ = 0 := by
  rw [eccFactorBSub_apply, intervalIntegral.integral_same]

/-- Antisymmetry of `eccFactorBSub` under swapping endpoints. -/
theorem eccFactorBSub_swap (F₁ f₃ : ℝ → ℝ) (ξ₀ ξ : ℝ) :
    eccFactorBSub F₁ f₃ ξ₀ ξ = -eccFactorBSub F₁ f₃ ξ ξ₀ := by
  rw [eccFactorBSub_apply, eccFactorBSub_apply, intervalIntegral.integral_symm]

/-- Fundamental theorem of calculus for an antiderivative `B` of `exp (2 * F₁) * f₃`. -/
theorem antideriv_sub_eq_eccFactorBSub {a b ξ₀ ξ : ℝ} (hξ₀ : ξ₀ ∈ Icc a b) (hξ : ξ ∈ Icc a b)
    {F₁ f₃ B : ℝ → ℝ} (hF₁ : ContinuousOn F₁ (Icc a b)) (hf₃ : ContinuousOn f₃ (Icc a b))
    (hB : ∀ s ∈ Icc a b, HasDerivAt B (Real.exp (2 * F₁ s) * f₃ s) s) :
    B ξ - B ξ₀ = eccFactorBSub F₁ f₃ ξ₀ ξ := by
  have hu := uIcc_subset_Icc hξ₀ hξ
  have hcont : ContinuousOn (fun s ↦ Real.exp (2 * F₁ s) * f₃ s) (uIcc ξ₀ ξ) :=
    ((Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hF₁)).mul hf₃).mono hu
  rw [eccFactorBSub_apply]
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs ↦ hB s (hu hs)) hcont.intervalIntegrable).symm

/-- Equivalence between the `B`-difference third-order coefficient and `eccFactorBSub`. -/
theorem eccThirdOrderCoeff_eq_eccFactorBSub {a b ξ₀ ξ : ℝ} (hξ₀ : ξ₀ ∈ Icc a b)
    (hξ : ξ ∈ Icc a b) {F₁ f₃ B : ℝ → ℝ} (hF₁ : ContinuousOn F₁ (Icc a b))
    (hf₃ : ContinuousOn f₃ (Icc a b))
    (hB : ∀ s ∈ Icc a b, HasDerivAt B (Real.exp (2 * F₁ s) * f₃ s) s) :
    (eccFactorA F₁ ξ * B ξ) / (eccFactorA F₁ ξ₀ * eccFactorA2 F₁ ξ₀) -
        (eccFactorA F₁ ξ * B ξ₀) / (eccFactorA F₁ ξ₀ * eccFactorA2 F₁ ξ₀) =
      (eccFactorA F₁ ξ / eccFactorA F₁ ξ₀) *
        (eccFactorBSub F₁ f₃ ξ₀ ξ / eccFactorA2 F₁ ξ₀) := by
  rw [← antideriv_sub_eq_eccFactorBSub hξ₀ hξ hF₁ hf₃ hB]; ring

/-! ## Exact Logarithmic Integral Equation -/

/-- Exact logarithmic integral representation for a positive solution of
`y' = y * f₁ + y^3 * f₃ + R`. -/
theorem log_ratio_eq_integral {a b ξ₀ ξ : ℝ} (hξ₀ : ξ₀ ∈ Icc a b) (hξ : ξ ∈ Icc a b)
    {y F₁ f₁ f₃ R : ℝ → ℝ} (hy_pos : ∀ s ∈ Icc a b, 0 < y s)
    (hy_ode : ∀ s ∈ Icc a b, HasDerivAt y (y s * f₁ s + y s ^ 3 * f₃ s + R s) s)
    (hF₁ : ∀ s ∈ Icc a b, HasDerivAt F₁ (f₁ s) s) (hf₃ : ContinuousOn f₃ (Icc a b))
    (hR : ContinuousOn R (Icc a b)) :
    Real.log (y ξ / y ξ₀) =
      (F₁ ξ - F₁ ξ₀) + ∫ s in ξ₀..ξ, (y s ^ 2 * f₃ s + R s / y s) := by
  have hu := uIcc_subset_Icc hξ₀ hξ
  have hy_cont : ContinuousOn y (Icc a b) :=
    fun s hs ↦ (hy_ode s hs).continuousAt.continuousWithinAt
  have hy_ne : ∀ s ∈ Icc a b, y s ≠ 0 := fun s hs ↦ (hy_pos s hs).ne'
  have hint : ContinuousOn (fun s ↦ y s ^ 2 * f₃ s + R s / y s) (uIcc ξ₀ ξ) :=
    (((hy_cont.pow 2).mul hf₃).add (hR.div hy_cont hy_ne)).mono hu
  have hderiv : ∀ s ∈ uIcc ξ₀ ξ,
      HasDerivAt (fun t ↦ Real.log (y t) - F₁ t) (y s ^ 2 * f₃ s + R s / y s) s := fun s hs ↦ by
    have hys := hy_ne s (hu hs)
    convert ((hy_ode s (hu hs)).log hys).sub (hF₁ s (hu hs)) using 1; field_simp; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint.intervalIntegrable
  rw [Real.log_div (hy_ne ξ hξ) (hy_ne ξ₀ hξ₀)]; linarith

/-- Expanded logarithmic integral form with `∫ s in ξ₀..ξ, f₁ s` separated out. -/
theorem log_ratio_eq_add_integrals {a b ξ₀ ξ : ℝ} (hξ₀ : ξ₀ ∈ Icc a b) (hξ : ξ ∈ Icc a b)
    {y F₁ f₁ f₃ R : ℝ → ℝ} (hy_pos : ∀ s ∈ Icc a b, 0 < y s)
    (hy_ode : ∀ s ∈ Icc a b, HasDerivAt y (y s * f₁ s + y s ^ 3 * f₃ s + R s) s)
    (hF₁ : ∀ s ∈ Icc a b, HasDerivAt F₁ (f₁ s) s) (hf₁ : ContinuousOn f₁ (Icc a b))
    (hf₃ : ContinuousOn f₃ (Icc a b)) (hR : ContinuousOn R (Icc a b)) :
    Real.log (y ξ / y ξ₀) =
      (∫ s in ξ₀..ξ, f₁ s) + ∫ s in ξ₀..ξ, (y s ^ 2 * f₃ s + R s / y s) := by
  have hu := uIcc_subset_Icc hξ₀ hξ
  rw [← (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs ↦ hF₁ s (hu hs))
    (hf₁.mono hu).intervalIntegrable).symm]
  exact log_ratio_eq_integral hξ₀ hξ hy_pos hy_ode hF₁ hf₃ hR

/-- Exponentiated integral representation for a positive solution of
`y' = y * f₁ + y^3 * f₃ + R`. -/
theorem eq_mul_eccFactorA_mul_exp_integral {a b ξ₀ ξ : ℝ} (hξ₀ : ξ₀ ∈ Icc a b) (hξ : ξ ∈ Icc a b)
    {y F₁ f₁ f₃ R : ℝ → ℝ} (hy_pos : ∀ s ∈ Icc a b, 0 < y s)
    (hy_ode : ∀ s ∈ Icc a b, HasDerivAt y (y s * f₁ s + y s ^ 3 * f₃ s + R s) s)
    (hF₁ : ∀ s ∈ Icc a b, HasDerivAt F₁ (f₁ s) s) (hf₃ : ContinuousOn f₃ (Icc a b))
    (hR : ContinuousOn R (Icc a b)) :
    y ξ = y ξ₀ * (eccFactorA F₁ ξ / eccFactorA F₁ ξ₀) *
      Real.exp (∫ s in ξ₀..ξ, (y s ^ 2 * f₃ s + R s / y s)) := by
  have hexp := congrArg Real.exp (log_ratio_eq_integral hξ₀ hξ hy_pos hy_ode hF₁ hf₃ hR)
  rw [Real.exp_log (div_pos (hy_pos ξ hξ) (hy_pos ξ₀ hξ₀)), Real.exp_add, Real.exp_sub] at hexp
  have hy0 : y ξ₀ ≠ 0 := (hy_pos ξ₀ hξ₀).ne'
  rw [eccFactorA_apply, eccFactorA_apply]
  calc y ξ = y ξ₀ * (y ξ / y ξ₀) := by field_simp
    _ = y ξ₀ * (Real.exp (F₁ ξ) / Real.exp (F₁ ξ₀)) *
          Real.exp (∫ s in ξ₀..ξ, (y s ^ 2 * f₃ s + R s / y s)) := by rw [hexp]; ring

/-! ## Exact Truncated Bernoulli ODE (`R = 0`) -/

/-- Exact inverse-square relation `A₂(ξ) / y(ξ)² = A₂(ξ₀) / e₀² - 2 * (B(ξ) - B(ξ₀))` for
the truncated Bernoulli ODE `y' = y * f₁ + y^3 * f₃`. -/
theorem bernoulli_inv_sq_eq {a b ξ₀ ξ e₀ : ℝ} (hξ₀ : ξ₀ ∈ Icc a b) (hξ : ξ ∈ Icc a b)
    {y F₁ B f₁ f₃ : ℝ → ℝ} (hy_ne : ∀ s ∈ Icc a b, y s ≠ 0) (hy₀ : y ξ₀ = e₀)
    (hy_ode : ∀ s ∈ Icc a b, HasDerivAt y (y s * f₁ s + y s ^ 3 * f₃ s) s)
    (hF₁ : ∀ s ∈ Icc a b, HasDerivAt F₁ (f₁ s) s)
    (hB : ∀ s ∈ Icc a b, HasDerivAt B (Real.exp (2 * F₁ s) * f₃ s) s) :
    eccFactorA2 F₁ ξ / y ξ ^ 2 = eccFactorA2 F₁ ξ₀ / e₀ ^ 2 - 2 * (B ξ - B ξ₀) := by
  let g : ℝ → ℝ := fun s ↦ Real.exp (2 * F₁ s) / y s ^ 2 + 2 * B s
  have hg : ∀ s ∈ Icc a b, HasDerivAt g 0 s := fun s hs ↦ by
    have hden : HasDerivAt (fun t ↦ y t ^ 2) (2 * y s * (y s * f₁ s + y s ^ 3 * f₃ s)) s := by
      convert (hy_ode s hs).pow 2 using 1; ring
    have hys := hy_ne s hs
    convert (((hF₁ s hs).const_mul 2).exp.div hden (pow_ne_zero 2 hys)).add
      ((hB s hs).const_mul 2) using 1; field_simp; ring
  have hconst : g ξ = g ξ₀ := by
    have hnorm := (convex_Icc a b).norm_image_sub_le_of_norm_deriv_le
      (fun s hs ↦ (hg s hs).differentiableAt)
      (fun s hs ↦ by rw [(hg s hs).deriv, norm_zero]) hξ₀ hξ
    simpa [sub_eq_zero] using hnorm
  simp only [g, hy₀] at hconst; simp only [eccFactorA2_apply]; linarith

/-- Positivity of the closed-form Bernoulli radicand `1 - 2 * e₀² * (B(ξ) - B(ξ₀)) / A₂(ξ₀)`
whenever `y` remains positive on `[a, b]`. -/
theorem bernoulli_radicand_pos {a b ξ₀ ξ e₀ : ℝ} (hξ₀ : ξ₀ ∈ Icc a b) (hξ : ξ ∈ Icc a b)
    {y F₁ B f₁ f₃ : ℝ → ℝ} (hy_pos : ∀ s ∈ Icc a b, 0 < y s) (hy₀ : y ξ₀ = e₀)
    (hy_ode : ∀ s ∈ Icc a b, HasDerivAt y (y s * f₁ s + y s ^ 3 * f₃ s) s)
    (hF₁ : ∀ s ∈ Icc a b, HasDerivAt F₁ (f₁ s) s)
    (hB : ∀ s ∈ Icc a b, HasDerivAt B (Real.exp (2 * F₁ s) * f₃ s) s) :
    0 < 1 - 2 * e₀ ^ 2 * (B ξ - B ξ₀) / eccFactorA2 F₁ ξ₀ := by
  have he₀ : 0 < e₀ := hy₀ ▸ hy_pos ξ₀ hξ₀
  have hinv := bernoulli_inv_sq_eq hξ₀ hξ (fun s hs ↦ (hy_pos s hs).ne') hy₀ hy_ode hF₁ hB
  rw [show 1 - 2 * e₀ ^ 2 * (B ξ - B ξ₀) / eccFactorA2 F₁ ξ₀ =
      (e₀ ^ 2 / eccFactorA2 F₁ ξ₀) * (eccFactorA2 F₁ ξ / y ξ ^ 2) by rw [hinv]; field_simp]
  exact mul_pos (div_pos (sq_pos_of_pos he₀) (eccFactorA2_pos F₁ ξ₀))
    (div_pos (eccFactorA2_pos F₁ ξ) (sq_pos_of_pos (hy_pos ξ hξ)))

/-- Closed-form radical solution of the truncated Bernoulli ODE `y' = y * f₁ + y^3 * f₃`. -/
theorem bernoulli_closed_form {a b ξ₀ ξ e₀ : ℝ} (hξ₀ : ξ₀ ∈ Icc a b) (hξ : ξ ∈ Icc a b)
    {y F₁ B f₁ f₃ : ℝ → ℝ} (hy_pos : ∀ s ∈ Icc a b, 0 < y s) (hy₀ : y ξ₀ = e₀)
    (hy_ode : ∀ s ∈ Icc a b, HasDerivAt y (y s * f₁ s + y s ^ 3 * f₃ s) s)
    (hF₁ : ∀ s ∈ Icc a b, HasDerivAt F₁ (f₁ s) s)
    (hB : ∀ s ∈ Icc a b, HasDerivAt B (Real.exp (2 * F₁ s) * f₃ s) s) :
    y ξ = e₀ * (eccFactorA F₁ ξ / eccFactorA F₁ ξ₀) *
      Real.sqrt (1 - 2 * e₀ ^ 2 * (B ξ - B ξ₀) / eccFactorA2 F₁ ξ₀)⁻¹ := by
  have he₀ : 0 < e₀ := hy₀ ▸ hy_pos ξ₀ hξ₀
  have hinv := bernoulli_inv_sq_eq hξ₀ hξ (fun s hs ↦ (hy_pos s hs).ne') hy₀ hy_ode hF₁ hB
  have hd_pos := bernoulli_radicand_pos hξ₀ hξ hy_pos hy₀ hy_ode hF₁ hB
  have hsq :
      (e₀ * (eccFactorA F₁ ξ / eccFactorA F₁ ξ₀) *
          Real.sqrt (1 - 2 * e₀ ^ 2 * (B ξ - B ξ₀) / eccFactorA2 F₁ ξ₀)⁻¹) ^ 2 =
        y ξ ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (inv_nonneg.mpr hd_pos.le),
      show 1 - 2 * e₀ ^ 2 * (B ξ - B ξ₀) / eccFactorA2 F₁ ξ₀ =
        (e₀ ^ 2 / eccFactorA2 F₁ ξ₀) * (eccFactorA2 F₁ ξ / y ξ ^ 2) by rw [hinv]; field_simp,
      div_pow, ← eccFactorA2_eq_sq F₁ ξ, ← eccFactorA2_eq_sq F₁ ξ₀]
    have h1 := eccFactorA2_ne_zero F₁ ξ
    have h0 := eccFactorA2_ne_zero F₁ ξ₀
    have hyξ := (hy_pos ξ hξ).ne'
    field_simp [he₀.ne']
  have hrhs : 0 ≤ e₀ * (eccFactorA F₁ ξ / eccFactorA F₁ ξ₀) *
      Real.sqrt (1 - 2 * e₀ ^ 2 * (B ξ - B ξ₀) / eccFactorA2 F₁ ξ₀)⁻¹ :=
    mul_nonneg (mul_nonneg he₀.le
      (div_pos (eccFactorA_pos F₁ ξ) (eccFactorA_pos F₁ ξ₀)).le) (Real.sqrt_nonneg _)
  exact (sq_eq_sq₀ (hy_pos ξ hξ).le hrhs).mp hsq.symm

private lemma inv_sqrt_one_sub_approx (u : ℝ) (hu : |u| ≤ 1 / 2) :
    |Real.sqrt (1 - u)⁻¹ - (1 + u / 2)| ≤ Real.sqrt 2 * u ^ 2 := by
  have h1u : 0 < 1 - u := by linarith [(abs_le.mp hu).2]
  have hs : 0 < Real.sqrt (1 - u) := Real.sqrt_pos.mpr h1u
  have hden_ge : 1 ≤ 1 + (1 + u / 2) * Real.sqrt (1 - u) := by nlinarith [(abs_le.mp hu).1, hs]
  let D : ℝ := Real.sqrt (1 - u) * (1 + (1 + u / 2) * Real.sqrt (1 - u))
  have hD : 0 < D := mul_pos hs (by linarith)
  have hdiff : Real.sqrt (1 - u)⁻¹ - (1 + u / 2) = u ^ 2 * (3 / 4 + u / 4) / D := by
    refine eq_div_of_mul_eq hD.ne' ?_; rw [Real.sqrt_inv]
    linear_combination (1 + (1 + u / 2) * Real.sqrt (1 - u)) * inv_mul_cancel₀ hs.ne' -
      (1 + u / 2) ^ 2 * Real.sq_sqrt h1u.le
  have hnum : |u ^ 2 * (3 / 4 + u / 4)| ≤ u ^ 2 := by
    have hfac : |3 / 4 + u / 4| ≤ 1 :=
      abs_le.mpr ⟨by linarith [(abs_le.mp hu).1], by linarith [(abs_le.mp hu).2]⟩
    rw [abs_mul, abs_of_nonneg (sq_nonneg u)]
    simpa using mul_le_mul_of_nonneg_left hfac (sq_nonneg u)
  have hs_ge : 1 / Real.sqrt 2 ≤ Real.sqrt (1 - u) := by
    rw [one_div, ← Real.sqrt_inv]
    exact Real.sqrt_le_sqrt (by norm_num; linarith [(abs_le.mp hu).2])
  rw [hdiff, abs_div, abs_of_pos hD]
  calc |u ^ 2 * (3 / 4 + u / 4)| / D ≤ u ^ 2 / (1 / Real.sqrt 2) :=
        div_le_div₀ (sq_nonneg u) hnum (by positivity)
          (hs_ge.trans (le_mul_of_one_le_right hs.le hden_ge))
    _ = Real.sqrt 2 * u ^ 2 := by rw [div_div_eq_mul_div, div_one, mul_comm]

/-- Asymptotic $\mathcal{O}(e_0^5)$ expansion of solutions of the exact truncated Bernoulli
ODE as $e_0 \to 0^+$. -/
theorem bernoulli_third_order_isBigO {a b ξ₀ ξ : ℝ} (hξ₀ : ξ₀ ∈ Icc a b) (hξ : ξ ∈ Icc a b)
    {F₁ B f₁ f₃ : ℝ → ℝ} (hF₁ : ∀ s ∈ Icc a b, HasDerivAt F₁ (f₁ s) s)
    (hB : ∀ s ∈ Icc a b, HasDerivAt B (Real.exp (2 * F₁ s) * f₃ s) s)
    {y : ℝ → ℝ → ℝ}
    (hy : ∀ᶠ e₀ in 𝓝[>] (0 : ℝ),
      (∀ s ∈ Icc a b, 0 < y e₀ s) ∧ y e₀ ξ₀ = e₀ ∧
        ∀ s ∈ Icc a b, HasDerivAt (y e₀) (y e₀ s * f₁ s + y e₀ s ^ 3 * f₃ s) s) :
    (fun e₀ ↦ y e₀ ξ - (e₀ * (eccFactorA F₁ ξ / eccFactorA F₁ ξ₀) +
      e₀ ^ 3 * ((eccFactorA F₁ ξ * B ξ) / (eccFactorA F₁ ξ₀ * eccFactorA2 F₁ ξ₀) -
        (eccFactorA F₁ ξ * B ξ₀) / (eccFactorA F₁ ξ₀ * eccFactorA2 F₁ ξ₀)))) =O[𝓝[>] 0]
      fun e₀ ↦ e₀ ^ 5 := by
  let c : ℝ := 2 * (B ξ - B ξ₀) / eccFactorA2 F₁ ξ₀
  have hsmall : ∀ᶠ e₀ in 𝓝[>] (0 : ℝ), |c * e₀ ^ 2| ≤ 1 / 2 := by
    have hlim : Tendsto (fun e₀ : ℝ ↦ |c * e₀ ^ 2|) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((continuous_const.mul (continuous_pow 2)).abs.tendsto (0 : ℝ)).mono_left
        nhdsWithin_le_nhds
    exact hlim.eventually (ge_mem_nhds (by norm_num))
  rw [Asymptotics.isBigO_iff]
  refine ⟨(eccFactorA F₁ ξ / eccFactorA F₁ ξ₀) * Real.sqrt 2 * c ^ 2, ?_⟩
  filter_upwards [hy, hsmall, self_mem_nhdsWithin] with e₀ ⟨hy_pos, hy₀, hy_ode⟩ hce₀ he₀
  have hA := div_pos (eccFactorA_pos F₁ ξ) (eccFactorA_pos F₁ ξ₀)
  have hdiff :
      y e₀ ξ - (e₀ * (eccFactorA F₁ ξ / eccFactorA F₁ ξ₀) +
        e₀ ^ 3 * ((eccFactorA F₁ ξ * B ξ) / (eccFactorA F₁ ξ₀ * eccFactorA2 F₁ ξ₀) -
          (eccFactorA F₁ ξ * B ξ₀) / (eccFactorA F₁ ξ₀ * eccFactorA2 F₁ ξ₀))) =
        e₀ * (eccFactorA F₁ ξ / eccFactorA F₁ ξ₀) *
          (Real.sqrt (1 - c * e₀ ^ 2)⁻¹ - (1 + c * e₀ ^ 2 / 2)) := by
    rw [bernoulli_closed_form hξ₀ hξ hy_pos hy₀ hy_ode hF₁ hB]; simp only [c]; ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hdiff, abs_mul, abs_of_pos (mul_pos he₀ hA)]
  calc e₀ * (eccFactorA F₁ ξ / eccFactorA F₁ ξ₀) *
        |Real.sqrt (1 - c * e₀ ^ 2)⁻¹ - (1 + c * e₀ ^ 2 / 2)|
      ≤ e₀ * (eccFactorA F₁ ξ / eccFactorA F₁ ξ₀) * (Real.sqrt 2 * (c * e₀ ^ 2) ^ 2) :=
        mul_le_mul_of_nonneg_left (inv_sqrt_one_sub_approx _ hce₀) (mul_pos he₀ hA).le
    _ = _ := by rw [abs_of_pos (pow_pos he₀ 5)]; ring

/-! ## Elementary Real Grönwall Lemma and Perturbed ODE -/

private lemma real_gronwall_right {a b K : ℝ} (hab : a ≤ b) {u u' : ℝ → ℝ}
    (hu : ∀ s ∈ Icc a b, HasDerivAt u (u' s) s) (hb : ∀ s ∈ Icc a b, u' s ≤ K * u s) :
    ∀ s ∈ Icc a b, u s ≤ u a * Real.exp (K * (s - a)) := by
  let v : ℝ → ℝ := fun t ↦ Real.exp (-K * (t - a)) * u t
  have hv_cont : ContinuousOn v (Icc a b) := fun t ht ↦
    ((continuous_const.mul (continuous_id.sub continuous_const)).rexp.continuousAt.mul
      (hu t ht).continuousAt).continuousWithinAt
  have hv_anti : AntitoneOn v (Icc a b) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) hv_cont
    · intro t ht
      have hexp : HasDerivAt (fun r ↦ Real.exp (-K * (r - a)))
          (Real.exp (-K * (t - a)) * -K) t := by
        simpa using (((hasDerivAt_id t).sub_const a).const_mul (-K)).exp
      exact (hexp.mul (hu t (interior_subset ht))).hasDerivWithinAt
    · intro t ht
      rw [show Real.exp (-K * (t - a)) * -K * u t + Real.exp (-K * (t - a)) * u' t =
        Real.exp (-K * (t - a)) * (u' t - K * u t) by ring]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (sub_nonpos.mpr (hb t (interior_subset ht)))
  intro s hs
  have hle := hv_anti (left_mem_Icc.mpr hab) hs hs.1
  simp only [v, sub_self, mul_zero, Real.exp_zero, one_mul] at hle
  calc u s = Real.exp (K * (s - a)) * (Real.exp (-K * (s - a)) * u s) := by
        rw [← mul_assoc, ← Real.exp_add, show K * (s - a) + -K * (s - a) = 0 by ring,
          Real.exp_zero, one_mul]
    _ ≤ u a * Real.exp (K * (s - a)) := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le

/-- Two-sided elementary real Grönwall inequality centered at `ξ₀ ∈ [a, b]`: if
`|u' s| ≤ K * u s` on `[a, b]`, then `u s ≤ u ξ₀ * exp (K * |s - ξ₀|)`. -/
theorem real_gronwall_abs_sub {a b ξ₀ K : ℝ} (hξ₀ : ξ₀ ∈ Icc a b)
    {u u' : ℝ → ℝ} (hu : ∀ s ∈ Icc a b, HasDerivAt u (u' s) s)
    (hbound : ∀ s ∈ Icc a b, |u' s| ≤ K * u s) :
    ∀ s ∈ Icc a b, u s ≤ u ξ₀ * Real.exp (K * |s - ξ₀|) := fun s hs ↦ by
  rcases le_total ξ₀ s with hξ₀s | hsξ₀
  · have h := real_gronwall_right hξ₀.2
      (fun t ht ↦ hu t (Icc_subset_Icc hξ₀.1 le_rfl ht))
      (fun t ht ↦ (le_abs_self _).trans (hbound t (Icc_subset_Icc hξ₀.1 le_rfl ht)))
      s ⟨hξ₀s, hs.2⟩
    rwa [abs_of_nonneg (sub_nonneg.mpr hξ₀s)]
  · have h := real_gronwall_right (K := K) (sub_nonneg.mpr hξ₀.1)
      (u := fun t ↦ u (ξ₀ - t)) (u' := fun t ↦ -u' (ξ₀ - t))
      (fun t ht ↦ by
        have ht' : ξ₀ - t ∈ Icc a b := ⟨by linarith [ht.2], by linarith [ht.1, hξ₀.2]⟩
        have hd := (hu (ξ₀ - t) ht').comp t (((hasDerivAt_id t).neg).const_add ξ₀)
        rw [mul_neg, mul_one] at hd; simpa [Function.comp_def, sub_eq_add_neg] using hd)
      (fun t ht ↦ by
        have ht' : ξ₀ - t ∈ Icc a b := ⟨by linarith [ht.2], by linarith [ht.1, hξ₀.2]⟩
        linarith [(abs_le.mp (hbound (ξ₀ - t) ht')).1])
      (ξ₀ - s) ⟨sub_nonneg.mpr hsξ₀, sub_le_sub_left hs.1 ξ₀⟩
    simpa [abs_of_nonpos (sub_nonpos.mpr hsξ₀)] using h

/-- Grönwall bound for `|y s|` obtained by applying `real_gronwall_abs_sub` to `y s ^ 2`. -/
theorem real_gronwall_sq_abs {a b ξ₀ K : ℝ} (hξ₀ : ξ₀ ∈ Icc a b)
    {y y' : ℝ → ℝ} (hy : ∀ s ∈ Icc a b, HasDerivAt y (y' s) s)
    (hbound : ∀ s ∈ Icc a b, |y' s| ≤ K * |y s|) :
    ∀ s ∈ Icc a b, |y s| ≤ |y ξ₀| * Real.exp (K * |s - ξ₀|) := by
  have hu := real_gronwall_abs_sub hξ₀
    (fun s hs ↦ show HasDerivAt (fun t ↦ y t ^ 2) (2 * y s * y' s) s by
      convert (hy s hs).pow 2 using 1; ring)
    (fun s hs ↦ by
      rw [abs_mul, abs_mul, abs_of_pos two_pos]
      calc 2 * |y s| * |y' s| ≤ 2 * |y s| * (K * |y s|) :=
            mul_le_mul_of_nonneg_left (hbound s hs) (by positivity)
        _ = 2 * K * y s ^ 2 := by rw [← sq_abs (y s)]; ring)
  intro s hs
  have hsq : y s ^ 2 ≤ (|y ξ₀| * Real.exp (K * |s - ξ₀|)) ^ 2 := calc
    y s ^ 2 ≤ y ξ₀ ^ 2 * Real.exp (2 * K * |s - ξ₀|) := hu s hs
    _ = (|y ξ₀| * Real.exp (K * |s - ξ₀|)) ^ 2 := by
        rw [mul_pow, sq_abs, ← Real.exp_nat_mul]; ring_nf
  exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp (by simpa [sq_abs] using hsq)

private lemma exists_nonneg_abs_bound {a b : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) :
    ∃ K ≥ 0, ∀ s ∈ Icc a b, |f s| ≤ K := by
  obtain ⟨K', hK'⟩ := (isCompact_Icc.image_of_continuousOn hf.abs).bddAbove
  exact ⟨max K' 0, le_max_right _ _, fun s hs ↦ (hK' ⟨s, hs, rfl⟩).trans (le_max_left _ _)⟩

private lemma ode_norm_le_right {a b K₁ K₃ C : ℝ} {p : ℕ} (hp : 1 ≤ p)
    (hab : a ≤ b) (hK₁ : 0 ≤ K₁) (hK₃ : 0 ≤ K₃) (hC : 0 ≤ C)
    {y : ℝ → ℝ} (hy : ∀ s ∈ Icc a b, DifferentiableAt ℝ y s)
    (hbound : ∀ s ∈ Icc a b, |deriv y s| ≤ K₁ * |y s| + K₃ * |y s| ^ 3 + C * |y s| ^ p)
    (hsmall : |y a| * Real.exp ((K₁ + K₃ + C) * (b - a)) < 1) :
    ∀ s ∈ Icc a b, |y s| ≤ |y a| * Real.exp ((K₁ + K₃ + C) * (s - a)) := by
  let K : ℝ := K₁ + K₃ + C
  have hK : 0 ≤ K := by positivity
  have hy_cont : ContinuousOn y (Icc a b) := fun s hs ↦ (hy s hs).continuousAt.continuousWithinAt
  let S : Set ℝ := Icc a b ∩ (fun s ↦ |y s|) ⁻¹' Ici 1
  have hlin_of : ∀ b' ∈ Icc a b, (∀ t ∈ Icc a b', |y t| ≤ 1) →
      ∀ t ∈ Icc a b', |deriv y t| ≤ K * |y t| := fun b' hb' h1 t ht ↦ by
    have h3 : |y t| ^ 3 ≤ |y t| := by
      simpa using pow_le_pow_of_le_one (abs_nonneg _) (h1 t ht) (by norm_num : 1 ≤ 3)
    have hp' : |y t| ^ p ≤ |y t| := by
      simpa using pow_le_pow_of_le_one (abs_nonneg _) (h1 t ht) hp
    calc |deriv y t| ≤ K₁ * |y t| + K₃ * |y t| ^ 3 + C * |y t| ^ p :=
          hbound t ⟨ht.1, ht.2.trans hb'.2⟩
      _ ≤ K₁ * |y t| + K₃ * |y t| + C * |y t| := by gcongr
      _ = K * |y t| := by simp only [K]; ring
  have hS_empty : S = ∅ := by
    by_contra hne
    obtain ⟨s₀, hs₀⟩ := Set.nonempty_iff_ne_empty.mpr hne
    have hmem := (hy_cont.abs.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).csInf_mem
      ⟨s₀, hs₀⟩ ⟨a, fun _ h ↦ h.1.1⟩
    set s_star := sInf S
    have ha_lt : |y a| < 1 := by
      have := Real.one_le_exp (mul_nonneg hK (sub_nonneg.mpr hab)); nlinarith [abs_nonneg (y a)]
    have has : a < s_star := lt_of_le_of_ne hmem.1.1 fun heq ↦ by
      exact absurd (heq ▸ hmem.2 : 1 ≤ |y a|) ha_lt.not_ge
    have hlt_1 : ∀ r ∈ Ico a s_star, |y r| ≤ 1 := fun r hr ↦ by
      by_contra hr1
      have : s_star ≤ r := csInf_le ⟨a, fun _ h ↦ h.1.1⟩
        ⟨⟨hr.1, hr.2.le.trans hmem.1.2⟩, le_of_not_ge (by linarith)⟩
      linarith [hr.2]
    have hle_one : ∀ t ∈ Icc a s_star, |y t| ≤ 1 := fun t ht ↦ by
      rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · have hlim : Tendsto (fun r ↦ |y r|) (𝓝[Ico a s_star] s_star) (𝓝 |y s_star|) :=
          (hy_cont.abs s_star hmem.1).mono
            (Ico_subset_Icc_self.trans (Icc_subset_Icc le_rfl hmem.1.2))
        have hne_bot : (𝓝[Ico a s_star] s_star).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
          (by rw [closure_Ico has.ne]; exact right_mem_Icc.mpr has.le)
        exact le_of_tendsto hlim (eventually_nhdsWithin_of_forall hlt_1)
      · exact hlt_1 t ⟨ht.1, hlt⟩
    have hgr := real_gronwall_sq_abs (left_mem_Icc.mpr has.le)
      (fun t ht ↦ (hy t ⟨ht.1, ht.2.trans hmem.1.2⟩).hasDerivAt)
      (hlin_of s_star hmem.1 hle_one) s_star (right_mem_Icc.mpr has.le)
    rw [abs_of_nonneg (sub_nonneg.mpr has.le)] at hgr
    have hexp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right hmem.1.2 a) hK)
    have hlt1 : |y s_star| < 1 :=
      (hgr.trans (mul_le_mul_of_nonneg_left hexp (abs_nonneg (y a)))).trans_lt hsmall
    linarith [show (1 : ℝ) ≤ |y s_star| from hmem.2]
  have hle1 : ∀ s ∈ Icc a b, |y s| ≤ 1 := fun s hs ↦ by
    by_contra hgt
    have hsS : s ∈ S := ⟨hs, le_of_not_ge (by linarith)⟩
    rw [hS_empty] at hsS; exact hsS
  intro s hs
  have hgr := real_gronwall_sq_abs (left_mem_Icc.mpr hab) (fun t ht ↦ (hy t ht).hasDerivAt)
    (hlin_of b (right_mem_Icc.mpr hab) hle1) s hs
  rwa [abs_of_nonneg (sub_nonneg.mpr hs.1)] at hgr

private lemma perturbed_ode_setup {a b ξ₀ C : ℝ} {p : ℕ} (hp : 1 ≤ p)
    (hξ₀ : ξ₀ ∈ Icc a b) {f₁ f₃ : ℝ → ℝ} (hf₁ : ContinuousOn f₁ (Icc a b))
    (hf₃ : ContinuousOn f₃ (Icc a b)) {y : ℝ → ℝ → ℝ}
    (hy : ∀ᶠ e₀ in 𝓝[>] (0 : ℝ),
      (∀ s ∈ Icc a b, DifferentiableAt ℝ (y e₀) s) ∧ y e₀ ξ₀ = e₀ ∧
        ∀ s ∈ Icc a b, |deriv (y e₀) s - (y e₀ s * f₁ s + y e₀ s ^ 3 * f₃ s)| ≤
          C * |y e₀ s| ^ p) :
    ∃ M₁ K : ℝ, 0 < M₁ ∧ 0 ≤ K ∧ ∀ᶠ e₀ in 𝓝[>] (0 : ℝ),
      (∀ s ∈ Icc a b, |y e₀ s| ≤ M₁ * e₀) ∧ (∀ s ∈ Icc a b, |deriv (y e₀) s| ≤ K * |y e₀ s|) := by
  obtain ⟨K₁, hK₁, hK₁'⟩ := exists_nonneg_abs_bound hf₁
  obtain ⟨K₃, hK₃, hK₃'⟩ := exists_nonneg_abs_bound hf₃
  let C' : ℝ := max C 0
  let K : ℝ := K₁ + K₃ + C'
  let M₁ : ℝ := Real.exp (K * (b - a))
  have hC' : 0 ≤ C' := le_max_right _ _
  have hK : 0 ≤ K := by positivity
  have hM₁_pos : 0 < M₁ := Real.exp_pos _
  refine ⟨M₁, K, hM₁_pos, hK, ?_⟩
  filter_upwards [hy, Ioo_mem_nhdsGT (inv_pos.mpr hM₁_pos)] with e₀ ⟨hy_diff, hy₀, hy_ode⟩ he₀
  have he₀_pos : 0 < e₀ := he₀.1
  have hM1e₀ : M₁ * e₀ < 1 := by
    rw [mul_comm]; exact (lt_div_iff₀ hM₁_pos).mp (by simpa [one_div] using he₀.2)
  have hbound : ∀ s ∈ Icc a b,
      |deriv (y e₀) s| ≤ K₁ * |y e₀ s| + K₃ * |y e₀ s| ^ 3 + C' * |y e₀ s| ^ p := fun s hs ↦ by
    have hrem : |deriv (y e₀) s - (y e₀ s * f₁ s + y e₀ s ^ 3 * f₃ s)| ≤ C' * |y e₀ s| ^ p :=
      (hy_ode s hs).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    have hmain : |y e₀ s * f₁ s + y e₀ s ^ 3 * f₃ s| ≤ K₁ * |y e₀ s| + K₃ * |y e₀ s| ^ 3 := by
      have hf1s := hK₁' s hs; have hf3s := hK₃' s hs
      calc |y e₀ s * f₁ s + y e₀ s ^ 3 * f₃ s|
          ≤ |y e₀ s| * |f₁ s| + |y e₀ s| ^ 3 * |f₃ s| :=
            (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_pow])
        _ ≤ |y e₀ s| * K₁ + |y e₀ s| ^ 3 * K₃ := by gcongr
        _ = K₁ * |y e₀ s| + K₃ * |y e₀ s| ^ 3 := by ring
    have htri := abs_add_le (deriv (y e₀) s - (y e₀ s * f₁ s + y e₀ s ^ 3 * f₃ s))
      (y e₀ s * f₁ s + y e₀ s ^ 3 * f₃ s)
    rw [sub_add_cancel] at htri; linarith
  have hgr : ∀ s ∈ Icc a b, |y e₀ s| ≤ e₀ * Real.exp (K * |s - ξ₀|) := fun s hs ↦ by
    rcases le_total ξ₀ s with hξ₀s | hsξ₀
    · have hexp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_left hξ₀.1 b) hK)
      have hsm : |y e₀ ξ₀| * Real.exp (K * (b - ξ₀)) < 1 := by
        rw [hy₀, abs_of_pos he₀_pos]
        exact (mul_le_mul_of_nonneg_left hexp he₀_pos.le).trans_lt (by linarith)
      simpa [hy₀, abs_of_pos he₀_pos, abs_of_nonneg (sub_nonneg.mpr hξ₀s)] using
        ode_norm_le_right hp hξ₀.2 hK₁ hK₃ hC'
          (fun t ht ↦ hy_diff t (Icc_subset_Icc hξ₀.1 le_rfl ht))
          (fun t ht ↦ hbound t (Icc_subset_Icc hξ₀.1 le_rfl ht)) hsm s ⟨hξ₀s, hs.2⟩
    · let z : ℝ → ℝ := fun t ↦ y e₀ (ξ₀ - t)
      have hid : ∀ t : ℝ, HasDerivAt (fun r : ℝ ↦ ξ₀ - r) (-1) t := fun t ↦ by
        simpa [sub_eq_add_neg] using ((hasDerivAt_id t).neg).const_add ξ₀
      have hz_diff : ∀ t ∈ Icc (0 : ℝ) (ξ₀ - a), DifferentiableAt ℝ z t := fun t ht ↦
        ((hy_diff (ξ₀ - t) ⟨by linarith [ht.2], by linarith [ht.1, hξ₀.2]⟩).hasDerivAt.comp
          t (hid t)).differentiableAt
      have hz_bound : ∀ t ∈ Icc (0 : ℝ) (ξ₀ - a),
          |deriv z t| ≤ K₁ * |z t| + K₃ * |z t| ^ 3 + C' * |z t| ^ p := fun t ht ↦ by
        have ht' : ξ₀ - t ∈ Icc a b := ⟨by linarith [ht.2], by linarith [ht.1, hξ₀.2]⟩
        rw [show deriv z t = -deriv (y e₀) (ξ₀ - t) by
          simpa [z, Function.comp_def] using ((hy_diff (ξ₀ - t) ht').hasDerivAt.comp t
            (hid t)).deriv, abs_neg]
        exact hbound (ξ₀ - t) ht'
      have hexp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right hξ₀.2 a) hK)
      have hsm : |z 0| * Real.exp (K * ((ξ₀ - a) - 0)) < 1 := by
        rw [show |z 0| = e₀ by simp [z, hy₀, abs_of_pos he₀_pos], sub_zero]
        exact (mul_le_mul_of_nonneg_left hexp he₀_pos.le).trans_lt (by linarith)
      simpa [z, hy₀, abs_of_pos he₀_pos, abs_of_nonpos (sub_nonpos.mpr hsξ₀)] using
        ode_norm_le_right hp (sub_nonneg.mpr hξ₀.1) hK₁ hK₃ hC' hz_diff hz_bound hsm (ξ₀ - s)
          ⟨sub_nonneg.mpr hsξ₀, sub_le_sub_left hs.1 ξ₀⟩
  have hunif : ∀ s ∈ Icc a b, |y e₀ s| ≤ M₁ * e₀ := fun s hs ↦ by
    have hexp : Real.exp (K * |s - ξ₀|) ≤ M₁ := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [hs.1, hξ₀.2],
        by linarith [hs.2, hξ₀.1]⟩) hK)
    calc |y e₀ s| ≤ e₀ * Real.exp (K * |s - ξ₀|) := hgr s hs
      _ ≤ M₁ * e₀ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hexp he₀_pos.le
  refine ⟨hunif, fun s hs ↦ ?_⟩
  have h1 : |y e₀ s| ≤ 1 := (hunif s hs).trans hM1e₀.le
  have h3 : |y e₀ s| ^ 3 ≤ |y e₀ s| := by
    simpa using pow_le_pow_of_le_one (abs_nonneg _) h1 (by norm_num : 1 ≤ 3)
  have hp' : |y e₀ s| ^ p ≤ |y e₀ s| := by
    simpa using pow_le_pow_of_le_one (abs_nonneg _) h1 hp
  calc |deriv (y e₀) s| ≤ K₁ * |y e₀ s| + K₃ * |y e₀ s| ^ 3 + C' * |y e₀ s| ^ p := hbound s hs
    _ ≤ K₁ * |y e₀ s| + K₃ * |y e₀ s| + C' * |y e₀ s| := by gcongr
    _ = K * |y e₀ s| := by simp only [K]; ring

/-- Uniform linear-in-`e₀` Grönwall bound for solutions of the perturbed eccentricity ODE
`|y' - (y * f₁ + y^3 * f₃)| ≤ C * |y|^p` (`1 ≤ p`) on compact `[a, b]`. -/
theorem perturbed_ode_uniform_bound {a b ξ₀ C : ℝ} {p : ℕ} (hp : 1 ≤ p)
    (hξ₀ : ξ₀ ∈ Icc a b) {f₁ f₃ : ℝ → ℝ} (hf₁ : ContinuousOn f₁ (Icc a b))
    (hf₃ : ContinuousOn f₃ (Icc a b)) {y : ℝ → ℝ → ℝ}
    (hy : ∀ᶠ e₀ in 𝓝[>] (0 : ℝ),
      (∀ s ∈ Icc a b, DifferentiableAt ℝ (y e₀) s) ∧ y e₀ ξ₀ = e₀ ∧
        ∀ s ∈ Icc a b, |deriv (y e₀) s - (y e₀ s * f₁ s + y e₀ s ^ 3 * f₃ s)| ≤
          C * |y e₀ s| ^ p) :
    ∃ M₁ > 0, ∀ᶠ e₀ in 𝓝[>] (0 : ℝ), ∀ s ∈ Icc a b, |y e₀ s| ≤ M₁ * e₀ := by
  obtain ⟨M₁, _, hM₁, _, hsetup⟩ := perturbed_ode_setup hp hξ₀ hf₁ hf₃ hy
  exact ⟨M₁, hM₁, hsetup.mono fun _ h ↦ h.1⟩

/-- Positivity of solutions of the perturbed eccentricity ODE on `[a, b]` for sufficiently
small `e₀ > 0`. -/
theorem perturbed_ode_pos {a b ξ₀ C : ℝ} {p : ℕ} (hp : 1 ≤ p)
    (hξ₀ : ξ₀ ∈ Icc a b) {f₁ f₃ : ℝ → ℝ} (hf₁ : ContinuousOn f₁ (Icc a b))
    (hf₃ : ContinuousOn f₃ (Icc a b)) {y : ℝ → ℝ → ℝ}
    (hy : ∀ᶠ e₀ in 𝓝[>] (0 : ℝ),
      (∀ s ∈ Icc a b, DifferentiableAt ℝ (y e₀) s) ∧ y e₀ ξ₀ = e₀ ∧
        ∀ s ∈ Icc a b, |deriv (y e₀) s - (y e₀ s * f₁ s + y e₀ s ^ 3 * f₃ s)| ≤
          C * |y e₀ s| ^ p) :
    ∀ᶠ e₀ in 𝓝[>] (0 : ℝ), ∀ s ∈ Icc a b, 0 < y e₀ s := by
  obtain ⟨_, K, _, _, hsetup⟩ := perturbed_ode_setup hp hξ₀ hf₁ hf₃ hy
  filter_upwards [hy, hsetup, self_mem_nhdsWithin] with e₀ ⟨hy_diff, hy₀, _⟩ ⟨_, hlin⟩ he₀
  have he₀_pos : 0 < e₀ := he₀
  have hne : ∀ s ∈ Icc a b, y e₀ s ≠ 0 := fun s₀ hs₀ hzero ↦ by
    rcases le_total s₀ ξ₀ with hs₀ξ₀ | hξ₀s₀
    · have hgr := real_gronwall_sq_abs (left_mem_Icc.mpr hs₀ξ₀)
        (fun t ht ↦ (hy_diff t ⟨hs₀.1.trans ht.1, ht.2.trans hξ₀.2⟩).hasDerivAt)
        (fun t ht ↦ hlin t ⟨hs₀.1.trans ht.1, ht.2.trans hξ₀.2⟩) ξ₀ (right_mem_Icc.mpr hs₀ξ₀)
      rw [hzero, abs_zero, zero_mul, hy₀, abs_of_pos he₀_pos] at hgr; linarith
    · have hgr := real_gronwall_sq_abs (right_mem_Icc.mpr hξ₀s₀)
        (fun t ht ↦ (hy_diff t ⟨hξ₀.1.trans ht.1, ht.2.trans hs₀.2⟩).hasDerivAt)
        (fun t ht ↦ hlin t ⟨hξ₀.1.trans ht.1, ht.2.trans hs₀.2⟩) ξ₀ (left_mem_Icc.mpr hξ₀s₀)
      rw [hzero, abs_zero, zero_mul, hy₀, abs_of_pos he₀_pos] at hgr; linarith
  have hy_cont : ContinuousOn (y e₀) (Icc a b) :=
    fun t ht ↦ (hy_diff t ht).continuousAt.continuousWithinAt
  intro s hs; by_contra hle
  obtain ⟨c, hc, hc0⟩ := intermediate_value_uIcc (hy_cont.mono (uIcc_subset_Icc hs hξ₀))
    (Set.mem_uIcc.mpr (Or.inl ⟨(lt_of_le_of_ne (not_lt.mp hle) (hne s hs)).le,
      hy₀.symm ▸ he₀_pos.le⟩))
  exact hne c (uIcc_subset_Icc hs hξ₀ hc) hc0

private lemma perturbed_w_diff_bound {a b ξ₀ C : ℝ} {p : ℕ} (hp : 3 ≤ p)
    (hξ₀ : ξ₀ ∈ Icc a b) {f₁ f₃ F₁ : ℝ → ℝ} (hf₁ : ContinuousOn f₁ (Icc a b))
    (hf₃ : ContinuousOn f₃ (Icc a b)) (hF₁ : ∀ s ∈ Icc a b, HasDerivAt F₁ (f₁ s) s)
    {y : ℝ → ℝ → ℝ}
    (hy : ∀ᶠ e₀ in 𝓝[>] (0 : ℝ),
      (∀ s ∈ Icc a b, DifferentiableAt ℝ (y e₀) s) ∧ y e₀ ξ₀ = e₀ ∧
        ∀ s ∈ Icc a b, |deriv (y e₀) s - (y e₀ s * f₁ s + y e₀ s ^ 3 * f₃ s)| ≤
          C * |y e₀ s| ^ p) :
    ∃ M₁ M₂ : ℝ, 0 < M₁ ∧ 0 ≤ M₂ ∧
      ∀ᶠ e₀ in 𝓝[>] (0 : ℝ), (0 < e₀ ∧ e₀ ≤ 1) ∧
        (∀ s ∈ Icc a b, |y e₀ s| ≤ M₁ * e₀) ∧
        (∀ s ∈ Icc a b, |y e₀ s * Real.exp (-F₁ s) - e₀ * Real.exp (-F₁ ξ₀)| ≤ M₂ * e₀ ^ 3) := by
  obtain ⟨M₁, hM₁_pos, hunif⟩ := perturbed_ode_uniform_bound (by omega : 1 ≤ p) hξ₀ hf₁ hf₃ hy
  obtain ⟨K₃, hK₃, hK₃'⟩ := exists_nonneg_abs_bound hf₃
  have hF₁_cont : ContinuousOn F₁ (Icc a b) :=
    fun s hs ↦ (hF₁ s hs).continuousAt.continuousWithinAt
  obtain ⟨E₁, hE₁, hE₁'⟩ := exists_nonneg_abs_bound
    (Real.continuous_exp.comp_continuousOn hF₁_cont.neg)
  let C' : ℝ := max C 0
  let M₂ : ℝ := (C' * M₁ ^ p + K₃ * M₁ ^ 3) * E₁ * (b - a)
  have hC' : 0 ≤ C' := le_max_right _ _
  have hba : 0 ≤ b - a := sub_nonneg.mpr (hξ₀.1.trans hξ₀.2)
  refine ⟨M₁, M₂, hM₁_pos, by positivity, ?_⟩
  filter_upwards [hy, hunif, Ioo_mem_nhdsGT one_pos] with e₀ ⟨hy_diff, hy₀, hy_ode⟩ hynorm he₀
  obtain ⟨he₀_pos, he₀_lt⟩ := he₀; have he₀_le : e₀ ≤ 1 := he₀_lt.le
  refine ⟨⟨he₀_pos, he₀_le⟩, hynorm, fun s hs ↦ ?_⟩
  let w : ℝ → ℝ := fun t ↦ y e₀ t * Real.exp (-F₁ t)
  let R : ℝ → ℝ := fun t ↦ deriv (y e₀) t - (y e₀ t * f₁ t + y e₀ t ^ 3 * f₃ t)
  have hw_deriv : ∀ t ∈ Icc a b,
      HasDerivAt w ((R t + y e₀ t ^ 3 * f₃ t) * Real.exp (-F₁ t)) t := fun t ht ↦ by
    have hneg : HasDerivAt (fun r ↦ -F₁ r) (-f₁ t) t := (hF₁ t ht).neg
    convert (hy_diff t ht).hasDerivAt.mul hneg.exp using 1; simp only [R]; ring
  have hw_bound : ∀ t ∈ Icc a b,
      ‖(R t + y e₀ t ^ 3 * f₃ t) * Real.exp (-F₁ t)‖ ≤
        (C' * M₁ ^ p + K₃ * M₁ ^ 3) * E₁ * e₀ ^ 3 := fun t ht ↦ by
    have hys := hynorm t ht
    have hep : e₀ ^ p ≤ e₀ ^ 3 := pow_le_pow_of_le_one he₀_pos.le he₀_le hp
    have hrem : |R t| ≤ C' * M₁ ^ p * e₀ ^ 3 := calc
      |R t| ≤ C' * (M₁ * e₀) ^ p := (hy_ode t ht).trans (mul_le_mul (le_max_left _ _)
        (pow_le_pow_left₀ (abs_nonneg _) hys p) (by positivity) hC')
      _ = C' * M₁ ^ p * e₀ ^ p := by rw [mul_pow]; ring
      _ ≤ C' * M₁ ^ p * e₀ ^ 3 := by gcongr
    have hy3 : |y e₀ t ^ 3 * f₃ t| ≤ K₃ * M₁ ^ 3 * e₀ ^ 3 := calc
      |y e₀ t ^ 3 * f₃ t| = |y e₀ t| ^ 3 * |f₃ t| := by rw [abs_mul, abs_pow]
      _ ≤ (M₁ * e₀) ^ 3 * K₃ := by have := hK₃' t ht; gcongr
      _ = K₃ * M₁ ^ 3 * e₀ ^ 3 := by ring
    have hE1t : Real.exp (-F₁ t) ≤ E₁ := by
      simpa [abs_of_pos (Real.exp_pos _)] using hE₁' t ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |R t + y e₀ t ^ 3 * f₃ t| * Real.exp (-F₁ t)
        ≤ (C' * M₁ ^ p * e₀ ^ 3 + K₃ * M₁ ^ 3 * e₀ ^ 3) * E₁ :=
          mul_le_mul ((abs_add_le _ _).trans (by linarith)) hE1t
            (Real.exp_pos _).le (by positivity)
      _ = (C' * M₁ ^ p + K₃ * M₁ ^ 3) * E₁ * e₀ ^ 3 := by ring
  have hmvt := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht ↦ (hw_deriv t ht).hasDerivWithinAt) hw_bound hξ₀ hs
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
  have hmul := mul_le_mul_of_nonneg_left
    (abs_le.mpr ⟨by linarith [hs.1, hξ₀.2], by linarith [hs.2, hξ₀.1]⟩ : |s - ξ₀| ≤ b - a)
    (show 0 ≤ (C' * M₁ ^ p + K₃ * M₁ ^ 3) * E₁ * e₀ ^ 3 by positivity)
  calc |y e₀ s * Real.exp (-F₁ s) - e₀ * Real.exp (-F₁ ξ₀)| = |w s - w ξ₀| := by simp [w, hy₀]
    _ ≤ (C' * M₁ ^ p + K₃ * M₁ ^ 3) * E₁ * e₀ ^ 3 * |s - ξ₀| := hmvt
    _ ≤ M₂ * e₀ ^ 3 := by simp only [M₂]; linarith

/-- First-order asymptotic expansion `y(e₀, ξ) = e₀ * (A(ξ) / A(ξ₀)) + O(e₀^3)` as
`e₀ → 0⁺`. -/
theorem perturbed_ode_first_order_isBigO {a b ξ₀ ξ C : ℝ} {p : ℕ} (hp : 3 ≤ p)
    (hξ₀ : ξ₀ ∈ Icc a b) (hξ : ξ ∈ Icc a b) {f₁ f₃ F₁ : ℝ → ℝ}
    (hf₁ : ContinuousOn f₁ (Icc a b)) (hf₃ : ContinuousOn f₃ (Icc a b))
    (hF₁ : ∀ s ∈ Icc a b, HasDerivAt F₁ (f₁ s) s) {y : ℝ → ℝ → ℝ}
    (hy : ∀ᶠ e₀ in 𝓝[>] (0 : ℝ),
      (∀ s ∈ Icc a b, DifferentiableAt ℝ (y e₀) s) ∧ y e₀ ξ₀ = e₀ ∧
        ∀ s ∈ Icc a b, |deriv (y e₀) s - (y e₀ s * f₁ s + y e₀ s ^ 3 * f₃ s)| ≤
          C * |y e₀ s| ^ p) :
    (fun e₀ ↦ y e₀ ξ - e₀ * (eccFactorA F₁ ξ / eccFactorA F₁ ξ₀)) =O[𝓝[>] 0]
      fun e₀ ↦ e₀ ^ 3 := by
  obtain ⟨_, M₂, _, _, hw⟩ := perturbed_w_diff_bound hp hξ₀ hf₁ hf₃ hF₁ hy
  rw [Asymptotics.isBigO_iff]; refine ⟨eccFactorA F₁ ξ * M₂, ?_⟩
  filter_upwards [hw] with e₀ ⟨⟨he₀_pos, _⟩, _, hw_bound⟩
  have hdiff : y e₀ ξ - e₀ * (eccFactorA F₁ ξ / eccFactorA F₁ ξ₀) =
      eccFactorA F₁ ξ * (y e₀ ξ * Real.exp (-F₁ ξ) - e₀ * Real.exp (-F₁ ξ₀)) := by
    rw [eccFactorA_apply, eccFactorA_apply, Real.exp_neg, Real.exp_neg]
    have := (Real.exp_pos (F₁ ξ)).ne'; field_simp
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hdiff, abs_mul,
    abs_of_pos (eccFactorA_pos F₁ ξ), abs_of_pos (pow_pos he₀_pos 3)]
  calc eccFactorA F₁ ξ * |y e₀ ξ * Real.exp (-F₁ ξ) - e₀ * Real.exp (-F₁ ξ₀)|
      ≤ eccFactorA F₁ ξ * (M₂ * e₀ ^ 3) :=
        mul_le_mul_of_nonneg_left (hw_bound ξ hξ) (eccFactorA_pos F₁ ξ).le
    _ = eccFactorA F₁ ξ * M₂ * e₀ ^ 3 := by ring

private lemma perturbed_ode_third_order_isBigO_of_pow {a b ξ₀ ξ C : ℝ} {p q : ℕ}
    (hp : 3 ≤ p) (hq5 : q ≤ 5) (hqp : q ≤ p) (hξ₀ : ξ₀ ∈ Icc a b) (hξ : ξ ∈ Icc a b)
    {f₁ f₃ F₁ B : ℝ → ℝ} (hf₁ : ContinuousOn f₁ (Icc a b))
    (hf₃ : ContinuousOn f₃ (Icc a b)) (hF₁ : ∀ s ∈ Icc a b, HasDerivAt F₁ (f₁ s) s)
    (hB : ∀ s ∈ Icc a b, HasDerivAt B (Real.exp (2 * F₁ s) * f₃ s) s) {y : ℝ → ℝ → ℝ}
    (hy : ∀ᶠ e₀ in 𝓝[>] (0 : ℝ),
      (∀ s ∈ Icc a b, DifferentiableAt ℝ (y e₀) s) ∧ y e₀ ξ₀ = e₀ ∧
        ∀ s ∈ Icc a b, |deriv (y e₀) s - (y e₀ s * f₁ s + y e₀ s ^ 3 * f₃ s)| ≤
          C * |y e₀ s| ^ p) :
    (fun e₀ ↦ y e₀ ξ - (e₀ * (eccFactorA F₁ ξ / eccFactorA F₁ ξ₀) +
      e₀ ^ 3 * ((eccFactorA F₁ ξ * B ξ) / (eccFactorA F₁ ξ₀ * eccFactorA2 F₁ ξ₀) -
        (eccFactorA F₁ ξ * B ξ₀) / (eccFactorA F₁ ξ₀ * eccFactorA2 F₁ ξ₀)))) =O[𝓝[>] 0]
      fun e₀ ↦ e₀ ^ q := by
  obtain ⟨M₁, M₂, hM₁_pos, hM₂, hw⟩ := perturbed_w_diff_bound hp hξ₀ hf₁ hf₃ hF₁ hy
  obtain ⟨K₃, hK₃, hK₃'⟩ := exists_nonneg_abs_bound hf₃
  have hF₁_cont : ContinuousOn F₁ (Icc a b) :=
    fun s hs ↦ (hF₁ s hs).continuousAt.continuousWithinAt
  obtain ⟨E₁, hE₁, hE₁'⟩ := exists_nonneg_abs_bound
    (Real.continuous_exp.comp_continuousOn hF₁_cont.neg)
  obtain ⟨E₂, hE₂, hE₂'⟩ := exists_nonneg_abs_bound
    (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hF₁_cont))
  have hE₁_ge : Real.exp (-F₁ ξ₀) ≤ E₁ := by
    simpa [abs_of_pos (Real.exp_pos _)] using hE₁' ξ₀ hξ₀
  let C' : ℝ := max C 0
  let W : ℝ := M₁ * E₁ + E₁
  let M₃ : ℝ := 3 * M₂ * W ^ 2 * E₂ * K₃ + C' * M₁ ^ p * E₁
  have hC' : 0 ≤ C' := le_max_right _ _
  have hW : 0 ≤ W := by positivity
  have hM₃ : 0 ≤ M₃ := by positivity
  have hba : 0 ≤ b - a := sub_nonneg.mpr (hξ₀.1.trans hξ₀.2)
  rw [Asymptotics.isBigO_iff]; refine ⟨eccFactorA F₁ ξ * (M₃ * (b - a)), ?_⟩
  filter_upwards [hy, hw] with e₀ ⟨hy_diff, hy₀, hy_ode⟩ ⟨⟨he₀_pos, he₀_le1⟩, hynorm, hw_bound⟩
  let w : ℝ → ℝ := fun s ↦ y e₀ s * Real.exp (-F₁ s)
  let Ψ : ℝ → ℝ := fun s ↦ w s - w ξ₀ ^ 3 * B s
  let R : ℝ → ℝ := fun s ↦ deriv (y e₀) s - (y e₀ s * f₁ s + y e₀ s ^ 3 * f₃ s)
  have hΨ_deriv : ∀ s ∈ Icc a b,
      HasDerivAt Ψ
        ((w s ^ 3 - w ξ₀ ^ 3) * (Real.exp (2 * F₁ s) * f₃ s) + R s * Real.exp (-F₁ s)) s := by
    intro s hs
    have hw_d : HasDerivAt w ((R s + y e₀ s ^ 3 * f₃ s) * Real.exp (-F₁ s)) s := by
      have hneg : HasDerivAt (fun t ↦ -F₁ t) (-f₁ s) s := (hF₁ s hs).neg
      convert (hy_diff s hs).hasDerivAt.mul hneg.exp using 1; simp only [R]; ring
    convert hw_d.sub ((hB s hs).const_mul (w ξ₀ ^ 3)) using 1
    have hexp : Real.exp (-F₁ s) = Real.exp (-F₁ s) ^ 3 * Real.exp (2 * F₁ s) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    have hw3 : y e₀ s ^ 3 * Real.exp (-F₁ s) = w s ^ 3 * Real.exp (2 * F₁ s) := by
      simp only [w, mul_pow]; rw [mul_assoc, ← hexp]
    rw [show (R s + y e₀ s ^ 3 * f₃ s) * Real.exp (-F₁ s) =
      R s * Real.exp (-F₁ s) + (y e₀ s ^ 3 * Real.exp (-F₁ s)) * f₃ s by ring, hw3]; ring
  have hΨ_bound : ∀ s ∈ Icc a b,
      ‖(w s ^ 3 - w ξ₀ ^ 3) * (Real.exp (2 * F₁ s) * f₃ s) + R s * Real.exp (-F₁ s)‖ ≤
        M₃ * e₀ ^ q := fun s hs ↦ by
    have hE1s : Real.exp (-F₁ s) ≤ E₁ := by simpa [abs_of_pos (Real.exp_pos _)] using hE₁' s hs
    have hE2s : Real.exp (2 * F₁ s) ≤ E₂ := by simpa [abs_of_pos (Real.exp_pos _)] using hE₂' s hs
    have hwsW : |w s| ≤ W * e₀ := by
      rw [show w s = y e₀ s * Real.exp (-F₁ s) from rfl, abs_mul, abs_of_pos (Real.exp_pos _)]
      calc |y e₀ s| * Real.exp (-F₁ s) ≤ M₁ * e₀ * E₁ :=
            mul_le_mul (hynorm s hs) hE1s (Real.exp_pos _).le (by positivity)
        _ ≤ W * e₀ := by
            rw [show M₁ * e₀ * E₁ = M₁ * E₁ * e₀ by ring]
            exact mul_le_mul_of_nonneg_right (by simp only [W]; linarith) he₀_pos.le
    have hw0W : |w ξ₀| ≤ W * e₀ := by
      rw [show w ξ₀ = e₀ * Real.exp (-F₁ ξ₀) by simp [w, hy₀], abs_mul, abs_of_pos he₀_pos,
        abs_of_pos (Real.exp_pos _)]
      calc e₀ * Real.exp (-F₁ ξ₀) ≤ e₀ * E₁ := mul_le_mul_of_nonneg_left hE₁_ge he₀_pos.le
        _ ≤ W * e₀ := by
            rw [mul_comm e₀ E₁]
            exact mul_le_mul_of_nonneg_right
              (by simp only [W]; linarith [mul_nonneg hM₁_pos.le hE₁]) he₀_pos.le
    have hquad : |w s ^ 2 + w s * w ξ₀ + w ξ₀ ^ 2| ≤ 3 * (W * e₀) ^ 2 := calc
      |w s ^ 2 + w s * w ξ₀ + w ξ₀ ^ 2| ≤ |w s ^ 2| + |w s * w ξ₀| + |w ξ₀ ^ 2| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ = |w s| ^ 2 + |w s| * |w ξ₀| + |w ξ₀| ^ 2 := by simp only [abs_pow, abs_mul]
      _ ≤ (W * e₀) ^ 2 + (W * e₀) * (W * e₀) + (W * e₀) ^ 2 := by gcongr
      _ = 3 * (W * e₀) ^ 2 := by ring
    have hw3_diff : |w s ^ 3 - w ξ₀ ^ 3| ≤ 3 * M₂ * W ^ 2 * e₀ ^ 5 := by
      have hw_s0 : |w s - w ξ₀| ≤ M₂ * e₀ ^ 3 := by simpa [w, hy₀] using hw_bound s hs
      rw [show w s ^ 3 - w ξ₀ ^ 3 = (w s - w ξ₀) * (w s ^ 2 + w s * w ξ₀ + w ξ₀ ^ 2) by ring,
        abs_mul]
      calc |w s - w ξ₀| * |w s ^ 2 + w s * w ξ₀ + w ξ₀ ^ 2|
          ≤ (M₂ * e₀ ^ 3) * (3 * (W * e₀) ^ 2) :=
            mul_le_mul hw_s0 hquad (abs_nonneg _) (by positivity)
        _ = 3 * M₂ * W ^ 2 * e₀ ^ 5 := by ring
    have he5 : e₀ ^ 5 ≤ e₀ ^ q := pow_le_pow_of_le_one he₀_pos.le he₀_le1 hq5
    have hep : e₀ ^ p ≤ e₀ ^ q := pow_le_pow_of_le_one he₀_pos.le he₀_le1 hqp
    have ht1 : |(w s ^ 3 - w ξ₀ ^ 3) * (Real.exp (2 * F₁ s) * f₃ s)| ≤
        3 * M₂ * W ^ 2 * E₂ * K₃ * e₀ ^ q := by
      have hf3s := hK₃' s hs; rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      calc |w s ^ 3 - w ξ₀ ^ 3| * (Real.exp (2 * F₁ s) * |f₃ s|)
          ≤ (3 * M₂ * W ^ 2 * e₀ ^ 5) * (E₂ * K₃) := by gcongr
        _ = 3 * M₂ * W ^ 2 * E₂ * K₃ * e₀ ^ 5 := by ring
        _ ≤ 3 * M₂ * W ^ 2 * E₂ * K₃ * e₀ ^ q := by gcongr
    have ht2 : |R s * Real.exp (-F₁ s)| ≤ C' * M₁ ^ p * E₁ * e₀ ^ q := by
      have hrem := (hy_ode s hs).trans (mul_le_mul (le_max_left _ _)
        (pow_le_pow_left₀ (abs_nonneg _) (hynorm s hs) p) (by positivity) hC')
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      calc |R s| * Real.exp (-F₁ s) ≤ (C' * (M₁ * e₀) ^ p) * E₁ := by gcongr
        _ = C' * M₁ ^ p * E₁ * e₀ ^ p := by rw [mul_pow]; ring
        _ ≤ C' * M₁ ^ p * E₁ * e₀ ^ q := by gcongr
    rw [Real.norm_eq_abs]; exact (abs_add_le _ _).trans (by simp only [M₃]; linarith)
  have hΨ_mvt := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs ↦ (hΨ_deriv s hs).hasDerivWithinAt) hΨ_bound hξ₀ hξ
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hΨ_mvt
  have hΨ_le : |Ψ ξ - Ψ ξ₀| ≤ M₃ * (b - a) * e₀ ^ q := by
    have hmul := mul_le_mul_of_nonneg_left
      (abs_le.mpr ⟨by linarith [hξ.1, hξ₀.2], by linarith [hξ.2, hξ₀.1]⟩ : |ξ - ξ₀| ≤ b - a)
      (mul_nonneg hM₃ (pow_nonneg he₀_pos.le q))
    linarith
  have hfinal :
      y e₀ ξ - (e₀ * (eccFactorA F₁ ξ / eccFactorA F₁ ξ₀) +
        e₀ ^ 3 * ((eccFactorA F₁ ξ * B ξ) / (eccFactorA F₁ ξ₀ * eccFactorA2 F₁ ξ₀) -
          (eccFactorA F₁ ξ * B ξ₀) / (eccFactorA F₁ ξ₀ * eccFactorA2 F₁ ξ₀))) =
        eccFactorA F₁ ξ * (Ψ ξ - Ψ ξ₀) := by
    have hy_w : eccFactorA F₁ ξ * w ξ = y e₀ ξ := by
      simp only [w, eccFactorA_apply]
      rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    have hw0_eq : w ξ₀ = e₀ / eccFactorA F₁ ξ₀ := by
      simp only [w, hy₀, eccFactorA_apply, Real.exp_neg, div_eq_mul_inv]
    have hA2_sq : eccFactorA F₁ ξ₀ ^ 3 = eccFactorA F₁ ξ₀ * eccFactorA2 F₁ ξ₀ := by
      rw [eccFactorA2_eq_sq]; ring
    simp only [Ψ, mul_sub]; rw [hy_w, hw0_eq, div_pow, hA2_sq]
    have h1 := eccFactorA_ne_zero F₁ ξ₀; have h2 := eccFactorA2_ne_zero F₁ ξ₀
    field_simp; ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hfinal, abs_mul,
    abs_of_pos (eccFactorA_pos F₁ ξ), abs_of_pos (pow_pos he₀_pos q)]
  calc eccFactorA F₁ ξ * |Ψ ξ - Ψ ξ₀|
      ≤ eccFactorA F₁ ξ * (M₃ * (b - a) * e₀ ^ q) :=
        mul_le_mul_of_nonneg_left hΨ_le (eccFactorA_pos F₁ ξ).le
    _ = eccFactorA F₁ ξ * (M₃ * (b - a)) * e₀ ^ q := by ring

/-- Third-order asymptotic expansion `y(e₀, ξ) = e₀ (A(ξ)/A(ξ₀)) + e₀^3 (...) + O(e₀^5)`
as `e₀ → 0⁺` for the perturbed eccentricity ODE with `O(e_t^5)` remainder. -/
theorem perturbed_ode_third_order_isBigO {a b ξ₀ ξ C : ℝ}
    (hξ₀ : ξ₀ ∈ Icc a b) (hξ : ξ ∈ Icc a b) {f₁ f₃ F₁ B : ℝ → ℝ}
    (hf₁ : ContinuousOn f₁ (Icc a b)) (hf₃ : ContinuousOn f₃ (Icc a b))
    (hF₁ : ∀ s ∈ Icc a b, HasDerivAt F₁ (f₁ s) s)
    (hB : ∀ s ∈ Icc a b, HasDerivAt B (Real.exp (2 * F₁ s) * f₃ s) s) {y : ℝ → ℝ → ℝ}
    (hy : ∀ᶠ e₀ in 𝓝[>] (0 : ℝ),
      (∀ s ∈ Icc a b, DifferentiableAt ℝ (y e₀) s) ∧ y e₀ ξ₀ = e₀ ∧
        ∀ s ∈ Icc a b, |deriv (y e₀) s - (y e₀ s * f₁ s + y e₀ s ^ 3 * f₃ s)| ≤
          C * |y e₀ s| ^ 5) :
    (fun e₀ ↦ y e₀ ξ - (e₀ * (eccFactorA F₁ ξ / eccFactorA F₁ ξ₀) +
      e₀ ^ 3 * ((eccFactorA F₁ ξ * B ξ) / (eccFactorA F₁ ξ₀ * eccFactorA2 F₁ ξ₀) -
        (eccFactorA F₁ ξ * B ξ₀) / (eccFactorA F₁ ξ₀ * eccFactorA2 F₁ ξ₀)))) =O[𝓝[>] 0]
      fun e₀ ↦ e₀ ^ 5 :=
  perturbed_ode_third_order_isBigO_of_pow (by norm_num) le_rfl le_rfl hξ₀ hξ hf₁ hf₃ hF₁ hB hy

/-- Third-order asymptotic expansion with `O(e₀^4)` error when the perturbed eccentricity ODE
has an `O(e_t^4)` remainder bound. -/
theorem perturbed_ode_third_order_isBigO_pow4 {a b ξ₀ ξ C : ℝ}
    (hξ₀ : ξ₀ ∈ Icc a b) (hξ : ξ ∈ Icc a b) {f₁ f₃ F₁ B : ℝ → ℝ}
    (hf₁ : ContinuousOn f₁ (Icc a b)) (hf₃ : ContinuousOn f₃ (Icc a b))
    (hF₁ : ∀ s ∈ Icc a b, HasDerivAt F₁ (f₁ s) s)
    (hB : ∀ s ∈ Icc a b, HasDerivAt B (Real.exp (2 * F₁ s) * f₃ s) s) {y : ℝ → ℝ → ℝ}
    (hy : ∀ᶠ e₀ in 𝓝[>] (0 : ℝ),
      (∀ s ∈ Icc a b, DifferentiableAt ℝ (y e₀) s) ∧ y e₀ ξ₀ = e₀ ∧
        ∀ s ∈ Icc a b, |deriv (y e₀) s - (y e₀ s * f₁ s + y e₀ s ^ 3 * f₃ s)| ≤
          C * |y e₀ s| ^ 4) :
    (fun e₀ ↦ y e₀ ξ - (e₀ * (eccFactorA F₁ ξ / eccFactorA F₁ ξ₀) +
      e₀ ^ 3 * ((eccFactorA F₁ ξ * B ξ) / (eccFactorA F₁ ξ₀ * eccFactorA2 F₁ ξ₀) -
        (eccFactorA F₁ ξ * B ξ₀) / (eccFactorA F₁ ξ₀ * eccFactorA2 F₁ ξ₀)))) =O[𝓝[>] 0]
      fun e₀ ↦ e₀ ^ 4 :=
  perturbed_ode_third_order_isBigO_of_pow (by norm_num) (by norm_num) le_rfl
    hξ₀ hξ hf₁ hf₃ hF₁ hB hy

end Papers.arxiv_2305_03771
