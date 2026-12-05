module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anani Kwassi, "Analytical approximations in
   short times of exact operational solutions to reaction diffusion problems on bounded
   intervals", arXiv:2305.12911, https://arxiv.org/abs/2305.12911. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.LaplaceTransform.DiffusionKernels
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Topology.Basic
public import Papers.arxiv_2305_12911.Problem

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Finite-Interval Fourier Integral Transform and Homogeneous Time-Domain ODE

Formalization under standard Lean axioms of the finite-interval spatial Fourier integral
transform (FIT), second-derivative integration by parts, and integrating-factor solution of the
resulting time-domain ODE for the one-dimensional reaction--diffusion equation on $[l_1, l_2]$.

## Main declarations

* `Papers.arxiv_2305_12911.spatialFIT`: finite-interval spatial Fourier integral transform
  with `spatialFIT_def`, algebraic `@[simp]` lemmas, indicator bridge
  `spatialFIT_eq_unitaryFourier_indicator`, and Riemann--Lebesgue decay
  `tendsto_spatialFIT_cocompact`.
* `Papers.arxiv_2305_12911.fitDiffusionRHS`,
  `Papers.arxiv_2305_12911.spatialFIT_secondDeriv`: second-derivative integration-by-parts
  identity for the finite-interval FIT.
* `Papers.arxiv_2305_12911.fitHomogSolution`,
  `Papers.arxiv_2305_12911.fitHomogSolution_integratingFactor`,
  `Papers.arxiv_2305_12911.hasDerivAt_fitHomogSolution`,
  `Papers.arxiv_2305_12911.eq_fitHomogSolution_of_ode`,
  `Papers.arxiv_2305_12911.spatialFIT_homogPDE_eq_fitHomogSolution`: ODE reduction,
  integrating-factor solution, uniqueness, and bridge from `IsReactionDiffusionPDE`.

## Source correspondence

* Compiled `template.tex`, Section 3 (`\label{sec:3}`, eqs. 5--13),
  `arXiv:2305.12911`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2305_12911

open Filter MeasureTheory Set Topology
open scoped FourierTransform Interval

/-! ### Section 1: Finite-Interval and Whole-Line Fourier Integral Transform -/

/-- Finite-interval spatial Fourier integral transform on `[l₁, l₂]`:
`(2π)⁻¹/² ∫ x in l₁..l₂, exp(-i λ x) u(x)`. -/
def spatialFIT (l₁ l₂ : ℝ) (u : ℝ → ℝ) (lam : ℝ) : ℂ :=
  ((Real.sqrt (2 * Real.pi) : ℂ))⁻¹ *
    ∫ x in l₁..l₂, Complex.exp (-Complex.I * lam * x) * (u x : ℂ)

/-- Unfolding lemma for `spatialFIT`. -/
theorem spatialFIT_def (l₁ l₂ : ℝ) (u : ℝ → ℝ) (lam : ℝ) :
    spatialFIT l₁ l₂ u lam =
      ((Real.sqrt (2 * Real.pi) : ℂ))⁻¹ *
        ∫ x in l₁..l₂, Complex.exp (-Complex.I * lam * x) * (u x : ℂ) :=
  rfl

private lemma intervalIntegrable_ofReal {l₁ l₂ : ℝ} {u : ℝ → ℝ}
    (hu : IntervalIntegrable u volume l₁ l₂) :
    IntervalIntegrable (fun x : ℝ ↦ (u x : ℂ)) volume l₁ l₂ :=
  ⟨hu.1.ofReal, hu.2.ofReal⟩

private lemma intervalIntegrable_cexp_mul_ofReal {l₁ l₂ lam : ℝ} {u : ℝ → ℝ}
    (hu : IntervalIntegrable u volume l₁ l₂) :
    IntervalIntegrable (fun x : ℝ ↦ Complex.exp (-Complex.I * lam * x) * (u x : ℂ))
      volume l₁ l₂ := by
  have hexp : Continuous (fun x : ℝ ↦ Complex.exp (-Complex.I * lam * x)) := by fun_prop
  exact (intervalIntegrable_ofReal hu).continuousOn_mul hexp.continuousOn

@[simp]
theorem spatialFIT_self (l : ℝ) (u : ℝ → ℝ) (lam : ℝ) :
    spatialFIT l l u lam = 0 := by
  simp [spatialFIT_def]

@[simp]
theorem spatialFIT_zero (l₁ l₂ lam : ℝ) :
    spatialFIT l₁ l₂ (fun _ ↦ 0) lam = 0 := by
  simp [spatialFIT_def]

@[simp]
theorem spatialFIT_const_mul (l₁ l₂ c : ℝ) (u : ℝ → ℝ) (lam : ℝ) :
    spatialFIT l₁ l₂ (fun x ↦ c * u x) lam = (c : ℂ) * spatialFIT l₁ l₂ u lam := by
  simp only [spatialFIT_def, Complex.ofReal_mul]
  have hcongr : (∫ x in l₁..l₂, Complex.exp (-Complex.I * lam * x) * ((c : ℂ) * (u x : ℂ))) =
      (c : ℂ) * ∫ x in l₁..l₂, Complex.exp (-Complex.I * lam * x) * (u x : ℂ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    ring
  rw [hcongr]
  ring

@[simp]
theorem spatialFIT_add {l₁ l₂ : ℝ} {u v : ℝ → ℝ}
    (hu : IntervalIntegrable u volume l₁ l₂) (hv : IntervalIntegrable v volume l₁ l₂)
    (lam : ℝ) :
    spatialFIT l₁ l₂ (fun x ↦ u x + v x) lam =
      spatialFIT l₁ l₂ u lam + spatialFIT l₁ l₂ v lam := by
  simp only [spatialFIT_def, Complex.ofReal_add, mul_add]
  rw [intervalIntegral.integral_add (intervalIntegrable_cexp_mul_ofReal hu)
    (intervalIntegrable_cexp_mul_ofReal hv), mul_add]

@[simp]
theorem spatialFIT_sub {l₁ l₂ : ℝ} {u v : ℝ → ℝ}
    (hu : IntervalIntegrable u volume l₁ l₂) (hv : IntervalIntegrable v volume l₁ l₂)
    (lam : ℝ) :
    spatialFIT l₁ l₂ (fun x ↦ u x - v x) lam =
      spatialFIT l₁ l₂ u lam - spatialFIT l₁ l₂ v lam := by
  simp only [spatialFIT_def, Complex.ofReal_sub, mul_sub]
  rw [intervalIntegral.integral_sub (intervalIntegrable_cexp_mul_ofReal hu)
    (intervalIntegrable_cexp_mul_ofReal hv), mul_sub]

/-- For `l₁ ≤ l₂`, `spatialFIT l₁ l₂ u lam` coincides with `PaleyWiener.unitaryFourier` of the
zero-extension of `u` outside `(l₁, l₂]`. -/
theorem spatialFIT_eq_unitaryFourier_indicator {l₁ l₂ : ℝ} (hl : l₁ ≤ l₂)
    (u : ℝ → ℝ) (lam : ℝ) :
    spatialFIT l₁ l₂ u lam =
      PaleyWiener.unitaryFourier
        (Set.indicator (Set.Ioc l₁ l₂) (fun x ↦ (u x : ℂ))) lam := by
  rw [spatialFIT_def, PaleyWiener.unitaryFourier_def, intervalIntegral.integral_of_le hl,
    ← integral_indicator measurableSet_Ioc]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ Set.Ioc l₁ l₂ <;> simp [hx]

/-- Riemann--Lebesgue decay of `spatialFIT l₁ l₂ u` as `|lam| → ∞` for any interval-integrable
profile `u`. -/
theorem tendsto_spatialFIT_cocompact {l₁ l₂ : ℝ} {u : ℝ → ℝ}
    (_hu : IntervalIntegrable u volume l₁ l₂) :
    Filter.Tendsto (spatialFIT l₁ l₂ u) (Filter.cocompact ℝ) (𝓝 0) := by
  have h_le : ∀ a b : ℝ, a ≤ b →
      Filter.Tendsto (spatialFIT a b u) (Filter.cocompact ℝ) (𝓝 0) := by
    intro a b hab
    let g : ℝ → ℂ := Set.indicator (Set.Ioc a b) (fun x ↦ (u x : ℂ))
    have hcongr : spatialFIT a b u =
        fun lam : ℝ ↦ ((Real.sqrt (2 * Real.pi) : ℂ))⁻¹ * 𝓕 g (lam / (2 * Real.pi)) := by
      ext lam
      rw [spatialFIT_eq_unitaryFourier_indicator hab, PaleyWiener.unitaryFourier_eq_fourier]
    rw [hcongr]
    have hdiv : Filter.Tendsto (fun lam : ℝ ↦ lam / (2 * Real.pi))
        (Filter.cocompact ℝ) (Filter.cocompact ℝ) := by
      rw [cocompact_eq_atBot_atTop]
      exact ((tendsto_id.atBot_div_const Real.two_pi_pos).mono_right le_sup_left).sup
        ((tendsto_id.atTop_div_const Real.two_pi_pos).mono_right le_sup_right)
    have hfourier : Filter.Tendsto (fun lam : ℝ ↦ 𝓕 g (lam / (2 * Real.pi)))
        (Filter.cocompact ℝ) (𝓝 0) :=
      (Real.zero_at_infty_fourier g).comp hdiv
    simpa only [mul_zero] using hfourier.const_mul ((Real.sqrt (2 * Real.pi) : ℂ))⁻¹
  rcases le_total l₁ l₂ with hl | hl
  · exact h_le l₁ l₂ hl
  · have hsymm : spatialFIT l₁ l₂ u = fun lam : ℝ ↦ -spatialFIT l₂ l₁ u lam := by
      ext lam
      simp only [spatialFIT_def, intervalIntegral.integral_symm l₂ l₁]
      ring
    rw [hsymm]
    simpa only [neg_zero] using (h_le l₂ l₁ hl).neg

/-! ### Section 2: Second-Derivative FIT Integration by Parts -/

/-- Boundary-flux and boundary-trace combination appearing in the FIT of `a² ∂_x² u`. -/
def fitDiffusionRHS (a l₁ l₂ u_l1 u_l2 ux_l1 ux_l2 lam : ℝ) : ℂ :=
  ((a ^ 2 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
    (((ux_l2 : ℂ) * Complex.exp (-Complex.I * lam * l₂) -
        (ux_l1 : ℂ) * Complex.exp (-Complex.I * lam * l₁)) +
      (Complex.I * lam * (u_l2 : ℂ) * Complex.exp (-Complex.I * lam * l₂) -
        Complex.I * lam * (u_l1 : ℂ) * Complex.exp (-Complex.I * lam * l₁)))

/-- Unfolding lemma for `fitDiffusionRHS`. -/
theorem fitDiffusionRHS_def (a l₁ l₂ u_l1 u_l2 ux_l1 ux_l2 lam : ℝ) :
    fitDiffusionRHS a l₁ l₂ u_l1 u_l2 ux_l1 ux_l2 lam =
      ((a ^ 2 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
        (((ux_l2 : ℂ) * Complex.exp (-Complex.I * lam * l₂) -
            (ux_l1 : ℂ) * Complex.exp (-Complex.I * lam * l₁)) +
          (Complex.I * lam * (u_l2 : ℂ) * Complex.exp (-Complex.I * lam * l₂) -
            Complex.I * lam * (u_l1 : ℂ) * Complex.exp (-Complex.I * lam * l₁))) :=
  rfl

@[simp]
theorem fitDiffusionRHS_zero_left (l₁ l₂ u_l1 u_l2 ux_l1 ux_l2 lam : ℝ) :
    fitDiffusionRHS 0 l₁ l₂ u_l1 u_l2 ux_l1 ux_l2 lam = 0 := by
  simp [fitDiffusionRHS_def]

private lemma hasDerivAt_ofReal_comp {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun ξ : ℝ ↦ (f ξ : ℂ)) (f' : ℂ) x := by
  have h := (Complex.ofRealCLM.hasDerivAt (x := f x)).scomp x hf
  simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.real_smul,
    Complex.ofReal_one, mul_one] using h

private lemma hasDerivAt_cexp_neg_I_mul (lam x : ℝ) :
    HasDerivAt (fun ξ : ℝ ↦ Complex.exp (-Complex.I * lam * ξ))
      (-Complex.I * lam * Complex.exp (-Complex.I * lam * x)) x := by
  have hlin : HasDerivAt (fun ξ : ℝ ↦ -Complex.I * (lam : ℂ) * (ξ : ℂ))
      (-Complex.I * (lam : ℂ)) x := by
    simpa only [Complex.ofReal_one, mul_one] using
      (hasDerivAt_ofReal_comp (hasDerivAt_id' x)).const_mul (-Complex.I * (lam : ℂ))
  simpa only [mul_comm (Complex.exp _)] using hlin.cexp

/-- Twice integration by parts for the spatial Fourier integral transform on `[l₁, l₂]`:
`a² FIT(u'') = -a² λ² FIT(u) + fitDiffusionRHS(...)`. -/
theorem spatialFIT_secondDeriv {a l₁ l₂ : ℝ} (hl : l₁ ≤ l₂)
    {u ux uxx : ℝ → ℝ}
    (hu : ∀ x ∈ Set.Icc l₁ l₂, HasDerivAt u (ux x) x)
    (hux : ∀ x ∈ Set.Icc l₁ l₂, HasDerivAt ux (uxx x) x)
    (hux_cont : ContinuousOn ux (Set.Icc l₁ l₂))
    (huxx_int : IntervalIntegrable uxx volume l₁ l₂) (lam : ℝ) :
    (a : ℂ) ^ 2 * spatialFIT l₁ l₂ uxx lam =
      -((a : ℂ) ^ 2 * (lam : ℂ) ^ 2) * spatialFIT l₁ l₂ u lam +
        fitDiffusionRHS a l₁ l₂ (u l₁) (u l₂) (ux l₁) (ux l₂) lam := by
  have hu_cont : ContinuousOn u (Set.Icc l₁ l₂) := fun x hx ↦
    (hu x hx).continuousAt.continuousWithinAt
  have hu_int : IntervalIntegrable u volume l₁ l₂ := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hl]
    exact hu_cont.integrableOn_Icc
  have hux_int : IntervalIntegrable ux volume l₁ l₂ := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hl]
    exact hux_cont.integrableOn_Icc
  let e : ℝ → ℂ := fun x ↦ Complex.exp (-Complex.I * lam * x)
  let e' : ℝ → ℂ := fun x ↦ -Complex.I * lam * Complex.exp (-Complex.I * lam * x)
  have he : ∀ x ∈ Set.uIcc l₁ l₂, HasDerivAt e (e' x) x := fun x _ ↦
    hasDerivAt_cexp_neg_I_mul lam x
  have he'_int : IntervalIntegrable e' volume l₁ l₂ :=
    (by fun_prop : Continuous e').intervalIntegrable l₁ l₂
  have huC : ∀ x ∈ Set.uIcc l₁ l₂,
      HasDerivAt (fun ξ : ℝ ↦ (u ξ : ℂ)) (ux x : ℂ) x := fun x hx ↦
    hasDerivAt_ofReal_comp (hu x (Set.uIcc_of_le hl ▸ hx))
  have huxC : ∀ x ∈ Set.uIcc l₁ l₂,
      HasDerivAt (fun ξ : ℝ ↦ (ux ξ : ℂ)) (uxx x : ℂ) x := fun x hx ↦
    hasDerivAt_ofReal_comp (hux x (Set.uIcc_of_le hl ▸ hx))
  have huxC_int : IntervalIntegrable (fun x : ℝ ↦ (ux x : ℂ)) volume l₁ l₂ :=
    intervalIntegrable_ofReal hux_int
  have huxxC_int : IntervalIntegrable (fun x : ℝ ↦ (uxx x : ℂ)) volume l₁ l₂ :=
    intervalIntegrable_ofReal huxx_int
  have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul he huxC he'_int huxxC_int
  have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul he huC he'_int huxC_int
  have hmul1 : (∫ x in l₁..l₂, e' x * (ux x : ℂ)) =
      (-Complex.I * lam) * ∫ x in l₁..l₂, e x * (ux x : ℂ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    dsimp only [e, e']
    ring
  have hmul2 : (∫ x in l₁..l₂, e' x * (u x : ℂ)) =
      (-Complex.I * lam) * ∫ x in l₁..l₂, e x * (u x : ℂ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    dsimp only [e, e']
    ring
  rw [hmul1] at hibp1
  rw [hmul2] at hibp2
  have hI2 : (-Complex.I * (lam : ℂ)) * (-Complex.I * (lam : ℂ)) = -(lam : ℂ) ^ 2 := by
    linear_combination (lam : ℂ) ^ 2 * Complex.I_mul_I
  have hint_eq : (∫ x in l₁..l₂, e x * (uxx x : ℂ)) =
      -(lam : ℂ) ^ 2 * (∫ x in l₁..l₂, e x * (u x : ℂ)) +
        (((ux l₂ : ℂ) * e l₂ - (ux l₁ : ℂ) * e l₁) +
          (Complex.I * lam * (u l₂ : ℂ) * e l₂ -
            Complex.I * lam * (u l₁ : ℂ) * e l₁)) := by
    linear_combination hibp1 - (-Complex.I * (lam : ℂ)) * hibp2 +
      (∫ x in l₁..l₂, e x * (u x : ℂ)) * hI2
  rw [spatialFIT_def, spatialFIT_def, fitDiffusionRHS_def]
  change (a : ℂ) ^ 2 * (((Real.sqrt (2 * Real.pi) : ℂ))⁻¹ *
      ∫ x in l₁..l₂, e x * (uxx x : ℂ)) =
    -((a : ℂ) ^ 2 * (lam : ℂ) ^ 2) * (((Real.sqrt (2 * Real.pi) : ℂ))⁻¹ *
      ∫ x in l₁..l₂, e x * (u x : ℂ)) +
    ((a ^ 2 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
      (((ux l₂ : ℂ) * e l₂ - (ux l₁ : ℂ) * e l₁) +
        (Complex.I * lam * (u l₂ : ℂ) * e l₂ -
          Complex.I * lam * (u l₁ : ℂ) * e l₁))
  rw [hint_eq]
  push_cast
  ring

/-! ### Section 3: Homogeneous FIT ODE, Integrating Factor, and Time Solution -/

/-- Integrating-factor time solution `F(λ, t)` of the homogeneous FIT ODE on `[0, T]`. -/
def fitHomogSolution (a b l₁ l₂ : ℝ) (φ u_l1 u_l2 ux_l1 ux_l2 : ℝ → ℝ)
    (lam t : ℝ) : ℂ :=
  ((a ^ 2 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
    (∫ eta in (0 : ℝ)..t,
      (((ux_l2 eta : ℂ) * Complex.exp (-Complex.I * lam * l₂) -
          (ux_l1 eta : ℂ) * Complex.exp (-Complex.I * lam * l₁)) +
        Complex.I * lam *
          ((u_l2 eta : ℂ) * Complex.exp (-Complex.I * lam * l₂) -
            (u_l1 eta : ℂ) * Complex.exp (-Complex.I * lam * l₁))) *
      Complex.exp (-((b + a ^ 2 * lam ^ 2 : ℝ) : ℂ) * (t - eta))) +
    spatialFIT l₁ l₂ φ lam * Complex.exp (-((b + a ^ 2 * lam ^ 2 : ℝ) : ℂ) * t)

/-- Unfolding lemma for `fitHomogSolution`. -/
theorem fitHomogSolution_def (a b l₁ l₂ : ℝ) (φ u_l1 u_l2 ux_l1 ux_l2 : ℝ → ℝ)
    (lam t : ℝ) :
    fitHomogSolution a b l₁ l₂ φ u_l1 u_l2 ux_l1 ux_l2 lam t =
      ((a ^ 2 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
        (∫ eta in (0 : ℝ)..t,
          (((ux_l2 eta : ℂ) * Complex.exp (-Complex.I * lam * l₂) -
              (ux_l1 eta : ℂ) * Complex.exp (-Complex.I * lam * l₁)) +
            Complex.I * lam *
              ((u_l2 eta : ℂ) * Complex.exp (-Complex.I * lam * l₂) -
                (u_l1 eta : ℂ) * Complex.exp (-Complex.I * lam * l₁))) *
          Complex.exp (-((b + a ^ 2 * lam ^ 2 : ℝ) : ℂ) * (t - eta))) +
        spatialFIT l₁ l₂ φ lam * Complex.exp (-((b + a ^ 2 * lam ^ 2 : ℝ) : ℂ) * t) :=
  rfl

@[simp]
theorem fitHomogSolution_zero (a b l₁ l₂ : ℝ) (φ u_l1 u_l2 ux_l1 ux_l2 : ℝ → ℝ)
    (lam : ℝ) :
    fitHomogSolution a b l₁ l₂ φ u_l1 u_l2 ux_l1 ux_l2 lam 0 =
      spatialFIT l₁ l₂ φ lam := by
  simp only [fitHomogSolution_def, intervalIntegral.integral_same, mul_zero, zero_add,
    Complex.ofReal_zero, Complex.exp_zero, mul_one]

private def fitBdyBracket (l₁ l₂ : ℝ) (u_l1 u_l2 ux_l1 ux_l2 : ℝ → ℝ)
    (lam eta : ℝ) : ℂ :=
  ((ux_l2 eta : ℂ) * Complex.exp (-Complex.I * lam * l₂) -
      (ux_l1 eta : ℂ) * Complex.exp (-Complex.I * lam * l₁)) +
    Complex.I * lam *
      ((u_l2 eta : ℂ) * Complex.exp (-Complex.I * lam * l₂) -
        (u_l1 eta : ℂ) * Complex.exp (-Complex.I * lam * l₁))

private lemma fitDiffusionRHS_eq_mul_fitBdyBracket (a l₁ l₂ : ℝ)
    (u_l1 u_l2 ux_l1 ux_l2 : ℝ → ℝ) (lam eta : ℝ) :
    fitDiffusionRHS a l₁ l₂ (u_l1 eta) (u_l2 eta) (ux_l1 eta) (ux_l2 eta) lam =
      ((a ^ 2 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
        fitBdyBracket l₁ l₂ u_l1 u_l2 ux_l1 ux_l2 lam eta := by
  rw [fitDiffusionRHS_def, fitBdyBracket]
  ring

private lemma continuousOn_fitBdyBracket {l₁ l₂ T : ℝ}
    {u_l1 u_l2 ux_l1 ux_l2 : ℝ → ℝ}
    (hu1 : ContinuousOn u_l1 (Set.Icc 0 T)) (hu2 : ContinuousOn u_l2 (Set.Icc 0 T))
    (hux1 : ContinuousOn ux_l1 (Set.Icc 0 T)) (hux2 : ContinuousOn ux_l2 (Set.Icc 0 T))
    (lam : ℝ) :
    ContinuousOn (fitBdyBracket l₁ l₂ u_l1 u_l2 ux_l1 ux_l2 lam) (Set.Icc 0 T) := by
  have h1 : ContinuousOn (fun eta : ℝ ↦ (u_l1 eta : ℂ)) (Set.Icc 0 T) :=
    Complex.continuous_ofReal.comp_continuousOn hu1
  have h2 : ContinuousOn (fun eta : ℝ ↦ (u_l2 eta : ℂ)) (Set.Icc 0 T) :=
    Complex.continuous_ofReal.comp_continuousOn hu2
  have hx1 : ContinuousOn (fun eta : ℝ ↦ (ux_l1 eta : ℂ)) (Set.Icc 0 T) :=
    Complex.continuous_ofReal.comp_continuousOn hux1
  have hx2 : ContinuousOn (fun eta : ℝ ↦ (ux_l2 eta : ℂ)) (Set.Icc 0 T) :=
    Complex.continuous_ofReal.comp_continuousOn hux2
  unfold fitBdyBracket
  fun_prop

/-- Integrating-factor algebraic identity for `fitHomogSolution` (eliminating `t` from inside the
Volterra integral). -/
theorem fitHomogSolution_mul_exp (a b l₁ l₂ : ℝ) (φ u_l1 u_l2 ux_l1 ux_l2 : ℝ → ℝ)
    (lam t : ℝ) :
    fitHomogSolution a b l₁ l₂ φ u_l1 u_l2 ux_l1 ux_l2 lam t *
        Complex.exp (((b + a ^ 2 * lam ^ 2 : ℝ) : ℂ) * t) =
      spatialFIT l₁ l₂ φ lam +
        ((a ^ 2 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
          ∫ eta in (0 : ℝ)..t,
            (((ux_l2 eta : ℂ) * Complex.exp (-Complex.I * lam * l₂) -
                (ux_l1 eta : ℂ) * Complex.exp (-Complex.I * lam * l₁)) +
              Complex.I * lam *
                ((u_l2 eta : ℂ) * Complex.exp (-Complex.I * lam * l₂) -
                  (u_l1 eta : ℂ) * Complex.exp (-Complex.I * lam * l₁))) *
            Complex.exp (((b + a ^ 2 * lam ^ 2 : ℝ) : ℂ) * eta) := by
  let μ : ℂ := ((b + a ^ 2 * lam ^ 2 : ℝ) : ℂ)
  change (((a ^ 2 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
      (∫ eta in (0 : ℝ)..t,
        fitBdyBracket l₁ l₂ u_l1 u_l2 ux_l1 ux_l2 lam eta *
          Complex.exp (-μ * ((t : ℂ) - (eta : ℂ)))) +
      spatialFIT l₁ l₂ φ lam * Complex.exp (-μ * (t : ℂ))) * Complex.exp (μ * (t : ℂ)) =
    spatialFIT l₁ l₂ φ lam +
      ((a ^ 2 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
        ∫ eta in (0 : ℝ)..t,
          fitBdyBracket l₁ l₂ u_l1 u_l2 ux_l1 ux_l2 lam eta * Complex.exp (μ * (eta : ℂ))
  rw [add_mul, mul_assoc (spatialFIT l₁ l₂ φ lam), ← Complex.exp_add,
    show -μ * (t : ℂ) + μ * (t : ℂ) = 0 by ring,
    Complex.exp_zero, mul_one, mul_assoc, ← intervalIntegral.integral_mul_const]
  have hcongr : (∫ eta in (0 : ℝ)..t,
      fitBdyBracket l₁ l₂ u_l1 u_l2 ux_l1 ux_l2 lam eta *
        Complex.exp (-μ * ((t : ℂ) - (eta : ℂ))) * Complex.exp (μ * (t : ℂ))) =
      ∫ eta in (0 : ℝ)..t,
        fitBdyBracket l₁ l₂ u_l1 u_l2 ux_l1 ux_l2 lam eta *
          Complex.exp (μ * (eta : ℂ)) := by
    refine intervalIntegral.integral_congr fun eta _ ↦ ?_
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  rw [hcongr, add_comm]

/-- Continuity of `t ↦ fitHomogSolution ... lam t` on `[0, T]` for continuous boundary traces. -/
theorem continuousOn_fitHomogSolution (a b l₁ l₂ : ℝ) {T : ℝ} (hT : 0 ≤ T)
    (φ : ℝ → ℝ) {u_l1 u_l2 ux_l1 ux_l2 : ℝ → ℝ}
    (hu1 : ContinuousOn u_l1 (Set.Icc 0 T)) (hu2 : ContinuousOn u_l2 (Set.Icc 0 T))
    (hux1 : ContinuousOn ux_l1 (Set.Icc 0 T)) (hux2 : ContinuousOn ux_l2 (Set.Icc 0 T))
    (lam : ℝ) :
    ContinuousOn (fun t : ℝ ↦ fitHomogSolution a b l₁ l₂ φ u_l1 u_l2 ux_l1 ux_l2 lam t)
      (Set.Icc 0 T) := by
  let μ : ℂ := ((b + a ^ 2 * lam ^ 2 : ℝ) : ℂ)
  let G : ℝ → ℂ := fun eta ↦
    fitBdyBracket l₁ l₂ u_l1 u_l2 ux_l1 ux_l2 lam eta * Complex.exp (μ * (eta : ℂ))
  have hG_cont : ContinuousOn G (Set.Icc 0 T) :=
    (continuousOn_fitBdyBracket hu1 hu2 hux1 hux2 lam).mul
      (by fun_prop : Continuous fun eta : ℝ ↦ Complex.exp (μ * (eta : ℂ))).continuousOn
  have hG_int : IntegrableOn G (Set.uIcc 0 T) := by
    rw [Set.uIcc_of_le hT]
    exact hG_cont.integrableOn_Icc
  have hprim : ContinuousOn (fun t : ℝ ↦ ∫ eta in (0 : ℝ)..t, G eta) (Set.Icc 0 T) := by
    simpa only [Set.uIcc_of_le hT] using
      intervalIntegral.continuousOn_primitive_interval hG_int
  have h_eq : ∀ t : ℝ, fitHomogSolution a b l₁ l₂ φ u_l1 u_l2 ux_l1 ux_l2 lam t =
      (spatialFIT l₁ l₂ φ lam + ((a ^ 2 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
        ∫ eta in (0 : ℝ)..t, G eta) * Complex.exp (-μ * (t : ℂ)) := by
    intro t
    have hmul := fitHomogSolution_mul_exp a b l₁ l₂ φ u_l1 u_l2 ux_l1 ux_l2 lam t
    dsimp only [G, μ, fitBdyBracket]
    calc fitHomogSolution a b l₁ l₂ φ u_l1 u_l2 ux_l1 ux_l2 lam t
        = (fitHomogSolution a b l₁ l₂ φ u_l1 u_l2 ux_l1 ux_l2 lam t *
            Complex.exp (((b + a ^ 2 * lam ^ 2 : ℝ) : ℂ) * (t : ℂ))) *
            Complex.exp (-((b + a ^ 2 * lam ^ 2 : ℝ) : ℂ) * (t : ℂ)) := by
          rw [mul_assoc, ← Complex.exp_add,
            show ((b + a ^ 2 * lam ^ 2 : ℝ) : ℂ) * (t : ℂ) +
              -((b + a ^ 2 * lam ^ 2 : ℝ) : ℂ) * (t : ℂ) = 0 by ring,
            Complex.exp_zero, mul_one]
      _ = _ := by rw [hmul]
  simp_rw [h_eq]
  exact (continuousOn_const.add (continuousOn_const.mul hprim)).mul
    (by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (-μ * (t : ℂ))).continuousOn

/-- Integrating-factor derivative identity for `fitHomogSolution` on `(0, T)`. -/
theorem fitHomogSolution_integratingFactor (a b l₁ l₂ : ℝ) {T : ℝ}
    (φ : ℝ → ℝ) {u_l1 u_l2 ux_l1 ux_l2 : ℝ → ℝ}
    (hu1 : ContinuousOn u_l1 (Set.Icc 0 T)) (hu2 : ContinuousOn u_l2 (Set.Icc 0 T))
    (hux1 : ContinuousOn ux_l1 (Set.Icc 0 T)) (hux2 : ContinuousOn ux_l2 (Set.Icc 0 T))
    (lam : ℝ) {t : ℝ} (ht : t ∈ Set.Ioo 0 T) :
    HasDerivAt
      (fun τ : ℝ ↦ fitHomogSolution a b l₁ l₂ φ u_l1 u_l2 ux_l1 ux_l2 lam τ *
        Complex.exp (((b + a ^ 2 * lam ^ 2 : ℝ) : ℂ) * τ))
      (fitDiffusionRHS a l₁ l₂ (u_l1 t) (u_l2 t) (ux_l1 t) (ux_l2 t) lam *
        Complex.exp (((b + a ^ 2 * lam ^ 2 : ℝ) : ℂ) * t)) t := by
  let μ : ℂ := ((b + a ^ 2 * lam ^ 2 : ℝ) : ℂ)
  let G : ℝ → ℂ := fun eta ↦
    fitBdyBracket l₁ l₂ u_l1 u_l2 ux_l1 ux_l2 lam eta * Complex.exp (μ * (eta : ℂ))
  have hG_cont : ContinuousOn G (Set.Icc 0 T) :=
    (continuousOn_fitBdyBracket hu1 hu2 hux1 hux2 lam).mul
      (by fun_prop : Continuous fun eta : ℝ ↦ Complex.exp (μ * (eta : ℂ))).continuousOn
  have hG_int : IntervalIntegrable G volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1.le]
    exact (hG_cont.mono (Set.Icc_subset_Icc_right ht.2.le)).integrableOn_Icc
  have hG_ca : ContinuousAt G t :=
    (hG_cont t (Set.Ioo_subset_Icc_self ht)).continuousAt (Icc_mem_nhds ht.1 ht.2)
  have hderiv : HasDerivAt (fun τ : ℝ ↦ ∫ eta in (0 : ℝ)..τ, G eta) (G t) t :=
    intervalIntegral.integral_hasDerivAt_right hG_int
      ((hG_cont.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht) hG_ca
  have hfull : HasDerivAt
      (fun τ : ℝ ↦ spatialFIT l₁ l₂ φ lam +
        ((a ^ 2 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * ∫ eta in (0 : ℝ)..τ, G eta)
      (((a ^ 2 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * G t) t :=
    (hderiv.const_mul ((a ^ 2 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ)).const_add _
  refine (hfull.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ ?_)).congr_deriv ?_
  · dsimp only [G, μ, fitBdyBracket]
    exact fitHomogSolution_mul_exp a b l₁ l₂ φ u_l1 u_l2 ux_l1 ux_l2 lam τ
  · rw [fitDiffusionRHS_eq_mul_fitBdyBracket]
    dsimp only [G, μ]
    ring

/-- `fitHomogSolution` satisfies the homogeneous FIT ODE on `(0, T)`. -/
theorem hasDerivAt_fitHomogSolution (a b l₁ l₂ : ℝ) {T : ℝ}
    (φ : ℝ → ℝ) {u_l1 u_l2 ux_l1 ux_l2 : ℝ → ℝ}
    (hu1 : ContinuousOn u_l1 (Set.Icc 0 T)) (hu2 : ContinuousOn u_l2 (Set.Icc 0 T))
    (hux1 : ContinuousOn ux_l1 (Set.Icc 0 T)) (hux2 : ContinuousOn ux_l2 (Set.Icc 0 T))
    (lam : ℝ) {t : ℝ} (ht : t ∈ Set.Ioo 0 T) :
    HasDerivAt
      (fun τ : ℝ ↦ fitHomogSolution a b l₁ l₂ φ u_l1 u_l2 ux_l1 ux_l2 lam τ)
      (-((b + a ^ 2 * lam ^ 2 : ℝ) : ℂ) *
          fitHomogSolution a b l₁ l₂ φ u_l1 u_l2 ux_l1 ux_l2 lam t +
        fitDiffusionRHS a l₁ l₂ (u_l1 t) (u_l2 t) (ux_l1 t) (ux_l2 t) lam) t := by
  let μ : ℂ := ((b + a ^ 2 * lam ^ 2 : ℝ) : ℂ)
  let F : ℝ → ℂ := fun τ ↦ fitHomogSolution a b l₁ l₂ φ u_l1 u_l2 ux_l1 ux_l2 lam τ
  have h1 := fitHomogSolution_integratingFactor a b l₁ l₂ φ hu1 hu2 hux1 hux2 lam ht
  have h2 : HasDerivAt (fun τ : ℝ ↦ Complex.exp (-μ * (τ : ℂ)))
      (-μ * Complex.exp (-μ * (t : ℂ))) t := by
    have hlin : HasDerivAt (fun τ : ℝ ↦ -μ * (τ : ℂ)) (-μ) t := by
      simpa only [Complex.ofReal_one, mul_one] using
        (hasDerivAt_ofReal_comp (hasDerivAt_id' t)).const_mul (-μ)
    simpa only [mul_comm (Complex.exp _)] using hlin.cexp
  have hprod := h1.mul h2
  refine (hprod.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ ?_)).congr_deriv ?_
  · dsimp only [F, μ]
    change fitHomogSolution a b l₁ l₂ φ u_l1 u_l2 ux_l1 ux_l2 lam τ =
      (fitHomogSolution a b l₁ l₂ φ u_l1 u_l2 ux_l1 ux_l2 lam τ *
        Complex.exp (((b + a ^ 2 * lam ^ 2 : ℝ) : ℂ) * (τ : ℂ))) *
        Complex.exp (-((b + a ^ 2 * lam ^ 2 : ℝ) : ℂ) * (τ : ℂ))
    rw [mul_assoc, ← Complex.exp_add,
      show ((b + a ^ 2 * lam ^ 2 : ℝ) : ℂ) * (τ : ℂ) +
        -((b + a ^ 2 * lam ^ 2 : ℝ) : ℂ) * (τ : ℂ) = 0 by ring,
      Complex.exp_zero, mul_one]
  · dsimp only [F, μ]
    have hexp : Complex.exp (μ * (t : ℂ)) * Complex.exp (-μ * (t : ℂ)) = 1 := by
      rw [← Complex.exp_add, show μ * (t : ℂ) + -μ * (t : ℂ) = 0 by ring, Complex.exp_zero]
    linear_combination
      (fitDiffusionRHS a l₁ l₂ (u_l1 t) (u_l2 t) (ux_l1 t) (ux_l2 t) lam - μ * F t) * hexp

/-- Uniqueness for the homogeneous FIT ODE on `[0, T]` via the integrating factor. -/
theorem eq_fitHomogSolution_of_ode (a b l₁ l₂ : ℝ) {T : ℝ} (hT : 0 ≤ T)
    (φ : ℝ → ℝ) {u_l1 u_l2 ux_l1 ux_l2 : ℝ → ℝ}
    (hu1 : ContinuousOn u_l1 (Set.Icc 0 T)) (hu2 : ContinuousOn u_l2 (Set.Icc 0 T))
    (hux1 : ContinuousOn ux_l1 (Set.Icc 0 T)) (hux2 : ContinuousOn ux_l2 (Set.Icc 0 T))
    (lam : ℝ) {F : ℝ → ℂ}
    (hF_cont : ContinuousOn F (Set.Icc 0 T))
    (hF_init : F 0 = spatialFIT l₁ l₂ φ lam)
    (hF_ode : ∀ t ∈ Set.Ioo 0 T,
      HasDerivAt F
        (-((b + a ^ 2 * lam ^ 2 : ℝ) : ℂ) * F t +
          fitDiffusionRHS a l₁ l₂ (u_l1 t) (u_l2 t) (ux_l1 t) (ux_l2 t) lam) t) :
    ∀ t ∈ Set.Icc 0 T,
      F t = fitHomogSolution a b l₁ l₂ φ u_l1 u_l2 ux_l1 ux_l2 lam t := by
  let μ : ℂ := ((b + a ^ 2 * lam ^ 2 : ℝ) : ℂ)
  let F₀ : ℝ → ℂ := fun τ ↦ fitHomogSolution a b l₁ l₂ φ u_l1 u_l2 ux_l1 ux_l2 lam τ
  let H : ℝ → ℂ := fun τ ↦ (F τ - F₀ τ) * Complex.exp (μ * (τ : ℂ))
  have hF₀_cont : ContinuousOn F₀ (Set.Icc 0 T) :=
    continuousOn_fitHomogSolution a b l₁ l₂ hT φ hu1 hu2 hux1 hux2 lam
  have hH_cont : ContinuousOn H (Set.Icc 0 T) :=
    (hF_cont.sub hF₀_cont).mul
      (by fun_prop : Continuous fun τ : ℝ ↦ Complex.exp (μ * (τ : ℂ))).continuousOn
  have hH_zero : H 0 = 0 := by
    simp [H, F₀, hF_init]
  have hH_deriv : ∀ τ ∈ Set.Ioo 0 T, HasDerivAt H 0 τ := by
    intro τ hτ
    have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (μ * (s : ℂ)))
        (μ * Complex.exp (μ * (τ : ℂ))) τ := by
      have hlin : HasDerivAt (fun s : ℝ ↦ μ * (s : ℂ)) μ τ := by
        simpa only [Complex.ofReal_one, mul_one] using
          (hasDerivAt_ofReal_comp (hasDerivAt_id' τ)).const_mul μ
      simpa only [mul_comm (Complex.exp _)] using hlin.cexp
    have hdiff := (hF_ode τ hτ).sub
      (hasDerivAt_fitHomogSolution a b l₁ l₂ φ hu1 hu2 hux1 hux2 lam hτ)
    refine (hdiff.mul hexp).congr_deriv ?_
    change (-μ * F τ + fitDiffusionRHS a l₁ l₂ (u_l1 τ) (u_l2 τ) (ux_l1 τ) (ux_l2 τ) lam -
        (-μ * F₀ τ + fitDiffusionRHS a l₁ l₂ (u_l1 τ) (u_l2 τ) (ux_l1 τ) (ux_l2 τ) lam)) *
      Complex.exp (μ * (τ : ℂ)) + (F τ - F₀ τ) * (μ * Complex.exp (μ * (τ : ℂ))) = 0
    ring
  intro t ht
  have hHt : H t = 0 := by
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · exact hH_zero
    · have hre : (H t).re = 0 := by
        have hcont_re : ContinuousOn (fun τ : ℝ ↦ (H τ).re) (Set.Icc 0 t) :=
          Complex.continuous_re.comp_continuousOn
            (hH_cont.mono (Set.Icc_subset_Icc_right ht.2))
        have hderiv_re : ∀ τ ∈ Set.Ioo 0 t, HasDerivAt (fun s : ℝ ↦ (H s).re) 0 τ :=
          fun τ hτ ↦ Complex.reCLM.hasFDerivAt.comp_hasDerivAt τ
            (hH_deriv τ ⟨hτ.1, hτ.2.trans_le ht.2⟩) |>.congr_deriv (by simp)
        obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ ↦ (H s).re)
          (fun _ ↦ 0) ht_pos hcont_re hderiv_re
        have hsub : ((H t).re - (H 0).re) / (t - 0) = 0 := hc.symm
        rw [hH_zero, Complex.zero_re, sub_zero, sub_zero, div_eq_zero_iff] at hsub
        exact hsub.resolve_right ht_pos.ne'
      have him : (H t).im = 0 := by
        have hcont_im : ContinuousOn (fun τ : ℝ ↦ (H τ).im) (Set.Icc 0 t) :=
          Complex.continuous_im.comp_continuousOn
            (hH_cont.mono (Set.Icc_subset_Icc_right ht.2))
        have hderiv_im : ∀ τ ∈ Set.Ioo 0 t, HasDerivAt (fun s : ℝ ↦ (H s).im) 0 τ :=
          fun τ hτ ↦ Complex.imCLM.hasFDerivAt.comp_hasDerivAt τ
            (hH_deriv τ ⟨hτ.1, hτ.2.trans_le ht.2⟩) |>.congr_deriv (by simp)
        obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ ↦ (H s).im)
          (fun _ ↦ 0) ht_pos hcont_im hderiv_im
        have hsub : ((H t).im - (H 0).im) / (t - 0) = 0 := hc.symm
        rw [hH_zero, Complex.zero_im, sub_zero, sub_zero, div_eq_zero_iff] at hsub
        exact hsub.resolve_right ht_pos.ne'
      exact Complex.ext hre him
  have hmul_zero : (F t - F₀ t) * Complex.exp (μ * (t : ℂ)) = 0 := hHt
  rcases mul_eq_zero.mp hmul_zero with hdiff | hexp
  · exact sub_eq_zero.mp hdiff
  · exact absurd hexp (Complex.exp_ne_zero _)

/-- Bridge from a smooth solution `u₁` of the homogeneous reaction--diffusion PDE on
`[l₁, l₂] × [0, T]` to `fitHomogSolution`. -/
theorem spatialFIT_homogPDE_eq_fitHomogSolution {a b l₁ l₂ T : ℝ}
    (hl : l₁ ≤ l₂) (hT : 0 < T)
    {φ : ℝ → ℝ} {u₁ ux uxx ut : ℝ → ℝ → ℝ}
    (hpde : IsReactionDiffusionPDE a b (fun _ _ ↦ 0) l₁ l₂ T u₁)
    (hinit : HasInitialCondition l₁ l₂ φ u₁)
    (hu_cont : ContinuousOn (Function.uncurry u₁) (Set.Icc l₁ l₂ ×ˢ Set.Icc 0 T))
    (hux : ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Icc l₁ l₂, HasDerivAt (fun ξ ↦ u₁ ξ t) (ux x t) x)
    (hux_cont_x : ∀ t ∈ Set.Icc 0 T, ContinuousOn (fun x ↦ ux x t) (Set.Icc l₁ l₂))
    (hux_l1 : ContinuousOn (ux l₁) (Set.Icc 0 T))
    (hux_l2 : ContinuousOn (ux l₂) (Set.Icc 0 T))
    (huxx : ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Set.Icc l₁ l₂, HasDerivAt (fun ξ ↦ ux ξ t) (uxx x t) x)
    (huxx_int : ∀ t ∈ Set.Ioo 0 T, IntervalIntegrable (fun x ↦ uxx x t) volume l₁ l₂)
    (hut : ∀ x ∈ Set.Ioo l₁ l₂, ∀ t ∈ Set.Ioo 0 T, HasDerivAt (fun τ ↦ u₁ x τ) (ut x t) t)
    (hut_cont : ContinuousOn (Function.uncurry ut) (Set.Icc l₁ l₂ ×ˢ Set.Icc 0 T))
    (lam : ℝ) :
    ∀ t ∈ Set.Icc 0 T,
      spatialFIT l₁ l₂ (fun x ↦ u₁ x t) lam =
        fitHomogSolution a b l₁ l₂ φ (u₁ l₁) (u₁ l₂) (ux l₁) (ux l₂) lam t := by
  have hu_l1 : ContinuousOn (u₁ l₁) (Set.Icc 0 T) :=
    hu_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun t ht ↦ ⟨⟨le_rfl, hl⟩, ht⟩)
  have hu_l2 : ContinuousOn (u₁ l₂) (Set.Icc 0 T) :=
    hu_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun t ht ↦ ⟨⟨hl, le_rfl⟩, ht⟩)
  let F : ℝ → ℂ := fun t ↦ spatialFIT l₁ l₂ (fun x ↦ u₁ x t) lam
  have hK_compact : IsCompact (Set.Icc l₁ l₂ ×ˢ Set.Icc 0 T) :=
    isCompact_Icc.prod isCompact_Icc
  have hF_cont : ContinuousOn F (Set.Icc 0 T) := by
    obtain ⟨M, hM⟩ := hK_compact.exists_bound_of_continuousOn hu_cont
    let Φ : ℝ → ℝ → ℂ := fun τ x ↦ Complex.exp (-Complex.I * lam * x) * (u₁ x τ : ℂ)
    have hΦ_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Φ p.1 p.2) (Set.Icc 0 T ×ˢ Set.Icc l₁ l₂) := by
      have hswap : ContinuousOn (fun p : ℝ × ℝ ↦ Function.uncurry u₁ (p.2, p.1))
          (Set.Icc 0 T ×ˢ Set.Icc l₁ l₂) :=
        hu_cont.comp continuous_swap.continuousOn (fun p hp ↦ ⟨hp.2, hp.1⟩)
      have hexp : Continuous (fun p : ℝ × ℝ ↦ Complex.exp (-Complex.I * lam * p.2)) := by
        fun_prop
      exact hexp.continuousOn.mul (Complex.continuous_ofReal.comp_continuousOn hswap)
    have hint_cont : ContinuousOn (fun τ : ℝ ↦ ∫ x in l₁..l₂, Φ τ x) (Set.Icc 0 T) := by
      simp_rw [intervalIntegral.integral_of_le hl]
      intro τ₀ hτ₀
      refine continuousWithinAt_of_dominated (F := Φ) (bound := fun _ ↦ M)
        (s := Set.Icc 0 T) ?_ ?_ (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
      · filter_upwards [self_mem_nhdsWithin] with τ hτ
        have hslice : ContinuousOn (Φ τ) (Set.Icc l₁ l₂) :=
          hΦ_cont.comp (continuous_const.prodMk continuous_id).continuousOn
            (fun x hx ↦ ⟨hτ, hx⟩)
        exact (hslice.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
      · filter_upwards [self_mem_nhdsWithin] with τ hτ
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        have hx_icc : x ∈ Set.Icc l₁ l₂ := Set.Ioc_subset_Icc_self hx
        rw [norm_mul, Complex.norm_exp,
          show (-Complex.I * (lam : ℂ) * (x : ℂ)).re = 0 by simp, Real.exp_zero, one_mul,
          Complex.norm_real]
        exact hM (x, τ) ⟨hx_icc, hτ⟩
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        exact (hΦ_cont.comp (continuous_id.prodMk continuous_const).continuousOn
          (fun τ hτ ↦ ⟨hτ, Set.Ioc_subset_Icc_self hx⟩)) τ₀ hτ₀
    exact continuousOn_const.mul hint_cont
  have hF_init : F 0 = spatialFIT l₁ l₂ φ lam := by
    dsimp only [F]
    rw [spatialFIT_def, spatialFIT_def]
    congr 1
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le hl] at hx
    rw [hinit x hx]
  have hF_ode : ∀ t ∈ Set.Ioo 0 T,
      HasDerivAt F
        (-((b + a ^ 2 * lam ^ 2 : ℝ) : ℂ) * F t +
          fitDiffusionRHS a l₁ l₂ (u₁ l₁ t) (u₁ l₂ t) (ux l₁ t) (ux l₂ t) lam) t := by
    intro t ht
    obtain ⟨M, hM⟩ := hK_compact.exists_bound_of_continuousOn hut_cont
    let Φ : ℝ → ℝ → ℂ := fun τ x ↦ Complex.exp (-Complex.I * lam * x) * (u₁ x τ : ℂ)
    let Φ' : ℝ → ℝ → ℂ := fun τ x ↦ Complex.exp (-Complex.I * lam * x) * (ut x τ : ℂ)
    have hs_nhds : Set.Ioo 0 T ∈ 𝓝 t := isOpen_Ioo.mem_nhds ht
    have hΦ_meas : ∀ᶠ τ in 𝓝 t, AEStronglyMeasurable (Φ τ) (volume.restrict (Ι l₁ l₂)) := by
      filter_upwards [hs_nhds] with τ hτ
      have hslice : ContinuousOn (Φ τ) (Set.Icc l₁ l₂) := by
        have h1 : ContinuousOn (fun x : ℝ ↦ Function.uncurry u₁ (x, τ)) (Set.Icc l₁ l₂) :=
          hu_cont.comp (continuous_id.prodMk continuous_const).continuousOn
            (fun x hx ↦ ⟨hx, Set.Ioo_subset_Icc_self hτ⟩)
        exact (by fun_prop : Continuous fun x : ℝ ↦
          Complex.exp (-Complex.I * lam * x)).continuousOn.mul
          (Complex.continuous_ofReal.comp_continuousOn h1)
      rw [Set.uIoc_of_le hl]
      exact (hslice.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    have hΦ_int : IntervalIntegrable (Φ t) volume l₁ l₂ := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hl]
      have hslice : ContinuousOn (Φ t) (Set.Icc l₁ l₂) := by
        have h1 : ContinuousOn (fun x : ℝ ↦ Function.uncurry u₁ (x, t)) (Set.Icc l₁ l₂) :=
          hu_cont.comp (continuous_id.prodMk continuous_const).continuousOn
            (fun x hx ↦ ⟨hx, Set.Ioo_subset_Icc_self ht⟩)
        exact (by fun_prop : Continuous fun x : ℝ ↦
          Complex.exp (-Complex.I * lam * x)).continuousOn.mul
          (Complex.continuous_ofReal.comp_continuousOn h1)
      exact hslice.integrableOn_Icc
    have hΦ'_meas : AEStronglyMeasurable (Φ' t) (volume.restrict (Ι l₁ l₂)) := by
      have hslice : ContinuousOn (Φ' t) (Set.Icc l₁ l₂) := by
        have h1 : ContinuousOn (fun x : ℝ ↦ Function.uncurry ut (x, t)) (Set.Icc l₁ l₂) :=
          hut_cont.comp (continuous_id.prodMk continuous_const).continuousOn
            (fun x hx ↦ ⟨hx, Set.Ioo_subset_Icc_self ht⟩)
        exact (by fun_prop : Continuous fun x : ℝ ↦
          Complex.exp (-Complex.I * lam * x)).continuousOn.mul
          (Complex.continuous_ofReal.comp_continuousOn h1)
      rw [Set.uIoc_of_le hl]
      exact (hslice.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    have h_bound : ∀ᵐ x ∂volume, x ∈ Ι l₁ l₂ → ∀ τ ∈ Set.Ioo 0 T, ‖Φ' τ x‖ ≤ M := by
      filter_upwards with x hx τ hτ
      rw [Set.uIoc_of_le hl] at hx
      rw [norm_mul, Complex.norm_exp,
        show (-Complex.I * (lam : ℂ) * (x : ℂ)).re = 0 by simp, Real.exp_zero, one_mul,
        Complex.norm_real]
      exact hM (x, τ) ⟨Set.Ioc_subset_Icc_self hx, Set.Ioo_subset_Icc_self hτ⟩
    have h_diff : ∀ᵐ x ∂volume, x ∈ Ι l₁ l₂ →
        ∀ τ ∈ Set.Ioo 0 T, HasDerivAt (fun s ↦ Φ s x) (Φ' τ x) τ := by
      filter_upwards [Ioo_ae_eq_Ioc] with x hIoo hx τ hτ
      rw [Set.uIoc_of_le hl] at hx
      have hx_ioo : x ∈ Set.Ioo l₁ l₂ := hIoo.mpr hx
      exact (hasDerivAt_ofReal_comp (hut x hx_ioo τ hτ)).const_mul _
    obtain ⟨_, hleib⟩ := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      hs_nhds hΦ_meas hΦ_int hΦ'_meas h_bound intervalIntegrable_const h_diff
    have hF_deriv : HasDerivAt F (spatialFIT l₁ l₂ (fun x ↦ ut x t) lam) t := by
      simpa only [F, spatialFIT_def, Φ, Φ'] using
        hleib.const_mul ((Real.sqrt (2 * Real.pi) : ℂ))⁻¹
    have hfit_eq : spatialFIT l₁ l₂ (fun x ↦ ut x t) lam =
        spatialFIT l₁ l₂ (fun x ↦ a ^ 2 * uxx x t - b * u₁ x t) lam := by
      rw [spatialFIT_def, spatialFIT_def]
      congr 1
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [Ioo_ae_eq_Ioc] with x hIoo hx
      rw [Set.uIoc_of_le hl] at hx
      have hx_ioo : x ∈ Set.Ioo l₁ l₂ := hIoo.mpr hx
      have ht_icc : t ∈ Set.Icc 0 T := Set.Ioo_subset_Icc_self ht
      have hdt : deriv (fun τ ↦ u₁ x τ) t = ut x t := (hut x hx_ioo t ht).deriv
      have hdx_ev : (fun ξ ↦ deriv (fun ζ ↦ u₁ ζ t) ξ) =ᶠ[𝓝 x] (fun ξ ↦ ux ξ t) := by
        filter_upwards [Icc_mem_nhds hx_ioo.1 hx_ioo.2] with ξ hξ
        exact (hux t ht_icc ξ hξ).deriv
      have hdxx : deriv (fun ξ ↦ deriv (fun ζ ↦ u₁ ζ t) ξ) x = uxx x t := by
        rw [hdx_ev.deriv_eq]
        exact (huxx t ht x (Set.Ioo_subset_Icc_self hx_ioo)).deriv
      have hpde_pt := hpde x hx_ioo t ht
      rw [hdt, hdxx] at hpde_pt
      have hut_eq : ut x t = a ^ 2 * uxx x t - b * u₁ x t := by linarith
      rw [hut_eq]
    have hu_int_t : IntervalIntegrable (fun x ↦ u₁ x t) volume l₁ l₂ := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hl]
      exact (hu_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun x hx ↦ ⟨hx, Set.Ioo_subset_Icc_self ht⟩)).integrableOn_Icc
    have hsec := spatialFIT_secondDeriv (a := a) hl (hux t (Set.Ioo_subset_Icc_self ht))
      (huxx t ht) (hux_cont_x t (Set.Ioo_subset_Icc_self ht)) (huxx_int t ht) lam
    have hlin : spatialFIT l₁ l₂ (fun x ↦ a ^ 2 * uxx x t - b * u₁ x t) lam =
        (a : ℂ) ^ 2 * spatialFIT l₁ l₂ (fun x ↦ uxx x t) lam -
          (b : ℂ) * spatialFIT l₁ l₂ (fun x ↦ u₁ x t) lam := by
      rw [spatialFIT_sub ((huxx_int t ht).const_mul (a ^ 2)) (hu_int_t.const_mul b),
        spatialFIT_const_mul, spatialFIT_const_mul]
      push_cast
      ring
    refine hF_deriv.congr_deriv ?_
    rw [hfit_eq, hlin, hsec]
    dsimp only [F]
    push_cast
    ring
  exact eq_fitHomogSolution_of_ode a b l₁ l₂ hT.le φ hu_l1 hu_l2 hux_l1 hux_l2 lam
    hF_cont hF_init hF_ode

end Papers.arxiv_2305_12911
