module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Jelbart, Christian Kuehn, "A Formal
   Geometric Blow-up Method for Pattern Forming Systems", arXiv:2302.06343 (v1),
   https://arxiv.org/abs/2302.06343. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2302_06343.BlowUp

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Planar Kolmogorov Navier--Stokes System and Conserved Long-Wave Bifurcation

Formalization of Section 3.4 (model problem `(M4)`: perturbed planar Kolmogorov / incompressible
Navier--Stokes flow, Orr--Sommerfeld `O(ξ^6)` leading eigenvalue expansion, and conserved static
and dynamic long-wave bifurcations under modified Assumption 3') of Samuel Jelbart and Christian
Kuehn, *A Formal Geometric Blow-up Method for Pattern Forming Systems* (`arXiv:2302.06343v1`), under
standard Lean axioms. For Section 5.4 (blown-up Navier--Stokes matching hierarchy and dynamic
Cahn--Hilliard modulation equations), see `Papers.arxiv_2302_06343.NavierStokesModulation`.

## Main declarations

- `SmoothField3`, `SmoothEnv`, `partialX`, `partialY`, `partialT`, `envX`, `envT`: smooth 3D
  fields, 2D modulation envelopes, partial derivatives, and `2π`-periodic ODE solvers.
- `SatisfiesNSConstraints`, `IsKolmogorovDynamicNS`, `IsPerturbedKolmogorovNS`,
  `kolmogorov_printed_cos_forcing_not_steady`, `kolmogorov_sin_forcing_steady`,
  `kolmogorov_dynamic_perturbation_iff`: forcing discrepancy counterexample, steady-state
  verification, and exact reduction to `\eqref{eq:dynamic_ns}`--`\eqref{eq:ns_constraints}`.
- `kolmogorovLeadingEig`, `IsKolmogorovEigExpansion`, `kolmogorov_eigExpansion_unique`,
  `exists_kolmogorov_eigExpansion`, `kolmogorovNeutralPlus`, `kolmogorovNeutralMinus`,
  `isConservedStaticLongWaveBifurcation_kolmogorovLeadingEig`,
  `IsConservedDynamicLongWaveBifurcation`, `isConservedDynamicLongWaveBifurcation_kolmogorov`:
  Orr--Sommerfeld `O(ξ^6)` expansion and conserved static and dynamic long-wave bifurcation proofs.
- `kolmogorovNeutralPlus_slope_ne_printed`, `cahnHilliard_static_linear_coeff_ne_printed`:
  neutral-curve slope and static Cahn--Hilliard linear diffusion coefficient errata witnesses.

## Source correspondence

- `\eqref{eq:dynamic_ns_original}`--`\eqref{eq:static_ns}` (`arXiv_version.tex` L770--865):
  `IsKolmogorovDynamicNS`, `IsPerturbedKolmogorovNS`, `kolmogorov_sin_forcing_steady`,
  `kolmogorov_dynamic_perturbation_iff`.
- Leading eigenvalue expansion and conserved static and dynamic long-wave bifurcations (L866--885):
  `IsKolmogorovEigExpansion`, `kolmogorovLeadingEig`, `kolmogorov_eigExpansion_unique`,
  `exists_kolmogorov_eigExpansion`, `isConservedStaticLongWaveBifurcation_kolmogorovLeadingEig`,
  `IsConservedDynamicLongWaveBifurcation`, `isConservedDynamicLongWaveBifurcation_kolmogorov`.

## Formalization Notes

- `\eqref{eq:dynamic_ns_original}` (L773) and `\eqref{eq:static_ns_original}` (L791) print body
  force `R cos y e_x`, for which `U* = (R sin y, 0)` has residual `R ≠ 0` at `y = 0`
  (`kolmogorov_printed_cos_forcing_not_steady`); standard forcing `R sin y e_x` yields `U*` and
  `\eqref{eq:dynamic_ns}` identically (`kolmogorov_sin_forcing_steady`).
- Line 884 prints neutral wave-number asymptotics `±√(2/3) δ + O(δ^2)` instead of
  `±√(√2/3) δ + O(δ^2)` (`kolmogorovNeutralPlus_slope_ne_printed`).
- Static Cahn--Hilliard modulation reduction `\eqref{eq:modulation_eqn_static_ch}` (L898--922)
  prints linear diffusion term `-3 ∂_X^2 A` instead of `-√2 ∂_X^2 A`
  (`cahnHilliard_static_linear_coeff_ne_printed`).
-/

@[expose] public section

namespace Papers.arxiv_2302_06343

open Filter Function Real Set Topology
open scoped ContDiff

section PeriodicAndSmoothHelpers

/-- Joint smoothness `C^∞(ℝ³)` of a scalar space-time field `f(x, y, t)`. -/
def SmoothField3 (f : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2)

/-- Joint smoothness `C^∞(ℝ²)` of a modulation envelope `A(x, t)`. -/
def SmoothEnv (A : ℝ → ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ A p.1 p.2)

@[simp] theorem smoothField3_iff (f : ℝ → ℝ → ℝ → ℝ) :
    SmoothField3 f ↔ ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) := Iff.rfl

@[simp] theorem smoothEnv_iff (A : ℝ → ℝ → ℝ) :
    SmoothEnv A ↔ ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ A p.1 p.2) := Iff.rfl

/-- Spatial partial derivative `∂_x f(x, y, t)`. -/
noncomputable def partialX (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ := deriv (fun x' ↦ f x' y t) x
/-- Vertical partial derivative `∂_y f(x, y, t)`. -/
noncomputable def partialY (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ := deriv (fun y' ↦ f x y' t) y
/-- Temporal partial derivative `∂_t f(x, y, t)`. -/
noncomputable def partialT (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ := deriv (fun t' ↦ f x y t') t
/-- Spatial partial derivative `∂_x A(x, t)` of a 2D modulation envelope. -/
noncomputable def envX (A : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ := deriv (fun x' ↦ A x' t) x
/-- Temporal partial derivative `∂_t A(x, t)` of a 2D modulation envelope. -/
noncomputable def envT (A : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ := deriv (fun t' ↦ A x t') t

@[simp] theorem partialX_apply (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    partialX f x y t = deriv (fun x' ↦ f x' y t) x := rfl
@[simp] theorem partialY_apply (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    partialY f x y t = deriv (fun y' ↦ f x y' t) y := rfl
@[simp] theorem partialT_apply (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    partialT f x y t = deriv (fun t' ↦ f x y t') t := rfl
@[simp] theorem envX_apply (A : ℝ → ℝ → ℝ) (x t : ℝ) :
    envX A x t = deriv (fun x' ↦ A x' t) x := rfl
@[simp] theorem envT_apply (A : ℝ → ℝ → ℝ) (x t : ℝ) :
    envT A x t = deriv (fun t' ↦ A x t') t := rfl

private lemma deriv_eq_of_hasDerivAt {f g : ℝ → ℝ} {x d : ℝ} (h : ∀ s, f s = g s)
    (hd : HasDerivAt g d x) : deriv f x = d := by
  rw [funext h]; exact hd.deriv

/-- Smoothness of `deriv f` for `C^∞` scalar functions `f : ℝ → ℝ`. -/
theorem contDiff_deriv_infty {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (deriv f) := by
  rw [show deriv f = fun x ↦ fderiv ℝ f x 1 from
    funext fun x ↦ (hf.differentiable (by simp) x).hasFDerivAt.hasDerivAt.deriv]
  exact (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

/-- Pointwise `HasDerivAt` in `x` for a `SmoothField3` function. -/
theorem hasDerivAt_partialX {f : ℝ → ℝ → ℝ → ℝ} (hf : SmoothField3 f) (x y t : ℝ) :
    HasDerivAt (fun x' ↦ f x' y t) (partialX f x y t) x :=
  ((hf.comp (contDiff_id.prodMk (contDiff_const.prodMk contDiff_const))).differentiable
    (by simp) x).hasDerivAt

/-- Pointwise `HasDerivAt` in `y` for a `SmoothField3` function. -/
theorem hasDerivAt_partialY {f : ℝ → ℝ → ℝ → ℝ} (hf : SmoothField3 f) (x y t : ℝ) :
    HasDerivAt (fun y' ↦ f x y' t) (partialY f x y t) y :=
  ((hf.comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))).differentiable
    (by simp) y).hasDerivAt

/-- Pointwise `HasDerivAt` in `t` for a `SmoothField3` function. -/
theorem hasDerivAt_partialT {f : ℝ → ℝ → ℝ → ℝ} (hf : SmoothField3 f) (x y t : ℝ) :
    HasDerivAt (fun t' ↦ f x y t') (partialT f x y t) t :=
  ((hf.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))).differentiable
    (by simp) t).hasDerivAt

/-- Closure of `SmoothField3` under `partialX`. -/
theorem smoothField3_partialX {f : ℝ → ℝ → ℝ → ℝ} (hf : SmoothField3 f) :
    SmoothField3 (partialX f) := by
  rw [smoothField3_iff, show (fun q : ℝ × ℝ × ℝ ↦ partialX f q.1 q.2.1 q.2.2) =
      fun q ↦ fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) q (1, 0, 0) from funext fun q ↦ by
    simpa [Function.comp_def] using ((hf.differentiable (by simp) q).hasFDerivAt.comp_hasDerivAt
      q.1 ((hasDerivAt_id q.1).prodMk ((hasDerivAt_const q.1 q.2.1).prodMk
        (hasDerivAt_const q.1 q.2.2)))).deriv]
  exact (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

/-- Closure of `SmoothField3` under `partialY`. -/
theorem smoothField3_partialY {f : ℝ → ℝ → ℝ → ℝ} (hf : SmoothField3 f) :
    SmoothField3 (partialY f) := by
  rw [smoothField3_iff, show (fun q : ℝ × ℝ × ℝ ↦ partialY f q.1 q.2.1 q.2.2) =
      fun q ↦ fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) q (0, 1, 0) from funext fun q ↦ by
    simpa [Function.comp_def] using ((hf.differentiable (by simp) q).hasFDerivAt.comp_hasDerivAt
      q.2.1 ((hasDerivAt_const q.2.1 q.1).prodMk ((hasDerivAt_id q.2.1).prodMk
        (hasDerivAt_const q.2.1 q.2.2)))).deriv]
  exact (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

/-- Closure of `SmoothEnv` under `envX`. -/
theorem smoothEnv_envX {A : ℝ → ℝ → ℝ} (hA : SmoothEnv A) : SmoothEnv (envX A) := by
  rw [smoothEnv_iff, show (fun p : ℝ × ℝ ↦ envX A p.1 p.2) =
      fun p ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ A q.1 q.2) p (1, 0) from funext fun p ↦ by
    simpa [Function.comp_def] using ((hA.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt
      p.1 ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv]
  exact (hA.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

/-- Pointwise `HasDerivAt` in `x` for a `SmoothEnv` envelope. -/
theorem hasDerivAt_envX {A : ℝ → ℝ → ℝ} (hA : SmoothEnv A) (x t : ℝ) :
    HasDerivAt (fun x' ↦ A x' t) (envX A x t) x :=
  ((hA.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) x).hasDerivAt

/-- Smoothness in `y` of a slice `y ↦ f x y t` of a `SmoothField3` function. -/
theorem contDiff_y_slice {f : ℝ → ℝ → ℝ → ℝ} (hf : SmoothField3 f) (x t : ℝ) :
    ContDiff ℝ ∞ (fun y ↦ f x y t) :=
  hf.comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))

/-- Smoothness of the `y = 0` trace `(x, t) ↦ f x 0 t` of a `SmoothField3` function. -/
theorem smoothEnv_at_zero {f : ℝ → ℝ → ℝ → ℝ} (hf : SmoothField3 f) :
    SmoothEnv (fun x t ↦ f x 0 t) :=
  hf.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))

/-- A real function with everywhere vanishing derivative equals its value at `0`. -/
theorem eq_const_of_forall_hasDerivAt_zero {g : ℝ → ℝ} (hg : ∀ y : ℝ, HasDerivAt g 0 y)
    (y : ℝ) : g y = g 0 :=
  eq_const_of_hasDerivAt_zero convex_univ (fun s _ ↦ hg s) (mem_univ 0) (mem_univ y)

/-- Integrating the continuous derivative of a `2π`-periodic function over `[-π, π]` gives `0`. -/
theorem integral_deriv_eq_zero_of_periodic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {g g' : ℝ → E} (hp : Periodic g (2 * π))
    (hd : ∀ y : ℝ, HasDerivAt g (g' y) y) (hc : Continuous g') :
    ∫ y in -π..π, g' y = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hd y) (hc.intervalIntegrable _ _)]
  exact sub_eq_zero.mpr (by simpa [show -π + 2 * π = π by ring] using hp (-π))

/-- Uniqueness for `h'' = c` on `2π`-periodic functions with zero mean over `[-π, π]`. -/
theorem periodic_zero_mean_of_second_deriv_const {h h' : ℝ → ℝ} {c : ℝ}
    (hp : Periodic h (2 * π)) (hmean : ∫ y in -π..π, h y = 0)
    (hd1 : ∀ y : ℝ, HasDerivAt h (h' y) y) (hd2 : ∀ y : ℝ, HasDerivAt h' c y) :
    c = 0 ∧ ∀ y : ℝ, h y = 0 := by
  have hh' : ∀ y, h' y = h' 0 + c * y := fun y ↦ by
    have h0 := eq_const_of_forall_hasDerivAt_zero (fun s ↦
      ((hd2 s).fun_sub ((hasDerivAt_id s).const_mul c)).congr_deriv (by ring)) y
    simp only [id] at h0; linarith
  have hh : ∀ y, h y = h 0 + h' 0 * y + c / 2 * y ^ 2 := fun y ↦ by
    have h0 := eq_const_of_forall_hasDerivAt_zero (fun s ↦ by
      have hp1 : HasDerivAt (fun u ↦ h 0 + h' 0 * u + c / 2 * u ^ 2) (h' 0 + c * s) s :=
        (((hasDerivAt_const s (h 0)).fun_add ((hasDerivAt_id s).const_mul (h' 0))).fun_add
          (((hasDerivAt_id s).fun_pow 2).const_mul (c / 2))).congr_deriv (by simp; ring)
      exact ((hd1 s).fun_sub hp1).congr_deriv (by rw [hh' s]; ring)) y
    linarith [show (0 : ℝ) ^ 2 = 0 by norm_num]
  have heven : h π = h (-π) := by simpa [show -π + 2 * π = π by ring] using hp (-π)
  have hh'0 : h' 0 = 0 := by rw [hh π, hh (-π)] at heven; nlinarith [pi_pos]
  have hc0 : c = 0 := by
    have h2 := hp 0; simp only [zero_add, hh (2 * π), hh'0] at h2
    nlinarith [sq_pos_of_pos pi_pos]
  have hconst : ∀ u, h u = h 0 := fun u ↦ by rw [hh u, hh'0, hc0]; ring
  have hint : ∫ u in -π..π, h u = 2 * π * h 0 := by
    simp only [hconst]; rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  exact ⟨hc0, fun y ↦ by rw [hconst y]; nlinarith [pi_pos, hmean, hint]⟩

/-- Exact integral of a degree-`2` trigonometric polynomial over `[-π, π]`. -/
theorem integral_trig_poly_pi (c₀ c₁ c₂ c₃ c₄ c₅ : ℝ) :
    (∫ y in -π..π, (c₀ + c₁ * Real.sin y + c₂ * Real.cos y + c₃ * (Real.sin y * Real.cos y) +
      c₄ * (Real.sin y) ^ 2 + c₅ * (Real.cos y) ^ 2)) = π * (2 * c₀ + c₄ + c₅) := by
  let F : ℝ → ℝ := fun y ↦ (c₀ + c₄ / 2 + c₅ / 2) * y - c₁ * Real.cos y + c₂ * Real.sin y +
    c₃ / 2 * (Real.sin y) ^ 2 + (c₅ - c₄) / 2 * (Real.sin y * Real.cos y)
  have hd : ∀ y ∈ Set.uIcc (-π) π, HasDerivAt F (c₀ + c₁ * Real.sin y + c₂ * Real.cos y +
      c₃ * (Real.sin y * Real.cos y) + c₄ * (Real.sin y) ^ 2 + c₅ * (Real.cos y) ^ 2) y :=
    fun y _ ↦ ((((((hasDerivAt_id y).const_mul (c₀ + c₄ / 2 + c₅ / 2)).fun_sub
      ((Real.hasDerivAt_cos y).const_mul c₁)).fun_add
      ((Real.hasDerivAt_sin y).const_mul c₂)).fun_add
      (((Real.hasDerivAt_sin y).fun_pow 2).const_mul (c₃ / 2))).fun_add
      (((Real.hasDerivAt_sin y).fun_mul (Real.hasDerivAt_cos y)).const_mul
        ((c₅ - c₄) / 2))).congr_deriv (by
      have hc2 : (Real.cos y) ^ 2 = 1 - (Real.sin y) ^ 2 := by linarith [Real.sin_sq_add_cos_sq y]
      push_cast; simp only [pow_one, ← sq, hc2]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  simp [F, Real.sin_pi, Real.sin_neg, Real.cos_neg]; ring

private lemma trig_poly_zero_of_integral_zero {g : ℝ → ℝ} {c₀ c₁ c₂ c₃ c₄ c₅ : ℝ}
    (hg : ∫ y in -π..π, g y = 0)
    (heq : ∀ y, g y = c₀ + c₁ * Real.sin y + c₂ * Real.cos y +
      c₃ * (Real.sin y * Real.cos y) + c₄ * (Real.sin y) ^ 2 + c₅ * (Real.cos y) ^ 2) :
    2 * c₀ + c₄ + c₅ = 0 := by
  rw [funext heq, integral_trig_poly_pi] at hg; nlinarith [pi_pos, hg]

private lemma integral_sin_pi : ∫ y in -π..π, Real.sin y = 0 := by
  simpa using integral_trig_poly_pi 0 1 0 0 0 0

private lemma integral_cos_pi : ∫ y in -π..π, Real.cos y = 0 := by
  simpa using integral_trig_poly_pi 0 0 1 0 0 0

/-- `2π`-periodicity of `y ↦ sin (2 y)`. -/
theorem periodic_sin_two_mul : Periodic (fun y : ℝ ↦ Real.sin (2 * y)) (2 * π) := fun y ↦ by
  simpa [show 2 * (y + 2 * π) = 2 * y + 2 * (2 * π) by ring] using
    (Real.sin_periodic.nat_mul 2) (2 * y)

/-- `2π`-periodicity of `y ↦ cos (2 y)`. -/
theorem periodic_cos_two_mul : Periodic (fun y : ℝ ↦ Real.cos (2 * y)) (2 * π) := fun y ↦ by
  simpa [show 2 * (y + 2 * π) = 2 * y + 2 * (2 * π) by ring] using
    (Real.cos_periodic.nat_mul 2) (2 * y)

private lemma cos_two_mul_eq (y : ℝ) : Real.cos (2 * y) = 1 - 2 * (Real.sin y) ^ 2 := by
  rw [Real.cos_two_mul, Real.cos_sq']; ring

private lemma cos_sq_eq_one_sub_sin_sq (y : ℝ) : (Real.cos y) ^ 2 = 1 - (Real.sin y) ^ 2 := by
  linarith [Real.sin_sq_add_cos_sq y]

private lemma sq_sqrt_two : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)

private lemma per_d1 {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hp : Periodic f (2 * π)) :
    Periodic (deriv f) (2 * π) := fun y ↦
  (((hf.differentiable (by simp) (y + 2 * π)).hasDerivAt.comp y
    ((hasDerivAt_id y).add_const (2 * π))).congr_deriv (mul_one _)).unique
    ((hf.differentiable (by simp) y).hasDerivAt.congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ hp s))

/-- Unique `2π`-periodic zero-mean solution of `u''(y) = γ + α cos y + β sin y`. -/
theorem solve_periodic_second_order_u {u : ℝ → ℝ} {α β γ : ℝ} (hu : ContDiff ℝ ∞ u)
    (hp : Periodic u (2 * π)) (hm : ∫ y in -π..π, u y = 0)
    (heq : ∀ y, deriv (deriv u) y = γ + α * Real.cos y + β * Real.sin y) :
    γ = 0 ∧ ∀ y, u y = -α * Real.cos y - β * Real.sin y := by
  let w : ℝ → ℝ := fun y ↦ u y - (-α * Real.cos y - β * Real.sin y)
  let w' : ℝ → ℝ := fun y ↦ deriv u y - (α * Real.sin y - β * Real.cos y)
  have hd1 : ∀ y, HasDerivAt w (w' y) y := fun y ↦
    (hu.differentiable (by simp) y).hasDerivAt.fun_sub ((((Real.hasDerivAt_cos y).const_mul
      (-α)).fun_sub ((Real.hasDerivAt_sin y).const_mul β)).congr_deriv (by ring))
  have hd2 : ∀ y, HasDerivAt w' γ y := fun y ↦ by
    have ht : HasDerivAt (fun s ↦ α * Real.sin s - β * Real.cos s)
        (α * Real.cos y + β * Real.sin y) y :=
      (((Real.hasDerivAt_sin y).const_mul α).fun_sub
        ((Real.hasDerivAt_cos y).const_mul β)).congr_deriv (by ring)
    exact (((contDiff_deriv_infty hu).differentiable (by simp) y).hasDerivAt.fun_sub ht).congr_deriv
      (by linarith [heq y])
  have hmean : ∫ y in -π..π, w y = 0 := by
    have htrig : ∫ y in -π..π, (-α * Real.cos y - β * Real.sin y) = 0 := by
      rw [show (fun y ↦ -α * Real.cos y - β * Real.sin y) = fun y ↦ 0 + -β * Real.sin y +
        -α * Real.cos y + 0 * (Real.sin y * Real.cos y) + 0 * (Real.sin y) ^ 2 +
        0 * (Real.cos y) ^ 2 from funext fun _ ↦ by ring, integral_trig_poly_pi]; ring
    exact (intervalIntegral.integral_sub (hu.continuous.intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _)).trans (by rw [hm, htrig, sub_zero])
  obtain ⟨hγ, hw⟩ := periodic_zero_mean_of_second_deriv_const
    (fun y ↦ by simp [w, hp y, Real.cos_periodic y, Real.sin_periodic y]) hmean hd1 hd2
  exact ⟨hγ, fun y ↦ sub_eq_zero.mp (hw y)⟩

/-- Integration of `v'(y) = α cos y + β sin y` anchored at `y = 0`. -/
theorem solve_first_order_v {v : ℝ → ℝ} {α β : ℝ} (hv : ContDiff ℝ ∞ v)
    (heq : ∀ y, deriv v y = α * Real.cos y + β * Real.sin y) :
    ∀ y, v y = α * Real.sin y - β * Real.cos y + (v 0 + β) := fun y ↦ by
  have h0 := eq_const_of_forall_hasDerivAt_zero (fun s ↦ by
    have ht : HasDerivAt (fun u ↦ α * Real.sin u - β * Real.cos u)
        (α * Real.cos s + β * Real.sin s) s :=
      (((Real.hasDerivAt_sin s).const_mul α).fun_sub
        ((Real.hasDerivAt_cos s).const_mul β)).congr_deriv (by ring)
    exact ((hv.differentiable (by simp) s).hasDerivAt.fun_sub ht).congr_deriv
      (by linarith [heq s])) y
  simp only [Real.sin_zero, Real.cos_zero, mul_zero, mul_one, zero_sub] at h0; linarith

/-- Derivative of `s ↦ a cos s`. -/
theorem deriv_const_mul_cos (a : ℝ) :
    deriv (fun s ↦ a * Real.cos s) = fun y ↦ -a * Real.sin y :=
  funext fun y ↦ (((Real.hasDerivAt_cos y).const_mul a).congr_deriv (by ring)).deriv

/-- Derivative of `s ↦ a sin s`. -/
theorem deriv_const_mul_sin (a : ℝ) :
    deriv (fun s ↦ a * Real.sin s) = fun y ↦ a * Real.cos y :=
  funext fun y ↦ ((Real.hasDerivAt_sin y).const_mul a).deriv

/-- Derivative of `s ↦ a sin (2 s)`. -/
theorem deriv_const_mul_sin_two_mul (a : ℝ) :
    deriv (fun s ↦ a * Real.sin (2 * s)) = fun y ↦ 2 * a * Real.cos (2 * y) :=
  funext fun y ↦ ((((Real.hasDerivAt_sin (2 * y)).comp y
    ((hasDerivAt_id y).const_mul 2)).const_mul a).congr_deriv (by ring)).deriv

/-- Derivative of `s ↦ a cos (2 s)`. -/
theorem deriv_const_mul_cos_two_mul (a : ℝ) :
    deriv (fun s ↦ a * Real.cos (2 * s)) = fun y ↦ -2 * a * Real.sin (2 * y) :=
  funext fun y ↦ ((((Real.hasDerivAt_cos (2 * y)).comp y
    ((hasDerivAt_id y).const_mul 2)).const_mul a).congr_deriv (by ring)).deriv

end PeriodicAndSmoothHelpers

section KolmogorovModel

/-- Incompressibility, `2π`-periodicity in `y`, and zero `y`-mean flow on `(u, v, p)`. -/
def SatisfiesNSConstraints (u v p : ℝ → ℝ → ℝ → ℝ) : Prop :=
  (∀ x t, Periodic (fun y ↦ u x y t) (2 * π) ∧ Periodic (fun y ↦ v x y t) (2 * π) ∧
    Periodic (fun y ↦ p x y t) (2 * π)) ∧
  (∀ x y t, partialX u x y t + partialY v x y t = 0) ∧
  ∀ x t, (2 * π)⁻¹ * ∫ y in -π..π, u x y t = 0

@[simp] theorem satisfiesNSConstraints_iff (u v p : ℝ → ℝ → ℝ → ℝ) :
    SatisfiesNSConstraints u v p ↔
      (∀ x t, Periodic (fun y ↦ u x y t) (2 * π) ∧ Periodic (fun y ↦ v x y t) (2 * π) ∧
        Periodic (fun y ↦ p x y t) (2 * π)) ∧
      (∀ x y t, partialX u x y t + partialY v x y t = 0) ∧
      ∀ x t, (2 * π)⁻¹ * ∫ y in -π..π, u x y t = 0 := Iff.rfl

/-- Dynamic planar incompressible Navier--Stokes system with horizontal body force `Fx(y, R(t))`
and slow Reynolds-number drift `dR/dt = ε`. -/
def IsKolmogorovDynamicNS (Fx : ℝ → ℝ → ℝ) (ε : ℝ) (u v p : ℝ → ℝ → ℝ → ℝ)
    (R : ℝ → ℝ) : Prop :=
  SmoothField3 u ∧ SmoothField3 v ∧ SmoothField3 p ∧ SatisfiesNSConstraints u v p ∧
  (∀ t, HasDerivAt R ε t) ∧
  (∀ x y t, partialT u x y t = -partialX p x y t -
    (u x y t * partialX u x y t + v x y t * partialY u x y t) +
    (partialX (partialX u) x y t + partialY (partialY u) x y t) + Fx y (R t)) ∧
  ∀ x y t, partialT v x y t = -partialY p x y t -
    (u x y t * partialX v x y t + v x y t * partialY v x y t) +
    (partialX (partialX v) x y t + partialY (partialY v) x y t)

/-- Perturbed dynamic Kolmogorov Navier--Stokes system around `U* = ((R' + √2) sin y, 0)`. -/
def IsPerturbedKolmogorovNS (ε : ℝ) (u' v' p' : ℝ → ℝ → ℝ → ℝ) (R' : ℝ → ℝ) : Prop :=
  SmoothField3 u' ∧ SmoothField3 v' ∧ SmoothField3 p' ∧ SatisfiesNSConstraints u' v' p' ∧
  (∀ t, HasDerivAt R' ε t) ∧
  (∀ x y t, partialT u' x y t = -(u' x y t * partialX u' x y t + v' x y t * partialY u' x y t) -
    partialX p' x y t + (partialX (partialX u') x y t + partialY (partialY u') x y t) -
    (R' t + √2) * (Real.sin y * partialX u' x y t + Real.cos y * v' x y t) - ε * Real.sin y) ∧
  ∀ x y t, partialT v' x y t = -(u' x y t * partialX v' x y t + v' x y t * partialY v' x y t) -
    partialY p' x y t + (partialX (partialX v') x y t + partialY (partialY v') x y t) -
    (R' t + √2) * (Real.sin y * partialX v' x y t)

@[simp] theorem isPerturbedKolmogorovNS_iff (ε : ℝ) (u' v' p' : ℝ → ℝ → ℝ → ℝ) (R' : ℝ → ℝ) :
    IsPerturbedKolmogorovNS ε u' v' p' R' ↔
      SmoothField3 u' ∧ SmoothField3 v' ∧ SmoothField3 p' ∧ SatisfiesNSConstraints u' v' p' ∧
      (∀ t, HasDerivAt R' ε t) ∧
      (∀ x y t, partialT u' x y t =
        -(u' x y t * partialX u' x y t + v' x y t * partialY u' x y t) -
        partialX p' x y t + (partialX (partialX u') x y t + partialY (partialY u') x y t) -
        (R' t + √2) * (Real.sin y * partialX u' x y t + Real.cos y * v' x y t) -
        ε * Real.sin y) ∧
      ∀ x y t, partialT v' x y t =
        -(u' x y t * partialX v' x y t + v' x y t * partialY v' x y t) -
        partialY p' x y t + (partialX (partialX v') x y t + partialY (partialY v') x y t) -
        (R' t + √2) * (Real.sin y * partialX v' x y t) := Iff.rfl

/-- Counterexample to the printed `R cos y e_x` forcing: for every `R ≠ 0` and constant pressure
`pStar`, the laminar profile `U* = (R sin y, 0)` does not solve the steady momentum equation. -/
theorem kolmogorov_printed_cos_forcing_not_steady {R : ℝ} (hR : R ≠ 0) (pStar : ℝ) :
    ¬ IsKolmogorovDynamicNS (fun y r ↦ r * Real.cos y) 0
      (fun _ y _ ↦ R * Real.sin y) (fun _ _ _ ↦ 0) (fun _ _ _ ↦ pStar) (fun _ ↦ R) := by
  intro h; have hu := h.2.2.2.2.2.1 0 0 0
  have hd2 : partialY (partialY (fun _ y' _ ↦ R * Real.sin y')) 0 0 0 = 0 := by
    rw [partialY_apply, show (fun y' ↦ partialY (fun _ y'' _ ↦ R * Real.sin y'') 0 y' 0) =
      fun y' ↦ R * Real.cos y' from funext fun _ ↦ by simp,
      deriv_const_mul_cos]; simp
  simp only [partialT_apply, partialX_apply, deriv_const, hd2, Real.sin_zero, Real.cos_zero,
    mul_zero, mul_one, add_zero, zero_add, neg_zero] at hu
  exact hR (by linarith)

/-- Under the standard Kolmogorov forcing `R sin y e_x`, `U* = (R sin y, 0)` with constant
pressure `pStar` is an exact divergence-free, zero-`y`-mean steady-state solution. -/
theorem kolmogorov_sin_forcing_steady (R pStar : ℝ) :
    IsKolmogorovDynamicNS (fun y r ↦ r * Real.sin y) 0
      (fun _ y _ ↦ R * Real.sin y) (fun _ _ _ ↦ 0) (fun _ _ _ ↦ pStar) (fun _ ↦ R) := by
  have h2 : ∀ x y t, partialY (partialY (fun _ y'' _ ↦ R * Real.sin y'')) x y t =
      -(R * Real.sin y) := fun x y t ↦ by
    rw [partialY_apply, show (fun y' ↦ partialY (fun _ y'' _ ↦ R * Real.sin y'') x y' t) =
      fun y' ↦ R * Real.cos y' from funext fun _ ↦ by simp,
      deriv_const_mul_cos]; ring
  exact ⟨contDiff_const.mul (Real.contDiff_sin.comp (contDiff_fst.comp contDiff_snd)),
    contDiff_const, contDiff_const,
    ⟨fun _ _ ↦ ⟨fun y ↦ by simp [Real.sin_periodic y], fun _ ↦ rfl, fun _ ↦ rfl⟩,
      fun _ _ _ ↦ by simp,
      fun _ _ ↦ by simp [intervalIntegral.integral_const_mul, integral_sin_pi]⟩,
    fun t ↦ hasDerivAt_const t R, fun x y t ↦ by rw [h2]; simp,
    fun _ _ _ ↦ by simp⟩

/-- Equivalence between dynamic Kolmogorov Navier--Stokes with forcing `R(t) sin y e_x` and the
perturbed system around `U* = ((R'(t) + √2) sin y, 0)` with constant `pStar`. -/
theorem kolmogorov_dynamic_perturbation_iff (ε pStar : ℝ) (u' v' p' : ℝ → ℝ → ℝ → ℝ)
    (R' : ℝ → ℝ) (hR_sm : ContDiff ℝ ∞ R') :
    IsKolmogorovDynamicNS (fun y r ↦ r * Real.sin y) ε
      (fun x y t ↦ u' x y t + (R' t + √2) * Real.sin y) v'
      (fun x y t ↦ p' x y t + pStar) (fun t ↦ R' t + √2) ↔
    IsPerturbedKolmogorovNS ε u' v' p' R' := by
  let u := fun x y t ↦ u' x y t + (R' t + √2) * Real.sin y
  let p := fun x y t ↦ p' x y t + pStar
  have hbase : SmoothField3 (fun _ y t ↦ (R' t + √2) * Real.sin y) :=
    ((hR_sm.comp (contDiff_snd.comp contDiff_snd)).add contDiff_const).mul
      (Real.contDiff_sin.comp (contDiff_fst.comp contDiff_snd))
  have hp_iff : SmoothField3 p ↔ SmoothField3 p' :=
    ⟨fun h ↦ by rw [smoothField3_iff] at h ⊢; simpa [p] using h.sub (contDiff_const (c := pStar)),
     fun h ↦ h.add contDiff_const⟩
  have hu_iff : SmoothField3 u ↔ SmoothField3 u' :=
    ⟨fun h ↦ by rw [smoothField3_iff] at h ⊢; simpa [u] using h.sub hbase, fun h ↦ h.add hbase⟩
  have hR_iff : (∀ t, HasDerivAt (fun s ↦ R' s + √2) ε t) ↔ ∀ t, HasDerivAt R' ε t :=
    ⟨fun h t ↦ by simpa using (h t).sub_const √2, fun h t ↦ (h t).add_const √2⟩
  dsimp only [IsKolmogorovDynamicNS, IsPerturbedKolmogorovNS]; rw [hu_iff, hp_iff, hR_iff]
  refine and_congr_right fun hu' ↦ and_congr_right fun _ ↦ and_congr_right fun hp' ↦ ?_
  have hux : ∀ x y t, partialX u x y t = partialX u' x y t := fun x y t ↦
    ((hasDerivAt_partialX hu' x y t).add_const _).deriv
  have huxx : ∀ x y t, partialX (partialX u) x y t = partialX (partialX u') x y t :=
    fun x y t ↦ deriv_eq_of_hasDerivAt (fun x' ↦ hux x' y t)
      (hasDerivAt_partialX (smoothField3_partialX hu') x y t)
  have huy : ∀ x y t, partialY u x y t = partialY u' x y t + (R' t + √2) * Real.cos y :=
    fun x y t ↦ ((hasDerivAt_partialY hu' x y t).add
      ((Real.hasDerivAt_sin y).const_mul (R' t + √2))).deriv
  have huyy : ∀ x y t, partialY (partialY u) x y t =
      partialY (partialY u') x y t - (R' t + √2) * Real.sin y := fun x y t ↦
    deriv_eq_of_hasDerivAt (fun y' ↦ huy x y' t)
      (((hasDerivAt_partialY (smoothField3_partialY hu') x y t).add
        ((Real.hasDerivAt_cos y).const_mul (R' t + √2))).congr_deriv (by ring))
  have hpx : ∀ x y t, partialX p x y t = partialX p' x y t := fun x y t ↦
    ((hasDerivAt_partialX hp' x y t).add_const pStar).deriv
  have hpy : ∀ x y t, partialY p x y t = partialY p' x y t := fun x y t ↦
    ((hasDerivAt_partialY hp' x y t).add_const pStar).deriv
  have hint : ∀ x t, (∫ y in -π..π, u x y t) = ∫ y in -π..π, u' x y t := fun x t ↦ by
    rw [show (fun y ↦ u x y t) = fun y ↦ u' x y t + (R' t + √2) * Real.sin y from rfl,
      intervalIntegral.integral_add ((contDiff_y_slice hu' x t).continuous.intervalIntegrable _ _)
        ((Real.continuous_sin.const_mul _).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, integral_sin_pi, mul_zero, add_zero]
  have hcon : SatisfiesNSConstraints u v' p ↔ SatisfiesNSConstraints u' v' p' := by
    simp only [satisfiesNSConstraints_iff, hux, hint]
    refine ⟨fun ⟨hper, hd, hm⟩ ↦ ⟨fun x t ↦ ⟨fun y ↦ ?_, (hper x t).2.1, fun y ↦ ?_⟩, hd, hm⟩,
      fun ⟨hper, hd, hm⟩ ↦ ⟨fun x t ↦ ⟨fun y ↦ by simp [u, (hper x t).1 y, Real.sin_periodic y],
        (hper x t).2.1, fun y ↦ by simp [p, (hper x t).2.2 y]⟩, hd, hm⟩⟩
    · have h1 := (hper x t).1 y; dsimp only [u] at h1; rw [Real.sin_periodic y] at h1; linarith
    · have h3 := (hper x t).2.2 y; dsimp only [p] at h3; linarith
  rw [hcon]; refine and_congr_right fun _ ↦ and_congr_right fun hRd ↦ ?_
  have hut : ∀ x y t, partialT u x y t = partialT u' x y t + ε * Real.sin y := fun x y t ↦
    ((hasDerivAt_partialT hu' x y t).add (((hRd t).add_const √2).mul_const (Real.sin y))).deriv
  exact ⟨fun ⟨e1, e2⟩ ↦ ⟨fun x y t ↦ by
      have h1 := e1 x y t; rw [hut, hux, huxx, huy, huyy, hpx] at h1; linarith,
    fun x y t ↦ by have h2 := e2 x y t; rw [hpy] at h2; linarith⟩,
    fun ⟨e1, e2⟩ ↦ ⟨fun x y t ↦ by
      have h1 := e1 x y t; rw [hut, hux, huxx, huy, huyy, hpx]; linarith,
    fun x y t ↦ by have h2 := e2 x y t; rw [hpy]; linarith⟩⟩

end KolmogorovModel

section OrrSommerfeldAndBifurcation

/-- Quartic leading eigenvalue curve `λ(ξ, R')` of the linearized Kolmogorov flow around
`U* = ((R' + √2) sin y, 0)`. -/
noncomputable def kolmogorovLeadingEig (ξ R' : ℝ) : ℂ :=
  ((-(1 - (R' + √2) ^ 2 / 2) * ξ ^ 2 -
    (R' + √2) ^ 2 * (1 + (R' + √2) ^ 2 / 4) * ξ ^ 4 : ℝ) : ℂ)

@[simp] theorem kolmogorovLeadingEig_re (ξ R' : ℝ) :
    (kolmogorovLeadingEig ξ R').re =
      -(1 - (R' + √2) ^ 2 / 2) * ξ ^ 2 - (R' + √2) ^ 2 * (1 + (R' + √2) ^ 2 / 4) * ξ ^ 4 :=
  Complex.ofReal_re _

@[simp] theorem kolmogorovLeadingEig_im (ξ R' : ℝ) : (kolmogorovLeadingEig ξ R').im = 0 :=
  Complex.ofReal_im _

/-- Order-`0..4` asymptotic eigenmode hierarchy in `k = i ξ` for the linearized Kolmogorov
operator around `U* = ((R' + √2) sin y, 0)` on smooth `2π`-periodic zero-`y`-mean profiles. -/
structure IsKolmogorovEigExpansion (R' : ℝ) (lam : ℕ → ℝ) (u v p : ℕ → ℝ → ℝ) : Prop where
  u_smooth : ∀ m ≤ 3, ContDiff ℝ ∞ (u m)
  v_smooth : ∀ m ≤ 4, ContDiff ℝ ∞ (v m)
  p_smooth : ∀ m ≤ 4, ContDiff ℝ ∞ (p m)
  periodic_u : ∀ m ≤ 3, Periodic (u m) (2 * π)
  periodic_v : ∀ m ≤ 4, Periodic (v m) (2 * π)
  periodic_p : ∀ m ≤ 4, Periodic (p m) (2 * π)
  u_mean_zero : ∀ m ≤ 3, ∫ y in -π..π, u m y = 0
  incomp_zero : ∀ y, deriv (v 0) y = 0
  incomp_succ : ∀ m ≤ 3, ∀ y, u m y + deriv (v (m + 1)) y = 0
  u_mom : ∀ m ≤ 3, ∀ y,
    (∑ j ∈ Finset.range (m + 1), lam j * u (m - j) y) =
      (if 1 ≤ m then -p (m - 1) y else 0) + deriv (deriv (u m)) y +
        (if 2 ≤ m then u (m - 2) y else 0) -
        (R' + √2) * ((if 1 ≤ m then Real.sin y * u (m - 1) y else 0) + Real.cos y * v m y)
  v_mom : ∀ m ≤ 4, ∀ y,
    (∑ j ∈ Finset.range (m + 1), lam j * v (m - j) y) =
      -deriv (p m) y + deriv (deriv (v m)) y + (if 2 ≤ m then v (m - 2) y else 0) -
        (R' + √2) * (if 1 ≤ m then Real.sin y * v (m - 1) y else 0)

/-- Uniqueness of the Orr--Sommerfeld eigenvalue coefficients up to order `k^4 = ξ^4`: for any
formal eigenmode expansion with `v₀(0) ≠ 0`, `λ₀ = λ₁ = λ₃ = 0`,
`λ₂ = 1 - (R' + √2)^2 / 2`, and `λ₄ = -(R' + √2)^2 (1 + (R' + √2)^2 / 4)`. -/
theorem kolmogorov_eigExpansion_unique {R' : ℝ} {lam : ℕ → ℝ} {u v p : ℕ → ℝ → ℝ}
    (h : IsKolmogorovEigExpansion R' lam u v p) (hv0 : v 0 0 ≠ 0) :
    lam 0 = 0 ∧ lam 1 = 0 ∧ lam 2 = 1 - (R' + √2) ^ 2 / 2 ∧ lam 3 = 0 ∧
      lam 4 = -(R' + √2) ^ 2 * (1 + (R' + √2) ^ 2 / 4) ∧
      ∀ ξ : ℝ, (∑ m ∈ Finset.range 5, (lam m : ℂ) * (Complex.I * ξ) ^ m) =
        kolmogorovLeadingEig ξ R' := by
  set R := R' + √2; set c := v 0 0; set c₁ := v 1 0; set c₂ := v 2 0; set c₃ := v 3 0
  have hv0_eq : ∀ y, v 0 y = c := fun y ↦ eq_const_of_forall_hasDerivAt_zero (fun s ↦ by
    simpa [h.incomp_zero s] using
      ((h.v_smooth 0 (by omega)).differentiable (by simp) s).hasDerivAt) y
  have hpv_int : ∀ m ≤ 4, ∫ y in -π..π, (deriv (p m) y - deriv (deriv (v m)) y) = 0 :=
    fun m hm ↦ by
      rw [intervalIntegral.integral_sub
        ((contDiff_deriv_infty (h.p_smooth m hm)).continuous.intervalIntegrable _ _)
        ((contDiff_deriv_infty
          (contDiff_deriv_infty (h.v_smooth m hm))).continuous.intervalIntegrable _ _),
        integral_deriv_eq_zero_of_periodic (h.periodic_p m hm)
          (fun y ↦ ((h.p_smooth m hm).differentiable (by simp) y).hasDerivAt)
          (contDiff_deriv_infty (h.p_smooth m hm)).continuous,
        integral_deriv_eq_zero_of_periodic (per_d1 (h.v_smooth m hm) (h.periodic_v m hm))
          (fun y ↦ ((contDiff_deriv_infty (h.v_smooth m hm)).differentiable (by simp) y).hasDerivAt)
          (contDiff_deriv_infty (contDiff_deriv_infty (h.v_smooth m hm))).continuous, sub_zero]
  have hlam0 : lam 0 = 0 := by
    have h0 := trig_poly_zero_of_integral_zero (c₀ := -(lam 0 * c)) (c₁ := 0) (c₂ := 0) (c₃ := 0)
      (c₄ := 0) (c₅ := 0) (hpv_int 0 (by omega)) fun y ↦ by
        have hv := h.v_mom 0 (by omega) y
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_self, hv0_eq y,
          Nat.reduceLeDiff, ↓reduceIte] at hv; linarith
    exact (mul_eq_zero.mp (by linarith : lam 0 * c = 0)).resolve_right hv0
  have hp0_eq : ∀ y, p 0 y = p 0 0 := fun y ↦ eq_const_of_forall_hasDerivAt_zero (fun s ↦ by
    have hv := h.v_mom 0 (by omega) s
    have h0'' : deriv (deriv (v 0)) s = 0 := by
      simp [show deriv (v 0) = fun _ ↦ 0 from funext h.incomp_zero]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_self, hlam0,
      zero_mul, h0'', Nat.reduceLeDiff, ↓reduceIte] at hv
    exact (((h.p_smooth 0 (by omega)).differentiable (by simp) s).hasDerivAt).congr_deriv
      (by linarith)) y
  have hu0_eq : ∀ y, u 0 y = -(R * c) * Real.cos y := fun y ↦ by
    have ⟨_, hs⟩ := solve_periodic_second_order_u (α := R * c) (β := 0) (γ := 0)
      (h.u_smooth 0 (by omega)) (h.periodic_u 0 (by omega)) (h.u_mean_zero 0 (by omega)) fun s ↦ by
        have hu := h.u_mom 0 (by omega) s
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_self, hlam0,
          zero_mul, hv0_eq s, Nat.reduceLeDiff, ↓reduceIte] at hu; dsimp only [R] at hu ⊢; linarith
    linarith [hs y]
  have hv1_eq : ∀ y, v 1 y = R * c * Real.sin y + c₁ := fun y ↦ by
    linarith [solve_first_order_v (α := R * c) (β := 0) (h.v_smooth 1 (by omega))
      (fun s ↦ by linarith [h.incomp_succ 0 (by omega) s, hu0_eq s]) y]
  have hv1'' : ∀ y, deriv (deriv (v 1)) y = -(R * c) * Real.sin y := fun y ↦ by
    rw [show deriv (v 1) = fun s ↦ R * c * Real.cos s from
      funext fun s ↦ by linarith [h.incomp_succ 0 (by omega) s, hu0_eq s], deriv_const_mul_cos]
  have hlam1 : lam 1 = 0 := by
    have h1 := trig_poly_zero_of_integral_zero (c₀ := -(lam 1 * c)) (c₁ := -(R * c)) (c₂ := 0)
      (c₃ := 0) (c₄ := 0) (c₅ := 0) (hpv_int 1 (by omega)) fun y ↦ by
        have hv := h.v_mom 1 (by omega) y
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hlam0, zero_mul,
          Nat.sub_self, hv0_eq y, Nat.reduceLeDiff, ↓reduceIte] at hv; dsimp only [R] at hv ⊢
        linarith
    exact (mul_eq_zero.mp (by linarith : lam 1 * c = 0)).resolve_right hv0
  have hp1_eq : ∀ y, p 1 y = 2 * R * c * Real.cos y + (p 1 0 - 2 * R * c) := fun y ↦ by
    linarith [solve_first_order_v (α := 0) (β := -2 * R * c) (h.p_smooth 1 (by omega)) (fun s ↦ by
      have hv := h.v_mom 1 (by omega) s
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hlam0, hlam1, zero_mul,
        Nat.sub_self, hv0_eq s, hv1'' s, Nat.reduceLeDiff, ↓reduceIte] at hv
      dsimp only [R] at hv ⊢; linarith) y]
  have hu1_eq : ∀ y, u 1 y = -(R * c₁) * Real.cos y := fun y ↦ by
    have ⟨_, hs⟩ := solve_periodic_second_order_u (α := R * c₁) (β := 0) (γ := p 0 0)
      (h.u_smooth 1 (by omega)) (h.periodic_u 1 (by omega)) (h.u_mean_zero 1 (by omega)) fun s ↦ by
        have hu := h.u_mom 1 (by omega) s
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hlam0, hlam1, zero_mul,
          Nat.sub_self, hp0_eq s, hu0_eq s, hv1_eq s, Nat.reduceLeDiff, ↓reduceIte] at hu
        dsimp only [R] at hu ⊢; linarith
    linarith [hs y]
  have hv2_eq : ∀ y, v 2 y = R * c₁ * Real.sin y + c₂ := fun y ↦ by
    linarith [solve_first_order_v (α := R * c₁) (β := 0) (h.v_smooth 2 (by omega))
      (fun s ↦ by linarith [h.incomp_succ 1 (by omega) s, hu1_eq s]) y]
  have hlam2 : lam 2 = 1 - R ^ 2 / 2 := by
    have h2 := trig_poly_zero_of_integral_zero (c₀ := c - lam 2 * c) (c₁ := -(R * c₁)) (c₂ := 0)
      (c₃ := 0) (c₄ := -(R ^ 2 * c)) (c₅ := 0) (hpv_int 2 (by omega)) fun y ↦ by
        have hv := h.v_mom 2 (by omega) y
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hlam0, hlam1, zero_mul,
          Nat.sub_self, hv0_eq y, hv1_eq y, Nat.reduceLeDiff, ↓reduceIte] at hv
        dsimp only [R] at hv ⊢; linarith
    linarith [(mul_eq_zero.mp (by linarith : c * (1 - R ^ 2 / 2 - lam 2) = 0)).resolve_left hv0]
  have hu2_eq : ∀ y, u 2 y = -(R * c * (2 + R ^ 2 / 2) + R * c₂) * Real.cos y := fun y ↦ by
    have ⟨_, hs⟩ := solve_periodic_second_order_u (α := R * c * (2 + R ^ 2 / 2) + R * c₂) (β := 0)
      (γ := p 1 0 - 2 * R * c) (h.u_smooth 2 (by omega)) (h.periodic_u 2 (by omega))
      (h.u_mean_zero 2 (by omega)) fun s ↦ by
        have hu := h.u_mom 2 (by omega) s
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hlam0, hlam1, hlam2,
          zero_mul, Nat.sub_self, hp1_eq s, hu0_eq s, hu1_eq s, hv2_eq s, Nat.reduceLeDiff,
          ↓reduceIte] at hu; dsimp only [R] at hu ⊢; linarith
    linarith [hs y]
  have hv3_eq : ∀ y, v 3 y = (R * c * (2 + R ^ 2 / 2) + R * c₂) * Real.sin y + c₃ := fun y ↦ by
    linarith [solve_first_order_v (α := R * c * (2 + R ^ 2 / 2) + R * c₂) (β := 0)
      (h.v_smooth 3 (by omega)) (fun s ↦ by linarith [h.incomp_succ 2 (by omega) s, hu2_eq s]) y]
  have hlam3 : lam 3 = 0 := by
    have h3 := trig_poly_zero_of_integral_zero (c₀ := c₁ - lam 2 * c₁ - lam 3 * c)
      (c₁ := (1 - lam 2) * R * c - R * c₂) (c₂ := 0) (c₃ := 0) (c₄ := -(R ^ 2 * c₁)) (c₅ := 0)
      (hpv_int 3 (by omega)) fun y ↦ by
        have hv := h.v_mom 3 (by omega) y
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hlam0, hlam1, zero_mul,
          Nat.sub_self, show 3 - 2 = 1 by omega, hv0_eq y, hv1_eq y, hv2_eq y, Nat.reduceLeDiff,
          ↓reduceIte] at hv; dsimp only [R] at hv ⊢; linarith
    rw [hlam2] at h3; exact (mul_eq_zero.mp (by linarith : lam 3 * c = 0)).resolve_right hv0
  have hlam4 : lam 4 = -R ^ 2 * (1 + R ^ 2 / 4) := by
    have h4 := trig_poly_zero_of_integral_zero (c₀ := c₂ - lam 2 * c₂ - lam 4 * c)
      (c₁ := (1 - lam 2) * R * c₁ - R * c₃) (c₂ := 0) (c₃ := 0)
      (c₄ := -(R ^ 2 * c * (2 + R ^ 2 / 2) + R ^ 2 * c₂)) (c₅ := 0) (hpv_int 4 (by omega))
      fun y ↦ by
        have hv := h.v_mom 4 (by omega) y
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hlam0, hlam1, hlam3,
          zero_mul, Nat.sub_self, show 4 - 2 = 2 by omega, show 4 - 1 = 3 by omega, hv0_eq y,
          hv2_eq y, hv3_eq y, Nat.reduceLeDiff, ↓reduceIte] at hv; dsimp only [R] at hv ⊢; linarith
    rw [hlam2] at h4
    have hprod : c * (-R ^ 2 * (1 + R ^ 2 / 4) - lam 4) = 0 := by linarith
    linarith [(mul_eq_zero.mp hprod).resolve_left hv0]
  refine ⟨hlam0, hlam1, hlam2, hlam3, hlam4, fun ξ ↦ ?_⟩
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, hlam0, hlam1, hlam2, hlam3, hlam4,
    kolmogorovLeadingEig, Complex.ofReal_zero, zero_mul, add_zero, zero_add]
  have hi2 : (Complex.I * (ξ : ℂ)) ^ 2 = -(ξ : ℂ) ^ 2 := by rw [mul_pow, Complex.I_sq]; ring
  have hi4 : (Complex.I * (ξ : ℂ)) ^ 4 = (ξ : ℂ) ^ 4 := by
    rw [show 4 = 2 * 2 by omega, pow_mul, hi2]; ring
  rw [hi2, hi4]; dsimp only [R]; push_cast; ring

/-- Existence of a smooth `2π`-periodic zero-`y`-mean formal eigenmode expansion normalized by
`v₀ ≡ 1` around `U* = ((R' + √2) sin y, 0)` for every `R' : ℝ`. -/
theorem exists_kolmogorov_eigExpansion (R' : ℝ) :
    ∃ (lam : ℕ → ℝ) (u v p : ℕ → ℝ → ℝ),
      v 0 0 = 1 ∧ IsKolmogorovEigExpansion R' lam u v p := by
  let R := R' + √2
  let lam : ℕ → ℝ := fun m ↦ if m = 2 then 1 - R ^ 2 / 2
    else if m = 4 then -R ^ 2 * (1 + R ^ 2 / 4) else 0
  let u : ℕ → ℝ → ℝ := fun m y ↦ if m = 0 then -R * Real.cos y
    else if m = 2 then -R * (2 + R ^ 2 / 2) * Real.cos y
    else if m = 3 then -(R ^ 2 / 16) * Real.sin (2 * y) else 0
  let v : ℕ → ℝ → ℝ := fun m y ↦ if m = 0 then 1 else if m = 1 then R * Real.sin y
    else if m = 3 then R * (2 + R ^ 2 / 2) * Real.sin y
    else if m = 4 then -(R ^ 2 / 32) * Real.cos (2 * y) else 0
  let p : ℕ → ℝ → ℝ := fun m y ↦ if m = 1 then 2 * R * Real.cos y
    else if m = 2 then R ^ 2 / 4 * Real.sin (2 * y) else if m = 3 then 2 * R * Real.cos y
    else if m = 4 then R ^ 2 / 2 * (9 / 8 + R ^ 2 / 4) * Real.sin (2 * y) else 0
  have hint_s2 : ∫ y in -π..π, Real.sin (2 * y) = 0 := by
    simpa [Real.sin_two_mul, mul_assoc] using integral_trig_poly_pi 0 0 0 2 0 0
  refine ⟨lam, u, v, p, by simp [v],
    { u_smooth := fun m hm ↦ by
        interval_cases m <;> simp only [u, ↓reduceIte, Nat.reduceEqDiff] <;> fun_prop
      v_smooth := fun m hm ↦ by
        interval_cases m <;> simp only [v, ↓reduceIte, Nat.reduceEqDiff] <;> fun_prop
      p_smooth := fun m hm ↦ by
        interval_cases m <;> simp only [p, ↓reduceIte, Nat.reduceEqDiff] <;> fun_prop
      periodic_u := fun m hm y ↦ by
        interval_cases m <;> simp [u, Real.cos_periodic y, periodic_sin_two_mul y]
      periodic_v := fun m hm y ↦ by
        interval_cases m <;> simp [v, Real.sin_periodic y, periodic_cos_two_mul y]
      periodic_p := fun m hm y ↦ by
        interval_cases m <;> simp [p, Real.cos_periodic y, periodic_sin_two_mul y]
      u_mean_zero := fun m hm ↦ by
        interval_cases m <;>
          simp [u, intervalIntegral.integral_const_mul, integral_cos_pi, hint_s2]
      incomp_zero := fun y ↦ by simp [v]
      incomp_succ := fun m hm y ↦ by
        interval_cases m <;>
          simp only [u, v, ↓reduceIte, Nat.reduceEqDiff, deriv_const_mul_sin,
            deriv_const_mul_cos_two_mul, deriv_const] <;> ring
      u_mom := fun m hm y ↦ by
        interval_cases m <;>
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.sub_self, Nat.sub_zero,
            show 2 - 1 = 1 by omega, show 3 - 1 = 2 by omega, Nat.reduceLeDiff, lam, u, v, p,
            ↓reduceIte, Nat.reduceEqDiff, deriv_const_mul_cos, deriv_const_mul_sin,
            deriv_const_mul_sin_two_mul, deriv_const_mul_cos_two_mul, deriv_const'] <;>
          try rw [Real.sin_two_mul]
        all_goals dsimp only [R]; ring
      v_mom := fun m hm y ↦ by
        interval_cases m <;>
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.sub_self, Nat.sub_zero,
            show 2 - 1 = 1 by omega, show 3 - 1 = 2 by omega, show 4 - 1 = 3 by omega,
            Nat.reduceLeDiff, lam, v, p, ↓reduceIte, Nat.reduceEqDiff, deriv_const_mul_cos,
            deriv_const_mul_sin, deriv_const_mul_sin_two_mul, deriv_const_mul_cos_two_mul,
            deriv_const'] <;>
          try rw [cos_two_mul_eq]
        all_goals try dsimp only [R]
        all_goals ring }⟩

/-- Positive neutral wave-number curve `ξ_+(δ)` of `kolmogorovLeadingEig` for `μ = δ^2 ≥ 0`. -/
noncomputable def kolmogorovNeutralPlus (δ : ℝ) : ℝ :=
  Real.sqrt ((2 * √2 + δ ^ 2) / ((√2 + δ ^ 2) ^ 2 * (2 + (√2 + δ ^ 2) ^ 2 / 2))) * δ

/-- Negative neutral wave-number curve `ξ_-(δ) = -ξ_+(δ)` of `kolmogorovLeadingEig`. -/
noncomputable def kolmogorovNeutralMinus (δ : ℝ) : ℝ := -kolmogorovNeutralPlus δ

@[simp] theorem kolmogorovNeutralPlus_zero : kolmogorovNeutralPlus 0 = 0 := by
  simp [kolmogorovNeutralPlus]
@[simp] theorem kolmogorovNeutralMinus_zero : kolmogorovNeutralMinus 0 = 0 := by
  simp [kolmogorovNeutralMinus]

/-- The quartic Kolmogorov leading eigenvalue curve undergoes a conserved static long-wave
bifurcation at `R' = 0` (`ξc = 0`, `ωc = 0`) on `(-2, 2)`. -/
theorem isConservedStaticLongWaveBifurcation_kolmogorovLeadingEig :
    IsConservedStaticLongWaveBifurcation kolmogorovLeadingEig (Ioo (-2) 2) := by
  rw [isConservedStaticLongWaveBifurcation_iff, hasConservedSpectralBifurcationAtZero_iff]
  have hsqrt2_pos : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt2_gt1 : (1 : ℝ) < √2 := by nlinarith [sq_sqrt_two]
  have hcont : Continuous kolmogorovNeutralPlus :=
    (Real.continuous_sqrt.comp (Continuous.div (continuous_const.add (continuous_id.pow 2))
      (((continuous_const.add (continuous_id.pow 2)).pow 2).mul
        (continuous_const.add (((continuous_const.add (continuous_id.pow 2)).pow 2).div_const 2)))
      fun δ ↦ (mul_pos (sq_pos_of_pos (add_pos_of_pos_of_nonneg hsqrt2_pos (sq_nonneg δ)))
        (by dsimp; positivity)).ne')).mul continuous_id
  refine ⟨⟨by rw [interior_Ioo]; exact ⟨by norm_num, by norm_num⟩, fun _ _ ↦ by simp, ?_,
    ⟨by simp, by simp, ?_⟩, 2, by norm_num, Subset.rfl, kolmogorovNeutralMinus,
    kolmogorovNeutralPlus, hcont.neg.continuousOn, hcont.continuousOn, by simp, ?_⟩,
    by rw [isBifurcationKind_longWave]; exact ⟨rfl, by simp⟩⟩
  · intro μ hμ hμ_neg ξ hξ; rw [kolmogorovLeadingEig_re]
    have hc : 0 < 1 - (μ + √2) ^ 2 / 2 := by
      nlinarith [mul_neg_of_neg_of_pos hμ_neg (by linarith [hμ.1, hsqrt2_gt1] : 0 < μ + 2 * √2),
        sq_sqrt_two]
    have h4 : 0 ≤ (μ + √2) ^ 2 * (1 + (μ + √2) ^ 2 / 4) * ξ ^ 4 := by positivity
    nlinarith [sq_pos_of_ne_zero hξ]
  · intro ξ hξ; rw [kolmogorovLeadingEig_re, zero_add, sq_sqrt_two]
    linarith [show 0 < ξ ^ 4 by have : ξ ≠ 0 := fun h0 ↦ hξ (by simp [h0]); positivity]
  · intro μ hμ_pos _
    set δ := Real.sqrt μ; have hδ_pos : 0 < δ := Real.sqrt_pos.mpr hμ_pos
    have hδ2 : δ ^ 2 = μ := Real.sq_sqrt hμ_pos.le
    set D := (√2 + δ ^ 2) ^ 2 * (2 + (√2 + δ ^ 2) ^ 2 / 2)
    have hD_pos : 0 < D :=
      mul_pos (sq_pos_of_pos (add_pos_of_pos_of_nonneg hsqrt2_pos (sq_nonneg δ))) (by positivity)
    have hplus_pos : 0 < kolmogorovNeutralPlus δ :=
      mul_pos (Real.sqrt_pos.mpr (div_pos (by linarith [sq_nonneg δ]) hD_pos)) hδ_pos
    have hplus_sq : (kolmogorovNeutralPlus δ) ^ 2 = (2 * √2 + δ ^ 2) * μ / D := by
      rw [kolmogorovNeutralPlus, mul_pow,
        Real.sq_sqrt (div_nonneg (by linarith [sq_nonneg δ]) hD_pos.le), hδ2]
      dsimp only [D]; ring
    have hfac : ∀ ξ, (kolmogorovLeadingEig ξ μ).re =
        (D / 2) * ξ ^ 2 * ((kolmogorovNeutralPlus δ) ^ 2 - ξ ^ 2) := fun ξ ↦ by
      rw [kolmogorovLeadingEig_re, hplus_sq]; have hD_ne : D ≠ 0 := hD_pos.ne'
      dsimp only [D] at hD_ne ⊢; rw [hδ2]; field_simp [hD_ne]; nlinarith [sq_sqrt_two]
    refine ⟨by rw [kolmogorovNeutralMinus]; linarith, ?_,
      by rw [kolmogorovNeutralMinus, hfac _, neg_sq, sub_self, mul_zero],
      by rw [hfac _, sub_self, mul_zero], ?_⟩
    · intro ξ hξ
      have hb : 0 < |ξ| ∧ |ξ| < kolmogorovNeutralPlus δ :=
        hξ.elim (fun h1 ↦ False.elim (by linarith [abs_nonneg ξ, h1.2])) id
      rw [hfac ξ]
      exact mul_pos (mul_pos (by positivity) (by simpa [sq_abs] using sq_pos_of_pos hb.1))
        (by rw [← sq_abs ξ]; nlinarith [abs_nonneg ξ])
    · intro ξ hnot
      have hgt : kolmogorovNeutralPlus δ < |ξ| := by
        by_contra hle; push Not at hle
        exact hnot ⟨by rw [kolmogorovNeutralMinus]; linarith [abs_nonneg ξ], hle⟩
      rw [hfac ξ]
      exact mul_neg_of_pos_of_neg
        (mul_pos (by positivity) (by simpa [sq_abs] using sq_pos_of_pos (hplus_pos.trans hgt)))
        (by rw [← sq_abs ξ]; nlinarith [hplus_pos])

/-- Conserved dynamic long-wave bifurcation of the perturbed Kolmogorov Navier--Stokes system at
`R' = 0` (`ξc = 0`, `ωc = 0`) on parameter neighborhood `I`: at `ε = 0` the Reynolds-number drift
freezes (`R'(t) = R'(0)`) with trivial steady state `(u', v', p') = 0`, and every normalized
(`v₀(0) ≠ 0`) smooth `2π`-periodic zero-`y`-mean Orr--Sommerfeld eigenmode expansion on `I` exists
and uniquely determines up to `O(ξ^4)` a leading eigenvalue curve undergoing a conserved static
long-wave bifurcation on `I`. -/
def IsConservedDynamicLongWaveBifurcation (I : Set ℝ) : Prop :=
  (∀ (u' v' p' : ℝ → ℝ → ℝ → ℝ) (R' : ℝ → ℝ),
      IsPerturbedKolmogorovNS 0 u' v' p' R' → ∀ t, R' t = R' 0) ∧
    (∀ r₀ ∈ I, IsPerturbedKolmogorovNS 0 (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0)
      (fun _ ↦ r₀)) ∧
    ∃ lam1 : ℝ → ℝ → ℂ,
      (∀ R' ∈ I, ∃ (lam : ℕ → ℝ) (u v p : ℕ → ℝ → ℝ),
        v 0 0 ≠ 0 ∧ IsKolmogorovEigExpansion R' lam u v p) ∧
      (∀ R' ∈ I, ∀ (lam : ℕ → ℝ) (u v p : ℕ → ℝ → ℝ),
        IsKolmogorovEigExpansion R' lam u v p → v 0 0 ≠ 0 →
        ∀ ξ : ℝ, (∑ m ∈ Finset.range 5, (lam m : ℂ) * (Complex.I * ξ) ^ m) = lam1 ξ R') ∧
      IsConservedStaticLongWaveBifurcation lam1 I

@[simp] theorem isConservedDynamicLongWaveBifurcation_iff (I : Set ℝ) :
    IsConservedDynamicLongWaveBifurcation I ↔
      (∀ (u' v' p' : ℝ → ℝ → ℝ → ℝ) (R' : ℝ → ℝ),
          IsPerturbedKolmogorovNS 0 u' v' p' R' → ∀ t, R' t = R' 0) ∧
        (∀ r₀ ∈ I, IsPerturbedKolmogorovNS 0 (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0)
          (fun _ ↦ r₀)) ∧
        ∃ lam1 : ℝ → ℝ → ℂ,
          (∀ R' ∈ I, ∃ (lam : ℕ → ℝ) (u v p : ℕ → ℝ → ℝ),
            v 0 0 ≠ 0 ∧ IsKolmogorovEigExpansion R' lam u v p) ∧
          (∀ R' ∈ I, ∀ (lam : ℕ → ℝ) (u v p : ℕ → ℝ → ℝ),
            IsKolmogorovEigExpansion R' lam u v p → v 0 0 ≠ 0 →
            ∀ ξ : ℝ, (∑ m ∈ Finset.range 5, (lam m : ℂ) * (Complex.I * ξ) ^ m) = lam1 ξ R') ∧
          IsConservedStaticLongWaveBifurcation lam1 I := Iff.rfl

/-- The perturbed dynamic Kolmogorov Navier--Stokes system undergoes a conserved dynamic long-wave
bifurcation at `R' = 0` (`ξc = 0`, `ωc = 0`) on `(-2, 2)`. -/
theorem isConservedDynamicLongWaveBifurcation_kolmogorov :
    IsConservedDynamicLongWaveBifurcation (Ioo (-2) 2) := by
  refine ⟨fun _ _ _ _ h t ↦ eq_const_of_forall_hasDerivAt_zero h.2.2.2.2.1 t, fun r₀ _ ↦ ?_,
    kolmogorovLeadingEig, fun R' _ ↦ ?_, fun _ _ _ _ _ _ h hv0 ↦
      (kolmogorov_eigExpansion_unique h hv0).2.2.2.2.2,
    isConservedStaticLongWaveBifurcation_kolmogorovLeadingEig⟩
  · exact (kolmogorov_dynamic_perturbation_iff 0 0 (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0)
      (fun _ _ _ ↦ 0) (fun _ ↦ r₀) contDiff_const).mp
      (by simpa using kolmogorov_sin_forcing_steady (r₀ + √2) 0)
  · obtain ⟨lam, u, v, p, hv1, hexp⟩ := exists_kolmogorov_eigExpansion R'
    exact ⟨lam, u, v, p, by rw [hv1]; exact one_ne_zero, hexp⟩

/-- Right-hand slope of `kolmogorovNeutralPlus` at `δ = 0`: `kolmogorovNeutralPlus δ / δ`
converges to `√(√2 / 3)` as `δ → 0⁺`, whereas `√(√2 / 3) ≠ √(2 / 3)`. -/
theorem kolmogorovNeutralPlus_slope_ne_printed :
    Tendsto (fun δ ↦ kolmogorovNeutralPlus δ / δ) (𝓝[>] 0) (𝓝 (Real.sqrt (√2 / 3))) ∧
      Real.sqrt (√2 / 3) ≠ Real.sqrt (2 / 3) := by
  have hsqrt2_pos : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  let g : ℝ → ℝ := fun δ ↦
    Real.sqrt ((2 * √2 + δ ^ 2) / ((√2 + δ ^ 2) ^ 2 * (2 + (√2 + δ ^ 2) ^ 2 / 2)))
  have hg_cont : Continuous g :=
    Real.continuous_sqrt.comp (Continuous.div (continuous_const.add (continuous_id.pow 2))
      (((continuous_const.add (continuous_id.pow 2)).pow 2).mul
        (continuous_const.add (((continuous_const.add (continuous_id.pow 2)).pow 2).div_const 2)))
      fun δ ↦ (mul_pos (sq_pos_of_pos (add_pos_of_pos_of_nonneg hsqrt2_pos (sq_nonneg δ)))
        (by positivity)).ne')
  have hg0 : g 0 = Real.sqrt (√2 / 3) := by
    dsimp only [g]; congr 1
    rw [zero_pow (by norm_num), add_zero, add_zero, sq_sqrt_two]; ring
  refine ⟨?_, fun heq ↦ ?_⟩
  · have ht : Tendsto g (𝓝[>] 0) (𝓝 (Real.sqrt (√2 / 3))) :=
      hg0 ▸ hg_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact ht.congr' (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun δ (hδ : 0 < δ) ↦ by
      dsimp only [kolmogorovNeutralPlus, g]; exact (mul_div_cancel_right₀ _ hδ.ne').symm))
  · have hsq := congrArg (· ^ 2) heq
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by norm_num)] at hsq
    have h2 : (√2 : ℝ) = 2 := by linarith
    have h4 : (√2 : ℝ) ^ 2 = 4 := by rw [h2]; norm_num
    linarith [sq_sqrt_two]

/-- Static long-wave dispersion limit under `R' = δ^2`, `X = δ x`, `T = δ^4 t`: rescaling
`kolmogorovLeadingEig (δ * ξ) (δ ^ 2)` by `δ^4` as `δ → 0⁺` yields the dispersion symbol
`-3 ξ^4 + √2 ξ^2` of `-3 ∂_X^4 A - √2 ∂_X^2 A`, whose diffusion coefficient `-√2` differs from
`-3`, whose dispersion disagrees with `-3 ξ^4 + 3 ξ^2` for all `ξ ≠ 0`, and whose positive neutral
wave-number is `√(√2 / 3) ≠ 1`. -/
theorem cahnHilliard_static_linear_coeff_ne_printed :
    (∀ ξ : ℝ, Tendsto (fun δ : ℝ ↦ (kolmogorovLeadingEig (δ * ξ) (δ ^ 2)).re / δ ^ 4)
      (𝓝[>] 0) (𝓝 (-3 * ξ ^ 4 + √2 * ξ ^ 2))) ∧
      (-(√2 : ℝ) ≠ -3) ∧
      (∀ ξ : ℝ, ξ ≠ 0 → -3 * ξ ^ 4 + √2 * ξ ^ 2 ≠ -3 * ξ ^ 4 + 3 * ξ ^ 2) ∧
      (-3 * (Real.sqrt (√2 / 3)) ^ 4 + √2 * (Real.sqrt (√2 / 3)) ^ 2 = 0 ∧
        -3 * (1 : ℝ) ^ 4 + 3 * (1 : ℝ) ^ 2 = 0 ∧ Real.sqrt (√2 / 3) ≠ 1) := by
  have hne_3 : (√2 : ℝ) ≠ 3 := fun h ↦ by
    have h9 : (√2 : ℝ) ^ 2 = 9 := by rw [h]; norm_num
    linarith [sq_sqrt_two]
  refine ⟨fun ξ ↦ ?_, fun h ↦ hne_3 (by linarith), fun ξ hξ heq ↦ ?_, ?_, by norm_num, fun h1 ↦ ?_⟩
  · let q : ℝ → ℝ := fun δ ↦ (√2 + δ ^ 2 / 2) * ξ ^ 2 -
      (δ ^ 2 + √2) ^ 2 * (1 + (δ ^ 2 + √2) ^ 2 / 4) * ξ ^ 4
    have hq0 : q 0 = -3 * ξ ^ 4 + √2 * ξ ^ 2 := by
      dsimp only [q]; rw [zero_pow (by norm_num), zero_add, zero_div, add_zero, sq_sqrt_two]; ring
    have hq_cont : Continuous q := by dsimp only [q]; fun_prop
    have ht : Tendsto q (𝓝[>] 0) (𝓝 (-3 * ξ ^ 4 + √2 * ξ ^ 2)) :=
      hq0 ▸ hq_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine ht.congr' (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun δ (hδ : 0 < δ) ↦ ?_))
    have hδ4 : δ ^ 4 ≠ 0 := pow_ne_zero 4 hδ.ne'
    have hnum : (kolmogorovLeadingEig (δ * ξ) (δ ^ 2)).re = q δ * δ ^ 4 := by
      rw [kolmogorovLeadingEig_re]; dsimp only [q]
      have hexp : (δ ^ 2 + √2) ^ 2 = δ ^ 4 + 2 * √2 * δ ^ 2 + 2 := by
        calc (δ ^ 2 + √2) ^ 2 = δ ^ 4 + 2 * √2 * δ ^ 2 + (√2 : ℝ) ^ 2 := by ring
          _ = δ ^ 4 + 2 * √2 * δ ^ 2 + 2 := by rw [sq_sqrt_two]
      rw [hexp]; ring
    dsimp only; rw [hnum, mul_div_cancel_right₀ _ hδ4]
  · have hxi2 : (√2 - 3 : ℝ) * ξ ^ 2 = 0 := by linarith
    exact hne_3 (by linarith [(mul_eq_zero.mp hxi2).resolve_right (pow_ne_zero 2 hξ)])
  · have hsq : (Real.sqrt (√2 / 3)) ^ 2 = √2 / 3 :=
      Real.sq_sqrt (div_nonneg (Real.sqrt_nonneg 2) (by norm_num))
    have hpow4 : (Real.sqrt (√2 / 3)) ^ 4 = (√2 / 3) ^ 2 := by
      rw [show 4 = 2 * 2 by omega, pow_mul, hsq]
    rw [hpow4, hsq]; ring
  · have hsq := congrArg (· ^ 2) h1
    rw [Real.sq_sqrt (div_nonneg (Real.sqrt_nonneg 2) (by norm_num)), one_pow] at hsq
    exact hne_3 (by linarith)

end OrrSommerfeldAndBifurcation

end Papers.arxiv_2302_06343
