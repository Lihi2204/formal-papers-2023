module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shivani Aeri, Rakesh Kumar,
Dumitru Baleanu, and Kottakkaran Sooppy Nisar, "Vieta-Lucas Wavelet based schemes
for the numerical solution of the singular models", arXiv:2306.16876 (v2),
https://arxiv.org/abs/2306.16876v1. Original paper copyright (c) 2023 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Singular Second-Order Differential Equations and Benchmark Exact Solutions

This module formalizes the class of second-order singular ordinary differential equations, their
initial-value and two-point Dirichlet boundary-value formulations, the origin regularity limit for
homogeneous initial slope, and the five benchmark singular differential equation models with closed
analytic solutions studied in Shivani Aeri, Rakesh Kumar, Dumitru Baleanu, and Kottakkaran Sooppy
Nisar, *"Vieta-Lucas Wavelet based schemes for the numerical solution of the singular models"*,
`arXiv:2306.16876v2`.

All differential equation predicates explicitly guard against totalized division by zero,
totalized logarithms on nonpositive arguments, and totalized derivatives at points where a
function or its first derivative fails to be genuinely differentiable.

## Main declarations

* `singularDiffOp`: the second-order singular differential operator
  `Y''(ζ) + (μ / ζ) Y'(ζ) + f(ζ, Y(ζ))`.
* `IsSingularODESolutionOn`: classical solution predicate on a set `s ⊆ ℝ`
  requiring `ζ ≠ 0`, genuine first and second differentiability, and `singularDiffOp μ f Y ζ = g ζ`
  throughout `s`.
* `IsGeneralSingularODESolutionOn`: classical solution predicate on `s ⊆ ℝ` for
  general second-order equations `Y''(ζ) + F(ζ, Y(ζ)) = 0` whose singularity lies in `F`.
* `HasInitialValuesAtZero`, `HasDirichletBoundary`: initial
  conditions `Y(0) = α₀, Y'(0) = α₁` (via `HasDerivAt`) and boundary conditions
  `Y(0) = β₀, Y(L) = β₁` (`0 < L`).
* `IsSingularIVPSolutionOn`, `IsSingularIVPSolutionIoi`, `IsSingularBVPSolutionOn`: bundled
  classical IVP and Dirichlet BVP solution predicates on `[0, L]` and `[0, ∞)`.
* `tendsto_deriv_div_self_nhdsNE_zero`, `tendsto_mul_deriv_div_nhdsNE_zero`: removable-singularity
  limit `Y'(ζ) / ζ → Y''(0)` as `ζ → 0` (`ζ ≠ 0`) when `Y'(0) = 0` and `Y` is `C²` at `0`.
* `ex1Exact`, `eight_sub_sq_pos`, `ex1Exact_ode`, `isSingularIVPSolutionOn_ex1Exact`:
  exact logarithmic solution `2 log (8 / (8 - ζ²))` of the non-homogeneous singular IVP on `[0, 1]`.
* `ex2Exact`, `sin_pi_mul_pos`, `ex2Exact_ode`, `hasDirichletBoundary_ex2Exact`,
  `isGeneralSingularODESolutionOn_ex2Exact`: exact trigonometric solution
  `sin(π ζ) / π` of the nonlinear singular Dirichlet BVP on `(0, 1)`.
* `ex3Exact`, `ex3Exact_ode`, `isSingularIVPSolutionIoi_ex3Exact`,
  `isSingularIVPSolutionOn_ex3Exact`: exact polynomial solution `ζ⁴ - ζ³` of the
  non-homogeneous Emden–Fowler singular IVP on `[0, ∞)` and `[0, 2]`.
* `ex4Exact`, `ex4Exact_pos`, `ex4Exact_ode`, `isSingularIVPSolutionOn_ex4Exact`:
  exact Gaussian solution `exp(-ζ²)` of the nonlinear logarithmic Emden–Fowler singular IVP.
* `ex5Exact`, `ex5Exact_pos`, `ex5Exact_ode`, `isSingularIVPSolutionOn_ex5Exact`:
  exact exponential solution `exp(ζ²)` of the nonlinear logarithmic Lane–Emden singular IVP.

## Source correspondence

* Section 1, Equation `\label{introeq1}` and accompanying initial and Dirichlet boundary conditions
  (`main.tex` lines 91–103), together with Section 6, Equations `\label{7a}`–`\label{7c}`
  (`main.tex` lines 504–515): `singularDiffOp`, `IsSingularODESolutionOn`,
  `IsGeneralSingularODESolutionOn`, `HasInitialValuesAtZero`, `HasDirichletBoundary`,
  `IsSingularIVPSolutionOn`, `IsSingularIVPSolutionIoi`, `IsSingularBVPSolutionOn`, and
  `tendsto_deriv_div_self_nhdsNE_zero`.
* Section 8, Example 8.1 (`\label{ex1}`, `\label{ex11}`, `main.tex` lines 772–795): `ex1Exact`,
  `eight_sub_sq_pos`, `ex1_div_pos`, `ex1Exact_zero`, `hasDerivAt_ex1Exact`, `deriv_ex1Exact`,
  `deriv_ex1Exact_zero`, `iteratedDeriv_two_ex1Exact`, `ex1Exact_ode`, and
  `isSingularIVPSolutionOn_ex1Exact`.
* Section 8, Example 8.2 (`\label{ex2}`, `main.tex` lines 804–826): `ex2Exact`, `sin_pi_mul_pos`,
  `ex2Exact_zero`, `ex2Exact_one`, `deriv_ex2Exact`, `iteratedDeriv_two_ex2Exact`, `ex2Exact_ode`,
  `hasDirichletBoundary_ex2Exact`, and `isGeneralSingularODESolutionOn_ex2Exact`.
* Section 8, Example 8.3 (`\label{ex3}`, `main.tex` lines 838–857): `ex3Exact`, `ex3Exact_zero`,
  `deriv_ex3Exact`, `deriv_ex3Exact_zero`, `iteratedDeriv_two_ex3Exact`, `ex3Exact_ode`,
  `isSingularIVPSolutionIoi_ex3Exact`, and `isSingularIVPSolutionOn_ex3Exact`.
* Section 8, Example 8.4 (`\label{ex4}`, `main.tex` lines 868–885): `ex4Exact`, `ex4Exact_pos`,
  `ex4Exact_zero`, `deriv_ex4Exact`, `deriv_ex4Exact_zero`, `iteratedDeriv_two_ex4Exact`,
  `ex4Exact_ode`, and `isSingularIVPSolutionOn_ex4Exact`.
* Section 8, Example 8.5 (`\label{ex5}`, `main.tex` lines 887–905): `ex5Exact`, `ex5Exact_pos`,
  `ex5Exact_zero`, `deriv_ex5Exact`, `deriv_ex5Exact_zero`, `iteratedDeriv_two_ex5Exact`,
  `ex5Exact_ode`, and `isSingularIVPSolutionOn_ex5Exact`.

-/

@[expose] public section

namespace Papers.arxiv_2306_16876

/-! ### General Second-Order Singular Differential Operators and Solution Predicates -/

/-- Second-order singular differential operator
`Y''(ζ) + (μ / ζ) Y'(ζ) + f(ζ, Y(ζ))` with singular coefficient `μ / ζ` at the origin. -/
noncomputable def singularDiffOp (μ : ℝ) (f : ℝ → ℝ → ℝ) (Y : ℝ → ℝ) (ζ : ℝ) : ℝ :=
  iteratedDeriv 2 Y ζ + (μ / ζ) * deriv Y ζ + f ζ (Y ζ)

theorem singularDiffOp_def (μ : ℝ) (f : ℝ → ℝ → ℝ) (Y : ℝ → ℝ) (ζ : ℝ) :
    singularDiffOp μ f Y ζ = iteratedDeriv 2 Y ζ + (μ / ζ) * deriv Y ζ + f ζ (Y ζ) :=
  rfl

/-- Classical solution predicate on a set `s ⊆ ℝ` for the singular second-order differential
equation `Y''(ζ) + (μ / ζ) Y'(ζ) + f(ζ, Y(ζ)) = g(ζ)`, explicitly requiring `ζ ≠ 0` and genuine
first- and second-order differentiability at every point of `s`. -/
def IsSingularODESolutionOn (μ : ℝ) (f : ℝ → ℝ → ℝ) (g : ℝ → ℝ) (s : Set ℝ) (Y : ℝ → ℝ) : Prop :=
  (∀ ζ ∈ s, ζ ≠ 0) ∧
    (∀ ζ ∈ s, DifferentiableAt ℝ Y ζ ∧ DifferentiableAt ℝ (deriv Y) ζ) ∧
    ∀ ζ ∈ s, singularDiffOp μ f Y ζ = g ζ

@[simp, grind =]
theorem isSingularODESolutionOn_iff {μ : ℝ} {f : ℝ → ℝ → ℝ} {g : ℝ → ℝ} {s : Set ℝ}
    {Y : ℝ → ℝ} :
    IsSingularODESolutionOn μ f g s Y ↔
      (∀ ζ ∈ s, ζ ≠ 0) ∧
        (∀ ζ ∈ s, DifferentiableAt ℝ Y ζ ∧ DifferentiableAt ℝ (deriv Y) ζ) ∧
        ∀ ζ ∈ s, singularDiffOp μ f Y ζ = g ζ :=
  Iff.rfl

/-- Restriction of a classical singular ODE solution to a subset of its domain. -/
theorem IsSingularODESolutionOn.mono {μ : ℝ} {f : ℝ → ℝ → ℝ} {g : ℝ → ℝ} {s t : Set ℝ}
    {Y : ℝ → ℝ} (h : IsSingularODESolutionOn μ f g s Y) (hts : t ⊆ s) :
    IsSingularODESolutionOn μ f g t Y :=
  ⟨fun ζ hζ ↦ h.1 ζ (hts hζ), fun ζ hζ ↦ h.2.1 ζ (hts hζ), fun ζ hζ ↦ h.2.2 ζ (hts hζ)⟩

/-- Classical solution predicate on `s ⊆ ℝ` for a general second-order differential equation
`Y''(ζ) + F(ζ, Y(ζ)) = 0` whose singularity may enter through the reaction term `F`, requiring
genuine first- and second-order differentiability at every point of `s`. -/
def IsGeneralSingularODESolutionOn (F : ℝ → ℝ → ℝ) (s : Set ℝ) (Y : ℝ → ℝ) : Prop :=
  (∀ ζ ∈ s, DifferentiableAt ℝ Y ζ ∧ DifferentiableAt ℝ (deriv Y) ζ) ∧
    ∀ ζ ∈ s, iteratedDeriv 2 Y ζ + F ζ (Y ζ) = 0

@[simp, grind =]
theorem isGeneralSingularODESolutionOn_iff {F : ℝ → ℝ → ℝ} {s : Set ℝ} {Y : ℝ → ℝ} :
    IsGeneralSingularODESolutionOn F s Y ↔
      (∀ ζ ∈ s, DifferentiableAt ℝ Y ζ ∧ DifferentiableAt ℝ (deriv Y) ζ) ∧
        ∀ ζ ∈ s, iteratedDeriv 2 Y ζ + F ζ (Y ζ) = 0 :=
  Iff.rfl

/-- Initial value conditions `Y(0) = α₀` and `Y'(0) = α₁` at the singular endpoint `ζ = 0`,
requiring a genuine first derivative `HasDerivAt Y α₁ 0`. -/
def HasInitialValuesAtZero (α₀ α₁ : ℝ) (Y : ℝ → ℝ) : Prop :=
  Y 0 = α₀ ∧ HasDerivAt Y α₁ 0

@[simp, grind =]
theorem hasInitialValuesAtZero_iff {α₀ α₁ : ℝ} {Y : ℝ → ℝ} :
    HasInitialValuesAtZero α₀ α₁ Y ↔ Y 0 = α₀ ∧ HasDerivAt Y α₁ 0 :=
  Iff.rfl

/-- Genuine initial conditions at `0` determine the value of `deriv Y 0`. -/
theorem deriv_zero_of_hasInitialValuesAtZero {α₀ α₁ : ℝ} {Y : ℝ → ℝ}
    (h : HasInitialValuesAtZero α₀ α₁ Y) : deriv Y 0 = α₁ :=
  h.2.deriv

/-- Two-point Dirichlet boundary conditions `Y(0) = β₀` and `Y(L) = β₁` on a nondegenerate
interval `[0, L]` with `0 < L`. -/
def HasDirichletBoundary (L β₀ β₁ : ℝ) (Y : ℝ → ℝ) : Prop :=
  0 < L ∧ Y 0 = β₀ ∧ Y L = β₁

@[simp, grind =]
theorem hasDirichletBoundary_iff {L β₀ β₁ : ℝ} {Y : ℝ → ℝ} :
    HasDirichletBoundary L β₀ β₁ Y ↔ 0 < L ∧ Y 0 = β₀ ∧ Y L = β₁ :=
  Iff.rfl

/-- Classical solution predicate on a compact interval `[0, L]` (`0 < L`) for the singular initial
value problem `Y''(ζ) + (μ / ζ) Y'(ζ) + f(ζ, Y(ζ)) = g(ζ)` on `(0, L]` with `Y(0) = α₀` and
`Y'(0) = α₁`. -/
def IsSingularIVPSolutionOn (μ L α₀ α₁ : ℝ) (f : ℝ → ℝ → ℝ) (g : ℝ → ℝ) (Y : ℝ → ℝ) : Prop :=
  0 < L ∧ ContinuousOn Y (Set.Icc 0 L) ∧ HasInitialValuesAtZero α₀ α₁ Y ∧
    IsSingularODESolutionOn μ f g (Set.Ioc 0 L) Y

@[simp, grind =]
theorem isSingularIVPSolutionOn_iff {μ L α₀ α₁ : ℝ} {f : ℝ → ℝ → ℝ} {g : ℝ → ℝ} {Y : ℝ → ℝ} :
    IsSingularIVPSolutionOn μ L α₀ α₁ f g Y ↔
      0 < L ∧ ContinuousOn Y (Set.Icc 0 L) ∧ HasInitialValuesAtZero α₀ α₁ Y ∧
        IsSingularODESolutionOn μ f g (Set.Ioc 0 L) Y :=
  Iff.rfl

/-- Classical solution predicate on the half-line `[0, ∞)` for the singular initial value problem
`Y''(ζ) + (μ / ζ) Y'(ζ) + f(ζ, Y(ζ)) = g(ζ)` on `(0, ∞)` with `Y(0) = α₀` and `Y'(0) = α₁`. -/
def IsSingularIVPSolutionIoi (μ α₀ α₁ : ℝ) (f : ℝ → ℝ → ℝ) (g : ℝ → ℝ) (Y : ℝ → ℝ) : Prop :=
  ContinuousOn Y (Set.Ici 0) ∧ HasInitialValuesAtZero α₀ α₁ Y ∧
    IsSingularODESolutionOn μ f g (Set.Ioi 0) Y

@[simp, grind =]
theorem isSingularIVPSolutionIoi_iff {μ α₀ α₁ : ℝ} {f : ℝ → ℝ → ℝ} {g : ℝ → ℝ} {Y : ℝ → ℝ} :
    IsSingularIVPSolutionIoi μ α₀ α₁ f g Y ↔
      ContinuousOn Y (Set.Ici 0) ∧ HasInitialValuesAtZero α₀ α₁ Y ∧
        IsSingularODESolutionOn μ f g (Set.Ioi 0) Y :=
  Iff.rfl

/-- Any singular IVP solution on `[0, ∞)` restricts to a singular IVP solution on `[0, L]` for
every `0 < L`. -/
theorem IsSingularIVPSolutionIoi.isSingularIVPSolutionOn {μ L α₀ α₁ : ℝ} {f : ℝ → ℝ → ℝ}
    {g : ℝ → ℝ} {Y : ℝ → ℝ} (h : IsSingularIVPSolutionIoi μ α₀ α₁ f g Y) (hL : 0 < L) :
    IsSingularIVPSolutionOn μ L α₀ α₁ f g Y :=
  ⟨hL, h.1.mono Set.Icc_subset_Ici_self, h.2.1, h.2.2.mono Set.Ioc_subset_Ioi_self⟩

/-- Classical solution predicate on `[0, L]` (`0 < L`) for the singular Dirichlet boundary value
problem `Y''(ζ) + (μ / ζ) Y'(ζ) + f(ζ, Y(ζ)) = g(ζ)` on `(0, L)` with boundary values `Y(0) = β₀`
and `Y(L) = β₁`. -/
def IsSingularBVPSolutionOn (μ L β₀ β₁ : ℝ) (f : ℝ → ℝ → ℝ) (g : ℝ → ℝ) (Y : ℝ → ℝ) : Prop :=
  ContinuousOn Y (Set.Icc 0 L) ∧ HasDirichletBoundary L β₀ β₁ Y ∧
    IsSingularODESolutionOn μ f g (Set.Ioo 0 L) Y

@[simp, grind =]
theorem isSingularBVPSolutionOn_iff {μ L β₀ β₁ : ℝ} {f : ℝ → ℝ → ℝ} {g : ℝ → ℝ} {Y : ℝ → ℝ} :
    IsSingularBVPSolutionOn μ L β₀ β₁ f g Y ↔
      ContinuousOn Y (Set.Icc 0 L) ∧ HasDirichletBoundary L β₀ β₁ Y ∧
        IsSingularODESolutionOn μ f g (Set.Ioo 0 L) Y :=
  Iff.rfl

private lemma iteratedDeriv_two_eq_deriv_deriv (Y : ℝ → ℝ) (ζ : ℝ) :
    iteratedDeriv 2 Y ζ = deriv (deriv Y) ζ := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]

private lemma hasDerivAt_deriv_of_eventually_hasDerivAt {Y Y' : ℝ → ℝ} {Y'' ζ : ℝ}
    (hY' : ∀ᶠ w in nhds ζ, HasDerivAt Y (Y' w) w) (hY'' : HasDerivAt Y' Y'' ζ) :
    HasDerivAt (deriv Y) Y'' ζ :=
  hY''.congr_of_eventuallyEq (hY'.mono fun _ hw ↦ hw.deriv)

private lemma iteratedDeriv_two_of_forall_hasDerivAt {Y Y' : ℝ → ℝ} {Y'' ζ : ℝ}
    (hY' : ∀ w, HasDerivAt Y (Y' w) w) (hY'' : HasDerivAt Y' Y'' ζ) :
    iteratedDeriv 2 Y ζ = Y'' := by
  rw [iteratedDeriv_two_eq_deriv_deriv]
  exact (hasDerivAt_deriv_of_eventually_hasDerivAt (Filter.Eventually.of_forall hY') hY'').deriv

/-- If `Y` satisfies `Y(0) = α₀` and `Y'(0) = 0` and is `C²` at `0`, then the difference quotient
`Y'(ζ) / ζ` converges to `Y''(0)` along punctured neighborhoods of `0`. -/
theorem tendsto_deriv_div_self_nhdsNE_zero {α₀ : ℝ} {Y : ℝ → ℝ}
    (h₀ : HasInitialValuesAtZero α₀ 0 Y) (hY : ContDiffAt ℝ 2 Y 0) :
    Filter.Tendsto (fun ζ ↦ deriv Y ζ / ζ) (nhdsWithin 0 {0}ᶜ) (nhds (iteratedDeriv 2 Y 0)) := by
  have hY' : ContDiffAt ℝ 1 (deriv Y) 0 := hY.derivWithin (m := 1) (by norm_num)
  have hd : HasDerivAt (deriv Y) (iteratedDeriv 2 Y 0) 0 := by
    rw [iteratedDeriv_two_eq_deriv_deriv]
    exact (hY'.differentiableAt one_ne_zero).hasDerivAt
  have hslope := hd.tendsto_slope_zero
  have hzero : deriv Y 0 = 0 := deriv_zero_of_hasInitialValuesAtZero h₀
  simpa [zero_add, hzero, sub_zero, smul_eq_mul, div_eq_inv_mul] using hslope

/-- Under `Y(0) = α₀`, `Y'(0) = 0`, and `C²` regularity at `0`, the singular first-order term
`(μ / ζ) * Y'(ζ)` converges to `μ * Y''(0)` as `ζ → 0` (`ζ ≠ 0`). -/
theorem tendsto_mul_deriv_div_nhdsNE_zero (μ : ℝ) {α₀ : ℝ} {Y : ℝ → ℝ}
    (h₀ : HasInitialValuesAtZero α₀ 0 Y) (hY : ContDiffAt ℝ 2 Y 0) :
    Filter.Tendsto (fun ζ ↦ (μ / ζ) * deriv Y ζ) (nhdsWithin 0 {0}ᶜ)
      (nhds (μ * iteratedDeriv 2 Y 0)) := by
  have hlim := (tendsto_deriv_div_self_nhdsNE_zero h₀ hY).const_mul μ
  refine hlim.congr fun ζ ↦ ?_
  ring

/-! ### Benchmark Model 1: Non-Homogeneous Logarithmic Singular IVP -/

/-- Exact solution `Y(ζ) = 2 log (8 / (8 - ζ²))` of the non-homogeneous singular IVP
`Y''(ζ) + (1 / ζ) Y'(ζ) = (8 / (8 - ζ²))²` with homogeneous initial conditions at `0`. -/
noncomputable def ex1Exact (ζ : ℝ) : ℝ :=
  2 * Real.log (8 / (8 - ζ ^ 2))

theorem ex1Exact_def (ζ : ℝ) : ex1Exact ζ = 2 * Real.log (8 / (8 - ζ ^ 2)) :=
  rfl

/-- For `|ζ| < 2 √2`, the denominator `8 - ζ²` is strictly positive. -/
theorem eight_sub_sq_pos {ζ : ℝ} (hζ : |ζ| < 2 * √2) : 0 < 8 - ζ ^ 2 := by
  have hsq : ζ ^ 2 < (2 * √2) ^ 2 := by
    rw [← sq_abs]
    exact pow_lt_pow_left₀ hζ (abs_nonneg ζ) two_ne_zero
  have hval : (2 * √2) ^ 2 = 8 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    norm_num
  linarith

/-- Whenever `ζ² < 8`, the quotient `8 / (8 - ζ²)` inside `Real.log` is strictly positive. -/
theorem ex1_div_pos {ζ : ℝ} (hζ : ζ ^ 2 < 8) : 0 < 8 / (8 - ζ ^ 2) :=
  div_pos (by norm_num) (sub_pos.mpr hζ)

private lemma sq_lt_eight_of_mem_Icc {ζ : ℝ} (hζ : ζ ∈ Set.Icc (0 : ℝ) 1) : ζ ^ 2 < 8 := by
  nlinarith [hζ.1, hζ.2]

/-- Value of `ex1Exact` at the singular endpoint `ζ = 0`. -/
@[simp]
theorem ex1Exact_zero : ex1Exact 0 = 0 := by
  simp [ex1Exact_def]

/-- First derivative of `ex1Exact` on the natural domain `ζ² < 8`. -/
theorem hasDerivAt_ex1Exact {ζ : ℝ} (hζ : ζ ^ 2 < 8) :
    HasDerivAt ex1Exact (4 * ζ / (8 - ζ ^ 2)) ζ := by
  have hsub_pos : 0 < 8 - ζ ^ 2 := sub_pos.mpr hζ
  have hsub_ne : 8 - ζ ^ 2 ≠ 0 := hsub_pos.ne'
  have harg_ne : 8 / (8 - ζ ^ 2) ≠ 0 := (ex1_div_pos hζ).ne'
  have hd_pow : HasDerivAt (fun w : ℝ ↦ w ^ 2) (2 * ζ) ζ := by
    simpa using hasDerivAt_pow 2 ζ
  have hd_sub : HasDerivAt (fun w : ℝ ↦ 8 - w ^ 2) (0 - 2 * ζ) ζ :=
    (hasDerivAt_const ζ (8 : ℝ)).fun_sub hd_pow
  have hd_div := (hasDerivAt_const ζ (8 : ℝ)).fun_div hd_sub hsub_ne
  refine ((hd_div.log harg_ne).const_mul (2 : ℝ)).congr_deriv ?_
  field_simp [hsub_ne]
  ring

/-- Formula for `deriv ex1Exact` whenever `ζ² < 8`. -/
theorem deriv_ex1Exact {ζ : ℝ} (hζ : ζ ^ 2 < 8) :
    deriv ex1Exact ζ = 4 * ζ / (8 - ζ ^ 2) :=
  (hasDerivAt_ex1Exact hζ).deriv

/-- Vanishing initial slope of `ex1Exact` at `ζ = 0`. -/
@[simp]
theorem deriv_ex1Exact_zero : deriv ex1Exact 0 = 0 := by
  rw [deriv_ex1Exact (by norm_num)]
  norm_num

private lemma hasDerivAt_deriv_ex1Exact {ζ : ℝ} (hζ : ζ ^ 2 < 8) :
    HasDerivAt (deriv ex1Exact) ((32 + 4 * ζ ^ 2) / (8 - ζ ^ 2) ^ 2) ζ := by
  have hopen : IsOpen {w : ℝ | w ^ 2 < 8} := isOpen_lt (continuous_pow 2) continuous_const
  have hev : ∀ᶠ w in nhds ζ, HasDerivAt ex1Exact (4 * w / (8 - w ^ 2)) w :=
    Filter.eventually_of_mem (hopen.mem_nhds hζ) fun _ hw ↦ hasDerivAt_ex1Exact hw
  have hsub_ne : 8 - ζ ^ 2 ≠ 0 := (sub_pos.mpr hζ).ne'
  have hd_num : HasDerivAt (fun w : ℝ ↦ 4 * w) 4 ζ := by
    simpa using (hasDerivAt_id ζ).const_mul (4 : ℝ)
  have hd_pow : HasDerivAt (fun w : ℝ ↦ w ^ 2) (2 * ζ) ζ := by
    simpa using hasDerivAt_pow 2 ζ
  have hd_den : HasDerivAt (fun w : ℝ ↦ 8 - w ^ 2) (0 - 2 * ζ) ζ :=
    (hasDerivAt_const ζ (8 : ℝ)).fun_sub hd_pow
  have hd_quot := hd_num.fun_div hd_den hsub_ne
  refine hasDerivAt_deriv_of_eventually_hasDerivAt hev (hd_quot.congr_deriv ?_)
  ring

/-- Second derivative of `ex1Exact` on `ζ² < 8`. -/
theorem iteratedDeriv_two_ex1Exact {ζ : ℝ} (hζ : ζ ^ 2 < 8) :
    iteratedDeriv 2 ex1Exact ζ = (32 + 4 * ζ ^ 2) / (8 - ζ ^ 2) ^ 2 := by
  rw [iteratedDeriv_two_eq_deriv_deriv]
  exact (hasDerivAt_deriv_ex1Exact hζ).deriv

/-- Pointwise singular ODE identity satisfied by `ex1Exact` on `(0, 1]`. -/
theorem ex1Exact_ode {ζ : ℝ} (hζ : ζ ∈ Set.Ioc (0 : ℝ) 1) :
    iteratedDeriv 2 ex1Exact ζ + (1 / ζ) * deriv ex1Exact ζ = (8 / (8 - ζ ^ 2)) ^ 2 := by
  have hsq : ζ ^ 2 < 8 := sq_lt_eight_of_mem_Icc (Set.Ioc_subset_Icc_self hζ)
  have hζ_ne : ζ ≠ 0 := hζ.1.ne'
  have hsub_ne : 8 - ζ ^ 2 ≠ 0 := (sub_pos.mpr hsq).ne'
  rw [iteratedDeriv_two_ex1Exact hsq, deriv_ex1Exact hsq]
  field_simp [hζ_ne, hsub_ne]
  ring

/-- `ex1Exact` is a genuine classical solution on `[0, 1]` of the singular initial value problem
`Y''(ζ) + (1 / ζ) Y'(ζ) = (8 / (8 - ζ²))²` with `Y(0) = 0` and `Y'(0) = 0`. -/
theorem isSingularIVPSolutionOn_ex1Exact :
    IsSingularIVPSolutionOn 1 1 0 0 (fun _ _ ↦ 0) (fun ζ ↦ (8 / (8 - ζ ^ 2)) ^ 2) ex1Exact := by
  refine ⟨ zero_lt_one, ?_, ?_, ?_ ⟩
  · intro ζ hζ
    exact (hasDerivAt_ex1Exact (sq_lt_eight_of_mem_Icc hζ)).continuousAt.continuousWithinAt
  · refine ⟨ex1Exact_zero, ?_⟩
    simpa using hasDerivAt_ex1Exact (ζ := 0) (by norm_num)
  · refine ⟨fun ζ hζ ↦ hζ.1.ne', fun ζ hζ ↦ ?_, fun ζ hζ ↦ ?_⟩
    · have hsq : ζ ^ 2 < 8 := sq_lt_eight_of_mem_Icc (Set.Ioc_subset_Icc_self hζ)
      exact ⟨(hasDerivAt_ex1Exact hsq).differentiableAt,
        (hasDerivAt_deriv_ex1Exact hsq).differentiableAt⟩
    · simp only [singularDiffOp_def, add_zero]
      exact ex1Exact_ode hζ

/-! ### Benchmark Model 2: Nonlinear Trigonometric Singular Dirichlet BVP -/

/-- Exact solution `Y(ζ) = sin(π ζ) / π` of the nonlinear singular Dirichlet boundary value
problem `Y''(ζ) + π³ Y(ζ)² / sin(π ζ) = 0` on `(0, 1)` with homogeneous boundary values. -/
noncomputable def ex2Exact (ζ : ℝ) : ℝ :=
  Real.sin (Real.pi * ζ) / Real.pi

theorem ex2Exact_def (ζ : ℝ) : ex2Exact ζ = Real.sin (Real.pi * ζ) / Real.pi :=
  rfl

/-- Strict positivity of the singular denominator `sin(π ζ)` throughout `(0, 1)`. -/
theorem sin_pi_mul_pos {ζ : ℝ} (hζ : ζ ∈ Set.Ioo (0 : ℝ) 1) : 0 < Real.sin (Real.pi * ζ) :=
  Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hζ.1) (mul_lt_of_lt_one_right Real.pi_pos hζ.2)

/-- Left Dirichlet boundary value `ex2Exact 0 = 0`. -/
@[simp]
theorem ex2Exact_zero : ex2Exact 0 = 0 := by
  simp [ex2Exact_def]

/-- Right Dirichlet boundary value `ex2Exact 1 = 0`. -/
@[simp]
theorem ex2Exact_one : ex2Exact 1 = 0 := by
  simp [ex2Exact_def]

/-- First derivative `HasDerivAt` for `ex2Exact`. -/
theorem hasDerivAt_ex2Exact (ζ : ℝ) : HasDerivAt ex2Exact (Real.cos (Real.pi * ζ)) ζ := by
  have hd_lin : HasDerivAt (fun w : ℝ ↦ Real.pi * w) Real.pi ζ := by
    simpa using (hasDerivAt_id ζ).const_mul Real.pi
  have hd_sin : HasDerivAt (fun w : ℝ ↦ Real.sin (Real.pi * w))
      (Real.cos (Real.pi * ζ) * Real.pi) ζ :=
    (Real.hasDerivAt_sin (Real.pi * ζ)).comp ζ hd_lin
  have hd_div := hd_sin.div_const Real.pi
  refine hd_div.congr_deriv ?_
  exact mul_div_cancel_right₀ (Real.cos (Real.pi * ζ)) Real.pi_ne_zero

/-- First derivative formula `deriv ex2Exact ζ = cos(π ζ)`. -/
theorem deriv_ex2Exact (ζ : ℝ) : deriv ex2Exact ζ = Real.cos (Real.pi * ζ) :=
  (hasDerivAt_ex2Exact ζ).deriv

private lemma hasDerivAt_cos_pi_mul (ζ : ℝ) :
    HasDerivAt (fun w : ℝ ↦ Real.cos (Real.pi * w)) (-Real.pi * Real.sin (Real.pi * ζ)) ζ := by
  have hd_lin : HasDerivAt (fun w : ℝ ↦ Real.pi * w) Real.pi ζ := by
    simpa using (hasDerivAt_id ζ).const_mul Real.pi
  refine ((Real.hasDerivAt_cos (Real.pi * ζ)).comp ζ hd_lin).congr_deriv ?_
  ring

/-- Second derivative formula `iteratedDeriv 2 ex2Exact ζ = -π sin(π ζ)`. -/
theorem iteratedDeriv_two_ex2Exact (ζ : ℝ) :
    iteratedDeriv 2 ex2Exact ζ = -Real.pi * Real.sin (Real.pi * ζ) :=
  iteratedDeriv_two_of_forall_hasDerivAt hasDerivAt_ex2Exact (hasDerivAt_cos_pi_mul ζ)

/-- Pointwise nonlinear singular ODE identity satisfied by `ex2Exact` on `(0, 1)`. -/
theorem ex2Exact_ode {ζ : ℝ} (hζ : ζ ∈ Set.Ioo (0 : ℝ) 1) :
    iteratedDeriv 2 ex2Exact ζ + Real.pi ^ 3 * (ex2Exact ζ) ^ 2 / Real.sin (Real.pi * ζ) = 0 := by
  have hsin_ne : Real.sin (Real.pi * ζ) ≠ 0 := (sin_pi_mul_pos hζ).ne'
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [iteratedDeriv_two_ex2Exact, ex2Exact_def]
  field_simp [hsin_ne, hpi_ne]
  ring

/-- Homogeneous Dirichlet boundary values of `ex2Exact` on `[0, 1]`. -/
theorem hasDirichletBoundary_ex2Exact : HasDirichletBoundary 1 0 0 ex2Exact :=
  ⟨zero_lt_one, ex2Exact_zero, ex2Exact_one⟩

/-- `ex2Exact` is a genuine classical solution on `(0, 1)` of the nonlinear singular ODE
`Y''(ζ) + π³ Y(ζ)² / sin(π ζ) = 0`. -/
theorem isGeneralSingularODESolutionOn_ex2Exact :
    IsGeneralSingularODESolutionOn (fun ζ y ↦ Real.pi ^ 3 * y ^ 2 / Real.sin (Real.pi * ζ))
      (Set.Ioo 0 1) ex2Exact := by
  refine ⟨fun ζ _ ↦ ?_, fun ζ hζ ↦ ex2Exact_ode hζ⟩
  refine ⟨(hasDerivAt_ex2Exact ζ).differentiableAt, ?_⟩
  rw [show deriv ex2Exact = fun w ↦ Real.cos (Real.pi * w) from funext deriv_ex2Exact]
  exact (hasDerivAt_cos_pi_mul ζ).differentiableAt

/-! ### Benchmark Model 3: Non-Homogeneous Polynomial Emden–Fowler Singular IVP -/

/-- Exact polynomial solution `Y(ζ) = ζ⁴ - ζ³` of the non-homogeneous Emden–Fowler singular IVP
`Y''(ζ) + (8 / ζ) Y'(ζ) + ζ Y(ζ) = ζ⁵ - ζ⁴ + 44 ζ² - 30 ζ` with `Y(0) = 0` and `Y'(0) = 0`. -/
def ex3Exact (ζ : ℝ) : ℝ :=
  ζ ^ 4 - ζ ^ 3

theorem ex3Exact_def (ζ : ℝ) : ex3Exact ζ = ζ ^ 4 - ζ ^ 3 :=
  rfl

/-- Value of `ex3Exact` at `ζ = 0`. -/
@[simp]
theorem ex3Exact_zero : ex3Exact 0 = 0 := by
  norm_num [ex3Exact_def]

/-- First derivative `HasDerivAt` for `ex3Exact`. -/
theorem hasDerivAt_ex3Exact (ζ : ℝ) : HasDerivAt ex3Exact (4 * ζ ^ 3 - 3 * ζ ^ 2) ζ := by
  have hd4 : HasDerivAt (fun w : ℝ ↦ w ^ 4) (4 * ζ ^ 3) ζ := by
    simpa using hasDerivAt_pow 4 ζ
  have hd3 : HasDerivAt (fun w : ℝ ↦ w ^ 3) (3 * ζ ^ 2) ζ := by
    simpa using hasDerivAt_pow 3 ζ
  exact hd4.sub hd3

/-- First derivative formula `deriv ex3Exact ζ = 4 ζ³ - 3 ζ²`. -/
theorem deriv_ex3Exact (ζ : ℝ) : deriv ex3Exact ζ = 4 * ζ ^ 3 - 3 * ζ ^ 2 :=
  (hasDerivAt_ex3Exact ζ).deriv

/-- Vanishing initial slope of `ex3Exact` at `ζ = 0`. -/
@[simp]
theorem deriv_ex3Exact_zero : deriv ex3Exact 0 = 0 := by
  norm_num [deriv_ex3Exact]

private lemma hasDerivAt_deriv_ex3Exact_expr (ζ : ℝ) :
    HasDerivAt (fun w : ℝ ↦ 4 * w ^ 3 - 3 * w ^ 2) (12 * ζ ^ 2 - 6 * ζ) ζ := by
  have hd3 : HasDerivAt (fun w : ℝ ↦ 4 * w ^ 3) (4 * (3 * ζ ^ 2)) ζ := by
    simpa using (hasDerivAt_pow 3 ζ).const_mul (4 : ℝ)
  have hd2 : HasDerivAt (fun w : ℝ ↦ 3 * w ^ 2) (3 * (2 * ζ)) ζ := by
    simpa using (hasDerivAt_pow 2 ζ).const_mul (3 : ℝ)
  refine (hd3.sub hd2).congr_deriv ?_
  ring

/-- Second derivative formula `iteratedDeriv 2 ex3Exact ζ = 12 ζ² - 6 ζ`. -/
theorem iteratedDeriv_two_ex3Exact (ζ : ℝ) : iteratedDeriv 2 ex3Exact ζ = 12 * ζ ^ 2 - 6 * ζ :=
  iteratedDeriv_two_of_forall_hasDerivAt hasDerivAt_ex3Exact (hasDerivAt_deriv_ex3Exact_expr ζ)

/-- Pointwise Emden–Fowler singular ODE identity satisfied by `ex3Exact` for all `0 < ζ`. -/
theorem ex3Exact_ode {ζ : ℝ} (hζ : 0 < ζ) :
    iteratedDeriv 2 ex3Exact ζ + (8 / ζ) * deriv ex3Exact ζ + ζ * ex3Exact ζ =
      ζ ^ 5 - ζ ^ 4 + 44 * ζ ^ 2 - 30 * ζ := by
  have hζ_ne : ζ ≠ 0 := hζ.ne'
  rw [iteratedDeriv_two_ex3Exact, deriv_ex3Exact, ex3Exact_def]
  field_simp [hζ_ne]
  ring

/-- `ex3Exact` is a genuine classical solution on `[0, ∞)` of the non-homogeneous Emden–Fowler
singular initial value problem. -/
theorem isSingularIVPSolutionIoi_ex3Exact :
    IsSingularIVPSolutionIoi 8 0 0 (fun ζ y ↦ ζ * y)
      (fun ζ ↦ ζ ^ 5 - ζ ^ 4 + 44 * ζ ^ 2 - 30 * ζ) ex3Exact := by
  refine ⟨( fun w ↦ (hasDerivAt_ex3Exact w).continuousAt ) |> continuous_iff_continuousAt.mpr
      |>.continuousOn, ?_, ?_⟩
  · refine ⟨ex3Exact_zero, ?_⟩
    simpa using hasDerivAt_ex3Exact 0
  · refine ⟨fun ζ hζ ↦ hζ.ne', fun ζ _ ↦ ?_, fun ζ hζ ↦ ex3Exact_ode hζ⟩
    refine ⟨(hasDerivAt_ex3Exact ζ).differentiableAt, ?_⟩
    rw [show deriv ex3Exact = fun w ↦ 4 * w ^ 3 - 3 * w ^ 2 from funext deriv_ex3Exact]
    exact (hasDerivAt_deriv_ex3Exact_expr ζ).differentiableAt

/-- `ex3Exact` is a genuine classical solution on `[0, 2]` of the non-homogeneous Emden–Fowler
singular initial value problem. -/
theorem isSingularIVPSolutionOn_ex3Exact :
    IsSingularIVPSolutionOn 8 2 0 0 (fun ζ y ↦ ζ * y)
      (fun ζ ↦ ζ ^ 5 - ζ ^ 4 + 44 * ζ ^ 2 - 30 * ζ) ex3Exact :=
  isSingularIVPSolutionIoi_ex3Exact.isSingularIVPSolutionOn two_pos

/-! ### Benchmark Model 4: Nonlinear Logarithmic Emden–Fowler Singular IVP -/

/-- Exact Gaussian solution `Y(ζ) = exp(-ζ²)` of the nonlinear Emden–Fowler singular IVP
`Y''(ζ) + (8 / ζ) Y'(ζ) + 18 Y(ζ) = -4 Y(ζ) log(Y(ζ))` with `Y(0) = 1` and `Y'(0) = 0`. -/
noncomputable def ex4Exact (ζ : ℝ) : ℝ :=
  Real.exp (-ζ ^ 2)

theorem ex4Exact_def (ζ : ℝ) : ex4Exact ζ = Real.exp (-ζ ^ 2) :=
  rfl

/-- Strict positivity of `ex4Exact`, ensuring `Real.log (ex4Exact ζ)` is evaluated strictly in its
positive domain. -/
theorem ex4Exact_pos (ζ : ℝ) : 0 < ex4Exact ζ :=
  Real.exp_pos (-ζ ^ 2)

/-- Initial value `ex4Exact 0 = 1`. -/
@[simp]
theorem ex4Exact_zero : ex4Exact 0 = 1 := by
  simp [ex4Exact_def]

/-- First derivative `HasDerivAt` for `ex4Exact`. -/
theorem hasDerivAt_ex4Exact (ζ : ℝ) : HasDerivAt ex4Exact (-2 * ζ * Real.exp (-ζ ^ 2)) ζ := by
  have hd_pow : HasDerivAt (fun w : ℝ ↦ w ^ 2) (2 * ζ) ζ := by
    simpa using hasDerivAt_pow 2 ζ
  refine ((Real.hasDerivAt_exp (-ζ ^ 2)).comp ζ hd_pow.fun_neg).congr_deriv ?_
  ring

/-- First derivative formula `deriv ex4Exact ζ = -2 ζ exp(-ζ²)`. -/
theorem deriv_ex4Exact (ζ : ℝ) : deriv ex4Exact ζ = -2 * ζ * Real.exp (-ζ ^ 2) :=
  (hasDerivAt_ex4Exact ζ).deriv

/-- Vanishing initial slope of `ex4Exact` at `ζ = 0`. -/
@[simp]
theorem deriv_ex4Exact_zero : deriv ex4Exact 0 = 0 := by
  simp [deriv_ex4Exact]

private lemma hasDerivAt_deriv_ex4Exact_expr (ζ : ℝ) :
    HasDerivAt (fun w : ℝ ↦ -2 * w * Real.exp (-w ^ 2))
      ((4 * ζ ^ 2 - 2) * Real.exp (-ζ ^ 2)) ζ := by
  have hd_lin : HasDerivAt (fun w : ℝ ↦ -2 * w) (-2) ζ := by
    simpa using (hasDerivAt_id ζ).const_mul (-2 : ℝ)
  refine (hd_lin.fun_mul (hasDerivAt_ex4Exact ζ)).congr_deriv ?_
  rw [ex4Exact_def]
  ring

/-- Second derivative formula `iteratedDeriv 2 ex4Exact ζ = (4 ζ² - 2) exp(-ζ²)`. -/
theorem iteratedDeriv_two_ex4Exact (ζ : ℝ) :
    iteratedDeriv 2 ex4Exact ζ = (4 * ζ ^ 2 - 2) * Real.exp (-ζ ^ 2) :=
  iteratedDeriv_two_of_forall_hasDerivAt hasDerivAt_ex4Exact (hasDerivAt_deriv_ex4Exact_expr ζ)

/-- Pointwise nonlinear Emden–Fowler singular ODE identity satisfied by `ex4Exact` for `0 < ζ`. -/
theorem ex4Exact_ode {ζ : ℝ} (hζ : 0 < ζ) :
    iteratedDeriv 2 ex4Exact ζ + (8 / ζ) * deriv ex4Exact ζ + 18 * ex4Exact ζ =
      -4 * ex4Exact ζ * Real.log (ex4Exact ζ) := by
  have hζ_ne : ζ ≠ 0 := hζ.ne'
  rw [iteratedDeriv_two_ex4Exact, deriv_ex4Exact, ex4Exact_def, Real.log_exp]
  field_simp [hζ_ne]
  ring

/-- `ex4Exact` is a genuine classical solution on `[0, 1]` of the nonlinear logarithmic
Emden–Fowler singular initial value problem. -/
theorem isSingularIVPSolutionOn_ex4Exact :
    IsSingularIVPSolutionOn 8 1 1 0 (fun _ y ↦ 18 * y + 4 * y * Real.log y) (fun _ ↦ 0)
      ex4Exact := by
  refine ⟨zero_lt_one, (continuous_iff_continuousAt.mpr fun w ↦
      (hasDerivAt_ex4Exact w).continuousAt).continuousOn, ?_, ?_⟩
  · refine ⟨ex4Exact_zero, ?_⟩
    simpa using hasDerivAt_ex4Exact 0
  · refine ⟨fun ζ hζ ↦ hζ.1.ne', fun ζ _ ↦ ?_, fun ζ hζ ↦ ?_⟩
    · refine ⟨(hasDerivAt_ex4Exact ζ).differentiableAt, ?_⟩
      rw [show deriv ex4Exact = fun w ↦ -2 * w * Real.exp (-w ^ 2) from funext deriv_ex4Exact]
      exact (hasDerivAt_deriv_ex4Exact_expr ζ).differentiableAt
    · have hode := ex4Exact_ode hζ.1
      rw [singularDiffOp_def]
      linarith

/-! ### Benchmark Model 5: Nonlinear Logarithmic Lane–Emden Singular IVP -/

/-- Exact exponential solution `Y(ζ) = exp(ζ²)` of the nonlinear Lane–Emden singular IVP
`Y''(ζ) + (2 / ζ) Y'(ζ) - 6 Y(ζ) = 4 Y(ζ) log(Y(ζ))` with `Y(0) = 1` and `Y'(0) = 0`. -/
noncomputable def ex5Exact (ζ : ℝ) : ℝ :=
  Real.exp (ζ ^ 2)

theorem ex5Exact_def (ζ : ℝ) : ex5Exact ζ = Real.exp (ζ ^ 2) :=
  rfl

/-- Strict positivity of `ex5Exact`, ensuring `Real.log (ex5Exact ζ)` is evaluated strictly in its
positive domain. -/
theorem ex5Exact_pos (ζ : ℝ) : 0 < ex5Exact ζ :=
  Real.exp_pos (ζ ^ 2)

/-- Initial value `ex5Exact 0 = 1`. -/
@[simp]
theorem ex5Exact_zero : ex5Exact 0 = 1 := by
  simp [ex5Exact_def]

/-- First derivative `HasDerivAt` for `ex5Exact`. -/
theorem hasDerivAt_ex5Exact (ζ : ℝ) : HasDerivAt ex5Exact (2 * ζ * Real.exp (ζ ^ 2)) ζ := by
  have hd_sq : HasDerivAt (fun w : ℝ ↦ w ^ 2) (2 * ζ) ζ := by
    simpa using hasDerivAt_pow 2 ζ
  refine ((Real.hasDerivAt_exp (ζ ^ 2)).comp ζ hd_sq).congr_deriv ?_
  ring

/-- First derivative formula `deriv ex5Exact ζ = 2 ζ exp(ζ²)`. -/
theorem deriv_ex5Exact (ζ : ℝ) : deriv ex5Exact ζ = 2 * ζ * Real.exp (ζ ^ 2) :=
  (hasDerivAt_ex5Exact ζ).deriv

/-- Vanishing initial slope of `ex5Exact` at `ζ = 0`. -/
@[simp]
theorem deriv_ex5Exact_zero : deriv ex5Exact 0 = 0 := by
  simp [deriv_ex5Exact]

private lemma hasDerivAt_deriv_ex5Exact_expr (ζ : ℝ) :
    HasDerivAt (fun w : ℝ ↦ 2 * w * Real.exp (w ^ 2))
      ((4 * ζ ^ 2 + 2) * Real.exp (ζ ^ 2)) ζ := by
  have hd_lin : HasDerivAt (fun w : ℝ ↦ 2 * w) 2 ζ := by
    simpa using (hasDerivAt_id ζ).const_mul (2 : ℝ)
  refine (hd_lin.fun_mul (hasDerivAt_ex5Exact ζ)).congr_deriv ?_
  rw [ex5Exact_def]
  ring

/-- Second derivative formula `iteratedDeriv 2 ex5Exact ζ = (4 ζ² + 2) exp(ζ²)`. -/
theorem iteratedDeriv_two_ex5Exact (ζ : ℝ) :
    iteratedDeriv 2 ex5Exact ζ = (4 * ζ ^ 2 + 2) * Real.exp (ζ ^ 2) :=
  iteratedDeriv_two_of_forall_hasDerivAt hasDerivAt_ex5Exact (hasDerivAt_deriv_ex5Exact_expr ζ)

/-- Pointwise nonlinear Lane–Emden singular ODE identity satisfied by `ex5Exact` for `0 < ζ`. -/
theorem ex5Exact_ode {ζ : ℝ} (hζ : 0 < ζ) :
    iteratedDeriv 2 ex5Exact ζ + (2 / ζ) * deriv ex5Exact ζ - 6 * ex5Exact ζ =
      4 * ex5Exact ζ * Real.log (ex5Exact ζ) := by
  have hζ_ne : ζ ≠ 0 := hζ.ne'
  rw [iteratedDeriv_two_ex5Exact, deriv_ex5Exact, ex5Exact_def, Real.log_exp]
  field_simp [hζ_ne]
  ring

/-- `ex5Exact` is a genuine classical solution on `[0, 1]` of the nonlinear logarithmic
Lane–Emden singular initial value problem. -/
theorem isSingularIVPSolutionOn_ex5Exact :
    IsSingularIVPSolutionOn 2 1 1 0 (fun _ y ↦ -6 * y - 4 * y * Real.log y) (fun _ ↦ 0)
      ex5Exact := by
  refine ⟨zero_lt_one, (continuous_iff_continuousAt.mpr fun w ↦
      (hasDerivAt_ex5Exact w).continuousAt).continuousOn, ?_, ?_⟩
  · refine ⟨ex5Exact_zero, ?_⟩
    simpa using hasDerivAt_ex5Exact 0
  · refine ⟨fun ζ hζ ↦ hζ.1.ne', fun ζ _ ↦ ?_, fun ζ hζ ↦ ?_⟩
    · refine ⟨(hasDerivAt_ex5Exact ζ).differentiableAt, ?_⟩
      rw [show deriv ex5Exact = fun w ↦ 2 * w * Real.exp (w ^ 2) from funext deriv_ex5Exact]
      exact (hasDerivAt_deriv_ex5Exact_expr ζ).differentiableAt
    · have hode := ex5Exact_ode hζ.1
      rw [singularDiffOp_def]
      linarith

end Papers.arxiv_2306_16876
