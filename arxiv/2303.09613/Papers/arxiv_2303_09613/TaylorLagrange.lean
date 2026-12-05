module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. S. C. Prentice, "Stepwise global error
   control in Euler's method using the DP853 triple and the Taylor remainder term",
   arXiv:2303.09613 (v1), https://arxiv.org/abs/2303.09613v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_09613.Defs
public import Mathlib.Analysis.Calculus.Taylor
public import TauCeti.Dynamics.Flow.OfLipschitz

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# First-Order Taylor–Lagrange Remainder and Auxiliary IVP

Formalization of the first-order Taylor–Lagrange representation for scalar autonomous initial value
problems `y'(x) = f (y x)`, the resulting auxiliary differential equation `μ'(x) = g x (μ x)` for
the Taylor–Lagrange intermediate state `μ x`, the exact and linearized `μ`-derivative analysis of
`g`, and the third-order total-derivative stepsize estimator from Prentice (`arXiv:2303.09613v1`),
built on the shared definitions in `Papers.arxiv_2303_09613.Defs`.

## Main declarations

* `Papers.arxiv_2303_09613.taylorLagrangeApprox_eq_add_lagrangeRemainderTerm`,
  `Papers.arxiv_2303_09613.taylorLagrangeApprox_self_eq`: algebraic splitting and initial-point
  evaluation of the first-order Taylor–Lagrange representation.
* `Papers.arxiv_2303_09613.exists_lagrange_remainder_of_autonomous`,
  `Papers.arxiv_2303_09613.exists_lagrange_remainder_of_isAutonomousSolutionOn`,
  `Papers.arxiv_2303_09613.isAutonomousSolutionOn_flowOfLipschitz`,
  `Papers.arxiv_2303_09613.exists_lagrange_remainder_of_flowOfLipschitz`: mean-value existence of
  the Taylor–Lagrange intermediate value for autonomous solutions and globally Lipschitz flows.
* `Papers.arxiv_2303_09613.hasDerivAt_taylorLagrangeApprox`,
  `Papers.arxiv_2303_09613.deriv_mu_eq_auxRhs`,
  `Papers.arxiv_2303_09613.hasDerivAt_taylorLagrangeApprox_of_deriv_eq_auxRhs`: equivalence
  between the autonomous ODE `y' = f ∘ y` for the Taylor–Lagrange representation and the auxiliary
  ODE `μ' = g(x, μ)` via implicit differentiation.
* `Papers.arxiv_2303_09613.auxRhs_sub_auxRhsLinearApprox_eq`,
  `Papers.arxiv_2303_09613.deriv_auxRhs_eq`,
  `Papers.arxiv_2303_09613.deriv_auxRhsLinearApprox_eq`,
  `Papers.arxiv_2303_09613.deriv_auxRhsLinearApprox_at_y0`,
  `Papers.arxiv_2303_09613.tendsto_auxRhs_at_y0`,
  `Papers.arxiv_2303_09613.tendsto_deriv_auxRhs_at_y0_add_inv`: exact linearization residual,
  partial derivative `g_μ(x, μ)`, linearized stiffness approximation, and asymptotic limits as
  `x → x₀`.
* `Papers.arxiv_2303_09613.deriv_comp_of_isSolution`,
  `Papers.arxiv_2303_09613.iteratedDeriv_four_eq_totalDerivThree`,
  `Papers.arxiv_2303_09613.exists_iteratedDeriv_four_eq_totalDerivThree_witness`: total derivative
  operator along orbits of `μ' = g(x, μ)`, its threefold iterate `g'''`, and a concrete witness.
* `Papers.arxiv_2303_09613.initialStepsizeOrder3`,
  `Papers.arxiv_2303_09613.paperInitialStepsizeOrder3`,
  `Papers.arxiv_2303_09613.cappedInitialStepsizeOrder3`,
  `Papers.arxiv_2303_09613.initialStepsizeOrder3_solves_density`,
  `Papers.arxiv_2303_09613.cappedInitialStepsizeOrder3_pos`,
  `Papers.arxiv_2303_09613.cappedInitialStepsizeOrder3_bounds`,
  `Papers.arxiv_2303_09613.cappedInitialStepsizeOrder3_bounds_self`,
  `Papers.arxiv_2303_09613.cappedInitialStepsizeOrder3_auxRhs_bounds`,
  `Papers.arxiv_2303_09613.paperInitialStepsizeOrder3_density_eq_one`,
  `Papers.arxiv_2303_09613.paperInitialStepsizeOrder3_counterexample`: third-order initial
  stepsize and three-way minimum stepsize satisfying the default, stability, and error-density
  bounds.

## Source correspondence

* Section 2.1: `taylorLagrangeApprox_eq_add_lagrangeRemainderTerm`,
  `taylorLagrangeApprox_self_eq`, `exists_lagrange_remainder_of_autonomous`,
  `hasDerivAt_taylorLagrangeApprox`, `deriv_mu_eq_auxRhs`, and
  `hasDerivAt_taylorLagrangeApprox_of_deriv_eq_auxRhs`.
* Section 6 (Stiffness and Stability): `auxRhs_sub_auxRhsLinearApprox_eq`, `deriv_auxRhs_eq`,
  `deriv_auxRhsLinearApprox_eq`, `deriv_auxRhsLinearApprox_at_y0`, `tendsto_auxRhs_at_y0`, and
  `tendsto_deriv_auxRhs_at_y0_add_inv`.
* Section 9.2.2 (Appendix: Initial stepsize): `deriv_comp_of_isSolution`,
  `iteratedDeriv_four_eq_totalDerivThree`,
  `exists_iteratedDeriv_four_eq_totalDerivThree_witness`, `initialStepsizeOrder3`,
  `initialStepsizeOrder3_solves_density`, `cappedInitialStepsizeOrder3`,
  `cappedInitialStepsizeOrder3_bounds`, `cappedInitialStepsizeOrder3_bounds_self`, and
  `cappedInitialStepsizeOrder3_auxRhs_bounds`.

## Formalization notes

* Section 9.2.2: solving `|μ^(iv)(x₁, μ₁) * h₂^3 / (24 * max 1 |μ₁|)| = ε_ρ`
  for `h₂` requires the factor `ε_ρ` in the numerator (`initialStepsizeOrder3`), whereas the
  displayed formula omits `ε_ρ` (`paperInitialStepsizeOrder3`).
  `initialStepsizeOrder3_solves_density` proves the corrected formula attains density `ε_ρ`, and
  `paperInitialStepsizeOrder3_counterexample` exhibits a concrete witness with density `1 ≠ ε_ρ`.
-/

public section

namespace Papers.arxiv_2303_09613

open Filter Set Topology
open scoped NNReal

/-! ### Autonomous ODEs and first-order Taylor–Lagrange remainder -/

/-- The Taylor–Lagrange approximation splits into the initial value `y₀` plus the Lagrange
remainder term. -/
theorem taylorLagrangeApprox_eq_add_lagrangeRemainderTerm (f : ℝ → ℝ) (x₀ y₀ μ x : ℝ) :
    taylorLagrangeApprox f x₀ y₀ μ x = y₀ + lagrangeRemainderTerm f x₀ μ x := rfl

/-- At the initial point `x₀`, the remainder vanishes for every choice of `μ₀`, so the
Taylor–Lagrange approximation recovers `y₀`; this permits the logistical convention `μ₀ = 0`. -/
theorem taylorLagrangeApprox_self_eq (f : ℝ → ℝ) (x₀ y₀ μ₀ : ℝ) :
    taylorLagrangeApprox f x₀ y₀ μ₀ x₀ = y₀ := by
  simp

/-- Existence of a Taylor–Lagrange intermediate value `y ξ` with `ξ ∈ Set.Ioo x₀ x` for any
function `y` continuous on `Set.Icc x₀ x` satisfying `y' = f ∘ y` on `Set.Ioo x₀ x`. -/
theorem exists_lagrange_remainder_of_autonomous {f y : ℝ → ℝ} {x₀ x : ℝ} (hx : x₀ < x)
    (hcont : ContinuousOn y (Set.Icc x₀ x))
    (hderiv : ∀ t ∈ Set.Ioo x₀ x, HasDerivAt y (f (y t)) t) :
    ∃ ξ ∈ Set.Ioo x₀ x, y x = taylorLagrangeApprox f x₀ (y x₀) (y ξ) x := by
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope y (fun t ↦ f (y t)) hx hcont hderiv
  refine ⟨ξ, hξ, ?_⟩
  have hxne : x - x₀ ≠ 0 := sub_ne_zero.mpr hx.ne'
  rw [taylorLagrangeApprox_apply, hslope, div_mul_cancel₀ _ hxne]
  ring

/-- Existence of a Taylor–Lagrange intermediate value for any solution `y` in the sense of
`IsAutonomousSolutionOn f y (Set.Icc x₀ x)`. -/
theorem exists_lagrange_remainder_of_isAutonomousSolutionOn {f y : ℝ → ℝ} {x₀ x : ℝ}
    (hx : x₀ < x) (hsol : IsAutonomousSolutionOn f y (Set.Icc x₀ x)) :
    ∃ ξ ∈ Set.Ioo x₀ x, y x = taylorLagrangeApprox f x₀ (y x₀) (y ξ) x := by
  have hcont : ContinuousOn y (Set.Icc x₀ x) := fun t ht ↦ (hsol t ht).continuousWithinAt
  have hderiv : ∀ t ∈ Set.Ioo x₀ x, HasDerivAt y (f (y t)) t := fun t ht ↦
    (hsol t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  exact exists_lagrange_remainder_of_autonomous hx hcont hderiv

/-- Shifted orbits `t ↦ flowOfLipschitz f hf (t - x₀) y₀` of a globally Lipschitz scalar vector
field satisfy `IsAutonomousSolutionOn` on every set `s ⊆ ℝ`. -/
theorem isAutonomousSolutionOn_flowOfLipschitz {f : ℝ → ℝ} {K : ℝ≥0}
    (hf : LipschitzWith K f) (x₀ y₀ : ℝ) (s : Set ℝ) :
    IsAutonomousSolutionOn f (fun t ↦ TauCeti.flowOfLipschitz f hf (t - x₀) y₀) s := by
  intro t _
  have hfl := TauCeti.hasDerivAt_flowOfLipschitz hf y₀ (t - x₀)
  have hsub : HasDerivAt (fun r : ℝ ↦ r - x₀) 1 t := (hasDerivAt_id t).sub_const x₀
  have hc : HasDerivAt ((fun r : ℝ ↦ TauCeti.flowOfLipschitz f hf r y₀) ∘ fun r ↦ r - x₀)
      (f (TauCeti.flowOfLipschitz f hf (t - x₀) y₀) * 1) t := hfl.comp t hsub
  have hd : HasDerivAt (fun r : ℝ ↦ TauCeti.flowOfLipschitz f hf (r - x₀) y₀)
      (f (TauCeti.flowOfLipschitz f hf (t - x₀) y₀)) t := by
    simpa only [Function.comp_def, mul_one] using hc
  exact hd.hasDerivWithinAt

/-- Every orbit of a globally Lipschitz scalar vector field `f` admits a Taylor–Lagrange
intermediate value `ξ ∈ Set.Ioo x₀ x` representing `flowOfLipschitz f hf (x - x₀) y₀` via
`taylorLagrangeApprox`. -/
theorem exists_lagrange_remainder_of_flowOfLipschitz {f : ℝ → ℝ} {K : ℝ≥0}
    (hf : LipschitzWith K f) (y₀ : ℝ) {x₀ x : ℝ} (hx : x₀ < x) :
    ∃ ξ ∈ Set.Ioo x₀ x,
      TauCeti.flowOfLipschitz f hf (x - x₀) y₀ =
        taylorLagrangeApprox f x₀ y₀ (TauCeti.flowOfLipschitz f hf (ξ - x₀) y₀) x := by
  have hsol := isAutonomousSolutionOn_flowOfLipschitz hf x₀ y₀ (Set.Icc x₀ x)
  have hyx₀ : TauCeti.flowOfLipschitz f hf (x₀ - x₀) y₀ = y₀ := by simp
  simpa only [hyx₀] using exists_lagrange_remainder_of_isAutonomousSolutionOn hx hsol

/-! ### Auxiliary IVP and implicit differentiation -/

/-- Differentiation of the Taylor–Lagrange representation `t ↦ taylorLagrangeApprox f x₀ y₀ (μ t) t`
with respect to `t`. -/
theorem hasDerivAt_taylorLagrangeApprox {f μ : ℝ → ℝ} {x₀ y₀ μ' f'μ x : ℝ}
    (hμ : HasDerivAt μ μ' x) (hf : HasDerivAt f f'μ (μ x)) :
    HasDerivAt (fun t ↦ taylorLagrangeApprox f x₀ y₀ (μ t) t)
      (f (μ x) + f'μ * (x - x₀) * μ') x := by
  have hcomp : HasDerivAt (fun t ↦ f (μ t)) (f'μ * μ') x := hf.comp x hμ
  have hlin : HasDerivAt (fun t : ℝ ↦ t - x₀) 1 x := (hasDerivAt_id x).sub_const x₀
  have hmul : HasDerivAt (fun t ↦ f (μ t) * (t - x₀))
      ((f'μ * μ') * (x - x₀) + f (μ x) * 1) x := hcomp.mul hlin
  have hadd : HasDerivAt (fun t ↦ y₀ + f (μ t) * (t - x₀))
      (f (μ x) + f'μ * (x - x₀) * μ') x := by
    convert hmul.const_add y₀ using 1
    ring
  simpa only [taylorLagrangeApprox_apply] using hadd

/-- Implicit differentiation yields the auxiliary ODE `μ' = auxRhs f x₀ y₀ x (μ x)` whenever
`y t = taylorLagrangeApprox f x₀ y₀ (μ t) t` on a neighborhood of `x ≠ x₀`, `y' = f ∘ y` at `x`,
and `f'(μ x) ≠ 0`. -/
theorem deriv_mu_eq_auxRhs {f y μ : ℝ → ℝ} {x₀ y₀ μ' f'μ x : ℝ}
    (heq : y =ᶠ[𝓝 x] fun t ↦ taylorLagrangeApprox f x₀ y₀ (μ t) t)
    (hy : HasDerivAt y (f (y x)) x) (hμ : HasDerivAt μ μ' x) (hf : HasDerivAt f f'μ (μ x))
    (hf' : f'μ ≠ 0) (hx : x ≠ x₀) :
    μ' = auxRhs f x₀ y₀ x (μ x) := by
  have htaylor : HasDerivAt y (f (μ x) + f'μ * (x - x₀) * μ') x :=
    (hasDerivAt_taylorLagrangeApprox hμ hf).congr_of_eventuallyEq heq
  have huniq : f (y x) = f (μ x) + f'μ * (x - x₀) * μ' := hy.unique htaylor
  have hyx : y x = y₀ + f (μ x) * (x - x₀) := by
    simpa [taylorLagrangeApprox_apply] using heq.eq_of_nhds
  have hderiv : deriv f (μ x) = f'μ := hf.deriv
  have hden : f'μ * (x - x₀) ≠ 0 := mul_ne_zero hf' (sub_ne_zero.mpr hx)
  rw [hyx] at huniq
  rw [auxRhs_apply, hderiv]
  field_simp [hden]
  linarith

/-- Converse implicit differentiation: if `μ` solves the auxiliary ODE `μ' = auxRhs f x₀ y₀ x (μ x)`
at `x ≠ x₀` with `f'(μ x) ≠ 0`, then `t ↦ taylorLagrangeApprox f x₀ y₀ (μ t) t` satisfies the
autonomous ODE `y' = f ∘ y` at `x`. -/
theorem hasDerivAt_taylorLagrangeApprox_of_deriv_eq_auxRhs {f μ : ℝ → ℝ} {x₀ y₀ f'μ x : ℝ}
    (hμ : HasDerivAt μ (auxRhs f x₀ y₀ x (μ x)) x) (hf : HasDerivAt f f'μ (μ x))
    (hf' : f'μ ≠ 0) (hx : x ≠ x₀) :
    HasDerivAt (fun t ↦ taylorLagrangeApprox f x₀ y₀ (μ t) t)
      (f (taylorLagrangeApprox f x₀ y₀ (μ x) x)) x := by
  have h1 := hasDerivAt_taylorLagrangeApprox (x₀ := x₀) (y₀ := y₀) hμ hf
  have hderiv : deriv f (μ x) = f'μ := hf.deriv
  have hden : f'μ * (x - x₀) ≠ 0 := mul_ne_zero hf' (sub_ne_zero.mpr hx)
  convert h1 using 1
  rw [taylorLagrangeApprox_apply, auxRhs_apply, hderiv]
  field_simp [hden]
  ring

/-! ### Exact and linearized `μ`-derivative `g_μ` -/

/-- Exact linearization identity relating `auxRhs` and `auxRhsLinearApprox` at `x ≠ x₀`: their
difference is the combined first-order Taylor error of `f` about `y₀` divided by
`deriv f μ * (x - x₀)`. -/
theorem auxRhs_sub_auxRhsLinearApprox_eq {f : ℝ → ℝ} {x₀ y₀ x μ : ℝ} (hx : x ≠ x₀) :
    auxRhs f x₀ y₀ x μ - auxRhsLinearApprox f x₀ y₀ x μ =
      (f (y₀ + f μ * (x - x₀)) - f μ - deriv f y₀ * (f μ * (x - x₀) + (y₀ - μ))) /
        (deriv f μ * (x - x₀)) := by
  have hxne : x - x₀ ≠ 0 := sub_ne_zero.mpr hx
  by_cases hf' : deriv f μ = 0
  · simp [auxRhs_apply, auxRhsLinearApprox_apply, hf']
  · simp only [auxRhs_apply, auxRhsLinearApprox_apply]
    field_simp [hf', hxne]

/-- Exact formula for the partial derivative of `auxRhs f x₀ y₀ x` with respect to `μ`. -/
theorem deriv_auxRhs_eq {f : ℝ → ℝ} {x₀ y₀ x μ : ℝ} (hx : x ≠ x₀)
    (hfμ : DifferentiableAt ℝ f μ)
    (hfc : DifferentiableAt ℝ f (y₀ + f μ * (x - x₀)))
    (hf'μ : DifferentiableAt ℝ (deriv f) μ) (hf'_ne : deriv f μ ≠ 0) :
    deriv (auxRhs f x₀ y₀ x) μ =
      deriv f (y₀ + f μ * (x - x₀)) - 1 / (x - x₀) -
        (deriv (deriv f) μ / deriv f μ) * auxRhs f x₀ y₀ x μ := by
  have hinner : HasDerivAt (fun m ↦ y₀ + f m * (x - x₀)) (deriv f μ * (x - x₀)) μ :=
    (hfμ.hasDerivAt.mul_const (x - x₀)).const_add y₀
  have hcomp : HasDerivAt (fun m ↦ f (y₀ + f m * (x - x₀)))
      (deriv f (y₀ + f μ * (x - x₀)) * (deriv f μ * (x - x₀))) μ :=
    hfc.hasDerivAt.comp μ hinner
  have hnum : HasDerivAt (fun m ↦ f (y₀ + f m * (x - x₀)) - f m)
      (deriv f (y₀ + f μ * (x - x₀)) * (deriv f μ * (x - x₀)) - deriv f μ) μ :=
    hcomp.sub hfμ.hasDerivAt
  have hden : HasDerivAt (fun m ↦ deriv f m * (x - x₀))
      (deriv (deriv f) μ * (x - x₀)) μ :=
    hf'μ.hasDerivAt.mul_const (x - x₀)
  have hxne : x - x₀ ≠ 0 := sub_ne_zero.mpr hx
  have hden_ne : deriv f μ * (x - x₀) ≠ 0 := mul_ne_zero hf'_ne hxne
  have hdiv : HasDerivAt (auxRhs f x₀ y₀ x)
      (((deriv f (y₀ + f μ * (x - x₀)) * (deriv f μ * (x - x₀)) - deriv f μ) *
          (deriv f μ * (x - x₀)) -
        (f (y₀ + f μ * (x - x₀)) - f μ) * (deriv (deriv f) μ * (x - x₀))) /
          (deriv f μ * (x - x₀)) ^ 2) μ :=
    hnum.div hden hden_ne
  rw [hdiv.deriv, auxRhs_apply]
  field_simp [hf'_ne, hxne]

/-- Exact `μ`-derivative of the linearized right-hand side `auxRhsLinearApprox`. -/
theorem deriv_auxRhsLinearApprox_eq {f : ℝ → ℝ} {x₀ y₀ x μ : ℝ} (hx : x ≠ x₀)
    (hfμ : DifferentiableAt ℝ f μ) (hf'μ : DifferentiableAt ℝ (deriv f) μ)
    (hf'_ne : deriv f μ ≠ 0) :
    deriv (auxRhsLinearApprox f x₀ y₀ x) μ =
      -(deriv f y₀ * deriv (deriv f) μ / (deriv f μ) ^ 2) * (f μ + (y₀ - μ) / (x - x₀)) +
        (deriv f y₀ / deriv f μ) * (deriv f μ - 1 / (x - x₀)) := by
  have h1 : HasDerivAt (fun m ↦ deriv f y₀ / deriv f m)
      ((0 * deriv f μ - deriv f y₀ * deriv (deriv f) μ) / (deriv f μ) ^ 2) μ :=
    (hasDerivAt_const μ (deriv f y₀)).div hf'μ.hasDerivAt hf'_ne
  have h2 : HasDerivAt (fun m ↦ f m + (y₀ - m) / (x - x₀))
      (deriv f μ + (0 - 1) / (x - x₀)) μ :=
    hfμ.hasDerivAt.add (((hasDerivAt_const μ y₀).sub (hasDerivAt_id μ)).div_const (x - x₀))
  have hmul : HasDerivAt (auxRhsLinearApprox f x₀ y₀ x)
      (((0 * deriv f μ - deriv f y₀ * deriv (deriv f) μ) / (deriv f μ) ^ 2) *
          (f μ + (y₀ - μ) / (x - x₀)) +
        (deriv f y₀ / deriv f μ) * (deriv f μ + (0 - 1) / (x - x₀))) μ :=
    h1.mul h2
  have hxne : x - x₀ ≠ 0 := sub_ne_zero.mpr hx
  rw [hmul.deriv]
  field_simp [hf'_ne, hxne]
  ring

/-- Evaluation of the linearized `μ`-derivative at `μ = y₀`. -/
theorem deriv_auxRhsLinearApprox_at_y0 {f : ℝ → ℝ} {x₀ y₀ x : ℝ} (hx : x ≠ x₀)
    (hfy₀ : DifferentiableAt ℝ f y₀) (hf'y₀ : DifferentiableAt ℝ (deriv f) y₀)
    (hf'_ne : deriv f y₀ ≠ 0) :
    deriv (auxRhsLinearApprox f x₀ y₀ x) y₀ =
      -(deriv (deriv f) y₀ * f y₀ / deriv f y₀) + deriv f y₀ - 1 / (x - x₀) := by
  rw [deriv_auxRhsLinearApprox_eq hx hfy₀ hf'y₀ hf'_ne]
  have hxne : x - x₀ ≠ 0 := sub_ne_zero.mpr hx
  field_simp [hf'_ne, hxne]
  ring

/-- Limit of `auxRhs f x₀ y₀ x y₀` as `x → x₀` along `x ≠ x₀`, recovering `f y₀` whenever `f` is
differentiable at `y₀` with `deriv f y₀ ≠ 0`. -/
theorem tendsto_auxRhs_at_y0 {f : ℝ → ℝ} (x₀ : ℝ) {y₀ : ℝ}
    (hf : DifferentiableAt ℝ f y₀) (hf' : deriv f y₀ ≠ 0) :
    Tendsto (fun x ↦ auxRhs f x₀ y₀ x y₀) (𝓝[≠] x₀) (𝓝 (f y₀)) := by
  let φ : ℝ → ℝ := fun x ↦ f (y₀ + f y₀ * (x - x₀))
  have hφ : HasDerivAt φ (deriv f y₀ * f y₀) x₀ := by
    have hinner : HasDerivAt (fun x ↦ y₀ + f y₀ * (x - x₀)) (f y₀) x₀ := by
      simpa using (((hasDerivAt_id x₀).sub_const x₀).const_mul (f y₀)).const_add y₀
    have hf0 : HasDerivAt f (deriv f y₀) (y₀ + f y₀ * (x₀ - x₀)) := by
      simpa using hf.hasDerivAt
    exact hf0.comp x₀ hinner
  have hlim : Tendsto (fun x ↦ slope φ x₀ x / deriv f y₀) (𝓝[≠] x₀)
      (𝓝 (deriv f y₀ * f y₀ / deriv f y₀)) := hφ.tendsto_slope.div_const (deriv f y₀)
  have hlim' : Tendsto (fun x ↦ slope φ x₀ x / deriv f y₀) (𝓝[≠] x₀) (𝓝 (f y₀)) := by
    simpa [mul_div_cancel_left₀ _ hf'] using hlim
  refine hlim'.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with x (hx : x ≠ x₀)
  have hxne : x - x₀ ≠ 0 := sub_ne_zero.mpr hx
  simp only [auxRhs_apply, slope_def_field, φ]
  simp only [sub_self, mul_zero, add_zero]
  field_simp [hf', hxne]

/-- Asymptotic limit of the exact `μ`-derivative `deriv (auxRhs f x₀ y₀ x) y₀ + 1 / (x - x₀)` as
`x → x₀`, matching the constant term of `deriv_auxRhsLinearApprox_at_y0`. -/
theorem tendsto_deriv_auxRhs_at_y0_add_inv {f : ℝ → ℝ} {x₀ y₀ : ℝ}
    (hf : ContDiffAt ℝ 2 f y₀) (hf' : deriv f y₀ ≠ 0) :
    Tendsto (fun x ↦ deriv (auxRhs f x₀ y₀ x) y₀ + 1 / (x - x₀))
      (𝓝[≠] x₀)
      (𝓝 (deriv f y₀ - deriv (deriv f) y₀ * f y₀ / deriv f y₀)) := by
  have hf_diff : DifferentiableAt ℝ f y₀ := hf.differentiableAt (by simp)
  have hf_c1 : ContDiffAt ℝ 1 (deriv f) y₀ := hf.derivWithin (m := 1) (by norm_num)
  have hf'_cont : ContinuousAt (deriv f) y₀ := hf_c1.continuousAt
  have hf'_diff : DifferentiableAt ℝ (deriv f) y₀ := hf_c1.differentiableAt (by simp)
  have htend_arg : Tendsto (fun x ↦ y₀ + f y₀ * (x - x₀)) (𝓝 x₀) (𝓝 y₀) := by
    have hcont : Continuous fun x ↦ y₀ + f y₀ * (x - x₀) := by fun_prop
    simpa [ContinuousAt] using hcont.continuousAt (x := x₀)
  have hdiff_ev : ∀ᶠ x in 𝓝[≠] x₀, DifferentiableAt ℝ f (y₀ + f y₀ * (x - x₀)) := by
    have hmem := htend_arg.eventually (hf.eventually (by simp))
    exact (hmem.filter_mono nhdsWithin_le_nhds).mono fun x hx ↦ hx.differentiableAt (by simp)
  have hcongr : (fun x ↦ deriv (auxRhs f x₀ y₀ x) y₀ + 1 / (x - x₀)) =ᶠ[𝓝[≠] x₀]
      fun x ↦ deriv f (y₀ + f y₀ * (x - x₀)) -
        (deriv (deriv f) y₀ / deriv f y₀) * auxRhs f x₀ y₀ x y₀ := by
    filter_upwards [eventually_mem_nhdsWithin, hdiff_ev] with x hxne hfc
    have h := deriv_auxRhs_eq hxne hf_diff hfc hf'_diff hf'
    linarith
  refine Tendsto.congr' hcongr.symm ?_
  have hterm1 : Tendsto (fun x ↦ deriv f (y₀ + f y₀ * (x - x₀))) (𝓝[≠] x₀)
      (𝓝 (deriv f y₀)) :=
    (hf'_cont.tendsto.comp htend_arg).mono_left nhdsWithin_le_nhds
  have hterm2 : Tendsto (fun x ↦ (deriv (deriv f) y₀ / deriv f y₀) * auxRhs f x₀ y₀ x y₀)
      (𝓝[≠] x₀) (𝓝 (deriv (deriv f) y₀ * f y₀ / deriv f y₀)) := by
    have hmul := (tendsto_auxRhs_at_y0 x₀ hf_diff hf').const_mul (deriv (deriv f) y₀ / deriv f y₀)
    simpa [div_mul_eq_mul_div] using hmul
  exact hterm1.sub hterm2

/-! ### Total derivative operator `D_g`, `g'''`, and initial stepsize -/

/-- Chain rule along a solution of `μ' = g(x, μ)`: if `φ` is jointly differentiable at
`(x, μ x)` and `μ` has derivative `g x (μ x)` at `x`, then `t ↦ φ t (μ t)` has derivative
`totalDerivOp g φ x (μ x)` at `x`. -/
theorem deriv_comp_of_isSolution {g φ : ℝ → ℝ → ℝ} {μ : ℝ → ℝ} {x : ℝ}
    (hφ : DifferentiableAt ℝ (Function.uncurry φ) (x, μ x))
    (hμ : HasDerivAt μ (g x (μ x)) x) :
    HasDerivAt (fun t ↦ φ t (μ t)) (totalDerivOp g φ x (μ x)) x := by
  let F : ℝ × ℝ → ℝ := Function.uncurry φ
  have hF : HasFDerivAt F (fderiv ℝ F (x, μ x)) (x, μ x) := hφ.hasFDerivAt
  have hpair : HasDerivAt (fun t ↦ (t, μ t)) (1, g x (μ x)) x :=
    HasDerivAt.prodMk (hasDerivAt_id x) hμ
  have hcomp : HasDerivAt (fun t ↦ φ t (μ t)) (fderiv ℝ F (x, μ x) (1, g x (μ x))) x := by
    simpa only [Function.comp_def, F, Function.uncurry_apply_pair] using
      hF.comp_hasDerivAt x hpair
  have hxpart : deriv (fun t ↦ φ t (μ x)) x = fderiv ℝ F (x, μ x) (1, 0) := by
    have h1 := hF.comp_hasDerivAt x
      (HasDerivAt.prodMk (hasDerivAt_id x) (hasDerivAt_const x (μ x)))
    simpa only [Function.comp_def, F, Function.uncurry_apply_pair, id_eq] using h1.deriv
  have hmpart : deriv (fun m ↦ φ x m) (μ x) = fderiv ℝ F (x, μ x) (0, 1) := by
    have h2 := hF.comp_hasDerivAt (μ x)
      (HasDerivAt.prodMk (hasDerivAt_const (μ x) x) (hasDerivAt_id (μ x)))
    simpa only [Function.comp_def, F, Function.uncurry_apply_pair, id_eq] using h2.deriv
  have hvec : ((1 : ℝ), g x (μ x)) = ((1 : ℝ), 0) + g x (μ x) • ((0 : ℝ), 1) := by
    ext <;> simp
  have hlin : fderiv ℝ F (x, μ x) (1, g x (μ x)) = totalDerivOp g φ x (μ x) := by
    rw [hvec, map_add, map_smul, smul_eq_mul, totalDerivOp_apply, hxpart, hmpart]
  rwa [hlin] at hcomp

/-- Fourfold differentiation along a local solution `μ' = g(x, μ)` identifies `μ^(iv)` with
`totalDerivThree g x (μ x)` under joint differentiability of `g`, `D_g g`, and `D_g^2 g`. -/
theorem iteratedDeriv_four_eq_totalDerivThree {g : ℝ → ℝ → ℝ} {μ : ℝ → ℝ} {x : ℝ}
    (hμ : ∀ᶠ t in 𝓝 x, HasDerivAt μ (g t (μ t)) t)
    (hg₁ : ∀ᶠ t in 𝓝 x, DifferentiableAt ℝ (Function.uncurry g) (t, μ t))
    (hg₂ : ∀ᶠ t in 𝓝 x, DifferentiableAt ℝ (Function.uncurry (totalDerivOp g g)) (t, μ t))
    (hg₃ : DifferentiableAt ℝ (Function.uncurry (totalDerivOp g (totalDerivOp g g))) (x, μ x)) :
    iteratedDeriv 4 μ x = totalDerivThree g x (μ x) := by
  have h1 : iteratedDeriv 1 μ =ᶠ[𝓝 x] fun t ↦ g t (μ t) := by
    rw [iteratedDeriv_one]
    filter_upwards [hμ] with t ht
    exact ht.deriv
  have h2 : iteratedDeriv 2 μ =ᶠ[𝓝 x] fun t ↦ totalDerivOp g g t (μ t) := by
    filter_upwards [h1.eventually_nhds, hg₁, hμ] with t h1t hg1t hμt
    rw [iteratedDeriv_succ, Filter.EventuallyEq.deriv_eq h1t,
      (deriv_comp_of_isSolution hg1t hμt).deriv]
  have h3 : iteratedDeriv 3 μ =ᶠ[𝓝 x] fun t ↦ totalDerivOp g (totalDerivOp g g) t (μ t) := by
    filter_upwards [h2.eventually_nhds, hg₂, hμ] with t h2t hg2t hμt
    rw [iteratedDeriv_succ, Filter.EventuallyEq.deriv_eq h2t,
      (deriv_comp_of_isSolution hg2t hμt).deriv]
  rw [iteratedDeriv_succ, h3.deriv_eq,
    (deriv_comp_of_isSolution hg₃ hμ.self_of_nhds).deriv, totalDerivThree_apply]

/-- Repaired third-order initial stepsize `(24 * epsRho * max 1 |mu1| / |g3|) ^ (1 / 3)` solving
`|g3 * h₂^3 / (24 * max 1 |mu1|)| = epsRho`. -/
@[expose] noncomputable def initialStepsizeOrder3 (epsRho mu1 g3 : ℝ) : ℝ :=
  (24 * epsRho * max 1 |mu1| / |g3|) ^ ((1 : ℝ) / 3)

theorem initialStepsizeOrder3_def (epsRho mu1 g3 : ℝ) :
    initialStepsizeOrder3 epsRho mu1 g3 = (24 * epsRho * max 1 |mu1| / |g3|) ^ ((1 : ℝ) / 3) := rfl

@[simp, grind =]
theorem initialStepsizeOrder3_apply (epsRho mu1 g3 : ℝ) :
    initialStepsizeOrder3 epsRho mu1 g3 = (24 * epsRho * max 1 |mu1| / |g3|) ^ ((1 : ℝ) / 3) := rfl

/-- Unscaled third-order initial stepsize formula `(24 * max 1 |mu1| / |g3|) ^ (1 / 3)` without
the `epsRho` factor. -/
@[expose] noncomputable def paperInitialStepsizeOrder3 (mu1 g3 : ℝ) : ℝ :=
  (24 * max 1 |mu1| / |g3|) ^ ((1 : ℝ) / 3)

theorem paperInitialStepsizeOrder3_def (mu1 g3 : ℝ) :
    paperInitialStepsizeOrder3 mu1 g3 = (24 * max 1 |mu1| / |g3|) ^ ((1 : ℝ) / 3) := rfl

@[simp, grind =]
theorem paperInitialStepsizeOrder3_apply (mu1 g3 : ℝ) :
    paperInitialStepsizeOrder3 mu1 g3 = (24 * max 1 |mu1| / |g3|) ^ ((1 : ℝ) / 3) := rfl

/-- The repaired initial stepsize `initialStepsizeOrder3 epsRho mu1 g3` achieves the prescribed
local error density `epsRho` whenever `0 < epsRho` and `g3 ≠ 0`. -/
theorem initialStepsizeOrder3_solves_density {epsRho mu1 g3 : ℝ} (heps : 0 < epsRho)
    (hg3 : g3 ≠ 0) :
    |g3 * (initialStepsizeOrder3 epsRho mu1 g3) ^ 3 / (24 * max 1 |mu1|)| = epsRho := by
  have hmax : 0 < max 1 |mu1| := lt_of_lt_of_le zero_lt_one (le_max_left 1 |mu1|)
  have hg3_pos : 0 < |g3| := abs_pos.mpr hg3
  have ha : 0 ≤ 24 * epsRho * max 1 |mu1| / |g3| := by positivity
  have hcube : (initialStepsizeOrder3 epsRho mu1 g3) ^ 3 = 24 * epsRho * max 1 |mu1| / |g3| := by
    rw [initialStepsizeOrder3_apply, ← Real.rpow_natCast _ 3, ← Real.rpow_mul ha]
    norm_num
  rw [hcube, abs_div, abs_mul, abs_of_pos (by positivity : 0 < 24 * max 1 |mu1|)]
  have hmul : |g3| * (24 * epsRho * max 1 |mu1| / |g3|) = 24 * epsRho * max 1 |mu1| := by
    field_simp [hg3_pos.ne']
  rw [abs_of_nonneg ha, hmul]
  have hmax_ne : max 1 |mu1| ≠ 0 := hmax.ne'
  field_simp [hmax_ne]

/-- For every nonzero `g3` and every `mu1`, the unscaled initial stepsize formula
`paperInitialStepsizeOrder3 mu1 g3` yields local error density equal to `1`. -/
theorem paperInitialStepsizeOrder3_density_eq_one {mu1 g3 : ℝ} (hg3 : g3 ≠ 0) :
    |g3 * (paperInitialStepsizeOrder3 mu1 g3) ^ 3 / (24 * max 1 |mu1|)| = 1 := by
  simpa only [paperInitialStepsizeOrder3_apply, initialStepsizeOrder3_apply, mul_one] using
    initialStepsizeOrder3_solves_density (epsRho := 1) (mu1 := mu1) (g3 := g3) zero_lt_one hg3

/-- Concrete witness showing that the unscaled formula `paperInitialStepsizeOrder3` yields local
error density `1 ≠ epsRho` (here `mu1 = 2`, `g3 = 2 / 5`, `epsRho = 10⁻¹⁰`). -/
theorem paperInitialStepsizeOrder3_counterexample :
    let mu1 : ℝ := 2
    let g3 : ℝ := 2 / 5
    let epsRho : ℝ := (10 : ℝ) ^ (-10 : ℤ)
    0 < epsRho ∧ g3 ≠ 0 ∧
      |g3 * (paperInitialStepsizeOrder3 mu1 g3) ^ 3 / (24 * max 1 |mu1|)| = 1 ∧
      |g3 * (paperInitialStepsizeOrder3 mu1 g3) ^ 3 / (24 * max 1 |mu1|)| ≠ epsRho := by
  intro mu1 g3 epsRho
  have h1 : 0 < epsRho := by norm_num [epsRho]
  have h2 : g3 ≠ 0 := by norm_num [g3]
  have hdens : |g3 * (paperInitialStepsizeOrder3 mu1 g3) ^ 3 / (24 * max 1 |mu1|)| = 1 :=
    paperInitialStepsizeOrder3_density_eq_one h2
  refine ⟨h1, h2, hdens, ?_⟩
  rw [hdens]
  norm_num [epsRho]

/-- Three-way minimum initial stepsize
`min h₂^D (min (c / |g_μ|) (initialStepsizeOrder3 ε_ρ μ₁ g'''))` enforcing the default stepsize
cap `h₂^D`, stability threshold `c / |g_μ|`, and third-order local error density bound `ε_ρ`. -/
@[expose] noncomputable def cappedInitialStepsizeOrder3 (h2D c gMu epsRho mu1 g3 : ℝ) : ℝ :=
  min h2D (min (c / |gMu|) (initialStepsizeOrder3 epsRho mu1 g3))

theorem cappedInitialStepsizeOrder3_def (h2D c gMu epsRho mu1 g3 : ℝ) :
    cappedInitialStepsizeOrder3 h2D c gMu epsRho mu1 g3 =
      min h2D (min (c / |gMu|) (initialStepsizeOrder3 epsRho mu1 g3)) := rfl

@[simp, grind =]
theorem cappedInitialStepsizeOrder3_apply (h2D c gMu epsRho mu1 g3 : ℝ) :
    cappedInitialStepsizeOrder3 h2D c gMu epsRho mu1 g3 =
      min h2D (min (c / |gMu|) (initialStepsizeOrder3 epsRho mu1 g3)) := rfl

/-- Positivity of the three-way minimum initial stepsize `cappedInitialStepsizeOrder3` when
`0 < h₂^D`, `0 < c`, `g_μ ≠ 0`, `0 < ε_ρ`, and `g''' ≠ 0`. -/
theorem cappedInitialStepsizeOrder3_pos {h2D c gMu epsRho mu1 g3 : ℝ} (hh2D : 0 < h2D)
    (hc : 0 < c) (hgMu : gMu ≠ 0) (heps : 0 < epsRho) (hg3 : g3 ≠ 0) :
    0 < cappedInitialStepsizeOrder3 h2D c gMu epsRho mu1 g3 := by
  have hmax : 0 < max 1 |mu1| := lt_of_lt_of_le zero_lt_one (le_max_left 1 |mu1|)
  have hg3_pos : 0 < |g3| := abs_pos.mpr hg3
  have hstab : 0 < c / |gMu| := div_pos hc (abs_pos.mpr hgMu)
  have hord : 0 < initialStepsizeOrder3 epsRho mu1 g3 := by
    rw [initialStepsizeOrder3_apply]
    exact Real.rpow_pos_of_pos (by positivity) _
  rw [cappedInitialStepsizeOrder3_apply]
  exact lt_min hh2D (lt_min hstab hord)

/-- Simultaneous default, stability, and error-density bounds for any nonnegative stepsize
`h ≤ cappedInitialStepsizeOrder3 h₂^D c g_μ ε_ρ μ₁ g'''`: `h ≤ h₂^D`, `h * |g_μ| ≤ c`, and
`|g''' * h^3 / (24 * max 1 |μ₁|)| ≤ ε_ρ`. -/
theorem cappedInitialStepsizeOrder3_bounds {h2D c gMu epsRho mu1 g3 : ℝ} (h : ℝ) (hh0 : 0 ≤ h)
    (hh : h ≤ cappedInitialStepsizeOrder3 h2D c gMu epsRho mu1 g3) (hgMu : gMu ≠ 0)
    (heps : 0 < epsRho) (hg3 : g3 ≠ 0) :
    h ≤ h2D ∧ h * |gMu| ≤ c ∧ |g3 * h ^ 3 / (24 * max 1 |mu1|)| ≤ epsRho := by
  rw [cappedInitialStepsizeOrder3_apply] at hh
  have hh2D : h ≤ h2D := hh.trans (min_le_left _ _)
  have hmin2 : h ≤ min (c / |gMu|) (initialStepsizeOrder3 epsRho mu1 g3) :=
    hh.trans (min_le_right _ _)
  have hstab : h * |gMu| ≤ c :=
    (le_div_iff₀ (abs_pos.mpr hgMu)).mp (hmin2.trans (min_le_left _ _))
  have hord : h ≤ initialStepsizeOrder3 epsRho mu1 g3 := hmin2.trans (min_le_right _ _)
  have hpow : h ^ 3 ≤ (initialStepsizeOrder3 epsRho mu1 g3) ^ 3 :=
    pow_le_pow_left₀ hh0 hord 3
  have hmax : 0 < max 1 |mu1| := lt_of_lt_of_le zero_lt_one (le_max_left 1 |mu1|)
  have hdens : |g3 * h ^ 3 / (24 * max 1 |mu1|)| ≤ epsRho := by
    rw [abs_div, abs_mul, abs_of_nonneg (pow_nonneg hh0 3),
      abs_of_pos (by positivity : 0 < 24 * max 1 |mu1|)]
    calc
      |g3| * h ^ 3 / (24 * max 1 |mu1|)
          ≤ |g3| * (initialStepsizeOrder3 epsRho mu1 g3) ^ 3 / (24 * max 1 |mu1|) := by gcongr
      _ = |g3 * (initialStepsizeOrder3 epsRho mu1 g3) ^ 3 / (24 * max 1 |mu1|)| := by
        have hnonneg : 0 ≤ initialStepsizeOrder3 epsRho mu1 g3 := by
          rw [initialStepsizeOrder3_apply]
          exact Real.rpow_nonneg (by positivity) _
        rw [abs_div, abs_mul, abs_of_nonneg (pow_nonneg hnonneg 3),
          abs_of_pos (by positivity : 0 < 24 * max 1 |mu1|)]
      _ = epsRho := initialStepsizeOrder3_solves_density heps hg3
  exact ⟨hh2D, hstab, hdens⟩

/-- Direct instantiation of `cappedInitialStepsizeOrder3_bounds` at
`h := cappedInitialStepsizeOrder3 h2D c gMu epsRho mu1 g3`. -/
theorem cappedInitialStepsizeOrder3_bounds_self {h2D c gMu epsRho mu1 g3 : ℝ}
    (hh2D : 0 < h2D) (hc : 0 < c) (hgMu : gMu ≠ 0) (heps : 0 < epsRho) (hg3 : g3 ≠ 0) :
    let h := cappedInitialStepsizeOrder3 h2D c gMu epsRho mu1 g3
    h ≤ h2D ∧ h * |gMu| ≤ c ∧ |g3 * h ^ 3 / (24 * max 1 |mu1|)| ≤ epsRho := by
  intro h
  exact cappedInitialStepsizeOrder3_bounds h
    (cappedInitialStepsizeOrder3_pos hh2D hc hgMu heps hg3).le
    le_rfl hgMu heps hg3

/-- Specialization of `cappedInitialStepsizeOrder3_bounds_self` to the auxiliary right-hand side
`auxRhs f x₀ y₀` evaluated at `(x₁, μ₁)`, with `g_μ = deriv (auxRhs f x₀ y₀ x₁) μ₁` and
`g''' = totalDerivThree (auxRhs f x₀ y₀) x₁ μ₁`. -/
theorem cappedInitialStepsizeOrder3_auxRhs_bounds {f : ℝ → ℝ} {x₀ y₀ x₁ μ₁ h2D c epsRho : ℝ}
    (hh2D : 0 < h2D) (hc : 0 < c)
    (hgMu : deriv (auxRhs f x₀ y₀ x₁) μ₁ ≠ 0) (heps : 0 < epsRho)
    (hg3 : totalDerivThree (auxRhs f x₀ y₀) x₁ μ₁ ≠ 0) :
    let h := cappedInitialStepsizeOrder3 h2D c
      (deriv (auxRhs f x₀ y₀ x₁) μ₁) epsRho μ₁ (totalDerivThree (auxRhs f x₀ y₀) x₁ μ₁)
    h ≤ h2D ∧ h * |deriv (auxRhs f x₀ y₀ x₁) μ₁| ≤ c ∧
      |totalDerivThree (auxRhs f x₀ y₀) x₁ μ₁ * h ^ 3 / (24 * max 1 |μ₁|)| ≤ epsRho :=
  cappedInitialStepsizeOrder3_bounds_self hh2D hc hgMu heps hg3

/-- Concrete non-vacuity witness for `iteratedDeriv_four_eq_totalDerivThree` on
`g := fun _ μ ↦ μ`, `μ := Real.exp`, `x := 0`. -/
theorem exists_iteratedDeriv_four_eq_totalDerivThree_witness :
    iteratedDeriv 4 Real.exp 0 = totalDerivThree (fun _ m ↦ m) 0 (Real.exp 0) ∧
      totalDerivThree (fun _ m ↦ m) 0 (Real.exp 0) = 1 := by
  let g : ℝ → ℝ → ℝ := fun _ m ↦ m
  have hop : totalDerivOp g g = g := by
    ext x m
    simp [totalDerivOp_apply, g]
  have hthree : totalDerivThree g 0 (Real.exp 0) = 1 := by
    simp [totalDerivThree_apply, hop, g]
  have hμ : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt Real.exp (g t (Real.exp t)) t :=
    Filter.Eventually.of_forall fun t ↦ Real.hasDerivAt_exp t
  have hg₁ : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ (Function.uncurry g) (t, Real.exp t) :=
    Filter.Eventually.of_forall fun t ↦ by
      change DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ p.2) (t, Real.exp t)
      fun_prop
  have hg₂ : ∀ᶠ t in 𝓝 (0 : ℝ),
      DifferentiableAt ℝ (Function.uncurry (totalDerivOp g g)) (t, Real.exp t) := by
    simpa [hop] using hg₁
  have hg₃ :
      DifferentiableAt ℝ (Function.uncurry (totalDerivOp g (totalDerivOp g g))) (0, Real.exp 0) :=
    by
      rw [hop]
      exact hg₂.self_of_nhds
  exact ⟨iteratedDeriv_four_eq_totalDerivThree hμ hg₁ hg₂ hg₃, hthree⟩

end Papers.arxiv_2303_09613
