module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. S. C. Prentice, "Enhancing the accuracy
   of the Taylor polynomial by determining the remainder term", arXiv:2302.09216 (v1),
   https://arxiv.org/abs/2302.09216v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09216.LagrangeFunction
public import Papers.arxiv_2302_09216.ExampleOneBounds
public import Papers.arxiv_2302_09216.ExampleTwo
public import PaperLib.NumericalAnalysis.Approximation.CubicSpline.Basic
public import PaperLib.NumericalAnalysis.Approximation.CubicSpline.BirkhoffDeBoor
public import PaperLib.NumericalAnalysis.Approximation.NaturalCubicSpline
public import Mathlib.Algebra.Polynomial.Degree.Operations

import PaperLib.NumericalAnalysis.Approximation.HolladayMinimumCurvature
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Polynomial Remainder Approximation and Uniform Spline Error Bounds

This module formalizes Section 5 ("Polynomial Approximation of the Remainder") and Section 7
("Appendix") of `arXiv:2302.09216v1`:

1. **Enhanced Taylor approximation `T₁(x) + P_R(x)` and error decomposition**:
   - `fifthOrderTaylor` (`T₅(x)`) and agreement with Mathlib's `taylorWithinEval` of degree `5`
     (`fifthOrderTaylor_eq_taylorWithinEval`).
   - `enhancedTaylorApprox` (`T₁(x) + P_R(x)`), `enhancedTaylorError`
     (`y(x) - (T₁(x) + P_R(x))`), and the exact decomposition into the Lagrange ODE residual
     `ΔR(x)` and the spline approximation error `R_ξ(x) - P_R(x)`
     (`enhancedTaylorError_eq_actualRemainder_sub`,
     `enhancedTaylorError_eq_residual_add_splineError`, `abs_enhancedTaylorError_le`,
     `abs_enhancedTaylorError_eq_splineError_of_isLagrangeFunctionOn`).
   - Degree-`≤ 5` polynomial structure when multiplying a cubic polynomial by `(x - x₀)²`
     (`polynomial_mul_sq_sub_degree_le_five`).
   - Uniform supremum errors `Δ_T` (`taylorFifthSupError`) and `Δ_{CS}` (`enhancedSplineSupError`)
     and the uniform error bound `enhancedSplineSupError_le`.
2. **Appendix derivation of `B_U = 72 h⁴ max_I |y⁽⁶⁾(x)|`, counterexample, and sharp repairs**:
   - Recalls of canonical `NumericalAnalysis` cubic spline machinery (`meshRatio`,
     `meshRatio_uniform_eq_one`, `birkhoffDeBoorThirdDerivFactor`,
     `birkhoffDeBoorThirdDerivFactor_one`, `birkhoffDeBoor_uniform_recursion`).
   - Concrete counterexample (`appendix_BU_naturalSpline_counterexample`, with standing-hypothesis
     non-vacuity witness `appendix_BU_naturalSpline_hypotheses_nonvacuous`) refuting the unguarded
     Appendix claim `|y''(x) - P_R(x)| ≤ 72 h⁴ max_I |y⁽⁶⁾|` for a natural cubic spline when
     `y⁽⁴⁾` does not vanish at the endpoints.
   - Sharp repairs for natural cubic splines with endpoint condition `y⁽⁴⁾(a) = y⁽⁴⁾(b) = 0`
     (`appendix_error_bound_BU_natural`) and for clamped cubic splines without endpoint fourth-
     derivative vanishing (`appendix_error_bound_BU_clamped`), proved directly from
     `NumericalAnalysis.abs_sub_naturalCubicSpline_birkhoffDeBoor_uniform` and
     `NumericalAnalysis.abs_sub_clampedCubicSpline_birkhoffDeBoor_uniform`.
   - End-to-end enhanced Taylor spline error bounds on canonical natural and clamped cubic splines
     (`enhancedSplineSupError_natural_le`, `enhancedSplineSupError_clamped_le`,
     `enhancedTaylorError_weighted_spline_le`).
3. **Analytical evaluation on Table 1's logarithmic and exponential–trigonometric benchmarks**:
   - Row 2 (`y₂(x) = log(1 + x)` on `[0, 10]`): closed-form fourth, fifth, and sixth derivatives,
     explicit `T₅(x)` (`fifthOrderTaylor_exampleTwoFn`), exact fifth-degree Taylor supremum error
     `Δ_T = 53380 / 3 - log 11` (`taylorFifthSupError_exampleTwoFn`), supremum bound
     `max_{[0, 10]} |y₂⁽⁶⁾| ≤ 120` (`abs_iteratedDeriv_six_exampleTwoFn_le`), and explicit `B_U`
     evaluation (`exampleTwo_splineUpperBound_eval`).
   - Row 1 (`y₁(x) = exp(x / 5) sin x` on `[1, 10]`): closed-form fourth, fifth, and sixth
     derivatives, explicit `T₅(x)` (`fifthOrderTaylor_exampleOneFn`), exact fifth-degree Taylor
     supremum error `Δ_T = T₅(10) - y₁(10) ∈ (575, 580)` (`taylorFifthSupError_exampleOneFn`),
     uniform bound `max_{[1, 10]} |y₁⁽⁶⁾| ≤ (26 / 25)³ exp(2)`
     (`abs_iteratedDeriv_six_exampleOneFn_le`), and explicit upper bound `B_U < 5.1 × 10⁻¹⁰`
     (`exampleOne_splineUpperBound_eval`).

## Main declarations

* `Papers.arxiv_2302_09216.fifthOrderTaylor`
* `Papers.arxiv_2302_09216.fifthOrderTaylor_eq_taylorWithinEval`
* `Papers.arxiv_2302_09216.enhancedTaylorApprox`
* `Papers.arxiv_2302_09216.enhancedTaylorError`
* `Papers.arxiv_2302_09216.polynomial_mul_sq_sub_degree_le_five`
* `Papers.arxiv_2302_09216.enhancedTaylorError_eq_actualRemainder_sub`
* `Papers.arxiv_2302_09216.enhancedTaylorError_eq_residual_add_splineError`
* `Papers.arxiv_2302_09216.abs_enhancedTaylorError_le`
* `Papers.arxiv_2302_09216.abs_enhancedTaylorError_eq_splineError_of_isLagrangeFunctionOn`
* `Papers.arxiv_2302_09216.taylorFifthSupError`
* `Papers.arxiv_2302_09216.enhancedSplineSupError`
* `Papers.arxiv_2302_09216.enhancedSplineSupError_le`
* `Papers.arxiv_2302_09216.meshRatio`
* `Papers.arxiv_2302_09216.meshRatio_uniform_eq_one`
* `Papers.arxiv_2302_09216.birkhoffDeBoorThirdDerivFactor`
* `Papers.arxiv_2302_09216.birkhoffDeBoorThirdDerivFactor_one`
* `Papers.arxiv_2302_09216.birkhoffDeBoor_uniform_recursion`
* `Papers.arxiv_2302_09216.splineUpperBound`
* `Papers.arxiv_2302_09216.appendix_BU_naturalSpline_counterexample`
* `Papers.arxiv_2302_09216.appendix_BU_naturalSpline_hypotheses_nonvacuous`
* `Papers.arxiv_2302_09216.appendix_error_bound_BU_natural`
* `Papers.arxiv_2302_09216.appendix_error_bound_BU_clamped`
* `Papers.arxiv_2302_09216.enhancedSplineSupError_natural_le`
* `Papers.arxiv_2302_09216.enhancedSplineSupError_clamped_le`
* `Papers.arxiv_2302_09216.enhancedTaylorError_weighted_spline_le`
* `Papers.arxiv_2302_09216.fifthOrderTaylor_exampleTwoFn`
* `Papers.arxiv_2302_09216.taylorFifthSupError_exampleTwoFn`
* `Papers.arxiv_2302_09216.iteratedDeriv_six_exampleTwoFn`
* `Papers.arxiv_2302_09216.abs_iteratedDeriv_six_exampleTwoFn_le`
* `Papers.arxiv_2302_09216.exampleTwo_splineUpperBound_eval`
* `Papers.arxiv_2302_09216.iteratedDeriv_four_exampleOneFn`
* `Papers.arxiv_2302_09216.iteratedDeriv_five_exampleOneFn`
* `Papers.arxiv_2302_09216.iteratedDeriv_six_exampleOneFn`
* `Papers.arxiv_2302_09216.abs_iteratedDeriv_six_exampleOneFn_le`
* `Papers.arxiv_2302_09216.exampleOne_splineUpperBound_eval`
* `Papers.arxiv_2302_09216.fifthOrderTaylor_exampleOneFn`
* `Papers.arxiv_2302_09216.taylorFifthSupError_exampleOneFn`

## Source correspondence

* `prentice_jsc_arxiv.tex` (`arXiv:2302.09216v1`):
  - Section 5 (`prentice_jsc_arxiv.tex:251-315`, , Table 1):
    `fifthOrderTaylor`, `fifthOrderTaylor_eq_taylorWithinEval`, `enhancedTaylorApprox`,
    `enhancedTaylorError`, `polynomial_mul_sq_sub_degree_le_five`,
    `enhancedTaylorError_eq_actualRemainder_sub`,
    `enhancedTaylorError_eq_residual_add_splineError`, `abs_enhancedTaylorError_le`,
    `abs_enhancedTaylorError_eq_splineError_of_isLagrangeFunctionOn`, `taylorFifthSupError`,
    `enhancedSplineSupError`, `enhancedSplineSupError_le`, `splineUpperBound`,
    `enhancedSplineSupError_natural_le`, `enhancedSplineSupError_clamped_le`,
    `enhancedTaylorError_weighted_spline_le`, `fifthOrderTaylor_exampleTwoFn`,
    `taylorFifthSupError_exampleTwoFn`, `abs_iteratedDeriv_six_exampleTwoFn_le`,
    `exampleTwo_splineUpperBound_eval`, `fifthOrderTaylor_exampleOneFn`,
    `taylorFifthSupError_exampleOneFn`, `abs_iteratedDeriv_six_exampleOneFn_le`,
    `exampleOne_splineUpperBound_eval`.
  - Section 7 (`prentice_jsc_arxiv.tex:370-420`, Appendix):
    `meshRatio`, `meshRatio_uniform_eq_one`, `birkhoffDeBoorThirdDerivFactor`,
    `birkhoffDeBoorThirdDerivFactor_one`, `birkhoffDeBoor_uniform_recursion`,
    `appendix_BU_naturalSpline_counterexample`,
    `appendix_BU_naturalSpline_hypotheses_nonvacuous`, `appendix_error_bound_BU_natural`,
    `appendix_error_bound_BU_clamped`.

## Formalization Notes

* In Section 5 and the Appendix (`prentice_jsc_arxiv.tex:265-272, 370-420`, ),
  Birkhoff–de Boor's (1964) uniform `O(h⁴)` bound `|y''(x) - P_R(x)| ≤ 72 h⁴ max_I |y⁽⁶⁾|` is
  invoked for a natural cubic spline without assuming endpoint vanishing of the interpolated
  function's second derivative (`y⁽⁴⁾(a) = y⁽⁴⁾(b) = 0`). The concrete quartic counterexample
  `y(t) = t³ / 6 - t⁴ / 24` on `[0, 2]` with `n = 2`, `h = 1`, `M₆ = 0`
  (`appendix_BU_naturalSpline_counterexample`, standing-hypothesis witness
  `appendix_BU_naturalSpline_hypotheses_nonvacuous`) shows `|y''(1/2) - P_R(1/2)| = 1/32 > 0 = B_U`
  because `y⁽⁴⁾(0) = y⁽⁴⁾(2) = -1 ≠ 0`. Both sharp repairs are proved directly from
  `PaperLib`'s Birkhoff–de Boor theorems: `appendix_error_bound_BU_natural` (natural cubic
  splines under `y⁽⁴⁾(a) = y⁽⁴⁾(b) = 0`) and `appendix_error_bound_BU_clamped` (clamped cubic
  splines without endpoint fourth-derivative vanishing).

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2302_09216

open Set
open scoped Nat

/-! ### Section 5: Polynomial Approximation of the Remainder -/

/-- The fifth-degree Taylor polynomial
`T₅(x) = ∑_{k=0}^5 (y⁽ᵏ⁾(x₀) / k!) (x - x₀)^k` of `y` around `x₀`. -/
noncomputable def fifthOrderTaylor (y : ℝ → ℝ) (x₀ x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range 6, iteratedDeriv k y x₀ / (k ! : ℝ) * (x - x₀) ^ k

/-- Definitional expansion of `fifthOrderTaylor`. -/
theorem fifthOrderTaylor_def (y : ℝ → ℝ) (x₀ : ℝ) :
    fifthOrderTaylor y x₀ =
      fun x ↦ ∑ k ∈ Finset.range 6, iteratedDeriv k y x₀ / (k ! : ℝ) * (x - x₀) ^ k := by rfl

/-- Evaluation formula for `fifthOrderTaylor`. -/
@[simp]
theorem fifthOrderTaylor_apply (y : ℝ → ℝ) (x₀ x : ℝ) :
    fifthOrderTaylor y x₀ x =
      ∑ k ∈ Finset.range 6, iteratedDeriv k y x₀ / (k ! : ℝ) * (x - x₀) ^ k := by rfl

/-- Agreement of `fifthOrderTaylor` with Mathlib's `taylorWithinEval` of degree `5` on any set `s`
with unique derivatives containing `x₀` when `y` is `C⁵` at `x₀`. -/
theorem fifthOrderTaylor_eq_taylorWithinEval {y : ℝ → ℝ} {s : Set ℝ} {x₀ : ℝ}
    (hs : UniqueDiffOn ℝ s) (hx₀ : x₀ ∈ s) (hy : ContDiffAt ℝ 5 y x₀) (x : ℝ) :
    fifthOrderTaylor y x₀ x = taylorWithinEval y 5 s x₀ x := by
  rw [fifthOrderTaylor_apply, taylor_within_apply]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk5 : k ≤ 5 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hwithin : iteratedDerivWithin k y s x₀ = iteratedDeriv k y x₀ :=
    iteratedDerivWithin_eq_iteratedDeriv hs (hy.of_le (by exact_mod_cast hk5)) hx₀
  rw [hwithin, smul_eq_mul]
  ring

/-- The enhanced Taylor approximation `T₁(x) + P_R(x)` obtained by adding a remainder approximant
`P_R(x)` to the first-degree Taylor polynomial `T₁(x)`. -/
noncomputable def enhancedTaylorApprox (y P_R : ℝ → ℝ) (x₀ x : ℝ) : ℝ :=
  firstOrderTaylor y x₀ x + P_R x

/-- Definitional expansion of `enhancedTaylorApprox`. -/
theorem enhancedTaylorApprox_def (y P_R : ℝ → ℝ) (x₀ : ℝ) :
    enhancedTaylorApprox y P_R x₀ = fun x ↦ firstOrderTaylor y x₀ x + P_R x := by rfl

/-- Evaluation formula for `enhancedTaylorApprox`. -/
@[simp]
theorem enhancedTaylorApprox_apply (y P_R : ℝ → ℝ) (x₀ x : ℝ) :
    enhancedTaylorApprox y P_R x₀ x = firstOrderTaylor y x₀ x + P_R x := by rfl

/-- The pointwise approximation error `y(x) - (T₁(x) + P_R(x))` of the enhanced Taylor
approximant. -/
noncomputable def enhancedTaylorError (y P_R : ℝ → ℝ) (x₀ x : ℝ) : ℝ :=
  y x - enhancedTaylorApprox y P_R x₀ x

/-- Definitional expansion of `enhancedTaylorError`. -/
theorem enhancedTaylorError_def (y P_R : ℝ → ℝ) (x₀ : ℝ) :
    enhancedTaylorError y P_R x₀ = fun x ↦ y x - enhancedTaylorApprox y P_R x₀ x := by rfl

/-- Evaluation formula for `enhancedTaylorError`. -/
@[simp]
theorem enhancedTaylorError_apply (y P_R : ℝ → ℝ) (x₀ x : ℝ) :
    enhancedTaylorError y P_R x₀ x = y x - enhancedTaylorApprox y P_R x₀ x := by rfl

/-- Multiplying a polynomial `q` of degree at most `3` by `(X - x₀)²` produces a polynomial of
degree at most `5`, matching the paper's observation that a cubic spline factor combines with
`(x - x₀)²` in `R_ξ(x)` to give a polynomial of degree at most five. -/
theorem polynomial_mul_sq_sub_degree_le_five (q : Polynomial ℝ) (hq : q.natDegree ≤ 3) (x₀ : ℝ) :
    (q * (Polynomial.X - Polynomial.C x₀) ^ 2).natDegree ≤ 5 ∧
      ∀ x : ℝ, (q * (Polynomial.X - Polynomial.C x₀) ^ 2).eval x = q.eval x * (x - x₀) ^ 2 := by
  refine ⟨?_, fun x ↦ by simp⟩
  have hlin : (Polynomial.X - Polynomial.C x₀ : Polynomial ℝ).natDegree ≤ 1 :=
    (Polynomial.natDegree_X_sub_C x₀).le
  have hsq : ((Polynomial.X - Polynomial.C x₀ : Polynomial ℝ) ^ 2).natDegree ≤ 2 :=
    (Polynomial.natDegree_pow_le).trans (by omega)
  exact (Polynomial.natDegree_mul_le).trans (by omega)

/-- Exact identity `y(x) - (T₁(x) + P_R(x)) = R_act(x) - P_R(x)`. -/
theorem enhancedTaylorError_eq_actualRemainder_sub (y P_R : ℝ → ℝ) (x₀ x : ℝ) :
    enhancedTaylorError y P_R x₀ x = actualRemainder y x₀ x - P_R x := by
  simp only [enhancedTaylorError_apply, enhancedTaylorApprox_apply, actualRemainder_apply]
  ring

/-- Decomposition of the enhanced Taylor approximation error into the Lagrange ODE residual
`ΔR(x) = R_act(x) - R_ξ(x)` and the polynomial remainder approximation error `R_ξ(x) - P_R(x)`. -/
theorem enhancedTaylorError_eq_residual_add_splineError (y P_R : ℝ → ℝ) (x₀ : ℝ) (ξ : ℝ → ℝ)
    (x : ℝ) :
    enhancedTaylorError y P_R x₀ x =
      remainderResidual y x₀ ξ x + (lagrangeApproxRemainder y x₀ ξ x - P_R x) := by
  simp only [enhancedTaylorError_apply, enhancedTaylorApprox_apply, remainderResidual_apply,
    firstOrderTaylor_apply, lagrangeApproxRemainder_apply]
  ring

/-- Triangle-inequality bound on the pointwise error `|y(x) - (T₁(x) + P_R(x))|` in terms of
`|ΔR(x)|` and `|R_ξ(x) - P_R(x)|`. -/
theorem abs_enhancedTaylorError_le (y P_R : ℝ → ℝ) (x₀ : ℝ) (ξ : ℝ → ℝ) (x : ℝ) :
    |enhancedTaylorError y P_R x₀ x| ≤
      |remainderResidual y x₀ ξ x| + |lagrangeApproxRemainder y x₀ ξ x - P_R x| := by
  rw [enhancedTaylorError_eq_residual_add_splineError y P_R x₀ ξ x]
  exact abs_add_le _ _

/-- Along an exact Lagrange function `ξ` on `I`, the enhanced Taylor error reduces identically to
`|R_ξ(x) - P_R(x)|`. -/
theorem abs_enhancedTaylorError_eq_splineError_of_isLagrangeFunctionOn {y P_R : ℝ → ℝ} {x₀ : ℝ}
    {ξ : ℝ → ℝ} {I : Set ℝ} (hlag : IsLagrangeFunctionOn y x₀ ξ I) {x : ℝ} (hx : x ∈ I) :
    |enhancedTaylorError y P_R x₀ x| = |lagrangeApproxRemainder y x₀ ξ x - P_R x| := by
  have hres : remainderResidual y x₀ ξ x = 0 :=
    (isLagrangeFunctionOn_iff_remainderResidual_eq_zero y x₀ ξ I).mp hlag x hx
  rw [enhancedTaylorError_eq_residual_add_splineError y P_R x₀ ξ x, hres, zero_add]

/-- The uniform error `Δ_T = sup_{x ∈ I} |y(x) - T₅(x)|` of the fifth-degree Taylor polynomial
on `I`. -/
noncomputable def taylorFifthSupError (y : ℝ → ℝ) (x₀ : ℝ) (I : Set ℝ) : ℝ :=
  sSup ((fun x ↦ |y x - fifthOrderTaylor y x₀ x|) '' I)

/-- Definitional expansion of `taylorFifthSupError`. -/
theorem taylorFifthSupError_def (y : ℝ → ℝ) (x₀ : ℝ) :
    taylorFifthSupError y x₀ =
      fun I ↦ sSup ((fun x ↦ |y x - fifthOrderTaylor y x₀ x|) '' I) := by rfl

/-- Evaluation formula for `taylorFifthSupError`. -/
@[simp]
theorem taylorFifthSupError_apply (y : ℝ → ℝ) (x₀ : ℝ) (I : Set ℝ) :
    taylorFifthSupError y x₀ I =
      sSup ((fun x ↦ |y x - fifthOrderTaylor y x₀ x|) '' I) := by rfl

/-- The uniform error `Δ_{CS} = sup_{x ∈ I} |y(x) - (T₁(x) + P_R(x))|` of the spline-enhanced
first-order Taylor approximation on `I`. -/
noncomputable def enhancedSplineSupError (y P_R : ℝ → ℝ) (x₀ : ℝ) (I : Set ℝ) : ℝ :=
  sSup ((fun x ↦ |enhancedTaylorError y P_R x₀ x|) '' I)

/-- Definitional expansion of `enhancedSplineSupError`. -/
theorem enhancedSplineSupError_def (y P_R : ℝ → ℝ) (x₀ : ℝ) :
    enhancedSplineSupError y P_R x₀ =
      fun I ↦ sSup ((fun x ↦ |enhancedTaylorError y P_R x₀ x|) '' I) := by rfl

/-- Evaluation formula for `enhancedSplineSupError`. -/
@[simp]
theorem enhancedSplineSupError_apply (y P_R : ℝ → ℝ) (x₀ : ℝ) (I : Set ℝ) :
    enhancedSplineSupError y P_R x₀ I =
      sSup ((fun x ↦ |enhancedTaylorError y P_R x₀ x|) '' I) := by rfl

/-- Uniform error bound `Δ_{CS} ≤ ε_ode + ε_sp` on a nonempty interval `I` whenever
`|ΔR(x)| ≤ ε_ode` and `|R_ξ(x) - P_R(x)| ≤ ε_sp` across `I`. -/
theorem enhancedSplineSupError_le {y P_R : ℝ → ℝ} {x₀ : ℝ} {ξ : ℝ → ℝ} {I : Set ℝ}
    (hI : I.Nonempty) {ε_ode ε_sp : ℝ}
    (hode : ∀ x ∈ I, |remainderResidual y x₀ ξ x| ≤ ε_ode)
    (hsp : ∀ x ∈ I, |lagrangeApproxRemainder y x₀ ξ x - P_R x| ≤ ε_sp) :
    enhancedSplineSupError y P_R x₀ I ≤ ε_ode + ε_sp := by
  refine csSup_le (hI.image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact (abs_enhancedTaylorError_le y P_R x₀ ξ x).trans (add_le_add (hode x hx) (hsp x hx))

/-! ### Section 7 (Appendix): Birkhoff–de Boor Spline Error Bound `B_U` -/

/-- Mesh ratio `M = (max_i h_i) / (min_i h_i)` of positive step sizes `h : ι → ℝ`. -/
noncomputable abbrev meshRatio {ι : Type*} [Fintype ι] [Nonempty ι] (h : ι → ℝ) : ℝ :=
  NumericalAnalysis.meshRatio h

/-- For a uniform step size `h_i = step` (`step ≠ 0`), the mesh ratio equals `1`. -/
theorem meshRatio_uniform_eq_one {ι : Type*} [Fintype ι] [Nonempty ι] {h : ι → ℝ} {step : ℝ}
    (hstep : step ≠ 0) (hunif : ∀ i : ι, h i = step) :
    meshRatio h = 1 :=
  NumericalAnalysis.meshRatio_uniform_eq_one hstep hunif

/-- The Birkhoff–de Boor third-derivative prefactor `3 M (1 + M)²` from eq. (27) of
Birkhoff–de Boor (1964). -/
abbrev birkhoffDeBoorThirdDerivFactor (M : ℝ) : ℝ :=
  NumericalAnalysis.birkhoffDeBoorThirdDerivFactor M

/-- For uniform spacing (`M = 1`), the Birkhoff–de Boor factor `3 M (1 + M)²` evaluates to `12`. -/
theorem birkhoffDeBoorThirdDerivFactor_one :
    birkhoffDeBoorThirdDerivFactor 1 = 12 :=
  NumericalAnalysis.birkhoffDeBoorThirdDerivFactor_one

/-- Birkhoff–de Boor (1964, eq. (29)) three-step derivative recursion on a uniform partition
`x_k = a + k h` (`0 ≤ k ≤ n`, `n ≥ 2`, `h > 0`). -/
theorem birkhoffDeBoor_uniform_recursion {n : ℕ} (hn : 2 ≤ n) {a h B₃ : ℝ} (hh : 0 < h)
    {e : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U) (hsub : Icc a (a + n * h) ⊆ U)
    (he : ContDiffOn ℝ 2 e U) (he_knots : ∀ k : Fin (n + 1), e (a + (k : ℝ) * h) = 0)
    (he3_diff : ∀ i : Fin n, DifferentiableOn ℝ (iteratedDeriv 2 e)
      (Ioo (a + (i : ℝ) * h) (a + ((i : ℝ) + 1) * h)))
    (he3_bound : ∀ i : Fin n, ∀ z ∈ Ioo (a + (i : ℝ) * h) (a + ((i : ℝ) + 1) * h),
      |iteratedDeriv 3 e z| ≤ B₃) {t : ℝ} (ht : t ∈ Icc a (a + n * h)) :
    |iteratedDeriv 2 e t| ≤ 3 * B₃ * h ∧ |deriv e t| ≤ 2 * (3 * B₃ * h) * h ∧
      |e t| ≤ 6 * B₃ * h ^ 3 :=
  NumericalAnalysis.birkhoffDeBoor_uniform_recursion hn hh hU hsub he he_knots he3_diff
    he3_bound ht

/-- The Appendix spline error upper bound `B_U = 72 h⁴ M₆` from eq. (6) (,
`prentice_jsc_arxiv.tex:305, 416`), where `M₆ = max_I |y⁽⁶⁾(x)|` and `h` is the uniform step
size. -/
def splineUpperBound (M₆ h : ℝ) : ℝ :=
  72 * h ^ 4 * M₆

/-- Definitional expansion of `splineUpperBound`. -/
theorem splineUpperBound_def (M₆ h : ℝ) :
    splineUpperBound M₆ h = 72 * h ^ 4 * M₆ := by rfl

/-- Evaluation formula for `splineUpperBound`. -/
@[simp]
theorem splineUpperBound_apply (M₆ h : ℝ) :
    splineUpperBound M₆ h = 72 * h ^ 4 * M₆ := by rfl

private theorem iteratedDeriv_add_eq :
    ∀ (m k : ℕ) (f : ℝ → ℝ), iteratedDeriv m (iteratedDeriv k f) = iteratedDeriv (m + k) f
  | 0, k, f => by simp [iteratedDeriv_zero]
  | m + 1, k, f => by
    rw [iteratedDeriv_succ, iteratedDeriv_add_eq m k f, ← iteratedDeriv_succ]
    congr 1
    omega

private theorem contDiffOn_iteratedDeriv_two_of_contDiffOn_six {y : ℝ → ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hy : ContDiffOn ℝ 6 y U) :
    ContDiffOn ℝ 4 (iteratedDeriv 2 y) U := by
  have hy1 : ContDiffOn ℝ 5 (deriv y) U := hy.deriv_of_isOpen hU le_rfl
  have hy2 : ContDiffOn ℝ 4 (deriv (deriv y)) U := hy1.deriv_of_isOpen hU le_rfl
  rwa [show deriv (deriv y) = iteratedDeriv 2 y by rw [iteratedDeriv_succ, iteratedDeriv_one]]
    at hy2

private theorem strictMono_of_uniform_knots {n : ℕ} {a h : ℝ} (hh : 0 < h)
    {x : Fin (n + 1) → ℝ} (hx : ∀ k : Fin (n + 1), x k = a + (k : ℝ) * h) :
    StrictMono x := fun i j hij ↦ by
  rw [hx i, hx j]
  have : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr (Fin.lt_def.mp hij)
  nlinarith

private theorem counterexample_derivs :
    let y : ℝ → ℝ := fun t ↦ t ^ 3 / 6 - t ^ 4 / 24
    (∀ t : ℝ, iteratedDeriv 2 y t = t - t ^ 2 / 2) ∧
      (∀ t : ℝ, iteratedDeriv 4 y t = -1) ∧
      (∀ t : ℝ, iteratedDeriv 6 y t = 0) := by
  intro y
  have hd1 : deriv y = fun t ↦ t ^ 2 / 2 - t ^ 3 / 6 := funext fun t ↦ by
    have h := (((hasDerivAt_pow 3 t).div_const 6).sub ((hasDerivAt_pow 4 t).div_const 24))
    exact (h.congr_deriv (by ring)).deriv
  have hd2 : iteratedDeriv 2 y = fun t ↦ t - t ^ 2 / 2 := funext fun t ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
    have h := (((hasDerivAt_pow 2 t).div_const 2).sub ((hasDerivAt_pow 3 t).div_const 6))
    exact (h.congr_deriv (by ring)).deriv
  have hd3 : iteratedDeriv 3 y = fun t ↦ 1 - t := funext fun t ↦ by
    rw [iteratedDeriv_succ, hd2]
    have h := (hasDerivAt_id t).sub ((hasDerivAt_pow 2 t).div_const 2)
    exact (h.congr_deriv (by ring)).deriv
  have hd4 : iteratedDeriv 4 y = fun _ ↦ -1 := funext fun t ↦ by
    rw [iteratedDeriv_succ, hd3]
    have h := (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
    exact (h.congr_deriv (by ring)).deriv
  have hd5 : iteratedDeriv 5 y = fun _ ↦ 0 := funext fun t ↦ by
    rw [iteratedDeriv_succ, hd4]
    exact (hasDerivAt_const t (-1 : ℝ)).deriv
  have hd6 : iteratedDeriv 6 y = fun _ ↦ 0 := funext fun t ↦ by
    rw [iteratedDeriv_succ, hd5]
    exact (hasDerivAt_const t (0 : ℝ)).deriv
  exact ⟨fun t ↦ congrFun hd2 t, fun t ↦ congrFun hd4 t, fun t ↦ congrFun hd6 t⟩

/-- Concrete counterexample refuting the unguarded Appendix natural-spline bound
`|y''(x) - P_R(x)| ≤ 72 h⁴ max_I |y⁽⁶⁾|` (, `prentice_jsc_arxiv.tex:370-420`):
for `y(t) = t³ / 6 - t⁴ / 24` on `[0, 2]` with uniform knots `(0, 1, 2)` (`n = 2`, `h = 1`) and
natural cubic spline interpolant `P_R = threeKnotSpline` of `y''(t) = t - t² / 2`, we have
`y⁽⁶⁾ ≡ 0` (`M₆ = 0`) yet `|y''(1/2) - P_R(1/2)| = 1/32 > 0 = splineUpperBound 0 1` because
`y⁽⁴⁾(0) = y⁽⁴⁾(2) = -1 ≠ 0`. -/
theorem appendix_BU_naturalSpline_counterexample :
    let y : ℝ → ℝ := fun t ↦ t ^ 3 / 6 - t ^ 4 / 24
    let x : Fin 3 → ℝ := DirichletCurvature.threeKnotPartition
    let P_R : ℝ → ℝ := DirichletCurvature.threeKnotSpline
    let M₆ : ℝ := 0
    ContDiff ℝ ⊤ y ∧
      DirichletCurvature.IsNaturalCubicSpline 0 2 x P_R ∧
      (∀ k : Fin 3, x k = 0 + (k : ℝ) * 1) ∧
      (∀ k : Fin 3, P_R (x k) = iteratedDeriv 2 y (x k)) ∧
      (∀ z ∈ Icc (0 : ℝ) 2, |iteratedDeriv 6 y z| ≤ M₆) ∧
      (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 2 ∧
      splineUpperBound M₆ 1 < |iteratedDeriv 2 y (1 / 2) - P_R (1 / 2)| := by
  intro y x P_R M₆
  obtain ⟨hd2, _, hd6⟩ := counterexample_derivs
  refine ⟨by dsimp [y]; fun_prop, DirichletCurvature.isNaturalCubicSpline_threeKnotSpline,
    fun k ↦ by fin_cases k <;> norm_num [x],
    fun k ↦ by dsimp only [x, P_R, y]; rw [hd2]; fin_cases k <;> norm_num,
    fun z _ ↦ by dsimp [y, M₆]; rw [hd6 z]; simp, ⟨by norm_num, by norm_num⟩, ?_⟩
  rw [splineUpperBound_apply, show iteratedDeriv 2 y (1 / 2) = 1 / 2 - (1 / 2) ^ 2 / 2 from
    hd2 (1 / 2 : ℝ)]
  norm_num [P_R, DirichletCurvature.threeKnotSpline_def, M₆]

/-- Standing-hypothesis non-vacuity witness for `appendix_BU_naturalSpline_counterexample`: the
counterexample data satisfies all smoothness, uniform-partition, interpolation, and natural-spline
standing hypotheses on `U = Set.univ`, with `y⁽⁴⁾(0) = y⁽⁴⁾(2) = -1`. -/
theorem appendix_BU_naturalSpline_hypotheses_nonvacuous :
    let y : ℝ → ℝ := fun t ↦ t ^ 3 / 6 - t ^ 4 / 24
    let x : Fin 3 → ℝ := DirichletCurvature.threeKnotPartition
    let P_R : ℝ → ℝ := DirichletCurvature.threeKnotSpline
    let a : ℝ := 0
    let n : ℕ := 2
    let h : ℝ := 1
    let M₆ : ℝ := 0
    2 ≤ n ∧ 0 < h ∧ IsOpen (Set.univ : Set ℝ) ∧ Icc a (a + n * h) ⊆ Set.univ ∧
      ContDiffOn ℝ 6 y Set.univ ∧
      (∀ k : Fin (n + 1), x k = a + (k : ℝ) * h) ∧
      DirichletCurvature.IsNaturalCubicSpline a (a + n * h) x P_R ∧
      (∀ k : Fin (n + 1), P_R (x k) = iteratedDeriv 2 y (x k)) ∧
      (∀ z ∈ Icc a (a + n * h), |iteratedDeriv 6 y z| ≤ M₆) ∧
      iteratedDeriv 4 y a = -1 ∧ iteratedDeriv 4 y (a + n * h) = -1 := by
  intro y x P_R a n h M₆
  obtain ⟨hcd, hsp, hx, hinterp, hM₆, _, _⟩ := appendix_BU_naturalSpline_counterexample
  obtain ⟨_, hd4, _⟩ := counterexample_derivs
  have hb : a + (n : ℝ) * h = 2 := by norm_num [a, n, h]
  refine ⟨le_rfl, one_pos, isOpen_univ, subset_univ _, (hcd.of_le le_top).contDiffOn,
    hx, by rw [hb]; exact hsp, hinterp, by rw [hb]; exact hM₆, hd4 a, hd4 _⟩

/-- Sharp repair of the Appendix error bound `|y''(t) - P_R(t)| ≤ 72 h⁴ M₆ = B_U`
for a natural cubic spline `P_R` interpolating `y''` on uniform knots `x_k = a + k h` (`n ≥ 2`,
`h > 0`) under the natural endpoint boundary conditions `y⁽⁴⁾(a) = 0` and `y⁽⁴⁾(a + n h) = 0`. -/
theorem appendix_error_bound_BU_natural {y P_R : ℝ → ℝ} {a h M₆ : ℝ} {n : ℕ}
    {x : Fin (n + 1) → ℝ} {U : Set ℝ}
    (hn : 2 ≤ n) (hh : 0 < h) (hx : ∀ k : Fin (n + 1), x k = a + (k : ℝ) * h)
    (hU : IsOpen U) (hsub : Icc a (a + n * h) ⊆ U) (hy : ContDiffOn ℝ 6 y U)
    (hM₆ : ∀ z ∈ Icc a (a + n * h), |iteratedDeriv 6 y z| ≤ M₆)
    (hy4a : iteratedDeriv 4 y a = 0) (hy4b : iteratedDeriv 4 y (a + n * h) = 0)
    (hsp : DirichletCurvature.IsNaturalCubicSpline a (a + n * h) x P_R)
    (hinterp : ∀ k : Fin (n + 1), P_R (x k) = iteratedDeriv 2 y (x k)) :
    ∀ t ∈ Icc a (a + n * h), |iteratedDeriv 2 y t - P_R t| ≤ splineUpperBound M₆ h := by
  intro t ht
  have hf4 : ContDiffOn ℝ 4 (iteratedDeriv 2 y) U :=
    contDiffOn_iteratedDeriv_two_of_contDiffOn_six hU hy
  have h4eq : ∀ z : ℝ, iteratedDeriv 4 (iteratedDeriv 2 y) z = iteratedDeriv 6 y z :=
    fun z ↦ congrFun (iteratedDeriv_add_eq 4 2 y) z
  have h2eq : ∀ z : ℝ, iteratedDeriv 2 (iteratedDeriv 2 y) z = iteratedDeriv 4 y z :=
    fun z ↦ congrFun (iteratedDeriv_add_eq 2 2 y) z
  have hbd := NumericalAnalysis.abs_sub_naturalCubicSpline_birkhoffDeBoor_uniform hn hh hx hU
    hsub hf4 (fun z hz ↦ by rw [h4eq z]; exact hM₆ z hz) (by rw [h2eq a]; exact hy4a)
    (by rw [h2eq (a + n * h)]; exact hy4b) hsp hinterp ht
  exact hbd.trans_eq (by rw [splineUpperBound_apply]; ring)

/-- Alternative sharp repair of the Appendix error bound `|y''(t) - P_R(t)| ≤ 72 h⁴ M₆ = B_U`
for a clamped cubic spline `P_R` interpolating `y''` with endpoint derivatives
`y'''(x₀)` and `y'''(x_n)` on uniform knots `x_k = a + k h` (`n ≥ 2`, `h > 0`), without requiring
`y⁽⁴⁾` to vanish at the endpoints. -/
theorem appendix_error_bound_BU_clamped {y P_R : ℝ → ℝ} {a h M₆ : ℝ} {n : ℕ}
    {x : Fin (n + 1) → ℝ} {U : Set ℝ}
    (hn : 2 ≤ n) (hh : 0 < h) (hx : ∀ k : Fin (n + 1), x k = a + (k : ℝ) * h)
    (hU : IsOpen U) (hsub : Icc a (a + n * h) ⊆ U) (hy : ContDiffOn ℝ 6 y U)
    (hM₆ : ∀ z ∈ Icc a (a + n * h), |iteratedDeriv 6 y z| ≤ M₆)
    (hsp : NumericalAnalysis.IsClampedCubicSplineOn x (iteratedDeriv 2 y ∘ x)
      (iteratedDeriv 3 y (x 0)) (iteratedDeriv 3 y (x (Fin.last n))) P_R) :
    ∀ t ∈ Icc a (a + n * h), |iteratedDeriv 2 y t - P_R t| ≤ splineUpperBound M₆ h := by
  intro t ht
  have hf4 : ContDiffOn ℝ 4 (iteratedDeriv 2 y) U :=
    contDiffOn_iteratedDeriv_two_of_contDiffOn_six hU hy
  have h4eq : ∀ z : ℝ, iteratedDeriv 4 (iteratedDeriv 2 y) z = iteratedDeriv 6 y z :=
    fun z ↦ congrFun (iteratedDeriv_add_eq 4 2 y) z
  have hd3 : ∀ z : ℝ, deriv (iteratedDeriv 2 y) z = iteratedDeriv 3 y z :=
    fun z ↦ (congrFun (iteratedDeriv_succ (n := 2) (f := y)) z).symm
  have hsp' : NumericalAnalysis.IsClampedCubicSplineOn x (iteratedDeriv 2 y ∘ x)
      (deriv (iteratedDeriv 2 y) (x 0)) (deriv (iteratedDeriv 2 y) (x (Fin.last n))) P_R := by
    rwa [hd3 (x 0), hd3 (x (Fin.last n))]
  have hbd := NumericalAnalysis.abs_sub_clampedCubicSpline_birkhoffDeBoor_uniform hn hh hx hU
    hsub hf4 (fun z hz ↦ by rw [h4eq z]; exact hM₆ z hz) hsp' ht
  exact hbd.trans_eq (by rw [splineUpperBound_apply]; ring)

private theorem contDiff_firstOrderTaylor (y : ℝ → ℝ) (x₀ : ℝ) :
    ContDiff ℝ ⊤ (firstOrderTaylor y x₀) := by
  rw [firstOrderTaylor_def]
  fun_prop

private theorem iteratedDeriv_firstOrderTaylor_eq_zero (y : ℝ → ℝ) (x₀ : ℝ) :
    ∀ k : ℕ, 2 ≤ k → iteratedDeriv k (firstOrderTaylor y x₀) = fun _ ↦ 0
  | 0, hk => by omega
  | 1, hk => by omega
  | 2, _ => funext fun t ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, funext (deriv_firstOrderTaylor y x₀)]
    exact (hasDerivAt_const t (deriv y x₀)).deriv
  | k + 3, _ => funext fun t ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_firstOrderTaylor_eq_zero y x₀ (k + 2) (by omega)]
    exact (hasDerivAt_const t (0 : ℝ)).deriv

private theorem iteratedDeriv_actualRemainder_eq {y : ℝ → ℝ} {U : Set ℝ} {x₀ z : ℝ}
    (hU : IsOpen U) (hz : z ∈ U) {n k : ℕ} (hy : ContDiffOn ℝ n y U) (hk2 : 2 ≤ k) (hkn : k ≤ n) :
    iteratedDeriv k (actualRemainder y x₀) z = iteratedDeriv k y z := by
  have hy_at : ContDiffAt ℝ k y z :=
    (hy.contDiffAt (hU.mem_nhds hz)).of_le (by exact_mod_cast hkn)
  have hT_at : ContDiffAt ℝ k (firstOrderTaylor y x₀) z :=
    (contDiff_firstOrderTaylor y x₀).contDiffAt.of_le le_top
  rw [actualRemainder_def, iteratedDeriv_fun_sub hy_at hT_at,
    congrFun (iteratedDeriv_firstOrderTaylor_eq_zero y x₀ k hk2) z, sub_zero]

/-- End-to-end uniform error bound `Δ_{CS} ≤ 72 h⁴ M₄` when `P_R` is a natural cubic spline
interpolating the exact remainder `R_act(x) = y(x) - T₁(x)` on uniform knots `x_k = a + k h`
(`n ≥ 2`, `h > 0`) under the natural endpoint conditions `y''(a) = 0` and `y''(a + n h) = 0`. -/
theorem enhancedSplineSupError_natural_le {y P_R : ℝ → ℝ} {x₀ a h M₄ : ℝ} {n : ℕ}
    {x : Fin (n + 1) → ℝ} {U : Set ℝ}
    (hn : 2 ≤ n) (hh : 0 < h) (hx : ∀ k : Fin (n + 1), x k = a + (k : ℝ) * h)
    (hU : IsOpen U) (hsub : Icc a (a + n * h) ⊆ U) (hy : ContDiffOn ℝ 4 y U)
    (hM₄ : ∀ z ∈ Icc a (a + n * h), |iteratedDeriv 4 y z| ≤ M₄)
    (hy2a : iteratedDeriv 2 y a = 0) (hy2b : iteratedDeriv 2 y (a + n * h) = 0)
    (hsp : DirichletCurvature.IsNaturalCubicSpline a (a + n * h) x P_R)
    (hinterp : ∀ k : Fin (n + 1), P_R (x k) = actualRemainder y x₀ (x k)) :
    enhancedSplineSupError y P_R x₀ (Icc a (a + n * h)) ≤ splineUpperBound M₄ h := by
  have hab : a ≤ a + (n : ℝ) * h := by nlinarith [show (0 : ℝ) ≤ n by positivity]
  have hf4 : ContDiffOn ℝ 4 (actualRemainder y x₀) U := by
    rw [actualRemainder_def]
    exact hy.sub ((contDiff_firstOrderTaylor y x₀).of_le le_top).contDiffOn
  have hM₄' : ∀ z ∈ Icc a (a + n * h), |iteratedDeriv 4 (actualRemainder y x₀) z| ≤ M₄ := by
    intro z hz
    rw [iteratedDeriv_actualRemainder_eq hU (hsub hz) hy (by norm_num) le_rfl]
    exact hM₄ z hz
  have hf2a : iteratedDeriv 2 (actualRemainder y x₀) a = 0 := by
    rw [iteratedDeriv_actualRemainder_eq hU (hsub (left_mem_Icc.mpr hab)) hy le_rfl (by norm_num)]
    exact hy2a
  have hf2b : iteratedDeriv 2 (actualRemainder y x₀) (a + n * h) = 0 := by
    rw [iteratedDeriv_actualRemainder_eq hU (hsub (right_mem_Icc.mpr hab)) hy le_rfl (by norm_num)]
    exact hy2b
  rw [enhancedSplineSupError_apply]
  have hne : (Icc a (a + n * h)).Nonempty := ⟨a, left_mem_Icc.mpr hab⟩
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨t, ht, rfl⟩
  dsimp only
  rw [enhancedTaylorError_eq_actualRemainder_sub]
  exact (NumericalAnalysis.abs_sub_naturalCubicSpline_birkhoffDeBoor_uniform hn hh hx hU hsub
    hf4 hM₄' hf2a hf2b hsp hinterp ht).trans_eq (by rw [splineUpperBound_apply]; ring)

/-- End-to-end uniform error bound `Δ_{CS} ≤ 72 h⁴ M₄` for the canonical clamped cubic spline
`P_R = clampedCubicSplineFn x (actualRemainder y x₀)` on uniform knots `x_k = a + k h`
(`n ≥ 2`, `h > 0`), without requiring `y'' = 0` at the endpoints. -/
theorem enhancedSplineSupError_clamped_le {y : ℝ → ℝ} {x₀ a h M₄ : ℝ} {n : ℕ}
    {x : Fin (n + 1) → ℝ} {U : Set ℝ}
    (hn : 2 ≤ n) (hh : 0 < h) (hx : ∀ k : Fin (n + 1), x k = a + (k : ℝ) * h)
    (hU : IsOpen U) (hsub : Icc a (a + n * h) ⊆ U) (hy : ContDiffOn ℝ 4 y U)
    (hM₄ : ∀ z ∈ Icc a (a + n * h), |iteratedDeriv 4 y z| ≤ M₄) :
    enhancedSplineSupError y
      (NumericalAnalysis.clampedCubicSplineFn x (actualRemainder y x₀)) x₀
      (Icc a (a + n * h)) ≤ splineUpperBound M₄ h := by
  have hab : a ≤ a + (n : ℝ) * h := by nlinarith [show (0 : ℝ) ≤ n by positivity]
  have hf4 : ContDiffOn ℝ 4 (actualRemainder y x₀) U := by
    rw [actualRemainder_def]
    exact hy.sub ((contDiff_firstOrderTaylor y x₀).of_le le_top).contDiffOn
  have hM₄' : ∀ z ∈ Icc a (a + n * h), |iteratedDeriv 4 (actualRemainder y x₀) z| ≤ M₄ := by
    intro z hz
    rw [iteratedDeriv_actualRemainder_eq hU (hsub hz) hy (by norm_num) le_rfl]
    exact hM₄ z hz
  have hsp := NumericalAnalysis.isClampedCubicSplineOn_clampedCubicSpline (by omega : 1 ≤ n)
    (strictMono_of_uniform_knots hh hx) (actualRemainder y x₀ ∘ x)
    (deriv (actualRemainder y x₀) (x 0)) (deriv (actualRemainder y x₀) (x (Fin.last n)))
  rw [enhancedSplineSupError_apply]
  have hne : (Icc a (a + n * h)).Nonempty := ⟨a, left_mem_Icc.mpr hab⟩
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨t, ht, rfl⟩
  dsimp only
  rw [enhancedTaylorError_eq_actualRemainder_sub, NumericalAnalysis.clampedCubicSplineFn_def]
  exact (NumericalAnalysis.abs_sub_clampedCubicSpline_birkhoffDeBoor_uniform hn hh hx hU hsub
    hf4 hM₄' hsp ht).trans_eq (by rw [splineUpperBound_apply]; ring)

/-- Weighted spline error decomposition: when `P_R(t) = S(t) / 2 * (t - x₀)²` for an approximant
`S` to `y'' ∘ ξ`, the enhanced Taylor error satisfies
`|y(x) - (T₁(x) + P_R(x))| ≤ |ΔR(x)| + ((x - x₀)² / 2) |y''(ξ(x)) - S(x)|`. -/
theorem enhancedTaylorError_weighted_spline_le (y S ξ : ℝ → ℝ) (x₀ x : ℝ) :
    |enhancedTaylorError y (fun t ↦ S t / 2 * (t - x₀) ^ 2) x₀ x| ≤
      |remainderResidual y x₀ ξ x| + (x - x₀) ^ 2 / 2 * |iteratedDeriv 2 y (ξ x) - S x| := by
  have hle := abs_enhancedTaylorError_le y (fun t ↦ S t / 2 * (t - x₀) ^ 2) x₀ ξ x
  have hfac : |lagrangeApproxRemainder y x₀ ξ x - S x / 2 * (x - x₀) ^ 2| =
      (x - x₀) ^ 2 / 2 * |iteratedDeriv 2 y (ξ x) - S x| := by
    rw [lagrangeApproxRemainder_apply,
      show iteratedDeriv 2 y (ξ x) / 2 * (x - x₀) ^ 2 - S x / 2 * (x - x₀) ^ 2 =
        (x - x₀) ^ 2 / 2 * (iteratedDeriv 2 y (ξ x) - S x) by ring,
      abs_mul, abs_of_nonneg (by positivity)]
  rwa [hfac] at hle

/-! ### Analytical Evaluation on Table 1's Logarithmic Benchmark -/

/-- Fourth derivative `y₂⁽⁴⁾(x) = -6 (1 + x)⁻⁴` for `x > -1`. -/
theorem iteratedDeriv_four_exampleTwoFn {x : ℝ} (hx : -1 < x) :
    iteratedDeriv 4 exampleTwoFn x = -6 * ((1 + x) ^ 4)⁻¹ := by
  rw [iteratedDeriv_succ]
  have hnhds : Ioi (-1 : ℝ) ∈ nhds x := Ioi_mem_nhds hx
  have heq : iteratedDeriv 3 exampleTwoFn =ᶠ[nhds x] fun t ↦ 2 * ((1 + t) ^ 3)⁻¹ := by
    filter_upwards [hnhds] with t ht
    exact iteratedDeriv_three_exampleTwoFn ht
  rw [heq.deriv_eq]
  have hne : 1 + x ≠ 0 := by linarith
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 x := by
    simpa using (hasDerivAt_id x).const_add 1
  have hpow : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ 3) (3 * (1 + x) ^ 2) x := by
    convert h1.pow 3 using 1
    ring
  have hd : HasDerivAt (fun t : ℝ ↦ 2 * ((1 + t) ^ 3)⁻¹) (-6 * ((1 + x) ^ 4)⁻¹) x := by
    convert (hpow.inv (pow_ne_zero 3 hne)).const_mul 2 using 1
    field_simp [hne]
    ring
  exact hd.deriv

/-- Fifth derivative `y₂⁽⁵⁾(x) = 24 (1 + x)⁻⁵` for `x > -1`. -/
theorem iteratedDeriv_five_exampleTwoFn {x : ℝ} (hx : -1 < x) :
    iteratedDeriv 5 exampleTwoFn x = 24 * ((1 + x) ^ 5)⁻¹ := by
  rw [iteratedDeriv_succ]
  have hnhds : Ioi (-1 : ℝ) ∈ nhds x := Ioi_mem_nhds hx
  have heq : iteratedDeriv 4 exampleTwoFn =ᶠ[nhds x] fun t ↦ -6 * ((1 + t) ^ 4)⁻¹ := by
    filter_upwards [hnhds] with t ht
    exact iteratedDeriv_four_exampleTwoFn ht
  rw [heq.deriv_eq]
  have hne : 1 + x ≠ 0 := by linarith
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 x := by
    simpa using (hasDerivAt_id x).const_add 1
  have hpow : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ 4) (4 * (1 + x) ^ 3) x := by
    convert h1.pow 4 using 1
    ring
  have hd : HasDerivAt (fun t : ℝ ↦ -6 * ((1 + t) ^ 4)⁻¹) (24 * ((1 + x) ^ 5)⁻¹) x := by
    convert (hpow.inv (pow_ne_zero 4 hne)).const_mul (-6) using 1
    field_simp [hne]
    ring
  exact hd.deriv

/-- Sixth derivative `y₂⁽⁶⁾(x) = -120 (1 + x)⁻⁶` for `x > -1`. -/
theorem iteratedDeriv_six_exampleTwoFn {x : ℝ} (hx : -1 < x) :
    iteratedDeriv 6 exampleTwoFn x = -120 * ((1 + x) ^ 6)⁻¹ := by
  rw [iteratedDeriv_succ]
  have hnhds : Ioi (-1 : ℝ) ∈ nhds x := Ioi_mem_nhds hx
  have heq : iteratedDeriv 5 exampleTwoFn =ᶠ[nhds x] fun t ↦ 24 * ((1 + t) ^ 5)⁻¹ := by
    filter_upwards [hnhds] with t ht
    exact iteratedDeriv_five_exampleTwoFn ht
  rw [heq.deriv_eq]
  have hne : 1 + x ≠ 0 := by linarith
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 x := by
    simpa using (hasDerivAt_id x).const_add 1
  have hpow : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ 5) (5 * (1 + x) ^ 4) x := by
    convert h1.pow 5 using 1
    ring
  have hd : HasDerivAt (fun t : ℝ ↦ 24 * ((1 + t) ^ 5)⁻¹) (-120 * ((1 + x) ^ 6)⁻¹) x := by
    convert (hpow.inv (pow_ne_zero 5 hne)).const_mul 24 using 1
    field_simp [hne]
    ring
  exact hd.deriv

/-- Closed-form fifth-degree Taylor polynomial
`T₅(x) = x - x² / 2 + x³ / 3 - x⁴ / 4 + x⁵ / 5` of `y₂(x) = log(1 + x)` at `x₀ = 0`. -/
theorem fifthOrderTaylor_exampleTwoFn (x : ℝ) :
    fifthOrderTaylor exampleTwoFn 0 x =
      x - x ^ 2 / 2 + x ^ 3 / 3 - x ^ 4 / 4 + x ^ 5 / 5 := by
  have h0 : exampleTwoFn 0 = 0 := by simp [exampleTwoFn_apply]
  have h1 : iteratedDeriv 1 exampleTwoFn 0 = 1 := by
    rw [iteratedDeriv_one, deriv_exampleTwoFn (by norm_num)]
    norm_num
  have h2 : iteratedDeriv 2 exampleTwoFn 0 = -1 := by
    rw [iteratedDeriv_two_exampleTwoFn (by norm_num)]
    norm_num
  have h3 : iteratedDeriv 3 exampleTwoFn 0 = 2 := by
    rw [iteratedDeriv_three_exampleTwoFn (by norm_num)]
    norm_num
  have h4 : iteratedDeriv 4 exampleTwoFn 0 = -6 := by
    rw [iteratedDeriv_four_exampleTwoFn (by norm_num)]
    norm_num
  have h5 : iteratedDeriv 5 exampleTwoFn 0 = 24 := by
    rw [iteratedDeriv_five_exampleTwoFn (by norm_num)]
    norm_num
  simp only [fifthOrderTaylor_apply, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, iteratedDeriv_zero, h0, h1, h2, h3, h4, h5, sub_zero]
  norm_num [Nat.factorial]
  ring

/-- Exact fifth-degree Taylor supremum error `Δ_T = 53380 / 3 - log 11` (`≈ 1.779 × 10⁴`,
reported as `1.8 × 10⁴` in Table 1) for `y₂(x) = log(1 + x)` on `[0, 10]`. -/
theorem taylorFifthSupError_exampleTwoFn :
    taylorFifthSupError exampleTwoFn 0 (Icc 0 10) = 53380 / 3 - Real.log 11 ∧
      17790 < taylorFifthSupError exampleTwoFn 0 (Icc 0 10) ∧
      taylorFifthSupError exampleTwoFn 0 (Icc 0 10) < 17794 := by
  let g : ℝ → ℝ := fun t ↦
    t - t ^ 2 / 2 + t ^ 3 / 3 - t ^ 4 / 4 + t ^ 5 / 5 - Real.log (1 + t)
  have hg_eq : ∀ t : ℝ, fifthOrderTaylor exampleTwoFn 0 t - exampleTwoFn t = g t := by
    intro t
    rw [fifthOrderTaylor_exampleTwoFn t, exampleTwoFn_apply]
  have hg_cont : ContinuousOn g (Icc 0 10) := by
    refine (((((continuousOn_id.sub ((continuousOn_id.pow 2).div_const 2)).add
      ((continuousOn_id.pow 3).div_const 3)).sub
      ((continuousOn_id.pow 4).div_const 4)).add
      ((continuousOn_id.pow 5).div_const 5)).sub
      ((continuousOn_const.add continuousOn_id).log ?_))
    intro t ht
    dsimp
    linarith [ht.1]
  have hg_deriv : ∀ t : ℝ, -1 < t → HasDerivAt g (t ^ 5 / (1 + t)) t := by
    intro t ht
    have hne : 1 + t ≠ 0 := by linarith
    have h1 : HasDerivAt (fun u : ℝ ↦ 1 + u) 1 t := by
      simpa using (hasDerivAt_id t).const_add 1
    have hd := (((((hasDerivAt_id t).sub (((hasDerivAt_id t).pow 2).div_const 2)).add
      (((hasDerivAt_id t).pow 3).div_const 3)).sub
      (((hasDerivAt_id t).pow 4).div_const 4)).add
      (((hasDerivAt_id t).pow 5).div_const 5)).sub (h1.log hne)
    convert hd using 1
    · ext u
      simp [g]
    · simp only [id_eq, Nat.cast_ofNat]
      field_simp [hne]
      ring
  have hg_mono : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v → v ≤ 10 → g u ≤ g v := by
    intro u v hu huv hv
    rcases eq_or_lt_of_le huv with rfl | hlt
    · exact le_rfl
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g (fun t ↦ t ^ 5 / (1 + t)) hlt
        (hg_cont.mono (Icc_subset_Icc hu hv))
        (fun t ht ↦ hg_deriv t (by linarith [ht.1]))
      have hvu : 0 < v - u := sub_pos.mpr hlt
      have hc_nonneg : 0 ≤ c ^ 5 / (1 + c) :=
        div_nonneg (pow_nonneg (by linarith [hc.1]) 5) (by linarith [hc.1])
      rw [eq_div_iff hvu.ne'] at hslope
      have hdiff : 0 ≤ g v - g u := by
        rw [← hslope]
        exact mul_nonneg hc_nonneg hvu.le
      linarith
  have hg0 : g 0 = 0 := by simp [g]
  have hg10 : g 10 = 53380 / 3 - Real.log 11 := by norm_num [g]
  have hpt_le : ∀ x ∈ Icc (0 : ℝ) 10,
      |exampleTwoFn x - fifthOrderTaylor exampleTwoFn 0 x| ≤ 53380 / 3 - Real.log 11 := by
    intro x hx
    have hnonneg : 0 ≤ g x := hg0 ▸ hg_mono le_rfl hx.1 hx.2
    have hle10 : g x ≤ g 10 := hg_mono hx.1 hx.2 le_rfl
    have habs : |exampleTwoFn x - fifthOrderTaylor exampleTwoFn 0 x| = g x := by
      rw [← abs_neg, neg_sub, hg_eq, abs_of_nonneg hnonneg]
    rw [habs, ← hg10]
    exact hle10
  have h10_nonneg : 0 ≤ 53380 / 3 - Real.log 11 := by
    rw [← hg10, ← hg0]
    exact hg_mono le_rfl (by norm_num) le_rfl
  have h10_val : |exampleTwoFn 10 - fifthOrderTaylor exampleTwoFn 0 10| =
      53380 / 3 - Real.log 11 := by
    rw [← abs_neg, neg_sub, hg_eq, hg10, abs_of_nonneg h10_nonneg]
  have hsup : taylorFifthSupError exampleTwoFn 0 (Icc 0 10) = 53380 / 3 - Real.log 11 := by
    rw [taylorFifthSupError_apply]
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨|exampleTwoFn 10 - fifthOrderTaylor exampleTwoFn 0 10|,
        10, ⟨by norm_num, by norm_num⟩, rfl⟩ ?_
      rintro _ ⟨x, hx, rfl⟩
      exact hpt_le x hx
    · refine le_csSup ⟨53380 / 3 - Real.log 11, ?_⟩ ⟨10, ⟨by norm_num, by norm_num⟩, h10_val⟩
      rintro _ ⟨x, hx, rfl⟩
      exact hpt_le x hx
  have hlog_pos : 0 < Real.log 11 := Real.log_pos (by norm_num)
  have hexp3 : Real.exp 3 = Real.exp 1 ^ 3 := by
    rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, Real.exp_add, Real.exp_add]
    ring
  have h11_lt_exp3 : (11 : ℝ) < Real.exp 3 := by
    have hgt : (2.7182818283 : ℝ) ^ 3 < Real.exp 1 ^ 3 :=
      pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by norm_num)
    rw [← hexp3] at hgt
    linarith
  have hlog_lt_three : Real.log 11 < 3 := by
    have h := Real.log_lt_log (by norm_num) h11_lt_exp3
    rwa [Real.log_exp] at h
  refine ⟨hsup, ?_, ?_⟩ <;> linarith

/-- On `I = [0, 10]`, `|y₂⁽⁶⁾(x)| ≤ 120` with equality at `x = 0`. -/
theorem abs_iteratedDeriv_six_exampleTwoFn_le {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 10) :
    |iteratedDeriv 6 exampleTwoFn x| ≤ 120 ∧ |iteratedDeriv 6 exampleTwoFn 0| = 120 := by
  have hx_gt : -1 < x := by linarith [hx.1]
  have h1x_ge : (1 : ℝ) ≤ 1 + x := by linarith [hx.1]
  have hpow_ge : (1 : ℝ) ≤ (1 + x) ^ 6 := one_le_pow₀ h1x_ge
  have hinv_le : ((1 + x) ^ 6)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hpow_ge
  have hinv_nonneg : 0 ≤ ((1 + x) ^ 6)⁻¹ := by positivity
  refine ⟨?_, ?_⟩
  · rw [iteratedDeriv_six_exampleTwoFn hx_gt, abs_mul, abs_of_nonpos (by norm_num),
      abs_of_nonneg hinv_nonneg]
    linarith
  · rw [iteratedDeriv_six_exampleTwoFn (by norm_num)]
    norm_num

/-- Explicit evaluation of Table 1's error upper bound `B_U` for `y₂(x) = log(1 + x)` on
`[0, 10]` with `10000` uniform intervals (`h = 10 / 10000 = 10⁻³`):
`B_U = 72 · (10⁻³)⁴ · 120 = 8.64 × 10⁻⁹`. -/
theorem exampleTwo_splineUpperBound_eval :
    splineUpperBound 120 (10 / 10000 : ℝ) = 864 / (10 : ℝ) ^ 11 := by
  norm_num [splineUpperBound_apply]

/-! ### Analytical Evaluation on Table 1's Exponential–Trigonometric Benchmark -/

/-- Helper for differentiating `t ↦ exp(t / 5) * (a * sin t + b * cos t)`. -/
private theorem hasDerivAt_exp_div_five_mul_trig (a b x : ℝ) :
    HasDerivAt (fun t ↦ Real.exp (t / 5) * (a * Real.sin t + b * Real.cos t))
      (Real.exp (x / 5) * ((a / 5 - b) * Real.sin x + (a + b / 5) * Real.cos x)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp (t / 5)) (Real.exp (x / 5) * (1 / 5)) x := by
    have hd : HasDerivAt (fun t : ℝ ↦ t / 5) (1 / 5) x := by
      simpa using (hasDerivAt_id x).div_const 5
    exact (Real.hasDerivAt_exp (x / 5)).comp x hd
  have h2 : HasDerivAt (fun t : ℝ ↦ a * Real.sin t + b * Real.cos t)
      (a * Real.cos x + b * (-Real.sin x)) x :=
    ((Real.hasDerivAt_sin x).const_mul a).add ((Real.hasDerivAt_cos x).const_mul b)
  convert h1.mul h2 using 1
  ring

/-- Fourth derivative `y₁⁽⁴⁾(x) = exp(x / 5) ((476 / 625) sin x - (96 / 125) cos x)`. -/
theorem iteratedDeriv_four_exampleOneFn (x : ℝ) :
    iteratedDeriv 4 exampleOneFn x =
      Real.exp (x / 5) * (476 / 625 * Real.sin x + -96 / 125 * Real.cos x) := by
  rw [iteratedDeriv_succ]
  have hfn : iteratedDeriv 3 exampleOneFn =
      fun t ↦ Real.exp (t / 5) * (-74 / 125 * Real.sin t + -22 / 25 * Real.cos t) := by
    ext t
    exact iteratedDeriv_three_exampleOneFn t
  rw [hfn]
  convert (hasDerivAt_exp_div_five_mul_trig (-74 / 125) (-22 / 25) x).deriv using 1
  ring

/-- Fifth derivative `y₁⁽⁵⁾(x) = exp(x / 5) ((2876 / 3125) sin x + (76 / 125) cos x)`. -/
theorem iteratedDeriv_five_exampleOneFn (x : ℝ) :
    iteratedDeriv 5 exampleOneFn x =
      Real.exp (x / 5) * (2876 / 3125 * Real.sin x + 76 / 125 * Real.cos x) := by
  rw [iteratedDeriv_succ]
  have hfn : iteratedDeriv 4 exampleOneFn =
      fun t ↦ Real.exp (t / 5) * (476 / 625 * Real.sin t + -96 / 125 * Real.cos t) := by
    ext t
    exact iteratedDeriv_four_exampleOneFn t
  rw [hfn]
  convert (hasDerivAt_exp_div_five_mul_trig (476 / 625) (-96 / 125) x).deriv using 1
  ring

/-- Sixth derivative `y₁⁽⁶⁾(x) = exp(x / 5) ((-6624 / 15625) sin x + (3256 / 3125) cos x)`. -/
theorem iteratedDeriv_six_exampleOneFn (x : ℝ) :
    iteratedDeriv 6 exampleOneFn x =
      Real.exp (x / 5) * (-6624 / 15625 * Real.sin x + 3256 / 3125 * Real.cos x) := by
  rw [iteratedDeriv_succ]
  have hfn : iteratedDeriv 5 exampleOneFn =
      fun t ↦ Real.exp (t / 5) * (2876 / 3125 * Real.sin t + 76 / 125 * Real.cos t) := by
    ext t
    exact iteratedDeriv_five_exampleOneFn t
  rw [hfn]
  convert (hasDerivAt_exp_div_five_mul_trig (2876 / 3125) (76 / 125) x).deriv using 1
  ring

/-- Uniform sixth-derivative bound `|y₁⁽⁶⁾(x)| ≤ (26 / 25)³ exp(2)` on `[1, 10]`. -/
theorem abs_iteratedDeriv_six_exampleOneFn_le {x : ℝ} (hx : x ∈ Icc (1 : ℝ) 10) :
    |iteratedDeriv 6 exampleOneFn x| ≤ (26 / 25 : ℝ) ^ 3 * Real.exp 2 := by
  rw [iteratedDeriv_six_exampleOneFn, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hexp : Real.exp (x / 5) ≤ Real.exp 2 := Real.exp_le_exp.mpr (by linarith [hx.2])
  have htrig_sq : (-6624 / 15625 * Real.sin x + 3256 / 3125 * Real.cos x) ^ 2 ≤
      ((26 / 25 : ℝ) ^ 3) ^ 2 := by
    have hcs : (-6624 / 15625 * Real.sin x + 3256 / 3125 * Real.cos x) ^ 2 ≤
        ((-6624 / 15625 : ℝ) ^ 2 + (3256 / 3125 : ℝ) ^ 2) *
          (Real.cos x ^ 2 + Real.sin x ^ 2) := by
      nlinarith [sq_nonneg (-6624 / 15625 * Real.cos x - 3256 / 3125 * Real.sin x)]
    rw [Real.cos_sq_add_sin_sq, mul_one] at hcs
    exact hcs.trans_eq (by norm_num)
  have htrig : |-6624 / 15625 * Real.sin x + 3256 / 3125 * Real.cos x| ≤ (26 / 25 : ℝ) ^ 3 :=
    abs_le.mpr (abs_le_of_sq_le_sq' htrig_sq (by positivity))
  rw [mul_comm ((26 / 25 : ℝ) ^ 3) (Real.exp 2)]
  exact mul_le_mul hexp htrig (abs_nonneg _) (Real.exp_pos 2).le

/-- Explicit upper bound verification `B_U < 5.1 × 10⁻¹⁰` for Table 1 Row 1
(`y₁(x) = exp(x / 5) sin x` on `[1, 10]` with `h = 9 / 10000`). -/
theorem exampleOne_splineUpperBound_eval :
    splineUpperBound ((26 / 25 : ℝ) ^ 3 * Real.exp 2) (9 / 10000 : ℝ) <
      51 / (10 : ℝ) ^ 11 := by
  have hexp2 : Real.exp 2 = Real.exp 1 ^ 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add, sq]
  have hexp2_lt : Real.exp 2 < (2.7182818286 : ℝ) ^ 2 := by
    rw [hexp2]
    exact pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by norm_num)
  rw [splineUpperBound_apply]
  calc
    72 * (9 / 10000 : ℝ) ^ 4 * ((26 / 25 : ℝ) ^ 3 * Real.exp 2)
        < 72 * (9 / 10000 : ℝ) ^ 4 * ((26 / 25 : ℝ) ^ 3 * (2.7182818286 : ℝ) ^ 2) := by
          gcongr
    _ < 51 / (10 : ℝ) ^ 11 := by norm_num

/-- Closed-form fifth-degree Taylor polynomial of `y₁(x) = exp(x / 5) sin x` around `x₀ = 1`. -/
theorem fifthOrderTaylor_exampleOneFn (x : ℝ) :
    fifthOrderTaylor exampleOneFn 1 x =
      Real.exp (1 / 5) * (
        Real.sin 1 +
        (Real.sin 1 / 5 + Real.cos 1) * (x - 1) +
        (-12 / 25 * Real.sin 1 + 1 / 5 * Real.cos 1) * (x - 1) ^ 2 +
        (-37 / 375 * Real.sin 1 + -11 / 75 * Real.cos 1) * (x - 1) ^ 3 +
        (119 / 3750 * Real.sin 1 + -4 / 125 * Real.cos 1) * (x - 1) ^ 4 +
        (719 / 93750 * Real.sin 1 + 19 / 3750 * Real.cos 1) * (x - 1) ^ 5) := by
  have h0 : exampleOneFn 1 = Real.exp (1 / 5) * Real.sin 1 := by simp [exampleOneFn_apply]
  have h1 : iteratedDeriv 1 exampleOneFn 1 =
      Real.exp (1 / 5) * (Real.sin 1 / 5 + Real.cos 1) := by
    rw [iteratedDeriv_one, deriv_exampleOneFn]
  have h2 := iteratedDeriv_two_exampleOneFn 1
  have h3 := iteratedDeriv_three_exampleOneFn 1
  have h4 := iteratedDeriv_four_exampleOneFn 1
  have h5 := iteratedDeriv_five_exampleOneFn 1
  simp only [fifthOrderTaylor_apply, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, iteratedDeriv_zero, h0, h1, h2, h3, h4, h5]
  norm_num [Nat.factorial]
  ring

private theorem sin_ten_bounds : (-0.55 : ℝ) < Real.sin 10 ∧ Real.sin 10 < -0.54 := by
  obtain ⟨⟨hs1_lo, hs1_hi⟩, ⟨hc1_lo, hc1_hi⟩, _⟩ := sin_cos_exp_at_one_bounds
  obtain ⟨hs3_lo, hs3_hi, hc3_lo, hc3_hi⟩ := trig_sample_bounds.2.2.2.2.1
  have hs6 : Real.sin 6 = 2 * Real.sin 3 * Real.cos 3 := by
    rw [show (6 : ℝ) = 3 + 3 by norm_num, Real.sin_add]; ring
  have hc6 : Real.cos 6 = 2 * Real.cos 3 ^ 2 - 1 := by
    rw [show (6 : ℝ) = 3 + 3 by norm_num, Real.cos_add]
    nlinarith [Real.sin_sq_add_cos_sq 3]
  have hs6_b : (-0.280 : ℝ) < Real.sin 6 ∧ Real.sin 6 < -0.279 := by
    rw [hs6]; constructor <;> nlinarith
  have hc6_b : (0.959 : ℝ) < Real.cos 6 ∧ Real.cos 6 < 0.961 := by
    rw [hc6]; constructor <;> nlinarith
  have hs9 : Real.sin 9 = Real.sin 6 * Real.cos 3 + Real.cos 6 * Real.sin 3 := by
    rw [show (9 : ℝ) = 6 + 3 by norm_num, Real.sin_add]
  have hc9 : Real.cos 9 = Real.cos 6 * Real.cos 3 - Real.sin 6 * Real.sin 3 := by
    rw [show (9 : ℝ) = 6 + 3 by norm_num, Real.cos_add]
  have hs9_b : (0.411 : ℝ) < Real.sin 9 ∧ Real.sin 9 < 0.414 := by
    rw [hs9]; constructor <;> nlinarith
  have hc9_b : (-0.913 : ℝ) < Real.cos 9 ∧ Real.cos 9 < -0.909 := by
    rw [hc9]; constructor <;> nlinarith
  have hs10 : Real.sin 10 = Real.sin 9 * Real.cos 1 + Real.cos 9 * Real.sin 1 := by
    rw [show (10 : ℝ) = 9 + 1 by norm_num, Real.sin_add]
  rw [hs10]
  constructor <;> nlinarith

private theorem exampleOne_taylor_diff_at_ten_bounds :
    575 < fifthOrderTaylor exampleOneFn 1 10 - exampleOneFn 10 ∧
      fifthOrderTaylor exampleOneFn 1 10 - exampleOneFn 10 < 580 := by
  obtain ⟨⟨hs1_lo, hs1_hi⟩, ⟨hc1_lo, hc1_hi⟩, ⟨he_lo, he_hi⟩⟩ := sin_cos_exp_at_one_bounds
  obtain ⟨hs10_lo, hs10_hi⟩ := sin_ten_bounds
  have hT10_eq : fifthOrderTaylor exampleOneFn 1 10 =
      Real.exp (1 / 5) *
        ((8641576 / 15625 : ℝ) * Real.sin 1 + (9387 / 1250 : ℝ) * Real.cos 1) := by
    rw [fifthOrderTaylor_exampleOneFn]
    ring
  have hlin_b : (469.4 : ℝ) <
      (8641576 / 15625 : ℝ) * Real.sin 1 + (9387 / 1250 : ℝ) * Real.cos 1 ∧
      (8641576 / 15625 : ℝ) * Real.sin 1 + (9387 / 1250 : ℝ) * Real.cos 1 < 469.5 := by
    constructor <;> linarith
  have hT10_b : (573.3 : ℝ) < fifthOrderTaylor exampleOneFn 1 10 ∧
      fifthOrderTaylor exampleOneFn 1 10 < 573.5 := by
    rw [hT10_eq]
    constructor <;> nlinarith
  have hexp2_eq : Real.exp 2 = Real.exp 1 ^ 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add, sq]
  have hexp2_lo : (7.38 : ℝ) < Real.exp 2 := by
    rw [hexp2_eq]
    have h := pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by norm_num : 2 ≠ 0)
    linarith
  have hexp2_hi : Real.exp 2 < 7.40 := exp_sample_bounds.2.2.2.2.2.2.2.2.2.1
  have hy10_eq : exampleOneFn 10 = Real.exp 2 * Real.sin 10 := by
    rw [exampleOneFn_apply, show (10 : ℝ) / 5 = 2 by norm_num]
  have hy10_b : (-4.10 : ℝ) < exampleOneFn 10 ∧ exampleOneFn 10 < -3.98 := by
    rw [hy10_eq]
    constructor <;> nlinarith
  constructor <;> linarith

private theorem abs_exampleOne_sub_fifthOrderTaylor_le_on_Icc_one_seven {x : ℝ}
    (hx : x ∈ Icc (1 : ℝ) 7) :
    |exampleOneFn x - fifthOrderTaylor exampleOneFn 1 x| < 540 := by
  rcases eq_or_lt_of_le hx.1 with rfl | hlt
  · rw [fifthOrderTaylor_exampleOneFn, exampleOneFn_apply]
    norm_num
  · obtain ⟨c, hc, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
      (x₀ := (1 : ℝ)) (x := x) (n := 5) hlt.ne (contDiff_exampleOneFn.contDiffOn.of_le le_top)
    rw [uIoo_of_lt hlt] at hc
    rw [← fifthOrderTaylor_eq_taylorWithinEval (uniqueDiffOn_uIcc hlt.ne) left_mem_uIcc
      (contDiff_exampleOneFn.contDiffAt.of_le le_top) x] at hrem
    have hc_mem : c ∈ Icc (1 : ℝ) 10 := ⟨hc.1.le, hc.2.le.trans (hx.2.trans (by norm_num))⟩
    have hc_bd := abs_iteratedDeriv_six_exampleOneFn_le hc_mem
    have hpow : (x - 1) ^ 6 ≤ (6 : ℝ) ^ 6 :=
      pow_le_pow_left₀ (sub_nonneg.mpr hx.1) (by linarith [hx.2]) 6
    have hexp2_hi : Real.exp 2 < 7.40 := exp_sample_bounds.2.2.2.2.2.2.2.2.2.1
    have hfac : ((6 : ℕ)! : ℝ) = 720 := by norm_num [Nat.factorial]
    have habs : |exampleOneFn x - fifthOrderTaylor exampleOneFn 1 x| =
        |iteratedDeriv 6 exampleOneFn c| * (x - 1) ^ 6 / 720 := by
      rw [hrem, show (5 : ℕ) + 1 = 6 from rfl, hfac, abs_div, abs_mul,
        abs_of_nonneg (pow_nonneg (sub_nonneg.mpr hx.1) 6),
        abs_of_pos (by norm_num : (0 : ℝ) < 720)]
    rw [habs]
    have hstep1 : |iteratedDeriv 6 exampleOneFn c| * (x - 1) ^ 6 / 720 ≤
        (26 / 25 : ℝ) ^ 3 * Real.exp 2 * (6 : ℝ) ^ 6 / 720 := by
      gcongr
    have hstep2 : (26 / 25 : ℝ) ^ 3 * Real.exp 2 * (6 : ℝ) ^ 6 / 720 < 540 := by
      have hpos : (0 : ℝ) < (26 / 25 : ℝ) ^ 3 * (6 : ℝ) ^ 6 / 720 := by positivity
      nlinarith
    linarith

private theorem hasDerivAt_fifthOrderTaylor_sub_exampleOneFn_pos {t : ℝ}
    (ht : t ∈ Icc (7 : ℝ) 10) :
    0 < deriv (fun s ↦ fifthOrderTaylor exampleOneFn 1 s - exampleOneFn s) t := by
  let c₁ := Real.exp (1 / 5) * (Real.sin 1 / 5 + Real.cos 1)
  let c₂ := Real.exp (1 / 5) * (-12 / 25 * Real.sin 1 + 1 / 5 * Real.cos 1)
  let c₃ := Real.exp (1 / 5) * (-37 / 375 * Real.sin 1 + -11 / 75 * Real.cos 1)
  let c₄ := Real.exp (1 / 5) * (119 / 3750 * Real.sin 1 + -4 / 125 * Real.cos 1)
  let c₅ := Real.exp (1 / 5) * (719 / 93750 * Real.sin 1 + 19 / 3750 * Real.cos 1)
  have hT_eq : fifthOrderTaylor exampleOneFn 1 =
      fun s ↦ Real.exp (1 / 5) * Real.sin 1 + c₁ * (s - 1) + c₂ * (s - 1) ^ 2 +
        c₃ * (s - 1) ^ 3 + c₄ * (s - 1) ^ 4 + c₅ * (s - 1) ^ 5 := funext fun s ↦ by
    rw [fifthOrderTaylor_exampleOneFn]; dsimp [c₁, c₂, c₃, c₄, c₅]; ring
  have hdu : HasDerivAt (fun s : ℝ ↦ s - 1) 1 t := (hasDerivAt_id t).sub_const 1
  have hT_hd : HasDerivAt (fifthOrderTaylor exampleOneFn 1)
      (c₁ + 2 * c₂ * (t - 1) + 3 * c₃ * (t - 1) ^ 2 + 4 * c₄ * (t - 1) ^ 3 +
        5 * c₅ * (t - 1) ^ 4) t := by
    rw [hT_eq]
    have h0 := hasDerivAt_const t (Real.exp (1 / 5) * Real.sin 1)
    have h1 := hdu.const_mul c₁
    have h2 := (hdu.pow 2).const_mul c₂
    have h3 := (hdu.pow 3).const_mul c₃
    have h4 := (hdu.pow 4).const_mul c₄
    have h5 := (hdu.pow 5).const_mul c₅
    exact (((((h0.add h1).add h2).add h3).add h4).add h5).congr_deriv (by ring)
  have hy_hd : HasDerivAt exampleOneFn (deriv exampleOneFn t) t :=
    (contDiff_exampleOneFn.differentiable (by norm_num) t).hasDerivAt
  rw [(hT_hd.fun_sub hy_hd).deriv]
  obtain ⟨⟨hs1_lo, hs1_hi⟩, ⟨hc1_lo, hc1_hi⟩, ⟨he_lo, he_hi⟩⟩ := sin_cos_exp_at_one_bounds
  have hc1 : (0.86 : ℝ) < c₁ := by dsimp [c₁]; nlinarith
  have hc2 : (-0.362 : ℝ) < c₂ := by dsimp [c₂]; nlinarith
  have hc3 : (-0.199 : ℝ) < c₃ := by dsimp [c₃]; nlinarith
  have hc4 : (0.0114 : ℝ) < c₄ := by dsimp [c₄]; nlinarith
  have hc5 : (0.0112 : ℝ) < c₅ := by dsimp [c₅]; nlinarith
  set u : ℝ := t - 1
  have hu6 : (6 : ℝ) ≤ u := by dsimp [u]; linarith [ht.1]
  have hT'_lo : (57 : ℝ) <
      c₁ + 2 * c₂ * u + 3 * c₃ * u ^ 2 + 4 * c₄ * u ^ 3 + 5 * c₅ * u ^ 4 := by
    have hpoly : (0.86 : ℝ) - 0.724 * u - 0.597 * u ^ 2 + 0.0456 * u ^ 3 + 0.056 * u ^ 4 <
        c₁ + 2 * c₂ * u + 3 * c₃ * u ^ 2 + 4 * c₄ * u ^ 3 + 5 * c₅ * u ^ 4 := by
      have h1 : -0.724 * u < 2 * c₂ * u := by nlinarith
      have h2 : -0.597 * u ^ 2 < 3 * c₃ * u ^ 2 := by
        nlinarith [sq_pos_of_pos (by linarith : 0 < u)]
      have h3 : 0.0456 * u ^ 3 < 4 * c₄ * u ^ 3 := by
        nlinarith [pow_pos (by linarith : (0 : ℝ) < u) 3]
      have h4 : 0.056 * u ^ 4 < 5 * c₅ * u ^ 4 := by
        nlinarith [pow_pos (by linarith : (0 : ℝ) < u) 4]
      linarith
    set d : ℝ := u - 6
    have hd0 : 0 ≤ d := by dsimp [d]; linarith
    have hid : (0.86 : ℝ) - 0.724 * u - 0.597 * u ^ 2 + 0.0456 * u ^ 3 + 0.056 * u ^ 4 =
        57.4496 + 45.4208 * d + 12.3198 * d ^ 2 + 1.3896 * d ^ 3 + 0.056 * d ^ 4 := by
      dsimp [d]; ring
    have hd2 : 0 ≤ d ^ 2 := sq_nonneg d
    have hd3 : 0 ≤ d ^ 3 := pow_nonneg hd0 3
    have hd4 : 0 ≤ d ^ 4 := pow_nonneg hd0 4
    linarith
  have hy'_ub : deriv exampleOneFn t < 9 := by
    rw [deriv_exampleOneFn]
    have hexp : Real.exp (t / 5) < 7.40 :=
      (Real.exp_le_exp.mpr (by linarith [ht.2] : t / 5 ≤ 2)).trans_lt
        exp_sample_bounds.2.2.2.2.2.2.2.2.2.1
    have htrig : Real.sin t / 5 + Real.cos t ≤ 6 / 5 := by
      linarith [Real.sin_le_one t, Real.cos_le_one t]
    have h1 : Real.exp (t / 5) * (Real.sin t / 5 + Real.cos t) ≤ Real.exp (t / 5) * (6 / 5) :=
      mul_le_mul_of_nonneg_left htrig (Real.exp_pos _).le
    linarith
  linarith

/-- Exact fifth-degree Taylor supremum error `Δ_T = T₅(10) - y₁(10)` (`∈ (575, 580)`, reported as
`5.8 × 10²` in Table 1 Row 1) for `y₁(x) = exp(x / 5) sin x` on `[1, 10]`. -/
theorem taylorFifthSupError_exampleOneFn :
    taylorFifthSupError exampleOneFn 1 (Icc 1 10) =
        fifthOrderTaylor exampleOneFn 1 10 - exampleOneFn 10 ∧
      575 < taylorFifthSupError exampleOneFn 1 (Icc 1 10) ∧
      taylorFifthSupError exampleOneFn 1 (Icc 1 10) < 580 := by
  let g : ℝ → ℝ := fun t ↦ fifthOrderTaylor exampleOneFn 1 t - exampleOneFn t
  obtain ⟨hg10_lo, hg10_hi⟩ := exampleOne_taylor_diff_at_ten_bounds
  have hg_cont : Continuous g := by
    have hT : Continuous (fifthOrderTaylor exampleOneFn 1) := by
      rw [funext fifthOrderTaylor_exampleOneFn]
      fun_prop
    exact hT.sub contDiff_exampleOneFn.continuous
  have hg_diff : ∀ t : ℝ, DifferentiableAt ℝ g t := fun t ↦ by
    have hT : DifferentiableAt ℝ (fifthOrderTaylor exampleOneFn 1) t := by
      rw [funext fifthOrderTaylor_exampleOneFn]
      fun_prop
    exact hT.sub (contDiff_exampleOneFn.differentiable (by norm_num) t)
  have hg_mono : ∀ {u v : ℝ}, 7 ≤ u → u ≤ v → v ≤ 10 → g u ≤ g v := by
    intro u v hu huv hv
    rcases eq_or_lt_of_le huv with rfl | hlt
    · exact le_rfl
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g (deriv g) hlt
        hg_cont.continuousOn (fun t _ ↦ (hg_diff t).hasDerivAt)
      have hvu : 0 < v - u := sub_pos.mpr hlt
      have hc_pos : 0 < deriv g c :=
        hasDerivAt_fifthOrderTaylor_sub_exampleOneFn_pos ⟨by linarith [hc.1], by linarith [hc.2]⟩
      rw [eq_div_iff hvu.ne'] at hslope
      have : 0 < g v - g u := by
        rw [← hslope]
        exact mul_pos hc_pos hvu
      linarith
  have hpt_le : ∀ x ∈ Icc (1 : ℝ) 10,
      |exampleOneFn x - fifthOrderTaylor exampleOneFn 1 x| ≤ g 10 := by
    intro x hx
    by_cases hx7 : x ≤ 7
    · exact (abs_exampleOne_sub_fifthOrderTaylor_le_on_Icc_one_seven ⟨hx.1, hx7⟩).le.trans
        (by linarith)
    · have h7x : 7 ≤ x := le_of_not_ge hx7
      have h7_bd := abs_exampleOne_sub_fifthOrderTaylor_le_on_Icc_one_seven
        ⟨by norm_num, le_rfl⟩
      have hg7_ge : -540 < g 7 := by
        have h := abs_lt.mp h7_bd
        dsimp [g]
        linarith [h.2]
      have hgx_ge : -g 10 ≤ g x := by
        have h := hg_mono le_rfl h7x hx.2
        linarith
      have hgx_le : g x ≤ g 10 := hg_mono h7x hx.2 le_rfl
      rw [← abs_neg, neg_sub]
      exact abs_le.mpr ⟨hgx_ge, hgx_le⟩
  have h10_val : |exampleOneFn 10 - fifthOrderTaylor exampleOneFn 1 10| = g 10 := by
    rw [← abs_neg, neg_sub]
    exact abs_of_pos (by linarith)
  have hsup : taylorFifthSupError exampleOneFn 1 (Icc 1 10) = g 10 := by
    rw [taylorFifthSupError_apply]
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨|exampleOneFn 10 - fifthOrderTaylor exampleOneFn 1 10|,
        10, ⟨by norm_num, by norm_num⟩, rfl⟩ ?_
      rintro _ ⟨x, hx, rfl⟩
      exact hpt_le x hx
    · refine le_csSup ⟨g 10, ?_⟩ ⟨10, ⟨by norm_num, by norm_num⟩, h10_val⟩
      rintro _ ⟨x, hx, rfl⟩
      exact hpt_le x hx
  exact ⟨hsup, hsup ▸ hg10_lo, hsup ▸ hg10_hi⟩

end Papers.arxiv_2302_09216
