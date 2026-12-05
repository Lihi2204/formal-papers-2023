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

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.Taylor

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# First-Order Taylor Remainder and the Lagrange Function ODE

This module formalizes the analytical foundations of first-order Taylor remainder determination
via the Lagrange function initial-value problem:

1. **First-degree Taylor polynomial and remainder forms**: `firstOrderTaylor`, `actualRemainder`,
   `lagrangeRemainder`, `cauchyRemainder`, and `schlomilchRemainder`, together with Taylor's
   Lagrange remainder existence theorem (`exists_lagrangeRemainder_eq`), the general
   Schlömilch / Cauchy-type remainder theorem (`exists_schlomilchRemainder_eq`), and its
   specializations to the Lagrange and Cauchy remainder forms.
2. **Lagrange function differential equation**: differentiation of the Lagrange remainder
   identity (`differentiated_lagrange_remainder_eq`) and derivation of the first-order ordinary
   differential equation satisfied by a differentiable Lagrange function
   (`deriv_lagrangeFunction_eq_ode`).
3. **Initial-value conservation and piecewise gluing**: exact recovery of the Lagrange remainder
   identity from an initial-value solution (`isLagrangeFunctionOn_of_lagrangeODEOn`), piecewise
   gluing of Lagrange functions to preserve the strict Mean Value Theorem interval constraint
   (`isStrictLagrangeFunctionOn_piecewise_union`), and the asymptotic initial slope `1 / 3` near
   the expansion point (`tendsto_lagrangeFunction_slope_one_third`).

## Main declarations

* `Papers.arxiv_2302_09216.firstOrderTaylor`
* `Papers.arxiv_2302_09216.deriv_firstOrderTaylor`
* `Papers.arxiv_2302_09216.actualRemainder`
* `Papers.arxiv_2302_09216.lagrangeRemainder`
* `Papers.arxiv_2302_09216.cauchyRemainder`
* `Papers.arxiv_2302_09216.schlomilchRemainder`
* `Papers.arxiv_2302_09216.exists_lagrangeRemainder_eq`
* `Papers.arxiv_2302_09216.exists_schlomilchRemainder_eq`
* `Papers.arxiv_2302_09216.exists_cauchyRemainder_eq`
* `Papers.arxiv_2302_09216.erratum_eq2_counterexample`
* `Papers.arxiv_2302_09216.IsLagrangeFunctionOn`
* `Papers.arxiv_2302_09216.IsStrictLagrangeFunctionOn`
* `Papers.arxiv_2302_09216.LagrangeODEOn`
* `Papers.arxiv_2302_09216.differentiated_lagrange_remainder_eq`
* `Papers.arxiv_2302_09216.differentiated_lagrange_remainder_eq'`
* `Papers.arxiv_2302_09216.deriv_lagrangeFunction_eq_ode`
* `Papers.arxiv_2302_09216.isLagrangeFunctionOn_of_lagrangeODEOn`
* `Papers.arxiv_2302_09216.isStrictLagrangeFunctionOn_piecewise_union`
* `Papers.arxiv_2302_09216.tendsto_lagrangeFunction_slope_one_third`

## Source correspondence

* `prentice_jsc_arxiv.tex` (`arXiv:2302.09216v1`):
  - Section 2:
    `firstOrderTaylor`, `actualRemainder`, `lagrangeRemainder`, `cauchyRemainder`,
    `schlomilchRemainder`, `exists_lagrangeRemainder_eq`, `exists_schlomilchRemainder_eq`,
    `exists_cauchyRemainder_eq`, `schlomilchRemainder_sq_sub_eq_lagrangeRemainder`,
    `schlomilchRemainder_id_eq_cauchyRemainder`, `erratum_eq2_counterexample`.
  - Section 3:
    `deriv_firstOrderTaylor`, `lagrangeApproxRemainder`, `remainderResidual`,
    `IsLagrangeFunctionOn`, `IsStrictLagrangeFunctionOn`, `LagrangeODEOn`,
    `differentiated_lagrange_remainder_eq`, `differentiated_lagrange_remainder_eq'`,
    `deriv_lagrangeFunction_eq_ode`, `isLagrangeFunctionOn_of_lagrangeODEOn`,
    `isStrictLagrangeFunctionOn_piecewise_union`, `tendsto_lagrangeFunction_slope_one_third`.

## Formalization Notes

* Equation (2) (, `prentice_jsc_arxiv.tex:80-85`) includes a subscript
  typo and an extraneous factor of `x - x₀`; the corrected Schlömilch remainder formula is
  formalized in `schlomilchRemainder` and `exists_schlomilchRemainder_eq`, and the counterexample
  refuting the printed formula is `erratum_eq2_counterexample` (with standing-hypothesis
  non-vacuity witness `erratum_eq2_hypotheses_nonvacuous`; see `README.md`).
-/

public section

namespace Papers.arxiv_2302_09216

open Set Filter
open scoped Topology Nat

/-! ### First-degree Taylor polynomial and remainder representations -/

/-- The first-degree Taylor polynomial `T₁(x) = y(x₀) + y'(x₀) (x - x₀)` of `y` around `x₀`. -/
noncomputable def firstOrderTaylor (y : ℝ → ℝ) (x₀ x : ℝ) : ℝ :=
  y x₀ + deriv y x₀ * (x - x₀)

/-- Definitional expansion of `firstOrderTaylor`. -/
theorem firstOrderTaylor_def (y : ℝ → ℝ) (x₀ : ℝ) :
    firstOrderTaylor y x₀ = fun x ↦ y x₀ + deriv y x₀ * (x - x₀) := by rfl

/-- Evaluation formula for `firstOrderTaylor`. -/
@[simp]
theorem firstOrderTaylor_apply (y : ℝ → ℝ) (x₀ x : ℝ) :
    firstOrderTaylor y x₀ x = y x₀ + deriv y x₀ * (x - x₀) := by rfl

/-- Agreement of `firstOrderTaylor` with Mathlib's `taylorWithinEval` of degree `1` on any set `s`
with unique derivatives at `x₀`. -/
theorem firstOrderTaylor_eq_taylorWithinEval {y : ℝ → ℝ} {s : Set ℝ} {x₀ : ℝ}
    (hs : UniqueDiffWithinAt ℝ s x₀) (hy : DifferentiableAt ℝ y x₀) (x : ℝ) :
    firstOrderTaylor y x₀ x = taylorWithinEval y 1 s x₀ x := by
  have hd_within : derivWithin y s x₀ = deriv y x₀ := DifferentiableAt.derivWithin hy hs
  rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one,
    iteratedDerivWithin_zero, smul_eq_mul, Nat.factorial_one, pow_one,
    iteratedDerivWithin_one, hd_within, firstOrderTaylor_apply]
  ring

/-- The derivative of the first-degree Taylor polynomial `T₁(x) = y(x₀) + y'(x₀) (x - x₀)` is
identically `y'(x₀)` (`prentice_jsc_arxiv.tex:125-126`). -/
theorem deriv_firstOrderTaylor (y : ℝ → ℝ) (x₀ x : ℝ) :
    deriv (firstOrderTaylor y x₀) x = deriv y x₀ := by
  have hd : HasDerivAt (firstOrderTaylor y x₀) (deriv y x₀ * 1) x :=
    (((hasDerivAt_id x).sub_const x₀).const_mul (deriv y x₀)).const_add (y x₀)
  simpa using hd.deriv

/-- The exact remainder `R_act(x) = y(x) - T₁(x)` of the first-degree Taylor approximation. -/
noncomputable def actualRemainder (y : ℝ → ℝ) (x₀ x : ℝ) : ℝ :=
  y x - firstOrderTaylor y x₀ x

/-- Definitional expansion of `actualRemainder`. -/
theorem actualRemainder_def (y : ℝ → ℝ) (x₀ : ℝ) :
    actualRemainder y x₀ = fun x ↦ y x - firstOrderTaylor y x₀ x := by rfl

/-- Evaluation formula for `actualRemainder`. -/
@[simp]
theorem actualRemainder_apply (y : ℝ → ℝ) (x₀ x : ℝ) :
    actualRemainder y x₀ x = y x - firstOrderTaylor y x₀ x := by rfl

/-- The Lagrange form `(y''(ξ) / 2) (x - x₀)²` of the first-order Taylor remainder. -/
noncomputable def lagrangeRemainder (y : ℝ → ℝ) (x₀ ξ x : ℝ) : ℝ :=
  iteratedDeriv 2 y ξ / 2 * (x - x₀) ^ 2

/-- Definitional expansion of `lagrangeRemainder`. -/
theorem lagrangeRemainder_def (y : ℝ → ℝ) (x₀ ξ : ℝ) :
    lagrangeRemainder y x₀ ξ = fun x ↦ iteratedDeriv 2 y ξ / 2 * (x - x₀) ^ 2 := by rfl

/-- Evaluation formula for `lagrangeRemainder`. -/
@[simp]
theorem lagrangeRemainder_apply (y : ℝ → ℝ) (x₀ ξ x : ℝ) :
    lagrangeRemainder y x₀ ξ x = iteratedDeriv 2 y ξ / 2 * (x - x₀) ^ 2 := by rfl

/-- The Cauchy form `y''(ξ) (x - ξ) (x - x₀)` of the first-order Taylor remainder. -/
noncomputable def cauchyRemainder (y : ℝ → ℝ) (x₀ ξ x : ℝ) : ℝ :=
  iteratedDeriv 2 y ξ * (x - ξ) * (x - x₀)

/-- Definitional expansion of `cauchyRemainder`. -/
theorem cauchyRemainder_def (y : ℝ → ℝ) (x₀ ξ : ℝ) :
    cauchyRemainder y x₀ ξ = fun x ↦ iteratedDeriv 2 y ξ * (x - ξ) * (x - x₀) := by rfl

/-- Evaluation formula for `cauchyRemainder`. -/
@[simp]
theorem cauchyRemainder_apply (y : ℝ → ℝ) (x₀ ξ x : ℝ) :
    cauchyRemainder y x₀ ξ x = iteratedDeriv 2 y ξ * (x - ξ) * (x - x₀) := by rfl

/-- The general Schlömilch / Cauchy-type form `y''(ξ) (x - ξ) ((g(x) - g(x₀)) / g'(ξ))` of the
first-order Taylor remainder. -/
noncomputable def schlomilchRemainder (y g : ℝ → ℝ) (x₀ ξ x : ℝ) : ℝ :=
  iteratedDeriv 2 y ξ * (x - ξ) * ((g x - g x₀) / deriv g ξ)

/-- Definitional expansion of `schlomilchRemainder`. -/
theorem schlomilchRemainder_def (y g : ℝ → ℝ) (x₀ ξ : ℝ) :
    schlomilchRemainder y g x₀ ξ =
      fun x ↦ iteratedDeriv 2 y ξ * (x - ξ) * ((g x - g x₀) / deriv g ξ) := by rfl

/-- Evaluation formula for `schlomilchRemainder`. -/
@[simp]
theorem schlomilchRemainder_apply (y g : ℝ → ℝ) (x₀ ξ x : ℝ) :
    schlomilchRemainder y g x₀ ξ x =
      iteratedDeriv 2 y ξ * (x - ξ) * ((g x - g x₀) / deriv g ξ) := by rfl

/-- Specializing `schlomilchRemainder` to `g(t) = (x - t)²` yields `lagrangeRemainder` whenever
`ξ ≠ x`. -/
theorem schlomilchRemainder_sq_sub_eq_lagrangeRemainder (y : ℝ → ℝ) {x₀ ξ x : ℝ} (hξx : ξ ≠ x) :
    schlomilchRemainder y (fun t ↦ (x - t) ^ 2) x₀ ξ x = lagrangeRemainder y x₀ ξ x := by
  have hderiv : deriv (fun t : ℝ ↦ (x - t) ^ 2) ξ = -2 * (x - ξ) := by
    have hd : HasDerivAt (fun t : ℝ ↦ (x - t) ^ 2) ((2 : ℝ) * (x - ξ) ^ (2 - 1) * (-1)) ξ :=
      ((hasDerivAt_id ξ).const_sub x).pow 2
    have hsim : (2 : ℝ) * (x - ξ) ^ (2 - 1) * (-1) = -2 * (x - ξ) := by ring
    rw [hsim] at hd
    exact hd.deriv
  simp only [schlomilchRemainder_apply, lagrangeRemainder_apply, hderiv, sub_self, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_sub]
  have hne : x - ξ ≠ 0 := sub_ne_zero.mpr hξx.symm
  field_simp [hne]

/-- Specializing `schlomilchRemainder` to `g(t) = t` yields `cauchyRemainder`. -/
theorem schlomilchRemainder_id_eq_cauchyRemainder (y : ℝ → ℝ) (x₀ ξ x : ℝ) :
    schlomilchRemainder y id x₀ ξ x = cauchyRemainder y x₀ ξ x := by
  simp [schlomilchRemainder_apply, cauchyRemainder_apply]

/-- First-order Taylor's theorem with Lagrange remainder: for `y` twice continuously
differentiable on an open set `U` containing `[x₀, x]` (`x₀ < x`), there exists `ξ ∈ (x₀, x)`
such that `y(x) = y(x₀) + y'(x₀) (x - x₀) + (y''(ξ) / 2) (x - x₀)²`. -/
theorem exists_lagrangeRemainder_eq {y : ℝ → ℝ} {U : Set ℝ} {x₀ x : ℝ} (hx : x₀ < x)
    (hU : IsOpen U) (hsub : Icc x₀ x ⊆ U) (hy : ContDiffOn ℝ 2 y U) :
    ∃ ξ ∈ Ioo x₀ x, y x = firstOrderTaylor y x₀ x + lagrangeRemainder y x₀ ξ x := by
  have hne : x₀ ≠ x := hx.ne
  have huIcc : uIcc x₀ x = Icc x₀ x := uIcc_of_le hx.le
  have huIoo : uIoo x₀ x = Ioo x₀ x := uIoo_of_lt hx
  have hy' : ContDiffOn ℝ (1 + 1) y (uIcc x₀ x) := by
    rw [huIcc]
    exact hy.mono hsub
  obtain ⟨ξ, hξ, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hne hy'
  rw [huIoo] at hξ
  refine ⟨ξ, hξ, ?_⟩
  have hdiff₀ : DifferentiableAt ℝ y x₀ :=
    (hy.differentiableOn (by norm_num)).differentiableAt
      (hU.mem_nhds (hsub (left_mem_Icc.mpr hx.le)))
  have hT1 : firstOrderTaylor y x₀ x = taylorWithinEval y 1 (uIcc x₀ x) x₀ x := by
    refine firstOrderTaylor_eq_taylorWithinEval ?_ hdiff₀ x
    rw [huIcc]
    exact (uniqueDiffOn_Icc hx) x₀ (left_mem_Icc.mpr hx.le)
  rw [← hT1] at hrem
  have h2 : ((2 : ℕ)! : ℝ) = 2 := by norm_num [Nat.factorial]
  simp only [lagrangeRemainder_apply]
  linarith [show iteratedDeriv 2 y ξ * (x - x₀) ^ 2 / (2 : ℕ)! =
    iteratedDeriv 2 y ξ / 2 * (x - x₀) ^ 2 by rw [h2]; ring]

/-- General Schlömilch / Cauchy-type first-order Taylor remainder theorem: for `y` twice
continuously differentiable on an open set `U` containing `[x₀, x]` (`x₀ < x`) and `g` continuous
on `[x₀, x]` with non-vanishing derivative on `(x₀, x)`, there exists `ξ ∈ (x₀, x)` such that
`y(x) = firstOrderTaylor y x₀ x + schlomilchRemainder y g x₀ ξ x`. -/
theorem exists_schlomilchRemainder_eq {y g : ℝ → ℝ} {U : Set ℝ} {x₀ x : ℝ} (hx : x₀ < x)
    (hU : IsOpen U) (hsub : Icc x₀ x ⊆ U) (hy : ContDiffOn ℝ 2 y U)
    (hg_cont : ContinuousOn g (Icc x₀ x))
    (hg_diff : ∀ t ∈ Ioo x₀ x, DifferentiableAt ℝ g t)
    (hg_ne : ∀ t ∈ Ioo x₀ x, deriv g t ≠ 0) :
    ∃ ξ ∈ Ioo x₀ x, y x = firstOrderTaylor y x₀ x + schlomilchRemainder y g x₀ ξ x := by
  have hne : x₀ ≠ x := hx.ne
  have huIcc : uIcc x₀ x = Icc x₀ x := uIcc_of_le hx.le
  have huIoo : uIoo x₀ x = Ioo x₀ x := uIoo_of_lt hx
  have hy_sub : ContDiffOn ℝ 2 y (uIcc x₀ x) := by
    rw [huIcc]
    exact hy.mono hsub
  have hd_within : DifferentiableOn ℝ (iteratedDerivWithin 1 y (uIcc x₀ x)) (uIoo x₀ x) := by
    have hd1 : DifferentiableOn ℝ (iteratedDerivWithin 1 y (uIcc x₀ x)) (uIcc x₀ x) :=
      hy_sub.differentiableOn_iteratedDerivWithin (by norm_num) (uniqueDiffOn_uIcc hne)
    exact hd1.mono Ioo_subset_Icc_self
  obtain ⟨ξ, hξ, hrem⟩ := taylor_mean_remainder hne hy_sub.of_succ hd_within
    (by rwa [huIcc])
    (fun t ht ↦ (hg_diff t (by rwa [← huIoo])).hasDerivAt)
    (fun t ht ↦ hg_ne t (by rwa [← huIoo]))
  rw [huIoo] at hξ
  refine ⟨ξ, hξ, ?_⟩
  have hdiff₀ : DifferentiableAt ℝ y x₀ :=
    (hy.differentiableOn (by norm_num)).differentiableAt
      (hU.mem_nhds (hsub (left_mem_Icc.mpr hx.le)))
  have hT1 : firstOrderTaylor y x₀ x = taylorWithinEval y 1 (uIcc x₀ x) x₀ x := by
    refine firstOrderTaylor_eq_taylorWithinEval ?_ hdiff₀ x
    rw [huIcc]
    exact (uniqueDiffOn_Icc hx) x₀ (left_mem_Icc.mpr hx.le)
  have hit2 : iteratedDerivWithin (1 + 1) y (uIcc x₀ x) ξ = iteratedDeriv 2 y ξ := by
    rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDerivWithin_eq_iteratedFDerivWithin,
      iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_uIcc hne) _
        (by rw [huIcc]; exact ⟨hξ.1.le, hξ.2.le⟩)]
    exact (hy.contDiffAt (hU.mem_nhds (hsub ⟨hξ.1.le, hξ.2.le⟩)))
  rw [← hT1, hit2] at hrem
  simp only [Nat.factorial_one, Nat.cast_one, pow_one, smul_eq_mul,
    schlomilchRemainder_apply] at hrem ⊢
  linarith [show (x - ξ) / 1 * (g x - g x₀) / deriv g ξ * iteratedDeriv 2 y ξ =
    iteratedDeriv 2 y ξ * (x - ξ) * ((g x - g x₀) / deriv g ξ) by ring]

/-- First-order Taylor's theorem with Cauchy remainder: for `y` twice continuously
differentiable on an open set `U` containing `[x₀, x]` (`x₀ < x`), there exists `ξ ∈ (x₀, x)`
such that `y(x) = firstOrderTaylor y x₀ x + cauchyRemainder y x₀ ξ x`. -/
theorem exists_cauchyRemainder_eq {y : ℝ → ℝ} {U : Set ℝ} {x₀ x : ℝ} (hx : x₀ < x)
    (hU : IsOpen U) (hsub : Icc x₀ x ⊆ U) (hy : ContDiffOn ℝ 2 y U) :
    ∃ ξ ∈ Ioo x₀ x, y x = firstOrderTaylor y x₀ x + cauchyRemainder y x₀ ξ x := by
  obtain ⟨ξ, hξ, hrem⟩ := exists_schlomilchRemainder_eq hx hU hsub hy
    continuousOn_id (fun _ _ ↦ differentiableAt_id) (fun _ _ ↦ by simp)
  exact ⟨ξ, hξ, by simpa [schlomilchRemainder_id_eq_cauchyRemainder] using hrem⟩

/-- Counterexample refuting the printed Eq. (2) (,
`prentice_jsc_arxiv.tex:80-85`), which inserts an extraneous `(x - x₀)` factor (as well as
printing `ξ_C` instead of `ξ_g`): for `y(x) = x²`, `g(t) = t`, `x₀ = 0`, and `x = 1 / 2`, no
`ξ_C, ξ_g ∈ (0, 1 / 2)` satisfy
`y(x) - T₁(x) = y''(ξ_C) (x - ξ_g) (x - x₀) ((g(x) - g(x₀)) / g'(ξ_g))`. -/
theorem erratum_eq2_counterexample :
    let y : ℝ → ℝ := fun t ↦ t ^ 2
    let g : ℝ → ℝ := id
    let x₀ : ℝ := 0
    let x : ℝ := 1 / 2
    ¬∃ ξ_C ∈ Ioo x₀ x, ∃ ξ_g ∈ Ioo x₀ x,
      actualRemainder y x₀ x =
        iteratedDeriv 2 y ξ_C * (x - ξ_g) * (x - x₀) * ((g x - g x₀) / deriv g ξ_g) := by
  intro y g x₀ x ⟨ξ_C, _, ξ_g, hξg, heq⟩
  have hy0 : y x₀ = 0 := by simp [y, x₀]
  have hyx : y x = 1 / 4 := by norm_num [y, x]
  have hdy : ∀ t : ℝ, deriv y t = 2 * t := fun t ↦ by
    have hd : HasDerivAt y (2 * t) t := by
      convert (hasDerivAt_id t).pow 2 using 1
      · ext u
        simp [y]
      · norm_num
    exact hd.deriv
  have hdy0 : deriv y x₀ = 0 := by simp [hdy, x₀]
  have hd2y : iteratedDeriv 2 y ξ_C = 2 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hfn : deriv y = fun t : ℝ ↦ 2 * t := funext hdy
    rw [hfn]
    simp
  have hact : actualRemainder y x₀ x = 1 / 4 := by
    simp only [actualRemainder_apply, firstOrderTaylor_apply, hyx, hy0, hdy0]
    norm_num [x, x₀]
  have hdg : deriv g ξ_g = 1 := by simp [g]
  rw [hact, hd2y, hdg] at heq
  simp only [g, id_eq, x₀, sub_zero, div_one] at heq
  have hpos : 0 < ξ_g := hξg.1
  have hxval : (x : ℝ) = 1 / 2 := rfl
  linarith

/-- Standing-hypothesis non-vacuity witness for `erratum_eq2_counterexample`: the counterexample
data `y(t) = t²`, `g = id`, `x₀ = 0`, `x = 1 / 2` satisfies every hypothesis of
`exists_schlomilchRemainder_eq` on `U = Set.univ`. -/
theorem erratum_eq2_hypotheses_nonvacuous :
    let y : ℝ → ℝ := fun t ↦ t ^ 2
    let g : ℝ → ℝ := id
    let x₀ : ℝ := 0
    let x : ℝ := 1 / 2
    x₀ < x ∧ IsOpen (Set.univ : Set ℝ) ∧ Icc x₀ x ⊆ Set.univ ∧
      ContDiffOn ℝ 2 y Set.univ ∧ ContinuousOn g (Icc x₀ x) ∧
      (∀ t ∈ Ioo x₀ x, DifferentiableAt ℝ g t) ∧ (∀ t ∈ Ioo x₀ x, deriv g t ≠ 0) := by
  refine ⟨by norm_num, isOpen_univ, subset_univ _, ?_, continuousOn_id,
    fun _ _ ↦ differentiableAt_id, fun _ _ ↦ by simp⟩
  exact (contDiff_id.pow 2).contDiffOn

/-! ### The Lagrange function and its differential equation -/

/-- The remainder term `R_ξ(x) = (y''(ξ(x)) / 2) (x - x₀)²` evaluated along a Lagrange function
`ξ : ℝ → ℝ`. -/
noncomputable def lagrangeApproxRemainder (y : ℝ → ℝ) (x₀ : ℝ) (ξ : ℝ → ℝ) (x : ℝ) : ℝ :=
  lagrangeRemainder y x₀ (ξ x) x

/-- Definitional expansion of `lagrangeApproxRemainder`. -/
theorem lagrangeApproxRemainder_def (y : ℝ → ℝ) (x₀ : ℝ) (ξ : ℝ → ℝ) :
    lagrangeApproxRemainder y x₀ ξ = fun x ↦ lagrangeRemainder y x₀ (ξ x) x := by rfl

/-- Evaluation formula for `lagrangeApproxRemainder`. -/
@[simp]
theorem lagrangeApproxRemainder_apply (y : ℝ → ℝ) (x₀ : ℝ) (ξ : ℝ → ℝ) (x : ℝ) :
    lagrangeApproxRemainder y x₀ ξ x = iteratedDeriv 2 y (ξ x) / 2 * (x - x₀) ^ 2 := by rfl

/-- The remainder discrepancy `ΔR(x) = R_act(x) - R_ξ(x)` between the exact first-order Taylor
remainder and the Lagrange remainder along `ξ(x)`. -/
noncomputable def remainderResidual (y : ℝ → ℝ) (x₀ : ℝ) (ξ : ℝ → ℝ) (x : ℝ) : ℝ :=
  actualRemainder y x₀ x - lagrangeApproxRemainder y x₀ ξ x

/-- Definitional expansion of `remainderResidual`. -/
theorem remainderResidual_def (y : ℝ → ℝ) (x₀ : ℝ) (ξ : ℝ → ℝ) :
    remainderResidual y x₀ ξ =
      fun x ↦ actualRemainder y x₀ x - lagrangeApproxRemainder y x₀ ξ x := by rfl

/-- Evaluation formula for `remainderResidual`. -/
@[simp]
theorem remainderResidual_apply (y : ℝ → ℝ) (x₀ : ℝ) (ξ : ℝ → ℝ) (x : ℝ) :
    remainderResidual y x₀ ξ x =
      (y x - y x₀ - deriv y x₀ * (x - x₀)) - iteratedDeriv 2 y (ξ x) / 2 * (x - x₀) ^ 2 := by
  simp only [remainderResidual, actualRemainder_apply, firstOrderTaylor_apply,
    lagrangeApproxRemainder_apply]
  ring

/-- Predicate asserting that `ξ` is a Lagrange function for `y` around `x₀` on `I`, i.e.
`y(x) - T₁(x) = (y''(ξ(x)) / 2) (x - x₀)²` for every `x ∈ I`. -/
def IsLagrangeFunctionOn (y : ℝ → ℝ) (x₀ : ℝ) (ξ : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ x ∈ I, actualRemainder y x₀ x = lagrangeApproxRemainder y x₀ ξ x

/-- Definitional unfolding of `IsLagrangeFunctionOn`. -/
theorem isLagrangeFunctionOn_def (y : ℝ → ℝ) (x₀ : ℝ) (ξ : ℝ → ℝ) (I : Set ℝ) :
    IsLagrangeFunctionOn y x₀ ξ I =
      ∀ x ∈ I, actualRemainder y x₀ x = lagrangeApproxRemainder y x₀ ξ x := by rfl

/-- Characterization of `IsLagrangeFunctionOn`. -/
theorem isLagrangeFunctionOn_iff (y : ℝ → ℝ) (x₀ : ℝ) (ξ : ℝ → ℝ) (I : Set ℝ) :
    IsLagrangeFunctionOn y x₀ ξ I ↔
      ∀ x ∈ I, actualRemainder y x₀ x = lagrangeApproxRemainder y x₀ ξ x := by rfl

/-- Equivalently, `IsLagrangeFunctionOn y x₀ ξ I` means `remainderResidual y x₀ ξ x = 0` on `I`. -/
theorem isLagrangeFunctionOn_iff_remainderResidual_eq_zero (y : ℝ → ℝ) (x₀ : ℝ) (ξ : ℝ → ℝ)
    (I : Set ℝ) :
    IsLagrangeFunctionOn y x₀ ξ I ↔ ∀ x ∈ I, remainderResidual y x₀ ξ x = 0 := by
  simp [IsLagrangeFunctionOn, remainderResidual, sub_eq_zero]

/-- Predicate asserting that `ξ` is a strict Lagrange function for `y` around `x₀` on `I`,
satisfying both the Lagrange remainder identity and the Mean Value Theorem constraint
`x₀ < ξ(x) < x` for all `x ∈ I`. -/
def IsStrictLagrangeFunctionOn (y : ℝ → ℝ) (x₀ : ℝ) (ξ : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ x ∈ I, x₀ < ξ x ∧ ξ x < x ∧ actualRemainder y x₀ x = lagrangeApproxRemainder y x₀ ξ x

/-- Definitional unfolding of `IsStrictLagrangeFunctionOn`. -/
theorem isStrictLagrangeFunctionOn_def (y : ℝ → ℝ) (x₀ : ℝ) (ξ : ℝ → ℝ) (I : Set ℝ) :
    IsStrictLagrangeFunctionOn y x₀ ξ I =
      ∀ x ∈ I, x₀ < ξ x ∧ ξ x < x ∧ actualRemainder y x₀ x = lagrangeApproxRemainder y x₀ ξ x := by
  rfl

/-- Characterization of `IsStrictLagrangeFunctionOn`. -/
theorem isStrictLagrangeFunctionOn_iff (y : ℝ → ℝ) (x₀ : ℝ) (ξ : ℝ → ℝ) (I : Set ℝ) :
    IsStrictLagrangeFunctionOn y x₀ ξ I ↔
      ∀ x ∈ I, x₀ < ξ x ∧ ξ x < x ∧ actualRemainder y x₀ x = lagrangeApproxRemainder y x₀ ξ x := by
  rfl

/-- Predicate asserting that `ξ` satisfies the Lagrange function initial-value differential
equation `ξ'(x) = 2 (y'(x) - y'(x₀) - y''(ξ(x)) (x - x₀)) / (y'''(ξ(x)) (x - x₀)²)` on `I`. -/
noncomputable def LagrangeODEOn (y : ℝ → ℝ) (x₀ : ℝ) (ξ : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ x ∈ I, deriv ξ x =
    2 * (deriv y x - deriv y x₀ - iteratedDeriv 2 y (ξ x) * (x - x₀)) /
      (iteratedDeriv 3 y (ξ x) * (x - x₀) ^ 2)

/-- Definitional unfolding of `LagrangeODEOn`. -/
theorem lagrangeODEOn_def (y : ℝ → ℝ) (x₀ : ℝ) (ξ : ℝ → ℝ) (I : Set ℝ) :
    LagrangeODEOn y x₀ ξ I =
      ∀ x ∈ I, deriv ξ x =
        2 * (deriv y x - deriv y x₀ - iteratedDeriv 2 y (ξ x) * (x - x₀)) /
          (iteratedDeriv 3 y (ξ x) * (x - x₀) ^ 2) := by rfl

/-- Characterization of `LagrangeODEOn`. -/
theorem lagrangeODEOn_iff (y : ℝ → ℝ) (x₀ : ℝ) (ξ : ℝ → ℝ) (I : Set ℝ) :
    LagrangeODEOn y x₀ ξ I ↔
      ∀ x ∈ I, deriv ξ x =
        2 * (deriv y x - deriv y x₀ - iteratedDeriv 2 y (ξ x) * (x - x₀)) /
          (iteratedDeriv 3 y (ξ x) * (x - x₀) ^ 2) := by rfl

/-- Helper computing the pointwise derivative of `remainderResidual y x₀ ξ`. -/
private theorem hasDerivAt_remainderResidual {y ξ : ℝ → ℝ} {x₀ x : ℝ}
    (hy₁ : DifferentiableAt ℝ y x)
    (hy₂ : DifferentiableAt ℝ (iteratedDeriv 2 y) (ξ x))
    (hξ : DifferentiableAt ℝ ξ x) :
    HasDerivAt (remainderResidual y x₀ ξ)
      (deriv y x - deriv y x₀ - iteratedDeriv 2 y (ξ x) * (x - x₀) -
        iteratedDeriv 3 y (ξ x) * (x - x₀) ^ 2 / 2 * deriv ξ x) x := by
  have hact : HasDerivAt (fun t : ℝ ↦ y t - y x₀ - deriv y x₀ * (t - x₀))
      (deriv y x - deriv y x₀) x := by
    have hlin : HasDerivAt (fun t : ℝ ↦ deriv y x₀ * (t - x₀)) (deriv y x₀ * 1) x :=
      ((hasDerivAt_id x).sub_const x₀).const_mul (deriv y x₀)
    have hsub := (hy₁.hasDerivAt.sub_const (y x₀)).sub hlin
    convert hsub using 1
    ring
  have hy₂_comp : HasDerivAt (fun t : ℝ ↦ iteratedDeriv 2 y (ξ t))
      (iteratedDeriv 3 y (ξ x) * deriv ξ x) x := by
    have hd2 : HasDerivAt (iteratedDeriv 2 y) (iteratedDeriv 3 y (ξ x)) (ξ x) := by
      have h3 : iteratedDeriv 3 y (ξ x) = deriv (iteratedDeriv 2 y) (ξ x) := by
        rw [iteratedDeriv_succ]
      rw [h3]
      exact hy₂.hasDerivAt
    exact hd2.comp x hξ.hasDerivAt
  have hsq : HasDerivAt (fun t : ℝ ↦ (t - x₀) ^ 2) (2 * (x - x₀)) x := by
    have hd := ((hasDerivAt_id x).sub_const x₀).mul ((hasDerivAt_id x).sub_const x₀)
    have hfn : (fun t : ℝ ↦ (t - x₀) ^ 2) = (fun t ↦ id t - x₀) * (fun t ↦ id t - x₀) := by
      ext t
      simp [sq]
    rw [hfn]
    convert hd using 1
    simp [id]
    ring
  have hrem : HasDerivAt (fun t : ℝ ↦ iteratedDeriv 2 y (ξ t) / 2 * (t - x₀) ^ 2)
      (iteratedDeriv 2 y (ξ x) * (x - x₀) +
        iteratedDeriv 3 y (ξ x) * (x - x₀) ^ 2 / 2 * deriv ξ x) x := by
    have hm := (hy₂_comp.div_const 2).mul hsq
    have hsim : (iteratedDeriv 3 y (ξ x) * deriv ξ x / 2) * (x - x₀) ^ 2 +
        (iteratedDeriv 2 y (ξ x) / 2) * (2 * (x - x₀)) =
          iteratedDeriv 2 y (ξ x) * (x - x₀) +
            iteratedDeriv 3 y (ξ x) * (x - x₀) ^ 2 / 2 * deriv ξ x := by ring
    rw [hsim] at hm
    exact hm
  have hfull : remainderResidual y x₀ ξ =
      fun t : ℝ ↦ (y t - y x₀ - deriv y x₀ * (t - x₀)) -
        iteratedDeriv 2 y (ξ t) / 2 * (t - x₀) ^ 2 := by
    ext t
    exact remainderResidual_apply y x₀ ξ t
  rw [hfull]
  have hdiff := hact.sub hrem
  have hsim : (deriv y x - deriv y x₀) -
      (iteratedDeriv 2 y (ξ x) * (x - x₀) +
        iteratedDeriv 3 y (ξ x) * (x - x₀) ^ 2 / 2 * deriv ξ x) =
      deriv y x - deriv y x₀ - iteratedDeriv 2 y (ξ x) * (x - x₀) -
        iteratedDeriv 3 y (ξ x) * (x - x₀) ^ 2 / 2 * deriv ξ x := by ring
  rw [hsim] at hdiff
  exact hdiff

/-- Differentiating the Lagrange remainder identity `y(x) - T₁(x) = (y''(ξ(x)) / 2) (x - x₀)²`
on an open set `U` yields the differential relation
`y'(x) - y'(x₀) = y''(ξ(x)) (x - x₀) + (y'''(ξ(x)) (x - x₀)² / 2) ξ'(x)`. -/
theorem differentiated_lagrange_remainder_eq {y ξ : ℝ → ℝ} {U : Set ℝ} {x₀ x : ℝ}
    (hU : IsOpen U) (hxU : x ∈ U)
    (hlag : IsLagrangeFunctionOn y x₀ ξ U)
    (hy₁ : DifferentiableAt ℝ y x)
    (hy₂ : DifferentiableAt ℝ (iteratedDeriv 2 y) (ξ x))
    (hξ : DifferentiableAt ℝ ξ x) :
    deriv y x - deriv y x₀ =
      iteratedDeriv 2 y (ξ x) * (x - x₀) +
        iteratedDeriv 3 y (ξ x) * (x - x₀) ^ 2 / 2 * deriv ξ x := by
  have hres_zero : ∀ t ∈ U, remainderResidual y x₀ ξ t = 0 :=
    (isLagrangeFunctionOn_iff_remainderResidual_eq_zero y x₀ ξ U).mp hlag
  have hderiv_zero : HasDerivAt (remainderResidual y x₀ ξ) 0 x := by
    have hconst : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 x := hasDerivAt_const x 0
    refine hconst.congr_of_eventuallyEq ?_
    filter_upwards [hU.mem_nhds hxU] with t ht
    exact hres_zero t ht
  have hderiv_calc := hasDerivAt_remainderResidual (x₀ := x₀) hy₁ hy₂ hξ
  have heq : deriv y x - deriv y x₀ - iteratedDeriv 2 y (ξ x) * (x - x₀) -
      iteratedDeriv 3 y (ξ x) * (x - x₀) ^ 2 / 2 * deriv ξ x = 0 :=
    hderiv_calc.unique hderiv_zero
  linarith

/-- Variant of `differentiated_lagrange_remainder_eq` expressing `y'(x₀)` as
`deriv (firstOrderTaylor y x₀) x`, matching `y'(x) - T₁'(x)` in `prentice_jsc_arxiv.tex:126`. -/
theorem differentiated_lagrange_remainder_eq' {y ξ : ℝ → ℝ} {U : Set ℝ} {x₀ x : ℝ}
    (hU : IsOpen U) (hxU : x ∈ U)
    (hlag : IsLagrangeFunctionOn y x₀ ξ U)
    (hy₁ : DifferentiableAt ℝ y x)
    (hy₂ : DifferentiableAt ℝ (iteratedDeriv 2 y) (ξ x))
    (hξ : DifferentiableAt ℝ ξ x) :
    deriv y x - deriv (firstOrderTaylor y x₀) x =
      iteratedDeriv 2 y (ξ x) * (x - x₀) +
        iteratedDeriv 3 y (ξ x) * (x - x₀) ^ 2 / 2 * deriv ξ x := by
  rw [deriv_firstOrderTaylor]
  exact differentiated_lagrange_remainder_eq hU hxU hlag hy₁ hy₂ hξ

/-- Explicit first-order ODE for a differentiable Lagrange function `ξ`:
`ξ'(x) = 2 (y'(x) - y'(x₀) - y''(ξ(x)) (x - x₀)) / (y'''(ξ(x)) (x - x₀)²)` whenever `x ≠ x₀` and
`y'''(ξ(x)) ≠ 0`. -/
theorem deriv_lagrangeFunction_eq_ode {y ξ : ℝ → ℝ} {U : Set ℝ} {x₀ x : ℝ}
    (hU : IsOpen U) (hxU : x ∈ U) (hxx₀ : x ≠ x₀)
    (hy₃_ne : iteratedDeriv 3 y (ξ x) ≠ 0)
    (hlag : IsLagrangeFunctionOn y x₀ ξ U)
    (hy₁ : DifferentiableAt ℝ y x)
    (hy₂ : DifferentiableAt ℝ (iteratedDeriv 2 y) (ξ x))
    (hξ : DifferentiableAt ℝ ξ x) :
    deriv ξ x =
      2 * (deriv y x - deriv y x₀ - iteratedDeriv 2 y (ξ x) * (x - x₀)) /
        (iteratedDeriv 3 y (ξ x) * (x - x₀) ^ 2) := by
  have hdiff := differentiated_lagrange_remainder_eq hU hxU hlag hy₁ hy₂ hξ
  have hden : iteratedDeriv 3 y (ξ x) * (x - x₀) ^ 2 ≠ 0 :=
    mul_ne_zero hy₃_ne (pow_ne_zero 2 (sub_ne_zero.mpr hxx₀))
  rw [eq_div_iff hden]
  linarith

/-- Conservation of the Lagrange remainder identity along solutions of the initial-value problem:
if `ξ` is continuous on an interval `I`, differentiable on `interior I` where it satisfies the
Lagrange ODE (`LagrangeODEOn`), and satisfies `y(x_z) - T₁(x_z) = (y''(ξ(x_z)) / 2) (x_z - x₀)²`
at an initial point `x_z ∈ I`, then `ξ` is a Lagrange function on all of `I`. -/
theorem isLagrangeFunctionOn_of_lagrangeODEOn {y ξ : ℝ → ℝ} {I : Set ℝ} {x₀ x_z : ℝ}
    (hI : Convex ℝ I) (hxz : x_z ∈ I)
    (hy_cont : ContinuousOn y I)
    (hy₂_cont : ContinuousOn (iteratedDeriv 2 y) (ξ '' I))
    (hξ_cont : ContinuousOn ξ I)
    (hy₁_diff : ∀ x ∈ interior I, DifferentiableAt ℝ y x)
    (hy₂_diff : ∀ x ∈ interior I, DifferentiableAt ℝ (iteratedDeriv 2 y) (ξ x))
    (hξ_diff : ∀ x ∈ interior I, DifferentiableAt ℝ ξ x)
    (hy₃_ne : ∀ x ∈ interior I, iteratedDeriv 3 y (ξ x) ≠ 0)
    (hxx₀ : ∀ x ∈ interior I, x ≠ x₀)
    (hode : LagrangeODEOn y x₀ ξ (interior I))
    (hinit : actualRemainder y x₀ x_z = lagrangeApproxRemainder y x₀ ξ x_z) :
    IsLagrangeFunctionOn y x₀ ξ I := by
  have hres_cont : ContinuousOn (remainderResidual y x₀ ξ) I := by
    have hfull : remainderResidual y x₀ ξ =
        fun t : ℝ ↦ (y t - y x₀ - deriv y x₀ * (t - x₀)) -
          iteratedDeriv 2 y (ξ t) / 2 * (t - x₀) ^ 2 := by
      ext t
      exact remainderResidual_apply y x₀ ξ t
    rw [hfull]
    refine ((hy_cont.sub continuousOn_const).sub
      (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))).sub ?_
    exact ((hy₂_cont.comp hξ_cont (mapsTo_image ξ I)).div_const 2).mul
      ((continuousOn_id.sub continuousOn_const).pow 2)
  have hres_deriv : ∀ x ∈ interior I,
      HasDerivWithinAt (remainderResidual y x₀ ξ) 0 (interior I) x := by
    intro x hx
    have hd := hasDerivAt_remainderResidual (x₀ := x₀) (hy₁_diff x hx)
      (hy₂_diff x hx) (hξ_diff x hx)
    have hden : iteratedDeriv 3 y (ξ x) * (x - x₀) ^ 2 ≠ 0 :=
      mul_ne_zero (hy₃_ne x hx) (pow_ne_zero 2 (sub_ne_zero.mpr (hxx₀ x hx)))
    have hode_mul : iteratedDeriv 3 y (ξ x) * (x - x₀) ^ 2 * deriv ξ x =
        2 * (deriv y x - deriv y x₀ - iteratedDeriv 2 y (ξ x) * (x - x₀)) := by
      rw [hode x hx, mul_div_cancel₀ _ hden]
    have hzero : deriv y x - deriv y x₀ - iteratedDeriv 2 y (ξ x) * (x - x₀) -
        iteratedDeriv 3 y (ξ x) * (x - x₀) ^ 2 / 2 * deriv ξ x = 0 := by
      linarith
    rw [hzero] at hd
    exact hd.hasDerivWithinAt
  rw [isLagrangeFunctionOn_iff_remainderResidual_eq_zero]
  by_cases hsub : I.Subsingleton
  · intro x hx
    rw [hsub hx hxz, remainderResidual, hinit, sub_self]
  · rw [Set.not_subsingleton_iff] at hsub
    obtain ⟨u, hu, v, hv, huv⟩ := hsub
    have hne_int : (interior I).Nonempty := by
      rcases lt_or_gt_of_ne huv with hlt | hgt
      · refine ⟨(u + v) / 2, ?_⟩
        have hIoo : Ioo u v ⊆ interior I :=
          interior_maximal (Ioo_subset_Icc_self.trans (hI.ordConnected.out hu hv)) isOpen_Ioo
        exact hIoo ⟨by linarith, by linarith⟩
      · refine ⟨(v + u) / 2, ?_⟩
        have hIoo : Ioo v u ⊆ interior I :=
          interior_maximal (Ioo_subset_Icc_self.trans (hI.ordConnected.out hv hu)) isOpen_Ioo
        exact hIoo ⟨by linarith, by linarith⟩
    have hres_diff_int : DifferentiableOn ℝ (remainderResidual y x₀ ξ) (interior I) :=
      fun t ht ↦ (hres_deriv t ht).differentiableWithinAt
    have hconst_int : ∀ a ∈ interior I, ∀ b ∈ interior I,
        remainderResidual y x₀ ξ a = remainderResidual y x₀ ξ b :=
      fun a ha b hb ↦ hI.interior.is_const_of_fderivWithin_eq_zero hres_diff_int
        (fun t ht ↦ by
          rw [(hasDerivWithinAt_iff_hasFDerivWithinAt.mp (hres_deriv t ht)).fderivWithin
            (isOpen_interior.uniqueDiffWithinAt ht)]
          ext
          simp) ha hb
    obtain ⟨w₀, hw₀⟩ := hne_int
    have h_eq_w₀ : ∀ x ∈ I, remainderResidual y x₀ ξ x = remainderResidual y x₀ ξ w₀ := by
      intro x hx
      by_cases hxw₀ : x = w₀
      · simp [hxw₀]
      · let seq : ℕ → ℝ := fun n ↦ x + ((n : ℝ) + 2)⁻¹ * (w₀ - x)
        have hseq_mem : ∀ n : ℕ, seq n ∈ interior I := by
          intro n
          have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
          have hinv_pos : 0 < ((n : ℝ) + 2)⁻¹ := inv_pos.mpr hn_pos
          have hinv_lt : ((n : ℝ) + 2)⁻¹ < 1 := by
            rw [inv_lt_one_iff₀]
            right
            linarith [show (0 : ℝ) ≤ (n : ℝ) by positivity]
          rcases lt_or_gt_of_ne hxw₀ with hlt | hgt
          · have hIoo : Ioo x w₀ ⊆ interior I :=
              interior_maximal (Ioo_subset_Icc_self.trans
                (hI.ordConnected.out hx (interior_subset hw₀))) isOpen_Ioo
            refine hIoo ⟨?_, ?_⟩
            · dsimp [seq]
              nlinarith
            · dsimp [seq]
              nlinarith
          · have hIoo : Ioo w₀ x ⊆ interior I :=
              interior_maximal (Ioo_subset_Icc_self.trans
                (hI.ordConnected.out (interior_subset hw₀) hx)) isOpen_Ioo
            refine hIoo ⟨?_, ?_⟩
            · dsimp [seq]
              nlinarith
            · dsimp [seq]
              nlinarith
        have hseq_tendsto : Tendsto seq atTop (𝓝[I] x) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨?_, Eventually.of_forall fun n ↦ interior_subset (hseq_mem n)⟩
          have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa [seq] using tendsto_const_nhds.add (h1.mul tendsto_const_nhds)
        have hval : Tendsto (fun n : ℕ ↦ remainderResidual y x₀ ξ (seq n)) atTop
            (𝓝 (remainderResidual y x₀ ξ x)) :=
          (hres_cont x hx).tendsto.comp hseq_tendsto
        have hval_const : (fun n : ℕ ↦ remainderResidual y x₀ ξ (seq n)) =
            fun _ ↦ remainderResidual y x₀ ξ w₀ := by
          ext n
          exact hconst_int (seq n) (hseq_mem n) w₀ hw₀
        rw [hval_const] at hval
        exact tendsto_nhds_unique hval tendsto_const_nhds
    intro x hx
    rw [h_eq_w₀ x hx, ← h_eq_w₀ x_z hxz, remainderResidual, hinit, sub_self]

/-- Piecewise gluing of two strict Lagrange functions `ξ₁` on `I₁` and `ξ₂` on `I₂` preserves both
the Lagrange remainder identity and the strict Mean Value Theorem interval constraint
`x₀ < ξ(x) < x` on `I₁ ∪ I₂`. -/
theorem isStrictLagrangeFunctionOn_piecewise_union {y ξ₁ ξ₂ : ℝ → ℝ} {x₀ : ℝ}
    {I₁ I₂ : Set ℝ} [DecidablePred (· ∈ I₁)]
    (h₁ : IsStrictLagrangeFunctionOn y x₀ ξ₁ I₁)
    (h₂ : IsStrictLagrangeFunctionOn y x₀ ξ₂ I₂) :
    IsStrictLagrangeFunctionOn y x₀ (fun x ↦ if x ∈ I₁ then ξ₁ x else ξ₂ x) (I₁ ∪ I₂) := by
  intro x hx
  by_cases hx₁ : x ∈ I₁
  · simp only [hx₁, ↓reduceIte, lagrangeApproxRemainder]
    exact h₁ x hx₁
  · have hx₂ : x ∈ I₂ := hx.resolve_left hx₁
    simp only [hx₁, ↓reduceIte, lagrangeApproxRemainder]
    exact h₂ x hx₂

/-- Asymptotic initial slope of a continuous Lagrange function near the expansion point `x₀`: if
`y` is three times continuously differentiable around `x₀` with `y'''(x₀) ≠ 0`, and `ξ(x) → x₀`
as `x → x₀` (`x ≠ x₀`) while satisfying the Lagrange remainder identity, then
`(ξ(x) - x₀) / (x - x₀) → 1 / 3` as `x → x₀` (`x ≠ x₀`). -/
theorem tendsto_lagrangeFunction_slope_one_third {y ξ : ℝ → ℝ} {U : Set ℝ} {x₀ : ℝ}
    (hU : IsOpen U) (hx₀ : x₀ ∈ U) (hy : ContDiffOn ℝ 3 y U)
    (hy₃_ne : iteratedDeriv 3 y x₀ ≠ 0)
    (hlag : ∀ᶠ x in 𝓝[≠] x₀, actualRemainder y x₀ x = lagrangeApproxRemainder y x₀ ξ x)
    (hξ_tendsto : Tendsto ξ (𝓝[≠] x₀) (𝓝 x₀)) :
    Tendsto (fun x ↦ (ξ x - x₀) / (x - x₀)) (𝓝[≠] x₀) (𝓝 (1 / 3)) := by
  have hy_at : ContDiffAt ℝ 3 y x₀ := hy.contDiffAt (hU.mem_nhds hx₀)
  -- Second-order Taylor limit for `y` at `x₀`
  have h_tay_y : Tendsto
      (fun x ↦ (y x - taylorWithinEval y 2 univ x₀ x) / (x - x₀) ^ 3)
      (𝓝[≠] x₀) (𝓝 (iteratedDeriv 3 y x₀ / 6)) := by
    have h_sub : (fun x ↦ y x - taylorWithinEval y 2 univ x₀ x) =
        fun x ↦ (y x - taylorWithinEval y 3 univ x₀ x) +
          (((3 : ℕ)! : ℝ)⁻¹ * (x - x₀) ^ 3) * iteratedDeriv 3 y x₀ := by
      ext x
      have h3 : taylorWithinEval y 3 univ x₀ x =
          taylorWithinEval y 2 univ x₀ x +
            (((2 + 1 : ℝ) * (2 : ℕ)!)⁻¹ * (x - x₀) ^ (2 + 1)) *
              iteratedDerivWithin (2 + 1) y univ x₀ := by
        simp [smul_eq_mul]
      rw [h3]
      simp only [iteratedDerivWithin_univ]
      have hfac : (((2 + 1 : ℝ) * (2 : ℕ)!) : ℝ) = (3 : ℕ)! := by norm_num [Nat.factorial]
      have h21 : (2 : ℕ) + 1 = 3 := rfl
      rw [h21, hfac]
      ring
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
    have h_ball_conv : Convex ℝ (Metric.ball x₀ r) := convex_ball x₀ r
    have h_t3_ball := Real.taylor_tendsto h_ball_conv (Metric.mem_ball_self hr_pos)
      (hy.mono hr_sub)
    have h_t3_nhds : Tendsto (fun x ↦ (y x - taylorWithinEval y 3 univ x₀ x) / (x - x₀) ^ 3)
        (𝓝[≠] x₀) (𝓝 0) := by
      have h_ev : ∀ᶠ x in 𝓝[≠] x₀,
          (y x - taylorWithinEval y 3 univ x₀ x) / (x - x₀) ^ 3 =
            (y x - taylorWithinEval y 3 (Metric.ball x₀ r) x₀ x) / (x - x₀) ^ 3 := by
        filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds x₀ hr_pos)] with x _
        congr 2
        simp only [taylor_within_apply, iteratedDerivWithin_univ]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [iteratedDerivWithin_of_isOpen Metric.isOpen_ball (Metric.mem_ball_self hr_pos)]
      have h_le : 𝓝[≠] x₀ ≤ 𝓝[Metric.ball x₀ r] x₀ :=
        le_inf inf_le_left
          (le_principal_iff.mpr (nhdsWithin_le_nhds (Metric.ball_mem_nhds x₀ hr_pos)))
      refine (h_t3_ball.mono_left h_le).congr' ?_
      filter_upwards [h_ev] with x heq
      exact heq.symm
    have h_eq : ∀ᶠ x in 𝓝[≠] x₀,
        (y x - taylorWithinEval y 2 univ x₀ x) / (x - x₀) ^ 3 =
          (y x - taylorWithinEval y 3 univ x₀ x) / (x - x₀) ^ 3 + iteratedDeriv 3 y x₀ / 6 := by
      filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ x₀)
      have hx3 : (x - x₀) ^ 3 ≠ 0 := pow_ne_zero 3 (sub_ne_zero.mpr hx)
      have h_sub_x := congrFun h_sub x
      rw [h_sub_x]
      have h3fac : ((3 : ℕ)! : ℝ) = 6 := by norm_num [Nat.factorial]
      rw [h3fac]
      field_simp [hx3]
    refine Tendsto.congr' (EventuallyEq.symm h_eq) ?_
    simpa using h_t3_nhds.add tendsto_const_nhds
  -- First-order Taylor limit for `y''` at `x₀`
  have hy₂_diff : HasDerivAt (iteratedDeriv 2 y) (iteratedDeriv 3 y x₀) x₀ := by
    have hd2_within : DifferentiableOn ℝ (iteratedDerivWithin 2 y U) U :=
      hy.differentiableOn_iteratedDerivWithin (by norm_num) hU.uniqueDiffOn
    have hd2_at : DifferentiableAt ℝ (iteratedDeriv 2 y) x₀ :=
      (hd2_within.differentiableAt (hU.mem_nhds hx₀)).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (hU.mem_nhds hx₀) fun _ hz ↦
          (iteratedDerivWithin_of_isOpen hU hz).symm)
    have h3 : iteratedDeriv 3 y x₀ = deriv (iteratedDeriv 2 y) x₀ := by
      rw [iteratedDeriv_succ]
    rw [h3]
    exact hd2_at.hasDerivAt
  have h_slope_y₂ : Tendsto
      (fun z ↦ (iteratedDeriv 2 y z - iteratedDeriv 2 y x₀ -
        iteratedDeriv 3 y x₀ * (z - x₀)) / (z - x₀))
      (𝓝 x₀) (𝓝 0) := by
    rw [hasDerivAt_iff_tendsto_slope] at hy₂_diff
    rw [Metric.tendsto_nhds]
    intro ε hε
    rw [Metric.tendsto_nhdsWithin_nhds] at hy₂_diff
    obtain ⟨δ, hδ, hball⟩ := hy₂_diff ε hε
    filter_upwards [Metric.ball_mem_nhds x₀ hδ] with z hz
    by_cases hzx₀ : z = x₀
    · simp [hzx₀, hε]
    · have hb := hball hzx₀ hz
      rw [Real.dist_eq, slope_def_field] at hb
      rw [Real.dist_eq, sub_zero]
      have hne : z - x₀ ≠ 0 := sub_ne_zero.mpr hzx₀
      have heq : (iteratedDeriv 2 y z - iteratedDeriv 2 y x₀ - iteratedDeriv 3 y x₀ * (z - x₀)) /
          (z - x₀) = (iteratedDeriv 2 y z - iteratedDeriv 2 y x₀) / (z - x₀) -
            iteratedDeriv 3 y x₀ := by
        field_simp [hne]
      rwa [heq]
  have h_rem_y₂ : Tendsto
      (fun x ↦ (iteratedDeriv 2 y (ξ x) - iteratedDeriv 2 y x₀ -
        iteratedDeriv 3 y x₀ * (ξ x - x₀)) / (ξ x - x₀))
      (𝓝[≠] x₀) (𝓝 0) :=
    h_slope_y₂.comp hξ_tendsto
  have h_diff₀ : DifferentiableAt ℝ y x₀ := (hy_at.differentiableAt (by norm_num))
  have h_t2_expand : ∀ x, taylorWithinEval y 2 univ x₀ x =
      firstOrderTaylor y x₀ x + iteratedDeriv 2 y x₀ / 2 * (x - x₀) ^ 2 := by
    intro x
    have h2 : taylorWithinEval y 2 univ x₀ x =
        taylorWithinEval y 1 univ x₀ x +
          (((1 + 1 : ℝ) * (1 : ℕ)!)⁻¹ * (x - x₀) ^ (1 + 1)) *
            iteratedDerivWithin (1 + 1) y univ x₀ := by
      simp [smul_eq_mul]
    rw [h2, ← firstOrderTaylor_eq_taylorWithinEval uniqueDiffWithinAt_univ h_diff₀ x]
    simp only [iteratedDerivWithin_univ]
    have h2fac : (((1 + 1 : ℝ) * (1 : ℕ)!) : ℝ) = 2 := by norm_num [Nat.factorial]
    have h11 : (1 : ℕ) + 1 = 2 := rfl
    rw [h11, h2fac]
    ring
  have h_bound : ∀ᶠ x in 𝓝[≠] x₀,
      |iteratedDeriv 3 y x₀ * ((ξ x - x₀) / (x - x₀) - 1 / 3)| ≤
        2 * |(y x - taylorWithinEval y 2 univ x₀ x) / (x - x₀) ^ 3 - iteratedDeriv 3 y x₀ / 6| +
        |(iteratedDeriv 2 y (ξ x) - iteratedDeriv 2 y x₀ -
          iteratedDeriv 3 y x₀ * (ξ x - x₀)) / (ξ x - x₀)| *
          |(ξ x - x₀) / (x - x₀)| := by
    filter_upwards [hlag, self_mem_nhdsWithin] with x hxeq (hx : x ≠ x₀)
    have hxx₀ : x - x₀ ≠ 0 := sub_ne_zero.mpr hx
    have h_alg : y x - taylorWithinEval y 2 univ x₀ x =
        (iteratedDeriv 2 y (ξ x) - iteratedDeriv 2 y x₀) / 2 * (x - x₀) ^ 2 := by
      rw [h_t2_expand]
      have hact : y x - firstOrderTaylor y x₀ x = lagrangeApproxRemainder y x₀ ξ x := hxeq
      simp only [lagrangeApproxRemainder_apply] at hact
      linarith
    by_cases hξx₀ : ξ x = x₀
    · simp only [hξx₀, sub_self, zero_div, zero_sub, abs_zero, mul_zero, add_zero]
      rw [h_alg, hξx₀, sub_self, zero_div, zero_mul]
      have h13 : |iteratedDeriv 3 y x₀ * -(1 / 3)| =
          2 * |0 / (x - x₀) ^ 3 - iteratedDeriv 3 y x₀ / 6| := by
        rw [zero_div, zero_sub, abs_neg, abs_mul, abs_neg, abs_div, abs_div, abs_one,
          abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_pos (by norm_num : (0 : ℝ) < 6)]
        ring
      exact h13.le
    · have hξne : ξ x - x₀ ≠ 0 := sub_ne_zero.mpr hξx₀
      have h_id : iteratedDeriv 3 y x₀ * ((ξ x - x₀) / (x - x₀) - 1 / 3) =
          2 * ((y x - taylorWithinEval y 2 univ x₀ x) / (x - x₀) ^ 3 - iteratedDeriv 3 y x₀ / 6) -
          ((iteratedDeriv 2 y (ξ x) - iteratedDeriv 2 y x₀ -
            iteratedDeriv 3 y x₀ * (ξ x - x₀)) / (ξ x - x₀)) *
            ((ξ x - x₀) / (x - x₀)) := by
        rw [h_alg]
        field_simp [hxx₀, hξne]
        ring
      rw [h_id]
      calc
        _ ≤ |2 * ((y x - taylorWithinEval y 2 univ x₀ x) / (x - x₀) ^ 3 -
              iteratedDeriv 3 y x₀ / 6)| +
            |((iteratedDeriv 2 y (ξ x) - iteratedDeriv 2 y x₀ -
              iteratedDeriv 3 y x₀ * (ξ x - x₀)) / (ξ x - x₀)) *
              ((ξ x - x₀) / (x - x₀))| := abs_sub _ _
        _ = 2 * |(y x - taylorWithinEval y 2 univ x₀ x) / (x - x₀) ^ 3 - iteratedDeriv 3 y x₀ / 6| +
            |(iteratedDeriv 2 y (ξ x) - iteratedDeriv 2 y x₀ -
              iteratedDeriv 3 y x₀ * (ξ x - x₀)) / (ξ x - x₀)| *
              |(ξ x - x₀) / (x - x₀)| := by
          rw [abs_mul, abs_mul, Nat.abs_ofNat]
  have h_ev_small : ∀ᶠ x in 𝓝[≠] x₀,
      |(iteratedDeriv 2 y (ξ x) - iteratedDeriv 2 y x₀ -
        iteratedDeriv 3 y x₀ * (ξ x - x₀)) / (ξ x - x₀)| ≤ |iteratedDeriv 3 y x₀| / 2 := by
    have hpos : 0 < |iteratedDeriv 3 y x₀| / 2 := half_pos (abs_pos.mpr hy₃_ne)
    filter_upwards [Metric.tendsto_nhds.mp h_rem_y₂ (|iteratedDeriv 3 y x₀| / 2) hpos] with x hx
    rw [Real.dist_eq, sub_zero] at hx
    exact hx.le
  have h_ratio_bdd : ∀ᶠ x in 𝓝[≠] x₀,
      |(ξ x - x₀) / (x - x₀)| ≤
        2 / |iteratedDeriv 3 y x₀| *
          (2 * |(y x - taylorWithinEval y 2 univ x₀ x) / (x - x₀) ^ 3 - iteratedDeriv 3 y x₀ / 6| +
            |iteratedDeriv 3 y x₀| * (1 / 3)) := by
    filter_upwards [h_bound, h_ev_small] with x hb hs
    have hc : 0 < |iteratedDeriv 3 y x₀| := abs_pos.mpr hy₃_ne
    have h13_abs : |(1 : ℝ) / 3| = 1 / 3 := by norm_num
    have h1 : |iteratedDeriv 3 y x₀| * (|(ξ x - x₀) / (x - x₀)| - 1 / 3) ≤
        |iteratedDeriv 3 y x₀ * ((ξ x - x₀) / (x - x₀) - 1 / 3)| := by
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ hc.le
      conv_lhs => rw [← h13_abs]
      exact abs_sub_abs_le_abs_sub _ _
    have h2 : |(iteratedDeriv 2 y (ξ x) - iteratedDeriv 2 y x₀ -
          iteratedDeriv 3 y x₀ * (ξ x - x₀)) / (ξ x - x₀)| * |(ξ x - x₀) / (x - x₀)| ≤
        (|iteratedDeriv 3 y x₀| / 2) * |(ξ x - x₀) / (x - x₀)| :=
      mul_le_mul_of_nonneg_right hs (abs_nonneg _)
    have h3 : (|iteratedDeriv 3 y x₀| / 2) * |(ξ x - x₀) / (x - x₀)| ≤
        2 * |(y x - taylorWithinEval y 2 univ x₀ x) / (x - x₀) ^ 3 - iteratedDeriv 3 y x₀ / 6| +
          |iteratedDeriv 3 y x₀| * (1 / 3) := by
      linarith
    have hne : |iteratedDeriv 3 y x₀| ≠ 0 := hc.ne'
    calc
      |(ξ x - x₀) / (x - x₀)| =
          2 / |iteratedDeriv 3 y x₀| *
            ((|iteratedDeriv 3 y x₀| / 2) * |(ξ x - x₀) / (x - x₀)|) := by
        field_simp [hne]
      _ ≤ 2 / |iteratedDeriv 3 y x₀| *
          (2 * |(y x - taylorWithinEval y 2 univ x₀ x) / (x - x₀) ^ 3 - iteratedDeriv 3 y x₀ / 6| +
            |iteratedDeriv 3 y x₀| * (1 / 3)) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
  have h_rhs_tendsto : Tendsto
      (fun x ↦
        2 * |(y x - taylorWithinEval y 2 univ x₀ x) / (x - x₀) ^ 3 - iteratedDeriv 3 y x₀ / 6| +
          |(iteratedDeriv 2 y (ξ x) - iteratedDeriv 2 y x₀ -
            iteratedDeriv 3 y x₀ * (ξ x - x₀)) / (ξ x - x₀)| *
            (2 / |iteratedDeriv 3 y x₀| *
              (2 * |(y x - taylorWithinEval y 2 univ x₀ x) / (x - x₀) ^ 3 -
                iteratedDeriv 3 y x₀ / 6| +
                |iteratedDeriv 3 y x₀| * (1 / 3))))
      (𝓝[≠] x₀) (𝓝 0) := by
    have h_t1 : Tendsto
        (fun x ↦ |(y x - taylorWithinEval y 2 univ x₀ x) / (x - x₀) ^ 3 - iteratedDeriv 3 y x₀ / 6|)
        (𝓝[≠] x₀) (𝓝 0) := by
      simpa only [Real.dist_eq] using tendsto_iff_dist_tendsto_zero.mp h_tay_y
    have h_t2 : Tendsto
        (fun x ↦ |(iteratedDeriv 2 y (ξ x) - iteratedDeriv 2 y x₀ -
          iteratedDeriv 3 y x₀ * (ξ x - x₀)) / (ξ x - x₀)|)
        (𝓝[≠] x₀) (𝓝 0) := by
      simpa only [Real.dist_eq, sub_zero] using tendsto_iff_dist_tendsto_zero.mp h_rem_y₂
    have h_t3 : Tendsto
        (fun x ↦ 2 / |iteratedDeriv 3 y x₀| *
          (2 * |(y x - taylorWithinEval y 2 univ x₀ x) / (x - x₀) ^ 3 - iteratedDeriv 3 y x₀ / 6| +
            |iteratedDeriv 3 y x₀| * (1 / 3)))
        (𝓝[≠] x₀) (𝓝 (2 / |iteratedDeriv 3 y x₀| * (2 * 0 + |iteratedDeriv 3 y x₀| * (1 / 3)))) :=
      tendsto_const_nhds.mul ((tendsto_const_nhds.mul h_t1).add tendsto_const_nhds)
    simpa using (tendsto_const_nhds.mul h_t1).add (h_t2.mul h_t3)
  have h_prod_tendsto : Tendsto (fun x ↦ iteratedDeriv 3 y x₀ * ((ξ x - x₀) / (x - x₀) - 1 / 3))
      (𝓝[≠] x₀) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h_rhs_tendsto
    filter_upwards [h_bound, h_ratio_bdd] with x hb hr
    rw [Real.norm_eq_abs]
    refine hb.trans (add_le_add_right ?_ _)
    exact mul_le_mul_of_nonneg_left hr (abs_nonneg _)
  have h_sub_tendsto : Tendsto (fun x ↦ (ξ x - x₀) / (x - x₀) - 1 / 3) (𝓝[≠] x₀) (𝓝 0) := by
    have h_mul := tendsto_const_nhds (x := (iteratedDeriv 3 y x₀)⁻¹).mul h_prod_tendsto
    simpa [hy₃_ne] using h_mul
  have h13_zero : (0 : ℝ) + 1 / 3 = 1 / 3 := zero_add _
  have h_fn : (fun x ↦ (ξ x - x₀) / (x - x₀) - 1 / 3 + 1 / 3) =
      fun x ↦ (ξ x - x₀) / (x - x₀) := by
    ext x
    ring
  rw [← h13_zero, ← h_fn]
  exact h_sub_tendsto.add (tendsto_const_nhds (x := (1 / 3 : ℝ)))

end Papers.arxiv_2302_09216
