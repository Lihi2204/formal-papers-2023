module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mattia Scomparin, "First integrals of
   nonlinear differential equations from nonlocal constants", arXiv:2305.00701 (v1),
   https://arxiv.org/abs/2305.00701v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_00701.ParametricJacobiFamily

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Affine-Exponential Jacobi Subfamily and Non-Vacuity Witnesses

This module continues the formalization of Subsection 3.2.1 of Mattia Scomparin's *"First
integrals of nonlinear differential equations from nonlocal constants"* (`arXiv:2305.00701v1`),
building on `Papers.arxiv_2305_00701.ParametricJacobiFamily` under standard Lean axioms:

1. **Affine-exponential subfamily, companion integral, explicit solutions, and specialization**:
   studies `c₁ = c1Bar`, `c₂(y) = ω₁ c1Bar⁻¹ y + c2Bar`, `c₃(y) = ω₂ c1Bar + c3Bar exp(-y)`,
   analyzes `affineIntegralKVerbatim`, `affineIntegralKRepaired`, and `affineExplicitSol`, proves
   conservation and solution verification for `c3Bar = 0`, necessity of `c3Bar = 0`, counterexamples
   for both discrepancies, and exact specialization to `exFdResidual` / `exFdExplicitSol`.
2. **Concrete non-vacuity witnesses**: verifies non-constant `c₁(x)` conservation (showing the path
   integral exponent is essential) and links the affine-exponential witness to
   `exFdExplicitSol_witness`.

## Main declarations

* `affineParamC1`, `affineParamC2`, `affineParamC3`, `affineIntegralKVerbatim`,
  `affineIntegralKRepaired`, `affineExplicitSol`, `hasDerivAt_affineIntegralKRepaired`,
  `affineIntegralKRepaired_eq_const`, `parametricJacobiResidual_affineExplicitSol`,
  `isParametricJacobiSolOn_affineExplicitSol`, `c3Bar_eq_zero_of_affineExplicitSol`,
  `affineIntegralKVerbatim_counterexample`, `affineSolr_counterexample_c3_nonzero`.
* `parametricJacobiResidual_exFd_eq`, `parametricFirstIntegralLocal_exFd_eq`,
  `affineIntegralKRepaired_exFd_eq`, `affineExplicitSol_exFd_eq`.
* `parametricNonlocalIntegral_nonconst_c1_witness`, `parametricAffineSol_exFd_witness`.

## Source correspondence

* `scomparin_nonlocal_jacobi.tex` (`arXiv:2305.00701v1`,
  Subsection 3.2.1, second Example, lines 582–597):
  * Affine-exponential subfamily (`\eqref{eq:lpqert}`–`\eqref{eq:solr}`, lines 582–593):
    `affineParamC1`, `affineParamC2`, `affineParamC3`, `affineIntegralKVerbatim`,
    `affineIntegralKRepaired`, `affineExplicitSol`, `hasDerivAt_affineIntegralKRepaired`,
    `affineIntegralKRepaired_eq_const`, `parametricJacobiResidual_affineExplicitSol`,
    `isParametricJacobiSolOn_affineExplicitSol`, `c3Bar_eq_zero_of_affineExplicitSol`,
    `affineIntegralKVerbatim_counterexample`, `affineSolr_counterexample_c3_nonzero`.
  * Specialization to Example `\ref{ex:fd}` (lines 595–597): `parametricJacobiResidual_exFd_eq`,
    `parametricFirstIntegralLocal_exFd_eq`, `affineIntegralKRepaired_exFd_eq`,
    `affineExplicitSol_exFd_eq`.

## Formalization notes

* In `\eqref{eq:lpqert}`–`\eqref{eq:solr}` (lines 582–592 of
  `scomparin_nonlocal_jacobi.tex`, `arXiv:2305.00701v1`),
  `\eqref{eq:lpqert}` omits `c2Bar` from `exp((1 / 2)(ω₁ x + c1Bar c2Bar))`, and taking
  `c₃(x) = ω₂ c1Bar + c3Bar exp(-x)` violates the parametric compatibility relation unless
  `c3Bar = 0`. These phenomena are exhibited by `affineIntegralKVerbatim_counterexample`,
  `affineSolr_counterexample_c3_nonzero`, and `c3Bar_eq_zero_of_affineExplicitSol`, and repaired for
  `c3Bar = 0` by `affineIntegralKRepaired_eq_const` and `isParametricJacobiSolOn_affineExplicitSol`.
* `parametricNonlocalIntegral_nonconst_c1_witness` provides a concrete solution with non-constant
  `c₁(x)` demonstrating that the path integral exponent in `parametricNonlocalIntegral` is
  genuinely needed when `c₁` is not constant.
-/

@[expose] public section

namespace Papers.arxiv_2305_00701

open Filter MeasureTheory Set
open scoped ContDiff Interval Topology

/-! ### 1. Affine-Exponential Subfamily, Companion Integral, Counterexamples, and Specialization -/

section AffineSubfamily

/-- Constant parameter function `c₁(y) = c1Bar` for the affine-exponential subfamily. -/
def affineParamC1 (c1Bar _y : ℝ) : ℝ := c1Bar

/-- Definitional unfolding of `affineParamC1`. -/
theorem affineParamC1_def (c1Bar y : ℝ) : affineParamC1 c1Bar y = c1Bar := rfl

/-- Affine parameter function `c₂(y) = ω₁ c1Bar⁻¹ y + c2Bar` for the affine-exponential
subfamily. -/
noncomputable def affineParamC2 (c1Bar c2Bar ω₁ y : ℝ) : ℝ := ω₁ * c1Bar⁻¹ * y + c2Bar

/-- Definitional unfolding of `affineParamC2`. -/
theorem affineParamC2_def (c1Bar c2Bar ω₁ y : ℝ) :
    affineParamC2 c1Bar c2Bar ω₁ y = ω₁ * c1Bar⁻¹ * y + c2Bar := rfl

/-- Exponential parameter function `c₃(y) = ω₂ c1Bar + c3Bar exp(-y)` for the affine-exponential
subfamily. -/
noncomputable def affineParamC3 (c1Bar c3Bar ω₂ y : ℝ) : ℝ :=
  ω₂ * c1Bar + c3Bar * Real.exp (-y)

/-- Definitional unfolding of `affineParamC3`. -/
theorem affineParamC3_def (c1Bar c3Bar ω₂ y : ℝ) :
    affineParamC3 c1Bar c3Bar ω₂ y = ω₂ * c1Bar + c3Bar * Real.exp (-y) := rfl

/-- Verbatim companion integral formula printed in the source
`2 ω₁⁻¹ exp((1 / 2)(ω₁ x + c1Bar)) + I_tilde exp(-c1Bar t) - 4 ω₂ exp(-(1 / 2) c1Bar t)`
(omitting the factor `c2Bar` multiplying `c1Bar` in the first exponential). -/
noncomputable def affineIntegralKVerbatim (c1Bar ω₁ ω₂ I_tilde : ℝ) (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  2 * ω₁⁻¹ * Real.exp ((1 / 2) * (ω₁ * x t + c1Bar)) +
    I_tilde * Real.exp (-c1Bar * t) - 4 * ω₂ * Real.exp (-(1 / 2) * c1Bar * t)

/-- Definitional unfolding of `affineIntegralKVerbatim`. -/
theorem affineIntegralKVerbatim_def (c1Bar ω₁ ω₂ I_tilde : ℝ) (x : ℝ → ℝ) (t : ℝ) :
    affineIntegralKVerbatim c1Bar ω₁ ω₂ I_tilde x t =
      2 * ω₁⁻¹ * Real.exp ((1 / 2) * (ω₁ * x t + c1Bar)) +
        I_tilde * Real.exp (-c1Bar * t) - 4 * ω₂ * Real.exp (-(1 / 2) * c1Bar * t) := rfl

/-- Repaired companion integral
`2 ω₁⁻¹ exp((1 / 2)(ω₁ x + c1Bar c2Bar)) + I_tilde exp(-c1Bar t) - 4 ω₂ exp(-(1 / 2) c1Bar t)`
restoring `c2Bar` in the exponent. -/
noncomputable def affineIntegralKRepaired (c1Bar c2Bar ω₁ ω₂ I_tilde : ℝ)
    (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  2 * ω₁⁻¹ * Real.exp ((1 / 2) * (ω₁ * x t + c1Bar * c2Bar)) +
    I_tilde * Real.exp (-c1Bar * t) - 4 * ω₂ * Real.exp (-(1 / 2) * c1Bar * t)

/-- Definitional unfolding of `affineIntegralKRepaired`. -/
theorem affineIntegralKRepaired_def (c1Bar c2Bar ω₁ ω₂ I_tilde : ℝ) (x : ℝ → ℝ) (t : ℝ) :
    affineIntegralKRepaired c1Bar c2Bar ω₁ ω₂ I_tilde x t =
      2 * ω₁⁻¹ * Real.exp ((1 / 2) * (ω₁ * x t + c1Bar * c2Bar)) +
        I_tilde * Real.exp (-c1Bar * t) - 4 * ω₂ * Real.exp (-(1 / 2) * c1Bar * t) := rfl

/-- Explicit two-parameter logarithmic solution family for the affine-exponential subfamily with
`c3Bar = 0`. -/
noncomputable def affineExplicitSol (c1Bar c2Bar ω₁ ω₂ I_tilde K_tilde t : ℝ) : ℝ :=
  2 * ω₁⁻¹ * Real.log
    (ω₁ * Real.exp (-(1 / 2) * c1Bar * c2Bar) *
      (2 * ω₂ * Real.exp (-(1 / 2) * c1Bar * t) -
        (1 / 2) * I_tilde * Real.exp (-c1Bar * t) + (1 / 2) * K_tilde))

/-- Definitional unfolding of `affineExplicitSol`. -/
theorem affineExplicitSol_def (c1Bar c2Bar ω₁ ω₂ I_tilde K_tilde t : ℝ) :
    affineExplicitSol c1Bar c2Bar ω₁ ω₂ I_tilde K_tilde t =
      2 * ω₁⁻¹ * Real.log
        (ω₁ * Real.exp (-(1 / 2) * c1Bar * c2Bar) *
          (2 * ω₂ * Real.exp (-(1 / 2) * c1Bar * t) -
            (1 / 2) * I_tilde * Real.exp (-c1Bar * t) + (1 / 2) * K_tilde)) := rfl

private lemma parametricDenom_ne_zero_of_pos {ρ₁ c₁ c₂ : ℝ → ℝ} {p : ℝ × ℝ}
    (hpos : 0 < parametricDenom ρ₁ c₁ c₂ p / c₁ p.2) :
    parametricDenom ρ₁ c₁ c₂ p ≠ 0 := by
  intro h0
  rw [h0, zero_div] at hpos
  exact lt_irrefl 0 hpos

private lemma affineParam_derivs (c1Bar c2Bar c3Bar ω₁ ω₂ : ℝ) :
    (∀ y, deriv (affineParamC1 c1Bar) y = 0) ∧
      (∀ y, deriv (affineParamC2 c1Bar c2Bar ω₁) y = ω₁ * c1Bar⁻¹) ∧
      (∀ y, deriv (affineParamC3 c1Bar c3Bar ω₂) y = -c3Bar * Real.exp (-y)) ∧
      (∀ y, deriv (deriv (affineParamC3 c1Bar c3Bar ω₂)) y = c3Bar * Real.exp (-y)) := by
  have h1 : ∀ y, deriv (affineParamC1 c1Bar) y = 0 := fun y ↦ deriv_const y c1Bar
  have h2 : ∀ y, deriv (affineParamC2 c1Bar c2Bar ω₁) y = ω₁ * c1Bar⁻¹ := fun y ↦ by
    have hd : HasDerivAt (fun z ↦ ω₁ * c1Bar⁻¹ * z + c2Bar) (ω₁ * c1Bar⁻¹) y := by
      convert ((hasDerivAt_id' y).const_mul (ω₁ * c1Bar⁻¹)).add_const c2Bar using 1; ring
    exact hd.deriv
  have h3_fun : deriv (affineParamC3 c1Bar c3Bar ω₂) = fun y ↦ -c3Bar * Real.exp (-y) :=
    funext fun y ↦ by
      have hd : HasDerivAt (fun z ↦ ω₂ * c1Bar + c3Bar * Real.exp (-z))
          (-c3Bar * Real.exp (-y)) y := by
        convert (((hasDerivAt_id' y).fun_neg).exp.const_mul c3Bar).const_add (ω₂ * c1Bar) using 1
        ring
      exact hd.deriv
  have h4 : ∀ y, deriv (deriv (affineParamC3 c1Bar c3Bar ω₂)) y = c3Bar * Real.exp (-y) := by
    intro y; rw [h3_fun]
    have hd : HasDerivAt (fun z ↦ -c3Bar * Real.exp (-z)) (c3Bar * Real.exp (-y)) y := by
      convert ((hasDerivAt_id' y).fun_neg).exp.const_mul (-c3Bar) using 1; ring
    exact hd.deriv
  exact ⟨h1, h2, fun y ↦ congrFun h3_fun y, h4⟩

private lemma affineParam_theta {c1Bar : ℝ} (hc1Bar : c1Bar ≠ 0) (c2Bar ω₁ : ℝ) (p : ℝ × ℝ) :
    parametricTheta (affineParamC1 c1Bar) (affineParamC2 c1Bar c2Bar ω₁) p =
      c1Bar * p.1 + ω₁ * p.2 + c1Bar * c2Bar := by
  rw [parametricTheta_def, affineParamC1_def, affineParamC2_def]; field_simp [hc1Bar]; ring

/-- **Exact derivative of `affineIntegralKRepaired`**: along any `C¹` curve `x` on open `J` with
`c1Bar ≠ 0` and `ω₁ ≠ 0`, the derivative of `affineIntegralKRepaired` equals
`c1Bar exp(-c1Bar t) (parametricFirstIntegralLocal ... (c3Bar = 0) x t - I_tilde)`. -/
theorem hasDerivAt_affineIntegralKRepaired {c1Bar c2Bar ω₁ ω₂ I_tilde : ℝ}
    (hc1Bar : c1Bar ≠ 0) (hω1 : ω₁ ≠ 0) {x : ℝ → ℝ} {J : Set ℝ}
    (hJ : IsOpen J) (hx : ContDiffOn ℝ 1 x J) {t : ℝ} (ht : t ∈ J) :
    HasDerivAt (affineIntegralKRepaired c1Bar c2Bar ω₁ ω₂ I_tilde x)
      (c1Bar * Real.exp (-c1Bar * t) *
        (parametricFirstIntegralLocal (affineParamC1 c1Bar)
          (affineParamC2 c1Bar c2Bar ω₁) (affineParamC3 c1Bar 0 ω₂) x t - I_tilde)) t := by
  have hx1 : HasDerivAt x (deriv x t) t :=
    ((hx.contDiffAt (hJ.mem_nhds ht)).differentiableAt one_ne_zero).hasDerivAt
  have hd1 : HasDerivAt (fun s ↦ 2 * ω₁⁻¹ * Real.exp ((1 / 2) * (ω₁ * x s + c1Bar * c2Bar)))
      (deriv x t * Real.exp ((1 / 2) * (ω₁ * x t + c1Bar * c2Bar))) t := by
    have harg : HasDerivAt (fun s ↦ (1 / 2) * (ω₁ * x s + c1Bar * c2Bar))
        ((1 / 2) * ω₁ * deriv x t) t := by
      convert (((hx1.const_mul ω₁).add_const (c1Bar * c2Bar)).const_mul (1 / 2)) using 1; ring
    convert (harg.exp.const_mul (2 * ω₁⁻¹)) using 1; field_simp [hω1]
  have hd2 : HasDerivAt (fun s ↦ I_tilde * Real.exp (-c1Bar * s))
      (-c1Bar * I_tilde * Real.exp (-c1Bar * t)) t := by
    have harg : HasDerivAt (fun s ↦ -c1Bar * s) (-c1Bar) t := by
      convert (hasDerivAt_id' t).const_mul (-c1Bar) using 1; ring
    convert (harg.exp.const_mul I_tilde) using 1; ring
  have hd3 : HasDerivAt (fun s ↦ 4 * ω₂ * Real.exp (-(1 / 2) * c1Bar * s))
      (-2 * ω₂ * c1Bar * Real.exp (-(1 / 2) * c1Bar * t)) t := by
    have harg : HasDerivAt (fun s ↦ -(1 / 2) * c1Bar * s) (-(1 / 2) * c1Bar) t := by
      convert (hasDerivAt_id' t).const_mul (-(1 / 2) * c1Bar) using 1; ring
    convert (harg.exp.const_mul (4 * ω₂)) using 1; ring
  have hfun : (fun s ↦ 2 * ω₁⁻¹ * Real.exp ((1 / 2) * (ω₁ * x s + c1Bar * c2Bar)) +
        I_tilde * Real.exp (-c1Bar * s) - 4 * ω₂ * Real.exp (-(1 / 2) * c1Bar * s)) =
      affineIntegralKRepaired c1Bar c2Bar ω₁ ω₂ I_tilde x :=
    funext fun s ↦ (affineIntegralKRepaired_def c1Bar c2Bar ω₁ ω₂ I_tilde x s).symm
  have htot := (hd1.fun_add hd2).fun_sub hd3
  rw [hfun] at htot
  refine htot.congr_deriv ?_
  have hd3z : deriv (affineParamC3 c1Bar 0 ω₂) (x t) = 0 := by
    rw [(affineParam_derivs c1Bar c2Bar 0 ω₁ ω₂).2.2.1]; ring
  rw [parametricFirstIntegralLocal_def, affineParamC1_def, affineParamC3_def, hd3z,
    affineParam_theta hc1Bar]
  have he1 : Real.exp (-c1Bar * t) * Real.exp ((1 / 2) * c1Bar * t) =
      Real.exp (-(1 / 2) * c1Bar * t) := by rw [← Real.exp_add]; congr 1; ring
  have he2 : Real.exp (-c1Bar * t) * (Real.exp ((1 / 2) * c1Bar * t) *
        Real.exp ((1 / 2) * (c1Bar * t + ω₁ * x t + c1Bar * c2Bar))) =
      Real.exp ((1 / 2) * (ω₁ * x t + c1Bar * c2Bar)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hc1_inv : c1Bar * c1Bar⁻¹ = 1 := mul_inv_cancel₀ hc1Bar
  calc deriv x t * Real.exp ((1 / 2) * (ω₁ * x t + c1Bar * c2Bar)) +
        -c1Bar * I_tilde * Real.exp (-c1Bar * t) -
        -2 * ω₂ * c1Bar * Real.exp (-(1 / 2) * c1Bar * t)
      = deriv x t * (Real.exp (-c1Bar * t) * (Real.exp ((1 / 2) * c1Bar * t) *
          Real.exp ((1 / 2) * (c1Bar * t + ω₁ * x t + c1Bar * c2Bar)))) * (c1Bar * c1Bar⁻¹) +
        2 * ω₂ * c1Bar * (Real.exp (-c1Bar * t) * Real.exp ((1 / 2) * c1Bar * t)) *
          (c1Bar * c1Bar⁻¹) - c1Bar * Real.exp (-c1Bar * t) * I_tilde := by
        rw [he1, he2, hc1_inv]; ring
    _ = _ := by ring

/-- **Conservation of `affineIntegralKRepaired` when `c3Bar = 0`**: along any solution of the
affine-exponential parametric Jacobi ODE with `c3Bar = 0` (`c1Bar ≠ 0`, `ω₁ ≠ 0`) on open convex
`J`, setting `I_tilde := parametricFirstIntegralLocal ... x t₀` makes `affineIntegralKRepaired`
constant on `J`. -/
theorem affineIntegralKRepaired_eq_const {c1Bar c2Bar ω₁ ω₂ : ℝ} (hc1Bar : c1Bar ≠ 0)
    (hω1 : ω₁ ≠ 0) {x : ℝ → ℝ} {J : Set ℝ} (hJ : IsOpen J) (hJc : Convex ℝ J)
    (hD_ne : ∀ s ∈ J,
      parametricDenom (affineParamC3 c1Bar 0 ω₂) (affineParamC1 c1Bar)
        (affineParamC2 c1Bar c2Bar ω₁) (s, x s) ≠ 0)
    (hsol : IsParametricJacobiSolOn (affineParamC1 c1Bar) (affineParamC2 c1Bar c2Bar ω₁)
      (affineParamC3 c1Bar 0 ω₂) x J)
    {t₀ t₁ t₂ : ℝ} (ht₀ : t₀ ∈ J) (ht₁ : t₁ ∈ J) (ht₂ : t₂ ∈ J) :
    let I_tilde := parametricFirstIntegralLocal (affineParamC1 c1Bar)
      (affineParamC2 c1Bar c2Bar ω₁) (affineParamC3 c1Bar 0 ω₂) x t₀
    affineIntegralKRepaired c1Bar c2Bar ω₁ ω₂ I_tilde x t₁ =
      affineIntegralKRepaired c1Bar c2Bar ω₁ ω₂ I_tilde x t₂ := by
  intro I_tilde
  have hc2_cd : ContDiffOn ℝ 1 (affineParamC2 c1Bar c2Bar ω₁) univ :=
    ((contDiff_const.mul contDiff_id).add contDiff_const).contDiffOn
  have hc3_cd : ContDiffOn ℝ 2 (affineParamC3 c1Bar 0 ω₂) univ :=
    (contDiff_const.add (contDiff_const.mul contDiff_id.neg.exp)).contDiffOn
  have hc3'_0 : ∀ y ∈ (univ : Set ℝ), deriv (affineParamC3 c1Bar 0 ω₂) y = 0 := fun y _ ↦ by
    rw [(affineParam_derivs c1Bar c2Bar 0 ω₁ ω₂).2.2.1]; ring
  have hd : ∀ t ∈ J, HasDerivAt (affineIntegralKRepaired c1Bar c2Bar ω₁ ω₂ I_tilde x) 0 t := by
    intro t ht
    have h := hasDerivAt_affineIntegralKRepaired (c2Bar := c2Bar) (ω₂ := ω₂) (I_tilde := I_tilde)
      hc1Bar hω1 hJ (hsol.1.of_le one_le_two) ht
    have hIeq : parametricFirstIntegralLocal (affineParamC1 c1Bar) (affineParamC2 c1Bar c2Bar ω₁)
        (affineParamC3 c1Bar 0 ω₂) x t = I_tilde :=
      parametricFirstIntegralLocal_eq_const isOpen_univ hc1Bar hc2_cd hc3_cd
        (Or.inl hc3'_0) hD_ne hJ hJc hsol (fun _ _ ↦ mem_univ _) ht ht₀
    rwa [hIeq, sub_self, mul_zero] at h
  exact hJ.is_const_of_deriv_eq_zero hJc.isPreconnected
    (fun t ht ↦ (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hd t ht).deriv) ht₁ ht₂

private lemma affineExplicitSol_aux {c1Bar c2Bar ω₁ ω₂ I_tilde K_tilde : ℝ}
    (hc1Bar : c1Bar ≠ 0) (hω1 : ω₁ ≠ 0) {J : Set ℝ} (hJ : IsOpen J)
    (hg_pos : ∀ t ∈ J,
      0 < ω₁ * Real.exp (-(1 / 2) * c1Bar * c2Bar) *
        (2 * ω₂ * Real.exp (-(1 / 2) * c1Bar * t) -
          (1 / 2) * I_tilde * Real.exp (-c1Bar * t) + (1 / 2) * K_tilde)) :
    ContDiffOn ℝ 2 (affineExplicitSol c1Bar c2Bar ω₁ ω₂ I_tilde K_tilde) J ∧
      (∀ t ∈ J, affineIntegralKRepaired c1Bar c2Bar ω₁ ω₂ I_tilde
        (affineExplicitSol c1Bar c2Bar ω₁ ω₂ I_tilde K_tilde) t = K_tilde) ∧
      (∀ t ∈ J, parametricFirstIntegralLocal (affineParamC1 c1Bar)
        (affineParamC2 c1Bar c2Bar ω₁) (affineParamC3 c1Bar 0 ω₂)
        (affineExplicitSol c1Bar c2Bar ω₁ ω₂ I_tilde K_tilde) t = I_tilde) ∧
      (∀ t ∈ J, parametricJacobiResidual (affineParamC1 c1Bar) (affineParamC2 c1Bar c2Bar ω₁)
        (affineParamC3 c1Bar 0 ω₂)
        (affineExplicitSol c1Bar c2Bar ω₁ ω₂ I_tilde K_tilde) t = 0) := by
  let x := affineExplicitSol c1Bar c2Bar ω₁ ω₂ I_tilde K_tilde
  let g : ℝ → ℝ := fun t ↦ ω₁ * Real.exp (-(1 / 2) * c1Bar * c2Bar) *
    (2 * ω₂ * Real.exp (-(1 / 2) * c1Bar * t) -
      (1 / 2) * I_tilde * Real.exp (-c1Bar * t) + (1 / 2) * K_tilde)
  have hg_cd : ContDiffOn ℝ 2 g J :=
    (contDiff_const.mul (((contDiff_const.mul (contDiff_const.mul contDiff_id).exp).sub
      (contDiff_const.mul (contDiff_const.mul contDiff_id).exp)).add contDiff_const)).contDiffOn
  have hx_cd : ContDiffOn ℝ 2 x J := by
    have hfun : x = fun t ↦ 2 * ω₁⁻¹ * Real.log (g t) :=
      funext fun t ↦ affineExplicitSol_def c1Bar c2Bar ω₁ ω₂ I_tilde K_tilde t
    rw [hfun]; exact contDiffOn_const.mul (hg_cd.log fun t ht ↦ ne_of_gt (hg_pos t ht))
  have hK : ∀ t ∈ J, affineIntegralKRepaired c1Bar c2Bar ω₁ ω₂ I_tilde x t = K_tilde := by
    intro t ht
    dsimp only [x]; rw [affineIntegralKRepaired_def, affineExplicitSol_def]
    have harg : (1 / 2) * (ω₁ * (2 * ω₁⁻¹ * Real.log (g t)) + c1Bar * c2Bar) =
        Real.log (g t) + (1 / 2) * c1Bar * c2Bar := by field_simp [hω1]
    rw [harg, Real.exp_add, Real.exp_log (hg_pos t ht)]
    have he : Real.exp (-(1 / 2) * c1Bar * c2Bar) * Real.exp ((1 / 2) * c1Bar * c2Bar) = 1 := by
      rw [← Real.exp_add, show -(1 / 2) * c1Bar * c2Bar + (1 / 2) * c1Bar * c2Bar = 0 by ring,
        Real.exp_zero]
    have hw : ω₁⁻¹ * ω₁ = 1 := inv_mul_cancel₀ hω1
    calc _ = 2 * (ω₁⁻¹ * ω₁) *
            (Real.exp (-(1 / 2) * c1Bar * c2Bar) * Real.exp ((1 / 2) * c1Bar * c2Bar)) *
            (2 * ω₂ * Real.exp (-(1 / 2) * c1Bar * t) -
              (1 / 2) * I_tilde * Real.exp (-c1Bar * t) + (1 / 2) * K_tilde) +
          I_tilde * Real.exp (-c1Bar * t) - 4 * ω₂ * Real.exp (-(1 / 2) * c1Bar * t) := by ring
      _ = K_tilde := by rw [hw, he]; ring
  have hI : ∀ t ∈ J, parametricFirstIntegralLocal (affineParamC1 c1Bar)
      (affineParamC2 c1Bar c2Bar ω₁) (affineParamC3 c1Bar 0 ω₂) x t = I_tilde := by
    intro t ht
    have hd1 := hasDerivAt_affineIntegralKRepaired (c2Bar := c2Bar) (ω₂ := ω₂) (I_tilde := I_tilde)
      hc1Bar hω1 hJ (hx_cd.of_le one_le_two) ht
    have hd0 : HasDerivAt (affineIntegralKRepaired c1Bar c2Bar ω₁ ω₂ I_tilde x) 0 t :=
      (hasDerivAt_const t K_tilde).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hJ.mem_nhds ht) fun s hs ↦ hK s hs)
    exact sub_eq_zero.mp ((mul_eq_zero.mp (hd1.unique hd0)).resolve_left
      (mul_ne_zero hc1Bar (Real.exp_ne_zero _)))
  have hres : ∀ t ∈ J, parametricJacobiResidual (affineParamC1 c1Bar) (affineParamC2 c1Bar c2Bar ω₁)
      (affineParamC3 c1Bar 0 ω₂) x t = 0 := by
    intro t ht
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hJ t ht
    have htB : t ∈ Metric.ball t ε := Metric.mem_ball_self hε
    have hc2_cd : ContDiffOn ℝ 1 (affineParamC2 c1Bar c2Bar ω₁) univ :=
      ((contDiff_const.mul contDiff_id).add contDiff_const).contDiffOn
    have hc3_cd : ContDiffOn ℝ 2 (affineParamC3 c1Bar 0 ω₂) univ :=
      (contDiff_const.add (contDiff_const.mul contDiff_id.neg.exp)).contDiffOn
    have hD0_ne : ∀ s ∈ Metric.ball t ε, parametricDenom (affineParamC3 c1Bar 0 ω₂)
        (affineParamC1 c1Bar) (affineParamC2 c1Bar c2Bar ω₁) (s, x s) ≠ 0 := fun s _ ↦ by
      rw [parametricDenom_def, (affineParam_derivs c1Bar c2Bar 0 ω₁ ω₂).2.2.1]
      simp [Real.exp_ne_zero]
    have hd1 := hasDerivAt_parametricNonlocalIntegral isOpen_univ
      (c₁ := affineParamC1 c1Bar) (c₂ := affineParamC2 c1Bar c2Bar ω₁)
      (c₃ := affineParamC3 c1Bar 0 ω₂) contDiffOn_const hc2_cd hc3_cd (fun _ _ ↦ hc1Bar)
      hD0_ne Metric.isOpen_ball (convex_ball t ε) (hx_cd.mono hball) (fun _ _ ↦ mem_univ _)
      htB htB
    have hc1_eq : affineParamC1 c1Bar = fun _ ↦ c1Bar := rfl
    have hd0 : HasDerivAt (parametricNonlocalIntegral (affineParamC1 c1Bar)
        (affineParamC2 c1Bar c2Bar ω₁) (affineParamC3 c1Bar 0 ω₂) x t) 0 t :=
      (hasDerivAt_const t (Real.exp (-(1 / 2) * c1Bar * t) * I_tilde)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hJ.mem_nhds ht) fun s hs ↦ by
          rw [hc1_eq, parametricNonlocalIntegral_eq_local_of_const, ← hc1_eq, hI s hs])
    have h1 := (mul_eq_zero.mp (hd1.unique hd0)).resolve_left (Real.exp_ne_zero _)
    have hdc3 : deriv (affineParamC3 c1Bar 0 ω₂) (x t) = 0 := by
      rw [(affineParam_derivs c1Bar c2Bar 0 ω₁ ω₂).2.2.1]; ring
    have hdc1 : deriv (affineParamC1 c1Bar) (x t) = 0 := deriv_const (x t) c1Bar
    rw [hdc3, hdc1] at h1
    have h2 : (parametricDenom (affineParamC3 c1Bar 0 ω₂) (affineParamC1 c1Bar)
          (affineParamC2 c1Bar c2Bar ω₁) (t, x t) / affineParamC1 c1Bar (x t)) *
        parametricJacobiResidual (affineParamC1 c1Bar) (affineParamC2 c1Bar c2Bar ω₁)
          (affineParamC3 c1Bar 0 ω₂) x t = 0 := by simpa using h1
    exact (mul_eq_zero.mp h2).resolve_left (div_ne_zero (hD0_ne t htB) hc1Bar)
  exact ⟨hx_cd, hK, hI, hres⟩

/-- **Exact residual identity for `affineExplicitSol` with arbitrary `c3Bar`**: on open `J` where
the logarithm argument is positive and `parametricDenom` is nonzero (`c1Bar ≠ 0`, `ω₁ ≠ 0`),
`parametricDenom * parametricJacobiResidual = c3Bar exp(-x) (-2 x'' + 2 x'² + c1Bar)`. -/
theorem parametricJacobiResidual_affineExplicitSol {c1Bar c2Bar c3Bar ω₁ ω₂ I_tilde K_tilde : ℝ}
    (hc1Bar : c1Bar ≠ 0) (hω1 : ω₁ ≠ 0) {J : Set ℝ} (hJ : IsOpen J)
    (hg_pos : ∀ s ∈ J,
      0 < ω₁ * Real.exp (-(1 / 2) * c1Bar * c2Bar) *
        (2 * ω₂ * Real.exp (-(1 / 2) * c1Bar * s) -
          (1 / 2) * I_tilde * Real.exp (-c1Bar * s) + (1 / 2) * K_tilde))
    {t : ℝ} (ht : t ∈ J)
    (hD_ne : parametricDenom (affineParamC3 c1Bar c3Bar ω₂) (affineParamC1 c1Bar)
      (affineParamC2 c1Bar c2Bar ω₁)
      (t, affineExplicitSol c1Bar c2Bar ω₁ ω₂ I_tilde K_tilde t) ≠ 0) :
    let x := affineExplicitSol c1Bar c2Bar ω₁ ω₂ I_tilde K_tilde
    parametricDenom (affineParamC3 c1Bar c3Bar ω₂) (affineParamC1 c1Bar)
        (affineParamC2 c1Bar c2Bar ω₁) (t, x t) *
      parametricJacobiResidual (affineParamC1 c1Bar) (affineParamC2 c1Bar c2Bar ω₁)
        (affineParamC3 c1Bar c3Bar ω₂) x t =
      c3Bar * Real.exp (-x t) * (-2 * deriv (deriv x) t + 2 * deriv x t ^ 2 + c1Bar) := by
  intro x
  have hres0 := (affineExplicitSol_aux hc1Bar hω1 hJ hg_pos).2.2.2 t ht
  have hd_gen := affineParam_derivs c1Bar c2Bar c3Bar ω₁ ω₂
  have hd_zero := affineParam_derivs c1Bar c2Bar 0 ω₁ ω₂
  set E : ℝ := Real.exp ((1 / 2) *
    parametricTheta (affineParamC1 c1Bar) (affineParamC2 c1Bar c2Bar ω₁) (t, x t))
  have hE_ne : E ≠ 0 := Real.exp_ne_zero _
  have hD0 : parametricDenom (affineParamC3 c1Bar 0 ω₂) (affineParamC1 c1Bar)
      (affineParamC2 c1Bar c2Bar ω₁) (t, x t) = E := by
    rw [parametricDenom_def, hd_zero.2.2.1]; ring
  have hD : parametricDenom (affineParamC3 c1Bar c3Bar ω₂) (affineParamC1 c1Bar)
      (affineParamC2 c1Bar c2Bar ω₁) (t, x t) = -2 * c3Bar * Real.exp (-x t) + E := by
    rw [parametricDenom_def, hd_gen.2.2.1]; ring
  have hres0' : parametricJacobiResidual (affineParamC1 c1Bar) (affineParamC2 c1Bar c2Bar ω₁)
      (affineParamC3 c1Bar 0 ω₂) x t = 0 := hres0
  rw [parametricJacobiResidual_def, hd_zero.1, hd_zero.2.1, hd_zero.2.2.1, hd_zero.2.2.2, hD0,
    affineParamC1_def, affineParamC3_def] at hres0'
  have hbase : E * (deriv (deriv x) t + (1 / 2) * ω₁ * deriv x t ^ 2 + c1Bar * deriv x t) +
      ω₂ * c1Bar ^ 2 = 0 := by
    have hE_def : Real.exp ((1 / 2) *
      parametricTheta (affineParamC1 c1Bar) (affineParamC2 c1Bar c2Bar ω₁) (t, x t)) = E := rfl
    have hmul := (congrArg (· * E) hres0').trans (zero_mul E)
    rw [← hmul, hE_def]
    field_simp [hE_ne, hc1Bar]
    ring
  rw [parametricJacobiResidual_def, hd_gen.1, hd_gen.2.1, hd_gen.2.2.1, hd_gen.2.2.2,
    affineParamC1_def, affineParamC3_def]
  set D := parametricDenom (affineParamC3 c1Bar c3Bar ω₂) (affineParamC1 c1Bar)
    (affineParamC2 c1Bar c2Bar ω₁) (t, x t)
  have hlhs :
      D * (deriv (deriv x) t +
          (4 * c1Bar * (c3Bar * Real.exp (-x t)) - 4 * (-c3Bar * Real.exp (-x t)) * 0 +
              E * (0 * (parametricTheta (affineParamC1 c1Bar)
                (affineParamC2 c1Bar c2Bar ω₁) (t, x t) - 2) +
                c1Bar ^ 2 * (ω₁ * c1Bar⁻¹))) / (2 * c1Bar * D) * deriv x t ^ 2 +
          c1Bar * E / D * deriv x t + c1Bar * (ω₂ * c1Bar + c3Bar * Real.exp (-x t)) / D) =
        E * (deriv (deriv x) t + (1 / 2) * ω₁ * deriv x t ^ 2 + c1Bar * deriv x t) +
          ω₂ * c1Bar ^ 2 +
          c3Bar * Real.exp (-x t) * (-2 * deriv (deriv x) t + 2 * deriv x t ^ 2 + c1Bar) := by
    field_simp [hD_ne, hc1Bar]; rw [hD]; ring
  rw [hlhs, hbase, zero_add]

/-- **Verification of the explicit two-parameter affine-exponential solution when `c3Bar = 0`**:
on open `J` where the logarithm argument is strictly positive (`c1Bar ≠ 0`, `ω₁ ≠ 0`),
`affineExplicitSol` solves the parametric Jacobi ODE with `c3Bar = 0` and attains constant
integrals `parametricFirstIntegralLocal = I_tilde` and `affineIntegralKRepaired = K_tilde`. -/
theorem isParametricJacobiSolOn_affineExplicitSol {c1Bar c2Bar ω₁ ω₂ I_tilde K_tilde : ℝ}
    (hc1Bar : c1Bar ≠ 0) (hω1 : ω₁ ≠ 0) {J : Set ℝ} (hJ : IsOpen J)
    (hg_pos : ∀ t ∈ J,
      0 < ω₁ * Real.exp (-(1 / 2) * c1Bar * c2Bar) *
        (2 * ω₂ * Real.exp (-(1 / 2) * c1Bar * t) -
          (1 / 2) * I_tilde * Real.exp (-c1Bar * t) + (1 / 2) * K_tilde)) :
    let x := affineExplicitSol c1Bar c2Bar ω₁ ω₂ I_tilde K_tilde
    IsParametricJacobiSolOn (affineParamC1 c1Bar) (affineParamC2 c1Bar c2Bar ω₁)
        (affineParamC3 c1Bar 0 ω₂) x J ∧
      (∀ t ∈ J, parametricFirstIntegralLocal (affineParamC1 c1Bar)
        (affineParamC2 c1Bar c2Bar ω₁) (affineParamC3 c1Bar 0 ω₂) x t = I_tilde) ∧
      (∀ t ∈ J, affineIntegralKRepaired c1Bar c2Bar ω₁ ω₂ I_tilde x t = K_tilde) := by
  have h := affineExplicitSol_aux hc1Bar hω1 hJ hg_pos
  exact ⟨⟨h.1, h.2.2.2⟩, h.2.2.1, h.2.1⟩

/-- **Necessity of `c3Bar = 0` for the explicit affine-exponential solution formula**: taking
`ω₂ = 0`, `I_tilde = 0`, and `K_tilde = 2 ω₁⁻¹ exp((1 / 2) c1Bar c2Bar)` gives `x(t) = 0`; if
this solves the parametric Jacobi ODE at any `t ∈ J` with `parametricDenom ≠ 0`, then
`c3Bar = 0`. -/
theorem c3Bar_eq_zero_of_affineExplicitSol {c1Bar c2Bar c3Bar ω₁ : ℝ}
    (hc1Bar : c1Bar ≠ 0) (hω1 : ω₁ ≠ 0) {J : Set ℝ} (hJ : IsOpen J) {t : ℝ} (ht : t ∈ J)
    (hD_ne : parametricDenom (affineParamC3 c1Bar c3Bar 0) (affineParamC1 c1Bar)
      (affineParamC2 c1Bar c2Bar ω₁) (t, 0) ≠ 0)
    (hsol : IsParametricJacobiSolOn (affineParamC1 c1Bar) (affineParamC2 c1Bar c2Bar ω₁)
      (affineParamC3 c1Bar c3Bar 0)
      (affineExplicitSol c1Bar c2Bar ω₁ 0 0 (2 * ω₁⁻¹ * Real.exp ((1 / 2) * c1Bar * c2Bar))) J) :
    c3Bar = 0 := by
  set K₀ := 2 * ω₁⁻¹ * Real.exp ((1 / 2) * c1Bar * c2Bar)
  have hg_one : ∀ s : ℝ, ω₁ * Real.exp (-(1 / 2) * c1Bar * c2Bar) *
      (2 * (0 : ℝ) * Real.exp (-(1 / 2) * c1Bar * s) -
        (1 / 2) * (0 : ℝ) * Real.exp (-c1Bar * s) + (1 / 2) * K₀) = 1 := fun s ↦ by
    dsimp only [K₀]
    have he : Real.exp (-(1 / 2) * c1Bar * c2Bar) * Real.exp ((1 / 2) * c1Bar * c2Bar) = 1 := by
      rw [← Real.exp_add, show -(1 / 2) * c1Bar * c2Bar + (1 / 2) * c1Bar * c2Bar = 0 by ring,
        Real.exp_zero]
    calc _ = (ω₁ * ω₁⁻¹) *
            (Real.exp (-(1 / 2) * c1Bar * c2Bar) * Real.exp ((1 / 2) * c1Bar * c2Bar)) := by ring
      _ = 1 := by rw [mul_inv_cancel₀ hω1, he, mul_one]
  have hx_zero : affineExplicitSol c1Bar c2Bar ω₁ 0 0 K₀ = fun _ ↦ (0 : ℝ) :=
    funext fun s ↦ by rw [affineExplicitSol_def, hg_one s, Real.log_one, mul_zero]
  have hD_ne' : parametricDenom (affineParamC3 c1Bar c3Bar 0) (affineParamC1 c1Bar)
      (affineParamC2 c1Bar c2Bar ω₁) (t, affineExplicitSol c1Bar c2Bar ω₁ 0 0 K₀ t) ≠ 0 := by
    rwa [hx_zero]
  have hres := parametricJacobiResidual_affineExplicitSol (c3Bar := c3Bar) hc1Bar hω1 hJ
    (fun s _ ↦ by rw [hg_one s]; norm_num) ht hD_ne'
  dsimp only at hres
  rw [hsol.2 t ht, mul_zero, hx_zero] at hres
  simp only [deriv_const', deriv_const, neg_zero, Real.exp_zero, mul_one, mul_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, zero_add] at hres
  exact (mul_eq_zero.mp hres.symm).resolve_right hc1Bar

/-- **Counterexample refuting the verbatim companion integral formula (omitted `c2Bar`)**: for
`c1Bar = 2`, `c2Bar = 3`, `c3Bar = 0`, `ω₁ = 1`, `ω₂ = 1`, `I_tilde = 0`, `K_tilde = 0`,
`x := affineExplicitSol 2 3 1 1 0 0` solves the parametric Jacobi ODE globally with
`parametricDenom / c₁ > 0` and constant `affineIntegralKRepaired = 0`, yet
`affineIntegralKVerbatim` takes distinct values at `t = 0` and `t = 1`. -/
theorem affineIntegralKVerbatim_counterexample :
    let x := affineExplicitSol 2 3 1 1 0 0
    IsParametricJacobiSolOn (affineParamC1 2) (affineParamC2 2 3 1) (affineParamC3 2 0 1) x univ ∧
      (∀ t : ℝ, 0 < parametricDenom (affineParamC3 2 0 1) (affineParamC1 2)
        (affineParamC2 2 3 1) (t, x t) / affineParamC1 2 (x t)) ∧
      (∀ t : ℝ, affineIntegralKRepaired 2 3 1 1 0 x t = 0) ∧
      affineIntegralKVerbatim 2 1 1 0 x 0 ≠ affineIntegralKVerbatim 2 1 1 0 x 1 := by
  intro x
  have hg_pos : ∀ t ∈ (univ : Set ℝ),
      0 < (1 : ℝ) * Real.exp (-(1 / 2) * 2 * 3) *
        (2 * (1 : ℝ) * Real.exp (-(1 / 2) * 2 * t) -
          (1 / 2) * (0 : ℝ) * Real.exp (-2 * t) + (1 / 2) * (0 : ℝ)) := fun t _ ↦ by
    nlinarith [Real.exp_pos (-(1 / 2) * (2 : ℝ) * 3), Real.exp_pos (-(1 / 2) * (2 : ℝ) * t)]
  have hmain := isParametricJacobiSolOn_affineExplicitSol (by norm_num) (by norm_num)
    isOpen_univ hg_pos
  dsimp only at hmain
  have hpos : ∀ t, 0 < parametricDenom (affineParamC3 2 0 1) (affineParamC1 2)
      (affineParamC2 2 3 1) (t, x t) / affineParamC1 2 (x t) := fun t ↦ by
    rw [parametricDenom_def, (affineParam_derivs 2 3 0 1 1).2.2.1, affineParamC1_def]
    simp only [neg_zero, zero_mul, mul_zero, zero_add]
    exact div_pos (Real.exp_pos _) (by norm_num)
  refine ⟨hmain.1, hpos, fun t ↦ hmain.2.2 t (mem_univ t), ?_⟩
  have hverb : ∀ t, affineIntegralKVerbatim 2 1 1 0 x t =
      4 * (Real.exp (-2) - 1) * Real.exp (-t) := fun t ↦ by
    have hKt : affineIntegralKRepaired 2 3 1 1 0 x t = 0 := hmain.2.2 t (mem_univ t)
    rw [affineIntegralKRepaired_def] at hKt
    have h2 : 2 * Real.exp ((1 / 2) * (x t + 6)) = 4 * Real.exp (-t) := by
      have hKt' : 2 * Real.exp ((1 / 2) * (x t + 6)) - 4 * Real.exp (-t) = 0 := by
        simpa only [inv_one, mul_one, zero_mul, add_zero, one_mul,
          show (1 / 2 : ℝ) * (x t + 2 * 3) = (1 / 2) * (x t + 6) by ring,
          show -(1 / 2 : ℝ) * 2 * t = -t by ring] using hKt
      linarith
    have hshift : Real.exp ((1 / 2) * (x t + 2)) =
        Real.exp (-2) * Real.exp ((1 / 2) * (x t + 6)) := by rw [← Real.exp_add]; congr 1; ring
    rw [affineIntegralKVerbatim_def]
    simp only [inv_one, mul_one, zero_mul, add_zero, one_mul]
    rw [show -(1 / 2 : ℝ) * 2 * t = -t by ring, hshift]
    linear_combination Real.exp (-2) * h2
  rw [hverb 0, hverb 1]; intro heq
  have hne1 : Real.exp (-2 : ℝ) - 1 ≠ 0 := fun h0 ↦ by
    have := Real.exp_injective (by rw [Real.exp_zero]; linarith : Real.exp (-2 : ℝ) = Real.exp 0)
    linarith
  have := Real.exp_injective (mul_left_cancel₀ (mul_ne_zero (by norm_num) hne1) heq)
  linarith

/-- **Counterexample refuting the explicit affine-exponential solution formula when `c3Bar ≠ 0`**:
for `c1Bar = 1`, `c2Bar = 0`, `c3Bar = 1`, `ω₁ = 1`, `ω₂ = 0`, `I_tilde = 0`, `K_tilde = 2` on
`J = (2 log 2, ∞)`, `x := affineExplicitSol 1 0 1 0 0 2` satisfies logarithm positivity,
`parametricDenom / c₁ > 0`, and `affineIntegralKRepaired = 2` on `J`, yet fails the parametric
Jacobi ODE at `t = 2`. -/
theorem affineSolr_counterexample_c3_nonzero :
    let J : Set ℝ := Ioi (2 * Real.log 2)
    let x := affineExplicitSol 1 0 1 0 0 2
    (∀ t ∈ J, 0 < parametricDenom (affineParamC3 1 1 0) (affineParamC1 1)
        (affineParamC2 1 0 1) (t, x t) / affineParamC1 1 (x t)) ∧
      (∀ t ∈ J, affineIntegralKRepaired 1 0 1 0 0 x t = 2) ∧
      parametricJacobiResidual (affineParamC1 1) (affineParamC2 1 0 1) (affineParamC3 1 1 0) x 2 ≠
        0 ∧
      ¬ IsParametricJacobiSolOn (affineParamC1 1) (affineParamC2 1 0 1)
          (affineParamC3 1 1 0) x J := by
  intro J x
  have hx_zero : x = fun _ ↦ (0 : ℝ) := funext fun t ↦ by
    dsimp only [x]; rw [affineExplicitSol_def]; norm_num
  have hpos : ∀ t ∈ J, 0 < parametricDenom (affineParamC3 1 1 0) (affineParamC1 1)
      (affineParamC2 1 0 1) (t, x t) / affineParamC1 1 (x t) := fun t ht ↦ by
    rw [hx_zero, parametricDenom_def, (affineParam_derivs 1 0 1 1 0).2.2.1,
      affineParam_theta one_ne_zero, affineParamC1_def]
    simp only [neg_zero, Real.exp_zero, mul_one, mul_zero, add_zero, div_one, one_mul]
    have hgt : 2 < Real.exp ((1 / 2) * t) := by
      calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
        _ < Real.exp ((1 / 2) * t) := Real.exp_lt_exp.mpr (by linarith [Set.mem_Ioi.mp ht])
    linarith
  have hK : ∀ t ∈ J, affineIntegralKRepaired 1 0 1 0 0 x t = 2 := fun t _ ↦ by
    rw [hx_zero, affineIntegralKRepaired_def]; norm_num
  have h2J : (2 : ℝ) ∈ J := by
    rw [Set.mem_Ioi]
    have : Real.log 2 < 1 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr
      (by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)])
    linarith
  have hres_ne : parametricJacobiResidual (affineParamC1 1) (affineParamC2 1 0 1)
      (affineParamC3 1 1 0) x 2 ≠ 0 := fun h0 ↦ by
    have hD2 := parametricDenom_ne_zero_of_pos (hpos 2 h2J)
    have hid := parametricJacobiResidual_affineExplicitSol (c1Bar := 1) (c2Bar := 0) (c3Bar := 1)
      (ω₁ := 1) (ω₂ := 0) (I_tilde := 0) (K_tilde := 2) one_ne_zero one_ne_zero isOpen_Ioi
      (fun _ _ ↦ by norm_num) h2J hD2
    dsimp only at hid
    change parametricDenom (affineParamC3 1 1 0) (affineParamC1 1) (affineParamC2 1 0 1) (2, x 2) *
        parametricJacobiResidual (affineParamC1 1) (affineParamC2 1 0 1) (affineParamC3 1 1 0) x 2 =
      1 * Real.exp (-x 2) * (-2 * deriv (deriv x) 2 + 2 * deriv x 2 ^ 2 + 1) at hid
    rw [h0, mul_zero, hx_zero] at hid
    simp only [deriv_const', deriv_const, neg_zero, Real.exp_zero, mul_one, mul_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, zero_add] at hid
    norm_num at hid
  exact ⟨hpos, hK, hres_ne, fun hsol ↦ hres_ne (hsol.2 2 h2J)⟩

/-- Exact specialization of `parametricJacobiResidual` at `(c1Bar, c2Bar, c3Bar, ω₁, ω₂) =
(1, 0, 0, 1, ϱ)` to `exFdResidual ϱ`. -/
theorem parametricJacobiResidual_exFd_eq (ϱ : ℝ) (x : ℝ → ℝ) (t : ℝ) :
    parametricJacobiResidual (affineParamC1 1) (affineParamC2 1 0 1) (affineParamC3 1 0 ϱ) x t =
      exFdResidual ϱ x t := by
  have hd := affineParam_derivs 1 0 0 1 ϱ
  rw [parametricJacobiResidual_def, exFdResidual_def, parametricDenom_def,
    affineParam_theta one_ne_zero, hd.1, hd.2.1, hd.2.2.1, hd.2.2.2,
    affineParamC1_def, affineParamC3_def,
    show (1 / 2) * (1 * t + 1 * x t + 1 * 0) = (t + x t) / 2 by ring]
  set E := Real.exp ((t + x t) / 2)
  have hE_ne : E ≠ 0 := Real.exp_ne_zero _
  have hterm : ϱ / E = ϱ * Real.exp (-(t + x t) / 2) := by
    rw [div_eq_mul_inv]; congr 1; rw [← Real.exp_neg]; congr 1; ring
  calc _ = deriv (deriv x) t + (1 / 2) * deriv x t ^ 2 + deriv x t + ϱ / E := by
        field_simp [hE_ne]; ring
    _ = _ := by rw [hterm]

/-- Exact specialization of `parametricFirstIntegralLocal` at `(c1Bar, c2Bar, c3Bar, ω₁, ω₂) =
(1, 0, 0, 1, ϱ)` to `exFdFirstIntegralI ϱ`. -/
theorem parametricFirstIntegralLocal_exFd_eq (ϱ : ℝ) (x : ℝ → ℝ) (t : ℝ) :
    parametricFirstIntegralLocal (affineParamC1 1) (affineParamC2 1 0 1)
        (affineParamC3 1 0 ϱ) x t =
      exFdFirstIntegralI ϱ x t := by
  have hd := affineParam_derivs 1 0 0 1 ϱ
  rw [parametricFirstIntegralLocal_def, exFdFirstIntegralI_def, affineParamC1_def,
    affineParamC3_def, hd.2.2.1, affineParam_theta one_ne_zero,
    show (1 / 2 : ℝ) * 1 * t = t / 2 by ring,
    show (1 / 2 : ℝ) * (1 * t + 1 * x t + 1 * 0) = (t + x t) / 2 by ring]
  ring

/-- Exact specialization of `affineIntegralKRepaired` at `(c1Bar, c2Bar, ω₁, ω₂) = (1, 0, 1, ϱ)`
to `exFdFirstIntegralJ ϱ`. -/
theorem affineIntegralKRepaired_exFd_eq (ϱ I_tilde : ℝ) (x : ℝ → ℝ) (t : ℝ) :
    affineIntegralKRepaired 1 0 1 ϱ I_tilde x t = exFdFirstIntegralJ ϱ I_tilde x t := by
  rw [affineIntegralKRepaired_def, exFdFirstIntegralJ_def,
    show (1 / 2 : ℝ) * (1 * x t + 1 * 0) = x t / 2 by ring,
    show -(1 : ℝ) * t = -t by ring, show -(1 / 2 : ℝ) * 1 * t = -t / 2 by ring]
  ring

/-- Exact specialization of `affineExplicitSol` at `(c1Bar, c2Bar, ω₁, ω₂) = (1, 0, 1, ϱ)` to
`exFdExplicitSol ϱ`. -/
theorem affineExplicitSol_exFd_eq (ϱ I_tilde J_tilde t : ℝ) :
    affineExplicitSol 1 0 1 ϱ I_tilde J_tilde t = exFdExplicitSol ϱ I_tilde J_tilde t := by
  rw [affineExplicitSol_def, exFdExplicitSol_def,
    show -(1 / 2 : ℝ) * 1 * 0 = 0 by ring, show -(1 / 2 : ℝ) * 1 * t = -t / 2 by ring,
    show -(1 : ℝ) * t = -t by ring, Real.exp_zero]
  simp only [inv_one, mul_one, one_mul]

end AffineSubfamily

/-! ### 2. Concrete Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- **Non-constant `c₁(x)` non-vacuity witness**: for `c₁(y) = -2 / y`, `c₂(y) = -y`, `c₃(y) = 0`,
and `x(t) = t` on `J = (-∞, 0)`, both `c₁'` and `c₂'` are nonzero everywhere on `J`,
`parametricDenom / c₁ > 0` holds, `x` solves the parametric Jacobi ODE,
`parametricNonlocalIntegral` is conserved between `-2` and `-1`, while the local expression
`parametricFirstIntegralLocal` fails to be conserved (confirming the integral exponent is
genuinely required when `c₁` is non-constant). -/
theorem parametricNonlocalIntegral_nonconst_c1_witness :
    let J : Set ℝ := Iio 0
    let c₁ : ℝ → ℝ := fun y ↦ -2 / y
    let c₂ : ℝ → ℝ := fun y ↦ -y
    let c₃ : ℝ → ℝ := fun _ ↦ 0
    let x : ℝ → ℝ := id
    (∀ y ∈ J, deriv c₁ y ≠ 0 ∧ deriv c₂ y ≠ 0) ∧
      (∀ t ∈ J, 0 < parametricDenom c₃ c₁ c₂ (t, x t) / c₁ (x t)) ∧
      IsParametricJacobiSolOn c₁ c₂ c₃ x J ∧
      parametricNonlocalIntegral c₁ c₂ c₃ x (-2) (-2) =
        parametricNonlocalIntegral c₁ c₂ c₃ x (-2) (-1) ∧
      parametricFirstIntegralLocal c₁ c₂ c₃ x (-2) ≠
        parametricFirstIntegralLocal c₁ c₂ c₃ x (-1) := by
  intro J c₁ c₂ c₃ x
  have hdc1 : ∀ y : ℝ, y ≠ 0 → deriv c₁ y = 2 / y ^ 2 := fun y hy ↦ by
    have hd : HasDerivAt (fun z : ℝ ↦ -2 / z) (2 / y ^ 2) y := by
      convert (hasDerivAt_const y (-2 : ℝ)).fun_div (hasDerivAt_id' y) hy using 1; ring
    exact hd.deriv
  have hdc2 : ∀ y : ℝ, deriv c₂ y = -1 := fun y ↦ (hasDerivAt_id' y).fun_neg.deriv
  have hdc3 : deriv c₃ = fun _ ↦ (0 : ℝ) := funext fun y ↦ deriv_const y (0 : ℝ)
  have hddc3 : ∀ y : ℝ, deriv (deriv c₃) y = 0 := fun y ↦ by rw [hdc3]; exact deriv_const y 0
  have hdx : deriv x = fun _ ↦ (1 : ℝ) := funext fun t ↦ (hasDerivAt_id t).deriv
  have hddx : ∀ t : ℝ, deriv (deriv x) t = 0 := fun t ↦ by rw [hdx]; exact deriv_const t 1
  have hθ : ∀ t : ℝ, parametricTheta c₁ c₂ (t, x t) = 0 := fun t ↦ by
    rw [parametricTheta_def]; dsimp only [c₁, c₂, x, id]; ring
  have hD : ∀ t : ℝ, parametricDenom c₃ c₁ c₂ (t, x t) = 1 := fun t ↦ by
    rw [parametricDenom_def, hdc3, hθ t]; norm_num
  have hnondeg : ∀ y ∈ J, deriv c₁ y ≠ 0 ∧ deriv c₂ y ≠ 0 := fun y hy ↦ by
    have hy0 : y ≠ 0 := ne_of_lt (Set.mem_Iio.mp hy)
    rw [hdc1 y hy0, hdc2 y]
    exact ⟨div_ne_zero (by norm_num) (pow_ne_zero 2 hy0), by norm_num⟩
  have hpos : ∀ t ∈ J, 0 < parametricDenom c₃ c₁ c₂ (t, x t) / c₁ (x t) := fun t ht ↦ by
    rw [hD t]; dsimp only [c₁, x, id]
    exact div_pos one_pos (div_pos_of_neg_of_neg (by norm_num) (Set.mem_Iio.mp ht))
  have hsol : IsParametricJacobiSolOn c₁ c₂ c₃ x J := by
    refine ⟨contDiff_id.contDiffOn, fun t ht ↦ ?_⟩
    have ht0 : t ≠ 0 := ne_of_lt (Set.mem_Iio.mp ht)
    rw [parametricJacobiResidual_def, hddx, hdx, hddc3, hdc3, hθ t, hD t]
    change 0 + (4 * c₁ t * 0 - 4 * 0 * deriv c₁ t + Real.exp ((1 / 2) * 0) *
        (deriv c₁ t * (0 - 2) + c₁ t ^ 2 * deriv c₂ t)) / (2 * c₁ t * 1) * 1 ^ 2 +
      c₁ t * Real.exp ((1 / 2) * 0) / 1 * 1 + c₁ t * c₃ t / 1 = 0
    rw [hdc1 t ht0, hdc2 t]
    dsimp only [c₁, c₃]
    norm_num
    field_simp [ht0]; ring
  have hconst : parametricNonlocalIntegral c₁ c₂ c₃ x (-2) (-2) =
      parametricNonlocalIntegral c₁ c₂ c₃ x (-2) (-1) :=
    parametricNonlocalIntegral_eq_const (c₁ := c₁) (c₂ := c₂) (c₃ := c₃) isOpen_Iio
      (contDiffOn_const.div contDiffOn_id fun y hy ↦ ne_of_lt hy) contDiff_id.neg.contDiffOn
      contDiffOn_const (fun y hy ↦ div_ne_zero (by norm_num) (ne_of_lt hy))
      (fun y _ ↦ by rw [hdc3]; dsimp only [c₃]; ring)
      (fun s _ ↦ by rw [hD s]; exact one_ne_zero) isOpen_Iio (convex_Iio 0) hsol
      (fun _ hs ↦ hs) (by norm_num) (by norm_num) (by norm_num)
  have hloc_ne : parametricFirstIntegralLocal c₁ c₂ c₃ x (-2) ≠
      parametricFirstIntegralLocal c₁ c₂ c₃ x (-1) := by
    rw [parametricFirstIntegralLocal_def, parametricFirstIntegralLocal_def, hdc3, hdx, hθ, hθ]
    dsimp only [c₁, c₃, x, id]
    norm_num
  exact ⟨hnondeg, hpos, hsol, hconst, hloc_ne⟩

/-- **Global non-vacuity witness for the affine-exponential family**: for
`(c1Bar, c2Bar, c3Bar, ω₁, ω₂, I_tilde, K_tilde) = (1, 0, 0, 1, 1, 0, 2)`,
`affineExplicitSol 1 0 1 1 0 2` coincides identically with `exFdExplicitSol 1 0 2`, solves the
parametric Jacobi ODE globally on `ℝ`, and attains `parametricFirstIntegralLocal = 0` and
`affineIntegralKRepaired = 2`. -/
theorem parametricAffineSol_exFd_witness :
    let x := affineExplicitSol 1 0 1 1 0 2
    IsParametricJacobiSolOn (affineParamC1 1) (affineParamC2 1 0 1) (affineParamC3 1 0 1) x univ ∧
      x = exFdExplicitSol 1 0 2 ∧
      (∀ t : ℝ, parametricFirstIntegralLocal (affineParamC1 1) (affineParamC2 1 0 1)
        (affineParamC3 1 0 1) x t = 0) ∧
      (∀ t : ℝ, affineIntegralKRepaired 1 0 1 1 0 x t = 2) := by
  intro x
  have hxeq : x = exFdExplicitSol 1 0 2 := funext fun t ↦ affineExplicitSol_exFd_eq 1 0 2 t
  have hw := exFdExplicitSol_witness
  refine ⟨⟨?_, fun t _ ↦ ?_⟩, hxeq, fun t ↦ ?_, fun t ↦ ?_⟩
  · rw [hxeq]; exact hw.1.1
  · rw [parametricJacobiResidual_exFd_eq, hxeq]; exact hw.1.2 t (mem_univ t)
  · rw [parametricFirstIntegralLocal_exFd_eq, hxeq]; exact hw.2.1 t
  · rw [affineIntegralKRepaired_exFd_eq, hxeq]; exact hw.2.2 t

end NonVacuityWitnesses

end Papers.arxiv_2305_00701
