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

public import Papers.arxiv_2305_00701.TimeDependentJacobi

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Parametric Non-Autonomous Jacobi Family (`ρ₂ = 0`)

This module formalizes the parametric `ρ₂ = 0` reduction family and ODE from Subsection 3.2.1 of
Mattia Scomparin's *"First integrals of nonlinear differential equations from nonlocal constants"*
(`arXiv:2305.00701v1`), all proved under standard Lean axioms:

1. **Parametric solution of the `ρ₂ = 0` reduction system**: defines `parametricTheta`,
   `parametricDenom`, `parametricVarphi`, and `parametricB`, proves horizontal and spatial partial
   derivatives, verifies `thetaFactor φ = c₁(x)`, and checks both equations of the `ρ₂ = 0` system.
2. **Parametric Jacobi ODE, nonlocal/local integrals, counterexamples, and sharp repairs**: defines
   `parametricJacobiResidual`, `IsParametricJacobiSolOn`, `parametricFirstIntegralVerbatim`,
   `parametricFirstIntegralLocal`, and `parametricNonlocalIntegral`, connects the ODE and nonlocal
   integral to `jacobiResidual` and `timeDepNonlocalIntegral`, proves the exact derivative and sharp
   conservation theorems, and exhibits smooth counterexamples illustrating the discrepancies in the
   verbatim proposition.

The affine-exponential subfamily (`c₁` constant, `c₂` affine, `c₃` exponential) and concrete
non-vacuity witnesses (including the non-constant `c₁` witness) are formalized in
`Papers.arxiv_2305_00701.AffineJacobiSubfamily` (`AffineJacobiSubfamily.lean`).

## Main declarations

* `parametricTheta`, `parametricDenom`, `parametricVarphi`, `parametricB`,
  `parametric_varphi_derivs_fst`, `parametric_system_klo`, `parametric_system_klo_log`,
  `parametric_varphi_partialSnd`.
* `parametricJacobiResidual`, `IsParametricJacobiSolOn`,
  `parametricJacobiResidual_eq_jacobiResidual`, `isParametricJacobiSolOn_iff_isJacobiSolOn`.
* `parametricFirstIntegralVerbatim`, `parametricFirstIntegralLocal`,
  `parametricNonlocalIntegral`, `parametricNonlocalIntegral_eq_timeDepNonlocalIntegral`,
  `parametricNonlocalIntegral_eq_timeDepNonlocalIntegral_of_ne_zero`,
  `parametricNonlocalIntegral_eq_local_of_const`, `hasDerivAt_parametricNonlocalIntegral`,
  `parametricNonlocalIntegral_eq_const`, `parametricFirstIntegralLocal_eq_const`.
* `parametricFirstIntegralVerbatim_counterexample_linear`,
  `parametricFirstIntegralLocal_counterexample_nonconst_c3`.

## Source correspondence

* `scomparin_nonlocal_jacobi.tex` (`arXiv:2305.00701v1`,
  Subsection 3.2.1, second Example, lines 542–580):
  * `\eqref{eq:klo}`–`\eqref{eq:bpo}` (lines 544–560): `parametricTheta`, `parametricDenom`,
    `parametricVarphi`, `parametricB`, `parametric_varphi_derivs_fst`, `parametric_system_klo`,
    `parametric_system_klo_log`, `parametric_varphi_partialSnd`.
  * Proposition (`\eqref{eq:loertyu}`–`\eqref{eq:LPq}`, lines 563–580): `parametricJacobiResidual`,
    `IsParametricJacobiSolOn`, `parametricFirstIntegralVerbatim`, `parametricFirstIntegralLocal`,
    `parametricNonlocalIntegral`, `hasDerivAt_parametricNonlocalIntegral`,
    `parametricNonlocalIntegral_eq_const`, `parametricFirstIntegralLocal_eq_const`,
    `parametricFirstIntegralVerbatim_counterexample_linear`,
    `parametricFirstIntegralLocal_counterexample_nonconst_c3`.

## Formalization notes

* In the Proposition (`\eqref{eq:loertyu}`–`\eqref{eq:LPq}`, lines 563–580 of
  `scomparin_nonlocal_jacobi.tex`, `arXiv:2305.00701v1`),
  `\eqref{eq:LPq}` omits the velocity factor `x'` multiplying `2 c₃'(x)`, uses `c₁(x(t)) t` in place
  of the path integral `∫_{t₀}^t c₁(x(τ)) dτ` (which coincides when `c₁` is constant), and does not
  state the compatibility relation `2 (c₃' c₁ - c₃ c₁') / c₁² + c₃' = 0` (which simplifies to
  `c₃' = 0` or `c₁ = -2` when `c₁` is constant). These phenomena are illustrated by
  `parametricFirstIntegralVerbatim_counterexample_linear`,
  `parametricFirstIntegralLocal_counterexample_nonconst_c3`, and (in `AffineJacobiSubfamily.lean`)
  `parametricNonlocalIntegral_nonconst_c1_witness`, while the sharp conservation theorems are given
  by `hasDerivAt_parametricNonlocalIntegral`, `parametricNonlocalIntegral_eq_const`, and
  `parametricFirstIntegralLocal_eq_const`.
-/

@[expose] public section

namespace Papers.arxiv_2305_00701

open Filter MeasureTheory Set
open scoped ContDiff Interval Topology

/-! ### 1. Parametric Family Solving the `ρ₂ = 0` Reduction System -/

section ParametricSystem

/-- Phase function `ϑ(t, x) = c₁(x) (t + c₂(x))` for the parametric `ρ₂ = 0` Jacobi family. -/
def parametricTheta (c₁ c₂ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  c₁ p.2 * (p.1 + c₂ p.2)

/-- Definitional unfolding of `parametricTheta`. -/
theorem parametricTheta_def (c₁ c₂ : ℝ → ℝ) (p : ℝ × ℝ) :
    parametricTheta c₁ c₂ p = c₁ p.2 * (p.1 + c₂ p.2) := rfl

/-- Denominator `D(t, x) = 2 ρ₁'(x) + exp((1 / 2) ϑ(t, x))` appearing in the parametric
`ρ₂ = 0` family. -/
noncomputable def parametricDenom (ρ₁ c₁ c₂ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  2 * deriv ρ₁ p.2 + Real.exp ((1 / 2) * parametricTheta c₁ c₂ p)

/-- Definitional unfolding of `parametricDenom`. -/
theorem parametricDenom_def (ρ₁ c₁ c₂ : ℝ → ℝ) (p : ℝ × ℝ) :
    parametricDenom ρ₁ c₁ c₂ p =
      2 * deriv ρ₁ p.2 + Real.exp ((1 / 2) * parametricTheta c₁ c₂ p) := rfl

/-- Parametric exponent `φ(t, x) = 2 log ((2 ρ₁'(x) + exp((1 / 2) ϑ(t, x))) / c₁(x))` solving
the first equation of the `ρ₂ = 0` reduction system. -/
noncomputable def parametricVarphi (ρ₁ c₁ c₂ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  2 * Real.log (parametricDenom ρ₁ c₁ c₂ p / c₁ p.2)

/-- Definitional unfolding of `parametricVarphi`. -/
theorem parametricVarphi_def (ρ₁ c₁ c₂ : ℝ → ℝ) (p : ℝ × ℝ) :
    parametricVarphi ρ₁ c₁ c₂ p =
      2 * Real.log (parametricDenom ρ₁ c₁ c₂ p / c₁ p.2) := rfl

/-- Parametric coefficient `B(t, x) = c₁(x) ρ₁(x) / (2 ρ₁'(x) + exp((1 / 2) ϑ(t, x)))` solving
the second equation of the `ρ₂ = 0` reduction system. -/
noncomputable def parametricB (ρ₁ c₁ c₂ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  c₁ p.2 * ρ₁ p.2 / parametricDenom ρ₁ c₁ c₂ p

/-- Definitional unfolding of `parametricB`. -/
theorem parametricB_def (ρ₁ c₁ c₂ : ℝ → ℝ) (p : ℝ × ℝ) :
    parametricB ρ₁ c₁ c₂ p = c₁ p.2 * ρ₁ p.2 / parametricDenom ρ₁ c₁ c₂ p := rfl

private lemma parametricDenom_ne_zero_of_pos {ρ₁ c₁ c₂ : ℝ → ℝ} {p : ℝ × ℝ}
    (hpos : 0 < parametricDenom ρ₁ c₁ c₂ p / c₁ p.2) :
    parametricDenom ρ₁ c₁ c₂ p ≠ 0 := by
  intro h0
  rw [h0, zero_div] at hpos
  exact lt_irrefl 0 hpos

private lemma parametric_c1_ne_zero_of_pos {ρ₁ c₁ c₂ : ℝ → ℝ} {p : ℝ × ℝ}
    (hpos : 0 < parametricDenom ρ₁ c₁ c₂ p / c₁ p.2) :
    c₁ p.2 ≠ 0 := by
  intro h0
  rw [h0, div_zero] at hpos
  exact lt_irrefl 0 hpos

private lemma hasDerivAt_parametricDenom_fst (ρ₁ c₁ c₂ : ℝ → ℝ) (p : ℝ × ℝ) :
    HasDerivAt (fun t : ℝ ↦ parametricDenom ρ₁ c₁ c₂ (t, p.2))
      ((1 / 2) * c₁ p.2 * Real.exp ((1 / 2) * parametricTheta c₁ c₂ p)) p.1 := by
  have hfun : (fun t : ℝ ↦ parametricDenom ρ₁ c₁ c₂ (t, p.2)) =
      fun t : ℝ ↦ 2 * deriv ρ₁ p.2 + Real.exp ((1 / 2) * (c₁ p.2 * (t + c₂ p.2))) := by
    ext t
    rw [parametricDenom_def, parametricTheta_def]
  rw [hfun, parametricTheta_def]
  have harg : HasDerivAt (fun t : ℝ ↦ (1 / 2) * (c₁ p.2 * (t + c₂ p.2)))
      ((1 / 2) * c₁ p.2) p.1 := by
    convert (((hasDerivAt_id' p.1).add_const (c₂ p.2)).const_mul (c₁ p.2)).const_mul (1 / 2) using 1
    ring
  convert (harg.exp).const_add (2 * deriv ρ₁ p.2) using 1
  ring

/-- **Pointwise horizontal derivatives and exponential identities for `parametricVarphi`**:
wherever `parametricDenom ρ₁ c₁ c₂ p / c₁ p.2 > 0`, fixing `x = p.2` makes the horizontal slice
smooth near `p.1`, yielding exact closed formulas for `exp(φ / 2)`, `∂_t φ`, `∂_t ∂_t φ`, and
`thetaFactor φ = c₁(x)`. -/
theorem parametric_varphi_derivs_fst {ρ₁ c₁ c₂ : ℝ → ℝ} {p : ℝ × ℝ}
    (hpos : 0 < parametricDenom ρ₁ c₁ c₂ p / c₁ p.2) :
    Real.exp (parametricVarphi ρ₁ c₁ c₂ p / 2) = parametricDenom ρ₁ c₁ c₂ p / c₁ p.2 ∧
      partialFst (parametricVarphi ρ₁ c₁ c₂) p =
        c₁ p.2 * Real.exp ((1 / 2) * parametricTheta c₁ c₂ p) / parametricDenom ρ₁ c₁ c₂ p ∧
      partialFst (partialFst (parametricVarphi ρ₁ c₁ c₂)) p =
        c₁ p.2 ^ 2 * deriv ρ₁ p.2 * Real.exp ((1 / 2) * parametricTheta c₁ c₂ p) /
          parametricDenom ρ₁ c₁ c₂ p ^ 2 ∧
      thetaFactor (parametricVarphi ρ₁ c₁ c₂) p = c₁ p.2 := by
  have hD_ne : parametricDenom ρ₁ c₁ c₂ p ≠ 0 := parametricDenom_ne_zero_of_pos hpos
  have hc1_ne : c₁ p.2 ≠ 0 := parametric_c1_ne_zero_of_pos hpos
  have hexp_half :
      Real.exp (parametricVarphi ρ₁ c₁ c₂ p / 2) = parametricDenom ρ₁ c₁ c₂ p / c₁ p.2 := by
    rw [parametricVarphi_def,
      show 2 * Real.log (parametricDenom ρ₁ c₁ c₂ p / c₁ p.2) / 2 =
        Real.log (parametricDenom ρ₁ c₁ c₂ p / c₁ p.2) by ring,
      Real.exp_log hpos]
  have hpf_at : ∀ t : ℝ, parametricDenom ρ₁ c₁ c₂ (t, p.2) ≠ 0 →
      partialFst (parametricVarphi ρ₁ c₁ c₂) (t, p.2) =
        c₁ p.2 * Real.exp ((1 / 2) * parametricTheta c₁ c₂ (t, p.2)) /
          parametricDenom ρ₁ c₁ c₂ (t, p.2) := by
    intro t htD
    have hq_ne : parametricDenom ρ₁ c₁ c₂ (t, p.2) / c₁ p.2 ≠ 0 := div_ne_zero htD hc1_ne
    have hD_d := hasDerivAt_parametricDenom_fst ρ₁ c₁ c₂ (t, p.2)
    have hdiv_d : HasDerivAt (fun s : ℝ ↦ parametricDenom ρ₁ c₁ c₂ (s, p.2) / c₁ p.2)
        ((1 / 2) * c₁ p.2 * Real.exp ((1 / 2) * parametricTheta c₁ c₂ (t, p.2)) / c₁ p.2) t :=
      hD_d.div_const (c₁ p.2)
    have hφ_d : HasDerivAt (fun s : ℝ ↦ parametricVarphi ρ₁ c₁ c₂ (s, p.2))
        (2 * (((1 / 2) * c₁ p.2 * Real.exp ((1 / 2) * parametricTheta c₁ c₂ (t, p.2)) / c₁ p.2) /
          (parametricDenom ρ₁ c₁ c₂ (t, p.2) / c₁ p.2))) t := by
      have hfun : (fun s : ℝ ↦ parametricVarphi ρ₁ c₁ c₂ (s, p.2)) =
          fun s : ℝ ↦ 2 * Real.log (parametricDenom ρ₁ c₁ c₂ (s, p.2) / c₁ p.2) := by
        ext s; exact parametricVarphi_def ρ₁ c₁ c₂ (s, p.2)
      rw [hfun]
      exact (hdiv_d.log hq_ne).const_mul 2
    rw [partialFst_def, hφ_d.deriv]
    field_simp [htD, hc1_ne]
  have hpf : partialFst (parametricVarphi ρ₁ c₁ c₂) p =
      c₁ p.2 * Real.exp ((1 / 2) * parametricTheta c₁ c₂ p) / parametricDenom ρ₁ c₁ c₂ p :=
    hpf_at p.1 hD_ne
  have hpf2 : partialFst (partialFst (parametricVarphi ρ₁ c₁ c₂)) p =
      c₁ p.2 ^ 2 * deriv ρ₁ p.2 * Real.exp ((1 / 2) * parametricTheta c₁ c₂ p) /
        parametricDenom ρ₁ c₁ c₂ p ^ 2 := by
    have hD_cont : ContinuousAt (fun t : ℝ ↦ parametricDenom ρ₁ c₁ c₂ (t, p.2)) p.1 :=
      (hasDerivAt_parametricDenom_fst ρ₁ c₁ c₂ p).continuousAt
    have hD_ev : ∀ᶠ t in 𝓝 p.1, parametricDenom ρ₁ c₁ c₂ (t, p.2) ≠ 0 :=
      hD_cont.eventually_ne hD_ne
    have hpf_ev : (fun t : ℝ ↦ partialFst (parametricVarphi ρ₁ c₁ c₂) (t, p.2)) =ᶠ[𝓝 p.1]
        fun t : ℝ ↦ c₁ p.2 * Real.exp ((1 / 2) * parametricTheta c₁ c₂ (t, p.2)) /
          parametricDenom ρ₁ c₁ c₂ (t, p.2) := by
      filter_upwards [hD_ev] with t ht
      exact hpf_at t ht
    have hE_d : HasDerivAt (fun t : ℝ ↦ Real.exp ((1 / 2) * parametricTheta c₁ c₂ (t, p.2)))
        ((1 / 2) * c₁ p.2 * Real.exp ((1 / 2) * parametricTheta c₁ c₂ p)) p.1 := by
      have hfun : (fun t : ℝ ↦ Real.exp ((1 / 2) * parametricTheta c₁ c₂ (t, p.2))) =
          fun t : ℝ ↦ Real.exp ((1 / 2) * (c₁ p.2 * (t + c₂ p.2))) := by
        ext t; rw [parametricTheta_def]
      rw [hfun, parametricTheta_def]
      have harg : HasDerivAt (fun t : ℝ ↦ (1 / 2) * (c₁ p.2 * (t + c₂ p.2)))
          ((1 / 2) * c₁ p.2) p.1 := by
        convert (((hasDerivAt_id' p.1).add_const (c₂ p.2)).const_mul (c₁ p.2)).const_mul
          (1 / 2) using 1
        ring
      convert harg.exp using 1
      ring
    have hnum_d : HasDerivAt
        (fun t : ℝ ↦ c₁ p.2 * Real.exp ((1 / 2) * parametricTheta c₁ c₂ (t, p.2)))
        ((1 / 2) * c₁ p.2 ^ 2 * Real.exp ((1 / 2) * parametricTheta c₁ c₂ p)) p.1 := by
      convert hE_d.const_mul (c₁ p.2) using 1
      ring
    have hdiv_d := hnum_d.fun_div (hasDerivAt_parametricDenom_fst ρ₁ c₁ c₂ p) hD_ne
    rw [partialFst_def, hpf_ev.deriv_eq, hdiv_d.deriv]
    have hD_eq : parametricDenom ρ₁ c₁ c₂ p =
        2 * deriv ρ₁ p.2 + Real.exp ((1 / 2) * parametricTheta c₁ c₂ p) :=
      parametricDenom_def ρ₁ c₁ c₂ p
    set E := Real.exp ((1 / 2) * parametricTheta c₁ c₂ p)
    set D := parametricDenom ρ₁ c₁ c₂ p
    have hnum_eq :
        (1 / 2) * c₁ p.2 ^ 2 * E * D - c₁ p.2 * E * ((1 / 2) * c₁ p.2 * E) =
          c₁ p.2 ^ 2 * deriv ρ₁ p.2 * E := by
      rw [hD_eq]
      ring
    rw [hnum_eq]
  have hth : thetaFactor (parametricVarphi ρ₁ c₁ c₂) p = c₁ p.2 := by
    set E := Real.exp ((1 / 2) * parametricTheta c₁ c₂ p)
    set D := parametricDenom ρ₁ c₁ c₂ p
    have hE_ne : E ≠ 0 := Real.exp_ne_zero _
    have hD_eq : D = 2 * deriv ρ₁ p.2 + E := parametricDenom_def ρ₁ c₁ c₂ p
    rw [thetaFactor_def, hpf, hpf2]
    have hphi_ne : c₁ p.2 * E / D ≠ 0 := div_ne_zero (mul_ne_zero hc1_ne hE_ne) hD_ne
    have hnum :
        2 * (c₁ p.2 ^ 2 * deriv ρ₁ p.2 * E / D ^ 2) + (c₁ p.2 * E / D) ^ 2 =
          c₁ p.2 * (c₁ p.2 * E / D) := by
      field_simp [hD_ne]
      rw [hD_eq]
    rw [hnum, mul_div_cancel_right₀ _ hphi_ne]
  exact ⟨hexp_half, hpf, hpf2, hth⟩

/-- **Verification of the `ρ₂ = 0` reduction system**: wherever
`parametricDenom ρ₁ c₁ c₂ p / c₁ p.2 > 0`, `(parametricVarphi ρ₁ c₁ c₂, parametricB ρ₁ c₁ c₂)`
satisfies both differential-algebraic equations of the `ρ₂ = 0` reduction system together with
`∂_t φ ≠ 0` and `thetaFactor φ = c₁(x)`. -/
theorem parametric_system_klo {ρ₁ c₁ c₂ : ℝ → ℝ} {p : ℝ × ℝ}
    (hpos : 0 < parametricDenom ρ₁ c₁ c₂ p / c₁ p.2) :
    let φ := parametricVarphi ρ₁ c₁ c₂
    let B := parametricB ρ₁ c₁ c₂
    deriv ρ₁ p.2 = (partialFst (partialFst φ) p / partialFst φ p) * Real.exp (φ p / 2) ∧
      B p * Real.exp (φ p) = ρ₁ p.2 * Real.exp (φ p / 2) ∧
      partialFst φ p ≠ 0 ∧
      thetaFactor φ p = c₁ p.2 := by
  intro φ B
  have hD_ne : parametricDenom ρ₁ c₁ c₂ p ≠ 0 := parametricDenom_ne_zero_of_pos hpos
  have hc1_ne : c₁ p.2 ≠ 0 := parametric_c1_ne_zero_of_pos hpos
  have hd := parametric_varphi_derivs_fst hpos
  have hE_ne : Real.exp ((1 / 2) * parametricTheta c₁ c₂ p) ≠ 0 := Real.exp_ne_zero _
  have hphi_ne : partialFst φ p ≠ 0 := by
    rw [hd.2.1]
    exact div_ne_zero (mul_ne_zero hc1_ne hE_ne) hD_ne
  refine ⟨?_, ?_, hphi_ne, hd.2.2.2⟩
  · rw [hd.2.2.1, hd.2.1, hd.1]
    field_simp [hD_ne, hc1_ne, hE_ne]
  · have hexp_full : Real.exp (φ p) = (parametricDenom ρ₁ c₁ c₂ p / c₁ p.2) ^ 2 := by
      rw [show φ p = φ p / 2 + φ p / 2 by ring, Real.exp_add, hd.1, sq]
    dsimp only [B]
    rw [parametricB_def, hexp_full, hd.1]
    field_simp [hD_ne, hc1_ne]

/-- **Logarithmic-derivative form of the parametric compatibility system**: under the positivity
condition `0 < parametricDenom ρ₁ c₁ c₂ p / c₁ p.2`, the time derivative `∂_t φ(p)` of
`φ := parametricVarphi ρ₁ c₁ c₂` is strictly positive and satisfies
`(∂_t (log ∘ ∂_t φ))(p) * exp(φ(p) / 2) = ρ₁'(p.2)`. -/
theorem parametric_system_klo_log {ρ₁ c₁ c₂ : ℝ → ℝ} {p : ℝ × ℝ}
    (hpos : 0 < parametricDenom ρ₁ c₁ c₂ p / c₁ p.2) :
    let φ := parametricVarphi ρ₁ c₁ c₂
    0 < partialFst φ p ∧
      partialFst (fun q ↦ Real.log (partialFst φ q)) p * Real.exp (φ p / 2) = deriv ρ₁ p.2 := by
  intro φ
  have hd := parametric_varphi_derivs_fst hpos
  have hpos_pf : 0 < partialFst φ p := by
    rw [hd.2.1, div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv]
    exact mul_pos (by simpa [inv_div] using inv_pos.mpr hpos) (Real.exp_pos _)
  have hE_d : HasDerivAt (fun t ↦ Real.exp ((1 / 2) * parametricTheta c₁ c₂ (t, p.2)))
      ((1 / 2) * c₁ p.2 * Real.exp ((1 / 2) * parametricTheta c₁ c₂ p)) p.1 := by
    have hfun : (fun t ↦ Real.exp ((1 / 2) * parametricTheta c₁ c₂ (t, p.2))) =
        fun t ↦ Real.exp ((1 / 2) * (c₁ p.2 * (t + c₂ p.2))) := by
      ext t; rw [parametricTheta_def]
    rw [hfun, parametricTheta_def]
    have harg : HasDerivAt (fun t ↦ (1 / 2) * (c₁ p.2 * (t + c₂ p.2)))
        ((1 / 2) * c₁ p.2) p.1 := by
      convert (((hasDerivAt_id' p.1).add_const (c₂ p.2)).const_mul (c₁ p.2)).const_mul
        (1 / 2) using 1
      ring
    convert harg.exp using 1
    ring
  have hq_cont : ContinuousAt (fun t ↦ parametricDenom ρ₁ c₁ c₂ (t, p.2) / c₁ p.2) p.1 :=
    (hasDerivAt_parametricDenom_fst ρ₁ c₁ c₂ p).continuousAt.div_const _
  have hpf_d : HasDerivAt (fun t ↦ partialFst φ (t, p.2)) (partialFst (partialFst φ) p) p.1 := by
    refine (((hE_d.const_mul (c₁ p.2)).fun_div (hasDerivAt_parametricDenom_fst ρ₁ c₁ c₂ p)
      (parametricDenom_ne_zero_of_pos hpos)).congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [hq_cont.eventually (isOpen_Ioi.mem_nhds hpos)] with t ht
      exact (parametric_varphi_derivs_fst (p := (t, p.2)) ht).2.1
    · rw [hd.2.2.1, parametricDenom_def]; ring
  exact ⟨hpos_pf, by
    rw [partialFst_def, (hpf_d.log (ne_of_gt hpos_pf)).deriv, ← (parametric_system_klo hpos).1]⟩

/-- **Spatial partial derivative of `parametricVarphi`**: for `C¹` `c₁, c₂` and `C²` `ρ₁` on an
open set `Jx` containing `p.2` with `parametricDenom ρ₁ c₁ c₂ p / c₁ p.2 > 0`, `∂_x φ(p)` equals
the rational-exponential expression appearing in the parametric Jacobi ODE. -/
theorem parametric_varphi_partialSnd {Jx : Set ℝ} (hJx : IsOpen Jx) {ρ₁ c₁ c₂ : ℝ → ℝ}
    (hc₁ : ContDiffOn ℝ 1 c₁ Jx) (hc₂ : ContDiffOn ℝ 1 c₂ Jx) (hρ₁ : ContDiffOn ℝ 2 ρ₁ Jx)
    {p : ℝ × ℝ} (hp : p.2 ∈ Jx) (hpos : 0 < parametricDenom ρ₁ c₁ c₂ p / c₁ p.2) :
    partialSnd (parametricVarphi ρ₁ c₁ c₂) p =
      (4 * c₁ p.2 * deriv (deriv ρ₁) p.2 - 4 * deriv ρ₁ p.2 * deriv c₁ p.2 +
          Real.exp ((1 / 2) * parametricTheta c₁ c₂ p) *
            (deriv c₁ p.2 * (parametricTheta c₁ c₂ p - 2) + c₁ p.2 ^ 2 * deriv c₂ p.2)) /
        (c₁ p.2 * parametricDenom ρ₁ c₁ c₂ p) := by
  rcases p with ⟨t, y⟩
  have hD_ne : parametricDenom ρ₁ c₁ c₂ (t, y) ≠ 0 := parametricDenom_ne_zero_of_pos hpos
  have hc1_ne : c₁ y ≠ 0 := parametric_c1_ne_zero_of_pos hpos
  have hq_ne : parametricDenom ρ₁ c₁ c₂ (t, y) / c₁ y ≠ 0 := ne_of_gt hpos
  have hc1_d : HasDerivAt c₁ (deriv c₁ y) y :=
    ((hc₁.contDiffAt (hJx.mem_nhds hp)).differentiableAt one_ne_zero).hasDerivAt
  have hc2_d : HasDerivAt c₂ (deriv c₂ y) y :=
    ((hc₂.contDiffAt (hJx.mem_nhds hp)).differentiableAt one_ne_zero).hasDerivAt
  have hρ1_at : ContDiffAt ℝ 2 ρ₁ y := hρ₁.contDiffAt (hJx.mem_nhds hp)
  have hρ1'_d : HasDerivAt (deriv ρ₁) (deriv (deriv ρ₁) y) y :=
    ((hρ1_at.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero).hasDerivAt
  have hθ_d : HasDerivAt (fun z : ℝ ↦ parametricTheta c₁ c₂ (t, z))
      (deriv c₁ y * (t + c₂ y) + c₁ y * deriv c₂ y) y := by
    have hfun : (fun z : ℝ ↦ parametricTheta c₁ c₂ (t, z)) =
        fun z : ℝ ↦ c₁ z * (t + c₂ z) := by
      ext z; exact parametricTheta_def c₁ c₂ (t, z)
    rw [hfun]
    exact hc1_d.fun_mul (hc2_d.const_add t)
  have hE_d : HasDerivAt (fun z : ℝ ↦ Real.exp ((1 / 2) * parametricTheta c₁ c₂ (t, z)))
      (Real.exp ((1 / 2) * parametricTheta c₁ c₂ (t, y)) *
        ((1 / 2) * (deriv c₁ y * (t + c₂ y) + c₁ y * deriv c₂ y))) y :=
    (hθ_d.const_mul (1 / 2)).exp
  have hD_d : HasDerivAt (fun z : ℝ ↦ parametricDenom ρ₁ c₁ c₂ (t, z))
      (2 * deriv (deriv ρ₁) y + Real.exp ((1 / 2) * parametricTheta c₁ c₂ (t, y)) *
        ((1 / 2) * (deriv c₁ y * (t + c₂ y) + c₁ y * deriv c₂ y))) y := by
    have hfun : (fun z : ℝ ↦ parametricDenom ρ₁ c₁ c₂ (t, z)) =
        fun z : ℝ ↦ 2 * deriv ρ₁ z + Real.exp ((1 / 2) * parametricTheta c₁ c₂ (t, z)) := by
      ext z; exact parametricDenom_def ρ₁ c₁ c₂ (t, z)
    rw [hfun]
    exact (hρ1'_d.const_mul 2).fun_add hE_d
  have hdiv_d := hD_d.fun_div hc1_d hc1_ne
  have hφ_d := (hdiv_d.log hq_ne).const_mul 2
  have hfun : (fun z : ℝ ↦ parametricVarphi ρ₁ c₁ c₂ (t, z)) =
      fun z : ℝ ↦ 2 * Real.log (parametricDenom ρ₁ c₁ c₂ (t, z) / c₁ z) := by
    ext z; exact parametricVarphi_def ρ₁ c₁ c₂ (t, z)
  rw [partialSnd_def, hfun, hφ_d.deriv]
  set E := Real.exp ((1 / 2) * parametricTheta c₁ c₂ (t, y))
  have hD_eq : parametricDenom ρ₁ c₁ c₂ (t, y) = 2 * deriv ρ₁ y + E :=
    parametricDenom_def ρ₁ c₁ c₂ (t, y)
  have hθ_eq : parametricTheta c₁ c₂ (t, y) = c₁ y * (t + c₂ y) :=
    parametricTheta_def c₁ c₂ (t, y)
  field_simp [hD_ne, hc1_ne]
  rw [hD_eq, hθ_eq]
  ring

end ParametricSystem

/-! ### 2. Parametric Jacobi ODE, Integral Functionals, Counterexamples, and Sharp Repairs -/

section ParametricODE

/-- Pointwise residual of the parametric `ρ₂ = 0` Jacobi-type ODE parametrized by three functions
`c₁, c₂, c₃ : ℝ → ℝ`. -/
noncomputable def parametricJacobiResidual (c₁ c₂ c₃ : ℝ → ℝ) (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv (deriv x) t +
    (4 * c₁ (x t) * deriv (deriv c₃) (x t) - 4 * deriv c₃ (x t) * deriv c₁ (x t) +
        Real.exp ((1 / 2) * parametricTheta c₁ c₂ (t, x t)) *
          (deriv c₁ (x t) * (parametricTheta c₁ c₂ (t, x t) - 2) +
            c₁ (x t) ^ 2 * deriv c₂ (x t))) /
      (2 * c₁ (x t) * parametricDenom c₃ c₁ c₂ (t, x t)) * deriv x t ^ 2 +
    c₁ (x t) * Real.exp ((1 / 2) * parametricTheta c₁ c₂ (t, x t)) /
      parametricDenom c₃ c₁ c₂ (t, x t) * deriv x t +
    c₁ (x t) * c₃ (x t) / parametricDenom c₃ c₁ c₂ (t, x t)

/-- Definitional unfolding of `parametricJacobiResidual`. -/
theorem parametricJacobiResidual_def (c₁ c₂ c₃ : ℝ → ℝ) (x : ℝ → ℝ) (t : ℝ) :
    parametricJacobiResidual c₁ c₂ c₃ x t =
      deriv (deriv x) t +
        (4 * c₁ (x t) * deriv (deriv c₃) (x t) - 4 * deriv c₃ (x t) * deriv c₁ (x t) +
            Real.exp ((1 / 2) * parametricTheta c₁ c₂ (t, x t)) *
              (deriv c₁ (x t) * (parametricTheta c₁ c₂ (t, x t) - 2) +
                c₁ (x t) ^ 2 * deriv c₂ (x t))) /
          (2 * c₁ (x t) * parametricDenom c₃ c₁ c₂ (t, x t)) * deriv x t ^ 2 +
        c₁ (x t) * Real.exp ((1 / 2) * parametricTheta c₁ c₂ (t, x t)) /
          parametricDenom c₃ c₁ c₂ (t, x t) * deriv x t +
        c₁ (x t) * c₃ (x t) / parametricDenom c₃ c₁ c₂ (t, x t) := rfl

/-- Predicate stating that `x : ℝ → ℝ` is a `C²` solution of the parametric `ρ₂ = 0` Jacobi-type
ODE on `J : Set ℝ`. -/
def IsParametricJacobiSolOn (c₁ c₂ c₃ : ℝ → ℝ) (x : ℝ → ℝ) (J : Set ℝ) : Prop :=
  ContDiffOn ℝ 2 x J ∧ ∀ t ∈ J, parametricJacobiResidual c₁ c₂ c₃ x t = 0

/-- Characterizes `IsParametricJacobiSolOn` in terms of `C²` regularity and pointwise vanishing of
`parametricJacobiResidual`. -/
@[simp, grind =]
theorem isParametricJacobiSolOn_iff (c₁ c₂ c₃ : ℝ → ℝ) (x : ℝ → ℝ) (J : Set ℝ) :
    IsParametricJacobiSolOn c₁ c₂ c₃ x J ↔
      ContDiffOn ℝ 2 x J ∧ ∀ t ∈ J, parametricJacobiResidual c₁ c₂ c₃ x t = 0 :=
  Iff.rfl

/-- Exact equality between `parametricJacobiResidual c₁ c₂ c₃ x t` and
`jacobiResidual (parametricVarphi c₃ c₁ c₂) (parametricB c₃ c₁ c₂) x t` wherever `c₁, c₂` are `C¹`,
`c₃` is `C²`, and `parametricDenom c₃ c₁ c₂ (t, x t) / c₁ (x t) > 0`. -/
theorem parametricJacobiResidual_eq_jacobiResidual {Jx : Set ℝ} (hJx : IsOpen Jx)
    {c₁ c₂ c₃ : ℝ → ℝ} (hc₁ : ContDiffOn ℝ 1 c₁ Jx) (hc₂ : ContDiffOn ℝ 1 c₂ Jx)
    (hc₃ : ContDiffOn ℝ 2 c₃ Jx) {x : ℝ → ℝ} {t : ℝ} (hx_mem : x t ∈ Jx)
    (hpos : 0 < parametricDenom c₃ c₁ c₂ (t, x t) / c₁ (x t)) :
    parametricJacobiResidual c₁ c₂ c₃ x t =
      jacobiResidual (parametricVarphi c₃ c₁ c₂) (parametricB c₃ c₁ c₂) x t := by
  have hfst := parametric_varphi_derivs_fst hpos
  have hsnd := parametric_varphi_partialSnd hJx hc₁ hc₂ hc₃ (p := (t, x t)) hx_mem hpos
  rw [parametricJacobiResidual_def, jacobiResidual_def, hfst.2.1, hsnd, parametricB_def]
  ring

/-- Equivalence between `IsParametricJacobiSolOn c₁ c₂ c₃ x J` and
`IsJacobiSolOn (parametricVarphi c₃ c₁ c₂) (parametricB c₃ c₁ c₂) x J`. -/
theorem isParametricJacobiSolOn_iff_isJacobiSolOn {Jx J : Set ℝ} (hJx : IsOpen Jx)
    {c₁ c₂ c₃ : ℝ → ℝ} (hc₁ : ContDiffOn ℝ 1 c₁ Jx) (hc₂ : ContDiffOn ℝ 1 c₂ Jx)
    (hc₃ : ContDiffOn ℝ 2 c₃ Jx) {x : ℝ → ℝ} (hx_map : ∀ s ∈ J, x s ∈ Jx)
    (hpos : ∀ s ∈ J, 0 < parametricDenom c₃ c₁ c₂ (s, x s) / c₁ (x s)) :
    IsParametricJacobiSolOn c₁ c₂ c₃ x J ↔
      IsJacobiSolOn (parametricVarphi c₃ c₁ c₂) (parametricB c₃ c₁ c₂) x J := by
  rw [isParametricJacobiSolOn_iff, isJacobiSolOn_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun t ht ↦ ?_
  rw [parametricJacobiResidual_eq_jacobiResidual hJx hc₁ hc₂ hc₃ (hx_map t ht) (hpos t ht)]

/-- Verbatim formula `exp((1 / 2) c₁(x) t) (2 (c₃'(x) + c₃(x)) + x' exp((1 / 2) ϑ)) c₁(x)⁻¹`
printed in the source proposition (omitting the `x'` factor on `2 c₃'` and the integral in the
exponent). -/
noncomputable def parametricFirstIntegralVerbatim (c₁ c₂ c₃ : ℝ → ℝ) (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp ((1 / 2) * c₁ (x t) * t) *
    (2 * (deriv c₃ (x t) + c₃ (x t)) +
      deriv x t * Real.exp ((1 / 2) * parametricTheta c₁ c₂ (t, x t))) *
    (c₁ (x t))⁻¹

/-- Definitional unfolding of `parametricFirstIntegralVerbatim`. -/
theorem parametricFirstIntegralVerbatim_def (c₁ c₂ c₃ : ℝ → ℝ) (x : ℝ → ℝ) (t : ℝ) :
    parametricFirstIntegralVerbatim c₁ c₂ c₃ x t =
      Real.exp ((1 / 2) * c₁ (x t) * t) *
        (2 * (deriv c₃ (x t) + c₃ (x t)) +
          deriv x t * Real.exp ((1 / 2) * parametricTheta c₁ c₂ (t, x t))) *
        (c₁ (x t))⁻¹ := rfl

/-- Local velocity-restored integral functional
`exp((1 / 2) c₁(x) t) (2 c₃'(x) x' + 2 c₃(x) + x' exp((1 / 2) ϑ)) c₁(x)⁻¹`, restoring the factor
`x'` on `2 c₃'(x)`. -/
noncomputable def parametricFirstIntegralLocal (c₁ c₂ c₃ : ℝ → ℝ) (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp ((1 / 2) * c₁ (x t) * t) *
    (2 * deriv c₃ (x t) * deriv x t + 2 * c₃ (x t) +
      deriv x t * Real.exp ((1 / 2) * parametricTheta c₁ c₂ (t, x t))) *
    (c₁ (x t))⁻¹

/-- Definitional unfolding of `parametricFirstIntegralLocal`. -/
theorem parametricFirstIntegralLocal_def (c₁ c₂ c₃ : ℝ → ℝ) (x : ℝ → ℝ) (t : ℝ) :
    parametricFirstIntegralLocal c₁ c₂ c₃ x t =
      Real.exp ((1 / 2) * c₁ (x t) * t) *
        (2 * deriv c₃ (x t) * deriv x t + 2 * c₃ (x t) +
          deriv x t * Real.exp ((1 / 2) * parametricTheta c₁ c₂ (t, x t))) *
        (c₁ (x t))⁻¹ := rfl

/-- Sharp nonlocal integral functional
`exp((1 / 2) ∫_{t₀}^t c₁(x(τ)) dτ) (2 c₃'(x) x' + 2 c₃(x) + x' exp((1 / 2) ϑ)) c₁(x)⁻¹`, restoring
both the velocity factor `x'` on `2 c₃'(x)` and the path integral exponent. -/
noncomputable def parametricNonlocalIntegral (c₁ c₂ c₃ : ℝ → ℝ) (x : ℝ → ℝ)
    (t₀ t : ℝ) : ℝ :=
  Real.exp ((1 / 2) * ∫ τ in t₀..t, c₁ (x τ)) *
    (2 * deriv c₃ (x t) * deriv x t + 2 * c₃ (x t) +
      deriv x t * Real.exp ((1 / 2) * parametricTheta c₁ c₂ (t, x t))) *
    (c₁ (x t))⁻¹

/-- Definitional unfolding of `parametricNonlocalIntegral`. -/
theorem parametricNonlocalIntegral_def (c₁ c₂ c₃ : ℝ → ℝ) (x : ℝ → ℝ) (t₀ t : ℝ) :
    parametricNonlocalIntegral c₁ c₂ c₃ x t₀ t =
      Real.exp ((1 / 2) * ∫ τ in t₀..t, c₁ (x τ)) *
        (2 * deriv c₃ (x t) * deriv x t + 2 * c₃ (x t) +
          deriv x t * Real.exp ((1 / 2) * parametricTheta c₁ c₂ (t, x t))) *
        (c₁ (x t))⁻¹ := rfl

/-- Direct identification of `parametricNonlocalIntegral` with `timeDepNonlocalIntegralRho2Zero`
for `φ = parametricVarphi c₃ c₁ c₂` and `ρ₁ = c₃` wherever
`parametricDenom c₃ c₁ c₂ (s, x s) / c₁ (x s) > 0` on convex `J`. -/
theorem parametricNonlocalIntegral_eq_timeDepNonlocalIntegral {J : Set ℝ} (hJc : Convex ℝ J)
    {c₁ c₂ c₃ x : ℝ → ℝ} (hpos : ∀ s ∈ J, 0 < parametricDenom c₃ c₁ c₂ (s, x s) / c₁ (x s))
    {t₀ t : ℝ} (ht₀ : t₀ ∈ J) (ht : t ∈ J) :
    parametricNonlocalIntegral c₁ c₂ c₃ x t₀ t =
      timeDepNonlocalIntegralRho2Zero (parametricVarphi c₃ c₁ c₂) c₃ x t₀ t := by
  have hint :
      (∫ τ in t₀..t, thetaFactor (parametricVarphi c₃ c₁ c₂) (τ, x τ)) =
        ∫ τ in t₀..t, c₁ (x τ) :=
    intervalIntegral.integral_congr fun τ hτ ↦
      (parametric_varphi_derivs_fst (hpos τ (hJc.ordConnected.uIcc_subset ht₀ ht hτ))).2.2.2
  have hdt := parametric_varphi_derivs_fst (hpos t ht)
  rw [parametricNonlocalIntegral_def, timeDepNonlocalIntegralRho2Zero_def, hint, hdt.1, hdt.2.2.2,
    parametricDenom_def]
  ring

/-- Companion identification of `parametricNonlocalIntegral` with `timeDepNonlocalIntegral` at
`ρ₂ = 0`. -/
theorem parametricNonlocalIntegral_eq_timeDepNonlocalIntegral_of_ne_zero {J : Set ℝ}
    (hJc : Convex ℝ J) {c₁ c₂ c₃ x : ℝ → ℝ}
    (hpos : ∀ s ∈ J, 0 < parametricDenom c₃ c₁ c₂ (s, x s) / c₁ (x s))
    {t₀ t : ℝ} (ht₀ : t₀ ∈ J) (ht : t ∈ J) :
    parametricNonlocalIntegral c₁ c₂ c₃ x t₀ t =
      timeDepNonlocalIntegral (parametricVarphi c₃ c₁ c₂) c₃ (fun _ ↦ 0) x t₀ t := by
  rw [parametricNonlocalIntegral_eq_timeDepNonlocalIntegral hJc hpos ht₀ ht,
    timeDepNonlocalIntegralRho2Zero_eq_of_ne_zero]

/-- When `c₁` is constant (`c₁ = fun _ ↦ c₁₀`), `parametricNonlocalIntegral` equals
`exp(-(1 / 2) c₁₀ t₀)` times `parametricFirstIntegralLocal`. -/
theorem parametricNonlocalIntegral_eq_local_of_const (c₁₀ : ℝ) (c₂ c₃ x : ℝ → ℝ) (t₀ t : ℝ) :
    parametricNonlocalIntegral (fun _ ↦ c₁₀) c₂ c₃ x t₀ t =
      Real.exp (-(1 / 2) * c₁₀ * t₀) *
        parametricFirstIntegralLocal (fun _ ↦ c₁₀) c₂ c₃ x t := by
  rw [parametricNonlocalIntegral_def, parametricFirstIntegralLocal_def,
    intervalIntegral.integral_const, smul_eq_mul]
  have hexp :
      Real.exp ((1 / 2) * ((t - t₀) * c₁₀)) =
        Real.exp (-(1 / 2) * c₁₀ * t₀) * Real.exp ((1 / 2) * c₁₀ * t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp]
  ring

/-- **Exact pointwise derivative identity for `parametricNonlocalIntegral`**: along any `C²` curve
`x` on open convex `J` mapping into open `Jx` where `c₁, c₂` are `C¹`, `c₃` is `C²`, `c₁ ≠ 0`, and
`parametricDenom c₃ c₁ c₂ (s, x s) ≠ 0`, the derivative separates cleanly into the parametric
Jacobi residual plus the compatibility residual
`(2 (c₃' c₁ - c₃ c₁') / c₁² + c₃') x'`. -/
theorem hasDerivAt_parametricNonlocalIntegral {Jx J : Set ℝ} (hJx : IsOpen Jx)
    {c₁ c₂ c₃ : ℝ → ℝ} (hc₁ : ContDiffOn ℝ 1 c₁ Jx) (hc₂ : ContDiffOn ℝ 1 c₂ Jx)
    (hc₃ : ContDiffOn ℝ 2 c₃ Jx) (hc₁_ne : ∀ y ∈ Jx, c₁ y ≠ 0)
    {x : ℝ → ℝ} (hD_ne : ∀ s ∈ J, parametricDenom c₃ c₁ c₂ (s, x s) ≠ 0)
    (hJ : IsOpen J) (hJc : Convex ℝ J) (hx : ContDiffOn ℝ 2 x J)
    (hx_map : ∀ s ∈ J, x s ∈ Jx) {t₀ t : ℝ} (ht₀ : t₀ ∈ J) (ht : t ∈ J) :
    HasDerivAt (parametricNonlocalIntegral c₁ c₂ c₃ x t₀)
      (Real.exp ((1 / 2) * ∫ τ in t₀..t, c₁ (x τ)) *
        ((parametricDenom c₃ c₁ c₂ (t, x t) / c₁ (x t)) *
            parametricJacobiResidual c₁ c₂ c₃ x t +
          (2 * (deriv c₃ (x t) * c₁ (x t) - c₃ (x t) * deriv c₁ (x t)) / c₁ (x t) ^ 2 +
            deriv c₃ (x t)) * deriv x t)) t := by
  have hc1x_cont : ContinuousOn (fun τ : ℝ ↦ c₁ (x τ)) J :=
    hc₁.continuousOn.comp hx.continuousOn hx_map
  have hint_d : HasDerivAt (fun s : ℝ ↦ ∫ τ in t₀..s, c₁ (x τ)) (c₁ (x t)) t :=
    intervalIntegral.integral_hasDerivAt_right
      ((hc1x_cont.mono (hJc.ordConnected.uIcc_subset ht₀ ht)).intervalIntegrable)
      (hc1x_cont.stronglyMeasurableAtFilter hJ t ht)
      (hc1x_cont.continuousAt (hJ.mem_nhds ht))
  have hEint_d : HasDerivAt (fun s : ℝ ↦ Real.exp ((1 / 2) * ∫ τ in t₀..s, c₁ (x τ)))
      ((1 / 2) * c₁ (x t) * Real.exp ((1 / 2) * ∫ τ in t₀..t, c₁ (x τ))) t := by
    convert (hint_d.const_mul (1 / 2)).exp using 1
    ring
  have hx_at : ContDiffAt ℝ 2 x t := hx.contDiffAt (hJ.mem_nhds ht)
  have hx1 : HasDerivAt x (deriv x t) t := (hx_at.differentiableAt two_ne_zero).hasDerivAt
  have hx2 : HasDerivAt (deriv x) (deriv (deriv x) t) t :=
    ((hx_at.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero).hasDerivAt
  have hxt : x t ∈ Jx := hx_map t ht
  have hc1_d : HasDerivAt (fun s : ℝ ↦ c₁ (x s)) (deriv c₁ (x t) * deriv x t) t :=
    (((hc₁.contDiffAt (hJx.mem_nhds hxt)).differentiableAt one_ne_zero).hasDerivAt).comp t hx1
  have hc2_d : HasDerivAt (fun s : ℝ ↦ c₂ (x s)) (deriv c₂ (x t) * deriv x t) t :=
    (((hc₂.contDiffAt (hJx.mem_nhds hxt)).differentiableAt one_ne_zero).hasDerivAt).comp t hx1
  have hc3_at : ContDiffAt ℝ 2 c₃ (x t) := hc₃.contDiffAt (hJx.mem_nhds hxt)
  have hc3_d : HasDerivAt (fun s : ℝ ↦ c₃ (x s)) (deriv c₃ (x t) * deriv x t) t :=
    ((hc3_at.differentiableAt two_ne_zero).hasDerivAt).comp t hx1
  have hc3'_d : HasDerivAt (fun s : ℝ ↦ deriv c₃ (x s))
      (deriv (deriv c₃) (x t) * deriv x t) t :=
    (((hc3_at.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero).hasDerivAt).comp t hx1
  have hθ_d : HasDerivAt (fun s : ℝ ↦ parametricTheta c₁ c₂ (s, x s))
      (deriv c₁ (x t) * deriv x t * (t + c₂ (x t)) +
        c₁ (x t) * (1 + deriv c₂ (x t) * deriv x t)) t := by
    have hfun : (fun s : ℝ ↦ parametricTheta c₁ c₂ (s, x s)) =
        fun s : ℝ ↦ c₁ (x s) * (s + c₂ (x s)) := by
      ext s; exact parametricTheta_def c₁ c₂ (s, x s)
    rw [hfun]
    exact hc1_d.fun_mul ((hasDerivAt_id' t).fun_add hc2_d)
  have hEθ_d : HasDerivAt (fun s : ℝ ↦ Real.exp ((1 / 2) * parametricTheta c₁ c₂ (s, x s)))
      (Real.exp ((1 / 2) * parametricTheta c₁ c₂ (t, x t)) *
        ((1 / 2) * (deriv c₁ (x t) * deriv x t * (t + c₂ (x t)) +
          c₁ (x t) * (1 + deriv c₂ (x t) * deriv x t)))) t :=
    (hθ_d.const_mul (1 / 2)).exp
  have hD_d : HasDerivAt (fun s : ℝ ↦ parametricDenom c₃ c₁ c₂ (s, x s))
      (2 * (deriv (deriv c₃) (x t) * deriv x t) +
        Real.exp ((1 / 2) * parametricTheta c₁ c₂ (t, x t)) *
          ((1 / 2) * (deriv c₁ (x t) * deriv x t * (t + c₂ (x t)) +
            c₁ (x t) * (1 + deriv c₂ (x t) * deriv x t)))) t := by
    have hfun : (fun s : ℝ ↦ parametricDenom c₃ c₁ c₂ (s, x s)) =
        fun s : ℝ ↦ 2 * deriv c₃ (x s) +
          Real.exp ((1 / 2) * parametricTheta c₁ c₂ (s, x s)) := by
      ext s; exact parametricDenom_def c₃ c₁ c₂ (s, x s)
    rw [hfun]
    exact (hc3'_d.const_mul 2).fun_add hEθ_d
  have hP_d := (hx2.fun_mul hD_d).fun_add (hc3_d.const_mul 2)
  have hQ_d := hP_d.fun_div hc1_d (hc₁_ne (x t) hxt)
  have htot := hEint_d.fun_mul hQ_d
  have hfun : (fun s : ℝ ↦ Real.exp ((1 / 2) * ∫ τ in t₀..s, c₁ (x τ)) *
        ((deriv x s * parametricDenom c₃ c₁ c₂ (s, x s) + 2 * c₃ (x s)) / c₁ (x s))) =
      parametricNonlocalIntegral c₁ c₂ c₃ x t₀ := by
    ext s
    rw [parametricNonlocalIntegral_def, parametricDenom_def]
    ring
  rw [hfun] at htot
  refine htot.congr_deriv ?_
  have hc1t : c₁ (x t) ≠ 0 := hc₁_ne (x t) hxt
  have hDt : parametricDenom c₃ c₁ c₂ (t, x t) ≠ 0 := hD_ne t ht
  rw [parametricJacobiResidual_def]
  set E := Real.exp ((1 / 2) * parametricTheta c₁ c₂ (t, x t))
  have hD_eq : parametricDenom c₃ c₁ c₂ (t, x t) = 2 * deriv c₃ (x t) + E :=
    parametricDenom_def c₃ c₁ c₂ (t, x t)
  have hθ_eq : parametricTheta c₁ c₂ (t, x t) = c₁ (x t) * (t + c₂ (x t)) :=
    parametricTheta_def c₁ c₂ (t, x t)
  field_simp [hc1t, hDt]
  rw [hD_eq, hθ_eq]
  ring

/-- **Sharp nonlocal conservation theorem for the parametric Jacobi ODE**: when the compatibility
relation `2 (c₃' c₁ - c₃ c₁') / c₁² + c₃' = 0` holds on `Jx`, `parametricNonlocalIntegral` is
constant along every solution `IsParametricJacobiSolOn c₁ c₂ c₃ x J`. -/
theorem parametricNonlocalIntegral_eq_const {Jx J : Set ℝ} (hJx : IsOpen Jx)
    {c₁ c₂ c₃ : ℝ → ℝ} (hc₁ : ContDiffOn ℝ 1 c₁ Jx) (hc₂ : ContDiffOn ℝ 1 c₂ Jx)
    (hc₃ : ContDiffOn ℝ 2 c₃ Jx) (hc₁_ne : ∀ y ∈ Jx, c₁ y ≠ 0)
    (hcompat : ∀ y ∈ Jx,
      2 * (deriv c₃ y * c₁ y - c₃ y * deriv c₁ y) / c₁ y ^ 2 + deriv c₃ y = 0)
    {x : ℝ → ℝ} (hD_ne : ∀ s ∈ J, parametricDenom c₃ c₁ c₂ (s, x s) ≠ 0)
    (hJ : IsOpen J) (hJc : Convex ℝ J) (hsol : IsParametricJacobiSolOn c₁ c₂ c₃ x J)
    (hx_map : ∀ s ∈ J, x s ∈ Jx) {t₀ t₁ t₂ : ℝ} (ht₀ : t₀ ∈ J) (ht₁ : t₁ ∈ J) (ht₂ : t₂ ∈ J) :
    parametricNonlocalIntegral c₁ c₂ c₃ x t₀ t₁ = parametricNonlocalIntegral c₁ c₂ c₃ x t₀ t₂ := by
  have hd : ∀ t ∈ J, HasDerivAt (parametricNonlocalIntegral c₁ c₂ c₃ x t₀) 0 t := by
    intro t ht
    have h := hasDerivAt_parametricNonlocalIntegral hJx hc₁ hc₂ hc₃ hc₁_ne hD_ne hJ hJc
      hsol.1 hx_map ht₀ ht
    refine h.congr_deriv ?_
    rw [hsol.2 t ht, hcompat (x t) (hx_map t ht)]
    ring
  exact hJ.is_const_of_deriv_eq_zero hJc.isPreconnected
    (fun t ht ↦ (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hd t ht).deriv) ht₁ ht₂

/-- **Sharp local conservation theorem for constant `c₁ = c₁₀ ≠ 0`**: along any solution of
`IsParametricJacobiSolOn (fun _ ↦ c₁₀) c₂ c₃ x J`, `parametricFirstIntegralLocal` is constant
whenever either `c₃' = 0` on `Jx` or `c₁₀ = -2`. -/
theorem parametricFirstIntegralLocal_eq_const {Jx J : Set ℝ} (hJx : IsOpen Jx)
    {c₁₀ : ℝ} {c₂ c₃ : ℝ → ℝ} (hc₁₀ : c₁₀ ≠ 0)
    (hc₂ : ContDiffOn ℝ 1 c₂ Jx) (hc₃ : ContDiffOn ℝ 2 c₃ Jx)
    (hcase : (∀ y ∈ Jx, deriv c₃ y = 0) ∨ c₁₀ = -2)
    {x : ℝ → ℝ} (hD_ne : ∀ s ∈ J, parametricDenom c₃ (fun _ ↦ c₁₀) c₂ (s, x s) ≠ 0)
    (hJ : IsOpen J) (hJc : Convex ℝ J) (hsol : IsParametricJacobiSolOn (fun _ ↦ c₁₀) c₂ c₃ x J)
    (hx_map : ∀ s ∈ J, x s ∈ Jx) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ J) (ht₂ : t₂ ∈ J) :
    parametricFirstIntegralLocal (fun _ ↦ c₁₀) c₂ c₃ x t₁ =
      parametricFirstIntegralLocal (fun _ ↦ c₁₀) c₂ c₃ x t₂ := by
  have hcompat : ∀ y ∈ Jx,
      2 * (deriv c₃ y * c₁₀ - c₃ y * deriv (fun _ : ℝ ↦ c₁₀) y) / c₁₀ ^ 2 + deriv c₃ y = 0 := by
    intro y hy
    rw [deriv_const]
    rcases hcase with hc3' | rfl
    · rw [hc3' y hy]; ring
    · field_simp [hc₁₀]; ring
  have hconst := parametricNonlocalIntegral_eq_const hJx contDiffOn_const hc₂ hc₃
    (fun _ _ ↦ hc₁₀) hcompat hD_ne hJ hJc hsol hx_map ht₁ ht₁ ht₂
  rw [parametricNonlocalIntegral_eq_local_of_const,
    parametricNonlocalIntegral_eq_local_of_const] at hconst
  exact mul_left_cancel₀ (Real.exp_ne_zero _) hconst

/-- **Counterexample refuting the verbatim parametric first-integral formula (dropped `x'`)**:
for `c₁ = -2`, `c₂ = 0`, `c₃(y) = -2 y`, and `x(t) = 1 + 4 exp t` on `J = (0, ∞)`, `x` solves the
parametric Jacobi ODE with `parametricDenom / c₁ > 0`, `parametricFirstIntegralLocal` is constant
(`= 16`), yet `parametricFirstIntegralVerbatim` takes distinct values at `t = 1` and `t = 2`. -/
theorem parametricFirstIntegralVerbatim_counterexample_linear :
    let J : Set ℝ := Ioi 0
    let c₁ : ℝ → ℝ := fun _ ↦ -2
    let c₂ : ℝ → ℝ := fun _ ↦ 0
    let c₃ : ℝ → ℝ := fun y ↦ -2 * y
    let x : ℝ → ℝ := fun t ↦ 1 + 4 * Real.exp t
    IsParametricJacobiSolOn c₁ c₂ c₃ x J ∧
      (∀ t ∈ J, 0 < parametricDenom c₃ c₁ c₂ (t, x t) / c₁ (x t)) ∧
      (∀ t : ℝ, parametricFirstIntegralLocal c₁ c₂ c₃ x t = 16) ∧
      parametricFirstIntegralVerbatim c₁ c₂ c₃ x 1 ≠
        parametricFirstIntegralVerbatim c₁ c₂ c₃ x 2 := by
  intro J c₁ c₂ c₃ x
  have hdc1 : ∀ y, deriv c₁ y = 0 := fun y ↦ deriv_const y (-2 : ℝ)
  have hdc2 : ∀ y, deriv c₂ y = 0 := fun y ↦ deriv_const y (0 : ℝ)
  have hdc3 : deriv c₃ = fun _ ↦ (-2 : ℝ) := funext fun y ↦
    (by convert (hasDerivAt_id' y).const_mul (-2 : ℝ) using 1; ring :
      HasDerivAt c₃ (-2) y).deriv
  have hddc3 : ∀ y, deriv (deriv c₃) y = 0 := fun y ↦ by rw [hdc3]; exact deriv_const y (-2 : ℝ)
  have hdx : deriv x = fun t ↦ 4 * Real.exp t := funext fun t ↦
    (((Real.hasDerivAt_exp t).const_mul 4).const_add 1).deriv
  have hddx : deriv (deriv x) = fun t ↦ 4 * Real.exp t := by
    rw [hdx]; exact funext fun t ↦ ((Real.hasDerivAt_exp t).const_mul 4).deriv
  have hθ_eq : ∀ t, (1 / 2) * parametricTheta c₁ c₂ (t, x t) = -t := fun t ↦ by
    rw [parametricTheta_def]; dsimp only [c₁, c₂]; ring
  have hD_eq : ∀ t, parametricDenom c₃ c₁ c₂ (t, x t) = -4 + Real.exp (-t) := fun t ↦ by
    rw [parametricDenom_def, hdc3, hθ_eq t]; ring
  have hpos : ∀ t ∈ J, 0 < parametricDenom c₃ c₁ c₂ (t, x t) / c₁ (x t) := fun t ht ↦ by
    rw [hD_eq t]; dsimp only [c₁]
    have hlt : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith [Set.mem_Ioi.mp ht])
    exact div_pos_of_neg_of_neg (by linarith) (by norm_num)
  have hsol : IsParametricJacobiSolOn c₁ c₂ c₃ x J := by
    refine ⟨(contDiff_const.add (contDiff_const.mul Real.contDiff_exp)).contDiffOn, fun t ht ↦ ?_⟩
    have hD_ne : -4 + Real.exp (-t) ≠ 0 := by
      rw [← hD_eq t]; exact parametricDenom_ne_zero_of_pos (hpos t ht)
    rw [parametricJacobiResidual_def, hddx, hdx, hddc3, hdc3, hdc1, hdc2, hθ_eq t, hD_eq t]
    dsimp only [c₁, c₃, x]
    have he : Real.exp t * Real.exp (-t) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    suffices _ * (-4 + Real.exp (-t)) = 0 from (mul_eq_zero.mp this).resolve_right hD_ne
    simp only [mul_zero, zero_mul, sub_zero, zero_div, add_zero]
    rw [add_mul, add_mul, div_mul_cancel₀ _ hD_ne, div_mul_eq_mul_div, div_mul_cancel₀ _ hD_ne]
    linear_combination -4 * he
  have hec : ∀ t, Real.exp t * Real.exp (-t) = 1 := fun t ↦ by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hloc : ∀ t, parametricFirstIntegralLocal c₁ c₂ c₃ x t = 16 := fun t ↦ by
    rw [parametricFirstIntegralLocal_def, hdc3, hdx, hθ_eq t]; dsimp only [c₁, c₃, x]
    rw [show (1 / 2 : ℝ) * (-2) * t = -t by ring]
    linear_combination -2 * Real.exp (-t) * hec t + 16 * hec t
  have hverb : ∀ t, parametricFirstIntegralVerbatim c₁ c₂ c₃ x t = 2 * Real.exp (-t) + 8 :=
    fun t ↦ by
      rw [parametricFirstIntegralVerbatim_def, hdc3, hdx, hθ_eq t]; dsimp only [c₁, c₃, x]
      rw [show (1 / 2 : ℝ) * (-2) * t = -t by ring]
      linear_combination -2 * Real.exp (-t) * hec t + 8 * hec t
  refine ⟨hsol, hpos, hloc, ?_⟩
  rw [hverb 1, hverb 2]; intro heq
  have := Real.exp_injective (by linarith : Real.exp (-1 : ℝ) = Real.exp (-2 : ℝ))
  linarith

/-- **Counterexample refuting conservation of both verbatim and velocity-restored integrals when
`c₃' ≠ 0` and `c₁ ≠ -2`**: for `c₁ = -1 / 2`, `c₂ = 0`, `c₃(y) = -y / 4`, and `x(t) = exp(t / 2)`
on `J = (4 log 2, ∞)`, `x` solves the parametric Jacobi ODE with `parametricDenom / c₁ > 0`, yet
both `parametricFirstIntegralVerbatim` and `parametricFirstIntegralLocal` take distinct values at
`t₁ = 4 log 2 + 1` and `t₂ = 4 log 2 + 5`. -/
theorem parametricFirstIntegralLocal_counterexample_nonconst_c3 :
    let J : Set ℝ := Ioi (4 * Real.log 2)
    let c₁ : ℝ → ℝ := fun _ ↦ -(1 / 2)
    let c₂ : ℝ → ℝ := fun _ ↦ 0
    let c₃ : ℝ → ℝ := fun y ↦ -y / 4
    let x : ℝ → ℝ := fun t ↦ Real.exp (t / 2)
    IsParametricJacobiSolOn c₁ c₂ c₃ x J ∧
      (∀ t ∈ J, 0 < parametricDenom c₃ c₁ c₂ (t, x t) / c₁ (x t)) ∧
      parametricFirstIntegralVerbatim c₁ c₂ c₃ x (4 * Real.log 2 + 1) ≠
        parametricFirstIntegralVerbatim c₁ c₂ c₃ x (4 * Real.log 2 + 5) ∧
      parametricFirstIntegralLocal c₁ c₂ c₃ x (4 * Real.log 2 + 1) ≠
        parametricFirstIntegralLocal c₁ c₂ c₃ x (4 * Real.log 2 + 5) := by
  intro J c₁ c₂ c₃ x
  have hdc1 : ∀ y, deriv c₁ y = 0 := fun y ↦ deriv_const y (-(1 / 2) : ℝ)
  have hdc2 : ∀ y, deriv c₂ y = 0 := fun y ↦ deriv_const y (0 : ℝ)
  have hdc3 : deriv c₃ = fun _ ↦ -(1 / 4 : ℝ) := funext fun y ↦
    (by convert (hasDerivAt_id' y).fun_neg.div_const 4 using 1; ring :
      HasDerivAt c₃ (-(1 / 4)) y).deriv
  have hddc3 : ∀ y, deriv (deriv c₃) y = 0 := fun y ↦ by rw [hdc3]; exact deriv_const y _
  have hdx : deriv x = fun t ↦ (1 / 2) * Real.exp (t / 2) := funext fun t ↦
    (by convert ((hasDerivAt_id' t).div_const 2).exp using 1; ring :
      HasDerivAt x ((1 / 2) * Real.exp (t / 2)) t).deriv
  have hddx : deriv (deriv x) = fun t ↦ (1 / 4) * Real.exp (t / 2) := by
    rw [hdx]
    exact funext fun t ↦ by
      have hd : HasDerivAt (fun s ↦ (1 / 2) * Real.exp (s / 2)) ((1 / 4) * Real.exp (t / 2)) t := by
        convert ((hasDerivAt_id' t).div_const 2).exp.const_mul (1 / 2) using 1; ring
      exact hd.deriv
  have hθ_eq : ∀ t, (1 / 2) * parametricTheta c₁ c₂ (t, x t) = -t / 4 := fun t ↦ by
    rw [parametricTheta_def]; dsimp only [c₁, c₂]; ring
  have hD_eq : ∀ t, parametricDenom c₃ c₁ c₂ (t, x t) = -(1 / 2) + Real.exp (-t / 4) := fun t ↦ by
    rw [parametricDenom_def, hdc3, hθ_eq t]; ring
  have hpos : ∀ t ∈ J, 0 < parametricDenom c₃ c₁ c₂ (t, x t) / c₁ (x t) := fun t ht ↦ by
    rw [hD_eq t]; dsimp only [c₁]
    have hexp : Real.exp (-t / 4) < 1 / 2 := by
      calc Real.exp (-t / 4) < Real.exp (-Real.log 2) :=
            Real.exp_lt_exp.mpr (by linarith [Set.mem_Ioi.mp ht])
        _ = (Real.exp (Real.log 2))⁻¹ := Real.exp_neg (Real.log 2)
        _ = 1 / 2 := by rw [Real.exp_log (by norm_num)]; norm_num
    exact div_pos_of_neg_of_neg (by linarith) (by norm_num)
  have hsol : IsParametricJacobiSolOn c₁ c₂ c₃ x J := by
    refine ⟨((contDiff_id.div_const 2).exp).contDiffOn, fun t ht ↦ ?_⟩
    have hD_ne : -(1 / 2 : ℝ) + Real.exp (-t / 4) ≠ 0 := by
      rw [← hD_eq t]; exact parametricDenom_ne_zero_of_pos (hpos t ht)
    rw [parametricJacobiResidual_def, hddx, hdx, hddc3, hdc3, hdc1, hdc2, hθ_eq t, hD_eq t]
    dsimp only [c₁, c₃, x]
    suffices _ * (-(1 / 2 : ℝ) + Real.exp (-t / 4)) = 0 from
      (mul_eq_zero.mp this).resolve_right hD_ne
    simp only [mul_zero, zero_mul, sub_zero, zero_div, add_zero]
    rw [add_mul, add_mul, div_mul_cancel₀ _ hD_ne]
    have hm : -(1 / 2 : ℝ) * Real.exp (-t / 4) / (-(1 / 2) + Real.exp (-t / 4)) *
        (1 / 2 * Real.exp (t / 2)) * (-(1 / 2) + Real.exp (-t / 4)) =
      -(1 / 2) * Real.exp (-t / 4) * (1 / 2 * Real.exp (t / 2)) := by
      rw [mul_right_comm, div_mul_cancel₀ _ hD_ne]
    rw [hm]; ring
  have he1 : ∀ t, Real.exp (-t / 4) * Real.exp (t / 2) = Real.exp (t / 4) := fun t ↦ by
    rw [← Real.exp_add]; congr 1; ring
  have he2 : ∀ t, Real.exp (-t / 4) * (Real.exp (t / 2) * Real.exp (-t / 4)) = 1 := fun t ↦ by
    rw [← Real.exp_add, ← Real.exp_add, show -t / 4 + (t / 2 + -t / 4) = 0 by ring, Real.exp_zero]
  have hloc : ∀ t, parametricFirstIntegralLocal c₁ c₂ c₃ x t = (3 / 2) * Real.exp (t / 4) - 1 :=
    fun t ↦ by
      rw [parametricFirstIntegralLocal_def, hdc3, hdx, hθ_eq t]; dsimp only [c₁, c₃, x]
      rw [show (1 / 2 : ℝ) * -(1 / 2) * t = -t / 4 by ring]
      linear_combination (3 / 2 : ℝ) * he1 t - he2 t
  have hverb : ∀ t, parametricFirstIntegralVerbatim c₁ c₂ c₃ x t =
      Real.exp (-t / 4) + Real.exp (t / 4) - 1 := fun t ↦ by
    rw [parametricFirstIntegralVerbatim_def, hdc3, hdx, hθ_eq t]; dsimp only [c₁, c₃, x]
    rw [show (1 / 2 : ℝ) * -(1 / 2) * t = -t / 4 by ring]
    linear_combination he1 t - he2 t
  refine ⟨hsol, hpos, ?_, ?_⟩
  · rw [hverb, hverb]; intro heq
    set a : ℝ := (4 * Real.log 2 + 1) / 4; set b : ℝ := (4 * Real.log 2 + 5) / 4
    have ha_pos : 0 < a := by
      have := Real.log_pos (by norm_num : (1 : ℝ) < 2); dsimp only [a]; linarith
    have hab : a < b := by dsimp only [a, b]; linarith
    rw [show -(4 * Real.log 2 + 1) / 4 = -a by dsimp only [a]; ring,
      show -(4 * Real.log 2 + 5) / 4 = -b by dsimp only [b]; ring] at heq
    have hmul : (Real.exp b - Real.exp a) * (1 - Real.exp (-(a + b))) = 0 := by
      have h1 : Real.exp b * Real.exp (-(a + b)) = Real.exp (-a) := by
        rw [← Real.exp_add]; congr 1; ring
      have h2 : Real.exp a * Real.exp (-(a + b)) = Real.exp (-b) := by
        rw [← Real.exp_add]; congr 1; ring
      linear_combination -heq - h1 + h2
    linarith [mul_pos (sub_pos.mpr (Real.exp_lt_exp.mpr hab))
      (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith : -(a + b) < 0)))]
  · rw [hloc, hloc]; intro heq
    have := Real.exp_injective (by linarith :
      Real.exp ((4 * Real.log 2 + 1) / 4) = Real.exp ((4 * Real.log 2 + 5) / 4))
    linarith

end ParametricODE

end Papers.arxiv_2305_00701
