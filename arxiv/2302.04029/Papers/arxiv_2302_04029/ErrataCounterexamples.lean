module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baruch Meerson, "Geometrical optics of
   first-passage functionals of random acceleration", arXiv:2302.04029 (v1),
   https://arxiv.org/abs/2302.04029v1, DOI: https://doi.org/10.1103/PhysRevE.107.064122. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2302_04029.ActionAndScaling
public import Papers.arxiv_2302_04029.ExactSolutionN2
public import Papers.arxiv_2302_04029.ExactSolutionsN0N1

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2302_04029.ConservationAndGeneral
import Papers.arxiv_2302_04029.VariationalDerivation

/-!
# Source Discrepancy Counterexamples

This module provides compiling Lean counterexamples on the paper's own optimal paths for
four typographic/sign discrepancies in `arXiv:2302.04029v1`
(`M6.tex`):

1. **Eq.  (Sec. III.A, line 221)**: the printed exponent `3` on
   $\left[\int_0^{T_*} x^n(t)\,dt\right]^3$ should be `4`, demonstrated on the $n = 1$
   optimal path `x1`.
2. **Eq.  (Sec. III.D, lines 300--302)**: the printed factor $e^{t/T_*}$ in the
   numerator should be $e^{\pi(t/T_* - 1)}$; as printed, the formula violates $x(0) = 1$ and
   $x(T_*) = 0$.
3. **Eq.  (Sec. III.D, lines 317--319)**: the printed denominator
   $1 + e^\pi e^{\pi\tau/2}$ omits parentheses around $1 + e^\pi$; as printed, the derivative
   at $\tau = 0$ is $\pi / (2(1 + e^\pi)) \neq 0$, violating $\dot{x}(0) = 0$.
4. **Eq.  (Appendix A, line 436)**: the printed boundary term
   $-\dddot{x}(T)\dot{x}(T)\,\delta T$ has the opposite sign of the true variation
   $+\dddot{x}(T)\dot{x}(T)\,\delta T$, demonstrated on the $n = 0$ optimal path `x0 T`
   with $\lambda = 0$.

## Main declarations

- `Papers.arxiv_2302_04029.erratum_alphanalternatives_n1`
- `Papers.arxiv_2302_04029.printedX2`, `Papers.arxiv_2302_04029.erratum_x2t_zero_ne_one`,
  `Papers.arxiv_2302_04029.erratum_x2t_final_ne_zero`
- `Papers.arxiv_2302_04029.printedX2DimRatio`,
  `Papers.arxiv_2302_04029.erratum_x2tdim_deriv_zero`
- `Papers.arxiv_2302_04029.erratum_appendix_A3_sign`

## Source correspondence

Formalizes counterexamples to Eqs. , ,
, and  of `arXiv:2302.04029v1`
(`M6.tex`); see `README.md#formalization-notes`.

## Formalization Notes

See `README.md#formalization-notes` for full details of all four discrepancies and their
repaired statements.
-/

@[expose] public section

namespace Papers.arxiv_2302_04029

open Set
open scoped Topology

/-! ### Discrepancy 1: Exponent in Eq.  (Sec. III.A) -/

/-- Counterexample to the printed exponent `3` in Eq. : on the
$n = 1$ optimal path `x1` (which satisfies `SatisfiesEL 1 T1 x1`, `SatisfiesFixedBC T1 x1`,
`SatisfiesNaturalBC T1 x1`, `SatisfiesFreeTimeBC T1 x1`, and `PositiveOnOpen T1 x1`),
`alphaFactor 1 T1 x1 = 108 / 625` equals `(1 / 6) * (firstPassageFunctional 1 T1 x1) ^ 4`,
whereas `(1 / 6) * (firstPassageFunctional 1 T1 x1) ^ 3 ≠ alphaFactor 1 T1 x1`. -/
theorem erratum_alphanalternatives_n1 :
    alphaFactor 1 T1 x1 = (1 / 6) * (firstPassageFunctional 1 T1 x1) ^ 4 ∧
      (1 / 6) * (firstPassageFunctional 1 T1 x1) ^ 3 ≠ alphaFactor 1 T1 x1 := by
  have hrep : alphaFactor 1 T1 x1 = (1 / 6) * (firstPassageFunctional 1 T1 x1) ^ 4 := by
    refine alphaFactor_eq_one_sixth_pow_four (n := 1) (T := T1) (by norm_num) T1_pos
      x1_positiveOnOpen x1_satisfiesEL x1_satisfiesFixedBC x1_satisfiesNaturalBC
      x1_satisfiesFreeTimeBC
      (x1_contDiff.contDiffOn.of_le (by norm_num))
      (fun k _ ↦ (x1_contDiff.continuous_iteratedDeriv k (by simp)).continuousOn)
  refine ⟨hrep, ?_⟩
  intro heq
  rw [firstPassageFunctional_x1, alphaFactor_x1] at heq
  have hT1_ne : T1 ≠ 0 := ne_of_gt T1_pos
  have hT1_cube : T1 ^ 3 = 24 / 5 := by
    have h1 : (1 / 6 : ℝ) * (3 / 5 * T1) ^ 3 = 108 / 625 := heq
    linarith
  have hT1_12a : (T1 ^ 3) ^ 4 = (24 / 5 : ℝ) ^ 4 := by rw [hT1_cube]
  have hT1_12b : (T1 ^ 3) ^ 4 = 512 := by
    calc (T1 ^ 3) ^ 4 = (T1 ^ 4) ^ 3 := by ring
      _ = 8 ^ 3 := by rw [T1_pow_four]
      _ = 512 := by norm_num
  linarith [show (24 / 5 : ℝ) ^ 4 ≠ 512 by norm_num]

/-! ### Discrepancy 2: Numerator Exponential in Eq.  (Sec. III.D) -/

/-- The printed dimensionless $n = 2$ formula from Eq.  (with $e^{t/T_*}$ in the
numerator instead of $e^{\pi(t/T_* - 1)}$). -/
noncomputable def printedX2 (t : ℝ) : ℝ :=
  ((1 - Real.exp (t / T2)) * Real.sin (Real.pi * t / (2 * T2)) +
    (1 + Real.exp (t / T2)) * Real.cos (Real.pi * t / (2 * T2))) /
    ((1 + Real.exp (-Real.pi)) * Real.exp (Real.pi * t / (2 * T2)))

lemma printedX2_def (t : ℝ) :
    printedX2 t =
      ((1 - Real.exp (t / T2)) * Real.sin (Real.pi * t / (2 * T2)) +
        (1 + Real.exp (t / T2)) * Real.cos (Real.pi * t / (2 * T2))) /
        ((1 + Real.exp (-Real.pi)) * Real.exp (Real.pi * t / (2 * T2))) := rfl

/-- The printed Eq.  violates the initial boundary condition $x(0) = 1$. -/
theorem erratum_x2t_zero_ne_one : printedX2 0 ≠ 1 :=
  printed_x2t_zero_ne_one

/-- The printed Eq.  also violates the terminal boundary condition $x(T_2) = 0$. -/
theorem erratum_x2t_final_ne_zero : printedX2 T2 ≠ 0 := by
  rw [printedX2_def, div_self T2_ne_zero]
  have harg : Real.pi * T2 / (2 * T2) = Real.pi / 2 := by
    field_simp [T2_ne_zero]
  rw [harg, Real.sin_pi_div_two, Real.cos_pi_div_two]
  simp only [mul_one, mul_zero, add_zero]
  have hnum : 1 - Real.exp 1 ≠ 0 := by
    have : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
    linarith
  have hden : (1 + Real.exp (-Real.pi)) * Real.exp (Real.pi / 2) ≠ 0 := by positivity
  exact div_ne_zero hnum hden

/-! ### Discrepancy 3: Denominator Parentheses in Eq.  (Sec. III.D) -/

/-- The printed dimensional ratio $x(t)/L$ as a function of $\tau = t/T_*$ from Eq.
 (with denominator $1 + e^\pi e^{\pi\tau/2}$ instead of
$(1 + e^\pi) e^{\pi\tau/2}$). -/
noncomputable def printedX2DimRatio (τ : ℝ) : ℝ :=
  ((Real.exp Real.pi - Real.exp (Real.pi * τ)) * Real.sin (Real.pi * τ / 2) +
    (Real.exp (Real.pi * τ) + Real.exp Real.pi) * Real.cos (Real.pi * τ / 2)) /
    (1 + Real.exp Real.pi * Real.exp (Real.pi * τ / 2))

lemma printedX2DimRatio_def (τ : ℝ) :
    printedX2DimRatio τ =
      ((Real.exp Real.pi - Real.exp (Real.pi * τ)) * Real.sin (Real.pi * τ / 2) +
        (Real.exp (Real.pi * τ) + Real.exp Real.pi) * Real.cos (Real.pi * τ / 2)) /
        (1 + Real.exp Real.pi * Real.exp (Real.pi * τ / 2)) := rfl

/-- The printed Eq.  has derivative $\pi / (2(1 + e^\pi)) \neq 0$ at $\tau = 0$,
violating the zero initial velocity condition $\dot{x}(0) = 0$. -/
theorem erratum_x2tdim_deriv_zero :
    deriv printedX2DimRatio 0 = Real.pi / (2 * (1 + Real.exp Real.pi)) ∧
      deriv printedX2DimRatio 0 ≠ 0 := by
  have hne : deriv printedX2DimRatio 0 ≠ 0 := printed_x2tdim_deriv_zero_ne_zero
  let num : ℝ → ℝ := fun τ ↦
    (Real.exp Real.pi - Real.exp (Real.pi * τ)) * Real.sin (Real.pi * τ / 2) +
      (Real.exp (Real.pi * τ) + Real.exp Real.pi) * Real.cos (Real.pi * τ / 2)
  let den : ℝ → ℝ := fun τ ↦ 1 + Real.exp Real.pi * Real.exp (Real.pi * τ / 2)
  have hlin1 : HasDerivAt (fun τ : ℝ ↦ Real.pi * τ) Real.pi 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul Real.pi
  have hlin2 : HasDerivAt (fun τ : ℝ ↦ Real.pi * τ / 2) (Real.pi / 2) 0 := by
    simpa using hlin1.div_const 2
  have hexp1 : HasDerivAt (fun τ : ℝ ↦ Real.exp (Real.pi * τ)) Real.pi 0 := by
    simpa using hlin1.exp
  have hexp2 : HasDerivAt (fun τ : ℝ ↦ Real.exp (Real.pi * τ / 2)) (Real.pi / 2) 0 := by
    simpa using hlin2.exp
  have hsin : HasDerivAt (fun τ : ℝ ↦ Real.sin (Real.pi * τ / 2)) (Real.pi / 2) 0 := by
    simpa using hlin2.sin
  have hcos : HasDerivAt (fun τ : ℝ ↦ Real.cos (Real.pi * τ / 2)) 0 0 := by
    simpa using hlin2.cos
  have hnum : HasDerivAt num ((Real.exp Real.pi + 1) * (Real.pi / 2)) 0 := by
    have h1 := ((hasDerivAt_const (0 : ℝ) (Real.exp Real.pi)).fun_sub hexp1).fun_mul hsin
    have h2 := (hexp1.fun_add (hasDerivAt_const (0 : ℝ) (Real.exp Real.pi))).fun_mul hcos
    convert h1.fun_add h2 using 1
    simp [Real.exp_zero]
    ring
  have hden : HasDerivAt den (Real.exp Real.pi * (Real.pi / 2)) 0 := by
    have h := (hasDerivAt_const (0 : ℝ) 1).fun_add (hexp2.const_mul (Real.exp Real.pi))
    convert h using 1
    ring
  have hden0 : den 0 ≠ 0 := by
    simp only [den, mul_zero, zero_div, Real.exp_zero, mul_one]
    positivity
  have hquot : HasDerivAt printedX2DimRatio
      (((Real.exp Real.pi + 1) * (Real.pi / 2) * den 0 -
        num 0 * (Real.exp Real.pi * (Real.pi / 2))) / (den 0) ^ 2) 0 :=
    hnum.fun_div hden hden0
  have heq : deriv printedX2DimRatio 0 = Real.pi / (2 * (1 + Real.exp Real.pi)) := by
    rw [hquot.deriv]
    simp only [num, den, mul_zero, zero_div, Real.exp_zero, Real.sin_zero, Real.cos_zero,
      mul_one, mul_zero, zero_add]
    have hpos : (1 + Real.exp Real.pi) ≠ 0 := by positivity
    field_simp [hpos]
    ring
  exact ⟨heq, hne⟩

/-! ### Discrepancy 4: Sign of the Moving-Endpoint Term in Eq.  (Appendix A) -/

/-- Counterexample to the printed sign `-\dddot{x}(T)\dot{x}(T)\,\delta T` in Eq. :
for the $n = 0$ optimal path `x0 T` ($T > 0$) with $\lambda = 0$, the unconstrained action
$s_0[x_0(T + \varepsilon), T + \varepsilon] = \frac{3}{2(T + \varepsilon)^3}$ has derivative
$-\frac{9}{2 T^4}$ at $\varepsilon = 0$, which equals $+\dddot{x}_0(T)\dot{x}_0(T)$ (matching
the repaired formula `firstVariation_eq_ibp`) and disagrees with the printed sign
$-\dddot{x}_0(T)\dot{x}_0(T) = +\frac{9}{2 T^4}$. -/
theorem erratum_appendix_A3_sign {T : ℝ} (hT : 0 < T) :
    HasDerivAt (fun eps ↦ constrainedAction 0 0 (T + eps) (x0 (T + eps)))
        (-(9 / (2 * T ^ 4))) 0 ∧
      iteratedDeriv 3 (x0 T) T * deriv (x0 T) T = -(9 / (2 * T ^ 4)) ∧
      -(iteratedDeriv 3 (x0 T) T * deriv (x0 T) T) ≠ -(9 / (2 * T ^ 4)) := by
  have hT_ne : T ≠ 0 := ne_of_gt hT
  have hderiv_val : HasDerivAt (fun eps : ℝ ↦ (3 : ℝ) / (2 * (T + eps) ^ 3))
      (-(9 / (2 * T ^ 4))) 0 := by
    have hadd : HasDerivAt (fun eps : ℝ ↦ T + eps) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add T
    have hpow : HasDerivAt (fun eps : ℝ ↦ (T + eps) ^ 3) (3 * T ^ 2) 0 := by
      simpa using hadd.fun_pow 3
    have hden : HasDerivAt (fun eps : ℝ ↦ 2 * (T + eps) ^ 3) (6 * T ^ 2) 0 := by
      convert hpow.const_mul 2 using 1
      ring
    have hden0 : 2 * (T + (0 : ℝ)) ^ 3 ≠ 0 := by
      simp only [add_zero]
      positivity
    have hinv := hden.inv hden0
    have hmul := hinv.const_mul (3 : ℝ)
    have heq_fn : (fun eps : ℝ ↦ (3 : ℝ) / (2 * (T + eps) ^ 3)) =
        fun eps ↦ 3 * (2 * (T + eps) ^ 3)⁻¹ := by
      ext eps
      rw [div_eq_mul_inv]
    rw [heq_fn]
    refine hmul.congr_deriv ?_
    simp only [add_zero]
    field_simp [hT_ne]
    ring
  have hev : (fun eps ↦ constrainedAction 0 0 (T + eps) (x0 (T + eps))) =ᶠ[𝓝 (0 : ℝ)]
      (fun eps ↦ (3 : ℝ) / (2 * (T + eps) ^ 3)) := by
    have hpos : ∀ᶠ eps in 𝓝 (0 : ℝ), 0 < T + eps := by
      have hcont : Continuous (fun eps : ℝ ↦ T + eps) := continuous_const.add continuous_id
      exact hcont.continuousAt.eventually (Ioi_mem_nhds (by simpa using hT))
    filter_upwards [hpos] with eps heps
    rw [constrainedAction_def, zero_mul, sub_zero, rescaledAction_def,
      integral_accel_sq_x0 (ne_of_gt heps)]
    have hne : T + eps ≠ 0 := ne_of_gt heps
    field_simp [hne]
  have htrue : HasDerivAt (fun eps ↦ constrainedAction 0 0 (T + eps) (x0 (T + eps)))
      (-(9 / (2 * T ^ 4))) 0 := hderiv_val.congr_of_eventuallyEq hev
  have hprod : iteratedDeriv 3 (x0 T) T * deriv (x0 T) T = -(9 / (2 * T ^ 4)) := by
    rw [iteratedDeriv_three_x0, deriv_x0]
    field_simp [hT_ne]
    ring
  have hne : -(iteratedDeriv 3 (x0 T) T * deriv (x0 T) T) ≠ -(9 / (2 * T ^ 4)) := by
    rw [hprod]
    have hpos : (0 : ℝ) < 9 / (2 * T ^ 4) := by positivity
    linarith
  exact ⟨htrue, hprod, hne⟩

end Papers.arxiv_2302_04029
