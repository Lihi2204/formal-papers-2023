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

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Filter.Extr
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.RingTheory.PowerSeries.Basic

import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevBasis
import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevDeriv
import PaperLib.Analysis.OrthogonalPolynomials.Jacobi
import PaperLib.Analysis.OrthogonalPolynomials.JacobiRecurrence
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.Polynomial

/-!
# Vieta-Lucas Polynomials and Shifted Vieta-Lucas Polynomials

This module develops the algebraic and real-analytic theory of Vieta-Lucas polynomials, represented
directly by Mathlib's rescaled Chebyshev polynomials `Polynomial.Chebyshev.C`, together with the
shifted Vieta-Lucas polynomials on `[0, 2]` and their first-derivative orthogonal expansion:

1. **Trigonometric characterization and bounds on `[-2, 2]`**: evaluation via `Real.arccos`,
   uniform bound `|(C ℝ m).eval ζ| ≤ 2` on `[-2, 2]`, and strict growth `2 < (C ℝ m).eval ζ` for
   `1 ≤ m` and `2 < ζ`.
2. **Recurrence, explicit low-degree formulas, degree, and monicity**: natural-index evaluation
   recurrence, closed polynomial forms for `C R 3` through `C R 6`, `natDegree_C`, and
   `monic_C_of_pos`.
3. **Power-basis factorial expansion**: `vietaLucasPowerCoeff`, polynomial and pointwise expansions
   for `1 ≤ m`, and sharpness at `m = 0`.
4. **Weighted orthogonality on `[-2, 2]`**: `vietaLucasWeight`, interval integrability against
   continuous functions, and exact `L²` inner products (`4π`, `2π`, `0`).
5. **Formal and analytic generating functions**: formal `PowerSeries` identity over arbitrary
   commutative rings and convergent series `(2 - ζ t) / (1 - ζ t + t ^ 2)` for `ζ ∈ [-2, 2]` and
   `|t| < 1`.
6. **Second-order differential equation and Rodrigues' formula**: formal polynomial differential
   equation over arbitrary commutative rings, real analytic ODE, smoothness of
   `(4 - x ^ 2) ^ (m - 1 / 2)` on `(-2, 2)`, and Rodrigues' differentiation formula.
7. **Zeros, extrema, and monomial inversion**: `vietaLucasZero`, `roots_C_real`,
   `vietaLucasExtremum`, `isExtrOn_eval_C_vietaLucasExtremum`, `X_pow_eq_sum_C`, and
   `pow_eq_sum_eval_C`.
8. **Shifted Vieta-Lucas polynomials on `[0, 2]` and derivative expansion**: `vietaLucasAlpha`,
   `derivative_C_eq_sum`, `shiftedVietaLucas`, `shiftedVietaLucasWeight`, `[0, 2]` orthogonality,
   and `derivative_shiftedVietaLucas_eq_sum`.

## Main declarations

* Trigonometric characterization and low-degree theory:
  `eval_C_eq_two_mul_cos_arccos`, `abs_eval_C_le_two`, `two_lt_eval_C_of_two_lt`,
  `eval_C_add_two_nat`, `C_three`, `C_four`, `C_five`, `C_six`,
  `monic_C_of_pos`, `natDegree_C`.
* Power-basis expansion:
  `vietaLucasPowerCoeff`, `vietaLucasPowerCoeff_def`, `vietaLucasPowerCoeff_zero_left`,
  `vietaLucasPowerCoeff_zero_right`, `C_eq_sum_vietaLucasPowerCoeff`,
  `eval_C_eq_sum_vietaLucasPowerCoeff`, `sum_vietaLucasPowerCoeff_zero_ne_C_zero`,
  `vietaLucasPowerCoeff_zero_ne_eval_C_zero`.
* Weighted orthogonality, generating function, ODE, and Rodrigues' formula:
  `vietaLucasWeight`, `vietaLucasWeight_def`,
  `intervalIntegrable_vietaLucasWeight_mul_contOn`,
  `intervalIntegrable_eval_C_mul_eval_C_vietaLucasWeight`,
  `integral_eval_C_mul_eval_C_vietaLucasWeight`,
  `integral_eval_C_mul_eval_C_vietaLucasWeight_zero`,
  `integral_eval_C_mul_eval_C_vietaLucasWeight_self_of_ne_zero`,
  `integral_eval_C_mul_eval_C_vietaLucasWeight_of_ne`,
  `mul_mk_eval_C_eq`, `one_sub_mul_add_sq_pos`, `hasSum_eval_C_mul_pow`, `tsum_eval_C_mul_pow`,
  `four_sub_X_sq_mul_iterate_derivative_two_C`, `vietaLucas_ode_real`,
  `contDiffOn_four_sub_sq_rpow`, `eval_C_eq_rodrigues`.
* Zeros, extrema, and monomial inversion:
  `vietaLucasZero`, `vietaLucasZero_def`, `eval_C_vietaLucasZero`, `roots_C_real`,
  `vietaLucasExtremum`, `vietaLucasExtremum_def`, `eval_C_vietaLucasExtremum`,
  `isExtrOn_eval_C_vietaLucasExtremum`, `X_pow_eq_sum_C`, `pow_eq_sum_eval_C`.
* Shifted Vieta-Lucas polynomials and derivative expansion:
  `vietaLucasAlpha`, `vietaLucasAlpha_def`, `vietaLucasAlpha_zero`, `vietaLucasAlpha_succ`,
  `vietaLucasAlpha_pos`, `derivative_C_eq_sum`, `shiftedVietaLucas`, `shiftedVietaLucas_def`,
  `shiftedVietaLucas_zero`, `shiftedVietaLucas_one`, `shiftedVietaLucas_add_two`,
  `eval_shiftedVietaLucas`, `shiftedVietaLucasWeight`, `shiftedVietaLucasWeight_def`,
  `intervalIntegrable_shiftedVietaLucasWeight_mul_contOn`,
  `intervalIntegrable_eval_shiftedVietaLucas_mul_weight`,
  `integral_eval_shiftedVietaLucas_mul_weight`, `derivative_shiftedVietaLucas_eq_sum`,
  `derivative_shiftedVietaLucas_eq_sum_of_lt`,
  `integral_derivative_shiftedVietaLucas_mul_of_le`,
  `sum_unbounded_ne_derivative_shiftedVietaLucas`.

## Source correspondence

* `arXiv:2306.16876v2` (`main.tex`):
  - Section 2 (`\label{sec2}`, lines 112–279):
    - Definition 2.1 (lines 114–122): `eval_C_eq_two_mul_cos_arccos`,
      `abs_eval_C_le_two`, `two_lt_eval_C_of_two_lt`.
    - Proposition 2.1 (`\label{p2.1}`, lines 123–130, 141–151):
      `eval_C_add_two_nat`, `C_three`, `C_four`, `C_five`, `C_six`,
      `monic_C_of_pos`, `natDegree_C`.
    - Proposition 2.2 (`\label{p2.2}`, `\label{eq2.2 1}`, lines 132–139):
      `vietaLucasPowerCoeff`, `C_eq_sum_vietaLucasPowerCoeff`,
      `eval_C_eq_sum_vietaLucasPowerCoeff`, `sum_vietaLucasPowerCoeff_zero_ne_C_zero`,
      `vietaLucasPowerCoeff_zero_ne_eval_C_zero`.
    - Proposition 2.3 (lines 153–163): `vietaLucasWeight`,
      `intervalIntegrable_vietaLucasWeight_mul_contOn`,
      `intervalIntegrable_eval_C_mul_eval_C_vietaLucasWeight`,
      `integral_eval_C_mul_eval_C_vietaLucasWeight`.
    - Proposition 2.4 (lines 164–187): `mul_mk_eval_C_eq`, `one_sub_mul_add_sq_pos`,
      `hasSum_eval_C_mul_pow`, `tsum_eval_C_mul_pow`.
    - Proposition 2.5 (`\label{p2.4}`, `\label{2a}`, lines 189–194):
      `four_sub_X_sq_mul_iterate_derivative_two_C`, `vietaLucas_ode_real`.
    - Theorem 2.1 (`\label{eq2.1}`, lines 197–248):
      `contDiffOn_four_sub_sq_rpow`, `eval_C_eq_rodrigues`.
    - Remark 2.1 (`\label{remark1}`, lines 250–253):
      `vietaLucasZero`, `eval_C_vietaLucasZero`, `roots_C_real`, `vietaLucasExtremum`,
      `eval_C_vietaLucasExtremum`, `isExtrOn_eval_C_vietaLucasExtremum`.
    - Proposition 2.6 (lines 255–278): `X_pow_eq_sum_C`, `pow_eq_sum_eval_C`.
  - Section 3 (`\label{sec3}`, lines 280–305) and Section 5 (`\label{6d}`, line 416):
    `vietaLucasAlpha`, `derivative_C_eq_sum`, `shiftedVietaLucas`, `shiftedVietaLucas_add_two`,
    `shiftedVietaLucasWeight`, `integral_eval_shiftedVietaLucas_mul_weight`,
    `derivative_shiftedVietaLucas_eq_sum`, `derivative_shiftedVietaLucas_eq_sum_of_lt`,
    `integral_derivative_shiftedVietaLucas_mul_of_le`,
    `sum_unbounded_ne_derivative_shiftedVietaLucas`.
-/

@[expose] public section

open scoped Polynomial

namespace Papers.arxiv_2306_16876

/-! ### Part 1: Vieta-Lucas Polynomials (`Polynomial.Chebyshev.C`) -/

section VietaLucasPolynomials

open Polynomial.Chebyshev

section Trigonometric

private lemma eval_C_real_eq_two_mul_eval_T (m : ℤ) (ζ : ℝ) :
    (C ℝ m).eval ζ = 2 * (T ℝ m).eval (ζ / 2) := by
  have h := congr_arg (Polynomial.eval ζ) (C_eq_two_mul_T_comp_half_mul_X ℝ m)
  simpa [div_eq_inv_mul, invOf_eq_inv] using h

/-- On `[-2, 2]`, the `m`-th Vieta-Lucas polynomial `C ℝ m` evaluates to
`2 * cos (m * arccos (ζ / 2))`. -/
theorem eval_C_eq_two_mul_cos_arccos (m : ℕ) {ζ : ℝ} (hζ : ζ ∈ Set.Icc (-2) 2) :
    (C ℝ m).eval ζ = 2 * Real.cos ((m : ℝ) * Real.arccos (ζ / 2)) := by
  have hζ_eq : ζ = 2 * Real.cos (Real.arccos (ζ / 2)) := by
    rw [Real.cos_arccos (by linarith [hζ.1]) (by linarith [hζ.2])]
    ring
  conv_lhs => rw [hζ_eq]
  simp

/-- On `[-2, 2]`, every Vieta-Lucas polynomial `C ℝ m` is bounded in absolute value by `2`. -/
theorem abs_eval_C_le_two (m : ℕ) {ζ : ℝ} (hζ : ζ ∈ Set.Icc (-2) 2) :
    |(C ℝ m).eval ζ| ≤ 2 := by
  rw [eval_C_eq_two_mul_cos_arccos m hζ, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)

/-- Outside `[-2, 2]` to the right (`2 < ζ`), `(C ℝ m).eval ζ` strictly exceeds `2` for every
`1 ≤ m`, witnessing sharpness of the interval `[-2, 2]` in `abs_eval_C_le_two` and
`eval_C_eq_two_mul_cos_arccos`. -/
theorem two_lt_eval_C_of_two_lt {m : ℕ} (hm : 1 ≤ m) {ζ : ℝ} (hζ : 2 < ζ) :
    2 < (C ℝ m).eval ζ := by
  rw [eval_C_real_eq_two_mul_eval_T]
  have hT : 1 < (T ℝ m).eval (ζ / 2) :=
    one_lt_eval_T_real (by omega : (m : ℤ) ≠ 0) (by linarith)
  linarith

end Trigonometric

section RecurrenceAndDegree

/-- Pointwise three-term recurrence for Vieta-Lucas polynomials indexed by natural numbers over
any commutative ring `R`: `C_{m + 2}(ζ) = ζ * C_{m + 1}(ζ) - C_m(ζ)`. -/
theorem eval_C_add_two_nat (R : Type*) [CommRing R] (m : ℕ) (ζ : R) :
    (C R (m + 2)).eval ζ = ζ * (C R (m + 1)).eval ζ - (C R m).eval ζ := by
  simp

/-- Explicit polynomial form of the third Vieta-Lucas polynomial: `C R 3 = X ^ 3 - 3 * X`. -/
theorem C_three (R : Type*) [CommRing R] :
    C R 3 = Polynomial.X ^ 3 - 3 * Polynomial.X := by
  rw [show (3 : ℤ) = 1 + 2 by rfl, C_add_two, show (1 + 1 : ℤ) = 2 by rfl, C_two, C_one]
  ring

/-- Explicit polynomial form of the fourth Vieta-Lucas polynomial:
`C R 4 = X ^ 4 - 4 * X ^ 2 + 2`. -/
theorem C_four (R : Type*) [CommRing R] :
    C R 4 = Polynomial.X ^ 4 - 4 * Polynomial.X ^ 2 + 2 := by
  rw [show (4 : ℤ) = 2 + 2 by rfl, C_add_two, show (2 + 1 : ℤ) = 3 by rfl, C_three, C_two]
  ring

/-- Explicit polynomial form of the fifth Vieta-Lucas polynomial:
`C R 5 = X ^ 5 - 5 * X ^ 3 + 5 * X`. -/
theorem C_five (R : Type*) [CommRing R] :
    C R 5 = Polynomial.X ^ 5 - 5 * Polynomial.X ^ 3 + 5 * Polynomial.X := by
  rw [show (5 : ℤ) = 3 + 2 by rfl, C_add_two, show (3 + 1 : ℤ) = 4 by rfl, C_four, C_three]
  ring

/-- Explicit polynomial form of the sixth Vieta-Lucas polynomial:
`C R 6 = X ^ 6 - 6 * X ^ 4 + 9 * Polynomial.X ^ 2 - 2`. -/
theorem C_six (R : Type*) [CommRing R] :
    C R 6 = Polynomial.X ^ 6 - 6 * Polynomial.X ^ 4 + 9 * Polynomial.X ^ 2 - 2 := by
  rw [show (6 : ℤ) = 4 + 2 by rfl, C_add_two, show (4 + 1 : ℤ) = 5 by rfl, C_five, C_four]
  ring

private lemma monic_and_natDegree_C_nontrivial {R : Type*} [CommRing R] [Nontrivial R] :
    ∀ m : ℕ, (C R m).natDegree = m ∧ (1 ≤ m → (C R m).Monic) := by
  intro m
  induction m using Nat.twoStepInduction with
  | zero =>
    refine ⟨?_, fun h ↦ by omega⟩
    rw [Nat.cast_zero, C_zero, ← Polynomial.C_ofNat, Polynomial.natDegree_C]
  | one =>
    simp
  | more k ih0 ih1 =>
    have hstep : C R (k + 2 : ℕ) = Polynomial.X * C R (k + 1 : ℕ) - C R k := by
      simp
    have hm1 : (C R (k + 1 : ℕ)).Monic := ih1.2 (by omega)
    have hXm_monic : (Polynomial.X * C R (k + 1 : ℕ)).Monic := Polynomial.monic_X.mul hm1
    have hXm_ndeg : (Polynomial.X * C R (k + 1 : ℕ)).natDegree = k + 2 := by
      rw [Polynomial.monic_X.natDegree_mul hm1, Polynomial.natDegree_X, ih1.1, add_comm]
    have hdeg_lt : (C R k).degree < (Polynomial.X * C R (k + 1 : ℕ)).degree := by
      rw [Polynomial.degree_eq_natDegree (Polynomial.Monic.ne_zero hXm_monic), hXm_ndeg]
      exact (Polynomial.degree_le_natDegree).trans_lt (by rw [ih0.1]; exact_mod_cast (by omega))
    have hmonic : (C R (k + 2 : ℕ)).Monic := by
      rw [hstep]
      exact hXm_monic.sub_of_left hdeg_lt
    have hndeg : (C R (k + 2 : ℕ)).natDegree = k + 2 := by
      rw [hstep, Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
      · exact hXm_ndeg
      · rw [ih0.1, hXm_ndeg]; omega
    exact ⟨hndeg, fun _ ↦ hmonic⟩

/-- Over any nontrivial commutative ring `R`, the `m`-th Vieta-Lucas polynomial `C R m` is monic
whenever `1 ≤ m`. -/
theorem monic_C_of_pos {R : Type*} [CommRing R] [Nontrivial R] {m : ℕ} (hm : 1 ≤ m) :
    (C R m).Monic :=
  (monic_and_natDegree_C_nontrivial m).2 hm

/-- Over any nontrivial commutative ring `R`, `C R m` has natural degree `m` for every `m : ℕ`. -/
@[simp]
theorem natDegree_C {R : Type*} [CommRing R] [Nontrivial R] (m : ℕ) :
    (C R m).natDegree = m :=
  (monic_and_natDegree_C_nontrivial m).1

end RecurrenceAndDegree

section PowerBasisExpansion

/-- Explicit coefficient `(-1)^i * (m * (m - i - 1)!) / (i! * (m - 2*i)!)` of `X ^ (m - 2 * i)`
in the power-basis expansion of the `m`-th Vieta-Lucas polynomial `C ℝ m` for `1 ≤ m`. -/
noncomputable def vietaLucasPowerCoeff (m i : ℕ) : ℝ :=
  (-1 : ℝ) ^ i *
    (((m * (m - i - 1).factorial : ℕ) : ℝ) / (((i.factorial * (m - 2 * i).factorial : ℕ) : ℝ)))

/-- Definitional unfolding of `vietaLucasPowerCoeff`. -/
theorem vietaLucasPowerCoeff_def (m i : ℕ) :
    vietaLucasPowerCoeff m i =
      (-1 : ℝ) ^ i *
        (((m * (m - i - 1).factorial : ℕ) : ℝ) /
          (((i.factorial * (m - 2 * i).factorial : ℕ) : ℝ))) :=
  rfl

@[simp, grind =]
theorem vietaLucasPowerCoeff_zero_left (i : ℕ) : vietaLucasPowerCoeff 0 i = 0 := by
  simp [vietaLucasPowerCoeff_def]

/-- For every `1 ≤ m`, the leading (`i = 0`) power-basis coefficient of `C ℝ m` equals `1`. -/
@[simp]
theorem vietaLucasPowerCoeff_zero_right {m : ℕ} (hm : 1 ≤ m) :
    vietaLucasPowerCoeff m 0 = 1 := by
  rw [vietaLucasPowerCoeff_def]
  have hfac : m * (m - 1).factorial = m.factorial := by
    cases m with
    | zero => omega
    | succ k => simp [Nat.factorial_succ]
  simp only [pow_zero, one_mul, Nat.sub_zero, hfac, Nat.factorial_zero]
  exact div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))

/-- Explicit polynomial power-basis expansion of the `m`-th Vieta-Lucas polynomial `C ℝ m` for
every `1 ≤ m`. -/
theorem C_eq_sum_vietaLucasPowerCoeff {m : ℕ} (hm : 1 ≤ m) :
    C ℝ m = ∑ i ∈ Finset.range (m / 2 + 1),
      Polynomial.C (vietaLucasPowerCoeff m i) * Polynomial.X ^ (m - 2 * i) := by
  rw [C_eq_two_mul_T_comp_half_mul_X ℝ m, T_eq_mul_sum_factorial hm]
  have hcomp_two : (2 * Polynomial.X : ℝ[X]).comp (Polynomial.C ⅟2 * Polynomial.X) =
      Polynomial.X := by
    rw [← Polynomial.C_ofNat, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
      ← mul_assoc, ← Polynomial.C_mul, mul_invOf_self', map_one, one_mul]
  rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.sum_comp, ← mul_assoc,
    ← Polynomial.C_ofNat (n := 2), ← Polynomial.C_mul, mul_div_cancel₀ _ two_ne_zero,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.C_ofNat, hcomp_two,
    ← mul_assoc, ← Polynomial.C_mul, vietaLucasPowerCoeff_def]
  congr 2
  push_cast
  ring

/-- Pointwise factorial power-basis expansion of `(C ℝ m).eval ζ` for every `1 ≤ m` and `ζ : ℝ`. -/
theorem eval_C_eq_sum_vietaLucasPowerCoeff {m : ℕ} (hm : 1 ≤ m) (ζ : ℝ) :
    (C ℝ m).eval ζ = ∑ i ∈ Finset.range (m / 2 + 1),
      (-1 : ℝ) ^ i *
        (((m * (m - i - 1).factorial : ℕ) : ℝ) /
          (((i.factorial * (m - 2 * i).factorial : ℕ) : ℝ))) *
        ζ ^ (m - 2 * i) := by
  have h := congr_arg (Polynomial.eval ζ) (C_eq_sum_vietaLucasPowerCoeff hm)
  rw [Polynomial.eval_finsetSum] at h
  refine h.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  simp [vietaLucasPowerCoeff_def]

/-- Sharpness witness at `m = 0`: the power-basis sum vanishes at `m = 0`, whereas `C ℝ 0 = 2`. -/
theorem sum_vietaLucasPowerCoeff_zero_ne_C_zero :
    (∑ i ∈ Finset.range (0 / 2 + 1),
      Polynomial.C (vietaLucasPowerCoeff 0 i) * Polynomial.X ^ (0 - 2 * i)) ≠ C ℝ 0 := by
  simp

/-- Pointwise sharpness witness at `m = 0`: `vietaLucasPowerCoeff 0 0 = 0`, whereas
`(C ℝ 0).eval ζ = 2`, showing the hypothesis `1 ≤ m` in `eval_C_eq_sum_vietaLucasPowerCoeff`
is essential. -/
theorem vietaLucasPowerCoeff_zero_ne_eval_C_zero (ζ : ℝ) :
    vietaLucasPowerCoeff 0 0 ≠ (C ℝ 0).eval ζ := by
  simp

end PowerBasisExpansion

section Orthogonality

open MeasureTheory

/-- Weight function `w(ζ) = 1 / √(4 - ζ ^ 2)` for Vieta-Lucas polynomials on `[-2, 2]`. -/
noncomputable def vietaLucasWeight (ζ : ℝ) : ℝ :=
  1 / √(4 - ζ ^ 2)

/-- Definitional unfolding of `vietaLucasWeight`. -/
theorem vietaLucasWeight_def (ζ : ℝ) :
    vietaLucasWeight ζ = 1 / √(4 - ζ ^ 2) :=
  rfl

@[simp]
theorem vietaLucasWeight_neg (ζ : ℝ) : vietaLucasWeight (-ζ) = vietaLucasWeight ζ := by
  simp [vietaLucasWeight_def]

private lemma vietaLucasWeight_eq_half_sqrt_inv (ζ : ℝ) :
    vietaLucasWeight ζ = (1 / 2 : ℝ) * √(1 - ((1 / 2 : ℝ) * ζ) ^ 2)⁻¹ := by
  rw [vietaLucasWeight_def,
    show 4 - ζ ^ 2 = (4 : ℝ) * (1 - ((1 / 2 : ℝ) * ζ) ^ 2) by ring,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
    show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
    one_div, mul_inv, ← one_div, Real.sqrt_inv]

private lemma intervalIntegrable_vietaLucasWeight :
    IntervalIntegrable vietaLucasWeight volume (-2) 2 := by
  have hcomp : IntervalIntegrable (fun ζ : ℝ ↦ √(1 - ((1 / 2 : ℝ) * ζ) ^ 2)⁻¹) volume (-2) 2 := by
    have h := intervalIntegrable_sqrt_one_sub_sq_inv.comp_mul_left (c := (1 / 2 : ℝ))
      eNorm_ne_top eNorm_ne_top
    simpa [show (-1 : ℝ) / (1 / 2) = -2 by norm_num,
      show (1 : ℝ) / (1 / 2) = 2 by norm_num] using h
  exact (hcomp.const_mul (1 / 2 : ℝ)).congr fun ζ _ ↦ (vietaLucasWeight_eq_half_sqrt_inv ζ).symm

/-- Every function `f` continuous on `[-2, 2]` is interval-integrable on `(-2)..2` against
`vietaLucasWeight`. -/
theorem intervalIntegrable_vietaLucasWeight_mul_contOn {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (-2) 2)) :
    IntervalIntegrable (fun ζ ↦ f ζ * vietaLucasWeight ζ) volume (-2) 2 := by
  have hf' : ContinuousOn f (Set.uIcc (-2) 2) := by
    rwa [Set.uIcc_of_le (by norm_num : (-2 : ℝ) ≤ 2)]
  exact intervalIntegrable_vietaLucasWeight.continuousOn_mul hf'

/-- For all degrees `n, m : ℕ`, `(C ℝ n).eval ζ * (C ℝ m).eval ζ * vietaLucasWeight ζ` is
interval-integrable on `(-2)..2`. -/
theorem intervalIntegrable_eval_C_mul_eval_C_vietaLucasWeight (n m : ℕ) :
    IntervalIntegrable (fun ζ ↦ (C ℝ n).eval ζ * (C ℝ m).eval ζ * vietaLucasWeight ζ)
      volume (-2) 2 :=
  intervalIntegrable_vietaLucasWeight_mul_contOn
    (((C ℝ n).continuous.mul (C ℝ m).continuous).continuousOn)

/-- Weighted `L²([-2, 2])` orthogonality and squared norms of Vieta-Lucas polynomials against
`vietaLucasWeight`: `4π` for `n = m = 0`, `2π` for `n = m ≠ 0`, and `0` for `n ≠ m`. -/
theorem integral_eval_C_mul_eval_C_vietaLucasWeight (n m : ℕ) :
    ∫ ζ in (-2 : ℝ)..2, (C ℝ n).eval ζ * (C ℝ m).eval ζ * vietaLucasWeight ζ =
      if n = m then (if n = 0 then 4 * Real.pi else 2 * Real.pi) else 0 := by
  have hfun : (fun ζ : ℝ ↦ (C ℝ n).eval ζ * (C ℝ m).eval ζ * vietaLucasWeight ζ) =
      fun ζ : ℝ ↦ 2 * ((fun x : ℝ ↦ (T ℝ n).eval x * (T ℝ m).eval x * √(1 - x ^ 2)⁻¹)
        ((1 / 2 : ℝ) * ζ)) := by
    ext ζ
    rw [eval_C_real_eq_two_mul_eval_T, eval_C_real_eq_two_mul_eval_T,
      vietaLucasWeight_eq_half_sqrt_inv, show ζ / 2 = (1 / 2 : ℝ) * ζ by ring]
    ring
  rw [hfun, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left
      (fun x : ℝ ↦ (T ℝ n).eval x * (T ℝ m).eval x * √(1 - x ^ 2)⁻¹)
      (by norm_num : (1 / 2 : ℝ) ≠ 0)]
  simp only [show (1 / 2 : ℝ) * (-2) = -1 by norm_num, show (1 / 2 : ℝ) * 2 = 1 by norm_num,
    smul_eq_mul, ← integral_measureT]
  by_cases hnm : n = m
  · subst hnm
    by_cases hn0 : n = 0
    · subst hn0
      rw [ite_eq_left rfl, ite_eq_left rfl, Nat.cast_zero,
        integral_eval_T_real_mul_self_measureT_zero]
      ring
    · rw [ite_eq_left rfl, ite_eq_right hn0, integral_T_real_mul_self_measureT_of_ne_zero hn0]
      ring
  · rw [ite_eq_right hnm, integral_eval_T_real_mul_eval_T_real_measureT_of_ne hnm]
    ring

/-- Weighted squared norm of `C ℝ 0` on `[-2, 2]`: `∫_{-2}^2 C_0(ζ)^2 w(ζ) dζ = 4π`. -/
theorem integral_eval_C_mul_eval_C_vietaLucasWeight_zero :
    ∫ ζ in (-2 : ℝ)..2, (C ℝ 0).eval ζ * (C ℝ 0).eval ζ * vietaLucasWeight ζ = 4 * Real.pi := by
  simpa using integral_eval_C_mul_eval_C_vietaLucasWeight 0 0

/-- Weighted squared norm of `C ℝ n` on `[-2, 2]` for `n ≠ 0`:
`∫_{-2}^2 C_n(ζ)^2 w(ζ) dζ = 2π`. -/
theorem integral_eval_C_mul_eval_C_vietaLucasWeight_self_of_ne_zero {n : ℕ} (hn : n ≠ 0) :
    ∫ ζ in (-2 : ℝ)..2, (C ℝ n).eval ζ * (C ℝ n).eval ζ * vietaLucasWeight ζ = 2 * Real.pi := by
  rw [integral_eval_C_mul_eval_C_vietaLucasWeight]
  simp [hn]

/-- Weighted orthogonality of distinct Vieta-Lucas polynomials on `[-2, 2]`:
`∫_{-2}^2 C_n(ζ) C_m(ζ) w(ζ) dζ = 0` whenever `n ≠ m`. -/
theorem integral_eval_C_mul_eval_C_vietaLucasWeight_of_ne {n m : ℕ} (h : n ≠ m) :
    ∫ ζ in (-2 : ℝ)..2, (C ℝ n).eval ζ * (C ℝ m).eval ζ * vietaLucasWeight ζ = 0 := by
  rw [integral_eval_C_mul_eval_C_vietaLucasWeight]
  simp [h]

end Orthogonality

section GeneratingFunction

/-- Formal power-series generating function identity for Vieta-Lucas polynomials over any
commutative ring `R`:
`(1 - C ζ * X + X ^ 2) * ∑_{m ≥ 0} C_m(ζ) X ^ m = 2 - C ζ * X`. -/
theorem mul_mk_eval_C_eq {R : Type*} [CommRing R] (ζ : R) :
    (1 - PowerSeries.C ζ * PowerSeries.X + PowerSeries.X ^ 2) *
        PowerSeries.mk (fun m ↦ (C R m).eval ζ) =
      PowerSeries.C 2 - PowerSeries.C ζ * PowerSeries.X := by
  set F : PowerSeries R := PowerSeries.mk (fun m ↦ (C R m).eval ζ)
  ext n
  have hexp : (1 - PowerSeries.C ζ * PowerSeries.X + PowerSeries.X ^ 2) * F =
      F - PowerSeries.C ζ * (PowerSeries.X * F) + PowerSeries.X ^ 2 * F := by ring
  rw [hexp, map_add, map_sub, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
  rcases n with _ | _ | k
  · simp [F]
  · change PowerSeries.coeff 1 F - ζ * PowerSeries.coeff 1 (PowerSeries.X * F) +
        PowerSeries.coeff 1 (PowerSeries.X ^ 2 * F) =
      PowerSeries.coeff 1 (PowerSeries.C 2) - ζ * PowerSeries.coeff 1 PowerSeries.X
    have hX2_one : PowerSeries.coeff 1 (PowerSeries.X ^ 2 * F) = 0 := by
      rw [PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega)]
    have hX1_one : PowerSeries.coeff 1 (PowerSeries.X * F) = PowerSeries.coeff 0 F :=
      PowerSeries.coeff_succ_X_mul 0 F
    have hC1 : PowerSeries.coeff 1 (PowerSeries.C (2 : R)) = 0 :=
      PowerSeries.coeff_C_of_ne_zero (by omega)
    rw [hX2_one, hX1_one, hC1, PowerSeries.coeff_one_X]
    simp only [F, PowerSeries.coeff_mk, Nat.cast_zero, Nat.cast_one, C_zero, C_one,
      Polynomial.eval_ofNat, Polynomial.eval_X]
    ring
  · have hX1 : PowerSeries.coeff (k + 2) (PowerSeries.X * F) = PowerSeries.coeff (k + 1) F :=
      PowerSeries.coeff_succ_X_mul (k + 1) F
    have hX2 : PowerSeries.coeff (k + 2) (PowerSeries.X ^ 2 * F) = PowerSeries.coeff k F := by
      simp
    have hR1 : PowerSeries.coeff (k + 2) (PowerSeries.C (2 : R)) = 0 :=
      PowerSeries.coeff_C_of_ne_zero (by omega)
    have hR2 : PowerSeries.coeff (k + 2) (PowerSeries.X : PowerSeries R) = 0 := by
      rw [PowerSeries.coeff_X, ite_eq_right (by omega)]
    rw [hX1, hX2, hR1, hR2]
    simp only [F, PowerSeries.coeff_mk, mul_zero, sub_zero]
    rw [show ((k + 1 + 1 : ℕ) : ℤ) = (k : ℤ) + 2 by omega, Nat.cast_add, Nat.cast_one,
      C_add_two, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X]
    ring

/-- Strict positivity of the Vieta-Lucas generating denominator `1 - ζ * t + t ^ 2` for
`ζ ∈ [-2, 2]` and `|t| < 1`. -/
theorem one_sub_mul_add_sq_pos {ζ t : ℝ} (hζ : ζ ∈ Set.Icc (-2) 2) (ht : |t| < 1) :
    0 < 1 - ζ * t + t ^ 2 := by
  have hζt : ζ * t ≤ 2 * |t| :=
    (le_abs_self _).trans <| by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (abs_le.mpr hζ) (abs_nonneg t)
  have hsq : (1 - |t|) ^ 2 = 1 - 2 * |t| + t ^ 2 := by
    rw [sub_sq, sq_abs]
    ring
  nlinarith [sq_pos_of_pos (sub_pos.mpr ht)]

/-- Convergent generating function for Vieta-Lucas polynomials on `[-2, 2]` for `|t| < 1`:
`HasSum (fun m ↦ (C ℝ m).eval ζ * t ^ m) ((2 - ζ * t) / (1 - ζ * t + t ^ 2))`. -/
theorem hasSum_eval_C_mul_pow {ζ t : ℝ} (hζ : ζ ∈ Set.Icc (-2) 2) (ht : |t| < 1) :
    HasSum (fun m : ℕ ↦ (C ℝ m).eval ζ * t ^ m) ((2 - ζ * t) / (1 - ζ * t + t ^ 2)) := by
  have hsum : Summable (fun m : ℕ ↦ (C ℝ m).eval ζ * t ^ m) :=
    Summable.of_norm_bounded ((summable_geometric_of_lt_one (abs_nonneg t) ht).mul_left 2)
      fun m ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_pow]
        exact mul_le_mul_of_nonneg_right (abs_eval_C_le_two m hζ) (by positivity)
  set S := ∑' m : ℕ, (C ℝ m).eval ζ * t ^ m
  have h0 : HasSum (fun m : ℕ ↦ (C ℝ m).eval ζ * t ^ m) S := hsum.hasSum
  have h1 : HasSum (fun m : ℕ ↦ (C ℝ (m + 1)).eval ζ * t ^ (m + 1)) (S - 2) := by
    simpa using (hasSum_nat_add_iff' 1).mpr h0
  have h2 : HasSum (fun m : ℕ ↦ (C ℝ (m + 2)).eval ζ * t ^ (m + 2)) (S - (2 + ζ * t)) := by
    have h2' := (hasSum_nat_add_iff' 2).mpr h0
    simpa [Finset.sum_range_succ] using h2'
  have hrec : HasSum (fun m : ℕ ↦ (C ℝ (m + 2)).eval ζ * t ^ (m + 2))
      ((ζ * t) * (S - 2) - t ^ 2 * S) := by
    refine ((h1.mul_left (ζ * t)).sub (h0.mul_left (t ^ 2))).congr_fun fun m ↦ ?_
    rw [eval_C_add_two_nat ℝ m ζ]
    ring
  have heq : S - (2 + ζ * t) = (ζ * t) * (S - 2) - t ^ 2 * S := h2.unique hrec
  have hlin : S * (1 - ζ * t + t ^ 2) = 2 - ζ * t := by linear_combination heq
  have hden : 1 - ζ * t + t ^ 2 ≠ 0 := (one_sub_mul_add_sq_pos hζ ht).ne'
  have hS_eq : S = (2 - ζ * t) / (1 - ζ * t + t ^ 2) := eq_div_of_mul_eq hden hlin
  exact hS_eq ▸ h0

/-- Infinite-sum generating function identity for Vieta-Lucas polynomials on `[-2, 2]` for
`|t| < 1`: `∑' m, (C ℝ m).eval ζ * t ^ m = (2 - ζ * t) / (1 - ζ * t + t ^ 2)`. -/
theorem tsum_eval_C_mul_pow {ζ t : ℝ} (hζ : ζ ∈ Set.Icc (-2) 2) (ht : |t| < 1) :
    (∑' m : ℕ, (C ℝ m).eval ζ * t ^ m) = (2 - ζ * t) / (1 - ζ * t + t ^ 2) :=
  (hasSum_eval_C_mul_pow hζ ht).tsum_eq

end GeneratingFunction

section DifferentialEquation

private lemma four_sub_X_sq_mul_iterate_derivative_two_C_rat (m : ℕ) :
    (4 - Polynomial.X ^ 2) * Polynomial.derivative^[2] (C ℚ m) -
      Polynomial.X * Polynomial.derivative (C ℚ m) + (m ^ 2 : ℚ[X]) * C ℚ m = 0 := by
  set P : ℚ[X] := (4 - Polynomial.X ^ 2) * Polynomial.derivative^[2] (C ℚ m) -
    Polynomial.X * Polynomial.derivative (C ℚ m) + (m ^ 2 : ℚ[X]) * C ℚ m
  have hC : (C ℚ m).comp (2 * Polynomial.X) = 2 * T ℚ m := C_comp_two_mul_X ℚ m
  have hd1 : (Polynomial.derivative (C ℚ m)).comp (2 * Polynomial.X) =
      Polynomial.derivative (T ℚ m) := by
    have h := congr_arg Polynomial.derivative hC
    rw [Polynomial.derivative_comp, Polynomial.derivative_mul, Polynomial.derivative_ofNat,
      Polynomial.derivative_X, zero_mul, zero_add, mul_one, ← Polynomial.C_ofNat,
      Polynomial.derivative_C_mul] at h
    have h2 := congr_arg (Polynomial.C (1 / 2 : ℚ) * ·) h
    rw [← mul_assoc, ← mul_assoc, ← Polynomial.C_mul] at h2
    norm_num at h2
    simpa only [Polynomial.C_ofNat] using h2
  have hd2 : 2 * (Polynomial.derivative^[2] (C ℚ m)).comp (2 * Polynomial.X) =
      Polynomial.derivative^[2] (T ℚ m) := by
    have h := congr_arg Polynomial.derivative hd1
    rw [Polynomial.derivative_comp, Polynomial.derivative_mul, Polynomial.derivative_ofNat,
      Polynomial.derivative_X, zero_mul, zero_add, mul_one] at h
    simpa [Function.iterate_succ, Function.iterate_one, Function.comp_apply, mul_comm] using h
  have hT := one_sub_X_sq_mul_derivative_derivative_T_eq_poly_in_T (R := ℚ) m
  have hP_comp : P.comp (2 * Polynomial.X) = 0 := by
    dsimp only [P]
    simp only [Polynomial.add_comp, Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.pow_comp,
      Polynomial.X_comp, Polynomial.ofNat_comp, Polynomial.natCast_comp, Nat.cast_ofNat, hC, hd1]
    have h4 : (4 - (2 * Polynomial.X : ℚ[X]) ^ 2) *
        (Polynomial.derivative^[2] (C ℚ m)).comp (2 * Polynomial.X) =
        2 * (1 - Polynomial.X ^ 2) *
          (2 * (Polynomial.derivative^[2] (C ℚ m)).comp (2 * Polynomial.X)) := by ring
    rw [h4, hd2]
    linear_combination 2 * hT
  have hinv : (P.comp (2 * Polynomial.X)).comp (Polynomial.C (1 / 2 : ℚ) * Polynomial.X) = P := by
    rw [Polynomial.comp_assoc]
    have h2 : (2 * Polynomial.X : ℚ[X]).comp (Polynomial.C (1 / 2 : ℚ) * Polynomial.X) =
        Polynomial.X := by
      rw [← Polynomial.C_ofNat, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
        ← mul_assoc, ← Polynomial.C_mul]
      norm_num
    rw [h2, Polynomial.comp_X]
  rw [← hinv, hP_comp, Polynomial.zero_comp]

private lemma four_sub_X_sq_mul_iterate_derivative_two_C_int (m : ℕ) :
    (4 - Polynomial.X ^ 2) * Polynomial.derivative^[2] (C ℤ m) -
      Polynomial.X * Polynomial.derivative (C ℤ m) + (m ^ 2 : ℤ[X]) * C ℤ m = 0 := by
  apply Polynomial.map_injective (algebraMap ℤ ℚ) Int.cast_injective
  have hq := four_sub_X_sq_mul_iterate_derivative_two_C_rat m
  simpa [Function.iterate_succ, Function.iterate_one, Function.comp_apply,
    ← Polynomial.derivative_map] using hq

/-- Formal Vieta-Lucas second-order differential equation over any commutative ring `R`:
`(4 - X ^ 2) * C_m'' - X * C_m' + m ^ 2 * C_m = 0`. -/
theorem four_sub_X_sq_mul_iterate_derivative_two_C (R : Type*) [CommRing R] (m : ℕ) :
    (4 - Polynomial.X ^ 2) * Polynomial.derivative^[2] (C R m) -
      Polynomial.X * Polynomial.derivative (C R m) + (m ^ 2 : R[X]) * C R m = 0 := by
  have hz := congr_arg (Polynomial.map (Int.castRingHom R))
    (four_sub_X_sq_mul_iterate_derivative_two_C_int m)
  simpa [Function.iterate_succ, Function.iterate_one, Function.comp_apply,
    ← Polynomial.derivative_map] using hz

/-- Pointwise real-analytic Vieta-Lucas differential equation:
`(4 - ζ ^ 2) * d²/dζ² C_m(ζ) - ζ * d/dζ C_m(ζ) + m ^ 2 * C_m(ζ) = 0`. -/
theorem vietaLucas_ode_real (m : ℕ) (ζ : ℝ) :
    (4 - ζ ^ 2) * iteratedDeriv 2 (fun x : ℝ ↦ (C ℝ m).eval x) ζ -
      ζ * deriv (fun x : ℝ ↦ (C ℝ m).eval x) ζ + (m : ℝ) ^ 2 * (C ℝ m).eval ζ = 0 := by
  rw [Polynomial.iteratedDeriv_eval (C ℝ m) 2 ζ, Polynomial.deriv]
  have h := congr_arg (Polynomial.eval ζ) (four_sub_X_sq_mul_iterate_derivative_two_C ℝ m)
  simpa using h

end DifferentialEquation

section Rodrigues

private lemma ringChoose_sub_half_self (m : ℕ) :
    Ring.choose ((m : ℝ) - 1 / 2) m =
      ((2 * m).factorial : ℝ) / ((4 : ℝ) ^ m * (m.factorial : ℝ) ^ 2) := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hstep := Ring.choose_smul_choose (((k + 1 : ℕ) : ℝ) - 1 / 2) (show 1 ≤ k + 1 by omega)
    rw [Nat.choose_one_right, nsmul_eq_mul, Ring.choose_one_right, Nat.add_sub_cancel,
      Nat.cast_one,
      show ((k + 1 : ℕ) : ℝ) - 1 / 2 - 1 = (k : ℝ) - 1 / 2 by push_cast; ring] at hstep
    have hstep' : ((k + 1 : ℕ) : ℝ) * Ring.choose (((k + 1 : ℕ) : ℝ) - 1 / 2) (k + 1) =
        (((k + 1 : ℕ) : ℝ) - 1 / 2) * Ring.choose ((k : ℝ) - 1 / 2) k := by
      exact_mod_cast hstep
    have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h4_ne : (4 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
    have hf_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hf2 : ((2 * (k + 1)).factorial : ℝ) =
        ((2 * k + 2 : ℕ) : ℝ) * ((2 * k + 1 : ℕ) : ℝ) * ((2 * k).factorial : ℝ) := by
      rw [show 2 * (k + 1) = 2 * k + 2 by omega, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    have hf1 : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [ih] at hstep'
    apply mul_left_cancel₀ hk1_ne
    rw [hstep', hf2, hf1, pow_succ (4 : ℝ)]
    field_simp [hk1_ne, h4_ne, hf_ne]
    push_cast
    ring

private lemma T_real_eq_C_mul_jacobiPoly (m : ℕ) :
    T ℝ m = Polynomial.C (((4 : ℝ) ^ m * (m.factorial : ℝ) ^ 2) / ((2 * m).factorial : ℝ)) *
      Polynomial.jacobiPoly ℝ (-1 / 2) (-1 / 2) m := by
  have hT_ode := one_sub_X_sq_mul_derivative_derivative_T_eq_poly_in_T (R := ℝ) m
  rw [Function.iterate_succ_apply', Function.iterate_one] at hT_ode
  have hode : (1 - Polynomial.X ^ 2) * (T ℝ m).derivative.derivative +
      (Polynomial.C ((-1 / 2 : ℝ) - (-1 / 2)) -
        Polynomial.C ((-1 / 2 : ℝ) + (-1 / 2) + 2) * Polynomial.X) * (T ℝ m).derivative +
      Polynomial.C ((m : ℝ) * ((m : ℝ) + (-1 / 2) + (-1 / 2) + 1)) * T ℝ m = 0 := by
    have hcoef1 : ((-1 / 2 : ℝ) - (-1 / 2)) = 0 := by norm_num
    have hcoef2 : ((-1 / 2 : ℝ) + (-1 / 2) + 2) = 1 := by norm_num
    have hcoef3 : (m : ℝ) * ((m : ℝ) + (-1 / 2) + (-1 / 2) + 1) = (m : ℝ) ^ 2 := by ring
    rw [hcoef1, hcoef2, hcoef3, map_zero, map_one, zero_sub, one_mul, neg_mul, Polynomial.C_pow,
      Polynomial.C_eq_natCast]
    linear_combination hT_ode
  have hreg : ∀ k < m, (k : ℝ) + (m : ℝ) + (-1 / 2) + (-1 / 2) + 1 ≠ 0 := fun k hk ↦ by
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  have hndeg : (T ℝ m).natDegree ≤ m := by
    rw [natDegree_T, Int.natAbs_natCast]
  have hmul := Polynomial.eq_C_mul_jacobiPoly_of_ode (-1 / 2 : ℝ) (-1 / 2 : ℝ) m hreg hndeg hode
  have hev := congr_arg (Polynomial.eval (1 : ℝ)) hmul
  rw [T_eval_one, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_one_jacobiPoly,
    show (-1 / 2 : ℝ) + (m : ℝ) = (m : ℝ) - 1 / 2 by ring, ringChoose_sub_half_self m] at hev
  have hf2_ne : ((2 * m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (2 * m).factorial_ne_zero
  have h4_ne : (4 : ℝ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
  have hf_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hc_eq : (T ℝ m).coeff m / (Polynomial.jacobiPoly ℝ (-1 / 2) (-1 / 2) m).coeff m =
      ((4 : ℝ) ^ m * (m.factorial : ℝ) ^ 2) / ((2 * m).factorial : ℝ) := by
    field_simp [hf2_ne, h4_ne, hf_ne] at hev ⊢
    linear_combination -hev
  rwa [hc_eq] at hmul

private lemma iteratedDeriv_comp_const_mul_any (m : ℕ) (f : ℝ → ℝ) (c : ℝ) :
    ∀ x : ℝ, iteratedDeriv m (fun u ↦ f (c * u)) x = c ^ m * iteratedDeriv m f (c * x) := by
  induction m with
  | zero => intro x; simp
  | succ k ih =>
    intro x
    rw [iteratedDeriv_succ, show deriv (iteratedDeriv k fun u ↦ f (c * u)) x =
        deriv (fun u ↦ c ^ k * iteratedDeriv k f (c * u)) x by
      congr 1; ext u; exact ih u,
      deriv_const_mul_field, deriv_comp_mul_left c (iteratedDeriv k f) x, smul_eq_mul,
      iteratedDeriv_succ, pow_succ]
    ring

/-- The Rodrigues kernel `x ↦ (4 - x ^ 2) ^ (m - 1 / 2)` is smooth (`C^∞`) on the open interval
`(-2, 2)`. -/
theorem contDiffOn_four_sub_sq_rpow (m : ℕ) :
    ContDiffOn ℝ ⊤ (fun x : ℝ ↦ (4 - x ^ 2) ^ ((m : ℝ) - 1 / 2)) (Set.Ioo (-2) 2) := by
  intro x hx
  have hpos : 0 < 4 - x ^ 2 := by nlinarith [hx.1, hx.2]
  exact ((contDiffAt_const.sub (contDiffAt_id.pow 2)).rpow_const_of_ne hpos.ne').contDiffWithinAt

/-- Rodrigues' differentiation formula for Vieta-Lucas polynomials on `(-2, 2)`:
`C_m(ζ) = (-1)^m * 2 * (m! / (2m)!) * √(4 - ζ ^ 2) * d^m/dζ^m [(4 - ζ ^ 2)^(m - 1 / 2)]`. -/
theorem eval_C_eq_rodrigues (m : ℕ) {ζ : ℝ} (hζ : ζ ∈ Set.Ioo (-2) 2) :
    (C ℝ m).eval ζ =
      (-1 : ℝ) ^ m * 2 * ((m.factorial : ℝ) / ((2 * m).factorial : ℝ)) * √(4 - ζ ^ 2) *
        iteratedDeriv m (fun x : ℝ ↦ (4 - x ^ 2) ^ ((m : ℝ) - 1 / 2)) ζ := by
  set x : ℝ := (1 / 2 : ℝ) * ζ with hx_def
  have hx : x ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hζ.1], by linarith [hζ.2]⟩
  have h1x2 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hJ := Polynomial.jacobiWeight_mul_jacobiPoly_eq_iteratedDeriv (-1 / 2) (-1 / 2) m hx
  have hw_mul : √(1 - x ^ 2) * Polynomial.jacobiWeight (-1 / 2) (-1 / 2) x = 1 := by
    rw [Polynomial.jacobiWeight_def, show 1 - x ^ 2 = (1 - x) * (1 + x) by ring,
      ← Real.mul_rpow (by linarith [hx.2]) (by linarith [hx.1]), Real.sqrt_eq_rpow,
      ← Real.rpow_add (by linarith : 0 < (1 - x) * (1 + x))]
    norm_num
  have hfun1 : (fun t : ℝ ↦ (1 - t) ^ ((-1 / 2 : ℝ) + m) * (1 + t) ^ ((-1 / 2 : ℝ) + m)) =ᶠ[
      nhds x] (fun t : ℝ ↦ (1 - t ^ 2) ^ ((m : ℝ) - 1 / 2)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
    rw [show 1 - t ^ 2 = (1 - t) * (1 + t) by ring,
      Real.mul_rpow (by linarith [ht.2]) (by linarith [ht.1]),
      show (-1 / 2 : ℝ) + (m : ℝ) = (m : ℝ) - 1 / 2 by ring]
  have hJ' : (Polynomial.jacobiPoly ℝ (-1 / 2) (-1 / 2) m).eval x =
      √(1 - x ^ 2) * ((-1 : ℝ) ^ m / ((2 : ℝ) ^ m * (m.factorial : ℝ))) *
        iteratedDeriv m (fun t : ℝ ↦ (1 - t ^ 2) ^ ((m : ℝ) - 1 / 2)) x := by
    have h := congr_arg (√(1 - x ^ 2) * ·) hJ
    rw [← mul_assoc, hw_mul, one_mul, hfun1.iteratedDeriv_eq m] at h
    rw [h]; ring
  have h4rpow : (4 : ℝ) ^ ((m : ℝ) - 1 / 2) = (4 : ℝ) ^ m / 2 := by
    rw [sub_eq_add_neg, Real.rpow_add (by norm_num : (0 : ℝ) < 4), Real.rpow_natCast,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), ← Real.sqrt_eq_rpow,
      show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
      div_eq_mul_inv]
  have hfun2 : (fun u : ℝ ↦ (4 - u ^ 2) ^ ((m : ℝ) - 1 / 2)) =ᶠ[nhds ζ]
      (fun u : ℝ ↦ ((4 : ℝ) ^ m / 2) *
        (1 - ((1 / 2 : ℝ) * u) ^ 2) ^ ((m : ℝ) - 1 / 2)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hζ] with u hu
    have h1u : 0 ≤ 1 - ((1 / 2 : ℝ) * u) ^ 2 := by nlinarith [hu.1, hu.2]
    rw [show 4 - u ^ 2 = (4 : ℝ) * (1 - ((1 / 2 : ℝ) * u) ^ 2) by ring,
      Real.mul_rpow (by norm_num) h1u, h4rpow]
  have hiter_scale : iteratedDeriv m (fun u : ℝ ↦ (4 - u ^ 2) ^ ((m : ℝ) - 1 / 2)) ζ =
      ((2 : ℝ) ^ m / 2) * iteratedDeriv m (fun t : ℝ ↦ (1 - t ^ 2) ^ ((m : ℝ) - 1 / 2)) x := by
    rw [hfun2.iteratedDeriv_eq m, iteratedDeriv_const_mul_field,
      iteratedDeriv_comp_const_mul_any m (fun t : ℝ ↦ (1 - t ^ 2) ^ ((m : ℝ) - 1 / 2)) (1 / 2 : ℝ)
        ζ, ← hx_def]
    have h42 : ((4 : ℝ) ^ m / 2) * (1 / 2 : ℝ) ^ m = (2 : ℝ) ^ m / 2 := by
      have h : (4 : ℝ) ^ m * (1 / 2 : ℝ) ^ m = (2 : ℝ) ^ m := by
        rw [← mul_pow]; norm_num
      linarith
    rw [← mul_assoc, h42]
  have hsqrt_scale : √(4 - ζ ^ 2) = 2 * √(1 - x ^ 2) := by
    rw [show 4 - ζ ^ 2 = (4 : ℝ) * (1 - x ^ 2) by rw [hx_def]; ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  rw [eval_C_real_eq_two_mul_eval_T, show ζ / 2 = x by rw [hx_def]; ring,
    T_real_eq_C_mul_jacobiPoly m, Polynomial.eval_mul, Polynomial.eval_C, hJ', hsqrt_scale,
    hiter_scale]
  have h2m_ne : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero m two_ne_zero
  have hf_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hf2_ne : ((2 * m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (2 * m).factorial_ne_zero
  have h4_eq : (4 : ℝ) ^ m = (2 : ℝ) ^ m * (2 : ℝ) ^ m := by
    rw [← mul_pow]; norm_num
  rw [h4_eq]
  field_simp [h2m_ne, hf_ne, hf2_ne]

end Rodrigues

section ZerosAndExtrema

/-- The `j`-th zero `2 * cos (((j - 1 / 2) * π) / m)` of the `m`-th Vieta-Lucas polynomial
(`1 ≤ j ≤ m` enumerates all `m` simple zeros in `[-2, 2]`). -/
noncomputable def vietaLucasZero (m j : ℕ) : ℝ :=
  2 * Real.cos (((j : ℝ) - 1 / 2) * Real.pi / (m : ℝ))

/-- Definitional unfolding of `vietaLucasZero`. -/
theorem vietaLucasZero_def (m j : ℕ) :
    vietaLucasZero m j = 2 * Real.cos (((j : ℝ) - 1 / 2) * Real.pi / (m : ℝ)) :=
  rfl

/-- For `1 ≤ m` and every `j : ℕ`, `vietaLucasZero m j` is a root of `C ℝ m`. -/
theorem eval_C_vietaLucasZero {m j : ℕ} (hm : 1 ≤ m) :
    (C ℝ m).eval (vietaLucasZero m j) = 0 := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [vietaLucasZero_def, C_two_mul_real_cos, Int.cast_natCast, mul_div_cancel₀ _ hm_ne]
  have hcos : Real.cos (((j : ℝ) - 1 / 2) * Real.pi) = 0 := by
    rw [Real.cos_eq_zero_iff]
    refine ⟨(j : ℤ) - 1, ?_⟩
    push_cast
    ring
  rw [hcos, mul_zero]

/-- For `1 ≤ m`, the root multiset of `C ℝ m` over `ℝ` consists of the `m` distinct nodes
`vietaLucasZero m j` for `j ∈ Finset.Icc 1 m`. -/
theorem roots_C_real {m : ℕ} (hm : 1 ≤ m) :
    (C ℝ m).roots = ((Finset.Icc 1 m).image (vietaLucasZero m)).val := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hinj : Set.InjOn (vietaLucasZero m) (Finset.Icc 1 m : Set ℕ) := by
    intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_Icc] at ha hb
    rw [vietaLucasZero_def, vietaLucasZero_def] at hab
    have hcos_eq : Real.cos (((a : ℝ) - 1 / 2) * Real.pi / (m : ℝ)) =
        Real.cos (((b : ℝ) - 1 / 2) * Real.pi / (m : ℝ)) := by linarith
    have ha_mem : ((a : ℝ) - 1 / 2) * Real.pi / (m : ℝ) ∈ Set.Icc 0 Real.pi := by
      have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha.1
      have ham : (a : ℝ) ≤ m := by exact_mod_cast ha.2
      refine ⟨div_nonneg (mul_nonneg (by linarith) Real.pi_nonneg) (by positivity), ?_⟩
      rw [div_le_iff₀ (by positivity)]
      nlinarith [Real.pi_pos]
    have hb_mem : ((b : ℝ) - 1 / 2) * Real.pi / (m : ℝ) ∈ Set.Icc 0 Real.pi := by
      have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb.1
      have hbm : (b : ℝ) ≤ m := by exact_mod_cast hb.2
      refine ⟨div_nonneg (mul_nonneg (by linarith) Real.pi_nonneg) (by positivity), ?_⟩
      rw [div_le_iff₀ (by positivity)]
      nlinarith [Real.pi_pos]
    have harg := Real.injOn_cos ha_mem hb_mem hcos_eq
    have hmul := congr_arg (· * (m : ℝ)) harg
    simp only [div_mul_cancel₀ _ hm_ne] at hmul
    have hsub : (a : ℝ) - 1 / 2 = (b : ℝ) - 1 / 2 := mul_right_cancel₀ Real.pi_ne_zero hmul
    exact Nat.cast_injective (R := ℝ) (by linarith)
  refine Polynomial.roots_eq_of_degree_eq_card (fun x hx ↦ ?_) ?_
  · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    exact eval_C_vietaLucasZero hm
  · rw [Finset.card_image_of_injOn hinj, Nat.card_Icc, show m + 1 - 1 = m by omega,
      Polynomial.degree_eq_natDegree (Polynomial.Monic.ne_zero (monic_C_of_pos (R := ℝ) hm)),
      natDegree_C]

/-- The `j`-th extreme node `2 * cos (j * π / m)` of the `m`-th Vieta-Lucas polynomial on
`[-2, 2]`. -/
noncomputable def vietaLucasExtremum (m j : ℕ) : ℝ :=
  2 * Real.cos ((j : ℝ) * Real.pi / (m : ℝ))

/-- Definitional unfolding of `vietaLucasExtremum`. -/
theorem vietaLucasExtremum_def (m j : ℕ) :
    vietaLucasExtremum m j = 2 * Real.cos ((j : ℝ) * Real.pi / (m : ℝ)) :=
  rfl

/-- For `1 ≤ m`, `C ℝ m` attains the alternating extreme value `2 * (-1)^j` at
`vietaLucasExtremum m j`. -/
theorem eval_C_vietaLucasExtremum {m : ℕ} (hm : 1 ≤ m) (j : ℕ) :
    (C ℝ m).eval (vietaLucasExtremum m j) = 2 * (-1 : ℝ) ^ j := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [vietaLucasExtremum_def, C_two_mul_real_cos, Int.cast_natCast, mul_div_cancel₀ _ hm_ne,
    Real.cos_nat_mul_pi]

/-- For `1 ≤ m` and `j ≤ m`, `vietaLucasExtremum m j` is a global extremum of `C ℝ m` on
`[-2, 2]`. -/
theorem isExtrOn_eval_C_vietaLucasExtremum {m j : ℕ} (hm : 1 ≤ m) (hj : j ≤ m) :
    IsExtrOn (fun x ↦ (C ℝ m).eval x) (Set.Icc (-2) 2) (vietaLucasExtremum m j) := by
  have _ := hm
  have hT := isExtrOn_T_real (n := m) (k := j) (by omega)
  have hdiv : vietaLucasExtremum m j / 2 = Real.cos ((j : ℝ) * Real.pi / (m : ℝ)) := by
    rw [vietaLucasExtremum_def]; ring
  refine hT.elim (fun hmin ↦ Or.inl (isMinOn_iff.mpr fun x hx ↦ ?_))
    (fun hmax ↦ Or.inr (isMaxOn_iff.mpr fun x hx ↦ ?_))
  · have hx2 : x / 2 ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hle := isMinOn_iff.mp hmin (x / 2) hx2
    rw [eval_C_real_eq_two_mul_eval_T, eval_C_real_eq_two_mul_eval_T, hdiv]
    linarith
  · have hx2 : x / 2 ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hge := isMaxOn_iff.mp hmax (x / 2) hx2
    rw [eval_C_real_eq_two_mul_eval_T, eval_C_real_eq_two_mul_eval_T, hdiv]
    linarith

end ZerosAndExtrema

section MonomialInversion

private lemma two_mul_X_pow_eq_sum_C_int (m : ℕ) :
    2 * (Polynomial.X : ℝ[X]) ^ m =
      ∑ j ∈ Finset.range (m + 1),
        Polynomial.C (m.choose j : ℝ) * C ℝ ((m : ℤ) - 2 * (j : ℤ)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hmul : 2 * (Polynomial.X : ℝ[X]) ^ (m + 1) =
        Polynomial.X * (2 * (Polynomial.X : ℝ[X]) ^ m) := by ring
    rw [hmul, ih, Finset.mul_sum]
    have hterm : ∀ j ∈ Finset.range (m + 1),
        Polynomial.X * (Polynomial.C (m.choose j : ℝ) * C ℝ ((m : ℤ) - 2 * (j : ℤ))) =
          Polynomial.C (m.choose j : ℝ) * C ℝ (((m + 1 : ℕ) : ℤ) - 2 * (j : ℤ)) +
            Polynomial.C (m.choose j : ℝ) * C ℝ (((m + 1 : ℕ) : ℤ) - 2 * ((j + 1 : ℕ) : ℤ)) := by
      intro j _
      have hC1 : Polynomial.X * C ℝ ((m : ℤ) - 2 * (j : ℤ)) =
          C ℝ (((m + 1 : ℕ) : ℤ) - 2 * (j : ℤ)) +
            C ℝ (((m + 1 : ℕ) : ℤ) - 2 * ((j + 1 : ℕ) : ℤ)) := by
        have h := C_mul_C ℝ ((m : ℤ) - 2 * (j : ℤ)) 1
        rw [C_one, mul_comm] at h
        rw [h]
        congr 1 <;> (push_cast; ring_nf)
      calc Polynomial.X * (Polynomial.C (m.choose j : ℝ) * C ℝ ((m : ℤ) - 2 * (j : ℤ)))
          = Polynomial.C (m.choose j : ℝ) * (Polynomial.X * C ℝ ((m : ℤ) - 2 * (j : ℤ))) := by ring
        _ = _ := by rw [hC1, mul_add]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    let f : ℕ → ℝ[X] := fun j ↦ Polynomial.C (m.choose j : ℝ) * C ℝ (((m + 1 : ℕ) : ℤ) - 2 * j)
    let g : ℕ → ℝ[X] := fun j ↦
      Polynomial.C ((m + 1).choose j : ℝ) * C ℝ (((m + 1 : ℕ) : ℤ) - 2 * j)
    change (∑ j ∈ Finset.range (m + 1), f j) + (∑ j ∈ Finset.range (m + 1),
        Polynomial.C (m.choose j : ℝ) * C ℝ (((m + 1 : ℕ) : ℤ) - 2 * ((j + 1 : ℕ) : ℤ))) =
      ∑ j ∈ Finset.range (m + 2), g j
    have hsum1 : ∑ j ∈ Finset.range (m + 1), f j =
        (∑ j ∈ Finset.range m, f (j + 1)) + f 0 := Finset.sum_range_succ' f m
    have hsum2 : (∑ j ∈ Finset.range (m + 1),
        Polynomial.C (m.choose j : ℝ) * C ℝ (((m + 1 : ℕ) : ℤ) - 2 * ((j + 1 : ℕ) : ℤ))) =
        (∑ j ∈ Finset.range m, Polynomial.C (m.choose j : ℝ) *
          C ℝ (((m + 1 : ℕ) : ℤ) - 2 * ((j + 1 : ℕ) : ℤ))) +
          Polynomial.C (m.choose m : ℝ) * C ℝ (((m + 1 : ℕ) : ℤ) - 2 * ((m + 1 : ℕ) : ℤ)) :=
      Finset.sum_range_succ _ m
    have hrhs : ∑ j ∈ Finset.range (m + 2), g j =
        ((∑ j ∈ Finset.range m, g (j + 1)) + g 0) + g (m + 1) := by
      rw [show m + 2 = (m + 1) + 1 by omega, Finset.sum_range_succ g (m + 1),
        Finset.sum_range_succ' g m]
    rw [hsum1, hsum2, hrhs]
    have h0 : f 0 = g 0 := by simp [f, g]
    have hm1 : Polynomial.C (m.choose m : ℝ) * C ℝ (((m + 1 : ℕ) : ℤ) - 2 * ((m + 1 : ℕ) : ℤ)) =
        g (m + 1) := by simp [g]
    have hmid : (∑ j ∈ Finset.range m, f (j + 1)) +
        (∑ j ∈ Finset.range m, Polynomial.C (m.choose j : ℝ) *
          C ℝ (((m + 1 : ℕ) : ℤ) - 2 * ((j + 1 : ℕ) : ℤ))) =
        ∑ j ∈ Finset.range m, g (j + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [f, g]
      rw [← add_mul, ← map_add, add_comm (m.choose (j + 1) : ℝ), ← Nat.cast_add,
        ← Nat.choose_succ_succ]
    linear_combination h0 + hmid + hm1

/-- Monomial-to-Vieta-Lucas polynomial inversion formula over `ℝ`:
`X ^ m = ∑_{j = 0}^{⌊m / 2⌋} w_{m, j} * C(m, j) * C_{m - 2j}(X)`, where `w_{m, j} = 1 / 2` if
`m` is even and `j = m / 2`, and `1` otherwise. -/
theorem X_pow_eq_sum_C (m : ℕ) :
    (Polynomial.X : ℝ[X]) ^ m = ∑ j ∈ Finset.range (m / 2 + 1),
      Polynomial.C ((if Even m ∧ j = m / 2 then (1 / 2 : ℝ) else 1) * (m.choose j : ℝ)) *
        C ℝ (m - 2 * j) := by
  have h2 := two_mul_X_pow_eq_sum_C_int m
  suffices h2rhs : ∑ j ∈ Finset.range (m + 1),
        Polynomial.C (m.choose j : ℝ) * C ℝ ((m : ℤ) - 2 * (j : ℤ)) =
      2 * ∑ j ∈ Finset.range (m / 2 + 1),
        Polynomial.C ((if Even m ∧ j = m / 2 then (1 / 2 : ℝ) else 1) * (m.choose j : ℝ)) *
          C ℝ (m - 2 * j) by
    have heq : 2 * (Polynomial.X : ℝ[X]) ^ m =
        2 * ∑ j ∈ Finset.range (m / 2 + 1),
          Polynomial.C ((if Even m ∧ j = m / 2 then (1 / 2 : ℝ) else 1) * (m.choose j : ℝ)) *
            C ℝ (m - 2 * j) := h2.trans h2rhs
    have hhalf := congr_arg (Polynomial.C (1 / 2 : ℝ) * ·) heq
    simpa [← mul_assoc, ← Polynomial.C_ofNat, ← Polynomial.C_mul] using hhalf
  rcases m.even_or_odd with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hdiv : (k + k) / 2 = k := by omega
    have hev : Even (k + k) := ⟨k, rfl⟩
    rw [show k + k + 1 = (k + 1) + k by omega, Finset.sum_range_add _ (k + 1) k,
      Finset.sum_range_succ _ k, hdiv, Finset.sum_range_succ _ k, mul_add, Finset.mul_sum]
    have href : ∑ x ∈ Finset.range k, Polynomial.C ((k + k).choose (k + 1 + x) : ℝ) *
          C ℝ (((k + k : ℕ) : ℤ) - 2 * ((k + 1 + x : ℕ) : ℤ)) =
        ∑ j ∈ Finset.range k,
          Polynomial.C ((k + k).choose j : ℝ) * C ℝ (((k + k : ℕ) : ℤ) - 2 * (j : ℤ)) := by
      rw [← Finset.sum_range_reflect _ k]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j < k := Finset.mem_range.mp hj
      have hidx : k + 1 + (k - 1 - j) = k + k - j := by omega
      have hneg : ((k + k : ℕ) : ℤ) - 2 * ((k + k - j : ℕ) : ℤ) =
          -(((k + k : ℕ) : ℤ) - 2 * (j : ℤ)) := by omega
      rw [hidx, Nat.choose_symm (by omega : j ≤ k + k), hneg, C_neg]
    have hrhs_lt : ∑ i ∈ Finset.range k,
          2 * (Polynomial.C ((if Even (k + k) ∧ i = k then (1 / 2 : ℝ) else 1) *
            ((k + k).choose i : ℝ)) * C ℝ (((k + k : ℕ) : ℤ) - 2 * (i : ℤ))) =
        2 * ∑ j ∈ Finset.range k,
          Polynomial.C ((k + k).choose j : ℝ) * C ℝ (((k + k : ℕ) : ℤ) - 2 * (j : ℤ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hne : j ≠ k := (Finset.mem_range.mp hj).ne
      simp [hne]
    have hmid : Polynomial.C ((k + k).choose k : ℝ) *
          C ℝ (((k + k : ℕ) : ℤ) - 2 * (k : ℤ)) =
        2 * (Polynomial.C ((if Even (k + k) ∧ k = k then (1 / 2 : ℝ) else 1) *
          ((k + k).choose k : ℝ)) * C ℝ (((k + k : ℕ) : ℤ) - 2 * (k : ℤ))) := by
      rw [ite_eq_left ⟨hev, rfl⟩, ← mul_assoc, ← Polynomial.C_ofNat, ← Polynomial.C_mul]
      congr 2
      ring
    rw [href, hrhs_lt, ← hmid]
    ring
  · have hdiv : (2 * k + 1) / 2 = k := by omega
    have hnot_ev : ¬ Even (2 * k + 1) := by
      rw [Nat.not_even_iff_odd]
      exact ⟨k, rfl⟩
    rw [show 2 * k + 1 + 1 = (k + 1) + (k + 1) by omega,
      Finset.sum_range_add _ (k + 1) (k + 1), hdiv, Finset.mul_sum]
    have href : ∑ x ∈ Finset.range (k + 1),
          Polynomial.C ((2 * k + 1).choose (k + 1 + x) : ℝ) *
            C ℝ (((2 * k + 1 : ℕ) : ℤ) - 2 * ((k + 1 + x : ℕ) : ℤ)) =
        ∑ j ∈ Finset.range (k + 1),
          Polynomial.C ((2 * k + 1).choose j : ℝ) *
            C ℝ (((2 * k + 1 : ℕ) : ℤ) - 2 * (j : ℤ)) := by
      rw [← Finset.sum_range_reflect _ (k + 1)]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j < k + 1 := Finset.mem_range.mp hj
      have hidx : k + 1 + (k + 1 - 1 - j) = 2 * k + 1 - j := by omega
      have hneg : ((2 * k + 1 : ℕ) : ℤ) - 2 * ((2 * k + 1 - j : ℕ) : ℤ) =
          -(((2 * k + 1 : ℕ) : ℤ) - 2 * (j : ℤ)) := by omega
      rw [hidx, Nat.choose_symm (by omega : j ≤ 2 * k + 1), hneg, C_neg]
    have hrhs_odd : ∑ i ∈ Finset.range (k + 1),
          2 * (Polynomial.C ((if Even (2 * k + 1) ∧ i = k then (1 / 2 : ℝ) else 1) *
            ((2 * k + 1).choose i : ℝ)) * C ℝ (((2 * k + 1 : ℕ) : ℤ) - 2 * (i : ℤ))) =
        2 * ∑ j ∈ Finset.range (k + 1),
          Polynomial.C ((2 * k + 1).choose j : ℝ) *
            C ℝ (((2 * k + 1 : ℕ) : ℤ) - 2 * (j : ℤ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [hnot_ev]
    rw [href, hrhs_odd]
    ring

/-- Pointwise monomial-to-Vieta-Lucas expansion for every `m : ℕ` and `ζ : ℝ`, halving the final
term `j = m / 2` when `m` is even. -/
theorem pow_eq_sum_eval_C (m : ℕ) (ζ : ℝ) :
    ζ ^ m = ∑ j ∈ Finset.range (m / 2 + 1),
      (if Even m ∧ j = m / 2 then (1 / 2 : ℝ) else 1) * (m.choose j : ℝ) *
        (C ℝ (m - 2 * j)).eval ζ := by
  have h := congr_arg (Polynomial.eval ζ) (X_pow_eq_sum_C m)
  simpa [Polynomial.eval_finsetSum, mul_assoc] using h

end MonomialInversion

end VietaLucasPolynomials

/-! ### Part 2: Normalization Factor, Derivative Expansion, and Shifted Vieta-Lucas Polynomials -/

section DerivativeExpansion

/-- Normalization factor `α_m = 2` for `m = 0` and `α_m = 1` for `m ≥ 1`, governing the squared
weighted `L²` norm `2 * π * α_m` and the derivative operational matrix of Vieta-Lucas
polynomials. -/
def vietaLucasAlpha (m : ℕ) : ℝ :=
  if m = 0 then 2 else 1

/-- Definitional unfolding of `vietaLucasAlpha`. -/
theorem vietaLucasAlpha_def (m : ℕ) :
    vietaLucasAlpha m = if m = 0 then 2 else 1 :=
  rfl

@[simp, grind =]
theorem vietaLucasAlpha_zero : vietaLucasAlpha 0 = 2 := rfl

@[simp, grind =]
theorem vietaLucasAlpha_succ (m : ℕ) : vietaLucasAlpha (m + 1) = 1 := rfl

/-- Strict positivity `0 < vietaLucasAlpha m` for every `m : ℕ`. -/
theorem vietaLucasAlpha_pos (m : ℕ) : 0 < vietaLucasAlpha m := by
  rcases m with _ | k <;> simp [vietaLucasAlpha_def]

private lemma S_add_two_eq_S_add_C {R : Type*} [CommRing R] (n : ℤ) :
    Polynomial.Chebyshev.S R (n + 2) =
      Polynomial.Chebyshev.S R n + Polynomial.Chebyshev.C R (n + 2) := by
  have h1 := Polynomial.Chebyshev.S_add_two R n
  have h2 := Polynomial.Chebyshev.S_eq_X_mul_S_add_C R (n + 1)
  rw [show (n + 1 + 1 : ℤ) = n + 2 by ring] at h2
  linear_combination h2 - h1

private lemma S_real_eq_sum_C (n : ℕ) :
    Polynomial.Chebyshev.S ℝ n =
      ∑ j ∈ (Finset.range (n + 1)).filter (fun j ↦ Odd (j + (n + 1))),
        Polynomial.C (1 / vietaLucasAlpha j) * Polynomial.Chebyshev.C ℝ j := by
  induction n using Nat.twoStepInduction with
  | zero =>
    have hflt : (Finset.range 1).filter (fun j ↦ Odd (j + 1)) = {0} := by decide
    rw [hflt, Finset.sum_singleton, vietaLucasAlpha_zero, Nat.cast_zero,
      Polynomial.Chebyshev.S_zero, Polynomial.Chebyshev.C_zero, ← Polynomial.C_ofNat,
      ← Polynomial.C_mul]
    norm_num
  | one =>
    have hflt : (Finset.range 2).filter (fun j ↦ Odd (j + 2)) = {1} := by decide
    rw [hflt, Finset.sum_singleton, vietaLucasAlpha_succ, one_div_one, map_one, one_mul,
      Nat.cast_one]
    simp
  | more k ih0 _ =>
    have hstep : Polynomial.Chebyshev.S ℝ (k + 2 : ℕ) =
        Polynomial.Chebyshev.S ℝ k + Polynomial.Chebyshev.C ℝ (k + 2 : ℕ) := by
      simpa [Int.natCast_add] using S_add_two_eq_S_add_C (R := ℝ) k
    have hflt : (Finset.range (k + 3)).filter (fun j ↦ Odd (j + (k + 3))) =
        insert (k + 2) ((Finset.range (k + 1)).filter (fun j ↦ Odd (j + (k + 1)))) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Nat.odd_iff]
      omega
    have hnotmem : k + 2 ∉ (Finset.range (k + 1)).filter (fun j ↦ Odd (j + (k + 1))) := by
      simp
    rw [hstep, ih0, show k + 2 + 1 = k + 3 by omega, hflt, Finset.sum_insert hnotmem,
      show k + 2 = (k + 1) + 1 by omega, vietaLucasAlpha_succ, one_div_one, map_one, one_mul,
      show (k + 1) + 1 = k + 2 by omega, add_comm]

private lemma derivative_C_real_eq_S (m : ℕ) :
    Polynomial.derivative (Polynomial.Chebyshev.C ℝ m) =
      (m : ℝ[X]) * Polynomial.Chebyshev.S ℝ ((m : ℤ) - 1) := by
  have hC := Polynomial.Chebyshev.C_comp_two_mul_X ℝ m
  have hd := congr_arg Polynomial.derivative hC
  rw [Polynomial.derivative_comp, Polynomial.derivative_mul, Polynomial.derivative_ofNat,
    Polynomial.derivative_X, zero_mul, zero_add, mul_one, ← Polynomial.C_ofNat,
    Polynomial.derivative_C_mul, Polynomial.Chebyshev.T_derivative_eq_U,
    ← Polynomial.Chebyshev.S_comp_two_mul_X] at hd
  have hcomp : ((Polynomial.derivative (Polynomial.Chebyshev.C ℝ m)).comp (2 * Polynomial.X)).comp
      (Polynomial.C (1 / 2 : ℝ) * Polynomial.X) =
      ((m : ℝ[X]) * (Polynomial.Chebyshev.S ℝ ((m : ℤ) - 1)).comp (2 * Polynomial.X)).comp
        (Polynomial.C (1 / 2 : ℝ) * Polynomial.X) := by
    have h2 := congr_arg (Polynomial.C (1 / 2 : ℝ) * ·) hd
    rw [← mul_assoc, ← mul_assoc, ← Polynomial.C_mul] at h2
    norm_num at h2
    simp only [Polynomial.C_ofNat] at h2
    rw [h2]
  have hinv : ∀ Q : ℝ[X], (Q.comp (2 * Polynomial.X)).comp
      (Polynomial.C (1 / 2 : ℝ) * Polynomial.X) = Q := fun Q ↦ by
    rw [Polynomial.comp_assoc]
    have hx : (2 * Polynomial.X : ℝ[X]).comp (Polynomial.C (1 / 2 : ℝ) * Polynomial.X) =
        Polynomial.X := by
      rw [← Polynomial.C_ofNat, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
        ← mul_assoc, ← Polynomial.C_mul]
      norm_num
    rw [hx, Polynomial.comp_X]
  rw [Polynomial.mul_comp, Polynomial.natCast_comp, hinv, hinv] at hcomp
  exact hcomp

/-- Exact expansion of the formal derivative of the `m`-th Vieta-Lucas polynomial `C ℝ m` in the
Vieta-Lucas basis:
`derivative (C ℝ m) = ∑_{j < m, j + m odd} (m / α_j) * C ℝ j`. -/
theorem derivative_C_eq_sum (m : ℕ) :
    Polynomial.derivative (Polynomial.Chebyshev.C ℝ m) =
      ∑ j ∈ (Finset.range m).filter (fun j ↦ Odd (j + m)),
        Polynomial.C ((m : ℝ) / vietaLucasAlpha j) * Polynomial.Chebyshev.C ℝ j := by
  rcases m with _ | n
  · simp
  · rw [derivative_C_real_eq_S (n + 1), show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by omega,
      S_real_eq_sum_C n, ← Polynomial.C_eq_natCast, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← mul_assoc, ← Polynomial.C_mul, mul_one_div]

end DerivativeExpansion

section ShiftedVietaLucas

open MeasureTheory

/-- The `m`-th shifted Vieta-Lucas polynomial `VL*_m(X) = C_m(2 * X - 2)` on `[0, 2]` over any
commutative ring `R`. -/
noncomputable def shiftedVietaLucas (R : Type*) [CommRing R] (m : ℕ) : R[X] :=
  (Polynomial.Chebyshev.C R m).comp (2 * Polynomial.X - 2)

/-- Definitional unfolding of `shiftedVietaLucas`. -/
theorem shiftedVietaLucas_def (R : Type*) [CommRing R] (m : ℕ) :
    shiftedVietaLucas R m = (Polynomial.Chebyshev.C R m).comp (2 * Polynomial.X - 2) :=
  rfl

@[simp, grind =]
theorem shiftedVietaLucas_zero (R : Type*) [CommRing R] :
    shiftedVietaLucas R 0 = 2 := by
  simp [shiftedVietaLucas_def]

@[simp, grind =]
theorem shiftedVietaLucas_one (R : Type*) [CommRing R] :
    shiftedVietaLucas R 1 = 2 * Polynomial.X - 2 := by
  simp [shiftedVietaLucas_def]

/-- Three-term recurrence for shifted Vieta-Lucas polynomials over any commutative ring `R`:
`VL*_{m + 2}(X) = (2 * X - 2) * VL*_{m + 1}(X) - VL*_m(X)`. -/
theorem shiftedVietaLucas_add_two (R : Type*) [CommRing R] (m : ℕ) :
    shiftedVietaLucas R (m + 2) =
      (2 * Polynomial.X - 2) * shiftedVietaLucas R (m + 1) - shiftedVietaLucas R m := by
  have h : Polynomial.Chebyshev.C R (m + 2 : ℕ) =
      Polynomial.X * Polynomial.Chebyshev.C R (m + 1 : ℕ) - Polynomial.Chebyshev.C R m := by
    simp
  simp only [shiftedVietaLucas_def, h, Polynomial.sub_comp, Polynomial.mul_comp,
    Polynomial.X_comp]

@[simp, grind =]
theorem eval_shiftedVietaLucas {R : Type*} [CommRing R] (m : ℕ) (ζ : R) :
    (shiftedVietaLucas R m).eval ζ = (Polynomial.Chebyshev.C R m).eval (2 * ζ - 2) := by
  simp [shiftedVietaLucas_def]

/-- Weight function `w*(ζ) = 1 / √(2 * ζ - ζ ^ 2)` for shifted Vieta-Lucas polynomials on
`[0, 2]`. -/
noncomputable def shiftedVietaLucasWeight (ζ : ℝ) : ℝ :=
  1 / √(2 * ζ - ζ ^ 2)

/-- Definitional unfolding of `shiftedVietaLucasWeight`. -/
theorem shiftedVietaLucasWeight_def (ζ : ℝ) :
    shiftedVietaLucasWeight ζ = 1 / √(2 * ζ - ζ ^ 2) :=
  rfl

private lemma shiftedVietaLucasWeight_eq_two_mul_vietaLucasWeight (ζ : ℝ) :
    shiftedVietaLucasWeight ζ = 2 * vietaLucasWeight (2 * ζ - 2) := by
  rw [shiftedVietaLucasWeight_def, vietaLucasWeight_def,
    show 4 - (2 * ζ - 2) ^ 2 = (4 : ℝ) * (2 * ζ - ζ ^ 2) by ring,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
    show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  ring

/-- Every function `f` continuous on `[0, 2]` is interval-integrable on `0..2` against
`shiftedVietaLucasWeight`. -/
theorem intervalIntegrable_shiftedVietaLucasWeight_mul_contOn {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 2)) :
    IntervalIntegrable (fun ζ ↦ f ζ * shiftedVietaLucasWeight ζ) volume 0 2 := by
  have hg_cont : ContinuousOn (fun u : ℝ ↦ f ((u + 2) / 2)) (Set.Icc (-2) 2) :=
    hf.comp (((continuous_id.add continuous_const).div_const 2).continuousOn)
      fun u hu ↦ ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hg_int := intervalIntegrable_vietaLucasWeight_mul_contOn hg_cont
  have hsub : IntervalIntegrable
      (fun y : ℝ ↦ f ((y - 2 + 2) / 2) * vietaLucasWeight (y - 2))
      volume 0 4 := by
    simpa [show (-2 : ℝ) + 2 = 0 by norm_num, show (2 : ℝ) + 2 = 4 by norm_num] using
      hg_int.comp_sub_right 2
  have hmul : IntervalIntegrable
      (fun ζ : ℝ ↦ f ((2 * ζ - 2 + 2) / 2) * vietaLucasWeight (2 * ζ - 2))
      volume 0 2 := by
    simpa [show (0 : ℝ) / 2 = 0 by norm_num, show (4 : ℝ) / 2 = 2 by norm_num] using
      hsub.comp_mul_left (c := (2 : ℝ)) eNorm_ne_top eNorm_ne_top
  refine (hmul.const_mul 2).congr fun ζ _ ↦ ?_
  rw [shiftedVietaLucasWeight_eq_two_mul_vietaLucasWeight,
    show (2 * ζ - 2 + 2) / 2 = ζ by ring]
  ring

/-- For all degrees `n, m : ℕ`, `(shiftedVietaLucas ℝ n).eval ζ * (shiftedVietaLucas ℝ m).eval ζ *
shiftedVietaLucasWeight ζ` is interval-integrable on `0..2`. -/
theorem intervalIntegrable_eval_shiftedVietaLucas_mul_weight (n m : ℕ) :
    IntervalIntegrable
      (fun ζ ↦ (shiftedVietaLucas ℝ n).eval ζ * (shiftedVietaLucas ℝ m).eval ζ *
        shiftedVietaLucasWeight ζ) volume 0 2 :=
  intervalIntegrable_shiftedVietaLucasWeight_mul_contOn
    (((shiftedVietaLucas ℝ n).continuous.mul (shiftedVietaLucas ℝ m).continuous).continuousOn)

/-- Weighted `L²([0, 2])` orthogonality and squared norms of shifted Vieta-Lucas polynomials
against `shiftedVietaLucasWeight`: `4π` for `n = m = 0`, `2π` for `n = m ≠ 0`, and `0` for
`n ≠ m`. -/
theorem integral_eval_shiftedVietaLucas_mul_weight (n m : ℕ) :
    ∫ ζ in (0 : ℝ)..2,
      (shiftedVietaLucas ℝ n).eval ζ * (shiftedVietaLucas ℝ m).eval ζ *
        shiftedVietaLucasWeight ζ =
      if n = m then (if n = 0 then 4 * Real.pi else 2 * Real.pi) else 0 := by
  have hfun : (fun ζ : ℝ ↦
        (shiftedVietaLucas ℝ n).eval ζ * (shiftedVietaLucas ℝ m).eval ζ *
          shiftedVietaLucasWeight ζ) =
      fun ζ : ℝ ↦ 2 * ((fun u : ℝ ↦ (Polynomial.Chebyshev.C ℝ n).eval u *
        (Polynomial.Chebyshev.C ℝ m).eval u * vietaLucasWeight u)
          (2 * ζ - 2)) := by
    ext ζ
    rw [eval_shiftedVietaLucas, eval_shiftedVietaLucas,
      shiftedVietaLucasWeight_eq_two_mul_vietaLucasWeight]
    ring
  rw [hfun, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_sub
      (fun u : ℝ ↦ (Polynomial.Chebyshev.C ℝ n).eval u *
        (Polynomial.Chebyshev.C ℝ m).eval u * vietaLucasWeight u)
      (by norm_num : (2 : ℝ) ≠ 0) 2]
  simp only [show (2 : ℝ) * 0 - 2 = -2 by norm_num, show (2 : ℝ) * 2 - 2 = 2 by norm_num,
    smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (two_ne_zero' ℝ), one_mul]
  exact integral_eval_C_mul_eval_C_vietaLucasWeight n m

/-- Exact expansion of the formal derivative of `shiftedVietaLucas ℝ m` in the shifted
Vieta-Lucas basis:
`derivative (VL*_m) = 2 * ∑_{j < m, j + m odd} (m / α_j) * VL*_j`. -/
theorem derivative_shiftedVietaLucas_eq_sum (m : ℕ) :
    Polynomial.derivative (shiftedVietaLucas ℝ m) =
      2 * ∑ j ∈ (Finset.range m).filter (fun j ↦ Odd (j + m)),
        Polynomial.C ((m : ℝ) / vietaLucasAlpha j) * shiftedVietaLucas ℝ j := by
  have hd2 : Polynomial.derivative (2 * Polynomial.X - 2 : ℝ[X]) = 2 := by
    rw [Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_ofNat,
      Polynomial.derivative_X]
    ring
  rw [shiftedVietaLucas_def, Polynomial.derivative_comp, hd2, derivative_C_eq_sum m,
    Polynomial.sum_comp]
  refine congrArg ((2 : ℝ[X]) * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [Polynomial.mul_comp, Polynomial.C_comp, shiftedVietaLucas_def]

/-- Truncated-basis form of `derivative_shiftedVietaLucas_eq_sum` over `Finset.range M` for any
`m < M`, restricting explicitly to indices `j < m` with `j + m` odd. -/
theorem derivative_shiftedVietaLucas_eq_sum_of_lt {m M : ℕ} (hm : m < M) :
    Polynomial.derivative (shiftedVietaLucas ℝ m) =
      2 * ∑ j ∈ (Finset.range M).filter (fun j ↦ j < m ∧ Odd (j + m)),
        Polynomial.C ((m : ℝ) / vietaLucasAlpha j) * shiftedVietaLucas ℝ j := by
  rw [derivative_shiftedVietaLucas_eq_sum m]
  have hflt : (Finset.range M).filter (fun j ↦ j < m ∧ Odd (j + m)) =
      (Finset.range m).filter (fun j ↦ Odd (j + m)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨lt_trans h.1 hm, h⟩⟩
  rw [hflt]

/-- For every `j ≥ m`, `derivative (shiftedVietaLucas ℝ m)` is orthogonal to
`shiftedVietaLucas ℝ j` with respect to `shiftedVietaLucasWeight` on `[0, 2]`, confirming that
all shifted Vieta-Lucas expansion coefficients at indices `j ≥ m` vanish. -/
theorem integral_derivative_shiftedVietaLucas_mul_of_le {m j : ℕ} (hmj : m ≤ j) :
    ∫ ζ in (0 : ℝ)..2,
      (Polynomial.derivative (shiftedVietaLucas ℝ m)).eval ζ *
        (shiftedVietaLucas ℝ j).eval ζ * shiftedVietaLucasWeight ζ = 0 := by
  let S := (Finset.range m).filter (fun i ↦ Odd (i + m))
  have hfun : (fun ζ : ℝ ↦
        (Polynomial.derivative (shiftedVietaLucas ℝ m)).eval ζ *
          (shiftedVietaLucas ℝ j).eval ζ * shiftedVietaLucasWeight ζ) =
      fun ζ : ℝ ↦ ∑ i ∈ S, (2 * ((m : ℝ) / vietaLucasAlpha i)) *
        ((shiftedVietaLucas ℝ i).eval ζ * (shiftedVietaLucas ℝ j).eval ζ *
          shiftedVietaLucasWeight ζ) := by
    ext ζ
    rw [derivative_shiftedVietaLucas_eq_sum m, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_finsetSum, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_C]
    ring
  rw [hfun, intervalIntegral.integral_finsetSum]
  · refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hij : i ≠ j := by
      have hi_lt : i < m := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      omega
    rw [intervalIntegral.integral_const_mul, integral_eval_shiftedVietaLucas_mul_weight i j,
      ite_eq_right hij, mul_zero]
  · intro i _
    exact (intervalIntegrable_eval_shiftedVietaLucas_mul_weight i j).const_mul _

/-- Sharpness witness for the upper bound `j < m` in `derivative_shiftedVietaLucas_eq_sum_of_lt`:
at `m = 1` and `M = 3`, summing `(m / α_j) * shiftedVietaLucas ℝ j` over all `j < M` with `j + m`
odd without the guard `j < m` includes the degree-`2` term `j = 2` and therefore differs from
`derivative (shiftedVietaLucas ℝ 1) = 2`. -/
theorem sum_unbounded_ne_derivative_shiftedVietaLucas :
    (2 * ∑ j ∈ (Finset.range 3).filter (fun j ↦ Odd (j + 1)),
        Polynomial.C ((1 : ℝ) / vietaLucasAlpha j) * shiftedVietaLucas ℝ j) ≠
      Polynomial.derivative (shiftedVietaLucas ℝ 1) := by
  intro h
  have hev := congr_arg (Polynomial.eval (2 : ℝ)) h
  have hflt : (Finset.range 3).filter (fun j ↦ Odd (j + 1)) = {0, 2} := by decide
  rw [hflt, Finset.sum_pair (by decide : (0 : ℕ) ≠ 2), shiftedVietaLucas_one,
    Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_ofNat,
    Polynomial.derivative_X] at hev
  norm_num [vietaLucasAlpha_def, eval_shiftedVietaLucas, Polynomial.Chebyshev.C_two] at hev

end ShiftedVietaLucas

end Papers.arxiv_2306_16876
