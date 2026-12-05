module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiraku Kawanoue, "On a conjecture of
   Feigin, Wang and Yoshinaga", arXiv:2311.09045, https://arxiv.org/abs/2311.09045. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_09045.Defs
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integral Definition and Beta-Function Expansion of $f_i^m(x, y)$

This module formalizes the integral representation of $f_i^m(x, y)$ from Kawanoue's note
`arXiv:2311.09045`, evaluates the constituent integrals via integration by parts and the Beta
function, identifies the integral with the bivariate polynomial `fPoly i m`, and records sign and
integral formulas for the expansion coefficients `coeffC m i k`. All results are proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2311_09045.fInt`: the integral
  $f_i^m(x, y) = \int_0^x t^{2i}(t^2 - x^2)^m(t^2 - y^2)^m\,dt$.
* `Papers.arxiv_2311_09045.integral_pow_mul_one_sub_sq_pow`: evaluation of
  $\int_0^1 w^{2n}(1 - w^2)^m\,dw$ by integration by parts.
* `Papers.arxiv_2311_09045.integral_pow_mul_sq_sub_sq_pow`: rescaled evaluation of
  $\int_0^x t^{2n}(t^2 - x^2)^m\,dt$.
* `Papers.arxiv_2311_09045.fInt_eq_eval_fPoly`: equality of `fInt i m x y` with the evaluation
  of `fPoly i m` at `![x, y]`.
* `Papers.arxiv_2311_09045.re_betaIntegral_half_add_nat_add_one` and
  `Papers.arxiv_2311_09045.fInt_eq_sum_betaIntegral`: Beta-function evaluation matching the
  derivation in `arXiv:2311.09045`.
* `Papers.arxiv_2311_09045.integral_one_sub_sq_pow_pos` and `coeffC` sign/integral lemmas.

## Source correspondence

* `main.tex` (`arXiv:2311.09045`):
  - Lines 45–51: `fInt`, `fInt_eq_eval_fPoly`.
  - Lines 86–90: `integral_one_sub_sq_pow_pos`, `ratCast_coeffC_eq_integral`,
    `neg_coeffC_0_m_mul_coeffC_1_0_eq_integral`, `coeffC_0_m_mul_coeffC_1_0_ne_zero`.
  - Lines 131–163: `integral_pow_mul_one_sub_sq_pow`, `integral_pow_mul_sq_sub_sq_pow`,
    `re_betaIntegral_half_add_nat_add_one`, `fInt_eq_sum_betaIntegral`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_09045

noncomputable section

open MeasureTheory
open scoped Interval

/-! ### Integral definition and positivity of shifted half-integer falling factorials -/

/-- The integral $f_i^m(x, y) = \int_0^x t^{2i} (t^2 - x^2)^m (t^2 - y^2)^m \, dt$. -/
def fInt (i m : ℕ) (x y : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, t ^ (2 * i) * (t ^ 2 - x ^ 2) ^ m * (t ^ 2 - y ^ 2) ^ m

lemma fInt_def (i m : ℕ) (x y : ℝ) :
    fInt i m x y =
      ∫ t in (0 : ℝ)..x, t ^ (2 * i) * (t ^ 2 - x ^ 2) ^ m * (t ^ 2 - y ^ 2) ^ m := by
  rfl

/-- Vanishing of $f_i^m(0, y)$. -/
@[simp]
theorem fInt_zero_fst (i m : ℕ) (y : ℝ) : fInt i m 0 y = 0 := by
  rw [fInt_def, intervalIntegral.integral_same]

/-- Shifted half-integer falling factorials `(z + 1/2)_n` are strictly positive whenever
`n ≤ z + 1`. -/
theorem descPoch_halfInt_pos {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {z : ℤ} {n : ℕ} (hn : (n : ℤ) ≤ z + 1) :
    0 < descPoch ((z : K) + 1 / 2) n := by
  rw [descPoch_eq_prod_range]
  refine Finset.prod_pos fun j hj => ?_
  have hjle : (j : ℤ) ≤ z := by
    have hjn : j < n := Finset.mem_range.mp hj
    omega
  have hjK : (j : K) ≤ (z : K) := by
    have h := Int.cast_le (R := K).mpr hjle
    simpa using h
  linarith

/-! ### Integration-by-parts evaluation of the constituent integrals -/

/-- Evaluation of $\int_0^1 w^{2n} (1 - w^2)^m \, dw$ by integration by parts:
$\frac{1}{2} \frac{m!}{(m + n + 1/2)_{m + 1}}$. -/
theorem integral_pow_mul_one_sub_sq_pow (n m : ℕ) :
    ∫ w in (0 : ℝ)..1, w ^ (2 * n) * (1 - w ^ 2) ^ m =
      (1 / 2 : ℝ) * (m.factorial : ℝ) / descPoch (((m : ℝ) + n : ℝ) + 1 / 2) (m + 1) := by
  induction m with
  | zero =>
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, Nat.cast_zero, zero_add]
    rw [_root_.integral_pow, descPoch_one]
    have h2n : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
    have hnh : ((n : ℝ) + 1 / 2) ≠ 0 := by positivity
    simp only [one_pow, ne_eq, Nat.add_eq_zero_iff, Nat.mul_eq_zero, OfNat.ofNat_ne_zero,
      false_or, one_ne_zero, and_false, not_false_eq_true, zero_pow, sub_zero, Nat.cast_mul,
      Nat.cast_ofNat]
    field_simp
  | succ m ih =>
    let u : ℝ → ℝ := fun w => (1 - w ^ 2) ^ (m + 1)
    let u' : ℝ → ℝ := fun w => -((2 * (m : ℝ) + 2) * w * (1 - w ^ 2) ^ m)
    let v : ℝ → ℝ := fun w => w ^ (2 * n + 1) / ((2 * n + 1 : ℕ) : ℝ)
    let v' : ℝ → ℝ := fun w => w ^ (2 * n)
    have h2n1 : ((2 * n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hu : ∀ w ∈ [[(0 : ℝ), 1]], HasDerivAt u (u' w) w := by
      intro w _
      have hsub : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-(2 * w)) w := by
        refine (((hasDerivAt_id w).pow 2).const_sub (1 : ℝ)).congr_deriv ?_
        simp only [id_eq, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]
      refine (hsub.pow (m + 1)).congr_deriv ?_
      dsimp [u']
      push_cast
      ring
    have hv : ∀ w ∈ [[(0 : ℝ), 1]], HasDerivAt v (v' w) w := by
      intro w _
      have hp := ((hasDerivAt_id w).pow (2 * n + 1)).div_const ((2 * n + 1 : ℕ) : ℝ)
      refine hp.congr_deriv ?_
      dsimp [v']
      simp only [mul_one]
      exact mul_div_cancel_left₀ _ h2n1
    have hu' : IntervalIntegrable u' volume 0 1 := by
      refine Continuous.intervalIntegrable ?_ 0 1
      dsimp [u']
      fun_prop
    have hv' : IntervalIntegrable v' volume 0 1 := by
      refine Continuous.intervalIntegrable ?_ 0 1
      dsimp [v']
      fun_prop
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
    have hL :
        (∫ w in (0 : ℝ)..1, w ^ (2 * n) * (1 - w ^ 2) ^ (m + 1)) =
          ∫ w in (0 : ℝ)..1, u w * v' w := by
      refine intervalIntegral.integral_congr fun w _ => ?_
      dsimp [u, v']
      ring
    have hbd : u 1 * v 1 - u 0 * v 0 = 0 := by
      simp [u, v]
    have hsplit :
        (∫ w in (0 : ℝ)..1, u' w * v w) =
          -((2 * (m : ℝ) + 2) / ((2 * n + 1 : ℕ) : ℝ)) *
            ((∫ w in (0 : ℝ)..1, w ^ (2 * n) * (1 - w ^ 2) ^ m) -
              ∫ w in (0 : ℝ)..1, w ^ (2 * n) * (1 - w ^ 2) ^ (m + 1)) := by
      have hi1 : IntervalIntegrable (fun w : ℝ => w ^ (2 * n) * (1 - w ^ 2) ^ m) volume 0 1 :=
        Continuous.intervalIntegrable (by fun_prop) 0 1
      have hi2 :
          IntervalIntegrable (fun w : ℝ => w ^ (2 * n) * (1 - w ^ 2) ^ (m + 1)) volume 0 1 :=
        Continuous.intervalIntegrable (by fun_prop) 0 1
      rw [← intervalIntegral.integral_sub hi1 hi2, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun w _ => ?_
      dsimp [u', v]
      rw [pow_succ']
      ring
    have hrel :
        (∫ w in (0 : ℝ)..1, w ^ (2 * n) * (1 - w ^ 2) ^ (m + 1)) =
          (2 * (m : ℝ) + 2) / ((2 * n + 1 : ℕ) : ℝ) *
            ((∫ w in (0 : ℝ)..1, w ^ (2 * n) * (1 - w ^ 2) ^ m) -
              ∫ w in (0 : ℝ)..1, w ^ (2 * n) * (1 - w ^ 2) ^ (m + 1)) := by
      conv_lhs => rw [hL, hibp, hbd, zero_sub, hsplit, neg_mul, neg_neg]
    set I1 : ℝ := ∫ w in (0 : ℝ)..1, w ^ (2 * n) * (1 - w ^ 2) ^ (m + 1)
    set I0 : ℝ := ∫ w in (0 : ℝ)..1, w ^ (2 * n) * (1 - w ^ 2) ^ m
    have hlin : (2 * (n : ℝ) + 2 * (m : ℝ) + 3) * I1 = (2 * (m : ℝ) + 2) * I0 := by
      have hmul := congrArg (((2 * n + 1 : ℕ) : ℝ) * ·) hrel
      have hdiv :
          ((2 * n + 1 : ℕ) : ℝ) * ((2 * (m : ℝ) + 2) / ((2 * n + 1 : ℕ) : ℝ) * (I0 - I1)) =
            (2 * (m : ℝ) + 2) * (I0 - I1) := by
        field_simp
      rw [hdiv] at hmul
      push_cast at hmul
      linarith
    have hden0 : descPoch (((m : ℝ) + n : ℝ) + 1 / 2) (m + 1) ≠ 0 := by
      have hz : descPoch ((((m + n : ℤ) : ℝ)) + 1 / 2) (m + 1) ≠ 0 :=
        descPoch_halfInt_ne_zero (m + n : ℤ) (m + 1)
      push_cast at hz
      exact hz
    have hden1 :
        descPoch ((((m + 1 : ℕ) : ℝ) + n : ℝ) + 1 / 2) (m + 2) =
          ((((m + 1 : ℕ) : ℝ) + n : ℝ) + 1 / 2) *
            descPoch (((m : ℝ) + n : ℝ) + 1 / 2) (m + 1) := by
      rw [descPoch_succ_left]
      congr 2
      push_cast
      ring
    have hden1_ne : descPoch ((((m + 1 : ℕ) : ℝ) + n : ℝ) + 1 / 2) (m + 2) ≠ 0 := by
      have hz : descPoch ((((m + 1 + n : ℤ) : ℝ)) + 1 / 2) (m + 2) ≠ 0 :=
        descPoch_halfInt_ne_zero (m + 1 + n : ℤ) (m + 2)
      push_cast at hz
      simpa [add_assoc] using hz
    have hcoeff : (2 * (n : ℝ) + 2 * (m : ℝ) + 3) ≠ 0 := by positivity
    calc
      I1 = (2 * (m : ℝ) + 2) * I0 / (2 * (n : ℝ) + 2 * (m : ℝ) + 3) := by
        exact (eq_div_iff hcoeff).mpr (by rw [mul_comm I1]; exact hlin)
      _ = (2 * (m : ℝ) + 2) *
            ((1 / 2 : ℝ) * (m.factorial : ℝ) / descPoch (((m : ℝ) + n : ℝ) + 1 / 2) (m + 1)) /
            (2 * (n : ℝ) + 2 * (m : ℝ) + 3) := by rw [ih]
      _ = (1 / 2 : ℝ) * (((m + 1).factorial : ℕ) : ℝ) /
            descPoch ((((m + 1 : ℕ) : ℝ) + n : ℝ) + 1 / 2) (m + 2) := by
          rw [hden1, Nat.factorial_succ, Nat.cast_mul]
          push_cast
          field_simp
          ring

/-- Rescaled integral $\int_0^x t^{2n} (t^2 - x^2)^m \, dt$ for any real $x$. -/
theorem integral_pow_mul_sq_sub_sq_pow (n m : ℕ) (x : ℝ) :
    ∫ t in (0 : ℝ)..x, t ^ (2 * n) * (t ^ 2 - x ^ 2) ^ m =
      (1 / 2 : ℝ) * (-1 : ℝ) ^ m * (m.factorial : ℝ) /
          descPoch (((m : ℝ) + n : ℝ) + 1 / 2) (m + 1) *
        x ^ (2 * n + 2 * m + 1) := by
  have hscale :
      (∫ t in (0 : ℝ)..x, t ^ (2 * n) * (t ^ 2 - x ^ 2) ^ m) =
        x * ∫ w in (0 : ℝ)..1, (x * w) ^ (2 * n) * ((x * w) ^ 2 - x ^ 2) ^ m := by
    simpa [mul_zero, mul_one] using
      (intervalIntegral.mul_integral_comp_mul_left
        (f := fun t => t ^ (2 * n) * (t ^ 2 - x ^ 2) ^ m) (a := 0) (b := 1) x).symm
  have hfactor :
      (∫ w in (0 : ℝ)..1, (x * w) ^ (2 * n) * ((x * w) ^ 2 - x ^ 2) ^ m) =
        ((-1 : ℝ) ^ m * x ^ (2 * n + 2 * m)) *
          ∫ w in (0 : ℝ)..1, w ^ (2 * n) * (1 - w ^ 2) ^ m := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun w _ => ?_
    have hsq : (x * w) ^ 2 - x ^ 2 = -(x ^ 2 * (1 - w ^ 2)) := by ring
    rw [mul_pow, hsq, neg_eq_neg_one_mul, mul_pow, mul_pow, ← pow_mul, pow_add]
    ring
  rw [hscale, hfactor, integral_pow_mul_one_sub_sq_pow n m, pow_succ' x (2 * n + 2 * m), pow_add]
  ring

/-! ### Polynomial expansion of `fInt` and identification with `fPoly` -/

/-- Sum expansion of `fInt i m x y` by expanding `(t^2 - y^2)^m` and integrating termwise. -/
theorem fInt_eq_sum (i m : ℕ) (x y : ℝ) :
    fInt i m x y =
      (1 / 2 : ℝ) *
        ∑ u ∈ Finset.range (m + 1),
          (m.choose u : ℝ) * (-1 : ℝ) ^ u * (m.factorial : ℝ) /
              descPoch (((m : ℝ) + (i + u : ℕ) : ℝ) + 1 / 2) (m + 1) *
            x ^ (2 * m + 2 * i + 2 * u + 1) * y ^ (2 * m - 2 * u) := by
  rw [fInt_def]
  have hexp :
      (∫ t in (0 : ℝ)..x, t ^ (2 * i) * (t ^ 2 - x ^ 2) ^ m * (t ^ 2 - y ^ 2) ^ m) =
        ∫ t in (0 : ℝ)..x, ∑ u ∈ Finset.range (m + 1),
          (-(y ^ 2)) ^ (m - u) * (m.choose u : ℝ) *
            (t ^ (2 * (i + u)) * (t ^ 2 - x ^ 2) ^ m) := by
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [sub_eq_add_neg (t ^ 2) (y ^ 2), add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← pow_mul, mul_add, pow_add]
    ring
  rw [hexp, intervalIntegral.integral_finsetSum]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hum : u ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
    rw [intervalIntegral.integral_const_mul, integral_pow_mul_sq_sub_sq_pow (i + u) m x]
    have hpowy : (-(y ^ 2)) ^ (m - u) = (-1 : ℝ) ^ (m - u) * y ^ (2 * m - 2 * u) := by
      rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul, show 2 * (m - u) = 2 * m - 2 * u by omega]
    have hsign : (-1 : ℝ) ^ (m - u) * (-1 : ℝ) ^ m = (-1 : ℝ) ^ u := by
      have hex : (m - u) + m = 2 * (m - u) + u := by omega
      rw [← pow_add, hex, pow_add, pow_mul]
      norm_num
    have hxexp : 2 * (i + u) + 2 * m + 1 = 2 * m + 2 * i + 2 * u + 1 := by omega
    rw [hpowy, hxexp]
    calc
      (-1 : ℝ) ^ (m - u) * y ^ (2 * m - 2 * u) * (m.choose u : ℝ) *
          ((1 / 2 : ℝ) * (-1 : ℝ) ^ m * (m.factorial : ℝ) /
            descPoch (((m : ℝ) + ((i + u : ℕ) : ℝ)) + 1 / 2) (m + 1) *
            x ^ (2 * m + 2 * i + 2 * u + 1))
        = (1 / 2 : ℝ) *
            ((m.choose u : ℝ) * ((-1 : ℝ) ^ (m - u) * (-1 : ℝ) ^ m) * (m.factorial : ℝ) /
              descPoch (((m : ℝ) + ((i + u : ℕ) : ℝ)) + 1 / 2) (m + 1) *
              x ^ (2 * m + 2 * i + 2 * u + 1) * y ^ (2 * m - 2 * u)) := by ring
      _ = (1 / 2 : ℝ) *
            ((m.choose u : ℝ) * (-1 : ℝ) ^ u * (m.factorial : ℝ) /
              descPoch (((m : ℝ) + ((i + u : ℕ) : ℝ)) + 1 / 2) (m + 1) *
              x ^ (2 * m + 2 * i + 2 * u + 1) * y ^ (2 * m - 2 * u)) := by rw [hsign]
  · intro u _
    exact Continuous.intervalIntegrable (by fun_prop) 0 x

/-- `fInt i m x y` agrees with the evaluation of `fPoly i m` at `![x, y]`. -/
theorem fInt_eq_eval_fPoly (i m : ℕ) (x y : ℝ) :
    fInt i m x y = MvPolynomial.eval ![x, y] (MvPolynomial.map (algebraMap ℚ ℝ) (fPoly i m)) := by
  rw [fInt_eq_sum, Finset.mul_sum, fPoly_def, map_sum, map_sum]
  conv_rhs => rw [← Finset.sum_range_reflect _ (m + 1)]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hum : u ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
  simp only [Nat.add_sub_cancel, map_mul, map_pow, MvPolynomial.map_C, MvPolynomial.map_X,
    MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hxexp : 2 * (2 * m + i) - 2 * (m - u) + 1 = 2 * m + 2 * i + 2 * u + 1 := by omega
  have hyexp : 2 * (m - u) = 2 * m - 2 * u := by omega
  rw [hxexp, hyexp, coeffC_m_sub hum]
  simp only [map_div₀, map_mul, map_pow, map_natCast, map_neg, map_one, map_ofNat, descPoch_map,
    map_add, map_intCast]
  have hden :
      (((m : ℤ) + (i : ℤ) + (u : ℤ) : ℤ) : ℝ) + (1 : ℝ) / 2 =
        ((m : ℝ) + ((i + u : ℕ) : ℝ)) + 1 / 2 := by
    push_cast
    ring
  rw [hden]
  ring

/-! ### Beta-function evaluation matching `arXiv:2311.09045` -/

/-- Explicit real-part formula for $B(n + 1/2, m + 1)$:
$\frac{m!}{(m + n + 1/2)_{m+1}}$. -/
theorem re_betaIntegral_half_add_nat_add_one (n m : ℕ) :
    (Complex.betaIntegral ((n : ℂ) + 1 / 2) (m + 1)).re =
      (m.factorial : ℝ) / descPoch (((m : ℝ) + n : ℝ) + 1 / 2) (m + 1) := by
  have hu : 0 < ((n : ℂ) + 1 / 2).re := by
    have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [Complex.add_re, Complex.natCast_re, hhalf, Complex.ofReal_re]
    positivity
  rw [Complex.betaIntegral_eval_nat_add_one_right hu m]
  have hprod :
      (∏ j ∈ Finset.range (m + 1), ((n : ℂ) + 1 / 2 + (j : ℂ))) =
        ((descPoch (((m : ℝ) + n : ℝ) + 1 / 2) (m + 1) : ℝ) : ℂ) := by
    rw [descPoch_eq_prod_range, ← Finset.prod_range_reflect _ (m + 1), Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun j hj => ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp only [Nat.add_sub_cancel]
    rw [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_add, Complex.ofReal_natCast,
      Complex.ofReal_natCast, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
      Complex.ofReal_natCast]
    have hcast : ((m - j : ℕ) : ℂ) = (m : ℂ) - (j : ℂ) := by
      rw [Nat.cast_sub hjm]
    rw [hcast]
    ring
  rw [hprod, ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re]

/-- Beta-function expansion of $f_i^m(x, y)$. -/
theorem fInt_eq_sum_betaIntegral (i m : ℕ) (x y : ℝ) :
    fInt i m x y =
      (1 / 2 : ℝ) *
        ∑ u ∈ Finset.range (m + 1),
          (m.choose u : ℝ) * (-1 : ℝ) ^ u * x ^ (2 * m + 2 * i + 2 * u + 1) *
            y ^ (2 * m - 2 * u) *
            (Complex.betaIntegral (((u + i : ℕ) : ℂ) + 1 / 2) (m + 1)).re := by
  rw [fInt_eq_sum]
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [re_betaIntegral_half_add_nat_add_one (u + i) m]
  have hcomm : ((i + u : ℕ) : ℝ) = ((u + i : ℕ) : ℝ) := by rw [add_comm]
  rw [hcomm]
  ring

/-! ### Positivity, sign, and integral representations for `coeffC` -/

/-- Positivity of $\int_0^1 w^{2n} (1 - w^2)^m \, dw$ for all $n, m \in \mathbb{N}$. -/
theorem integral_one_sub_sq_pow_pos (n m : ℕ) :
    0 < ∫ w in (0 : ℝ)..1, w ^ (2 * n) * (1 - w ^ 2) ^ m := by
  rw [integral_pow_mul_one_sub_sq_pow]
  have hden : 0 < descPoch (((m : ℝ) + n : ℝ) + 1 / 2) (m + 1) := by
    have hz : 0 < descPoch ((((m + n : ℤ) : ℝ)) + 1 / 2) (m + 1) :=
      descPoch_halfInt_pos (by omega)
    push_cast at hz
    exact hz
  exact div_pos (by positivity) hden

/-- Sign of `coeffC m i k`: $(-1)^{m-k} c_{m,i,k} > 0$ for $k \le m$. -/
theorem neg_one_pow_mul_coeffC_pos {m i k : ℕ} (hk : k ≤ m) :
    0 < (-1 : ℚ) ^ (m - k) * coeffC m i k := by
  rw [coeffC_def]
  have hden : 0 < descPoch (((2 * (m : ℤ) + i - k : ℤ) : ℚ) + 1 / 2) (m + 1) :=
    descPoch_halfInt_pos (by omega)
  have hsq : (-1 : ℚ) ^ (m - k) * (-1 : ℚ) ^ (m - k) = 1 := by
    rw [← mul_pow]
    simp
  have hnum : 0 < (1 / 2 : ℚ) * (m.choose k : ℚ) * (m.factorial : ℚ) := by
    have hch : (0 : ℚ) < m.choose k := Nat.cast_pos.mpr (Nat.choose_pos hk)
    have hfac : (0 : ℚ) < m.factorial := Nat.cast_pos.mpr (Nat.factorial_pos m)
    positivity
  have h1 :
      (-1 : ℚ) ^ (m - k) *
          ((1 / 2 : ℚ) * (m.choose k : ℚ) * (-1 : ℚ) ^ (m - k) * (m.factorial : ℚ) /
            descPoch (((2 * (m : ℤ) + i - k : ℤ) : ℚ) + 1 / 2) (m + 1)) =
        (1 / 2 : ℚ) * (m.choose k : ℚ) * (m.factorial : ℚ) /
          descPoch (((2 * (m : ℤ) + i - k : ℤ) : ℚ) + 1 / 2) (m + 1) := by
    rw [← mul_div_assoc]
    congr 1
    calc
      (-1 : ℚ) ^ (m - k) *
          ((1 / 2 : ℚ) * (m.choose k : ℚ) * (-1 : ℚ) ^ (m - k) * (m.factorial : ℚ))
        = (1 / 2 : ℚ) * (m.choose k : ℚ) * (m.factorial : ℚ) *
            ((-1 : ℚ) ^ (m - k) * (-1 : ℚ) ^ (m - k)) := by ring
      _ = (1 / 2 : ℚ) * (m.choose k : ℚ) * (m.factorial : ℚ) := by rw [hsq, mul_one]
  rw [h1]
  exact div_pos hnum hden

/-- Positivity of the leading coefficient $c_{m,i,m} > 0$. -/
theorem coeffC_m_pos (m i : ℕ) : 0 < coeffC m i m := by
  simpa using neg_one_pow_mul_coeffC_pos (i := i) (le_refl m)

/-- Sign of the trailing coefficient: $(-1)^m c_{m,i,0} > 0$. -/
theorem neg_one_pow_mul_coeffC_zero_pos (m i : ℕ) : 0 < (-1 : ℚ) ^ m * coeffC m i 0 := by
  simpa using neg_one_pow_mul_coeffC_pos (i := i) (Nat.zero_le m)

private theorem ratCast_descPoch (a : ℚ) (n : ℕ) :
    ((descPoch a n : ℚ) : ℝ) = descPoch (a : ℝ) n := by
  induction n with
  | zero => simp
  | succ n ih => simp [descPoch_succ_right, ih]

/-- Integral formula for `(coeffC m i k : ℝ)` on $[0, 1]$ with $(1 - w^2)^m$ when $k \le m$. -/
theorem ratCast_coeffC_eq_integral {m i k : ℕ} (hk : k ≤ m) :
    (coeffC m i k : ℝ) =
      (m.choose k : ℝ) * (-1 : ℝ) ^ (m - k) *
        ∫ w in (0 : ℝ)..1, w ^ (2 * (m - k + i)) * (1 - w ^ 2) ^ m := by
  rw [coeffC_def, integral_pow_mul_one_sub_sq_pow (m - k + i) m]
  simp only [Rat.cast_div, Rat.cast_mul, Rat.cast_pow, Rat.cast_neg, Rat.cast_one,
    Rat.cast_natCast, Rat.cast_ofNat, ratCast_descPoch, Rat.cast_add, Rat.cast_intCast]
  have hcast :
      ((2 * (m : ℤ) + i - k : ℤ) : ℝ) + 1 / 2 =
        ((m : ℝ) + ((m - k + i : ℕ) : ℝ)) + 1 / 2 := by
    rw [Nat.cast_add, Nat.cast_sub hk]
    push_cast
    ring
  rw [hcast]
  ring

/-- Integral formula for `(coeffC m i k : ℝ)` on $[0, 1]$ with $(s^2 - 1)^m$ when $k \le m$. -/
theorem ratCast_coeffC_eq_integral_sq_sub {m i k : ℕ} (hk : k ≤ m) :
    (coeffC m i k : ℝ) =
      (m.choose k : ℝ) * (-1 : ℝ) ^ k *
        ∫ s in (0 : ℝ)..1, s ^ (2 * (m - k + i)) * (s ^ 2 - 1) ^ m := by
  rw [ratCast_coeffC_eq_integral hk]
  have hint :
      (∫ s in (0 : ℝ)..1, s ^ (2 * (m - k + i)) * (s ^ 2 - 1) ^ m) =
        (-1 : ℝ) ^ m * ∫ w in (0 : ℝ)..1, w ^ (2 * (m - k + i)) * (1 - w ^ 2) ^ m := by
    have hsq := integral_pow_mul_sq_sub_sq_pow (m - k + i) m 1
    simp only [one_pow, mul_one] at hsq
    rw [hsq, integral_pow_mul_one_sub_sq_pow]
    ring
  rw [hint]
  have hsign : (-1 : ℝ) ^ k * (-1 : ℝ) ^ m = (-1 : ℝ) ^ (m - k) := by
    have hex : k + m = 2 * k + (m - k) := by omega
    rw [← pow_add, hex, pow_add, pow_mul]
    norm_num
  calc
    (m.choose k : ℝ) * (-1 : ℝ) ^ (m - k) *
        ∫ w in (0 : ℝ)..1, w ^ (2 * (m - k + i)) * (1 - w ^ 2) ^ m
      = (m.choose k : ℝ) * ((-1 : ℝ) ^ k * (-1 : ℝ) ^ m) *
          ∫ w in (0 : ℝ)..1, w ^ (2 * (m - k + i)) * (1 - w ^ 2) ^ m := by rw [hsign]
    _ = (m.choose k : ℝ) * (-1 : ℝ) ^ k *
          ((-1 : ℝ) ^ m * ∫ w in (0 : ℝ)..1, w ^ (2 * (m - k + i)) * (1 - w ^ 2) ^ m) := by
        ring

/-- Integral formula for the Saito determinant constant $-c_{m,0,m} c_{m,1,0}$. -/
theorem neg_coeffC_0_m_mul_coeffC_1_0_eq_integral (m : ℕ) :
    -(coeffC m 0 m : ℝ) * (coeffC m 1 0 : ℝ) =
      -(-1 : ℝ) ^ m * (∫ s in (0 : ℝ)..1, (s ^ 2 - 1) ^ m) *
        ∫ s in (0 : ℝ)..1, s ^ (2 * m + 2) * (s ^ 2 - 1) ^ m := by
  have h1 := ratCast_coeffC_eq_integral_sq_sub (m := m) (i := 0) (k := m) (le_refl m)
  have h2 := ratCast_coeffC_eq_integral_sq_sub (m := m) (i := 1) (k := 0) (Nat.zero_le m)
  simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, zero_add, mul_zero, pow_zero,
    Nat.choose_zero_right, Nat.sub_zero] at h1 h2
  have hexp : 2 * (m + 1) = 2 * m + 2 := by ring
  rw [h1, h2, hexp]
  ring

/-- Nonvanishing of $c_{m,0,m} c_{m,1,0}$. -/
theorem coeffC_0_m_mul_coeffC_1_0_ne_zero (m : ℕ) :
    coeffC m 0 m * coeffC m 1 0 ≠ 0 :=
  mul_ne_zero (coeffC_ne_zero (le_refl m)) (coeffC_ne_zero (Nat.zero_le m))

end

end Papers.arxiv_2311_09045
