module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander D. Kolesnik, "Series
   representations for the characteristic function of the multidimensional Markov random
   flight", arXiv:2311.08102 (v1), https://arxiv.org/abs/2311.08102, DOI:
   https://doi.org/10.1007/s10955-024-03290-z. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2311_08102/README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.HankelAsymptotics

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Connection
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Topology.ContinuousMap.Weierstrass
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Bessel Laplace Modes, Monomial Laplace Transforms, and Lerch Uniqueness

This module establishes the closed forms, continuity, factorial majorants, and exact Laplace
transforms of the Bessel Laplace modes and monomial powers, together with Lerch's real Laplace
transform uniqueness theorem on a right half-ray, for A. D. Kolesnik, *Series representations for
the characteristic function of the multidimensional Markov random flight* (`arXiv:2311.08102v1`).

## Main declarations

* **Bessel Laplace modes and monomial Laplace transforms**:
  * `Papers.arxiv_2311_08102.besselLaplaceMode`,
    `Papers.arxiv_2311_08102.besselLaplaceMode_one` through
    `Papers.arxiv_2311_08102.besselLaplaceMode_five`,
    `Papers.arxiv_2311_08102.continuousOn_besselLaplaceMode_Ici`,
    `Papers.arxiv_2311_08102.continuousOn_besselLaplaceMode`,
    `Papers.arxiv_2311_08102.abs_besselLaplaceMode_le`,
    `Papers.arxiv_2311_08102.abs_besselLaplaceMode_le_of_nonneg`,
    `Papers.arxiv_2311_08102.integrableOn_exp_neg_mul_pow_div_factorial`,
    `Papers.arxiv_2311_08102.integral_exp_neg_mul_pow_div_factorial`,
    `Papers.arxiv_2311_08102.integrableOn_exp_neg_mul_besselLaplaceMode`,
    `Papers.arxiv_2311_08102.integral_exp_neg_mul_besselLaplaceMode`.
* **Real Laplace uniqueness**:
  * `Papers.arxiv_2311_08102.eqOn_Ioi_of_integral_exp_neg_mul_eq`,
    `Papers.arxiv_2311_08102.eqOn_Ici_of_integral_exp_neg_mul_eq`.

## Source correspondence

Correspondence with `main.tex` (`arXiv:2311.08102v1`):

* Section 3 (`\label{eq5}`, `\label{eq17}`, `\label{eq18}`, Korn–Korn Table 8.4-1 Formula 57):
  `besselLaplaceMode`, `besselLaplaceMode_one` through `besselLaplaceMode_five`,
  `continuousOn_besselLaplaceMode_Ici`, `abs_besselLaplaceMode_le`,
  `integrableOn_exp_neg_mul_besselLaplaceMode`, `integral_exp_neg_mul_besselLaplaceMode`.
* Section 4 (`\label{eq20}`, Korn–Korn Table 8.4-1 Formula 3) and inverse Laplace uniqueness:
  `integrableOn_exp_neg_mul_pow_div_factorial`, `integral_exp_neg_mul_pow_div_factorial`,
  `eqOn_Ioi_of_integral_exp_neg_mul_eq`, `eqOn_Ici_of_integral_exp_neg_mul_eq`.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_08102

open Filter MeasureTheory Set
open scoped Topology Real Polynomial

/-! ### 1. Bessel Laplace modes, factorial bounds, and exact Laplace transforms -/

section BesselLaplaceMode

/-- The `n`-th Bessel Laplace mode
`√π / Γ(n / 2) * (t / (2 * a)) ^ ((n - 1) / 2) * J_{(n - 1) / 2}(a * t)`. -/
def besselLaplaceMode (n : ℕ) (a t : ℝ) : ℝ :=
  Real.sqrt Real.pi / Real.Gamma ((n : ℝ) / 2) * (t / (2 * a)) ^ (((n : ℝ) - 1) / 2) *
    Real.besselJ (((n : ℝ) - 1) / 2) (a * t)

/-- Definitional equation for `besselLaplaceMode`. -/
theorem besselLaplaceMode_def (n : ℕ) (a t : ℝ) : besselLaplaceMode n a t =
    Real.sqrt Real.pi / Real.Gamma ((n : ℝ) / 2) * (t / (2 * a)) ^ (((n : ℝ) - 1) / 2) *
      Real.besselJ (((n : ℝ) - 1) / 2) (a * t) := by rw [besselLaplaceMode]

@[simp, grind =]
theorem besselLaplaceMode_one (a t : ℝ) : besselLaplaceMode 1 a t = Real.besselJ 0 (a * t) := by
  rw [besselLaplaceMode_def, Nat.cast_one, Real.Gamma_one_half_eq,
    div_self (Real.sqrt_pos.mpr Real.pi_pos).ne', sub_self, zero_div, Real.rpow_zero, one_mul,
    one_mul]

/-- Closed form `besselLaplaceMode 2 a t = sin (a * t) / a` for `0 < a` and `0 < t`. -/
theorem besselLaplaceMode_two {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    besselLaplaceMode 2 a t = Real.sin (a * t) / a := by
  rw [besselLaplaceMode_def, show ((2 : ℕ) : ℝ) / 2 = 1 by norm_num, Real.Gamma_one, div_one,
    show (((2 : ℕ) : ℝ) - 1) / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
    Real.besselJ_one_half (mul_pos ha ht), ← mul_assoc, ← Real.sqrt_mul Real.pi_pos.le,
    ← Real.sqrt_mul (by positivity),
    show Real.pi * (t / (2 * a)) * (2 / (Real.pi * (a * t))) = (a⁻¹) ^ 2 by
      field_simp [Real.pi_ne_zero, ha.ne', ht.ne'],
    Real.sqrt_sq (inv_pos.mpr ha).le, div_eq_mul_inv, mul_comm]

/-- Closed form `besselLaplaceMode 3 a t = t / a * J_1(a * t)`. -/
theorem besselLaplaceMode_three (a t : ℝ) :
    besselLaplaceMode 3 a t = t / a * Real.besselJ 1 (a * t) := by
  have hG : Real.Gamma (((3 : ℕ) : ℝ) / 2) = Real.sqrt Real.pi / 2 := by
    rw [show ((3 : ℕ) : ℝ) / 2 = (1 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]; ring
  rw [besselLaplaceMode_def, hG, show (((3 : ℕ) : ℝ) - 1) / 2 = 1 by norm_num, Real.rpow_one]
  congr 1; field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']

/-- Closed form `besselLaplaceMode 4 a t = t / (2 * a ^ 2) * (sin (a * t) / (a * t) - cos (a * t))`
for `0 < a` and `0 < t`. -/
theorem besselLaplaceMode_four {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    besselLaplaceMode 4 a t =
      t / (2 * a ^ 2) * (Real.sin (a * t) / (a * t) - Real.cos (a * t)) := by
  have hpow : (t / (2 * a)) ^ (3 / 2 : ℝ) = (t / (2 * a)) * Real.sqrt (t / (2 * a)) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by positivity), Real.rpow_one,
      Real.sqrt_eq_rpow]
  have hsqrt : Real.sqrt Real.pi * Real.sqrt (t / (2 * a)) *
      Real.sqrt (2 / (Real.pi * (a * t))) = a⁻¹ := by
    rw [← Real.sqrt_mul Real.pi_pos.le, ← Real.sqrt_mul (by positivity),
      show Real.pi * (t / (2 * a)) * (2 / (Real.pi * (a * t))) = (a⁻¹) ^ 2 by
        field_simp [Real.pi_ne_zero, ha.ne', ht.ne'], Real.sqrt_sq (inv_pos.mpr ha).le]
  rw [besselLaplaceMode_def, show ((4 : ℕ) : ℝ) / 2 = 1 + 1 by norm_num,
    Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one, div_one,
    show (((4 : ℕ) : ℝ) - 1) / 2 = 3 / 2 by norm_num, hpow,
    Real.besselJ_three_halves (mul_pos ha ht)]
  calc Real.sqrt Real.pi * (t / (2 * a) * Real.sqrt (t / (2 * a))) *
        (Real.sqrt (2 / (Real.pi * (a * t))) * (Real.sin (a * t) / (a * t) - Real.cos (a * t)))
      = (t / (2 * a)) * (Real.sqrt Real.pi * Real.sqrt (t / (2 * a)) *
          Real.sqrt (2 / (Real.pi * (a * t)))) *
          (Real.sin (a * t) / (a * t) - Real.cos (a * t)) := by ring
    _ = t / (2 * a ^ 2) * (Real.sin (a * t) / (a * t) - Real.cos (a * t)) := by
          rw [hsqrt]; congr 1; field_simp [ha.ne']

/-- Closed form `besselLaplaceMode 5 a t = t ^ 2 / (3 * a ^ 2) * J_2(a * t)`. -/
theorem besselLaplaceMode_five (a t : ℝ) :
    besselLaplaceMode 5 a t = t ^ 2 / (3 * a ^ 2) * Real.besselJ 2 (a * t) := by
  have hG : Real.Gamma (((5 : ℕ) : ℝ) / 2) = 3 * Real.sqrt Real.pi / 4 := by
    rw [show ((5 : ℕ) : ℝ) / 2 = (3 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]; ring
  rw [besselLaplaceMode_def, hG, show (((5 : ℕ) : ℝ) - 1) / 2 = 2 by norm_num, Real.rpow_two]
  congr 1; field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']; ring

private lemma gamma_add_nat_eq_ascPochhammer {x : ℝ} (hx : 0 < x) (j : ℕ) :
    Real.Gamma (x + j) = (ascPochhammer ℝ j).eval x * Real.Gamma x := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one (by positivity), ih,
      ascPochhammer_succ_eval]; ring

private lemma ascPochhammer_eval_nonneg {x : ℝ} (hx : 0 ≤ x) (j : ℕ) :
    0 ≤ (ascPochhammer ℝ j).eval x := by
  induction j with
  | zero => simp
  | succ j ih => rw [ascPochhammer_succ_eval]; positivity

private lemma sqrt_pi_div_gamma_duplication {n : ℕ} (hn : 1 ≤ n) (j : ℕ) :
    Real.sqrt Real.pi / (Real.Gamma ((n : ℝ) / 2) * (2 : ℝ) ^ (2 * j + n - 1) *
      Real.Gamma (((n : ℝ) + 1) / 2 + j)) =
      (ascPochhammer ℝ j).eval ((n : ℝ) / 2) / ((2 * j + n - 1).factorial : ℝ) := by
  have hn_pos : 0 < (n : ℝ) / 2 := by positivity
  have hdup := Real.Gamma_two_mul_eq ((n : ℝ) / 2 + j)
  have h2s : 2 * ((n : ℝ) / 2 + (j : ℝ)) = ((2 * j + n - 1 : ℕ) : ℝ) + 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * j + n)]; push_cast; ring
  rw [h2s, Real.Gamma_nat_eq_factorial, add_sub_cancel_right, Real.rpow_natCast,
    Real.Gamma_one_half_eq, show (n : ℝ) / 2 + (j : ℝ) + 1 / 2 = ((n : ℝ) + 1) / 2 + j by ring,
    gamma_add_nat_eq_ascPochhammer hn_pos j, ← mul_div_assoc] at hdup
  have hdup' := (eq_div_iff (Real.sqrt_pos.mpr Real.pi_pos).ne').mp hdup
  have hden : Real.Gamma ((n : ℝ) / 2) * (2 : ℝ) ^ (2 * j + n - 1) *
      Real.Gamma (((n : ℝ) + 1) / 2 + j) ≠ 0 := by positivity
  rw [div_eq_div_iff hden (by positivity : ((2 * j + n - 1).factorial : ℝ) ≠ 0)]
  linear_combination hdup'

private lemma besselLaplaceMode_eq_regularizedHGFun {n : ℕ} (hn : 1 ≤ n) {a t : ℝ} (ha : 0 < a)
    (ht : 0 ≤ t) : besselLaplaceMode n a t = Real.sqrt Real.pi / Real.Gamma ((n : ℝ) / 2) *
      (t / 2) ^ (n - 1) * (Complex.regularizedHGFun 0
        {((((n : ℝ) + 1) / 2 : ℝ) : ℂ)} (-((a * t / 2) ^ 2) : ℝ)).re := by
  set ν : ℝ := ((n : ℝ) - 1) / 2
  have hpow : (t / (2 * a)) ^ ν * (a * t / 2) ^ ν = (t / 2) ^ (n - 1) := by
    rw [← Real.mul_rpow (by positivity) (by positivity),
      show t / (2 * a) * (a * t / 2) = (t / 2) ^ 2 by field_simp [ha.ne'],
      ← Real.rpow_two, ← Real.rpow_mul (by positivity),
      show 2 * ν = ((n - 1 : ℕ) : ℝ) by dsimp [ν]; rw [Nat.cast_sub hn]; ring, Real.rpow_natCast]
  rw [besselLaplaceMode_def, Real.besselJ_eq_rpow_mul,
    show (((n : ℝ) - 1) / 2 + 1 : ℝ) = ((n : ℝ) + 1) / 2 by ring]
  linear_combination Real.sqrt Real.pi / Real.Gamma ((n : ℝ) / 2) *
    (Complex.regularizedHGFun 0 {((((n : ℝ) + 1) / 2 : ℝ) : ℂ)} (-((a * t / 2) ^ 2) : ℝ)).re * hpow

/-- Continuity of `besselLaplaceMode n a` on `[0, ∞)` for `1 ≤ n` and `0 < a`. -/
theorem continuousOn_besselLaplaceMode_Ici {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : 0 < a) :
    ContinuousOn (besselLaplaceMode n a) (Ici 0) :=
  ((continuous_const.mul ((continuous_id.div_const 2).pow (n - 1))).mul
    (Complex.continuous_regularizedHGFun_zero_singleton_ofReal_re.comp
      (f := fun t : ℝ ↦ (((n : ℝ) + 1) / 2, -((a * t / 2) ^ 2))) (by fun_prop))).continuousOn.congr
    fun _ ht ↦ besselLaplaceMode_eq_regularizedHGFun hn ha ht

/-- Continuity of `besselLaplaceMode n a` on `(0, ∞)` for `1 ≤ n` and `0 < a`. -/
theorem continuousOn_besselLaplaceMode {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : 0 < a) :
    ContinuousOn (besselLaplaceMode n a) (Ioi 0) :=
  (continuousOn_besselLaplaceMode_Ici hn ha).mono Ioi_subset_Ici_self

/-- Factorial upper bound `|besselLaplaceMode n a t| ≤ t ^ (n - 1) / (n - 1)!` for `1 ≤ n`,
`0 < a`, and `0 < t`. -/
theorem abs_besselLaplaceMode_le {n : ℕ} (hn : 1 ≤ n) {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    |besselLaplaceMode n a t| ≤ t ^ (n - 1) / ((n - 1).factorial : ℝ) := by
  set ν : ℝ := ((n : ℝ) - 1) / 2
  have hn_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hν : -1 / 2 < ν := by dsimp [ν]; linarith
  have hpref_pos : 0 < Real.sqrt Real.pi / Real.Gamma ((n : ℝ) / 2) * (t / (2 * a)) ^ ν :=
    mul_pos (div_pos (Real.sqrt_pos.mpr Real.pi_pos) (Real.Gamma_pos_of_pos (by positivity)))
      (Real.rpow_pos_of_pos (by positivity) ν)
  have hpow : (t / (2 * a)) ^ ν * (a * t / 2) ^ ν = t ^ (n - 1) / (2 : ℝ) ^ (n - 1) := by
    rw [← Real.mul_rpow (by positivity) (by positivity),
      show t / (2 * a) * (a * t / 2) = (t / 2) ^ 2 by field_simp [ha.ne'],
      ← Real.rpow_two, ← Real.rpow_mul (by positivity),
      show 2 * ν = ((n - 1 : ℕ) : ℝ) by dsimp [ν]; rw [Nat.cast_sub hn]; ring,
      Real.rpow_natCast, div_pow]
  have hdup := sqrt_pi_div_gamma_duplication hn 0
  simp only [mul_zero, zero_add, ascPochhammer_zero, Polynomial.eval_one, Nat.cast_zero,
    add_zero] at hdup
  rw [besselLaplaceMode_def, abs_mul, abs_of_pos hpref_pos]
  calc Real.sqrt Real.pi / Real.Gamma ((n : ℝ) / 2) * (t / (2 * a)) ^ ν * |Real.besselJ ν (a * t)|
      ≤ Real.sqrt Real.pi / Real.Gamma ((n : ℝ) / 2) * (t / (2 * a)) ^ ν *
          ((a * t / 2) ^ ν / Real.Gamma (ν + 1)) :=
        mul_le_mul_of_nonneg_left (Real.abs_besselJ_le_div_Gamma hν (mul_pos ha ht)) hpref_pos.le
    _ = t ^ (n - 1) * (Real.sqrt Real.pi /
          (Real.Gamma ((n : ℝ) / 2) * (2 : ℝ) ^ (n - 1) * Real.Gamma (((n : ℝ) + 1) / 2))) := by
        rw [show ν + 1 = ((n : ℝ) + 1) / 2 by dsimp [ν]; ring]
        linear_combination Real.sqrt Real.pi /
          (Real.Gamma ((n : ℝ) / 2) * Real.Gamma (((n : ℝ) + 1) / 2)) * hpow
    _ = t ^ (n - 1) / ((n - 1).factorial : ℝ) := by rw [hdup, mul_one_div]

/-- Extension of `abs_besselLaplaceMode_le` to all `0 ≤ t` (`1 ≤ n`, `0 < a`). -/
theorem abs_besselLaplaceMode_le_of_nonneg {n : ℕ} (hn : 1 ≤ n) {a t : ℝ} (ha : 0 < a)
    (ht : 0 ≤ t) : |besselLaplaceMode n a t| ≤ t ^ (n - 1) / ((n - 1).factorial : ℝ) := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · rcases eq_or_lt_of_le hn with rfl | hn2
    · simp
    · have hν : (((n : ℝ) - 1) / 2) ≠ 0 := by
        have : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn2
        linarith
      rw [besselLaplaceMode_def, zero_div, Real.zero_rpow hν, mul_zero, zero_mul, abs_zero,
        zero_pow (by omega), zero_div]
  · exact abs_besselLaplaceMode_le hn ha ht_pos

private lemma hasSum_besselLaplaceMode {n : ℕ} (hn : 1 ≤ n) {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) :
    HasSum (fun j : ℕ ↦ (-1 : ℝ) ^ j * (ascPochhammer ℝ j).eval ((n : ℝ) / 2) / (j.factorial : ℝ) *
      a ^ (2 * j) * (t ^ (2 * j + n - 1) / ((2 * j + n - 1).factorial : ℝ)))
      (besselLaplaceMode n a t) := by
  rw [besselLaplaceMode_eq_regularizedHGFun hn ha ht]
  refine ((Complex.hasSum_regularizedHGFun_zero_singleton_ofReal_re
    (((n : ℝ) + 1) / 2) (-((a * t / 2) ^ 2))).mul_left
    (Real.sqrt Real.pi / Real.Gamma ((n : ℝ) / 2) * (t / 2) ^ (n - 1))).congr_fun fun j ↦ ?_
  symm
  have hneg : (-((a * t / 2) ^ 2)) ^ j =
      (-1 : ℝ) ^ j * a ^ (2 * j) * t ^ (2 * j) / (2 : ℝ) ^ (2 * j) := by
    rw [show -((a * t / 2) ^ 2) = (-1 : ℝ) * ((a * t / 2) ^ 2) by ring, mul_pow, ← pow_mul,
      div_pow, mul_pow]; ring
  rw [hneg, div_pow]
  calc Real.sqrt Real.pi / Real.Gamma ((n : ℝ) / 2) * (t ^ (n - 1) / (2 : ℝ) ^ (n - 1)) *
        ((-1 : ℝ) ^ j * a ^ (2 * j) * t ^ (2 * j) / (2 : ℝ) ^ (2 * j) /
          ((j.factorial : ℝ) * Real.Gamma (((n : ℝ) + 1) / 2 + (j : ℝ))))
      = (-1 : ℝ) ^ j * a ^ (2 * j) * (t ^ (n - 1) * t ^ (2 * j)) / (j.factorial : ℝ) *
          (Real.sqrt Real.pi / (Real.Gamma ((n : ℝ) / 2) *
            ((2 : ℝ) ^ (n - 1) * (2 : ℝ) ^ (2 * j)) *
            Real.Gamma (((n : ℝ) + 1) / 2 + (j : ℝ)))) := by ring
    _ = _ := by
          rw [← pow_add, ← pow_add, show n - 1 + 2 * j = 2 * j + n - 1 by omega,
            sqrt_pi_div_gamma_duplication hn j]; ring

private lemma ringChoose_neg_eq_ascPochhammer (b : ℝ) (j : ℕ) :
    Ring.choose (-b) j = (-1 : ℝ) ^ j * (ascPochhammer ℝ j).eval b / (j.factorial : ℝ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hprev := (eq_div_iff (Nat.cast_ne_zero.mpr j.factorial_ne_zero)).mp ih
    have hchoose : ((j + 1 : ℕ) : ℝ) * Ring.choose (-b) (j + 1) =
        Ring.choose (-b) j * (-b - j) := by
      simpa only [Nat.choose_succ_self_right, Nat.add_sub_cancel_left, Ring.choose_one_right,
        nsmul_eq_mul] using Ring.choose_smul_choose (-b) (Nat.le_add_right j 1)
    rw [eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), pow_succ,
      ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul]
    linear_combination (j.factorial : ℝ) * hchoose - (b + (j : ℝ)) * hprev

private lemma hasSum_one_add_rpow_neg (b : ℝ) {y : ℝ} (hy : |y| < 1) :
    HasSum (fun j : ℕ ↦ (-1 : ℝ) ^ j * (ascPochhammer ℝ j).eval b / (j.factorial : ℝ) * y ^ j)
      ((1 + y) ^ (-b)) := by
  have hy_ball : y ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_dist, Real.dist_eq, sub_zero]; exact ENNReal.ofReal_lt_one.mpr hy
  have h := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := -b)).hasSum hy_ball
  rw [zero_add] at h
  exact h.congr_fun fun j ↦ by
    simp only [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul]
    rw [ringChoose_neg_eq_ascPochhammer]

/-- Integrability of `t ↦ exp (-(w * t)) * (t ^ n / n!)` on `(0, ∞)` for `0 < w`. -/
theorem integrableOn_exp_neg_mul_pow_div_factorial (n : ℕ) {w : ℝ} (hw : 0 < w) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-(w * t)) * (t ^ n / (n.factorial : ℝ))) (Ioi 0) :=
  IntegrableOn.congr_fun
    ((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi
      (a := (n : ℝ) + 1) (by positivity) hw).const_mul ((n.factorial : ℝ)⁻¹))
    (fun t _ ↦ by rw [add_sub_cancel_right, Real.rpow_natCast]; ring) measurableSet_Ioi

/-- Monomial Laplace transform: for `n : ℕ` and `0 < w`,
`∫_{0}^{∞} e^{-w t} * (t ^ n / n!) dt = (w ^ (n + 1))⁻¹`. -/
theorem integral_exp_neg_mul_pow_div_factorial (n : ℕ) {w : ℝ} (hw : 0 < w) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-(w * t)) * (t ^ n / (n.factorial : ℝ)) = (w ^ (n + 1))⁻¹ := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (n : ℝ) + 1) (by positivity) hw
  have hcongr : ∫ t in Ioi (0 : ℝ), Real.exp (-(w * t)) * (t ^ n / (n.factorial : ℝ)) =
      ((n.factorial : ℝ)⁻¹) * ∫ t in Ioi (0 : ℝ), t ^ ((n : ℝ) + 1 - 1) * Real.exp (-(w * t)) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
      rw [add_sub_cancel_right, Real.rpow_natCast]; ring
  rw [hcongr, h, Real.Gamma_nat_eq_factorial,
    show (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast, one_div, inv_pow]
  field_simp [(by positivity : (n.factorial : ℝ) ≠ 0)]

/-- Integrability of `t ↦ exp (-(w * t)) * besselLaplaceMode n a t` on `(0, ∞)` for `1 ≤ n`,
`0 < a`, and `0 < w`. -/
theorem integrableOn_exp_neg_mul_besselLaplaceMode {n : ℕ} (hn : 1 ≤ n) {a w : ℝ} (ha : 0 < a)
    (hw : 0 < w) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-(w * t)) * besselLaplaceMode n a t) (Ioi 0) :=
  (integrableOn_exp_neg_mul_pow_div_factorial (n - 1) hw).mono'
    (((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-(w * t))).continuousOn.mul
      (continuousOn_besselLaplaceMode hn ha)).aestronglyMeasurable measurableSet_Ioi)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (abs_besselLaplaceMode_le hn ha ht) (Real.exp_pos _).le)

/-- Exact Laplace transform of `besselLaplaceMode`: for `1 ≤ n`, `0 < a`, and `a < w`,
`∫_{0}^{∞} e^{-w t} besselLaplaceMode n a t dt = (w ^ 2 + a ^ 2) ^ (-n / 2)`. -/
theorem integral_exp_neg_mul_besselLaplaceMode {n : ℕ} (hn : 1 ≤ n) {a w : ℝ} (ha : 0 < a)
    (haw : a < w) : ∫ t in Ioi (0 : ℝ), Real.exp (-(w * t)) * besselLaplaceMode n a t =
      (w ^ 2 + a ^ 2) ^ (-(n : ℝ) / 2) := by
  have hw : 0 < w := ha.trans haw
  let p : ℕ → ℝ := fun j ↦ (ascPochhammer ℝ j).eval ((n : ℝ) / 2) / (j.factorial : ℝ)
  let c : ℕ → ℝ := fun j ↦ (-1 : ℝ) ^ j * p j * a ^ (2 * j)
  let F : ℕ → ℝ → ℝ := fun j t ↦
    c j * (Real.exp (-(w * t)) * (t ^ (2 * j + n - 1) / ((2 * j + n - 1).factorial : ℝ)))
  have hF_int : ∀ j : ℕ, Integrable (F j) (volume.restrict (Ioi (0 : ℝ))) := fun j ↦
    (integrableOn_exp_neg_mul_pow_div_factorial (2 * j + n - 1) hw).const_mul (c j)
  have hy_pos : 0 < (a / w) ^ 2 := by positivity
  have hy_lt : (a / w) ^ 2 < 1 := by rw [div_pow, div_lt_one (sq_pos_of_pos hw)]; nlinarith
  have hp_nn : ∀ j : ℕ, 0 ≤ p j := fun j ↦
    div_nonneg (ascPochhammer_eval_nonneg (by positivity) j) (by positivity)
  have hpow_w : ∀ j : ℕ, a ^ (2 * j) * (w ^ (2 * j + n))⁻¹ = w ^ (-(n : ℝ)) * ((a / w) ^ 2) ^ j :=
    fun j ↦ by
      rw [← pow_mul, div_pow, pow_add, mul_inv, Real.rpow_neg hw.le, Real.rpow_natCast]; ring
  have hF_norm_int : ∀ j : ℕ, ∫ t in Ioi (0 : ℝ), ‖F j t‖ =
      w ^ (-(n : ℝ)) * (p j * ((a / w) ^ 2) ^ j) := fun j ↦ by
    have hc_abs : |c j| = p j * a ^ (2 * j) := by
      dsimp only [c]; rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (hp_nn j), abs_pow, abs_of_pos ha]
    have hcongr : ∫ t in Ioi (0 : ℝ), ‖F j t‖ = |c j| * ∫ t in Ioi (0 : ℝ),
        Real.exp (-(w * t)) * (t ^ (2 * j + n - 1) / ((2 * j + n - 1).factorial : ℝ)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
      change |c j * (Real.exp (-(w * t)) *
        (t ^ (2 * j + n - 1) / ((2 * j + n - 1).factorial : ℝ)))| = _
      rw [abs_mul, abs_of_pos (mul_pos (Real.exp_pos _) (by positivity))]
    rw [hcongr, integral_exp_neg_mul_pow_div_factorial (2 * j + n - 1) hw,
      show 2 * j + n - 1 + 1 = 2 * j + n by omega, hc_abs, mul_assoc, hpow_w j]; ring
  have hsum_norm : Summable (fun j : ℕ ↦ ∫ t in Ioi (0 : ℝ), ‖F j t‖) := by
    simp_rw [hF_norm_int]
    refine ((hasSum_one_add_rpow_neg ((n : ℝ) / 2) (y := -(a / w) ^ 2)
      (by rwa [abs_neg, abs_of_pos hy_pos])).summable.mul_left (w ^ (-(n : ℝ)))).congr fun j ↦ ?_
    have h1 : (-1 : ℝ) ^ j * (-1 : ℝ) ^ j = 1 := by rw [← mul_pow, mul_neg_one, neg_neg, one_pow]
    dsimp only [p]; rw [neg_eq_neg_one_mul ((a / w) ^ 2), mul_pow]
    linear_combination w ^ (-(n : ℝ)) * p j * ((a / w) ^ 2) ^ j * h1
  have hdom := hasSum_integral_of_summable_integral_norm hF_int hsum_norm
  have htsum_eq : ∫ t in Ioi (0 : ℝ), (∑' j : ℕ, F j t) =
      ∫ t in Ioi (0 : ℝ), Real.exp (-(w * t)) * besselLaplaceMode n a t :=
    setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦
      (((hasSum_besselLaplaceMode hn ha ht.le).mul_left (Real.exp (-(w * t)))).congr_fun
        fun j ↦ by dsimp only [F, c, p]; ring).tsum_eq
  rw [htsum_eq] at hdom
  have hF_eval : ∀ j : ℕ, ∫ t in Ioi (0 : ℝ), F j t =
      w ^ (-(n : ℝ)) * ((-1 : ℝ) ^ j * p j * ((a / w) ^ 2) ^ j) := fun j ↦ by
    dsimp only [F]
    rw [integral_const_mul, integral_exp_neg_mul_pow_div_factorial (2 * j + n - 1) hw,
      show 2 * j + n - 1 + 1 = 2 * j + n by omega]
    dsimp only [c]; rw [mul_assoc, hpow_w j]; ring
  have hbin := ((hasSum_one_add_rpow_neg ((n : ℝ) / 2) (y := (a / w) ^ 2)
    (by rwa [abs_of_pos hy_pos])).mul_left (w ^ (-(n : ℝ)))).congr_fun fun j ↦
      (hF_eval j).trans (by dsimp only [p]; ring)
  rw [hdom.unique hbin, show -((n : ℝ) / 2) = -(n : ℝ) / 2 by ring,
    show w ^ (-(n : ℝ)) = (w ^ 2) ^ (-(n : ℝ) / 2) by
      rw [← Real.rpow_two, ← Real.rpow_mul hw.le, show 2 * (-(n : ℝ) / 2) = -(n : ℝ) by ring],
    ← Real.mul_rpow (by positivity) (by positivity),
    show w ^ 2 * (1 + (a / w) ^ 2) = w ^ 2 + a ^ 2 by field_simp [hw.ne']]

end BesselLaplaceMode

/-! ### 2. Uniqueness of the real Laplace transform on a right half-ray -/

section LaplaceUniqueness

private lemma integrableOn_exp_neg_mul_of_exp_bound {f : ℝ → ℝ} (hf : ContinuousOn f (Ioi 0))
    {C M s : ℝ} (hb : ∀ t > 0, |f t| ≤ C * Real.exp (M * t)) (hs : M < s) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-(s * t)) * f t) (Ioi 0) := by
  have hC : 0 ≤ C :=
    nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hb 1 zero_lt_one)) (Real.exp_pos _)
  refine ((integrableOn_exp_mul_Ioi (by linarith : -(s - M) < 0) 0).const_mul C).mono'
    (((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-(s * t))).continuousOn.mul
      hf).aestronglyMeasurable measurableSet_Ioi)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact (mul_le_mul_of_nonneg_left (hb t ht) (Real.exp_pos _).le).trans_eq
    (by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring)

private lemma continuousWithinAt_of_abs_le_majorant {ψ B : ℝ → ℝ} {s : Set ℝ} {u₀ : ℝ}
    (hψ₀ : ψ u₀ = 0) (hB_nn : ∀ x, 0 ≤ B x) (hB_cont : ContinuousAt B u₀) (hB₀ : B u₀ = 0)
    (hle : ∀ x ∈ s, |ψ x| ≤ B x) : ContinuousWithinAt ψ s u₀ :=
  Metric.continuousWithinAt_iff.mpr fun ε hε ↦ by
    obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhds_nhds.mp hB_cont ε hε
    refine ⟨δ, hδ, fun x hx hd ↦ ?_⟩
    rw [hψ₀, Real.dist_eq, sub_zero]; have hBx := hball hd
    rw [hB₀, Real.dist_eq, sub_zero, abs_of_nonneg (hB_nn x)] at hBx; exact (hle x hx).trans_lt hBx

private lemma eq_zero_of_continuousOn_integral_sq_eq_zero {ψ : ℝ → ℝ}
    (hψ_cont : ContinuousOn ψ (Icc 0 1)) (hint0 : ∫ u in (0 : ℝ)..1, ψ u * ψ u = 0)
    {u₀ : ℝ} (hu₀ : u₀ ∈ Ioo (0 : ℝ) 1) : ψ u₀ = 0 := by
  by_contra hne
  set c₀ : ℝ := ψ u₀ * ψ u₀ / 2; have hc₀ : 0 < c₀ := half_pos (mul_self_pos.mpr hne)
  obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhds_nhds.mp
    ((hψ_cont.mul hψ_cont).continuousAt (Icc_mem_nhds hu₀.1 hu₀.2)) c₀ hc₀
  set r : ℝ := min (δ / 2) (min u₀ (1 - u₀))
  have hr : 0 < r := lt_min (half_pos hδ) (lt_min hu₀.1 (sub_pos.mpr hu₀.2))
  have ha0 : 0 ≤ u₀ - r := by
    linarith [min_le_right (δ / 2) (min u₀ (1 - u₀)), min_le_left u₀ (1 - u₀)]
  have hb1 : u₀ + r ≤ 1 := by
    linarith [min_le_right (δ / 2) (min u₀ (1 - u₀)), min_le_right u₀ (1 - u₀)]
  have hii : ∀ p q : ℝ, p ∈ Icc (0 : ℝ) 1 → q ∈ Icc (0 : ℝ) 1 →
      IntervalIntegrable (fun u ↦ ψ u * ψ u) volume p q := fun p q hp hq ↦
    ((hψ_cont.mul hψ_cont).mono (uIcc_subset_Icc hp hq)).intervalIntegrable
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
    (hii 0 (u₀ - r) ⟨le_rfl, zero_le_one⟩ ⟨ha0, by linarith⟩)
    (hii (u₀ - r) 1 ⟨ha0, by linarith⟩ ⟨zero_le_one, le_rfl⟩)
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
    (hii (u₀ - r) (u₀ + r) ⟨ha0, by linarith⟩ ⟨by linarith, hb1⟩)
    (hii (u₀ + r) 1 ⟨by linarith, hb1⟩ ⟨zero_le_one, le_rfl⟩)
  have hL := intervalIntegral.integral_nonneg (μ := volume) ha0 fun u _ ↦ mul_self_nonneg (ψ u)
  have hR := intervalIntegral.integral_nonneg (μ := volume) hb1 fun u _ ↦ mul_self_nonneg (ψ u)
  have hM_ge : 2 * r * c₀ ≤ ∫ u in (u₀ - r)..(u₀ + r), ψ u * ψ u :=
    (by rw [intervalIntegral.integral_const, smul_eq_mul]; ring :
      2 * r * c₀ = ∫ _ in (u₀ - r)..(u₀ + r), c₀).trans_le
      (intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
        (hii (u₀ - r) (u₀ + r) ⟨ha0, by linarith⟩ ⟨by linarith, hb1⟩) fun x hx ↦ by
          have hrδ : r ≤ δ / 2 := min_le_left _ _
          have hdist : dist x u₀ < δ := by
            rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
          have hc := hball hdist
          rw [Real.dist_eq, abs_lt] at hc; dsimp [c₀] at hc ⊢; linarith)
  have hpos : 0 < 2 * r * c₀ := by positivity
  linarith

/-- Lerch's uniqueness theorem for real Laplace transforms on `(s₀, ∞)`: continuous functions
`f, g : ℝ → ℝ` on `(0, ∞)` with `|f t|, |g t| ≤ C * exp (M * t)` and equal Laplace transforms on
`(s₀, ∞)` agree everywhere on `(0, ∞)`. -/
theorem eqOn_Ioi_of_integral_exp_neg_mul_eq {f g : ℝ → ℝ} (hf_cont : ContinuousOn f (Ioi 0))
    (hg_cont : ContinuousOn g (Ioi 0)) {C M : ℝ} (hf_bound : ∀ t > 0, |f t| ≤ C * Real.exp (M * t))
    (hg_bound : ∀ t > 0, |g t| ≤ C * Real.exp (M * t)) (s₀ : ℝ)
    (hlap : ∀ s > s₀, ∫ t in Ioi (0 : ℝ), Real.exp (-(s * t)) * f t =
      ∫ t in Ioi (0 : ℝ), Real.exp (-(s * t)) * g t) : EqOn f g (Ioi 0) := by
  have hC : 0 ≤ C :=
    nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hf_bound 1 zero_lt_one)) (Real.exp_pos _)
  let h : ℝ → ℝ := fun t ↦ f t - g t
  have hh_cont : ContinuousOn h (Ioi 0) := hf_cont.sub hg_cont
  have hh_bound : ∀ t > 0, |h t| ≤ (2 * C) * Real.exp (M * t) := fun t ht ↦
    (abs_sub _ _).trans ((add_le_add (hf_bound t ht) (hg_bound t ht)).trans_eq (by ring))
  set s₁ : ℝ := max s₀ M + 2
  have hs₁_M : M + 2 ≤ s₁ := by dsimp [s₁]; linarith [le_max_right s₀ M]
  have hs₁_s₀ : s₀ + 2 ≤ s₁ := by dsimp [s₁]; linarith [le_max_left s₀ M]
  let ψ : ℝ → ℝ := fun u ↦ if u ∈ Ioo (0 : ℝ) 1 then u ^ s₁ * (1 - u) * h (-Real.log u) else 0
  let B : ℝ → ℝ := fun x ↦ (2 * C) * |x| ^ (s₁ - M) * |1 - x|
  have hB_cont : Continuous B :=
    (continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith))).mul
      (continuous_const.sub continuous_id).abs
  have hB_nn : ∀ x, 0 ≤ B x := fun x ↦ mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hC)
    (Real.rpow_nonneg (abs_nonneg x) _)) (abs_nonneg _)
  have hψ_le : ∀ u ∈ Icc (0 : ℝ) 1, |ψ u| ≤ B u := fun u _ ↦ by
    dsimp only [ψ, B]; split_ifs with hu_in
    · have hu0 : 0 < u := hu_in.1
      have hexp : Real.exp (M * -Real.log u) = u ^ (-M) := by
        rw [Real.rpow_def_of_pos hu0]; congr 1; ring
      rw [abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hu0 s₁),
        abs_of_pos (sub_pos.mpr hu_in.2), abs_of_pos hu0]
      exact (mul_le_mul_of_nonneg_left (hh_bound _ (neg_pos.mpr (Real.log_neg hu0 hu_in.2)))
        (mul_nonneg (Real.rpow_pos_of_pos hu0 s₁).le (sub_nonneg.mpr hu_in.2.le))).trans_eq
        (by rw [hexp, show u ^ s₁ * (1 - u) * (2 * C * u ^ (-M)) =
          2 * C * (u ^ s₁ * u ^ (-M)) * (1 - u) by ring, ← Real.rpow_add hu0, ← sub_eq_add_neg])
    · rw [abs_zero]; exact hB_nn u
  have hψ_cont : ContinuousOn ψ (Icc 0 1) := fun u hu ↦ by
    rcases eq_or_lt_of_le hu.1 with rfl | hu0
    · exact continuousWithinAt_of_abs_le_majorant (by simp [ψ]) hB_nn hB_cont.continuousAt
        (by dsimp [B]; rw [abs_zero, Real.zero_rpow (by linarith)]; ring) hψ_le
    · rcases eq_or_lt_of_le hu.2 with rfl | hu1
      · exact continuousWithinAt_of_abs_le_majorant (by simp [ψ]) hB_nn hB_cont.continuousAt
          (by simp [B]) hψ_le
      · have hin : ContinuousAt (fun x : ℝ ↦ x ^ s₁ * (1 - x) * h (-Real.log x)) u :=
          ((continuousAt_id.rpow_const (Or.inl hu0.ne')).mul
            (continuousAt_const.sub continuousAt_id)).mul
            ((hh_cont.continuousAt (isOpen_Ioi.mem_nhds (neg_pos.mpr (Real.log_neg hu0 hu1)))).comp
              (f := fun x : ℝ ↦ -Real.log x) (Real.continuousAt_log hu0.ne').neg)
        refine (hin.congr ?_).continuousWithinAt
        filter_upwards [isOpen_Ioo.mem_nhds ⟨hu0, hu1⟩] with x hx
        exact (ite_eq_left_iff.mpr fun hno ↦ absurd hx hno).symm
  have hmom : ∀ n : ℕ, ∫ u in (0 : ℝ)..1, u ^ n * ψ u = 0 := fun n ↦ by
    have himg : (Real.exp ∘ Neg.neg) '' Ioi (0 : ℝ) = Ioo (0 : ℝ) 1 := by
      ext u; simp only [mem_image, Function.comp_apply, mem_Ioi, mem_Ioo]
      exact ⟨fun ⟨t, ht, htu⟩ ↦ htu ▸ ⟨Real.exp_pos _,
          Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)⟩,
        fun ⟨hu0, hu1⟩ ↦ ⟨-Real.log u, neg_pos.mpr (Real.log_neg hu0 hu1),
          by rw [neg_neg, Real.exp_log hu0]⟩⟩
    have hsub := MeasureTheory.integral_image_eq_integral_abs_deriv_smul (s := Ioi (0 : ℝ))
      measurableSet_Ioi (f := Real.exp ∘ Neg.neg) (f' := fun t : ℝ ↦ Real.exp (-t) * (-1))
      (fun t _ ↦ ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).hasDerivWithinAt)
      (fun _ _ _ _ heq ↦ neg_injective (Real.exp_injective heq)) (fun u : ℝ ↦ u ^ n * ψ u)
    rw [himg, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one] at hsub
    rw [hsub]; set a₁ : ℝ := s₁ + (n : ℝ) + 1; set a₂ : ℝ := s₁ + (n : ℝ) + 2
    have hcongr : ∫ t in Ioi (0 : ℝ),
          |Real.exp (-t) * (-1)| • (((Real.exp ∘ Neg.neg) t) ^ n * ψ ((Real.exp ∘ Neg.neg) t)) =
        ∫ t in Ioi (0 : ℝ), (Real.exp (-(a₁ * t)) * h t - Real.exp (-(a₂ * t)) * h t) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
      dsimp only [Function.comp_apply]
      have hmem : Real.exp (-t) ∈ Ioo (0 : ℝ) 1 :=
        ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)⟩
      have hrp : (Real.exp (-t)) ^ s₁ = Real.exp (-(s₁ * t)) := by
        rw [← Real.exp_mul]; congr 1; ring
      have hnp : (Real.exp (-t)) ^ n = Real.exp (-((n : ℝ) * t)) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      have hψ_exp : ψ (Real.exp (-t)) = Real.exp (-(s₁ * t)) * (1 - Real.exp (-t)) * h t := by
        dsimp only [ψ]
        rw [ite_eq_left_iff.mpr fun hno ↦ absurd hmem hno, Real.log_exp, neg_neg, hrp]
      simp only [smul_eq_mul, abs_mul, abs_neg, abs_one, mul_one, abs_of_pos (Real.exp_pos _),
        hnp, hψ_exp]
      have he1 : Real.exp (-t) * Real.exp (-((n : ℝ) * t)) * Real.exp (-(s₁ * t)) =
          Real.exp (-(a₁ * t)) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp [a₁]; ring
      have he2 : Real.exp (-(a₁ * t)) * Real.exp (-t) = Real.exp (-(a₂ * t)) := by
        rw [← Real.exp_add]; congr 1; dsimp [a₂]; ring
      calc Real.exp (-t) * (Real.exp (-((n : ℝ) * t)) *
            (Real.exp (-(s₁ * t)) * (1 - Real.exp (-t)) * h t))
          = (Real.exp (-t) * Real.exp (-((n : ℝ) * t)) * Real.exp (-(s₁ * t))) * h t -
              (Real.exp (-t) * Real.exp (-((n : ℝ) * t)) * Real.exp (-(s₁ * t))) *
                Real.exp (-t) * h t := by ring
        _ = Real.exp (-(a₁ * t)) * h t - Real.exp (-(a₂ * t)) * h t := by rw [he1, he2]
    have heval_h : ∀ a, M < a → s₀ < a → ∫ t in Ioi (0 : ℝ), Real.exp (-(a * t)) * h t = 0 :=
      fun a haM has₀ ↦ by
        rw [show (fun t : ℝ ↦ Real.exp (-(a * t)) * h t) =
            fun t ↦ Real.exp (-(a * t)) * f t - Real.exp (-(a * t)) * g t from
            funext fun t ↦ by dsimp [h]; ring,
          integral_sub (integrableOn_exp_neg_mul_of_exp_bound hf_cont hf_bound haM)
            (integrableOn_exp_neg_mul_of_exp_bound hg_cont hg_bound haM), hlap a has₀, sub_self]
    have ha₁_M : M < a₁ := by dsimp [a₁]; linarith [n.cast_nonneg (α := ℝ)]
    have ha₂_M : M < a₂ := by dsimp [a₂]; linarith [n.cast_nonneg (α := ℝ)]
    rw [hcongr, integral_sub (integrableOn_exp_neg_mul_of_exp_bound hh_cont hh_bound ha₁_M)
        (integrableOn_exp_neg_mul_of_exp_bound hh_cont hh_bound ha₂_M),
      heval_h a₁ ha₁_M (by dsimp [a₁]; linarith [n.cast_nonneg (α := ℝ)]),
      heval_h a₂ ha₂_M (by dsimp [a₂]; linarith [n.cast_nonneg (α := ℝ)]), sub_zero]
  have hsum_range : ∀ (m : ℕ) (c : ℕ → ℝ),
      IntervalIntegrable (fun u : ℝ ↦ (∑ i ∈ Finset.range m, c i * u ^ i) * ψ u) volume 0 1 ∧
        ∫ u in (0 : ℝ)..1, (∑ i ∈ Finset.range m, c i * u ^ i) * ψ u = 0 := by
    intro m c; induction m with
    | zero => simp
    | succ m ih =>
      have hsplit : (fun u : ℝ ↦ (∑ i ∈ Finset.range (m + 1), c i * u ^ i) * ψ u) =
          fun u ↦ (∑ i ∈ Finset.range m, c i * u ^ i) * ψ u + c m * (u ^ m * ψ u) := by
        ext u; rw [Finset.sum_range_succ]; ring
      have hii2 : IntervalIntegrable (fun u : ℝ ↦ c m * (u ^ m * ψ u)) volume 0 1 :=
        (continuousOn_const.mul ((continuous_pow m).continuousOn.mul
          hψ_cont)).intervalIntegrable_of_Icc zero_le_one
      rw [hsplit]; exact ⟨ih.1.add hii2, by
        rw [intervalIntegral.integral_add ih.1 hii2, ih.2, intervalIntegral.integral_const_mul,
          hmom m, mul_zero, add_zero]⟩
  have hpoly : ∀ p : ℝ[X], ∫ u in (0 : ℝ)..1, p.eval u * ψ u = 0 := fun p ↦ by
    rw [show (fun u : ℝ ↦ p.eval u * ψ u) =
      fun u ↦ (∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * u ^ i) * ψ u from
      funext fun u ↦ by rw [Polynomial.eval_eq_sum_range]]
    exact (hsum_range (p.natDegree + 1) p.coeff).2
  let ψ_cm : C(Icc (0 : ℝ) 1, ℝ) := ⟨(Icc (0 : ℝ) 1).domRestrict ψ, hψ_cont.domRestrict⟩
  have hsq_int_zero : ∫ u in (0 : ℝ)..1, ψ u * ψ u = 0 := by
    refine eq_of_forall_dist_le fun ε hε ↦ ?_
    set K : ℝ := ‖ψ_cm‖ + 1; have hK : 0 < K := by positivity
    obtain ⟨p, hp⟩ := exists_polynomial_near_continuousMap 0 1 ψ_cm (ε / K) (div_pos hε hK)
    have hψ_ii : IntervalIntegrable (fun u ↦ ψ u * ψ u) volume 0 1 :=
      (hψ_cont.mul hψ_cont).intervalIntegrable_of_Icc zero_le_one
    have hp_ii : IntervalIntegrable (fun u ↦ p.eval u * ψ u) volume 0 1 :=
      (p.continuous.continuousOn.mul hψ_cont).intervalIntegrable_of_Icc zero_le_one
    rw [Real.dist_eq, sub_zero, show ∫ u in (0 : ℝ)..1, ψ u * ψ u =
        ∫ u in (0 : ℝ)..1, (ψ u * ψ u - p.eval u * ψ u) by
      rw [intervalIntegral.integral_sub hψ_ii hp_ii, hpoly p, sub_zero]]
    refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans
      ((intervalIntegral.integral_mono_on (g := fun _ ↦ ε) zero_le_one (hψ_ii.sub hp_ii).abs
        intervalIntegrable_const fun u hu ↦ ?_).trans_eq (by simp))
    have hp_u : |p.eval u - ψ u| ≤ ε / K := by
      simpa [ψ_cm, Real.norm_eq_abs] using
        ((ContinuousMap.norm_lt_iff _ (div_pos hε hK)).mp hp ⟨u, hu⟩).le
    have hψ_u : |ψ u| ≤ ‖ψ_cm‖ := by
      simpa [ψ_cm, Real.norm_eq_abs] using ψ_cm.norm_coe_le_norm ⟨u, hu⟩
    rw [show ψ u * ψ u - p.eval u * ψ u = (ψ u - p.eval u) * ψ u by ring, abs_mul, abs_sub_comm]
    exact ((mul_le_mul hp_u hψ_u (abs_nonneg _) (by positivity)).trans
      (mul_le_mul_of_nonneg_left (by dsimp [K]; linarith) (by positivity))).trans_eq
      (div_mul_cancel₀ ε hK.ne')
  intro t (ht : 0 < t); set u : ℝ := Real.exp (-t)
  have hu_mem : u ∈ Ioo (0 : ℝ) 1 :=
    ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)⟩
  have hψu := eq_zero_of_continuousOn_integral_sq_eq_zero hψ_cont hsq_int_zero hu_mem
  dsimp only [ψ] at hψu
  rw [ite_eq_left_iff.mpr fun hno ↦ absurd hu_mem hno,
    show -Real.log u = t by dsimp [u]; rw [Real.log_exp, neg_neg]] at hψu
  exact sub_eq_zero.mp ((mul_eq_zero.mp hψu).resolve_left
    (mul_ne_zero (Real.rpow_pos_of_pos hu_mem.1 s₁).ne' (sub_pos.mpr hu_mem.2).ne'))

/-- Closed-half-line corollary of `eqOn_Ioi_of_integral_exp_neg_mul_eq`: continuous functions on
`[0, ∞)` with exponential bounds on `(0, ∞)` and equal Laplace transforms on `(s₀, ∞)` agree on
`[0, ∞)`. -/
theorem eqOn_Ici_of_integral_exp_neg_mul_eq {f g : ℝ → ℝ} (hf_cont : ContinuousOn f (Ici 0))
    (hg_cont : ContinuousOn g (Ici 0)) {C M : ℝ} (hf_bound : ∀ t > 0, |f t| ≤ C * Real.exp (M * t))
    (hg_bound : ∀ t > 0, |g t| ≤ C * Real.exp (M * t)) (s₀ : ℝ)
    (hlap : ∀ s > s₀, ∫ t in Ioi (0 : ℝ), Real.exp (-(s * t)) * f t =
      ∫ t in Ioi (0 : ℝ), Real.exp (-(s * t)) * g t) : EqOn f g (Ici 0) :=
  (eqOn_Ioi_of_integral_exp_neg_mul_eq (hf_cont.mono Ioi_subset_Ici_self)
    (hg_cont.mono Ioi_subset_Ici_self) hf_bound hg_bound s₀ hlap).of_subset_closure
    hf_cont hg_cont Ioi_subset_Ici_self (by rw [closure_Ioi])

end LaplaceUniqueness

end Papers.arxiv_2311_08102

end
