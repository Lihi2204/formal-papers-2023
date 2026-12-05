module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janez Komelj, "The Bivariate Normal
   Integral via Owen's T Function as a Modified Euler's Arctangent Series", arXiv:2312.00011
   (v2), https://arxiv.org/abs/2312.00011, DOI: https://doi.org/10.4236/ajcm.2023.134026.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
public import PaperLib.Data.Nat.DoubleFactorial
public import Mathlib.Analysis.Real.Pi.Leibniz
public import Mathlib.Basic.Real.Sign
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import TauCeti.Probability.Distributions.Gaussian.OwensT

import PaperLib.Analysis.SpecialFunctions.CentralBinom
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Euler's Arctangent Series, Wallis–Gautschi Bounds, and Arcsine Arctangent Series

This module formalizes half-integer factorial/gamma bridges, Wallis–Gautschi two-sided bounds on
even-to-odd double-factorial ratios, Euler's globally convergent arctangent series, parametric
remainder bounds on $n \in \mathbb{N}_{-1}$, the reciprocal Euler arctangent series, and the
arcsine-based faster arctangent series for Janez Komelj, "The Bivariate Normal Integral via Owen's
$T$ Function as a Modified Euler's Arctangent Series", arXiv:2312.00011v2, under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2312.00011».odd_doubleFactorial_mul_two_pow_mul_factorial`,
  `Papers.«arxiv-2312.00011».gamma_nat_add_one_half_eq_doubleFactorial`:
  half-integer double-factorial and Gamma identities complementing `Int.doubleFactorial`.
* `Papers.«arxiv-2312.00011».evenOddDoubleFactorialRatio`,
  `Papers.«arxiv-2312.00011».integral_sin_pow_odd_half_pi`,
  `Papers.«arxiv-2312.00011».integral_one_sub_sq_pow`,
  `Papers.«arxiv-2312.00011».evenOddDoubleFactorialRatio_wallis_bounds`,
  `Papers.«arxiv-2312.00011».not_summable_evenOddDoubleFactorialRatio`:
  even-to-odd double-factorial ratios $(2k)!! / (2k + 1)!!$, integral representations, strict
  Wallis–Gautschi bounds, and harmonic divergence.
* `Papers.«arxiv-2312.00011».eulerArctanParamSum`,
  `Papers.«arxiv-2312.00011».eulerArctanPartialSum`,
  `Papers.«arxiv-2312.00011».eulerArctanRemainder`,
  `Papers.«arxiv-2312.00011».eulerArctanBound`:
  parametric Euler tail series $S(r, \alpha, m)$, integral representation and sharp bounds,
  Euler's arctangent series, truncation remainder bounds for $n \ge -1$, reciprocal Euler
  arctangent series for $r \ne 0$, and the faster arcsine-based arctangent series.

## Source correspondence

* `OwenTjk.tex` (`arXiv:2312.00011v2`):
  - Section 2, line 183: `odd_doubleFactorial_cast_eq` (with $(-1)!! = 1$ via
    `Int.doubleFactorial`).
  - Section 3, Lemma 1 and Eqs. `(19)`–`(22)` (`\eqref{Euler1}`–`\eqref{Euler4}`), plus lines
    322–327: `eulerArctanParamSum_eq_integral`, `eulerArctanParamSum_bounds`,
    `hasSum_euler_arctan`, `eulerArctanBound_eq_toNat`,
    `eulerArctanRemainder_bounds`, `hasSum_euler_arctan_inv`,
    `euler_arctan_inv_remainder_bounds`.
  - Section 5, line 640: `evenOddDoubleFactorialRatio_wallis_bounds`.
  - Section 7, lines 919–926, Eq. `(42)` (`\eqref{Eq:arctan}`): `hasSum_arctan_arcsin`,
    `hasSum_arctan_arcsin_factorial`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped Nat Topology Interval NNReal

namespace Papers.arxiv_2312_00011

/-! ### 1. Double-factorial bridges, even-to-odd ratios, and Wallis–Gautschi bounds -/

/-- Exact factorial identity `(2 * k - 1)‼ * 2 ^ k * k ! = (2 * k)!` for all `k : ℕ`. -/
theorem odd_doubleFactorial_mul_two_pow_mul_factorial (k : ℕ) :
    (2 * k - 1)‼ * 2 ^ k * k ! = (2 * k)! := by
  cases k with
  | zero => simp
  | succ m =>
    have h1 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, h1,
      Nat.factorial_eq_mul_doubleFactorial (2 * m + 1), ← h1, Nat.doubleFactorial_two_mul (m + 1)]
    ring

/-- Real-cast form `((2 * k - 1)‼ : ℝ) = (2 * k)! / (2 ^ k * k!)` for all `k : ℕ`. -/
theorem odd_doubleFactorial_cast_eq (k : ℕ) :
    ((2 * k - 1)‼ : ℝ) = ((2 * k)! : ℝ) / ((2 : ℝ) ^ k * (k ! : ℝ)) := by
  have h := congrArg (Nat.cast (R := ℝ)) (odd_doubleFactorial_mul_two_pow_mul_factorial k)
  push_cast at h
  rw [eq_div_iff (by positivity : (2 : ℝ) ^ k * (k ! : ℝ) ≠ 0)]; linarith

/-- Half-integer Gamma identity `Γ(k + 1 / 2) = (2 * k - 1)‼ * √π / 2 ^ k` for all `k : ℕ`. -/
theorem gamma_nat_add_one_half_eq_doubleFactorial (k : ℕ) :
    Real.Gamma ((k : ℝ) + 1 / 2) = ((2 * k - 1)‼ : ℝ) * √Real.pi / (2 : ℝ) ^ k := by
  rw [Real.Gamma_nat_add_half_eq_factorial k, odd_doubleFactorial_cast_eq k,
    show (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k by rw [← mul_pow]; norm_num]
  have h2 : (2 : ℝ) ^ k ≠ 0 := by positivity
  have hf : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp [h2, hf]

/-- The even-to-odd double-factorial ratio `(2 * k)‼ / (2 * k + 1)‼`. -/
def evenOddDoubleFactorialRatio (k : ℕ) : ℝ := ((2 * k)‼ : ℝ) / ((2 * k + 1)‼ : ℝ)

/-- Definitional unfolding of `evenOddDoubleFactorialRatio`. -/
theorem evenOddDoubleFactorialRatio_def (k : ℕ) :
    evenOddDoubleFactorialRatio k = ((2 * k)‼ : ℝ) / ((2 * k + 1)‼ : ℝ) := by rfl

/-- Evaluation `evenOddDoubleFactorialRatio 0 = 1`. -/
@[simp, grind =]
theorem evenOddDoubleFactorialRatio_zero : evenOddDoubleFactorialRatio 0 = 1 := by
  simp [evenOddDoubleFactorialRatio]

/-- Evaluation `evenOddDoubleFactorialRatio 1 = 2 / 3`. -/
@[simp, grind =]
theorem evenOddDoubleFactorialRatio_one : evenOddDoubleFactorialRatio 1 = 2 / 3 := by
  norm_num [evenOddDoubleFactorialRatio, Nat.doubleFactorial]

/-- Multiplicative step recurrence for `evenOddDoubleFactorialRatio`. -/
theorem evenOddDoubleFactorialRatio_succ (k : ℕ) :
    evenOddDoubleFactorialRatio (k + 1) =
      (2 * (k : ℝ) + 2) / (2 * (k : ℝ) + 3) * evenOddDoubleFactorialRatio k := by
  rw [evenOddDoubleFactorialRatio_def, evenOddDoubleFactorialRatio_def,
    show 2 * (k + 1) = 2 * k + 2 by ring, show 2 * k + 2 + 1 = (2 * k + 1) + 2 by ring,
    Nat.doubleFactorial_add_two, Nat.doubleFactorial_add_two]
  push_cast
  rw [mul_div_mul_comm]
  norm_num [add_assoc]

/-- Strict positivity of `evenOddDoubleFactorialRatio k`. -/
theorem evenOddDoubleFactorialRatio_pos (k : ℕ) : 0 < evenOddDoubleFactorialRatio k :=
  div_pos (Nat.cast_pos.mpr (Nat.doubleFactorial_pos _))
    (Nat.cast_pos.mpr (Nat.doubleFactorial_pos _))

/-- Nonnegativity of `evenOddDoubleFactorialRatio k`. -/
theorem evenOddDoubleFactorialRatio_nonneg (k : ℕ) : 0 ≤ evenOddDoubleFactorialRatio k :=
  (evenOddDoubleFactorialRatio_pos k).le

/-- Strict antitonicity of `evenOddDoubleFactorialRatio`. -/
theorem strictAnti_evenOddDoubleFactorialRatio : StrictAnti evenOddDoubleFactorialRatio :=
  strictAnti_nat_of_succ_lt fun k ↦ by
    rw [evenOddDoubleFactorialRatio_succ]
    have hpos := evenOddDoubleFactorialRatio_pos k
    have hfrac : (2 * (k : ℝ) + 2) / (2 * (k : ℝ) + 3) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    nlinarith

/-- Upper bound `evenOddDoubleFactorialRatio k ≤ 1` for every `k : ℕ`. -/
theorem evenOddDoubleFactorialRatio_le_one (k : ℕ) : evenOddDoubleFactorialRatio k ≤ 1 := by
  simpa using strictAnti_evenOddDoubleFactorialRatio.antitone (Nat.zero_le k)

/-- Representation `evenOddDoubleFactorialRatio k = 2 ^ k * k ! / (2 * k + 1)‼`. -/
theorem evenOddDoubleFactorialRatio_eq_two_pow_mul_factorial_div (k : ℕ) :
    evenOddDoubleFactorialRatio k = (2 : ℝ) ^ k * (k ! : ℝ) / ((2 * k + 1)‼ : ℝ) := by
  rw [evenOddDoubleFactorialRatio_def, Nat.doubleFactorial_two_mul]; push_cast; rfl

/-- Pure factorial representation
`evenOddDoubleFactorialRatio k = (2 ^ k * k !) ^ 2 / (2 * k + 1)!`. -/
theorem evenOddDoubleFactorialRatio_eq_sq_div_factorial (k : ℕ) :
    evenOddDoubleFactorialRatio k = ((2 : ℝ) ^ k * (k ! : ℝ)) ^ 2 / ((2 * k + 1)! : ℝ) := by
  rw [evenOddDoubleFactorialRatio_def]
  have hcast : ((2 * k + 1)! : ℝ) = ((2 * k + 1)‼ : ℝ) * ((2 * k)‼ : ℝ) :=
    mod_cast Nat.factorial_eq_mul_doubleFactorial (2 * k)
  have hev : ((2 * k)‼ : ℝ) = (2 : ℝ) ^ k * (k ! : ℝ) := mod_cast Nat.doubleFactorial_two_mul k
  have hne : ((2 * k)‼ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos _).ne'
  have hodd_ne : ((2 * k + 1)‼ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos _).ne'
  rw [hcast, ← hev]; field_simp [hne, hodd_ne]

/-- Trigonometric integral
`∫ t in 0..(π / 2), sin t ^ (2 * k + 1) = evenOddDoubleFactorialRatio k`. -/
theorem integral_sin_pow_odd_half_pi (k : ℕ) :
    (∫ t in (0 : ℝ)..(Real.pi / 2), Real.sin t ^ (2 * k + 1)) =
      evenOddDoubleFactorialRatio k := by
  induction k with
  | zero => simp [integral_sin]
  | succ m ih =>
    have hstep := integral_sin_pow (a := 0) (b := Real.pi / 2) (2 * m + 1)
    rw [show 2 * m + 1 + 2 = 2 * (m + 1) + 1 by ring] at hstep
    rw [hstep, Real.sin_zero, Real.cos_pi_div_two, mul_zero, zero_pow (by positivity), zero_mul,
      sub_zero, zero_div, zero_add, ih, evenOddDoubleFactorialRatio_succ]
    push_cast; ring

/-- Cosine-power integral
`∫ t in 0..(π / 2), cos t ^ (2 * k + 1) = evenOddDoubleFactorialRatio k`. -/
theorem integral_cos_pow_odd_half_pi (k : ℕ) :
    (∫ t in (0 : ℝ)..(Real.pi / 2), Real.cos t ^ (2 * k + 1)) =
      evenOddDoubleFactorialRatio k := by
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun t : ℝ ↦ Real.sin t ^ (2 * k + 1)) (Real.pi / 2) (a := 0) (b := Real.pi / 2)
  simp only [sub_zero, sub_self, Real.sin_pi_div_two_sub] at hsub
  rw [hsub, integral_sin_pow_odd_half_pi]

/-- Algebraic integral `∫ x in 0..1, (1 - x ^ 2) ^ k = evenOddDoubleFactorialRatio k`. -/
theorem integral_one_sub_sq_pow (k : ℕ) :
    (∫ x in (0 : ℝ)..1, (1 - x ^ 2) ^ k) = evenOddDoubleFactorialRatio k := by
  have hsub := intervalIntegral.integral_comp_mul_deriv
    (f := Real.sin) (f' := Real.cos) (g := fun x : ℝ ↦ (1 - x ^ 2) ^ k)
    (a := 0) (b := Real.pi / 2)
    (fun t _ ↦ Real.hasDerivAt_sin t) Real.continuous_cos.continuousOn (by fun_prop)
  simp only [Real.sin_zero, Real.sin_pi_div_two, Function.comp_apply] at hsub
  rw [← hsub, ← integral_cos_pow_odd_half_pi k]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [← Real.cos_sq', ← pow_mul, mul_comm 2 k, pow_succ']
  ring

private lemma integral_sin_pow_half_pi_strictAnti :
    StrictAnti (fun m : ℕ ↦ ∫ t in (0 : ℝ)..(Real.pi / 2), Real.sin t ^ m) :=
  strictAnti_nat_of_succ_lt fun m ↦ by
    have hsub := (intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun t : ℝ ↦ Real.sin t ^ m).intervalIntegrable
        (μ := volume) 0 (Real.pi / 2))
      ((by fun_prop : Continuous fun t : ℝ ↦ Real.sin t ^ (m + 1)).intervalIntegrable
        (μ := volume) 0 (Real.pi / 2))).symm
    suffices 0 < ∫ t in (0 : ℝ)..(Real.pi / 2), (Real.sin t ^ m - Real.sin t ^ (m + 1)) by
      linarith
    refine intervalIntegral.integral_pos (by positivity)
      (by fun_prop : Continuous fun t : ℝ ↦ Real.sin t ^ m - Real.sin t ^ (m + 1)).continuousOn
      (fun t ht ↦ ?_) ⟨Real.pi / 4, ⟨by positivity, by linarith [Real.pi_pos]⟩, ?_⟩
    · exact sub_nonneg.mpr (pow_le_pow_of_le_one
        (Real.sin_nonneg_of_nonneg_of_le_pi ht.1.le (by linarith [ht.2, Real.pi_pos]))
        (Real.sin_le_one t) (Nat.le_succ m))
    · have hs0 : 0 < Real.sin (Real.pi / 4) := by rw [Real.sin_pi_div_four]; positivity
      have hs1 : Real.sin (Real.pi / 4) < 1 := by
        rw [Real.sin_pi_div_four]
        have h2 : √2 < 2 := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
          exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        linarith
      rw [pow_succ, sub_pos]; exact mul_lt_of_lt_one_right (pow_pos hs0 m) hs1

private lemma wallis_half_pi_prod (k : ℕ) :
    (∫ t in (0 : ℝ)..(Real.pi / 2), Real.sin t ^ (2 * k)) *
        evenOddDoubleFactorialRatio k = Real.pi / (2 * (2 * (k : ℝ) + 1)) := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hstep := integral_sin_pow (a := 0) (b := Real.pi / 2) (2 * m)
    rw [show 2 * m + 2 = 2 * (m + 1) by ring] at hstep
    rw [hstep, Real.sin_zero, Real.cos_pi_div_two, mul_zero, zero_pow (by positivity),
      zero_mul, sub_zero, zero_div, zero_add, evenOddDoubleFactorialRatio_succ]
    push_cast
    have hd2 : 2 * (m : ℝ) + 2 ≠ 0 := by positivity
    have hd1 : 2 * (m : ℝ) + 1 ≠ 0 := by positivity
    have hd3 : 2 * (m : ℝ) + 3 ≠ 0 := by positivity
    have hcancel : (2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2) *
        (∫ x in (0 : ℝ)..(Real.pi / 2), Real.sin x ^ (2 * m)) *
        ((2 * (m : ℝ) + 2) / (2 * (m : ℝ) + 3) * evenOddDoubleFactorialRatio m) =
        ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 3)) *
          ((∫ x in (0 : ℝ)..(Real.pi / 2), Real.sin x ^ (2 * m)) *
            evenOddDoubleFactorialRatio m) := by field_simp [hd2]
    rw [hcancel, ih]; field_simp [hd1, hd3]; ring

/-- Strict Wallis–Gautschi inequality for the even-to-odd double-factorial ratio:
for every `k : ℕ`,
`√(k * π) / (2 * k + 1) < (2 * k)‼ / (2 * k + 1)‼ < √((k + 1) * π) / (2 * k + 1)`. -/
theorem evenOddDoubleFactorialRatio_wallis_bounds (k : ℕ) :
    √((k : ℝ) * Real.pi) / (2 * (k : ℝ) + 1) < evenOddDoubleFactorialRatio k ∧
      evenOddDoubleFactorialRatio k < √(((k : ℝ) + 1) * Real.pi) / (2 * (k : ℝ) + 1) := by
  let I : ℕ → ℝ := fun m ↦ ∫ t in (0 : ℝ)..(Real.pi / 2), Real.sin t ^ m
  have hI_odd : I (2 * k + 1) = evenOddDoubleFactorialRatio k := integral_sin_pow_odd_half_pi k
  have hpos : 0 < evenOddDoubleFactorialRatio k := evenOddDoubleFactorialRatio_pos k
  have hlt_upper : I (2 * k + 1) < I (2 * k) :=
    integral_sin_pow_half_pi_strictAnti (Nat.lt_succ_self (2 * k))
  have hlt_lower : I (2 * k + 2) < I (2 * k + 1) :=
    integral_sin_pow_half_pi_strictAnti (Nat.lt_succ_self (2 * k + 1))
  have hprod1 : I (2 * k) * evenOddDoubleFactorialRatio k = Real.pi / (2 * (2 * (k : ℝ) + 1)) :=
    wallis_half_pi_prod k
  have hprod2_simp : I (2 * k + 2) * evenOddDoubleFactorialRatio k =
      Real.pi / (4 * ((k : ℝ) + 1)) := by
    have h0 := wallis_half_pi_prod (k + 1)
    change I (2 * (k + 1)) * evenOddDoubleFactorialRatio (k + 1) = _ at h0
    rw [show 2 * (k + 1) = 2 * k + 2 by ring, evenOddDoubleFactorialRatio_succ] at h0
    push_cast at h0
    rw [show 2 * ((k : ℝ) + 1) + 1 = 2 * (k : ℝ) + 3 by ring] at h0
    have hd2 : 2 * (k : ℝ) + 2 ≠ 0 := by positivity
    have hd3 : 2 * (k : ℝ) + 3 ≠ 0 := by positivity
    field_simp [hd2, hd3] at h0
    rw [eq_div_iff (by positivity : 4 * ((k : ℝ) + 1) ≠ 0)]; linarith
  constructor
  · have hsq_gt : ((k : ℝ) * Real.pi) / (2 * (k : ℝ) + 1) ^ 2 <
        evenOddDoubleFactorialRatio k ^ 2 := by
      have h1 : (k : ℝ) * Real.pi / (2 * (k : ℝ) + 1) ^ 2 < Real.pi / (4 * ((k : ℝ) + 1)) := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith [Real.pi_pos]
      have h2 : Real.pi / (4 * ((k : ℝ) + 1)) < evenOddDoubleFactorialRatio k ^ 2 := by
        rw [← hprod2_simp, sq]; simpa [hI_odd] using mul_lt_mul_of_pos_right hlt_lower hpos
      exact h1.trans h2
    rw [← Real.sqrt_sq (by positivity : 0 ≤ √((k : ℝ) * Real.pi) / (2 * (k : ℝ) + 1)),
      ← Real.sqrt_sq hpos.le]
    refine Real.sqrt_lt_sqrt (sq_nonneg _) ?_
    rwa [div_pow, Real.sq_sqrt (by positivity)]
  · have hsq_lt : evenOddDoubleFactorialRatio k ^ 2 <
        (((k : ℝ) + 1) * Real.pi) / (2 * (k : ℝ) + 1) ^ 2 := by
      have h1 : evenOddDoubleFactorialRatio k ^ 2 < Real.pi / (2 * (2 * (k : ℝ) + 1)) := by
        rw [← hprod1, sq]; simpa [hI_odd] using mul_lt_mul_of_pos_right hlt_upper hpos
      have h2 : Real.pi / (2 * (2 * (k : ℝ) + 1)) <
          (((k : ℝ) + 1) * Real.pi) / (2 * (k : ℝ) + 1) ^ 2 := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith [Real.pi_pos]
      exact h1.trans h2
    rw [← Real.sqrt_sq hpos.le,
      ← Real.sqrt_sq (by positivity : 0 ≤ √(((k : ℝ) + 1) * Real.pi) / (2 * (k : ℝ) + 1))]
    refine Real.sqrt_lt_sqrt (sq_nonneg _) ?_
    rwa [div_pow, Real.sq_sqrt (by positivity)]

/-- Harmonic lower bound `1 / (2 * k + 1) ≤ evenOddDoubleFactorialRatio k`. -/
theorem inv_two_mul_add_one_le_evenOddDoubleFactorialRatio (k : ℕ) :
    1 / (2 * (k : ℝ) + 1) ≤ evenOddDoubleFactorialRatio k := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · have hk1 : (1 : ℝ) ≤ (k : ℝ) := mod_cast Nat.pos_of_ne_zero hk
    have hsqrt : (1 : ℝ) ≤ √((k : ℝ) * Real.pi) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by nlinarith [Real.pi_gt_three])
    exact (div_le_div_of_nonneg_right hsqrt (by positivity)).trans
      (evenOddDoubleFactorialRatio_wallis_bounds k).1.le

/-- Divergence `¬ Summable evenOddDoubleFactorialRatio`. -/
theorem not_summable_evenOddDoubleFactorialRatio : ¬ Summable evenOddDoubleFactorialRatio := by
  intro hsum
  have hlow : Summable (fun k : ℕ ↦ (1 : ℝ) / (2 * ((k : ℝ) + 1))) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦
      (one_div_le_one_div_of_le (by positivity) (by linarith)).trans
        (inv_two_mul_add_one_le_evenOddDoubleFactorialRatio k)) hsum
  have hharm : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)⁻¹) :=
    (hlow.mul_left 2).congr fun k ↦ by
      push_cast; field_simp [show (k : ℝ) + 1 ≠ 0 by positivity]
  exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1).mp hharm)

/-! ### 2. Euler's arctangent series, remainder bounds, and arcsin series -/

/-- Parametric Euler tail sum
`S(r, α, m) = ∑' k : ℕ, ((2(m+k))‼ / (2(m+k)+1)‼) * (α * r ^ 2 / (1 + r ^ 2)) ^ (m + k)`. -/
def eulerArctanParamSum (r α : ℝ) (m : ℕ) : ℝ :=
  ∑' k : ℕ, evenOddDoubleFactorialRatio (m + k) * (α * r ^ 2 / (1 + r ^ 2)) ^ (m + k)

/-- Definitional unfolding of `eulerArctanParamSum`. -/
theorem eulerArctanParamSum_def (r α : ℝ) (m : ℕ) :
    eulerArctanParamSum r α m =
      ∑' k : ℕ, evenOddDoubleFactorialRatio (m + k) * (α * r ^ 2 / (1 + r ^ 2)) ^ (m + k) := by rfl

/-- Summability of the parametric Euler tail series for all `r : ℝ` and `|α| ≤ 1`. -/
theorem summable_eulerArctanParamTerm (r : ℝ) {α : ℝ} (hα : |α| ≤ 1) (m : ℕ) :
    Summable (fun k : ℕ ↦
      evenOddDoubleFactorialRatio (m + k) * (α * r ^ 2 / (1 + r ^ 2)) ^ (m + k)) := by
  set q : ℝ := |α| * r ^ 2 / (1 + r ^ 2)
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := by rw [div_lt_one (by positivity)]; nlinarith [sq_nonneg r]
  refine ((summable_geometric_of_lt_one hq0 hq1).mul_left (q ^ m)).of_norm_bounded fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (evenOddDoubleFactorialRatio_pos _), abs_pow,
    abs_div, abs_mul, abs_sq, abs_of_pos (by positivity : 0 < 1 + r ^ 2), ← pow_add]
  exact mul_le_of_le_one_left (pow_nonneg hq0 _) (evenOddDoubleFactorialRatio_le_one _)

/-- Integral representation of `eulerArctanParamSum r α m` on `0 ≤ α ≤ 1`. -/
theorem eulerArctanParamSum_eq_integral (r : ℝ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (m : ℕ) :
    eulerArctanParamSum r α m =
      (1 + r ^ 2) * (α * r ^ 2 / (1 + r ^ 2)) ^ m *
        ∫ x in (0 : ℝ)..1,
          (1 - x ^ 2) ^ m / (1 + (1 - α) * r ^ 2 + α * r ^ 2 * x ^ 2) := by
  set p : ℝ := α * r ^ 2 / (1 + r ^ 2)
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p < 1 := by rw [div_lt_one (by positivity)]; nlinarith [sq_nonneg r]
  let F : ℕ → ℝ → ℝ := fun k x ↦ (p * (1 - x ^ 2)) ^ (m + k)
  have hterm : ∀ k : ℕ,
      evenOddDoubleFactorialRatio (m + k) * p ^ (m + k) = ∫ x in (0 : ℝ)..1, F k x := fun k ↦ by
    simp only [F, mul_pow]; rw [intervalIntegral.integral_const_mul, integral_one_sub_sq_pow,
      mul_comm]
  have h1a : 0 ≤ (1 - α) * r ^ 2 := mul_nonneg (sub_nonneg.mpr hα1) (sq_nonneg r)
  have hden_pos : ∀ x : ℝ, 0 < 1 + (1 - α) * r ^ 2 + α * r ^ 2 * x ^ 2 := fun x ↦ by
    have h2 : 0 ≤ α * r ^ 2 * x ^ 2 := by positivity
    linarith
  have hpt : ∀ x ∈ Ι (0 : ℝ) 1,
      HasSum (fun k : ℕ ↦ F k x)
        ((1 + r ^ 2) * p ^ m *
          ((1 - x ^ 2) ^ m / (1 + (1 - α) * r ^ 2 + α * r ^ 2 * x ^ 2))) := by
    intro x hx; rw [uIoc_of_le zero_le_one] at hx
    have hx1 : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hx2 : 1 - x ^ 2 ≤ 1 := by nlinarith [sq_nonneg x]
    set qx : ℝ := p * (1 - x ^ 2)
    have hg := (hasSum_geometric_of_lt_one (mul_nonneg hp0 hx1)
      ((mul_le_of_le_one_right hp0 hx2).trans_lt hp1)).mul_left (qx ^ m)
    have hval : qx ^ m * (1 - qx)⁻¹ =
        (1 + r ^ 2) * p ^ m *
          ((1 - x ^ 2) ^ m / (1 + (1 - α) * r ^ 2 + α * r ^ 2 * x ^ 2)) := by
      have h1sub : 1 - qx = (1 + (1 - α) * r ^ 2 + α * r ^ 2 * x ^ 2) / (1 + r ^ 2) := by
        dsimp [qx, p]; field_simp [show 1 + r ^ 2 ≠ 0 by positivity]; ring
      rw [h1sub, inv_div]; dsimp [qx]; rw [mul_pow]
      field_simp [(hden_pos x).ne']
    rw [← hval]; exact hg.congr_fun fun k ↦ by dsimp [F, qx]; rw [pow_add]
  have hdom : HasSum (fun k : ℕ ↦ ∫ x in (0 : ℝ)..1, F k x)
      (∫ x in (0 : ℝ)..1, (1 + r ^ 2) * p ^ m *
        ((1 - x ^ 2) ^ m / (1 + (1 - α) * r ^ 2 + α * r ^ 2 * x ^ 2))) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun k _ ↦ p ^ (m + k)) (fun k ↦ (by fun_prop : Continuous (F k)).aestronglyMeasurable)
      (fun k ↦ ae_of_all _ fun x hx ↦ ?_) (ae_of_all _ fun _ _ ↦ ?_) intervalIntegrable_const
      (ae_of_all _ hpt)
    · rw [uIoc_of_le zero_le_one] at hx
      have hx1 : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      rw [Real.norm_of_nonneg (pow_nonneg (mul_nonneg hp0 hx1) _), mul_pow]
      exact mul_le_of_le_one_right (pow_nonneg hp0 _) (pow_le_one₀ hx1 (by nlinarith [sq_nonneg x]))
    · exact ((summable_geometric_of_lt_one hp0 hp1).mul_left (p ^ m)).congr fun k ↦
        (pow_add p m k).symm
  rw [eulerArctanParamSum_def]
  have hcongr : (∑' k : ℕ, evenOddDoubleFactorialRatio (m + k) * p ^ (m + k)) =
      ∑' k : ℕ, ∫ x in (0 : ℝ)..1, F k x := tsum_congr hterm
  rw [hcongr, hdom.tsum_eq, intervalIntegral.integral_const_mul]

/-- Nonnegativity of `eulerArctanParamSum r α m` when `0 ≤ α`. -/
theorem eulerArctanParamSum_nonneg (r : ℝ) {α : ℝ} (hα0 : 0 ≤ α) (m : ℕ) :
    0 ≤ eulerArctanParamSum r α m := by
  rw [eulerArctanParamSum_def]
  exact tsum_nonneg fun _ ↦ mul_nonneg (evenOddDoubleFactorialRatio_nonneg _)
    (pow_nonneg (by positivity) _)

/-- Unscaled two-sided bounds on `eulerArctanParamSum r α m` for `0 ≤ α ≤ 1`. -/
theorem eulerArctanParamSum_unscaled_bounds (r : ℝ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (m : ℕ) :
    evenOddDoubleFactorialRatio m * (α * r ^ 2 / (1 + r ^ 2)) ^ m ≤ eulerArctanParamSum r α m ∧
      eulerArctanParamSum r α m ≤
        evenOddDoubleFactorialRatio m * ((1 + r ^ 2) / (1 + (1 - α) * r ^ 2)) *
          (α * r ^ 2 / (1 + r ^ 2)) ^ m := by
  rw [eulerArctanParamSum_eq_integral r hα0 hα1 m]
  set p : ℝ := α * r ^ 2 / (1 + r ^ 2)
  have hp_pow : 0 ≤ p ^ m := pow_nonneg (by positivity) m
  have hr_pos : 0 < 1 + r ^ 2 := by positivity
  have h1a : 0 ≤ (1 - α) * r ^ 2 := mul_nonneg (sub_nonneg.mpr hα1) (sq_nonneg r)
  have hd0_pos : 0 < 1 + (1 - α) * r ^ 2 := by linarith
  have hd_pos : ∀ x : ℝ, 0 < 1 + (1 - α) * r ^ 2 + α * r ^ 2 * x ^ 2 := fun x ↦ by
    have h2 : 0 ≤ α * r ^ 2 * x ^ 2 := by positivity
    linarith
  have hint_mid : IntervalIntegrable
      (fun x : ℝ ↦ (1 - x ^ 2) ^ m / (1 + (1 - α) * r ^ 2 + α * r ^ 2 * x ^ 2)) volume 0 1 :=
    (Continuous.div (by fun_prop) (by fun_prop) fun x ↦ (hd_pos x).ne').intervalIntegrable 0 1
  have hlow_int :
      (∫ x in (0 : ℝ)..1, (1 - x ^ 2) ^ m / (1 + r ^ 2)) ≤
        ∫ x in (0 : ℝ)..1, (1 - x ^ 2) ^ m / (1 + (1 - α) * r ^ 2 + α * r ^ 2 * x ^ 2) := by
    refine intervalIntegral.integral_mono_on zero_le_one
      ((by fun_prop : Continuous _).intervalIntegrable 0 1) hint_mid fun x hx ↦ ?_
    have hnum : 0 ≤ (1 - x ^ 2) ^ m := pow_nonneg (by nlinarith [hx.1, hx.2]) m
    have hx2 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
    have hden : 1 + (1 - α) * r ^ 2 + α * r ^ 2 * x ^ 2 ≤ 1 + r ^ 2 := by
      have hmul : α * r ^ 2 * x ^ 2 ≤ α * r ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left hx2 (by positivity)
      linarith
    exact div_le_div_of_nonneg_left hnum (hd_pos x) hden
  have hhigh_int :
      (∫ x in (0 : ℝ)..1, (1 - x ^ 2) ^ m / (1 + (1 - α) * r ^ 2 + α * r ^ 2 * x ^ 2)) ≤
        ∫ x in (0 : ℝ)..1, (1 - x ^ 2) ^ m / (1 + (1 - α) * r ^ 2) := by
    refine intervalIntegral.integral_mono_on zero_le_one hint_mid
      ((by fun_prop : Continuous _).intervalIntegrable 0 1) fun x hx ↦ ?_
    have hnum : 0 ≤ (1 - x ^ 2) ^ m := pow_nonneg (by nlinarith [hx.1, hx.2]) m
    have h2 : 0 ≤ α * r ^ 2 * x ^ 2 := by positivity
    exact div_le_div_of_nonneg_left hnum hd0_pos (by linarith)
  simp_rw [intervalIntegral.integral_div, integral_one_sub_sq_pow] at hlow_int hhigh_int
  refine ⟨?_, ?_⟩
  · calc evenOddDoubleFactorialRatio m * p ^ m
        = (1 + r ^ 2) * p ^ m * (evenOddDoubleFactorialRatio m / (1 + r ^ 2)) := by
            field_simp [hr_pos.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hlow_int (mul_nonneg hr_pos.le hp_pow)
  · calc _ ≤ (1 + r ^ 2) * p ^ m * (evenOddDoubleFactorialRatio m / (1 + (1 - α) * r ^ 2)) :=
            mul_le_mul_of_nonneg_left hhigh_int (mul_nonneg hr_pos.le hp_pow)
      _ = evenOddDoubleFactorialRatio m * ((1 + r ^ 2) / (1 + (1 - α) * r ^ 2)) * p ^ m := by
          ring

/-- Scaled two-sided inequality on `|α * r / (1 + r ^ 2) * eulerArctanParamSum r α m|` for
`0 ≤ α ≤ 1` and all `r : ℝ`. -/
theorem eulerArctanParamSum_bounds (r : ℝ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (m : ℕ) :
    evenOddDoubleFactorialRatio m * (α * |r| / (1 + r ^ 2)) *
        (α * r ^ 2 / (1 + r ^ 2)) ^ m ≤
      |α * r / (1 + r ^ 2) * eulerArctanParamSum r α m| ∧
    |α * r / (1 + r ^ 2) * eulerArctanParamSum r α m| ≤
      evenOddDoubleFactorialRatio m * (α * |r| / (1 + (1 - α) * r ^ 2)) *
        (α * r ^ 2 / (1 + r ^ 2)) ^ m := by
  have hS0 := eulerArctanParamSum_nonneg r hα0 m
  rw [abs_mul, abs_div, abs_mul, abs_of_nonneg hα0, abs_of_pos (by positivity : 0 < 1 + r ^ 2),
    abs_of_nonneg hS0]
  obtain ⟨hlow, hhigh⟩ := eulerArctanParamSum_unscaled_bounds r hα0 hα1 m
  have hfac : 0 ≤ α * |r| / (1 + r ^ 2) := by positivity
  refine ⟨?_, ?_⟩
  · linarith [mul_le_mul_of_nonneg_left hlow hfac]
  · refine (mul_le_mul_of_nonneg_left hhigh hfac).trans_eq ?_
    have hr : 1 + r ^ 2 ≠ 0 := by positivity
    have hd0 : 1 + (1 - α) * r ^ 2 ≠ 0 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hα1) (sq_nonneg r)]
    field_simp [hr, hd0]

/-- Euler's globally convergent series for `Real.arctan r`. -/
theorem hasSum_euler_arctan (r : ℝ) :
    HasSum (fun k : ℕ ↦
      r / (1 + r ^ 2) * (evenOddDoubleFactorialRatio k * (r ^ 2 / (1 + r ^ 2)) ^ k))
      (Real.arctan r) := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp [hasSum_zero]
  · have hS := eulerArctanParamSum_eq_integral r zero_le_one le_rfl 0
    simp only [one_mul, pow_zero, sub_self, zero_mul, add_zero] at hS
    have hcomp := intervalIntegral.integral_comp_mul_left (fun u : ℝ ↦ (1 + u ^ 2)⁻¹) hr
      (a := 0) (b := 1)
    simp only [mul_zero, mul_one, smul_eq_mul, integral_inv_one_add_sq, Real.arctan_zero,
      sub_zero] at hcomp
    have hint : (∫ x in (0 : ℝ)..1, 1 / (1 + r ^ 2 * x ^ 2)) = Real.arctan r / r := by
      rw [intervalIntegral.integral_congr fun x _ ↦ show 1 / (1 + r ^ 2 * x ^ 2) =
        (1 + (r * x) ^ 2)⁻¹ by rw [mul_pow, one_div], hcomp, inv_mul_eq_div]
    have hmul : r / (1 + r ^ 2) * eulerArctanParamSum r 1 0 = Real.arctan r := by
      rw [hS, hint]; field_simp [hr, show 1 + r ^ 2 ≠ 0 by positivity]
    have hsum := (summable_eulerArctanParamTerm r (by norm_num : |(1 : ℝ)| ≤ 1) 0).hasSum.mul_left
      (r / (1 + r ^ 2))
    rw [eulerArctanParamSum_def] at hmul; simp only [zero_add, one_mul] at hmul hsum
    rwa [hmul] at hsum

/-- `tsum` form of Euler's arctangent series for all `r : ℝ`. -/
theorem arctan_eq_euler_tsum (r : ℝ) :
    Real.arctan r =
      r / (1 + r ^ 2) * ∑' k : ℕ, evenOddDoubleFactorialRatio k * (r ^ 2 / (1 + r ^ 2)) ^ k := by
  have h := (summable_eulerArctanParamTerm r (by norm_num : |(1 : ℝ)| ≤ 1) 0).hasSum.mul_left
    (r / (1 + r ^ 2))
  simp only [zero_add, one_mul] at h; exact (hasSum_euler_arctan r).unique h

/-- Euler's series identity `∑' k : ℕ, k! / (2 * k + 1)‼ = π / 2` (at `r = 1`). -/
theorem hasSum_factorial_div_odd_doubleFactorial :
    HasSum (fun k : ℕ ↦ (k ! : ℝ) / ((2 * k + 1)‼ : ℝ)) (Real.pi / 2) := by
  have h := (hasSum_euler_arctan 1).mul_left 2
  rw [Real.arctan_one, show 2 * (Real.pi / 4) = Real.pi / 2 by ring] at h
  refine h.congr_fun fun k ↦ ?_
  rw [evenOddDoubleFactorialRatio_eq_two_pow_mul_factorial_div]
  norm_num [one_div_pow]
  field_simp [show (2 : ℝ) ^ k ≠ 0 by positivity,
    (Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos (2 * k + 1)).ne' : ((2 * k + 1)‼ : ℝ) ≠ 0)]

/-- Partial sum of Euler's arctangent series through `n : ℤ` (`0` for `n < 0`). -/
def eulerArctanPartialSum (r : ℝ) (n : ℤ) : ℝ :=
  if n < 0 then 0
  else
    r / (1 + r ^ 2) *
      ∑ k ∈ range (n.toNat + 1), evenOddDoubleFactorialRatio k * (r ^ 2 / (1 + r ^ 2)) ^ k

/-- Definitional unfolding of `eulerArctanPartialSum`. -/
theorem eulerArctanPartialSum_def (r : ℝ) (n : ℤ) :
    eulerArctanPartialSum r n =
      if n < 0 then 0
      else
        r / (1 + r ^ 2) *
          ∑ k ∈ range (n.toNat + 1),
            evenOddDoubleFactorialRatio k * (r ^ 2 / (1 + r ^ 2)) ^ k := by rfl

/-- At `n = -1`, `eulerArctanPartialSum r (-1) = 0`. -/
@[simp, grind =]
theorem eulerArctanPartialSum_neg_one (r : ℝ) : eulerArctanPartialSum r (-1) = 0 := by
  simp [eulerArctanPartialSum]

/-- On `k : ℕ`, `eulerArctanPartialSum r k` sums `0 ≤ i ≤ k`. -/
@[simp, grind =]
theorem eulerArctanPartialSum_natCast (r : ℝ) (k : ℕ) :
    eulerArctanPartialSum r (k : ℤ) =
      r / (1 + r ^ 2) *
        ∑ i ∈ range (k + 1), evenOddDoubleFactorialRatio i * (r ^ 2 / (1 + r ^ 2)) ^ i := by
  simp [eulerArctanPartialSum, show ¬ (k : ℤ) < 0 by omega]

/-- Truncation remainder `R_n` of Euler's arctangent series after the `n`-th term. -/
def eulerArctanRemainder (r : ℝ) (n : ℤ) : ℝ :=
  r / (1 + r ^ 2) * eulerArctanParamSum r 1 (n + 1).toNat

/-- Definitional unfolding of `eulerArctanRemainder`. -/
theorem eulerArctanRemainder_def (r : ℝ) (n : ℤ) :
    eulerArctanRemainder r n = r / (1 + r ^ 2) * eulerArctanParamSum r 1 (n + 1).toNat := by rfl

/-- Truncation remainder lower-bound quantity
$B_n = \frac{(2n + 2)!!}{(2n + 3)!!}\,\frac{|r|}{1 + r^2}\left(\frac{r^2}{1 + r^2}\right)^{n+1}$
for Euler's arctangent series. -/
def eulerArctanBound (r : ℝ) (n : ℤ) : ℝ :=
  (Int.doubleFactorial (2 * n + 2) : ℝ) / (Int.doubleFactorial (2 * n + 3) : ℝ) *
    (|r| / (1 + r ^ 2)) * (r ^ 2 / (1 + r ^ 2)) ^ (n + 1)

/-- Definitional unfolding of `eulerArctanBound`. -/
theorem eulerArctanBound_def (r : ℝ) (n : ℤ) :
    eulerArctanBound r n =
      (Int.doubleFactorial (2 * n + 2) : ℝ) / (Int.doubleFactorial (2 * n + 3) : ℝ) *
        (|r| / (1 + r ^ 2)) * (r ^ 2 / (1 + r ^ 2)) ^ (n + 1) := by rfl

/-- On `n ≥ -1`, `eulerArctanBound r n` agrees with the shifted natural-number index
`(n + 1).toNat`. -/
theorem eulerArctanBound_eq_toNat (r : ℝ) {n : ℤ} (hn : -1 ≤ n) :
    eulerArctanBound r n =
      evenOddDoubleFactorialRatio (n + 1).toNat * (|r| / (1 + r ^ 2)) *
        (r ^ 2 / (1 + r ^ 2)) ^ (n + 1).toNat := by
  have hm : ((n + 1).toNat : ℤ) = n + 1 := Int.toNat_of_nonneg (by omega)
  have h2 : 2 * n + 2 = ((2 * (n + 1).toNat : ℕ) : ℤ) := by push_cast; omega
  have h3 : 2 * n + 3 = ((2 * (n + 1).toNat + 1 : ℕ) : ℤ) := by push_cast; omega
  rw [eulerArctanBound_def, evenOddDoubleFactorialRatio_def, h2, h3, Int.doubleFactorial_natCast,
    Int.doubleFactorial_natCast, ← hm, zpow_natCast, Int.toNat_natCast]

/-- Decomposition `arctan r = eulerArctanPartialSum r n + eulerArctanRemainder r n` for `-1 ≤ n`. -/
theorem arctan_eq_eulerArctanPartialSum_add_remainder (r : ℝ) {n : ℤ} (hn : -1 ≤ n) :
    Real.arctan r = eulerArctanPartialSum r n + eulerArctanRemainder r n := by
  by_cases hn0 : n < 0
  · obtain rfl : n = -1 := by omega
    rw [eulerArctanPartialSum_neg_one, zero_add, eulerArctanRemainder_def]
    simp only [neg_add_cancel, Int.toNat_zero, eulerArctanParamSum_def, zero_add, one_mul]
    exact arctan_eq_euler_tsum r
  · push Not at hn0
    rw [eulerArctanPartialSum_def, ite_eq_right (not_lt.mpr hn0), eulerArctanRemainder_def,
      show (n + 1).toNat = n.toNat + 1 by omega, arctan_eq_euler_tsum r, ← mul_add]
    congr 1
    have hsum := summable_eulerArctanParamTerm r (by norm_num : |(1 : ℝ)| ≤ 1) 0
    simp only [zero_add, one_mul] at hsum
    rw [← hsum.sum_add_tsum_nat_add (n.toNat + 1), eulerArctanParamSum_def]
    simp only [one_mul, add_comm (n.toNat + 1)]

/-- `eulerArctanRemainder r n` has the exact sign of `r`. -/
theorem sign_eulerArctanRemainder (r : ℝ) (n : ℤ) :
    Real.sign (eulerArctanRemainder r n) = Real.sign r := by
  rw [eulerArctanRemainder_def]
  set m := (n + 1).toNat
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · have hS : 0 < eulerArctanParamSum r 1 m := lt_of_lt_of_le
      (mul_pos (evenOddDoubleFactorialRatio_pos m)
        (pow_pos (div_pos (by nlinarith) (by positivity)) m))
      (eulerArctanParamSum_unscaled_bounds r zero_le_one le_rfl m).1
    rw [Real.sign_of_neg (mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos hr (by positivity)) hS),
      Real.sign_of_neg hr]
  · rw [zero_div, zero_mul, Real.sign_zero]
  · have hS : 0 < eulerArctanParamSum r 1 m := lt_of_lt_of_le
      (mul_pos (evenOddDoubleFactorialRatio_pos m) (pow_pos (by positivity) m))
      (eulerArctanParamSum_unscaled_bounds r zero_le_one le_rfl m).1
    rw [Real.sign_of_pos (mul_pos (div_pos hr (by positivity)) hS), Real.sign_of_pos hr]

/-- Nonnegativity of `r * eulerArctanRemainder r n`. -/
theorem mul_eulerArctanRemainder_nonneg (r : ℝ) (n : ℤ) :
    0 ≤ r * eulerArctanRemainder r n := by
  rw [eulerArctanRemainder_def,
    show r * (r / (1 + r ^ 2) * eulerArctanParamSum r 1 (n + 1).toNat) =
      r ^ 2 / (1 + r ^ 2) * eulerArctanParamSum r 1 (n + 1).toNat by ring]
  exact mul_nonneg (by positivity) (eulerArctanParamSum_nonneg r zero_le_one _)

/-- Sharp two-sided remainder bounds for Euler's arctangent series (`-1 ≤ n`). -/
theorem eulerArctanRemainder_bounds (r : ℝ) {n : ℤ} (hn : -1 ≤ n) :
    eulerArctanBound r n ≤ |eulerArctanRemainder r n| ∧
      |eulerArctanRemainder r n| ≤ (1 + r ^ 2) * eulerArctanBound r n := by
  have h := eulerArctanParamSum_bounds r zero_le_one le_rfl (n + 1).toNat
  simp only [one_mul, sub_self, zero_mul, add_zero, div_one] at h
  rw [eulerArctanRemainder_def, eulerArctanBound_eq_toNat r hn]
  exact ⟨h.1, h.2.trans_eq (by field_simp [show 1 + r ^ 2 ≠ 0 by positivity])⟩

/-- Reciprocal identity `arctan r = sign r * (π / 2) - arctan r⁻¹` for `r ≠ 0`. -/
theorem arctan_eq_sign_mul_pi_div_two_sub_arctan_inv {r : ℝ} (hr : r ≠ 0) :
    Real.arctan r = Real.sign r * (Real.pi / 2) - Real.arctan r⁻¹ := by
  rcases hr.lt_or_gt with hneg | hpos
  · rw [Real.sign_of_neg hneg]; linarith [Real.arctan_inv_of_neg hneg]
  · rw [Real.sign_of_pos hpos]; linarith [Real.arctan_inv_of_pos hpos]

/-- Reciprocal Euler arctangent series for `r ≠ 0`. -/
theorem hasSum_euler_arctan_inv {r : ℝ} (hr : r ≠ 0) :
    HasSum (fun k : ℕ ↦
      Real.sign r * (|r| / (1 + r ^ 2)) *
        (evenOddDoubleFactorialRatio k * (1 / (1 + r ^ 2)) ^ k))
      (Real.sign r * (Real.pi / 2) - Real.arctan r) := by
  have hinv := hasSum_euler_arctan r⁻¹
  have hrew : Real.arctan r⁻¹ = Real.sign r * (Real.pi / 2) - Real.arctan r := by
    linarith [arctan_eq_sign_mul_pi_div_two_sub_arctan_inv hr]
  rw [hrew] at hinv
  refine hinv.congr_fun fun k ↦ ?_
  have hd : 1 + r ^ 2 ≠ 0 := by positivity
  have hsq : r⁻¹ ^ 2 / (1 + r⁻¹ ^ 2) = 1 / (1 + r ^ 2) := by field_simp [hr, hd]; ring
  have hlead : r⁻¹ / (1 + r⁻¹ ^ 2) = Real.sign r * (|r| / (1 + r ^ 2)) := by
    rcases hr.lt_or_gt with hneg | hpos
    · rw [Real.sign_of_neg hneg, abs_of_neg hneg]; field_simp [hr, hd]; ring
    · rw [Real.sign_of_pos hpos, abs_of_pos hpos]; field_simp [hr, hd]; ring
  rw [hsq, hlead]

/-- Remainder bound for the reciprocal Euler arctangent series for `r ≠ 0` and `-1 ≤ n`. -/
theorem euler_arctan_inv_remainder_bounds {r : ℝ} (hr : r ≠ 0) {n : ℤ} (hn : -1 ≤ n) :
    (Int.doubleFactorial (2 * n + 2) : ℝ) / (Int.doubleFactorial (2 * n + 3) : ℝ) * |r| /
        (1 + r ^ 2) ^ (n + 2) ≤
      |eulerArctanRemainder r⁻¹ n| ∧
    |eulerArctanRemainder r⁻¹ n| ≤
      (1 + 1 / r ^ 2) *
        ((Int.doubleFactorial (2 * n + 2) : ℝ) / (Int.doubleFactorial (2 * n + 3) : ℝ) * |r| /
          (1 + r ^ 2) ^ (n + 2)) := by
  obtain ⟨hlow, hhigh⟩ := eulerArctanRemainder_bounds r⁻¹ hn
  have hB : eulerArctanBound r⁻¹ n =
      (Int.doubleFactorial (2 * n + 2) : ℝ) / (Int.doubleFactorial (2 * n + 3) : ℝ) * |r| /
        (1 + r ^ 2) ^ (n + 2) := by
    rw [eulerArctanBound_def]
    have habs_ne : |r| ≠ 0 := abs_ne_zero.mpr hr
    have hd : 1 + r ^ 2 ≠ 0 := by positivity
    have habs : |r⁻¹| / (1 + r⁻¹ ^ 2) = |r| / (1 + r ^ 2) := by
      rw [abs_inv, inv_pow, ← sq_abs r]; field_simp [habs_ne]; ring
    have hpow : r⁻¹ ^ 2 / (1 + r⁻¹ ^ 2) = (1 + r ^ 2)⁻¹ := by field_simp [hr, hd]; ring
    have hm1 : n + 1 = (((n + 1).toNat : ℕ) : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
    have hm2 : n + 2 = (((n + 1).toNat + 1 : ℕ) : ℤ) := by push_cast; omega
    rw [habs, hpow, hm1, hm2, zpow_natCast, zpow_natCast, inv_pow, pow_succ']
    field_simp [hd]
    ring
  rw [hB] at hlow hhigh
  exact ⟨hlow, hhigh.trans_eq (by rw [inv_pow, one_div])⟩

private lemma centralBinomHalf_eq_doubleFactorial (k : ℕ) :
    Real.centralBinomHalf k = ((2 * k - 1)‼ : ℝ) / ((2 * k)‼ : ℝ) := by
  rw [Real.centralBinomHalf_def]
  have hchoose : (Nat.centralBinom k : ℝ) * (k ! : ℝ) * (k ! : ℝ) = ((2 * k)! : ℝ) := by
    have hdvd := Nat.choose_mul_factorial_mul_factorial (Nat.le_mul_of_pos_left k zero_lt_two)
    rw [show 2 * k - k = k by omega, ← Nat.centralBinom_eq_two_mul_choose k] at hdvd
    exact_mod_cast hdvd
  rw [odd_doubleFactorial_cast_eq k, Nat.doubleFactorial_two_mul k]
  push_cast
  rw [show (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k by rw [← mul_pow]; norm_num, ← hchoose]
  have h2 : (2 : ℝ) ^ k ≠ 0 := by positivity
  have hf : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp [h2, hf]

private lemma hasSum_arcsin_taylor {u : ℝ} (hu : |u| < 1) :
    HasSum (fun k : ℕ ↦ ((2 * k - 1)‼ : ℝ) / (((2 * k)‼ : ℝ) * (2 * (k : ℝ) + 1)) *
      u ^ (2 * k + 1)) (Real.arcsin u) := by
  have habs_mem : ∀ t ∈ [[(0 : ℝ), u]], |t| < 1 := fun t ht ↦ by
    rcases le_or_gt 0 u with hu0 | hu0
    · rw [uIcc_of_le hu0] at ht
      rw [abs_of_nonneg ht.1]; exact ht.2.trans_lt (by rwa [abs_of_nonneg hu0] at hu)
    · rw [uIcc_of_ge hu0.le] at ht
      rw [abs_of_nonpos ht.2]; have : -u < 1 := by rwa [abs_of_neg hu0] at hu
      linarith [ht.1]
  have hF : ∀ t ∈ Ι (0 : ℝ) u,
      HasSum (fun k : ℕ ↦ Real.centralBinomHalf k * t ^ (2 * k))
        ((1 - t ^ 2) ^ (-1 / 2 : ℝ)) := fun t ht ↦ by
    have ht2 : |t ^ 2| < 1 := by
      rw [abs_of_nonneg (sq_nonneg t), sq_lt_one_iff_abs_lt_one]
      exact habs_mem t (uIoc_subset_uIcc ht)
    exact (Real.hasSum_centralBinomHalf_mul_pow ht2).congr_fun fun k ↦ by rw [← pow_mul]
  have hdom : HasSum
      (fun k : ℕ ↦ ∫ t in (0 : ℝ)..u, Real.centralBinomHalf k * t ^ (2 * k))
      (∫ t in (0 : ℝ)..u, (1 - t ^ 2) ^ (-1 / 2 : ℝ)) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun k _ ↦ |u| ^ (2 * k)) (fun k ↦ (by fun_prop : Continuous _).aestronglyMeasurable)
      (fun k ↦ ae_of_all _ fun t ht ↦ ?_) (ae_of_all _ fun _ _ ↦ ?_) intervalIntegrable_const
      (ae_of_all _ hF)
    · have hle_u : |t| ≤ |u| := by
        rcases le_or_gt 0 u with hu0 | hu0
        · rw [uIoc_of_le hu0] at ht; rw [abs_of_nonneg ht.1.le, abs_of_nonneg hu0]; exact ht.2
        · rw [uIoc_of_ge hu0.le] at ht; rw [abs_of_nonpos ht.2, abs_of_neg hu0]; linarith [ht.1]
      rw [Real.norm_eq_abs, abs_mul, Real.abs_centralBinomHalf, abs_pow]
      exact (mul_le_of_le_one_left (pow_nonneg (abs_nonneg t) _)
        (Real.centralBinomHalf_le_one k)).trans (pow_le_pow_left₀ (abs_nonneg t) hle_u _)
    · have hu2 : |u| ^ 2 < 1 := by rw [sq_abs, sq_lt_one_iff_abs_lt_one]; exact hu
      exact (summable_geometric_of_lt_one (sq_nonneg |u|) hu2).congr fun k ↦ by rw [← pow_mul]
  have hint_arcsin : (∫ t in (0 : ℝ)..u, (1 - t ^ 2) ^ (-1 / 2 : ℝ)) = Real.arcsin u := by
    have hderiv : ∀ t ∈ [[(0 : ℝ), u]], HasDerivAt Real.arcsin ((1 - t ^ 2) ^ (-1 / 2 : ℝ)) t := by
      intro t ht; have htabs := habs_mem t ht
      have ht1 : t ≠ -1 := by intro h; rw [h] at htabs; norm_num at htabs
      have ht2 : t ≠ 1 := by intro h; rw [h] at htabs; norm_num at htabs
      refine (Real.hasDerivAt_arcsin ht1 ht2).congr_deriv ?_
      have hpos : 0 < 1 - t ^ 2 := sub_pos.mpr ((sq_lt_one_iff_abs_lt_one t).mpr htabs)
      rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg hpos.le, ← one_div,
        Real.sqrt_eq_rpow]
    have hcont : ContinuousOn (fun t : ℝ ↦ (1 - t ^ 2) ^ (-1 / 2 : ℝ)) [[0, u]] := by
      refine ContinuousOn.rpow_const (by fun_prop) fun t ht ↦ Or.inl ?_
      exact (sub_pos.mpr ((sq_lt_one_iff_abs_lt_one t).mpr (habs_mem t ht))).ne'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable,
      Real.arcsin_zero, sub_zero]
  rw [hint_arcsin] at hdom
  refine hdom.congr_fun fun k ↦ ?_
  rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (by positivity), sub_zero,
    centralBinomHalf_eq_doubleFactorial]
  push_cast
  have hd1 : ((2 * k)‼ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos _).ne'
  have hd2 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hd1, hd2]

/-- Identity `arctan r = arcsin (r / √(1 + r ^ 2))` for all `r : ℝ`. -/
theorem arctan_eq_arcsin_div_sqrt (r : ℝ) :
    Real.arctan r = Real.arcsin (r / √(1 + r ^ 2)) := by
  rw [← Real.sin_arctan r,
    Real.arcsin_sin (Real.neg_pi_div_two_lt_arctan r).le (Real.arctan_lt_pi_div_two r).le]

/-- Arcsine-based arctangent series in double-factorial form for all `r : ℝ`. -/
theorem hasSum_arctan_arcsin (r : ℝ) :
    HasSum (fun k : ℕ ↦
      r / √(1 + r ^ 2) *
        (((2 * k - 1)‼ : ℝ) / (((2 * k)‼ : ℝ) * (2 * (k : ℝ) + 1)) *
          (r ^ 2 / (1 + r ^ 2)) ^ k))
      (Real.arctan r) := by
  set u : ℝ := r / √(1 + r ^ 2)
  have hu : |u| < 1 := by
    rw [← sq_lt_one_iff_abs_lt_one, show u ^ 2 = r ^ 2 / (1 + r ^ 2) by
      dsimp [u]; rw [div_pow, Real.sq_sqrt (by positivity)], div_lt_one (by positivity)]
    linarith
  rw [arctan_eq_arcsin_div_sqrt r]
  refine (hasSum_arcsin_taylor hu).congr_fun fun k ↦ ?_
  have hpow : u ^ (2 * k + 1) = u * (r ^ 2 / (1 + r ^ 2)) ^ k := by
    rw [pow_succ', pow_mul]; congr 1; dsimp [u]; rw [div_pow, Real.sq_sqrt (by positivity)]
  rw [hpow]; ring

/-- Factorial form of the arcsine-based arctangent series for all `r : ℝ`. -/
theorem hasSum_arctan_arcsin_factorial (r : ℝ) :
    HasSum (fun k : ℕ ↦
      r / √(1 + r ^ 2) *
        (((2 * k)! : ℝ) / ((2 : ℝ) ^ (2 * k) * (k ! : ℝ) ^ 2 * (2 * (k : ℝ) + 1)) *
          (r ^ 2 / (1 + r ^ 2)) ^ k))
      (Real.arctan r) := by
  refine (hasSum_arctan_arcsin r).congr_fun fun k ↦ ?_
  have hev : ((2 * k)‼ : ℝ) = (2 : ℝ) ^ k * (k ! : ℝ) := mod_cast Nat.doubleFactorial_two_mul k
  have hcoeff : ((2 * k - 1)‼ : ℝ) / (((2 * k)‼ : ℝ) * (2 * (k : ℝ) + 1)) =
      ((2 * k)! : ℝ) / ((2 : ℝ) ^ (2 * k) * (k ! : ℝ) ^ 2 * (2 * (k : ℝ) + 1)) := by
    rw [odd_doubleFactorial_cast_eq k, hev, show (2 : ℝ) ^ (2 * k) = (2 : ℝ) ^ k * (2 : ℝ) ^ k by
      rw [← pow_add]; congr 1; ring]
    have hp : (2 : ℝ) ^ k ≠ 0 := by positivity
    have hf : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hd : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hp, hf, hd]
  rw [hcoeff]

end Papers.arxiv_2312_00011

end
