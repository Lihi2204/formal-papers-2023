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

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Papers.arxiv_2311_08102.MarkovFlightProcess
public import Papers.arxiv_2311_08102.RecurrencePolynomials

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Papers.arxiv_2311_08102.BesselLaplace

/-!
# Time Power Series Representation for the Characteristic Function

Time-variable power series representation of the characteristic function `H(α, t)` of the
`m`-dimensional symmetric Markov random flight, small-index coefficient closed forms, five-term
small-time expansion, Toeplitz–Hessenberg determinant representation, radial polynomial degree and
coefficient majorants, and even/odd split recurrences for A. D. Kolesnik (`arXiv:2311.08102v1`).

## Main declarations

* `timeBaseCoeff`, `timeBaseCoeff_eq_hypergeomOddCoeff`, `timeDenomCoeff`,
  `timeDenomCoeff_eq_hypergeomShiftedCoeff`, `timeSeriesCoeff`, `timeSeriesCoeff_of_two_le`,
  `timeSeriesCoeff_eq_sub_sum_timeDenomCoeff`, and explicit closed forms (`n = 0..8`).
* `abs_timeBaseCoeff_le`, `abs_timeSeriesCoeff_le`, `hasSum_timeBaseCoeff_mul_pow`,
  `hasSum_timeDenomCoeff_mul_pow`, `hasSum_timeSeriesCoeff_div_pow`,
  `hasSum_markovFlightCharFun_timeSeries`, `markovFlightCharFun_eq_tsum_timeSeries`.
* `markovFlightCharFun_eq_exp_mul_sum_range_add_tsum`, `markovFlightCharFun_five_term_expansion`,
  `markovFlightCharFun_five_term_isLittleO`, `timeSeriesCoeff_eq_neg_one_pow_mul_det`,
  `timeBaseWeight`, `timeSeriesPoly`, `eval_timeSeriesPoly`, `eval_sum_sq_timeSeriesPoly`,
  `eval_comp_X_sq_timeSeriesPoly`, `natDegree_timeSeriesPoly`, `degree_timeSeriesPoly`,
  `natDegree_comp_X_sq_timeSeriesPoly`, `degree_comp_X_sq_timeSeriesPoly`,
  `abs_coeff_timeSeriesPoly_le`, `timeSeriesCoeff_two_mul`, `timeSeriesCoeff_two_mul_add_one`.

## Source correspondence

Correspondence with `main.tex` (`arXiv:2311.08102v1`), Section 4:

* Theorem 2 (`\label{eq20}`, `\label{eq024}`, `\label{eq0090}`) and proof (`\label{eq21}`,
  `\label{eq22}`, `\label{eq08}`, `\label{eq09}`, `\label{eq010}`, `\label{eq009}`,
  `\label{eq0100}`, `\label{eq23}`, `\label{eq014}`, `\label{eq0015}`, `\label{eq24}`,
  `\label{eq25}`): `timeBaseCoeff`, `timeDenomCoeff`, `timeSeriesCoeff`, small-index evaluations,
  `hasSum_timeSeriesCoeff_div_pow`, `hasSum_markovFlightCharFun_timeSeries`,
  `markovFlightCharFun_eq_tsum_timeSeries`.
* Remark 3 (`\label{eq26}`): `markovFlightCharFun_five_term_expansion`,
  `markovFlightCharFun_five_term_isLittleO`.
* Remark 4 (`\label{eq27}`): `timeSeriesCoeff_eq_neg_one_pow_mul_det` and `n = 2..5` determinants.
* Remark 5: `timeBaseWeight`, `timeSeriesPoly`, `eval_timeSeriesPoly`, `eval_sum_sq_timeSeriesPoly`,
  `eval_comp_X_sq_timeSeriesPoly`, `natDegree_timeSeriesPoly`, `degree_timeSeriesPoly`,
  `natDegree_comp_X_sq_timeSeriesPoly`, `degree_comp_X_sq_timeSeriesPoly`,
  `abs_coeff_timeSeriesPoly_le`.
* Remark 6 (`\label{eq027}`, `\label{eq0027}`, `\label{eq00027}`): `timeSeriesCoeff_two_mul`,
  `timeSeriesCoeff_two_mul_add_one`, `timeBaseCoeff_one`, `timeBaseCoeff_two_mul_add_one`.
-/

public section
noncomputable section

namespace Papers.arxiv_2311_08102

open Asymptotics Filter Finset MeasureTheory Set
open scoped Matrix Nat Polynomial Real Topology

private abbrev Euc (m : ℕ) := EuclideanSpace ℝ (Fin m)

/-! ### 1. Time-series hypergeometric coefficients and explicit recurrences -/
section TimeCoefficients

private lemma ascPochhammer_eval_one (r : ℕ) : (ascPochhammer ℝ r).eval 1 = (r ! : ℝ) := by
  induction r with
  | zero => simp
  | succ r ih => rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
private lemma ascPochhammer_half_le {m : ℕ} (hm : 1 ≤ m) (r : ℕ) :
    (ascPochhammer ℝ r).eval (1 / 2) ≤ (ascPochhammer ℝ r).eval ((m : ℝ) / 2) := by
  have hm_real : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  induction r with
  | zero => simp
  | succ r ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    exact mul_le_mul ih (by linarith) (by positivity)
      (ascPochhammer_pos r ((m : ℝ) / 2) (by positivity)).le
private lemma ascPochhammer_half_div_pos_and_le_one {m : ℕ} (hm : 1 ≤ m) (r : ℕ) :
    0 < (ascPochhammer ℝ r).eval (1 / 2) / (ascPochhammer ℝ r).eval ((m : ℝ) / 2) ∧
      (ascPochhammer ℝ r).eval (1 / 2) / (ascPochhammer ℝ r).eval ((m : ℝ) / 2) ≤ 1 := by
  have hden := ascPochhammer_pos r ((m : ℝ) / 2) (by positivity)
  exact ⟨div_pos (ascPochhammer_pos r (1 / 2) (by norm_num)) hden,
    (div_le_one hden).mpr (ascPochhammer_half_le hm r)⟩

section BaseUnrestricted
variable (m : ℕ) (c : ℝ) (α : EuclideanSpace ℝ (Fin m))

/-- Odd-indexed numerator coefficients `θ_n(α)` for the time power series, vanishing at even `n`
and equal to `(-1) ^ r * ((1 / 2)_r / (m / 2)_r) * (c * ‖α‖) ^ (2 * r)` at `n = 2 * r + 1`. -/
def timeBaseCoeff (n : ℕ) : ℝ :=
  if n % 2 = 0 then 0 else (-1 : ℝ) ^ (n / 2) *
    ((ascPochhammer ℝ (n / 2)).eval (1 / 2) / (ascPochhammer ℝ (n / 2)).eval ((m : ℝ) / 2)) *
    (c * ‖α‖) ^ (2 * (n / 2))
/-- Definitional equation for `timeBaseCoeff`. -/
theorem timeBaseCoeff_def (n : ℕ) : timeBaseCoeff m c α n = if n % 2 = 0 then 0 else
    (-1 : ℝ) ^ (n / 2) * ((ascPochhammer ℝ (n / 2)).eval (1 / 2) /
      (ascPochhammer ℝ (n / 2)).eval ((m : ℝ) / 2)) * (c * ‖α‖) ^ (2 * (n / 2)) := by rfl
@[simp, grind =] theorem timeBaseCoeff_zero : timeBaseCoeff m c α 0 = 0 := by
  simp [timeBaseCoeff_def]
/-- Initial value `timeBaseCoeff m c α 1 = 1`. -/
@[simp, grind =] theorem timeBaseCoeff_one : timeBaseCoeff m c α 1 = 1 := by
  simp [timeBaseCoeff_def]
@[simp, grind =] theorem timeBaseCoeff_two_mul (r : ℕ) : timeBaseCoeff m c α (2 * r) = 0 := by
  simp [timeBaseCoeff_def]
/-- Odd-index formula for `timeBaseCoeff m c α (2 * r + 1)` in terms of rising factorials. -/
theorem timeBaseCoeff_two_mul_add_one (r : ℕ) : timeBaseCoeff m c α (2 * r + 1) = (-1 : ℝ) ^ r *
    ((ascPochhammer ℝ r).eval (1 / 2) / (ascPochhammer ℝ r).eval ((m : ℝ) / 2)) *
    (c * ‖α‖) ^ (2 * r) := by simp [timeBaseCoeff_def, show (2 * r + 1) / 2 = r by omega]
/-- Explicit evaluation `timeBaseCoeff m c α 2 = 0`. -/
theorem timeBaseCoeff_two : timeBaseCoeff m c α 2 = 0 := by simp [timeBaseCoeff_def]
/-- Explicit evaluation `timeBaseCoeff m c α 4 = 0`. -/
theorem timeBaseCoeff_four : timeBaseCoeff m c α 4 = 0 := by simp [timeBaseCoeff_def]
/-- Explicit evaluation `timeBaseCoeff m c α 6 = 0`. -/
theorem timeBaseCoeff_six : timeBaseCoeff m c α 6 = 0 := by simp [timeBaseCoeff_def]
end BaseUnrestricted

/-- Identification of `timeBaseCoeff m c α` with `hypergeomOddCoeff` (`1 ≤ m`). -/
theorem timeBaseCoeff_eq_hypergeomOddCoeff {m : ℕ} (hm : 1 ≤ m) (c : ℝ)
    (α : EuclideanSpace ℝ (Fin m)) (n : ℕ) :
    timeBaseCoeff m c α n = hypergeomOddCoeff (1 / 2) 1 ((m : ℝ) / 2) (-(c * ‖α‖) ^ 2) n := by
  rw [timeBaseCoeff_def, hypergeomOddCoeff_def]; split_ifs with hmod
  · rfl
  · set r := n / 2
    have hden := (ascPochhammer_pos r ((m : ℝ) / 2) (by positivity)).ne'
    rw [show (-(c * ‖α‖) ^ 2) ^ r = (-1 : ℝ) ^ r * (c * ‖α‖) ^ (2 * r) by
      rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul], ascPochhammer_eval_one]
    field_simp [hden, (Nat.cast_ne_zero.mpr r.factorial_ne_zero : (r ! : ℝ) ≠ 0)]

section DenomUnrestricted
variable (m : ℕ) (c lam : ℝ) (α : EuclideanSpace ℝ (Fin m))

/-- Shifted denominator coefficients `σ_n(α)`, equal to `1` at `0` and `-lam * θ_n(α)` (`1 ≤ n`). -/
def timeDenomCoeff (n : ℕ) : ℝ := if n = 0 then 1 else -lam * timeBaseCoeff m c α n
/-- Definitional equation for `timeDenomCoeff`. -/
theorem timeDenomCoeff_def (n : ℕ) :
    timeDenomCoeff m c lam α n = if n = 0 then 1 else -lam * timeBaseCoeff m c α n := by rfl
@[simp, grind =] theorem timeDenomCoeff_zero : timeDenomCoeff m c lam α 0 = 1 := by
  simp [timeDenomCoeff_def]
/-- Relation `σ_n(α) = -lam * θ_n(α)` for `1 ≤ n`. -/
theorem timeDenomCoeff_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    timeDenomCoeff m c lam α n = -lam * timeBaseCoeff m c α n := by
  simp [timeDenomCoeff_def, show n ≠ 0 by omega]
@[simp, grind =] theorem timeDenomCoeff_one : timeDenomCoeff m c lam α 1 = -lam := by
  simp [timeDenomCoeff_def]
@[simp, grind =] theorem timeDenomCoeff_two_mul_add_two (r : ℕ) :
    timeDenomCoeff m c lam α (2 * r + 2) = 0 := by
  rw [timeDenomCoeff_of_one_le m c lam α (by omega), show 2 * r + 2 = 2 * (r + 1) by omega,
    timeBaseCoeff_two_mul, mul_zero]
/-- Vanishing of `timeDenomCoeff` at positive even indices `2 * r` (`1 ≤ r`). -/
theorem timeDenomCoeff_two_mul {r : ℕ} (hr : 1 ≤ r) : timeDenomCoeff m c lam α (2 * r) = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr; simp [show 2 * (k + 1) = 2 * k + 2 by omega]
/-- Odd-index formula for `timeDenomCoeff m c lam α (2 * r - 1)` (`1 ≤ r`). -/
theorem timeDenomCoeff_two_mul_sub_one {r : ℕ} (hr : 1 ≤ r) :
    timeDenomCoeff m c lam α (2 * r - 1) = (-1 : ℝ) ^ r * lam *
      ((ascPochhammer ℝ (r - 1)).eval (1 / 2) / (ascPochhammer ℝ (r - 1)).eval ((m : ℝ) / 2)) *
      (c * ‖α‖) ^ (2 * (r - 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, Nat.add_sub_cancel,
    timeDenomCoeff_of_one_le m c lam α (by omega), timeBaseCoeff_two_mul_add_one, pow_succ]; ring
/-- Explicit evaluation `timeDenomCoeff m c lam α 2 = 0`. -/
theorem timeDenomCoeff_two : timeDenomCoeff m c lam α 2 = 0 := by
  simpa using timeDenomCoeff_two_mul_add_two m c lam α 0
/-- Explicit evaluation `timeDenomCoeff m c lam α 4 = 0`. -/
theorem timeDenomCoeff_four : timeDenomCoeff m c lam α 4 = 0 := by
  simpa using timeDenomCoeff_two_mul_add_two m c lam α 1

/-- Time-variable power series coefficients `γ_n(α)` defined by `quotientRecurrence` on `θ_n(α)`. -/
def timeSeriesCoeff (n : ℕ) : ℝ := quotientRecurrence lam (timeBaseCoeff m c α) n
/-- Definitional equation for `timeSeriesCoeff`. -/
theorem timeSeriesCoeff_def (n : ℕ) :
    timeSeriesCoeff m c lam α n = quotientRecurrence lam (timeBaseCoeff m c α) n := by rfl
@[simp, grind =] theorem timeSeriesCoeff_zero : timeSeriesCoeff m c lam α 0 = 0 := by
  simp [timeSeriesCoeff_def]
@[simp, grind =] theorem timeSeriesCoeff_one : timeSeriesCoeff m c lam α 1 = 1 := by
  simp [timeSeriesCoeff_def]
/-- Convolution recurrence `γ_n = θ_n + lam * ∑ k ∈ Ico 1 n, γ_{n - k} * θ_k` (`2 ≤ n`). -/
theorem timeSeriesCoeff_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    timeSeriesCoeff m c lam α n = timeBaseCoeff m c α n +
      lam * ∑ k ∈ Finset.Ico 1 n, timeSeriesCoeff m c lam α (n - k) * timeBaseCoeff m c α k := by
  simp_rw [timeSeriesCoeff_def]; exact quotientRecurrence_of_two_le lam (timeBaseCoeff m c α) hn
/-- Denominator-coefficient recurrence `γ_n = θ_n - ∑ k ∈ Ico 1 n, γ_{n - k} * σ_k` (`2 ≤ n`). -/
theorem timeSeriesCoeff_eq_sub_sum_timeDenomCoeff {n : ℕ} (hn : 2 ≤ n) :
    timeSeriesCoeff m c lam α n = timeBaseCoeff m c α n -
      ∑ k ∈ Finset.Ico 1 n, timeSeriesCoeff m c lam α (n - k) * timeDenomCoeff m c lam α k := by
  rw [timeSeriesCoeff_of_two_le m c lam α hn, sub_eq_add_neg, Finset.mul_sum,
    ← Finset.sum_neg_distrib]; congr 1
  exact Finset.sum_congr rfl fun k hk ↦ by
    rw [timeDenomCoeff_of_one_le m c lam α (Finset.mem_Ico.mp hk).1]; ring
/-- Explicit evaluation `timeSeriesCoeff m c lam α 2 = lam`. -/
theorem timeSeriesCoeff_two : timeSeriesCoeff m c lam α 2 = lam := by
  rw [timeSeriesCoeff_def]
  exact quotientRecurrence_two lam (timeBaseCoeff_one m c α) (timeBaseCoeff_two_mul m c α)
end DenomUnrestricted

/-- Identification of `timeDenomCoeff m c lam α` with `hypergeomShiftedCoeff` (`1 ≤ m`). -/
theorem timeDenomCoeff_eq_hypergeomShiftedCoeff {m : ℕ} (hm : 1 ≤ m) (c lam : ℝ)
    (α : EuclideanSpace ℝ (Fin m)) (n : ℕ) : timeDenomCoeff m c lam α n =
      hypergeomShiftedCoeff lam (1 / 2) 1 ((m : ℝ) / 2) (-(c * ‖α‖) ^ 2) n := by
  rw [timeDenomCoeff_def, hypergeomShiftedCoeff_def, timeBaseCoeff_eq_hypergeomOddCoeff hm]

private lemma ascPochhammer_two_eval (x : ℝ) : (ascPochhammer ℝ 2).eval x = x * (x + 1) := by
  rw [ascPochhammer_succ_eval, ascPochhammer_one, Polynomial.eval_X]; norm_num
private lemma ascPochhammer_three_eval (x : ℝ) :
    (ascPochhammer ℝ 3).eval x = x * (x + 1) * (x + 2) := by
  rw [show (3 : ℕ) = 2 + 1 by rfl, ascPochhammer_succ_eval, ascPochhammer_two_eval]; push_cast; ring

/-- Explicit evaluation `timeBaseCoeff m c α 3 = -(1 / m) * (c * ‖α‖) ^ 2` (`1 ≤ m`). -/
theorem timeBaseCoeff_three {m : ℕ} (hm : 1 ≤ m) (c : ℝ) (α : EuclideanSpace ℝ (Fin m)) :
    timeBaseCoeff m c α 3 = -(1 / (m : ℝ)) * (c * ‖α‖) ^ 2 := by
  rw [show (3 : ℕ) = 2 * 1 + 1 by rfl, timeBaseCoeff_two_mul_add_one, ascPochhammer_one,
    Polynomial.eval_X, Polynomial.eval_X]; field_simp [show (m : ℝ) ≠ 0 by positivity]; ring
/-- Explicit evaluation `timeBaseCoeff m c α 5 = 3 / (m * (m + 2)) * (c * ‖α‖) ^ 4` (`1 ≤ m`). -/
theorem timeBaseCoeff_five {m : ℕ} (hm : 1 ≤ m) (c : ℝ) (α : EuclideanSpace ℝ (Fin m)) :
    timeBaseCoeff m c α 5 = 3 / ((m : ℝ) * ((m : ℝ) + 2)) * (c * ‖α‖) ^ 4 := by
  rw [show (5 : ℕ) = 2 * 2 + 1 by rfl, timeBaseCoeff_two_mul_add_one, ascPochhammer_two_eval,
    ascPochhammer_two_eval]
  field_simp [show (m : ℝ) ≠ 0 by positivity, show (m : ℝ) + 2 ≠ 0 by positivity]; ring
/-- Double-factorial form `timeBaseCoeff m c α 5 = 3‼ / (m * (m + 2)) * (c * ‖α‖) ^ 4` (`1 ≤ m`). -/
theorem timeBaseCoeff_five_doubleFactorial {m : ℕ} (hm : 1 ≤ m) (c : ℝ)
    (α : EuclideanSpace ℝ (Fin m)) :
    timeBaseCoeff m c α 5 = (3‼ : ℝ) / ((m : ℝ) * ((m : ℝ) + 2)) * (c * ‖α‖) ^ 4 := by
  rw [show (3‼ : ℕ) = 3 by decide, Nat.cast_ofNat, timeBaseCoeff_five hm]
/-- Explicit evaluation `timeBaseCoeff m c α 7` (`1 ≤ m`). -/
theorem timeBaseCoeff_seven {m : ℕ} (hm : 1 ≤ m) (c : ℝ) (α : EuclideanSpace ℝ (Fin m)) :
    timeBaseCoeff m c α 7 =
      -(15 / ((m : ℝ) * ((m : ℝ) + 2) * ((m : ℝ) + 4))) * (c * ‖α‖) ^ 6 := by
  rw [show (7 : ℕ) = 2 * 3 + 1 by rfl, timeBaseCoeff_two_mul_add_one, ascPochhammer_three_eval,
    ascPochhammer_three_eval]
  field_simp [show (m : ℝ) ≠ 0 by positivity, show (m : ℝ) + 2 ≠ 0 by positivity,
    show (m : ℝ) + 4 ≠ 0 by positivity]; ring
/-- Double-factorial form `timeBaseCoeff m c α 7 = -(5‼ / (m * (m + 2) * (m + 4))) * (c * ‖α‖) ^ 6`
(`1 ≤ m`). -/
theorem timeBaseCoeff_seven_doubleFactorial {m : ℕ} (hm : 1 ≤ m) (c : ℝ)
    (α : EuclideanSpace ℝ (Fin m)) : timeBaseCoeff m c α 7 =
      -((5‼ : ℝ) / ((m : ℝ) * ((m : ℝ) + 2) * ((m : ℝ) + 4))) * (c * ‖α‖) ^ 6 := by
  rw [show (5‼ : ℕ) = 15 by decide, Nat.cast_ofNat, timeBaseCoeff_seven hm]
/-- Explicit evaluation `timeDenomCoeff m c lam α 3 = lam * (1 / m) * (c * ‖α‖) ^ 2` (`1 ≤ m`). -/
theorem timeDenomCoeff_three {m : ℕ} (hm : 1 ≤ m) (c lam : ℝ) (α : EuclideanSpace ℝ (Fin m)) :
    timeDenomCoeff m c lam α 3 = lam * (1 / (m : ℝ)) * (c * ‖α‖) ^ 2 := by
  rw [timeDenomCoeff_of_one_le m c lam α (by omega), timeBaseCoeff_three hm]; ring
/-- Explicit evaluation `timeDenomCoeff m c lam α 5` (`1 ≤ m`). -/
theorem timeDenomCoeff_five {m : ℕ} (hm : 1 ≤ m) (c lam : ℝ) (α : EuclideanSpace ℝ (Fin m)) :
    timeDenomCoeff m c lam α 5 = -lam * (3 / ((m : ℝ) * ((m : ℝ) + 2))) * (c * ‖α‖) ^ 4 := by
  rw [timeDenomCoeff_of_one_le m c lam α (by omega), timeBaseCoeff_five hm]; ring

/-- Explicit evaluation `timeSeriesCoeff m c lam α 3` (`1 ≤ m`). -/
theorem timeSeriesCoeff_three {m : ℕ} (hm : 1 ≤ m) (c lam : ℝ) (α : EuclideanSpace ℝ (Fin m)) :
    timeSeriesCoeff m c lam α 3 = lam ^ 2 - 1 / (m : ℝ) * (c * ‖α‖) ^ 2 := by
  rw [timeSeriesCoeff_def,
    quotientRecurrence_three lam (timeBaseCoeff_one m c α) (timeBaseCoeff_two_mul m c α),
    timeBaseCoeff_three hm]; ring
/-- Explicit evaluation `timeSeriesCoeff m c lam α 4` (`1 ≤ m`). -/
theorem timeSeriesCoeff_four {m : ℕ} (hm : 1 ≤ m) (c lam : ℝ) (α : EuclideanSpace ℝ (Fin m)) :
    timeSeriesCoeff m c lam α 4 = lam ^ 3 - lam * (2 / (m : ℝ)) * (c * ‖α‖) ^ 2 := by
  rw [timeSeriesCoeff_def,
    quotientRecurrence_four lam (timeBaseCoeff_one m c α) (timeBaseCoeff_two_mul m c α),
    timeBaseCoeff_three hm]; ring
/-- Explicit closed form for `timeSeriesCoeff m c lam α 5` (`1 ≤ m`). -/
theorem timeSeriesCoeff_five {m : ℕ} (hm : 1 ≤ m) (c lam : ℝ) (α : EuclideanSpace ℝ (Fin m)) :
    timeSeriesCoeff m c lam α 5 = lam ^ 4 - lam ^ 2 * (3 / (m : ℝ)) * (c * ‖α‖) ^ 2 +
      3 / ((m : ℝ) * ((m : ℝ) + 2)) * (c * ‖α‖) ^ 4 := by
  rw [timeSeriesCoeff_def,
    quotientRecurrence_five lam (timeBaseCoeff_one m c α) (timeBaseCoeff_two_mul m c α),
    timeBaseCoeff_three hm, timeBaseCoeff_five hm]; ring
/-- Explicit closed form for `timeSeriesCoeff m c lam α 6` (`1 ≤ m`). -/
theorem timeSeriesCoeff_six {m : ℕ} (hm : 1 ≤ m) (c lam : ℝ) (α : EuclideanSpace ℝ (Fin m)) :
    timeSeriesCoeff m c lam α 6 = lam ^ 5 - lam ^ 3 * (4 / (m : ℝ)) * (c * ‖α‖) ^ 2 +
      lam * ((7 * (m : ℝ) + 2) / ((m : ℝ) ^ 2 * ((m : ℝ) + 2))) * (c * ‖α‖) ^ 4 := by
  rw [timeSeriesCoeff_def,
    quotientRecurrence_six lam (timeBaseCoeff_one m c α) (timeBaseCoeff_two_mul m c α),
    timeBaseCoeff_three hm, timeBaseCoeff_five hm]
  field_simp [show (m : ℝ) ≠ 0 by positivity, show (m : ℝ) + 2 ≠ 0 by positivity]; ring
/-- Explicit closed form for `timeSeriesCoeff m c lam α 7` (`1 ≤ m`). -/
theorem timeSeriesCoeff_seven {m : ℕ} (hm : 1 ≤ m) (c lam : ℝ) (α : EuclideanSpace ℝ (Fin m)) :
    timeSeriesCoeff m c lam α 7 = lam ^ 6 - lam ^ 4 * (5 / (m : ℝ)) * (c * ‖α‖) ^ 2 +
      lam ^ 2 * ((12 * (m : ℝ) + 6) / ((m : ℝ) ^ 2 * ((m : ℝ) + 2))) * (c * ‖α‖) ^ 4 -
      15 / ((m : ℝ) * ((m : ℝ) + 2) * ((m : ℝ) + 4)) * (c * ‖α‖) ^ 6 := by
  rw [timeSeriesCoeff_def,
    quotientRecurrence_seven lam (timeBaseCoeff_one m c α) (timeBaseCoeff_two_mul m c α),
    timeBaseCoeff_three hm, timeBaseCoeff_five hm, timeBaseCoeff_seven hm]
  field_simp [show (m : ℝ) ≠ 0 by positivity, show (m : ℝ) + 2 ≠ 0 by positivity,
    show (m : ℝ) + 4 ≠ 0 by positivity]; ring
/-- Explicit closed form for `timeSeriesCoeff m c lam α 8` (`1 ≤ m`). -/
theorem timeSeriesCoeff_eight {m : ℕ} (hm : 1 ≤ m) (c lam : ℝ) (α : EuclideanSpace ℝ (Fin m)) :
    timeSeriesCoeff m c lam α 8 = lam ^ 7 - lam ^ 5 * (6 / (m : ℝ)) * (c * ‖α‖) ^ 2 +
      lam ^ 3 * ((18 * (m : ℝ) + 12) / ((m : ℝ) ^ 2 * ((m : ℝ) + 2))) * (c * ‖α‖) ^ 4 -
      lam * ((36 * (m : ℝ) + 24) / ((m : ℝ) ^ 2 * ((m : ℝ) + 2) * ((m : ℝ) + 4))) *
        (c * ‖α‖) ^ 6 := by
  rw [timeSeriesCoeff_def,
    quotientRecurrence_eight lam (timeBaseCoeff_one m c α) (timeBaseCoeff_two_mul m c α),
    timeBaseCoeff_three hm, timeBaseCoeff_five hm, timeBaseCoeff_seven hm]
  field_simp [show (m : ℝ) ≠ 0 by positivity, show (m : ℝ) + 2 ≠ 0 by positivity,
    show (m : ℝ) + 4 ≠ 0 by positivity]; ring

/-- Exponential upper bound `|timeBaseCoeff m c α k| ≤ |c * ‖α‖| ^ (k - 1)` (`1 ≤ m`, `1 ≤ k`). -/
theorem abs_timeBaseCoeff_le {m : ℕ} (hm : 1 ≤ m) (c : ℝ) (α : EuclideanSpace ℝ (Fin m))
    {k : ℕ} (hk : 1 ≤ k) : |timeBaseCoeff m c α k| ≤ |c * ‖α‖| ^ (k - 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rcases Nat.even_or_odd (j + 1) with ⟨r, hr⟩ | ⟨r, hr⟩
  · rw [hr, show r + r = 2 * r by omega, timeBaseCoeff_two_mul, abs_zero]
    exact pow_nonneg (abs_nonneg _) _
  · obtain ⟨hpos, hle1⟩ := ascPochhammer_half_div_pos_and_le_one hm r
    rw [hr, Nat.add_sub_cancel, timeBaseCoeff_two_mul_add_one, abs_mul, abs_mul, abs_pow, abs_neg,
      abs_one, one_pow, one_mul, abs_of_pos hpos, abs_pow]
    exact mul_le_of_le_one_left (pow_nonneg (abs_nonneg _) _) hle1
/-- Exponential upper bound `|timeSeriesCoeff m c lam α n| ≤ (|c * ‖α‖| + lam) ^ (n - 1)`
(`1 ≤ m`, `0 ≤ lam`, `1 ≤ n`). -/
theorem abs_timeSeriesCoeff_le {m : ℕ} (hm : 1 ≤ m) (c : ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (α : EuclideanSpace ℝ (Fin m)) {n : ℕ} (hn : 1 ≤ n) :
    |timeSeriesCoeff m c lam α n| ≤ (|c * ‖α‖| + lam) ^ (n - 1) :=
  abs_quotientRecurrence_le (abs_nonneg _) hlam (fun _ hk ↦ abs_timeBaseCoeff_le hm c α hk) hn

/-- Power series expansion of `∑' n, θ_n(α) * z ^ n` (`1 ≤ m`, `|c * ‖α‖ * z| < 1`). -/
theorem hasSum_timeBaseCoeff_mul_pow {m : ℕ} (hm : 1 ≤ m) (c : ℝ) (α : EuclideanSpace ℝ (Fin m))
    {z : ℝ} (hz : |c * ‖α‖ * z| < 1) : HasSum (fun n : ℕ ↦ timeBaseCoeff m c α n * z ^ n)
      (z * ordinaryHypergeometric (1 / 2) 1 ((m : ℝ) / 2) (-(c * ‖α‖) ^ 2 * z ^ 2)) := by
  have hdz : |-(c * ‖α‖) ^ 2 * z ^ 2| < 1 := by
    rw [neg_mul, abs_neg, ← mul_pow, abs_pow]; exact pow_lt_one₀ (abs_nonneg _) hz (by omega)
  simp_rw [timeBaseCoeff_eq_hypergeomOddCoeff hm]
  exact hasSum_hypergeomOddCoeff_mul_pow (1 / 2) 1 ((m : ℝ) / 2) (-(c * ‖α‖) ^ 2) z hdz
/-- Power series expansion of `∑' n, σ_n(α) * z ^ n` (`1 ≤ m`, `|c * ‖α‖ * z| < 1`). -/
theorem hasSum_timeDenomCoeff_mul_pow {m : ℕ} (hm : 1 ≤ m) (c lam : ℝ)
    (α : EuclideanSpace ℝ (Fin m)) {z : ℝ} (hz : |c * ‖α‖ * z| < 1) :
    HasSum (fun n : ℕ ↦ timeDenomCoeff m c lam α n * z ^ n)
      (1 - lam * z * ordinaryHypergeometric (1 / 2) 1 ((m : ℝ) / 2) (-(c * ‖α‖) ^ 2 * z ^ 2)) := by
  have hdz : |-(c * ‖α‖) ^ 2 * z ^ 2| < 1 := by
    rw [neg_mul, abs_neg, ← mul_pow, abs_pow]; exact pow_lt_one₀ (abs_nonneg _) hz (by omega)
  simp_rw [timeDenomCoeff_eq_hypergeomShiftedCoeff hm]
  exact hasSum_hypergeomShiftedCoeff_mul_pow lam (1 / 2) 1 ((m : ℝ) / 2) (-(c * ‖α‖) ^ 2) z hdz

private lemma exists_radius_lt_inv {a lam s : ℝ} (ha : 0 ≤ a) (hlam : 0 ≤ lam) (hs : a + lam < s) :
    0 < s ∧ ∃ R, 0 ≤ R ∧ a ≤ R ∧ 0 < R + lam ∧ |s⁻¹| < (R + lam)⁻¹ := by
  have hs_pos : 0 < s := lt_of_le_of_lt (add_nonneg ha hlam) hs
  refine ⟨hs_pos, (a + (s - lam)) / 2, by linarith, by linarith, by linarith, ?_⟩
  rw [abs_of_pos (inv_pos.mpr hs_pos)]; exact inv_strictAnti₀ (by linarith) (by linarith)
private lemma summable_abs_timeSeriesCoeff_div_pow {m : ℕ} (hm : 1 ≤ m) (c : ℝ) {lam s : ℝ}
    (hlam : 0 ≤ lam) (α : Euc m) (hs : |c * ‖α‖| + lam < s) :
    Summable (fun n : ℕ ↦ |timeSeriesCoeff m c lam α n / s ^ n|) := by
  obtain ⟨_, R, hR0, hAR, hRlam, hz⟩ := exists_radius_lt_inv (abs_nonneg _) hlam hs
  refine (summable_abs_quotientRecurrence_mul_pow hR0 hlam
    (fun k hk ↦ (abs_timeBaseCoeff_le hm c α hk).trans (pow_le_pow_left₀ (abs_nonneg _) hAR _))
    hRlam hz).congr fun k ↦ by rw [timeSeriesCoeff_def, inv_pow, div_eq_mul_inv]
private lemma hasSum_timeSeriesCoeff_div_pow_hypergeom_one {m : ℕ} (hm : 1 ≤ m) (c : ℝ)
    {lam s : ℝ} (hlam : 0 ≤ lam) (α : Euc m) (hs : |c * ‖α‖| + lam < s) :
    HasSum (fun n : ℕ ↦ timeSeriesCoeff m c lam α n / s ^ n)
      ((s⁻¹ * ordinaryHypergeometric (1 / 2) 1 ((m : ℝ) / 2) (-((c * ‖α‖) ^ 2 / s ^ 2))) /
        (1 - lam * (s⁻¹ *
          ordinaryHypergeometric (1 / 2) 1 ((m : ℝ) / 2) (-((c * ‖α‖) ^ 2 / s ^ 2))))) := by
  obtain ⟨hs_pos, R, hR0, hAR, hRlam, hz⟩ := exists_radius_lt_inv (abs_nonneg _) hlam hs
  have hAs : |c * ‖α‖ * s⁻¹| < 1 := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hs_pos), ← div_eq_mul_inv, div_lt_one hs_pos]; linarith
  have hnum := (hasSum_timeBaseCoeff_mul_pow hm c α hAs).tsum_eq
  rw [show -(c * ‖α‖) ^ 2 * (s⁻¹) ^ 2 = -((c * ‖α‖) ^ 2 / s ^ 2) by
    rw [inv_pow, neg_mul, div_eq_mul_inv]] at hnum
  have hquot := hasSum_quotientRecurrence_mul_pow hR0 hlam (timeBaseCoeff_zero m c α)
    (timeBaseCoeff_one m c α)
    (fun k hk ↦ (abs_timeBaseCoeff_le hm c α hk).trans (pow_le_pow_left₀ (abs_nonneg _) hAR _))
    hRlam hz
  rw [hnum] at hquot
  exact hquot.congr_fun fun n ↦ by rw [timeSeriesCoeff_def, inv_pow, div_eq_mul_inv]

/-- Inverse-Laplace power series expansion `∑' n, γ_n(α) / s ^ n` matching the Gauss
hypergeometric resolvent (`2 ≤ m`, `0 ≤ lam`, `|c * ‖α‖| + lam < s`). -/
theorem hasSum_timeSeriesCoeff_div_pow {m : ℕ} (hm : 2 ≤ m) (c : ℝ) {lam s : ℝ} (hlam : 0 ≤ lam)
    (α : EuclideanSpace ℝ (Fin m)) (hs : |c * ‖α‖| + lam < s) :
    HasSum (fun n : ℕ ↦ timeSeriesCoeff m c lam α n / s ^ n)
      (ordinaryHypergeometric (1 / 2) (((m : ℝ) - 2) / 2) ((m : ℝ) / 2)
          ((c * ‖α‖) ^ 2 / (s ^ 2 + (c * ‖α‖) ^ 2)) /
        (Real.sqrt (s ^ 2 + (c * ‖α‖) ^ 2) - lam * ordinaryHypergeometric (1 / 2)
          (((m : ℝ) - 2) / 2) ((m : ℝ) / 2) ((c * ‖α‖) ^ 2 / (s ^ 2 + (c * ‖α‖) ^ 2)))) := by
  have hs_pos : 0 < s := lt_of_le_of_lt (add_nonneg (abs_nonneg _) hlam) hs
  have hpfaff := inv_sqrt_sq_add_sq_mul_ordinaryHypergeometric_eq hm hs_pos (by linarith)
  have hK : 0 < Real.sqrt (s ^ 2 + (c * ‖α‖) ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have h1 := hasSum_timeSeriesCoeff_div_pow_hypergeom_one (by omega : 1 ≤ m) c hlam α hs
  rw [← hpfaff] at h1; convert h1 using 1
  rw [← mul_div_mul_right _ _ (inv_ne_zero hK.ne')]; congr 1; · ring
  field_simp [hK.ne']
/-- Infinite sum `∑' n, γ_n(α) / s ^ n` (`2 ≤ m`, `0 ≤ lam`, `|c * ‖α‖| + lam < s`). -/
theorem tsum_timeSeriesCoeff_div_pow {m : ℕ} (hm : 2 ≤ m) (c : ℝ) {lam s : ℝ} (hlam : 0 ≤ lam)
    (α : EuclideanSpace ℝ (Fin m)) (hs : |c * ‖α‖| + lam < s) :
    ∑' n : ℕ, timeSeriesCoeff m c lam α n / s ^ n =
      ordinaryHypergeometric (1 / 2) (((m : ℝ) - 2) / 2) ((m : ℝ) / 2)
          ((c * ‖α‖) ^ 2 / (s ^ 2 + (c * ‖α‖) ^ 2)) /
        (Real.sqrt (s ^ 2 + (c * ‖α‖) ^ 2) - lam * ordinaryHypergeometric (1 / 2)
          (((m : ℝ) - 2) / 2) ((m : ℝ) / 2) ((c * ‖α‖) ^ 2 / (s ^ 2 + (c * ‖α‖) ^ 2))) :=
  (hasSum_timeSeriesCoeff_div_pow hm c hlam α hs).tsum_eq
end TimeCoefficients

/-! ### 2. Time power series representation of the characteristic function -/
section TimePowerSeriesTheorem

private lemma abs_timeSeriesTerm_le {m : ℕ} (hm : 1 ≤ m) (c : ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (α : Euc m) (n : ℕ) {u T : ℝ} (hu : |u| ≤ T) :
    ‖timeSeriesCoeff m c lam α (n + 1) / (n ! : ℝ) * u ^ n‖ ≤
      ((|c * ‖α‖| + lam) * T) ^ n / (n ! : ℝ) := by
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < n !), abs_pow]
  calc |timeSeriesCoeff m c lam α (n + 1)| / (n ! : ℝ) * |u| ^ n
      ≤ (|c * ‖α‖| + lam) ^ n / (n ! : ℝ) * T ^ n :=
        mul_le_mul (div_le_div_of_nonneg_right
          (by simpa using abs_timeSeriesCoeff_le hm c hlam α (Nat.le_add_left 1 n)) (by positivity))
          (pow_le_pow_left₀ (abs_nonneg u) hu n) (pow_nonneg (abs_nonneg u) n) (by positivity)
    _ = ((|c * ‖α‖| + lam) * T) ^ n / (n ! : ℝ) := by rw [mul_pow, div_mul_eq_mul_div]
private lemma tsum_pow_div_factorial_eq_exp (x : ℝ) :
    ∑' n : ℕ, x ^ n / (n ! : ℝ) = Real.exp x := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

/-- Summability of `n ↦ timeSeriesCoeff m c lam α (n + 1) / n! * t ^ n` on `ℝ` (`1 ≤ m`,
`0 ≤ lam`). -/
theorem summable_timeSeriesCoeff_div_factorial_mul_pow {m : ℕ} (hm : 1 ≤ m) (c : ℝ) {lam : ℝ}
    (hlam : 0 ≤ lam) (α : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    Summable (fun n : ℕ ↦ timeSeriesCoeff m c lam α (n + 1) / (n ! : ℝ) * t ^ n) :=
  Summable.of_norm_bounded (Real.summable_pow_div_factorial ((|c * ‖α‖| + lam) * |t|))
    fun n ↦ abs_timeSeriesTerm_le hm c hlam α n le_rfl

private def timeSeriesCandidate (m : ℕ) (c lam : ℝ) (α : Euc m) (u : ℝ) : ℝ :=
  Real.exp (-lam * u) * ∑' n : ℕ, timeSeriesCoeff m c lam α (n + 1) / (n ! : ℝ) * u ^ n
private lemma continuous_timeSeriesCandidate {m : ℕ} (hm : 1 ≤ m) (c : ℝ) {lam : ℝ}
    (hlam : 0 ≤ lam) (α : Euc m) : Continuous (timeSeriesCandidate m c lam α) := by
  refine (by fun_prop : Continuous fun u : ℝ ↦ Real.exp (-lam * u)).mul
    (continuous_iff_continuousAt.mpr fun x ↦ ?_)
  set T : ℝ := |x| + 1
  have hcont := continuousOn_tsum (s := Metric.closedBall (0 : ℝ) T) (fun n ↦ by fun_prop)
    (Real.summable_pow_div_factorial ((|c * ‖α‖| + lam) * T))
    fun n u hu ↦ abs_timeSeriesTerm_le hm c hlam α n (by simpa [Real.dist_eq] using hu)
  exact hcont.continuousAt (Metric.closedBall_mem_nhds_of_mem (by dsimp [T]; simp))
private lemma abs_timeSeriesCandidate_le_exp {m : ℕ} (hm : 1 ≤ m) (c : ℝ) {lam : ℝ}
    (hlam : 0 ≤ lam) (α : Euc m) {u : ℝ} (hu : 0 ≤ u) :
    |timeSeriesCandidate m c lam α u| ≤ 1 * Real.exp (|c * ‖α‖| * u) := by
  set L : ℝ := |c * ‖α‖| + lam
  have hsum_norm : Summable (fun n : ℕ ↦
      ‖timeSeriesCoeff m c lam α (n + 1) / (n ! : ℝ) * u ^ n‖) :=
    (Real.summable_pow_div_factorial (L * u)).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      fun n ↦ abs_timeSeriesTerm_le hm c hlam α n (abs_of_nonneg hu).le
  have htsum_le : ‖∑' n : ℕ, timeSeriesCoeff m c lam α (n + 1) / (n ! : ℝ) * u ^ n‖ ≤
      Real.exp (L * u) :=
    (norm_tsum_le_tsum_norm hsum_norm).trans <|
      (hsum_norm.tsum_le_tsum (fun n ↦ abs_timeSeriesTerm_le hm c hlam α n (abs_of_nonneg hu).le)
        (Real.summable_pow_div_factorial (L * u))).trans_eq (tsum_pow_div_factorial_eq_exp (L * u))
  rw [Real.norm_eq_abs] at htsum_le
  rw [timeSeriesCandidate, abs_mul, abs_of_pos (Real.exp_pos _), one_mul]
  exact (mul_le_mul_of_nonneg_left htsum_le (Real.exp_pos _).le).trans_eq
    (by rw [← Real.exp_add]; congr 1; dsimp [L]; ring)
private lemma integral_exp_neg_mul_timeSeriesCandidate {m : ℕ} (hm : 2 ≤ m) (c : ℝ) {lam s : ℝ}
    (hlam : 0 < lam) (α : Euc m) (hs : |c * ‖α‖| < s) :
    ∫ u in Ioi (0 : ℝ), Real.exp (-(s * u)) * timeSeriesCandidate m c lam α u =
      ∫ u in Ioi (0 : ℝ), Real.exp (-(s * u)) * markovFlightCharFun m c lam α u := by
  have hs_pos : 0 < s := lt_of_le_of_lt (abs_nonneg _) hs
  set w : ℝ := s + lam
  have hw_gt : |c * ‖α‖| + lam < w := by dsimp [w]; linarith
  have hw : 0 < w := lt_of_le_of_lt (add_nonneg (abs_nonneg _) hlam.le) hw_gt
  let F : ℕ → ℝ → ℝ := fun n u ↦
    timeSeriesCoeff m c lam α (n + 1) * (Real.exp (-(w * u)) * (u ^ n / (n ! : ℝ)))
  have hF_norm : ∀ n : ℕ, ∫ u in Ioi (0 : ℝ), ‖F n u‖ =
      |timeSeriesCoeff m c lam α (n + 1) / w ^ (n + 1)| := fun n ↦ by
    have hcongr : ∫ u in Ioi (0 : ℝ), ‖F n u‖ = |timeSeriesCoeff m c lam α (n + 1)| *
        ∫ u in Ioi (0 : ℝ), Real.exp (-(w * u)) * (u ^ n / (n ! : ℝ)) := by
      rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦
        by dsimp only [F]; rw [Real.norm_eq_abs, abs_mul,
          abs_of_pos (mul_pos (Real.exp_pos _) (by positivity))]
    rw [hcongr, integral_exp_neg_mul_pow_div_factorial n hw, abs_div,
      abs_of_pos (pow_pos hw (n + 1)), div_eq_mul_inv]
  have hsum_norm : Summable (fun n : ℕ ↦ ∫ u in Ioi (0 : ℝ), ‖F n u‖) := by
    simp_rw [hF_norm]
    exact (summable_nat_add_iff 1).mpr
      (summable_abs_timeSeriesCoeff_div_pow (by omega) c hlam.le α hw_gt)
  have hdom := hasSum_integral_of_summable_integral_norm
    (fun n ↦ (integrableOn_exp_neg_mul_pow_div_factorial n hw).const_mul _) hsum_norm
  have htsum_eq : ∫ u in Ioi (0 : ℝ), (∑' n : ℕ, F n u) =
      ∫ u in Ioi (0 : ℝ), Real.exp (-(s * u)) * timeSeriesCandidate m c lam α u :=
    setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by
      rw [timeSeriesCandidate, ← mul_assoc, ← Real.exp_add,
        show -(s * u) + -lam * u = -(w * u) by dsimp [w]; ring, ← tsum_mul_left]
      exact tsum_congr fun n ↦ by dsimp [F]; ring
  rw [htsum_eq] at hdom
  have hF_eval : ∀ n : ℕ, ∫ u in Ioi (0 : ℝ), F n u =
      timeSeriesCoeff m c lam α (n + 1) / w ^ (n + 1) := fun n ↦ by
    dsimp only [F]
    rw [integral_const_mul, integral_exp_neg_mul_pow_div_factorial n hw, div_eq_mul_inv]
  have hshift := (hasSum_nat_add_iff' 1).mpr (hasSum_timeSeriesCoeff_div_pow hm c hlam.le α hw_gt)
  simp only [Finset.sum_range_one, timeSeriesCoeff_zero, pow_zero, div_one, sub_zero] at hshift
  simp_rw [← hF_eval] at hshift
  rw [hdom.unique hshift, integral_exp_neg_mul_markovFlightCharFun hm c hlam hs_pos α]

/-- Series representation of `markovFlightCharFun` in powers of time `t` (`2 ≤ m`, `0 < lam`,
`0 ≤ t`). -/
theorem hasSum_markovFlightCharFun_timeSeries {m : ℕ} (hm : 2 ≤ m) (c : ℝ) {lam : ℝ}
    (hlam : 0 < lam) (α : EuclideanSpace ℝ (Fin m)) {t : ℝ} (ht : 0 ≤ t) :
    HasSum (fun n : ℕ ↦ Real.exp (-lam * t) *
      (timeSeriesCoeff m c lam α (n + 1) / (n ! : ℝ) * t ^ n))
      (markovFlightCharFun m c lam α t) := by
  have heq : EqOn (timeSeriesCandidate m c lam α) (markovFlightCharFun m c lam α) (Ici 0) :=
    eqOn_Ici_of_integral_exp_neg_mul_eq
      (continuous_timeSeriesCandidate (by omega) c hlam.le α).continuousOn
      (continuousOn_markovFlightCharFun (by omega) c hlam α)
      (fun u hu ↦ abs_timeSeriesCandidate_le_exp (by omega) c hlam.le α hu.le)
      (fun u hu ↦ (abs_markovFlightCharFun_le_one (by omega) c hlam α u).trans <| by
        rw [one_mul]; exact Real.one_le_exp (mul_nonneg (abs_nonneg _) hu.le))
      |c * ‖α‖| (fun s hs ↦ integral_exp_neg_mul_timeSeriesCandidate hm c hlam α hs)
  rw [← heq ht, timeSeriesCandidate]
  exact (summable_timeSeriesCoeff_div_factorial_mul_pow (by omega) c hlam.le α t).hasSum.mul_left _
/-- Infinite-sum power-series representation
`markovFlightCharFun m c lam α t = exp (-lam * t) * ∑' n, γ_{n+1}(α) / n! * t ^ n` (`2 ≤ m`,
`0 < lam`, `0 ≤ t`). -/
theorem markovFlightCharFun_eq_tsum_timeSeries {m : ℕ} (hm : 2 ≤ m) (c : ℝ) {lam : ℝ}
    (hlam : 0 < lam) (α : EuclideanSpace ℝ (Fin m)) {t : ℝ} (ht : 0 ≤ t) :
    markovFlightCharFun m c lam α t =
      Real.exp (-lam * t) * ∑' n : ℕ, timeSeriesCoeff m c lam α (n + 1) / (n ! : ℝ) * t ^ n := by
  rw [← (hasSum_markovFlightCharFun_timeSeries hm c hlam α ht).tsum_eq, tsum_mul_left]

end TimePowerSeriesTheorem

/-! ### 3. Truncated expansions, determinantal form, polynomial degree, and parity split -/
section Remarks

/-- Decomposition of `markovFlightCharFun m c lam α t` into its first `N` time-series terms and an
explicit infinite tail (`2 ≤ m`, `0 < lam`, `0 ≤ t`). -/
theorem markovFlightCharFun_eq_exp_mul_sum_range_add_tsum {m : ℕ} (hm : 2 ≤ m) (c : ℝ) {lam : ℝ}
    (hlam : 0 < lam) (α : EuclideanSpace ℝ (Fin m)) {t : ℝ} (ht : 0 ≤ t) (N : ℕ) :
    markovFlightCharFun m c lam α t = Real.exp (-lam * t) *
      ((∑ n ∈ Finset.range N, timeSeriesCoeff m c lam α (n + 1) / (n ! : ℝ) * t ^ n) +
        ∑' k : ℕ, timeSeriesCoeff m c lam α (k + N + 1) / ((k + N)! : ℝ) * t ^ (k + N)) := by
  rw [markovFlightCharFun_eq_tsum_timeSeries hm c hlam α ht,
    ← (summable_timeSeriesCoeff_div_factorial_mul_pow (by omega) c hlam.le α t).sum_add_tsum_nat_add
      N]
/-- Small-time `o(t ^ N)` asymptotic for the `N`-th order truncated time power series of
`markovFlightCharFun` (`2 ≤ m`, `0 < lam`). -/
theorem markovFlightCharFun_sub_exp_mul_sum_range_isLittleO {m : ℕ} (hm : 2 ≤ m) (c : ℝ) {lam : ℝ}
    (hlam : 0 < lam) (α : EuclideanSpace ℝ (Fin m)) (N : ℕ) :
    (fun t : ℝ ↦ markovFlightCharFun m c lam α t - Real.exp (-lam * t) *
        ∑ n ∈ Finset.range (N + 1), timeSeriesCoeff m c lam α (n + 1) / (n ! : ℝ) * t ^ n)
      =o[𝓝[>] 0] (fun t : ℝ ↦ t ^ N) := by
  set L : ℝ := |c * ‖α‖| + lam
  set C₀ : ℝ := L ^ (N + 1) * Real.exp L
  have hC₀ : 0 < C₀ := by have : 0 < L := add_pos_of_nonneg_of_pos (abs_nonneg _) hlam; positivity
  rw [isLittleO_iff]; intro ε hε
  filter_upwards [Ioo_mem_nhdsGT (lt_min zero_lt_one (div_pos hε hC₀))] with t ⟨ht0, ht_lt⟩
  have ht1 : t ≤ 1 := (ht_lt.trans_le (min_le_left _ _)).le
  have htC : C₀ * t ≤ ε := (mul_lt_mul_of_pos_left (ht_lt.trans_le (min_le_right _ _))
    hC₀).le.trans_eq (mul_div_cancel₀ ε hC₀.ne')
  rw [markovFlightCharFun_eq_exp_mul_sum_range_add_tsum hm c hlam α ht0.le (N + 1), mul_add,
    add_sub_cancel_left]
  let g : ℕ → ℝ := fun k ↦
    timeSeriesCoeff m c lam α (k + (N + 1) + 1) / ((k + (N + 1))! : ℝ) * t ^ (k + (N + 1))
  have hg_le : ∀ k : ℕ, ‖g k‖ ≤ L ^ (N + 1) * t ^ (N + 1) * (L ^ k / (k ! : ℝ)) := fun k ↦ by
    have h1 := abs_timeSeriesTerm_le (by omega) c hlam.le α (k + (N + 1)) (abs_of_pos ht0).le
    have hfac : (k ! : ℝ) ≤ ((k + (N + 1))! : ℝ) := Nat.cast_le.mpr (Nat.factorial_le (by omega))
    calc ‖g k‖ ≤ (L * t) ^ (k + (N + 1)) / (k ! : ℝ) :=
          h1.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hfac)
      _ = L ^ (N + 1) * t ^ (N + 1) * t ^ k * (L ^ k / (k ! : ℝ)) := by
          rw [mul_pow, pow_add L, pow_add t]; ring
      _ ≤ L ^ (N + 1) * t ^ (N + 1) * 1 * (L ^ k / (k ! : ℝ)) := by
          gcongr; exact pow_le_one₀ ht0.le ht1
      _ = L ^ (N + 1) * t ^ (N + 1) * (L ^ k / (k ! : ℝ)) := by ring
  have hg_sum := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hg_le
    ((Real.summable_pow_div_factorial L).mul_left _)
  have htail : ‖∑' k : ℕ, g k‖ ≤ C₀ * t ^ (N + 1) := (norm_tsum_le_tsum_norm hg_sum).trans <|
    (hg_sum.tsum_le_tsum hg_le ((Real.summable_pow_div_factorial L).mul_left _)).trans_eq <| by
      rw [tsum_mul_left, tsum_pow_div_factorial_eq_exp]; dsimp [C₀]; ring
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), ← Real.norm_eq_abs,
    Real.norm_eq_abs (t ^ N), abs_of_pos (pow_pos ht0 N)]
  calc Real.exp (-lam * t) * ‖∑' k : ℕ, g k‖
      ≤ 1 * (C₀ * t ^ (N + 1)) :=
        mul_le_mul (Real.exp_le_one_iff.mpr (by nlinarith)) htail (norm_nonneg _) zero_le_one
    _ = (C₀ * t) * t ^ N := by rw [pow_succ]; ring
    _ ≤ ε * t ^ N := mul_le_mul_of_nonneg_right htC (pow_nonneg ht0.le N)

private lemma sum_range_five_timeSeriesCoeff {m : ℕ} (hm : 1 ≤ m) (c lam : ℝ) (α : Euc m)
    (t : ℝ) : ∑ n ∈ Finset.range 5, timeSeriesCoeff m c lam α (n + 1) / (n ! : ℝ) * t ^ n =
      1 + lam * t + 1 / (2! : ℝ) * (lam ^ 2 - 1 / (m : ℝ) * (c * ‖α‖) ^ 2) * t ^ 2 +
        1 / (3! : ℝ) * (lam ^ 3 - lam * (2 / (m : ℝ)) * (c * ‖α‖) ^ 2) * t ^ 3 +
        1 / (4! : ℝ) * (lam ^ 4 - lam ^ 2 * (3 / (m : ℝ)) * (c * ‖α‖) ^ 2 +
          3 / ((m : ℝ) * ((m : ℝ) + 2)) * (c * ‖α‖) ^ 4) * t ^ 4 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [timeSeriesCoeff_one, timeSeriesCoeff_two, timeSeriesCoeff_three hm, timeSeriesCoeff_four hm,
    timeSeriesCoeff_five hm, Nat.factorial_zero, Nat.factorial_one]; push_cast; ring

/-- Exact five-term small-time expansion of `markovFlightCharFun m c lam α t` with explicit
infinite tail (`2 ≤ m`, `0 < lam`, `0 ≤ t`). -/
theorem markovFlightCharFun_five_term_expansion {m : ℕ} (hm : 2 ≤ m) (c : ℝ) {lam : ℝ}
    (hlam : 0 < lam) (α : EuclideanSpace ℝ (Fin m)) {t : ℝ} (ht : 0 ≤ t) :
    markovFlightCharFun m c lam α t = Real.exp (-lam * t) *
      (1 + lam * t + 1 / (2! : ℝ) * (lam ^ 2 - 1 / (m : ℝ) * (c * ‖α‖) ^ 2) * t ^ 2 +
        1 / (3! : ℝ) * (lam ^ 3 - lam * (2 / (m : ℝ)) * (c * ‖α‖) ^ 2) * t ^ 3 +
        1 / (4! : ℝ) * (lam ^ 4 - lam ^ 2 * (3 / (m : ℝ)) * (c * ‖α‖) ^ 2 +
          3 / ((m : ℝ) * ((m : ℝ) + 2)) * (c * ‖α‖) ^ 4) * t ^ 4 +
        ∑' k : ℕ, timeSeriesCoeff m c lam α (k + 6) / ((k + 5)! : ℝ) * t ^ (k + 5)) := by
  rw [markovFlightCharFun_eq_exp_mul_sum_range_add_tsum hm c hlam α ht 5,
    sum_range_five_timeSeriesCoeff (by omega) c lam α t]
/-- Five-term small-time asymptotic expansion of `markovFlightCharFun` up to `o(t ^ 4)` (`2 ≤ m`,
`0 < lam`). -/
theorem markovFlightCharFun_five_term_isLittleO {m : ℕ} (hm : 2 ≤ m) (c : ℝ) {lam : ℝ}
    (hlam : 0 < lam) (α : EuclideanSpace ℝ (Fin m)) :
    (fun t : ℝ ↦ markovFlightCharFun m c lam α t - Real.exp (-lam * t) *
      (1 + lam * t + 1 / (2! : ℝ) * (lam ^ 2 - 1 / (m : ℝ) * (c * ‖α‖) ^ 2) * t ^ 2 +
        1 / (3! : ℝ) * (lam ^ 3 - lam * (2 / (m : ℝ)) * (c * ‖α‖) ^ 2) * t ^ 3 +
        1 / (4! : ℝ) * (lam ^ 4 - lam ^ 2 * (3 / (m : ℝ)) * (c * ‖α‖) ^ 2 +
          3 / ((m : ℝ) * ((m : ℝ) + 2)) * (c * ‖α‖) ^ 4) * t ^ 4))
      =o[𝓝[>] 0] (fun t : ℝ ↦ t ^ 4) :=
  (markovFlightCharFun_sub_exp_mul_sum_range_isLittleO hm c hlam α 4).congr_left fun t ↦ by
    rw [sum_range_five_timeSeriesCoeff (by omega) c lam α t]

/-- Toeplitz–Hessenberg determinant representation of `timeSeriesCoeff` (`1 ≤ n`). -/
theorem timeSeriesCoeff_eq_neg_one_pow_mul_det (m : ℕ) (c lam : ℝ) (α : EuclideanSpace ℝ (Fin m))
    {n : ℕ} (hn : 1 ≤ n) : timeSeriesCoeff m c lam α n =
      (-1 : ℝ) ^ (n + 1) * (quotientHessenbergMatrix lam (timeBaseCoeff m c α) n).det := by
  rw [timeSeriesCoeff_def,
    ← neg_one_pow_mul_det_quotientHessenbergMatrix lam (timeBaseCoeff_one m c α) hn]
/-- Explicit `2 × 2` Hessenberg determinant evaluation giving `γ_2 = lam`. -/
theorem det_quotientHessenbergMatrix_timeBaseCoeff_two (m : ℕ) (c lam : ℝ)
    (α : EuclideanSpace ℝ (Fin m)) :
    (-1 : ℝ) ^ 3 * (quotientHessenbergMatrix lam (timeBaseCoeff m c α) 2).det = lam := by
  rw [← timeSeriesCoeff_eq_neg_one_pow_mul_det m c lam α (by omega : 1 ≤ 2), timeSeriesCoeff_two]
/-- Explicit `3 × 3` Hessenberg determinant evaluation giving `γ_3` (`1 ≤ m`). -/
theorem det_quotientHessenbergMatrix_timeBaseCoeff_three {m : ℕ} (hm : 1 ≤ m) (c lam : ℝ)
    (α : EuclideanSpace ℝ (Fin m)) :
    (-1 : ℝ) ^ 4 * (quotientHessenbergMatrix lam (timeBaseCoeff m c α) 3).det =
      lam ^ 2 - 1 / (m : ℝ) * (c * ‖α‖) ^ 2 := by
  rw [← timeSeriesCoeff_eq_neg_one_pow_mul_det m c lam α (by omega : 1 ≤ 3),
    timeSeriesCoeff_three hm]
/-- Explicit `4 × 4` Hessenberg determinant evaluation giving `γ_4` (`1 ≤ m`). -/
theorem det_quotientHessenbergMatrix_timeBaseCoeff_four {m : ℕ} (hm : 1 ≤ m) (c lam : ℝ)
    (α : EuclideanSpace ℝ (Fin m)) :
    (-1 : ℝ) ^ 5 * (quotientHessenbergMatrix lam (timeBaseCoeff m c α) 4).det =
      lam ^ 3 - lam * (2 / (m : ℝ)) * (c * ‖α‖) ^ 2 := by
  rw [← timeSeriesCoeff_eq_neg_one_pow_mul_det m c lam α (by omega : 1 ≤ 4),
    timeSeriesCoeff_four hm]
/-- Explicit `5 × 5` Hessenberg determinant evaluation giving `γ_5` (`1 ≤ m`). -/
theorem det_quotientHessenbergMatrix_timeBaseCoeff_five {m : ℕ} (hm : 1 ≤ m) (c lam : ℝ)
    (α : EuclideanSpace ℝ (Fin m)) :
    (-1 : ℝ) ^ 6 * (quotientHessenbergMatrix lam (timeBaseCoeff m c α) 5).det =
      lam ^ 4 - lam ^ 2 * (3 / (m : ℝ)) * (c * ‖α‖) ^ 2 +
        3 / ((m : ℝ) * ((m : ℝ) + 2)) * (c * ‖α‖) ^ 4 := by
  rw [← timeSeriesCoeff_eq_neg_one_pow_mul_det m c lam α (by omega : 1 ≤ 5),
    timeSeriesCoeff_five hm]

/-- Scalar weight `(-1) ^ k * ((1 / 2)_k / (m / 2)_k) * c ^ (2 * k)` multiplying `‖α‖ ^ (2 * k)`. -/
def timeBaseWeight (m : ℕ) (c : ℝ) (k : ℕ) : ℝ :=
  (-1 : ℝ) ^ k * ((ascPochhammer ℝ k).eval (1 / 2) / (ascPochhammer ℝ k).eval ((m : ℝ) / 2)) *
    c ^ (2 * k)
/-- Definitional equation for `timeBaseWeight`. -/
theorem timeBaseWeight_def (m : ℕ) (c : ℝ) (k : ℕ) : timeBaseWeight m c k = (-1 : ℝ) ^ k *
    ((ascPochhammer ℝ k).eval (1 / 2) / (ascPochhammer ℝ k).eval ((m : ℝ) / 2)) * c ^ (2 * k) :=
  by rfl
@[simp, grind =] theorem timeBaseWeight_zero (m : ℕ) (c : ℝ) : timeBaseWeight m c 0 = 1 := by
  simp [timeBaseWeight_def]
/-- Polynomial family `P_n ∈ ℝ[X]` such that `P_n(‖α‖^2) = timeSeriesCoeff m c lam α n`. -/
def timeSeriesPoly (m : ℕ) (c lam : ℝ) (n : ℕ) : Polynomial ℝ :=
  quotientRecurrencePoly lam (timeBaseWeight m c) n
/-- Definitional equation for `timeSeriesPoly`. -/
theorem timeSeriesPoly_def (m : ℕ) (c lam : ℝ) (n : ℕ) :
    timeSeriesPoly m c lam n = quotientRecurrencePoly lam (timeBaseWeight m c) n := by rfl
@[simp, grind =] theorem timeSeriesPoly_zero (m : ℕ) (c lam : ℝ) : timeSeriesPoly m c lam 0 = 0 :=
  by simp [timeSeriesPoly_def]
@[simp, grind =] theorem timeSeriesPoly_one (m : ℕ) (c lam : ℝ) : timeSeriesPoly m c lam 1 = 1 := by
  simp [timeSeriesPoly_def]

section PolyEvalAndParity
variable (m : ℕ) (c lam : ℝ) (α : EuclideanSpace ℝ (Fin m))

/-- Evaluation of `timeSeriesPoly m c lam n` at `‖α‖ ^ 2` equals `timeSeriesCoeff m c lam α n`. -/
theorem eval_timeSeriesPoly (n : ℕ) :
    (timeSeriesPoly m c lam n).eval (‖α‖ ^ 2) = timeSeriesCoeff m c lam α n := by
  rw [timeSeriesPoly_def, eval_quotientRecurrencePoly, timeSeriesCoeff_def]; congr 1; ext j
  rcases Nat.even_or_odd j with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · simp [show r + r = 2 * r by omega]
  · simp only [Nat.not_even_two_mul_add_one, ↓reduceIte, Nat.add_sub_cancel,
      Nat.mul_div_right r zero_lt_two, timeBaseCoeff_two_mul_add_one, timeBaseWeight_def]
    rw [mul_pow, ← pow_mul]; ring
/-- Coordinate sum-of-squares evaluation identity for `timeSeriesPoly`. -/
theorem eval_sum_sq_timeSeriesPoly (n : ℕ) :
    (timeSeriesPoly m c lam n).eval (∑ i : Fin m, (α i) ^ 2) = timeSeriesCoeff m c lam α n := by
  have hsq : ∑ i : Fin m, (α i) ^ 2 = ‖α‖ ^ 2 :=
    (Finset.sum_congr rfl fun i _ ↦ (sq_abs (α i)).symm.trans (by rw [Real.norm_eq_abs])).trans
      (EuclideanSpace.norm_sq_eq α).symm
  rw [hsq, eval_timeSeriesPoly]
/-- Evaluation of `(timeSeriesPoly m c lam n).comp (X ^ 2)` at `‖α‖` equals `timeSeriesCoeff`. -/
theorem eval_comp_X_sq_timeSeriesPoly (n : ℕ) :
    ((timeSeriesPoly m c lam n).comp (Polynomial.X ^ 2)).eval ‖α‖ =
      timeSeriesCoeff m c lam α n := by
  rw [Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X, eval_timeSeriesPoly]
/-- Even-index split recurrence
`γ_{2n}(α) = lam * ∑ k ∈ range n, γ_{2n - 2k - 1}(α) * θ_{2k + 1}(α)` (`1 ≤ n`). -/
theorem timeSeriesCoeff_two_mul {n : ℕ} (hn : 1 ≤ n) :
    timeSeriesCoeff m c lam α (2 * n) = lam * ∑ k ∈ Finset.range n,
      timeSeriesCoeff m c lam α (2 * n - 2 * k - 1) * timeBaseCoeff m c α (2 * k + 1) := by
  simp_rw [timeSeriesCoeff_def]
  exact quotientRecurrence_two_mul lam (timeBaseCoeff_two_mul m c α) hn
/-- Odd-index split recurrence
`γ_{2n + 1}(α) = θ_{2n + 1}(α) + lam * ∑ k ∈ range n, γ_{2n - 2k}(α) * θ_{2k + 1}(α)` (`1 ≤ n`). -/
theorem timeSeriesCoeff_two_mul_add_one {n : ℕ} (hn : 1 ≤ n) :
    timeSeriesCoeff m c lam α (2 * n + 1) = timeBaseCoeff m c α (2 * n + 1) +
      lam * ∑ k ∈ Finset.range n,
        timeSeriesCoeff m c lam α (2 * n - 2 * k) * timeBaseCoeff m c α (2 * k + 1) := by
  simp_rw [timeSeriesCoeff_def]
  exact quotientRecurrence_two_mul_add_one lam (timeBaseCoeff_two_mul m c α) hn
end PolyEvalAndParity

private lemma alternating_timeBaseWeight_pos {m : ℕ} (hm : 1 ≤ m) {c : ℝ} (hc : 0 < c) (k : ℕ) :
    0 < (-1 : ℝ) ^ k * timeBaseWeight m c k := by
  obtain ⟨hdiv_pos, _⟩ := ascPochhammer_half_div_pos_and_le_one hm k
  have hsign : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by rw [← mul_pow, mul_neg_one, neg_neg, one_pow]
  rw [timeBaseWeight_def, ← mul_assoc, ← mul_assoc, hsign, one_mul]
  exact mul_pos hdiv_pos (pow_pos hc _)
/-- Nonvanishing of `timeSeriesPoly m c lam n` for `1 ≤ m`, `0 < c`, `0 < lam`, and `1 ≤ n`. -/
theorem timeSeriesPoly_ne_zero {m : ℕ} (hm : 1 ≤ m) {c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam)
    {n : ℕ} (hn : 1 ≤ n) : timeSeriesPoly m c lam n ≠ 0 := by
  rw [timeSeriesPoly_def]
  exact quotientRecurrencePoly_ne_zero hlam (alternating_timeBaseWeight_pos hm hc) hn
/-- Exact natural degree `(timeSeriesPoly m c lam n).natDegree = (n - 1) / 2` (`1 ≤ m`, `0 < c`,
`0 < lam`, `1 ≤ n`). -/
theorem natDegree_timeSeriesPoly {m : ℕ} (hm : 1 ≤ m) {c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam)
    {n : ℕ} (hn : 1 ≤ n) : (timeSeriesPoly m c lam n).natDegree = (n - 1) / 2 := by
  rw [timeSeriesPoly_def]
  exact natDegree_quotientRecurrencePoly hlam (alternating_timeBaseWeight_pos hm hc) hn
/-- Exact degree `(timeSeriesPoly m c lam n).degree = ((n - 1) / 2 : ℕ)` (`1 ≤ m`, `0 < c`,
`0 < lam`, `1 ≤ n`). -/
theorem degree_timeSeriesPoly {m : ℕ} (hm : 1 ≤ m) {c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam)
    {n : ℕ} (hn : 1 ≤ n) : (timeSeriesPoly m c lam n).degree = ((n - 1) / 2 : ℕ) := by
  rw [timeSeriesPoly_def]
  exact degree_quotientRecurrencePoly hlam (alternating_timeBaseWeight_pos hm hc) hn
/-- Exact natural degree `2 * ((n - 1) / 2)` of `(timeSeriesPoly m c lam n).comp (X ^ 2)` in `‖α‖`
(`1 ≤ m`, `0 < c`, `0 < lam`, `1 ≤ n`). -/
theorem natDegree_comp_X_sq_timeSeriesPoly {m : ℕ} (hm : 1 ≤ m) {c lam : ℝ} (hc : 0 < c)
    (hlam : 0 < lam) {n : ℕ} (hn : 1 ≤ n) :
    ((timeSeriesPoly m c lam n).comp (Polynomial.X ^ 2)).natDegree = 2 * ((n - 1) / 2) := by
  rw [Polynomial.natDegree_comp, natDegree_timeSeriesPoly hm hc hlam hn,
    Polynomial.natDegree_X_pow, mul_comm]
/-- Exact degree `(2 * ((n - 1) / 2) : ℕ)` of `(timeSeriesPoly m c lam n).comp (X ^ 2)` in `‖α‖`
(`1 ≤ m`, `0 < c`, `0 < lam`, `1 ≤ n`). -/
theorem degree_comp_X_sq_timeSeriesPoly {m : ℕ} (hm : 1 ≤ m) {c lam : ℝ} (hc : 0 < c)
    (hlam : 0 < lam) {n : ℕ} (hn : 1 ≤ n) :
    ((timeSeriesPoly m c lam n).comp (Polynomial.X ^ 2)).degree = (2 * ((n - 1) / 2) : ℕ) := by
  have hdegX : (0 : WithBot ℕ) < (Polynomial.X ^ 2 : Polynomial ℝ).degree := by
    rw [Polynomial.degree_X_pow]; exact WithBot.coe_lt_coe.mpr (by omega)
  rw [Polynomial.degree_comp hdegX, degree_timeSeriesPoly hm hc hlam hn, Polynomial.degree_X_pow,
    ← Nat.cast_mul, mul_comm]

/-- Speed-scaling identity for `timeSeriesPoly m c lam n` via `.comp (C (c ^ 2) * X)`. -/
theorem timeSeriesPoly_eq_comp (m : ℕ) (c lam : ℝ) (n : ℕ) : timeSeriesPoly m c lam n =
    (timeSeriesPoly m 1 lam n).comp (Polynomial.C (c ^ 2) * Polynomial.X) := by
  refine Polynomial.funext fun u ↦ ?_
  rw [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    timeSeriesPoly_def, timeSeriesPoly_def, eval_quotientRecurrencePoly,
    eval_quotientRecurrencePoly]
  congr 1; ext j; split_ifs; · rfl
  rw [timeBaseWeight_def, timeBaseWeight_def, mul_pow, ← pow_mul]; ring
/-- Exact speed-scaling formula for every polynomial coefficient of `timeSeriesPoly m c lam n`. -/
theorem coeff_timeSeriesPoly_eq_pow_mul (m : ℕ) (c lam : ℝ) (n r : ℕ) :
    (timeSeriesPoly m c lam n).coeff r = c ^ (2 * r) * (timeSeriesPoly m 1 lam n).coeff r := by
  rw [timeSeriesPoly_eq_comp, Polynomial.comp_C_mul_X_coeff, ← pow_mul, mul_comm]
/-- Uniform coefficient majorant bound
`|(timeSeriesPoly m c lam n).coeff r| ≤ |c| ^ (2 * r) * (1 + lam) ^ (n - 1)` (`1 ≤ m`, `0 ≤ lam`,
`1 ≤ n`). -/
theorem abs_coeff_timeSeriesPoly_le {m : ℕ} (hm : 1 ≤ m) (c : ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    {n : ℕ} (hn : 1 ≤ n) (r : ℕ) :
    |(timeSeriesPoly m c lam n).coeff r| ≤ |c| ^ (2 * r) * (1 + lam) ^ (n - 1) := by
  have h1 : |(timeSeriesPoly m 1 lam n).coeff r| ≤ (1 + lam) ^ (n - 1) := by
    have h := abs_coeff_quotientRecurrencePoly_le zero_le_one hlam zero_le_one
      (c := timeBaseWeight m 1) (fun k ↦ by
        obtain ⟨hpos, hle1⟩ := ascPochhammer_half_div_pos_and_le_one hm k
        rw [timeBaseWeight_def, one_pow, mul_one, one_pow, mul_one, abs_mul, abs_pow, abs_neg,
          abs_one, one_pow, one_mul, abs_of_pos hpos]; exact hle1) hn r
    simpa [timeSeriesPoly_def] using h
  rw [coeff_timeSeriesPoly_eq_pow_mul, abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_left h1 (pow_nonneg (abs_nonneg c) _)

end Remarks
end Papers.arxiv_2311_08102
end
