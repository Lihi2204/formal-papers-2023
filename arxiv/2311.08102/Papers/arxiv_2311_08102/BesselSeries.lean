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

public import PaperLib.Data.Nat.DoubleFactorial
public import Papers.arxiv_2311_08102.BesselLaplace
public import Papers.arxiv_2311_08102.MarkovFlightProcess
public import Papers.arxiv_2311_08102.RecurrencePolynomials

import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# Bessel Function Series Representation of the Characteristic Function

Bessel-function series representation of the characteristic function of the symmetric
multidimensional Markov random flight for `m ≥ 3`, double-factorial hypergeometric coefficient
reductions, quotient series expansion and complex right-half-plane uniform convergence, explicit
five-term expansion with factorial remainder bound, and Toeplitz–Hessenberg determinantal formulas
for A. D. Kolesnik (`arXiv:2311.08102v1`).

## Main declarations

* `besselBaseCoeff`, `besselBaseCoeff_eq_hypergeomOddCoeff`, `besselDenomCoeff`,
  `besselDenomCoeff_eq_hypergeomShiftedCoeff`, `besselSeriesCoeff`,
  `besselSeriesCoeff_two` through `besselSeriesCoeff_five`, `abs_besselSeriesCoeff_le`.
* `hasSum_besselSeriesCoeff_mul_pow_eq_div_tsum`, `hasSum_besselSeriesCoeff_div_sqrt_pow`,
  `hasSum_besselSeriesCoeff_div_rpow`, `tendstoUniformlyOn_besselSeriesCoeff_div_cpow`.
* `hasSum_markovFlightCharFun_bessel`, `markovFlightCharFun_eq_tsum_bessel`, `besselSeriesTail`,
  `markovFlightCharFun_eq_five_term_bessel_add_tail`, `abs_besselSeriesTail_le`.
* `besselSeriesCoeff_eq_neg_one_pow_mul_det` and
  `det_quotientHessenbergMatrix_besselBaseCoeff_two` through
  `det_quotientHessenbergMatrix_besselBaseCoeff_five`.

## Source correspondence

* `main.tex` (`arXiv:2311.08102v1`), Section 3, lines 313–598:
  * Coefficients & quotient series (`\label{eq012}`, `\label{eq015}`, `\label{eq6}`–`\label{eq16}`):
    `besselBaseCoeff`, `besselBaseCoeff_eq_hypergeomOddCoeff`, `besselDenomCoeff`,
    `besselDenomCoeff_two_mul`, `besselDenomCoeff_two_mul_sub_one`,
    `besselDenomCoeff_eq_hypergeomShiftedCoeff`, `besselSeriesCoeff`, `besselSeriesCoeff_of_two_le`,
    `besselSeriesCoeff_eq_sub_sum_besselDenomCoeff`,
    `besselSeriesCoeff_two`–`besselSeriesCoeff_five`,
    `hasSum_besselSeriesCoeff_div_sqrt_pow`, `hasSum_besselSeriesCoeff_div_rpow`,
    `tendstoUniformlyOn_besselSeriesCoeff_div_cpow`.
  * Theorem 1 (`\label{eq5}`): `hasSum_markovFlightCharFun_bessel`,
    `markovFlightCharFun_eq_tsum_bessel`, `hasSum_markovFlightCharFun_besselLaplaceMode`,
    `markovFlightCharFun_eq_tsum_besselLaplaceMode`.
  * Remark 1 (`\label{eq17}`, `\label{eq18}`): `besselSeriesTail`,
    `markovFlightCharFun_eq_five_term_bessel_add_tail`, `abs_besselSeriesTail_le`.
  * Remark 2 (`\label{eq19}`, lines 514–597): `besselSeriesCoeff_eq_neg_one_pow_mul_det`,
    entrywise `quotientHessenbergMatrix` lemmas, and `n = 2..5` determinant evaluations.
-/

public section
noncomputable section
namespace Papers.arxiv_2311_08102

open Filter Finset MeasureTheory Set
open scoped Nat Topology Real Matrix

/-! ### 1. Double-factorial hypergeometric and quotient recurrence coefficients -/
section Coefficients

/-- Double-factorial odd-power hypergeometric base coefficients `ξ_n(α)`: `0` at even `n = 2 * r`,
and `(2r - 1)!! / (2r)!! * ((m - 2) / (2r + m - 2)) * (c * ‖α‖) ^ (2r)` at odd `n = 2 * r + 1`. -/
def besselBaseCoeff (m : ℕ) (c : ℝ) (α : EuclideanSpace ℝ (Fin m)) (n : ℕ) : ℝ :=
  if n % 2 = 0 then 0
  else (Int.doubleFactorial (2 * ((n / 2 : ℕ) : ℤ) - 1) : ℝ) / (((2 * (n / 2))‼ : ℕ) : ℝ) *
    (((m : ℝ) - 2) / (2 * ((n / 2 : ℕ) : ℝ) + (m : ℝ) - 2)) * (c * ‖α‖) ^ (2 * (n / 2))
/-- Definitional equation for `besselBaseCoeff`. -/
theorem besselBaseCoeff_def (m : ℕ) (c : ℝ) (α : EuclideanSpace ℝ (Fin m)) (n : ℕ) :
    besselBaseCoeff m c α n = if n % 2 = 0 then 0
      else (Int.doubleFactorial (2 * ((n / 2 : ℕ) : ℤ) - 1) : ℝ) / (((2 * (n / 2))‼ : ℕ) : ℝ) *
        (((m : ℝ) - 2) / (2 * ((n / 2 : ℕ) : ℝ) + (m : ℝ) - 2)) * (c * ‖α‖) ^ (2 * (n / 2)) := by
  rfl
@[simp, grind =] theorem besselBaseCoeff_zero (m : ℕ) (c : ℝ) (α : EuclideanSpace ℝ (Fin m)) :
    besselBaseCoeff m c α 0 = 0 := by simp [besselBaseCoeff_def]
@[simp, grind =] theorem besselBaseCoeff_two_mul (m : ℕ) (c : ℝ) (α : EuclideanSpace ℝ (Fin m))
    (r : ℕ) : besselBaseCoeff m c α (2 * r) = 0 := by simp [besselBaseCoeff_def]
/-- Odd-index evaluation of `besselBaseCoeff` at `n = 2 * r + 1`. -/
theorem besselBaseCoeff_two_mul_add_one (m : ℕ) (c : ℝ) (α : EuclideanSpace ℝ (Fin m)) (r : ℕ) :
    besselBaseCoeff m c α (2 * r + 1) =
      (Int.doubleFactorial (2 * (r : ℤ) - 1) : ℝ) / (((2 * r)‼ : ℕ) : ℝ) *
        (((m : ℝ) - 2) / (2 * (r : ℝ) + (m : ℝ) - 2)) * (c * ‖α‖) ^ (2 * r) := by
  rw [besselBaseCoeff_def]; simp [show (2 * r + 1) / 2 = r by omega]
/-- Base value `besselBaseCoeff m c α 1 = 1` for `3 ≤ m`. -/
theorem besselBaseCoeff_one {m : ℕ} (hm : 3 ≤ m) (c : ℝ) (α : EuclideanSpace ℝ (Fin m)) :
    besselBaseCoeff m c α 1 = 1 := by
  have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  simpa [show (m : ℝ) - 2 ≠ 0 by linarith] using besselBaseCoeff_two_mul_add_one m c α 0
/-- Explicit evaluation `besselBaseCoeff m c α 3 = ((m - 2) / (2 * m)) * (c * ‖α‖) ^ 2`. -/
theorem besselBaseCoeff_three (m : ℕ) (c : ℝ) (α : EuclideanSpace ℝ (Fin m)) :
    besselBaseCoeff m c α 3 = ((m : ℝ) - 2) / (2 * (m : ℝ)) * (c * ‖α‖) ^ 2 := by
  have hd1 : Int.doubleFactorial (2 * ((1 : ℕ) : ℤ) - 1) = 1 := rfl
  have hd2 : (2 * 1)‼ = 2 := rfl
  rw [show (3 : ℕ) = 2 * 1 + 1 by rfl, besselBaseCoeff_two_mul_add_one, hd1, hd2]; push_cast; ring
/-- Explicit evaluation `besselBaseCoeff m c α 5 = 3 / 8 * ((m - 2) / (m + 2)) * (c * ‖α‖) ^ 4`. -/
theorem besselBaseCoeff_five (m : ℕ) (c : ℝ) (α : EuclideanSpace ℝ (Fin m)) :
    besselBaseCoeff m c α 5 = 3 / 8 * (((m : ℝ) - 2) / ((m : ℝ) + 2)) * (c * ‖α‖) ^ 4 := by
  have hd3 : Int.doubleFactorial (2 * ((2 : ℕ) : ℤ) - 1) = 3 := rfl
  have hd4 : (2 * 2)‼ = 8 := rfl
  rw [show (5 : ℕ) = 2 * 2 + 1 by rfl, besselBaseCoeff_two_mul_add_one, hd3, hd4]; push_cast; ring

private lemma ascPochhammer_one_half_div_factorial (r : ℕ) :
    (ascPochhammer ℝ r).eval (1 / 2) / (r.factorial : ℝ) =
      (Int.doubleFactorial (2 * (r : ℤ) - 1) : ℝ) / (((2 * r)‼ : ℕ) : ℝ) := by
  have hp : ∀ k : ℕ, (ascPochhammer ℝ k).eval (1 / 2) * (2 : ℝ) ^ k =
      (Int.doubleFactorial (2 * (k : ℤ) - 1) : ℝ) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show 2 * ((k + 1 : ℕ) : ℤ) - 1 = (2 * (k : ℤ) - 1) + 2 by push_cast; ring,
        Int.cast_doubleFactorial_add_two (by omega), ascPochhammer_succ_eval, pow_succ]
      push_cast; linear_combination (2 * (k : ℝ) + 1) * ih
  rw [Nat.doubleFactorial_two_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← hp r]
  field_simp [(Nat.cast_ne_zero.mpr r.factorial_ne_zero : (r.factorial : ℝ) ≠ 0)]
private lemma ascPochhammer_div_add_one {a : ℝ} (ha : 0 < a) (r : ℕ) :
    (ascPochhammer ℝ r).eval a / (ascPochhammer ℝ r).eval (a + 1) = a / (a + r) := by
  induction r with
  | zero => simp [ha.ne']
  | succ r ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, mul_div_mul_comm, ih,
      div_mul_div_cancel₀ (by positivity : 0 < a + (r : ℝ)).ne', Nat.cast_succ,
      show a + 1 + (r : ℝ) = a + ((r : ℝ) + 1) by ring]
/-- Equivalence between `besselBaseCoeff m c α n` and `hypergeomOddCoeff` for `3 ≤ m`. -/
theorem besselBaseCoeff_eq_hypergeomOddCoeff {m : ℕ} (hm : 3 ≤ m) (c : ℝ)
    (α : EuclideanSpace ℝ (Fin m)) (n : ℕ) : besselBaseCoeff m c α n =
      hypergeomOddCoeff (1 / 2) (((m : ℝ) - 2) / 2) ((m : ℝ) / 2) ((c * ‖α‖) ^ 2) n := by
  rcases Nat.even_or_odd n with ⟨r, hr⟩ | ⟨r, hr⟩
  · rw [show r + r = 2 * r by omega] at hr; subst hr; simp
  · subst hr; have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hden : 2 * (r : ℝ) + (m : ℝ) - 2 ≠ 0 := by linarith [r.cast_nonneg (α := ℝ)]
    have hden2 : ((m : ℝ) - 2) / 2 + (r : ℝ) ≠ 0 := by linarith [r.cast_nonneg (α := ℝ)]
    have hpoch := ascPochhammer_div_add_one (a := ((m : ℝ) - 2) / 2) (by linarith) r
    have hrat : (((m : ℝ) - 2) / 2) / (((m : ℝ) - 2) / 2 + (r : ℝ)) =
        ((m : ℝ) - 2) / (2 * (r : ℝ) + (m : ℝ) - 2) := by rw [div_eq_div_iff hden2 hden]; ring
    rw [show ((m : ℝ) - 2) / 2 + 1 = (m : ℝ) / 2 by ring, hrat] at hpoch
    rw [besselBaseCoeff_two_mul_add_one, hypergeomOddCoeff_two_mul_add_one,
      ordinaryHypergeometricCoefficient, ← ascPochhammer_one_half_div_factorial r, ← hpoch,
      ← pow_mul]; ring

private lemma intDoubleFactorial_le_doubleFactorial_two_mul (r : ℕ) :
    Int.doubleFactorial (2 * (r : ℤ) - 1) ≤ (2 * r)‼ := by
  induction r with
  | zero => decide
  | succ r ih =>
    rw [show 2 * ((r + 1 : ℕ) : ℤ) - 1 = (2 * (r : ℤ) - 1) + 2 by push_cast; ring,
      Int.doubleFactorial_add_two (by omega), show (2 * (r : ℤ) - 1 + 2).toNat = 2 * r + 1 by omega,
      show 2 * (r + 1) = 2 * r + 2 by omega, Nat.doubleFactorial_add_two]
    exact Nat.mul_le_mul (by omega) ih
/-- Nonnegativity `0 ≤ besselBaseCoeff m c α n` for all `2 ≤ m` and `n : ℕ`. -/
theorem besselBaseCoeff_nonneg {m : ℕ} (hm : 2 ≤ m) (c : ℝ) (α : EuclideanSpace ℝ (Fin m))
    (n : ℕ) : 0 ≤ besselBaseCoeff m c α n := by
  rcases Nat.even_or_odd n with ⟨r, hr⟩ | ⟨r, hr⟩
  · rw [show r + r = 2 * r by omega] at hr; subst hr; simp
  · subst hr; have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hrat : 0 ≤ ((m : ℝ) - 2) / (2 * (r : ℝ) + (m : ℝ) - 2) :=
      div_nonneg (by linarith) (by linarith [r.cast_nonneg (α := ℝ)])
    rw [besselBaseCoeff_two_mul_add_one, pow_mul]; positivity
/-- Exponential upper bound `|besselBaseCoeff m c α k| ≤ |c * ‖α‖| ^ (k - 1)` (`3 ≤ m`, `1 ≤ k`). -/
theorem abs_besselBaseCoeff_le {m : ℕ} (hm : 3 ≤ m) (c : ℝ) (α : EuclideanSpace ℝ (Fin m))
    {k : ℕ} (hk : 1 ≤ k) : |besselBaseCoeff m c α k| ≤ |c * ‖α‖| ^ (k - 1) := by
  rcases Nat.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
  · rw [show r + r = 2 * r by omega] at hr; subst hr
    simp only [besselBaseCoeff_two_mul, abs_zero]; positivity
  · subst hr; have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hdf : (Int.doubleFactorial (2 * (r : ℤ) - 1) : ℝ) / (((2 * r)‼ : ℕ) : ℝ) ≤ 1 :=
      (div_le_one (Nat.cast_pos.mpr (Nat.doubleFactorial_pos (2 * r)))).mpr
        (by exact_mod_cast intDoubleFactorial_le_doubleFactorial_two_mul r)
    have hden_pos : 0 < 2 * (r : ℝ) + (m : ℝ) - 2 := by linarith [r.cast_nonneg (α := ℝ)]
    have hrat_nn : 0 ≤ ((m : ℝ) - 2) / (2 * (r : ℝ) + (m : ℝ) - 2) :=
      div_nonneg (by linarith) hden_pos.le
    have hrat_le : ((m : ℝ) - 2) / (2 * (r : ℝ) + (m : ℝ) - 2) ≤ 1 :=
      (div_le_one hden_pos).mpr (by linarith [r.cast_nonneg (α := ℝ)])
    rw [Nat.add_sub_cancel, abs_of_nonneg (besselBaseCoeff_nonneg (by omega) c α _),
      besselBaseCoeff_two_mul_add_one, show (c * ‖α‖) ^ (2 * r) = |c * ‖α‖| ^ (2 * r) by
        rw [pow_mul, pow_mul, sq_abs]]
    exact mul_le_of_le_one_left (by positivity)
      ((mul_le_mul hdf hrat_le hrat_nn zero_le_one).trans_eq (one_mul 1))

/-- Double-factorial denominator coefficients `η_n(α)`: `1` at `n = 0`, `-lam * ξ_n` (`1 ≤ n`). -/
def besselDenomCoeff (m : ℕ) (c lam : ℝ) (α : EuclideanSpace ℝ (Fin m)) (n : ℕ) : ℝ :=
  if n = 0 then 1 else -lam * besselBaseCoeff m c α n
/-- Definitional equation for `besselDenomCoeff`. -/
theorem besselDenomCoeff_def (m : ℕ) (c lam : ℝ) (α : EuclideanSpace ℝ (Fin m)) (n : ℕ) :
    besselDenomCoeff m c lam α n = if n = 0 then 1 else -lam * besselBaseCoeff m c α n := by rfl
@[simp, grind =] theorem besselDenomCoeff_zero (m : ℕ) (c lam : ℝ) (α : EuclideanSpace ℝ (Fin m)) :
    besselDenomCoeff m c lam α 0 = 1 := by simp [besselDenomCoeff_def]
/-- Relation `η_n = -lam * ξ_n` for all `1 ≤ n`. -/
theorem besselDenomCoeff_of_one_le (m : ℕ) (c lam : ℝ) (α : EuclideanSpace ℝ (Fin m)) {n : ℕ}
    (hn : 1 ≤ n) : besselDenomCoeff m c lam α n = -lam * besselBaseCoeff m c α n := by
  simp [besselDenomCoeff_def, show n ≠ 0 by omega]
/-- Even-index vanishing `besselDenomCoeff m c lam α (2 * r) = 0` for `1 ≤ r`. -/
theorem besselDenomCoeff_two_mul (m : ℕ) (c lam : ℝ) (α : EuclideanSpace ℝ (Fin m)) {r : ℕ}
    (hr : 1 ≤ r) : besselDenomCoeff m c lam α (2 * r) = 0 := by
  rw [besselDenomCoeff_of_one_le m c lam α (by omega), besselBaseCoeff_two_mul, mul_zero]
/-- Odd-index double-factorial formula for `besselDenomCoeff` at `n = 2 * r - 1` (`1 ≤ r`). -/
theorem besselDenomCoeff_two_mul_sub_one (m : ℕ) (c lam : ℝ) (α : EuclideanSpace ℝ (Fin m))
    {r : ℕ} (hr : 1 ≤ r) : besselDenomCoeff m c lam α (2 * r - 1) =
      -lam * ((Int.doubleFactorial (2 * (r : ℤ) - 3) : ℝ) / (((2 * r - 2)‼ : ℕ) : ℝ) *
        (((m : ℝ) - 2) / (2 * (r : ℝ) + (m : ℝ) - 4)) * (c * ‖α‖) ^ (2 * r - 2)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, show 2 * (k + 1) - 2 = 2 * k by omega,
    besselDenomCoeff_of_one_le m c lam α (by omega), besselBaseCoeff_two_mul_add_one,
    show (2 * ((k + 1 : ℕ) : ℤ) - 3 : ℤ) = 2 * (k : ℤ) - 1 by push_cast; ring,
    show 2 * ((k + 1 : ℕ) : ℝ) + (m : ℝ) - 4 = 2 * (k : ℝ) + (m : ℝ) - 2 by push_cast; ring]
/-- Equivalence between `besselDenomCoeff m c lam α n` and `hypergeomShiftedCoeff` for `3 ≤ m`. -/
theorem besselDenomCoeff_eq_hypergeomShiftedCoeff {m : ℕ} (hm : 3 ≤ m) (c lam : ℝ)
    (α : EuclideanSpace ℝ (Fin m)) (n : ℕ) : besselDenomCoeff m c lam α n =
      hypergeomShiftedCoeff lam (1 / 2) (((m : ℝ) - 2) / 2) ((m : ℝ) / 2) ((c * ‖α‖) ^ 2) n := by
  rw [besselDenomCoeff_def, hypergeomShiftedCoeff_def, besselBaseCoeff_eq_hypergeomOddCoeff hm]

/-- Quotient recurrence coefficients `ζ_n(α)` for the Bessel-function series expansion. -/
def besselSeriesCoeff (m : ℕ) (c lam : ℝ) (α : EuclideanSpace ℝ (Fin m)) (n : ℕ) : ℝ :=
  quotientRecurrence lam (besselBaseCoeff m c α) n
/-- Definitional equation for `besselSeriesCoeff`. -/
theorem besselSeriesCoeff_def (m : ℕ) (c lam : ℝ) (α : EuclideanSpace ℝ (Fin m)) (n : ℕ) :
    besselSeriesCoeff m c lam α n = quotientRecurrence lam (besselBaseCoeff m c α) n := by rfl
@[simp, grind =] theorem besselSeriesCoeff_zero (m : ℕ) (c lam : ℝ) (α : EuclideanSpace ℝ (Fin m)) :
    besselSeriesCoeff m c lam α 0 = 0 := by simp [besselSeriesCoeff_def]
@[simp, grind =] theorem besselSeriesCoeff_one (m : ℕ) (c lam : ℝ) (α : EuclideanSpace ℝ (Fin m)) :
    besselSeriesCoeff m c lam α 1 = 1 := by simp [besselSeriesCoeff_def]
/-- Positive-convolution recurrence `ζ_n = ξ_n + lam * ∑_{k=1}^{n-1} ζ_{n-k} ξ_k` for `2 ≤ n`. -/
theorem besselSeriesCoeff_of_two_le (m : ℕ) (c lam : ℝ) (α : EuclideanSpace ℝ (Fin m)) {n : ℕ}
    (hn : 2 ≤ n) : besselSeriesCoeff m c lam α n = besselBaseCoeff m c α n +
      lam * ∑ k ∈ Finset.Ico 1 n, besselSeriesCoeff m c lam α (n - k) * besselBaseCoeff m c α k :=
  quotientRecurrence_of_two_le lam (besselBaseCoeff m c α) hn
/-- Denominator-form recurrence `ζ_n = ξ_n - ∑_{k=1}^{n-1} ζ_{n-k} η_k` for `2 ≤ n`. -/
theorem besselSeriesCoeff_eq_sub_sum_besselDenomCoeff (m : ℕ) (c lam : ℝ)
    (α : EuclideanSpace ℝ (Fin m)) {n : ℕ} (hn : 2 ≤ n) :
    besselSeriesCoeff m c lam α n = besselBaseCoeff m c α n -
      ∑ k ∈ Finset.Ico 1 n, besselSeriesCoeff m c lam α (n - k) * besselDenomCoeff m c lam α k := by
  rw [besselSeriesCoeff_of_two_le m c lam α hn, sub_eq_add_neg, Finset.mul_sum,
    ← Finset.sum_neg_distrib]
  congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [besselDenomCoeff_of_one_le m c lam α (Finset.mem_Ico.mp hk).1]; ring
/-- Explicit closed form `besselSeriesCoeff m c lam α 2 = lam` for `3 ≤ m`. -/
theorem besselSeriesCoeff_two {m : ℕ} (hm : 3 ≤ m) (c lam : ℝ) (α : EuclideanSpace ℝ (Fin m)) :
    besselSeriesCoeff m c lam α 2 = lam :=
  quotientRecurrence_two lam (besselBaseCoeff_one hm c α) (besselBaseCoeff_two_mul m c α)
/-- Explicit closed form `besselSeriesCoeff m c lam α 3` for `3 ≤ m`. -/
theorem besselSeriesCoeff_three {m : ℕ} (hm : 3 ≤ m) (c lam : ℝ) (α : EuclideanSpace ℝ (Fin m)) :
    besselSeriesCoeff m c lam α 3 = lam ^ 2 + ((m : ℝ) - 2) / (2 * (m : ℝ)) * (c * ‖α‖) ^ 2 := by
  rw [besselSeriesCoeff_def,
    quotientRecurrence_three lam (besselBaseCoeff_one hm c α) (besselBaseCoeff_two_mul m c α),
    besselBaseCoeff_three]
/-- Explicit closed form `besselSeriesCoeff m c lam α 4` for `3 ≤ m`. -/
theorem besselSeriesCoeff_four {m : ℕ} (hm : 3 ≤ m) (c lam : ℝ) (α : EuclideanSpace ℝ (Fin m)) :
    besselSeriesCoeff m c lam α 4 =
      lam ^ 3 + lam * (((m : ℝ) - 2) / (m : ℝ)) * (c * ‖α‖) ^ 2 := by
  rw [besselSeriesCoeff_def,
    quotientRecurrence_four lam (besselBaseCoeff_one hm c α) (besselBaseCoeff_two_mul m c α),
    besselBaseCoeff_three]; ring
/-- Explicit closed form `besselSeriesCoeff m c lam α 5` for `3 ≤ m`. -/
theorem besselSeriesCoeff_five {m : ℕ} (hm : 3 ≤ m) (c lam : ℝ) (α : EuclideanSpace ℝ (Fin m)) :
    besselSeriesCoeff m c lam α 5 =
      lam ^ 4 + 3 / 2 * lam ^ 2 * (((m : ℝ) - 2) / (m : ℝ)) * (c * ‖α‖) ^ 2 +
        3 / 8 * (((m : ℝ) - 2) / ((m : ℝ) + 2)) * (c * ‖α‖) ^ 4 := by
  rw [besselSeriesCoeff_def,
    quotientRecurrence_five lam (besselBaseCoeff_one hm c α) (besselBaseCoeff_two_mul m c α),
    besselBaseCoeff_three, besselBaseCoeff_five]; ring
/-- Exponential bound `|besselSeriesCoeff m c lam α n| ≤ (|c * ‖α‖| + lam) ^ (n - 1)` (`1 ≤ n`). -/
theorem abs_besselSeriesCoeff_le {m : ℕ} (hm : 3 ≤ m) (c : ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (α : EuclideanSpace ℝ (Fin m)) {n : ℕ} (hn : 1 ≤ n) :
    |besselSeriesCoeff m c lam α n| ≤ (|c * ‖α‖| + lam) ^ (n - 1) :=
  abs_quotientRecurrence_le (abs_nonneg (c * ‖α‖)) hlam (fun _ ↦ abs_besselBaseCoeff_le hm c α) hn
end Coefficients

/-! ### 2. Quotient power-series expansion and right-half-plane uniform convergence -/
section QuotientSeries

/-- Power-series expansion `∑' n, ξ_n * z ^ n = z * ₂F₁(1/2, (m - 2)/2; m/2; (c * ‖α‖)^2 * z^2)`
(`3 ≤ m`, `|(c * ‖α‖) ^ 2 * z ^ 2| < 1`). -/
theorem hasSum_besselBaseCoeff_mul_pow {m : ℕ} (hm : 3 ≤ m) (c : ℝ) (α : EuclideanSpace ℝ (Fin m))
    {z : ℝ} (hz : |(c * ‖α‖) ^ 2 * z ^ 2| < 1) :
    HasSum (fun n : ℕ ↦ besselBaseCoeff m c α n * z ^ n)
      (z * ordinaryHypergeometric (1 / 2) (((m : ℝ) - 2) / 2) ((m : ℝ) / 2)
        ((c * ‖α‖) ^ 2 * z ^ 2)) := by
  simp_rw [besselBaseCoeff_eq_hypergeomOddCoeff hm]
  exact hasSum_hypergeomOddCoeff_mul_pow _ _ _ _ z hz
/-- Power-series expansion `∑' n, η_n * z ^ n = 1 - lam * z * ₂F₁(...)` (`3 ≤ m`,
`|(c * ‖α‖) ^ 2 * z ^ 2| < 1`). -/
theorem hasSum_besselDenomCoeff_mul_pow {m : ℕ} (hm : 3 ≤ m) (c lam : ℝ)
    (α : EuclideanSpace ℝ (Fin m)) {z : ℝ} (hz : |(c * ‖α‖) ^ 2 * z ^ 2| < 1) :
    HasSum (fun n : ℕ ↦ besselDenomCoeff m c lam α n * z ^ n)
      (1 - lam * z * ordinaryHypergeometric (1 / 2) (((m : ℝ) - 2) / 2) ((m : ℝ) / 2)
        ((c * ‖α‖) ^ 2 * z ^ 2)) := by
  simp_rw [besselDenomCoeff_eq_hypergeomShiftedCoeff hm]
  exact hasSum_hypergeomShiftedCoeff_mul_pow _ _ _ _ _ z hz

private lemma sq_mul_sq_lt_one_of_abs_lt {a lam z : ℝ} (hlam : 0 ≤ lam) (hpos : 0 < |a| + lam)
    (hz : |z| < (|a| + lam)⁻¹) : |a ^ 2 * z ^ 2| < 1 := by
  have hmul := (mul_lt_mul_of_pos_left hz hpos).trans_eq (mul_inv_cancel₀ hpos.ne')
  have haz : |a| * |z| < 1 := by nlinarith [abs_nonneg z]
  rw [abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _), ← sq_abs a, ← sq_abs z,
    ← mul_pow]
  nlinarith [mul_nonneg (abs_nonneg a) (abs_nonneg z)]
/-- Quotient power-series identity `∑' n, ζ_n * z ^ n = (∑' n, ξ_n * z ^ n) / (∑' n, η_n * z ^ n)`
(`3 ≤ m`, `0 ≤ lam`, `0 < |c * ‖α‖| + lam`, `|z| < (|c * ‖α‖| + lam)⁻¹`). -/
theorem hasSum_besselSeriesCoeff_mul_pow_eq_div_tsum {m : ℕ} (hm : 3 ≤ m) (c : ℝ) {lam z : ℝ}
    (hlam : 0 ≤ lam) (α : EuclideanSpace ℝ (Fin m)) (hpos : 0 < |c * ‖α‖| + lam)
    (hz : |z| < (|c * ‖α‖| + lam)⁻¹) :
    HasSum (fun n : ℕ ↦ besselSeriesCoeff m c lam α n * z ^ n)
      ((∑' n : ℕ, besselBaseCoeff m c α n * z ^ n) /
        (∑' n : ℕ, besselDenomCoeff m c lam α n * z ^ n)) := by
  have hdz := sq_mul_sq_lt_one_of_abs_lt hlam hpos hz
  have hbase := (hasSum_besselBaseCoeff_mul_pow hm c α hdz).tsum_eq
  have hdenom := (hasSum_besselDenomCoeff_mul_pow hm c lam α hdz).tsum_eq
  have hq := hasSum_quotientRecurrence_mul_pow (abs_nonneg (c * ‖α‖)) hlam
    (besselBaseCoeff_zero m c α) (besselBaseCoeff_one hm c α)
    (fun _ ↦ abs_besselBaseCoeff_le hm c α) hpos hz
  simp_rw [← besselSeriesCoeff_def] at hq
  rw [hbase] at hq ⊢; rw [hdenom, mul_assoc]; exact hq

/-- Shifted Laplace quotient expansion in inverse powers of `√(s^2 + (c * ‖α‖)^2)` (`3 ≤ m`,
`0 ≤ lam`, `0 < |c * ‖α‖| + lam`, `|c * ‖α‖| + lam < √(s^2 + (c * ‖α‖)^2)`). -/
theorem hasSum_besselSeriesCoeff_div_sqrt_pow {m : ℕ} (hm : 3 ≤ m) (c : ℝ) {lam s : ℝ}
    (hlam : 0 ≤ lam) (α : EuclideanSpace ℝ (Fin m)) (hpos : 0 < |c * ‖α‖| + lam)
    (hs : |c * ‖α‖| + lam < Real.sqrt (s ^ 2 + (c * ‖α‖) ^ 2)) :
    HasSum (fun n : ℕ ↦ besselSeriesCoeff m c lam α n / (Real.sqrt (s ^ 2 + (c * ‖α‖) ^ 2)) ^ n)
      (ordinaryHypergeometric (1 / 2) (((m : ℝ) - 2) / 2) ((m : ℝ) / 2)
          ((c * ‖α‖) ^ 2 / (s ^ 2 + (c * ‖α‖) ^ 2)) /
        (Real.sqrt (s ^ 2 + (c * ‖α‖) ^ 2) - lam * ordinaryHypergeometric (1 / 2)
          (((m : ℝ) - 2) / 2) ((m : ℝ) / 2) ((c * ‖α‖) ^ 2 / (s ^ 2 + (c * ‖α‖) ^ 2)))) := by
  set R : ℝ := Real.sqrt (s ^ 2 + (c * ‖α‖) ^ 2); have hR_pos : 0 < R := hpos.trans hs
  have hD_pos : 0 < s ^ 2 + (c * ‖α‖) ^ 2 := Real.sqrt_pos.mp hR_pos
  have hz_lt : |R⁻¹| < (|c * ‖α‖| + lam)⁻¹ := by
    rw [abs_of_pos (inv_pos.mpr hR_pos)]; exact inv_strictAnti₀ hpos hs
  have hz_sq : (c * ‖α‖) ^ 2 * (R⁻¹) ^ 2 = (c * ‖α‖) ^ 2 / (s ^ 2 + (c * ‖α‖) ^ 2) := by
    dsimp [R]; rw [inv_pow, Real.sq_sqrt hD_pos.le, div_eq_mul_inv]
  have hdz := sq_mul_sq_lt_one_of_abs_lt hlam hpos hz_lt
  have hq := hasSum_besselSeriesCoeff_mul_pow_eq_div_tsum hm c hlam α hpos hz_lt
  rw [(hasSum_besselBaseCoeff_mul_pow hm c α hdz).tsum_eq,
    (hasSum_besselDenomCoeff_mul_pow hm c lam α hdz).tsum_eq, hz_sq] at hq
  set F : ℝ := ordinaryHypergeometric (1 / 2) (((m : ℝ) - 2) / 2) ((m : ℝ) / 2)
    ((c * ‖α‖) ^ 2 / (s ^ 2 + (c * ‖α‖) ^ 2))
  have hRz : R * R⁻¹ = 1 := mul_inv_cancel₀ hR_pos.ne'
  rw [show (R⁻¹ * F) / (1 - lam * R⁻¹ * F) = F / (R - lam * F) by
    rw [show R - lam * F = R * (1 - lam * R⁻¹ * F) by linear_combination lam * F * hRz,
      show R⁻¹ * F = R⁻¹ * R * (F / R) by field_simp [hR_pos.ne'], mul_comm R⁻¹ R, hRz, one_mul,
      div_div, mul_comm R]] at hq
  exact hq.congr_fun fun _ ↦ by rw [inv_pow, div_eq_mul_inv]
/-- Shifted Laplace quotient expansion in fractional powers `(s^2 + (c * ‖α‖)^2) ^ (n / 2)`
(`3 ≤ m`, `0 ≤ lam`, `0 < |c * ‖α‖| + lam`, `|c * ‖α‖| + lam < √(s^2 + (c * ‖α‖)^2)`). -/
theorem hasSum_besselSeriesCoeff_div_rpow {m : ℕ} (hm : 3 ≤ m) (c : ℝ) {lam s : ℝ} (hlam : 0 ≤ lam)
    (α : EuclideanSpace ℝ (Fin m)) (hpos : 0 < |c * ‖α‖| + lam)
    (hs : |c * ‖α‖| + lam < Real.sqrt (s ^ 2 + (c * ‖α‖) ^ 2)) :
    HasSum (fun n : ℕ ↦ besselSeriesCoeff m c lam α n / (s ^ 2 + (c * ‖α‖) ^ 2) ^ ((n : ℝ) / 2))
      (ordinaryHypergeometric (1 / 2) (((m : ℝ) - 2) / 2) ((m : ℝ) / 2)
          ((c * ‖α‖) ^ 2 / (s ^ 2 + (c * ‖α‖) ^ 2)) /
        (Real.sqrt (s ^ 2 + (c * ‖α‖) ^ 2) - lam * ordinaryHypergeometric (1 / 2)
          (((m : ℝ) - 2) / 2) ((m : ℝ) / 2) ((c * ‖α‖) ^ 2 / (s ^ 2 + (c * ‖α‖) ^ 2)))) := by
  have hD : 0 ≤ s ^ 2 + (c * ‖α‖) ^ 2 := by positivity
  refine (hasSum_besselSeriesCoeff_div_sqrt_pow hm c hlam α hpos hs).congr_fun fun n ↦ ?_
  rw [← Real.rpow_natCast (Real.sqrt _), Real.sqrt_eq_rpow, ← Real.rpow_mul hD,
    show (1 / 2 : ℝ) * (n : ℝ) = (n : ℝ) / 2 by ring]
/-- Infinite-sum form of `hasSum_besselSeriesCoeff_div_sqrt_pow` for `|c * ‖α‖| + lam < s`. -/
theorem tsum_besselSeriesCoeff_div_sqrt_pow {m : ℕ} (hm : 3 ≤ m) (c : ℝ) {lam s : ℝ}
    (hlam : 0 ≤ lam) (α : EuclideanSpace ℝ (Fin m)) (hpos : 0 < |c * ‖α‖| + lam)
    (hs : |c * ‖α‖| + lam < s) :
    ∑' n : ℕ, besselSeriesCoeff m c lam α n / (Real.sqrt (s ^ 2 + (c * ‖α‖) ^ 2)) ^ n =
      ordinaryHypergeometric (1 / 2) (((m : ℝ) - 2) / 2) ((m : ℝ) / 2)
          ((c * ‖α‖) ^ 2 / (s ^ 2 + (c * ‖α‖) ^ 2)) /
        (Real.sqrt (s ^ 2 + (c * ‖α‖) ^ 2) - lam * ordinaryHypergeometric (1 / 2)
          (((m : ℝ) - 2) / 2) ((m : ℝ) / 2) ((c * ‖α‖) ^ 2 / (s ^ 2 + (c * ‖α‖) ^ 2))) :=
  (hasSum_besselSeriesCoeff_div_sqrt_pow hm c hlam α hpos
    (hs.trans_le (Real.le_sqrt_of_sq_le (by linarith [sq_nonneg (c * ‖α‖)])))).tsum_eq

private lemma sq_le_norm_sq_add_ofReal_sq {s₀ : ℝ} (hs₀ : 0 ≤ s₀) (a : ℝ) {s : ℂ}
    (hs : s₀ ≤ s.re) : s₀ ^ 2 ≤ ‖s ^ 2 + (a : ℂ) ^ 2‖ := by
  have hfac : s ^ 2 + (a : ℂ) ^ 2 = (s - (a : ℂ) * Complex.I) * (s + (a : ℂ) * Complex.I) := by
    linear_combination (a : ℂ) ^ 2 * Complex.I_sq
  have hre1 : s₀ ≤ ‖s - (a : ℂ) * Complex.I‖ := by
    have hre : (s - (a : ℂ) * Complex.I).re = s.re := by simp
    exact hs.trans ((le_abs_self s.re).trans (hre ▸ Complex.abs_re_le_norm _))
  have hre2 : s₀ ≤ ‖s + (a : ℂ) * Complex.I‖ := by
    have hre : (s + (a : ℂ) * Complex.I).re = s.re := by simp
    exact hs.trans ((le_abs_self s.re).trans (hre ▸ Complex.abs_re_le_norm _))
  rw [hfac, norm_mul, sq]; exact mul_le_mul hre1 hre2 hs₀ (norm_nonneg _)
private lemma norm_cpow_nat_div_two {z : ℂ} (hz : 0 < ‖z‖) (n : ℕ) :
    ‖z ^ ((n : ℂ) / 2)‖ = ‖z‖ ^ ((n : ℝ) / 2) := by
  rw [show ((n : ℂ) / 2) = (((n : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl,
    Complex.cpow_def_of_ne_zero (norm_pos_iff.mp hz), Complex.norm_exp, Complex.re_mul_ofReal,
    Complex.log_re, ← Real.rpow_def_of_pos hz]
/-- Uniform convergence on `{s : ℂ | s₀ ≤ s.re}` of the complex quotient series
`∑ n, ζ_n / (s^2 + (c * ‖α‖)^2)^(n / 2)` (`3 ≤ m`, `0 ≤ lam`, `|c * ‖α‖| + lam < s₀`). -/
theorem tendstoUniformlyOn_besselSeriesCoeff_div_cpow {m : ℕ} (hm : 3 ≤ m) (c : ℝ)
    {lam s₀ : ℝ} (hlam : 0 ≤ lam) (α : EuclideanSpace ℝ (Fin m)) (hs₀ : |c * ‖α‖| + lam < s₀) :
    TendstoUniformlyOn
      (fun N : ℕ ↦ fun s : ℂ ↦ ∑ n ∈ Finset.range N,
        (besselSeriesCoeff m c lam α n : ℂ) /
          (s ^ 2 + ((c * ‖α‖ : ℝ) : ℂ) ^ 2) ^ ((n : ℂ) / 2))
      (fun s : ℂ ↦ ∑' n : ℕ,
        (besselSeriesCoeff m c lam α n : ℂ) /
          (s ^ 2 + ((c * ‖α‖ : ℝ) : ℂ) ^ 2) ^ ((n : ℂ) / 2))
      atTop {s : ℂ | s₀ ≤ s.re} := by
  have hs₀_pos : 0 < s₀ := (add_nonneg (abs_nonneg _) hlam).trans_lt hs₀
  set q : ℝ := (|c * ‖α‖| + lam) / s₀
  let u : ℕ → ℝ := fun n ↦ if n = 0 then 0 else s₀⁻¹ * q ^ (n - 1)
  have hu_sum : Summable u := (summable_nat_add_iff 1).mp (((summable_geometric_of_lt_one (r := q)
    (div_nonneg (add_nonneg (abs_nonneg _) hlam) hs₀_pos.le)
    ((div_lt_one hs₀_pos).mpr hs₀)).mul_left s₀⁻¹).congr fun _ ↦ rfl)
  refine tendstoUniformlyOn_tsum_nat hu_sum fun n s hs_mem ↦ ?_
  rcases n with _ | k
  · simp [u]
  · simp only [u, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hnorm_ge := sq_le_norm_sq_add_ofReal_sq hs₀_pos.le (c * ‖α‖) hs_mem
    have hD_pos : 0 < ‖s ^ 2 + ((c * ‖α‖ : ℝ) : ℂ) ^ 2‖ := (sq_pos_of_pos hs₀_pos).trans_le hnorm_ge
    have hpow_ge :
        s₀ ^ (k + 1) ≤ ‖(s ^ 2 + ((c * ‖α‖ : ℝ) : ℂ) ^ 2) ^ (((k + 1 : ℕ) : ℂ) / 2)‖ := by
      rw [norm_cpow_nat_div_two hD_pos (k + 1), show s₀ ^ (k + 1) =
        (s₀ ^ 2) ^ (((k + 1 : ℕ) : ℝ) / 2) by rw [← Real.rpow_two, ← Real.rpow_mul hs₀_pos.le,
          show (2 : ℝ) * (((k + 1 : ℕ) : ℝ) / 2) = ((k + 1 : ℕ) : ℝ) by ring, Real.rpow_natCast]]
      exact Real.rpow_le_rpow (by positivity) hnorm_ge (by positivity)
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
    exact (div_le_div_of_nonneg_right (abs_besselSeriesCoeff_le hm c hlam α (by omega))
      (by positivity)).trans ((div_le_div_of_nonneg_left (by positivity) (by positivity)
      hpow_ge).trans_eq (by dsimp [q]; rw [div_pow, pow_succ']; field_simp [hs₀_pos.ne']))
end QuotientSeries

/-! ### 3. Bessel-function series representation of the characteristic function -/
section BesselSeriesRepresentation

private lemma abs_besselSeries_term_le {m : ℕ} (hm : 3 ≤ m) {c lam u : ℝ} (hc : 0 < c)
    (hlam : 0 ≤ lam) (hu : 0 ≤ u) {α : EuclideanSpace ℝ (Fin m)} (hα : α ≠ 0) (n : ℕ) :
    |besselSeriesCoeff m c lam α (n + 1) * besselLaplaceMode (n + 1) (c * ‖α‖) u| ≤
      ((c * ‖α‖ + lam) * u) ^ n / (n.factorial : ℝ) := by
  have ha : 0 < c * ‖α‖ := mul_pos hc (norm_pos_iff.mpr hα)
  have h1 := abs_besselSeriesCoeff_le hm c hlam α (n := n + 1) (by omega)
  have h2 := abs_besselLaplaceMode_le_of_nonneg (n := n + 1) (by omega) ha hu
  rw [abs_of_pos ha, Nat.add_sub_cancel] at h1; rw [Nat.add_sub_cancel] at h2; rw [abs_mul]
  exact (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)).trans_eq (by rw [mul_pow]; ring)
private lemma summable_abs_besselSeries_term {m : ℕ} (hm : 3 ≤ m) {c lam u : ℝ} (hc : 0 < c)
    (hlam : 0 ≤ lam) (hu : 0 ≤ u) {α : EuclideanSpace ℝ (Fin m)} (hα : α ≠ 0) :
    Summable (fun n : ℕ ↦
      |besselSeriesCoeff m c lam α (n + 1) * besselLaplaceMode (n + 1) (c * ‖α‖) u|) :=
  (Real.summable_pow_div_factorial ((c * ‖α‖ + lam) * u)).of_nonneg_of_le
    (fun _ ↦ abs_nonneg _) (abs_besselSeries_term_le hm hc hlam hu hα)
private lemma continuousOn_tsum_besselLaplaceMode {m : ℕ} (hm : 3 ≤ m) {c lam : ℝ} (hc : 0 < c)
    (hlam : 0 ≤ lam) {α : EuclideanSpace ℝ (Fin m)} (hα : α ≠ 0) :
    ContinuousOn (fun u : ℝ ↦ ∑' n : ℕ,
      besselSeriesCoeff m c lam α (n + 1) * besselLaplaceMode (n + 1) (c * ‖α‖) u) (Ici 0) := by
  have ha : 0 < c * ‖α‖ := mul_pos hc (norm_pos_iff.mpr hα)
  have hIcc : ∀ T : ℝ, 0 ≤ T → ContinuousOn (fun u : ℝ ↦ ∑' n : ℕ,
      besselSeriesCoeff m c lam α (n + 1) * besselLaplaceMode (n + 1) (c * ‖α‖) u) (Icc 0 T) :=
    fun T _ ↦ by
      have hunif := tendstoUniformlyOn_tsum_nat
        (f := fun n u ↦ besselSeriesCoeff m c lam α (n + 1) * besselLaplaceMode (n + 1) (c * ‖α‖) u)
        (Real.summable_pow_div_factorial ((c * ‖α‖ + lam) * T)) (s := Icc 0 T) fun n u hu ↦ by
          rw [Real.norm_eq_abs]; refine (abs_besselSeries_term_le hm hc hlam hu.1 hα n).trans ?_
          gcongr
          · exact mul_nonneg (by positivity) hu.1
          · exact hu.2
      refine hunif.continuousOn (Eventually.of_forall fun N ↦ ?_).frequently
      induction N with
      | zero => simpa using continuousOn_const
      | succ N ih => simp_rw [Finset.sum_range_succ]; exact ih.add (continuousOn_const.mul
          ((continuousOn_besselLaplaceMode_Ici (by omega) ha).mono Icc_subset_Ici_self))
  intro u₀ (hu₀ : 0 ≤ u₀)
  exact (hIcc (u₀ + 1) (by linarith) u₀ ⟨hu₀, by linarith⟩).mono_of_mem_nhdsWithin
    (mem_nhdsWithin.mpr ⟨Iio (u₀ + 1), isOpen_Iio, Set.mem_Iio.mpr (by linarith),
      fun _ hx ↦ ⟨hx.2, le_of_lt hx.1⟩⟩)
private lemma abs_exp_mul_tsum_besselLaplaceMode_le {m : ℕ} (hm : 3 ≤ m) {c lam u : ℝ}
    (hc : 0 < c) (hlam : 0 ≤ lam) (hu : 0 ≤ u) {α : EuclideanSpace ℝ (Fin m)} (hα : α ≠ 0) :
    |Real.exp (-lam * u) * ∑' n : ℕ,
        besselSeriesCoeff m c lam α (n + 1) * besselLaplaceMode (n + 1) (c * ‖α‖) u| ≤
      Real.exp (c * ‖α‖ * u) := by
  have hs_abs := summable_abs_besselSeries_term hm hc hlam hu hα
  have hs_norm : Summable (fun n : ℕ ↦
      ‖besselSeriesCoeff m c lam α (n + 1) * besselLaplaceMode (n + 1) (c * ‖α‖) u‖) := by
    simpa only [Real.norm_eq_abs] using hs_abs
  have hnorm := norm_tsum_le_tsum_norm hs_norm; simp_rw [Real.norm_eq_abs] at hnorm
  have htsum_le : |∑' n : ℕ,
      besselSeriesCoeff m c lam α (n + 1) * besselLaplaceMode (n + 1) (c * ‖α‖) u| ≤
      Real.exp ((c * ‖α‖ + lam) * u) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    exact hnorm.trans (hs_abs.tsum_le_tsum (abs_besselSeries_term_le hm hc hlam hu hα)
      (Real.summable_pow_div_factorial ((c * ‖α‖ + lam) * u)))
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  exact (mul_le_mul_of_nonneg_left htsum_le (Real.exp_pos _).le).trans_eq
    (by rw [← Real.exp_add]; congr 1; ring)
private lemma integral_exp_neg_mul_besselSeries_eq {m : ℕ} (hm : 3 ≤ m) {c lam s : ℝ}
    (hc : 0 < c) (hlam : 0 < lam) {α : EuclideanSpace ℝ (Fin m)} (hα : α ≠ 0)
    (hs : c * ‖α‖ < s) :
    ∫ u in Ioi (0 : ℝ), Real.exp (-(s * u)) * (Real.exp (-lam * u) * ∑' n : ℕ,
        besselSeriesCoeff m c lam α (n + 1) * besselLaplaceMode (n + 1) (c * ‖α‖) u) =
      ∫ u in Ioi (0 : ℝ), Real.exp (-(s * u)) * markovFlightCharFun m c lam α u := by
  set a : ℝ := c * ‖α‖; have ha : 0 < a := mul_pos hc (norm_pos_iff.mpr hα)
  set w : ℝ := s + lam; have haw : a + lam < w := by dsimp [w]; linarith
  have hw : 0 < w := (add_pos ha hlam).trans haw
  let F_term : ℕ → ℝ → ℝ := fun n u ↦
    besselSeriesCoeff m c lam α (n + 1) * (Real.exp (-(w * u)) * besselLaplaceMode (n + 1) a u)
  have hF_int : ∀ n : ℕ, Integrable (F_term n) (volume.restrict (Ioi (0 : ℝ))) := fun n ↦
    (integrableOn_exp_neg_mul_besselLaplaceMode (by omega) ha hw).const_mul _
  have hF_norm_le : ∀ n : ℕ, ∫ u in Ioi (0 : ℝ), ‖F_term n u‖ ≤ w⁻¹ * ((a + lam) / w) ^ n :=
    fun n ↦ by
      have hmaj := (integrableOn_exp_neg_mul_pow_div_factorial n hw).const_mul ((a + lam) ^ n)
      have hpt : ∀ u ∈ Ioi (0 : ℝ), ‖F_term n u‖ ≤
          (a + lam) ^ n * (Real.exp (-(w * u)) * (u ^ n / (n.factorial : ℝ))) := fun u hu ↦ by
        dsimp only [F_term]; rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
        have h1 := abs_besselSeriesCoeff_le hm c hlam.le α (n := n + 1) (by omega)
        have h2 := abs_besselLaplaceMode_le (n := n + 1) (by omega) ha hu
        rw [show |c * ‖α‖| = a from abs_of_pos ha, Nat.add_sub_cancel] at h1
        rw [Nat.add_sub_cancel] at h2
        exact mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le)
          (by positivity) (by positivity)
      refine (setIntegral_mono_on (hF_int n).norm hmaj measurableSet_Ioi hpt).trans_eq ?_
      rw [integral_const_mul, integral_exp_neg_mul_pow_div_factorial n hw, div_pow, pow_succ']
      field_simp [hw.ne']
  have hdom := hasSum_integral_of_summable_integral_norm hF_int
    (((summable_geometric_of_lt_one (by positivity) ((div_lt_one hw).mpr haw)).mul_left
      w⁻¹).of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hF_norm_le)
  rw [show ∫ u in Ioi (0 : ℝ), (∑' n : ℕ, F_term n u) = ∫ u in Ioi (0 : ℝ), Real.exp (-(s * u)) *
      (Real.exp (-lam * u) * ∑' n : ℕ, besselSeriesCoeff m c lam α (n + 1) *
        besselLaplaceMode (n + 1) a u) from setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by
      rw [show (fun n : ℕ ↦ F_term n u) = fun n : ℕ ↦ Real.exp (-(w * u)) *
          (besselSeriesCoeff m c lam α (n + 1) * besselLaplaceMode (n + 1) a u) from
          funext fun _ ↦ by dsimp [F_term]; ring, tsum_mul_left, ← mul_assoc, ← Real.exp_add]
      congr 2; dsimp [w]; ring] at hdom
  have hw_sqrt : |c * ‖α‖| + lam < Real.sqrt (w ^ 2 + (c * ‖α‖) ^ 2) := by
    rw [abs_of_pos ha]; exact haw.trans_le (Real.le_sqrt_of_sq_le (by linarith [sq_nonneg a]))
  have hquot1 := (hasSum_nat_add_iff' 1).mpr
    (hasSum_besselSeriesCoeff_div_rpow hm c hlam.le α (by rw [abs_of_pos ha]; positivity) hw_sqrt)
  rw [Finset.sum_range_one, besselSeriesCoeff_zero, zero_div, sub_zero] at hquot1
  have hterm_eval : ∀ n : ℕ, ∫ u in Ioi (0 : ℝ), F_term n u =
      besselSeriesCoeff m c lam α (n + 1) / (w ^ 2 + a ^ 2) ^ (((n + 1 : ℕ) : ℝ) / 2) := fun n ↦ by
    dsimp only [F_term]
    rw [integral_const_mul, integral_exp_neg_mul_besselLaplaceMode (by omega) ha (by linarith),
      neg_div, Real.rpow_neg (by positivity), ← div_eq_mul_inv]
  rw [hdom.unique (hquot1.congr_fun hterm_eval),
    integral_exp_neg_mul_markovFlightCharFun (by omega) c hlam (ha.trans hs) α]

/-- Mode-indexed Bessel series expansion of `markovFlightCharFun m c lam α t` on `t ≥ 0` (`3 ≤ m`,
`0 < c`, `0 < lam`, `α ≠ 0`). -/
theorem hasSum_markovFlightCharFun_besselLaplaceMode {m : ℕ} (hm : 3 ≤ m) {c lam t : ℝ}
    (hc : 0 < c) (hlam : 0 < lam) (ht : 0 ≤ t) {α : EuclideanSpace ℝ (Fin m)} (hα : α ≠ 0) :
    HasSum (fun n : ℕ ↦ Real.exp (-lam * t) *
        (besselSeriesCoeff m c lam α (n + 1) * besselLaplaceMode (n + 1) (c * ‖α‖) t))
      (markovFlightCharFun m c lam α t) := by
  let S : ℝ → ℝ := fun u ↦ Real.exp (-lam * u) * ∑' n : ℕ,
    besselSeriesCoeff m c lam α (n + 1) * besselLaplaceMode (n + 1) (c * ‖α‖) u
  have ha : 0 < c * ‖α‖ := mul_pos hc (norm_pos_iff.mpr hα)
  have hS_cont : ContinuousOn S (Ici 0) :=
    ((by fun_prop : Continuous fun u : ℝ ↦ Real.exp (-lam * u)).continuousOn).mul
      (continuousOn_tsum_besselLaplaceMode hm hc hlam.le hα)
  have heq : S t = markovFlightCharFun m c lam α t :=
    eqOn_Ici_of_integral_exp_neg_mul_eq (C := 1) (M := c * ‖α‖) hS_cont
      (continuousOn_markovFlightCharFun (by omega) c hlam α)
      (fun u hu ↦ by
        rw [one_mul]; exact abs_exp_mul_tsum_besselLaplaceMode_le hm hc hlam.le hu.le hα)
      (fun u hu ↦ by
        rw [one_mul]; exact (abs_markovFlightCharFun_le_one (by omega) c hlam α u).trans
          (Real.one_le_exp (mul_pos ha hu).le))
      (c * ‖α‖) (fun _ hs ↦ integral_exp_neg_mul_besselSeries_eq hm hc hlam hα hs) ht
  rw [← heq]
  exact ((summable_abs_besselSeries_term hm hc hlam.le ht hα).of_abs.hasSum).mul_left _
/-- Infinite-sum Bessel mode representation of `markovFlightCharFun m c lam α t` (`3 ≤ m`, `0 < c`,
`0 < lam`, `0 ≤ t`, `α ≠ 0`). -/
theorem markovFlightCharFun_eq_tsum_besselLaplaceMode {m : ℕ} (hm : 3 ≤ m) {c lam t : ℝ}
    (hc : 0 < c) (hlam : 0 < lam) (ht : 0 ≤ t) {α : EuclideanSpace ℝ (Fin m)} (hα : α ≠ 0) :
    markovFlightCharFun m c lam α t = Real.exp (-lam * t) * ∑' n : ℕ,
      besselSeriesCoeff m c lam α (n + 1) * besselLaplaceMode (n + 1) (c * ‖α‖) t := by
  rw [← (hasSum_markovFlightCharFun_besselLaplaceMode hm hc hlam ht hα).tsum_eq, tsum_mul_left]
/-- Bessel-function series representation of `markovFlightCharFun m c lam α t` (`3 ≤ m`, `0 < c`,
`0 < lam`, `0 < t`, `α ≠ 0`). -/
theorem hasSum_markovFlightCharFun_bessel {m : ℕ} (hm : 3 ≤ m) {c lam t : ℝ} (hc : 0 < c)
    (hlam : 0 < lam) (ht : 0 < t) {α : EuclideanSpace ℝ (Fin m)} (hα : α ≠ 0) :
    HasSum (fun n : ℕ ↦ Real.exp (-lam * t) * Real.sqrt Real.pi *
      (besselSeriesCoeff m c lam α (n + 1) / Real.Gamma (((n + 1 : ℕ) : ℝ) / 2) *
        (t / (2 * c * ‖α‖)) ^ ((((n + 1 : ℕ) : ℝ) - 1) / 2) *
        Real.besselJ ((((n + 1 : ℕ) : ℝ) - 1) / 2) (c * t * ‖α‖)))
      (markovFlightCharFun m c lam α t) := by
  refine (hasSum_markovFlightCharFun_besselLaplaceMode hm hc hlam ht.le hα).congr_fun fun n ↦ ?_
  rw [besselLaplaceMode_def, show 2 * (c * ‖α‖) = 2 * c * ‖α‖ by ring,
    show c * ‖α‖ * t = c * t * ‖α‖ by ring]; ring
/-- Infinite-sum Bessel-function series identity for `markovFlightCharFun m c lam α t` (`3 ≤ m`,
`0 < c`, `0 < lam`, `0 < t`, `α ≠ 0`). -/
theorem markovFlightCharFun_eq_tsum_bessel {m : ℕ} (hm : 3 ≤ m) {c lam t : ℝ} (hc : 0 < c)
    (hlam : 0 < lam) (ht : 0 < t) {α : EuclideanSpace ℝ (Fin m)} (hα : α ≠ 0) :
    markovFlightCharFun m c lam α t =
      Real.exp (-lam * t) * Real.sqrt Real.pi * ∑' n : ℕ,
        besselSeriesCoeff m c lam α (n + 1) / Real.Gamma (((n + 1 : ℕ) : ℝ) / 2) *
          (t / (2 * c * ‖α‖)) ^ ((((n + 1 : ℕ) : ℝ) - 1) / 2) *
          Real.besselJ ((((n + 1 : ℕ) : ℝ) - 1) / 2) (c * t * ‖α‖) := by
  rw [← (hasSum_markovFlightCharFun_bessel hm hc hlam ht hα).tsum_eq, ← tsum_mul_left]
end BesselSeriesRepresentation

/-! ### 4. Explicit five-term Bessel expansion and factorial tail bound -/
section FiveTermExpansion

/-- Tail `∑'_{k=0}^∞ ζ_{k+6}(α) * besselLaplaceMode (k + 6) (c * ‖α‖) t` after the first five
Bessel modes (`n = 1, 2, 3, 4, 5`). -/
def besselSeriesTail (m : ℕ) (c lam : ℝ) (α : EuclideanSpace ℝ (Fin m)) (t : ℝ) : ℝ :=
  ∑' k : ℕ, besselSeriesCoeff m c lam α (k + 6) * besselLaplaceMode (k + 6) (c * ‖α‖) t
/-- Definitional equation for `besselSeriesTail`. -/
theorem besselSeriesTail_def (m : ℕ) (c lam : ℝ) (α : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    besselSeriesTail m c lam α t =
      ∑' k : ℕ, besselSeriesCoeff m c lam α (k + 6) * besselLaplaceMode (k + 6) (c * ‖α‖) t := by
  rfl
/-- Explicit five-term Bessel-and-trigonometric expansion of `markovFlightCharFun m c lam α t`
plus `besselSeriesTail` (`3 ≤ m`, `0 < c`, `0 < lam`, `0 < t`, `α ≠ 0`). -/
theorem markovFlightCharFun_eq_five_term_bessel_add_tail {m : ℕ} (hm : 3 ≤ m) {c lam t : ℝ}
    (hc : 0 < c) (hlam : 0 < lam) (ht : 0 < t) {α : EuclideanSpace ℝ (Fin m)} (hα : α ≠ 0) :
    markovFlightCharFun m c lam α t = Real.exp (-lam * t) *
      (Real.besselJ 0 (c * t * ‖α‖) + lam * (Real.sin (c * t * ‖α‖) / (c * ‖α‖)) +
        (lam ^ 2 + ((m : ℝ) - 2) / (2 * (m : ℝ)) * (c * ‖α‖) ^ 2) *
          (t / (c * ‖α‖) * Real.besselJ 1 (c * t * ‖α‖)) +
        (lam ^ 3 + lam * (((m : ℝ) - 2) / (m : ℝ)) * (c * ‖α‖) ^ 2) *
          (t / (2 * (c * ‖α‖) ^ 2) *
            (Real.sin (c * t * ‖α‖) / (c * t * ‖α‖) - Real.cos (c * t * ‖α‖))) +
        (lam ^ 4 + 3 / 2 * lam ^ 2 * (((m : ℝ) - 2) / (m : ℝ)) * (c * ‖α‖) ^ 2 +
            3 / 8 * (((m : ℝ) - 2) / ((m : ℝ) + 2)) * (c * ‖α‖) ^ 4) *
          (t ^ 2 / (3 * (c * ‖α‖) ^ 2) * Real.besselJ 2 (c * t * ‖α‖)) +
        besselSeriesTail m c lam α t) := by
  have ha : 0 < c * ‖α‖ := mul_pos hc (norm_pos_iff.mpr hα)
  have hsum := (summable_abs_besselSeries_term hm hc hlam.le ht.le hα).of_abs
  rw [markovFlightCharFun_eq_tsum_besselLaplaceMode hm hc hlam ht.le hα,
    ← hsum.sum_add_tsum_nat_add 5]
  congr 1; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [besselSeriesCoeff_one, one_mul, besselLaplaceMode_one,
    besselSeriesCoeff_two hm, besselLaplaceMode_two ha ht,
    besselSeriesCoeff_three hm, besselLaplaceMode_three,
    besselSeriesCoeff_four hm, besselLaplaceMode_four ha ht,
    besselSeriesCoeff_five hm, besselLaplaceMode_five,
    show c * ‖α‖ * t = c * t * ‖α‖ by ring, besselSeriesTail_def]
/-- Explicit fifth-order factorial upper bound on `|besselSeriesTail m c lam α t|` (`3 ≤ m`,
`0 < c`, `0 ≤ lam`, `0 ≤ t`, `α ≠ 0`). -/
theorem abs_besselSeriesTail_le {m : ℕ} (hm : 3 ≤ m) {c lam t : ℝ} (hc : 0 < c) (hlam : 0 ≤ lam)
    (ht : 0 ≤ t) {α : EuclideanSpace ℝ (Fin m)} (hα : α ≠ 0) :
    |besselSeriesTail m c lam α t| ≤
      ((c * ‖α‖ + lam) * t) ^ 5 / ((5 : ℕ).factorial : ℝ) * Real.exp ((c * ‖α‖ + lam) * t) := by
  set x : ℝ := (c * ‖α‖ + lam) * t
  have hx : 0 ≤ x := mul_nonneg (add_nonneg (mul_pos hc (norm_pos_iff.mpr hα)).le hlam) ht
  have hs_abs : Summable (fun k : ℕ ↦
      |besselSeriesCoeff m c lam α (k + 6) * besselLaplaceMode (k + 6) (c * ‖α‖) t|) :=
    (summable_nat_add_iff 5).mpr (summable_abs_besselSeries_term hm hc hlam ht hα)
  have hs_norm : Summable (fun k : ℕ ↦
      ‖besselSeriesCoeff m c lam α (k + 6) * besselLaplaceMode (k + 6) (c * ‖α‖) t‖) := by
    simpa only [Real.norm_eq_abs] using hs_abs
  have hnorm := norm_tsum_le_tsum_norm hs_norm; simp_rw [Real.norm_eq_abs] at hnorm
  have hmaj := (Real.summable_pow_div_factorial x).mul_left (x ^ 5 / ((5 : ℕ).factorial : ℝ))
  have hterm : ∀ k : ℕ,
      |besselSeriesCoeff m c lam α (k + 6) * besselLaplaceMode (k + 6) (c * ‖α‖) t| ≤
        x ^ 5 / ((5 : ℕ).factorial : ℝ) * (x ^ k / (k.factorial : ℝ)) := fun k ↦ by
    refine (abs_besselSeries_term_le hm hc hlam ht hα (k + 5)).trans ?_
    have hfac : ((5 : ℕ).factorial : ℝ) * (k.factorial : ℝ) ≤ ((k + 5).factorial : ℝ) := by
      exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos (k + 5))
        (by rw [add_comm]; exact Nat.factorial_mul_factorial_dvd_factorial_add 5 k)
    rw [show x ^ 5 / ((5 : ℕ).factorial : ℝ) * (x ^ k / (k.factorial : ℝ)) =
      x ^ (k + 5) / (((5 : ℕ).factorial : ℝ) * (k.factorial : ℝ)) by
        rw [pow_add, mul_comm (x ^ k)]; ring]
    exact div_le_div_of_nonneg_left (pow_nonneg hx (k + 5)) (by positivity) hfac
  rw [besselSeriesTail_def]
  exact (hnorm.trans (hs_abs.tsum_le_tsum hterm hmaj)).trans_eq
    (by rw [tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div])
end FiveTermExpansion

/-! ### 5. Toeplitz–Hessenberg determinantal representations -/
section DeterminantRepresentation

/-- Toeplitz–Hessenberg determinantal formula for `besselSeriesCoeff` (`3 ≤ m`, `1 ≤ n`). -/
theorem besselSeriesCoeff_eq_neg_one_pow_mul_det {m : ℕ} (hm : 3 ≤ m) (c lam : ℝ)
    (α : EuclideanSpace ℝ (Fin m)) {n : ℕ} (hn : 1 ≤ n) : besselSeriesCoeff m c lam α n =
      (-1 : ℝ) ^ (n + 1) * (quotientHessenbergMatrix lam (besselBaseCoeff m c α) n).det :=
  (neg_one_pow_mul_det_quotientHessenbergMatrix lam (besselBaseCoeff_one hm c α) hn).symm
/-- First-column entry of `quotientHessenbergMatrix lam (besselBaseCoeff m c α) n`. -/
theorem quotientHessenbergMatrix_besselBaseCoeff_col_zero (m : ℕ) (c lam : ℝ)
    (α : EuclideanSpace ℝ (Fin m)) {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    quotientHessenbergMatrix lam (besselBaseCoeff m c α) n i ⟨0, hn⟩ =
      besselBaseCoeff m c α ((i : ℕ) + 1) := by simp
/-- Superdiagonal entry `(j = i + 1)` of `quotientHessenbergMatrix lam (besselBaseCoeff m c α) n`.
-/
theorem quotientHessenbergMatrix_besselBaseCoeff_superdiag (m : ℕ) (c lam : ℝ)
    (α : EuclideanSpace ℝ (Fin m)) {n : ℕ} (i j : Fin n) (hij : (j : ℕ) = (i : ℕ) + 1) :
    quotientHessenbergMatrix lam (besselBaseCoeff m c α) n i j = 1 := by
  simp [quotientHessenbergMatrix_apply, hij]
/-- Diagonal entry (`1 ≤ i`) of `quotientHessenbergMatrix lam (besselBaseCoeff m c α) n` (`3 ≤ m`).
-/
theorem quotientHessenbergMatrix_besselBaseCoeff_diag {m : ℕ} (hm : 3 ≤ m) (c lam : ℝ)
    (α : EuclideanSpace ℝ (Fin m)) {n : ℕ} (i : Fin n) (hi : 1 ≤ (i : ℕ)) :
    quotientHessenbergMatrix lam (besselBaseCoeff m c α) n i i = -lam := by
  simp [quotientHessenbergMatrix_apply, show (i : ℕ) ≠ 0 by omega, besselBaseCoeff_one hm c α]
/-- Subdiagonal entry (`1 ≤ j ≤ i`) of `quotientHessenbergMatrix lam (besselBaseCoeff m c α) n`. -/
theorem quotientHessenbergMatrix_besselBaseCoeff_subdiag (m : ℕ) (c lam : ℝ)
    (α : EuclideanSpace ℝ (Fin m)) {n : ℕ} (i j : Fin n) (hj : 1 ≤ (j : ℕ))
    (hij : (j : ℕ) ≤ (i : ℕ)) : quotientHessenbergMatrix lam (besselBaseCoeff m c α) n i j =
      -lam * besselBaseCoeff m c α ((i : ℕ) + 1 - (j : ℕ)) := by
  simp [quotientHessenbergMatrix_apply, show (j : ℕ) ≠ 0 by omega,
    show (j : ℕ) ≠ (i : ℕ) + 1 by omega, hij]
/-- Entries strictly above the superdiagonal (`i + 1 < j`) vanish. -/
theorem quotientHessenbergMatrix_besselBaseCoeff_above_superdiag (m : ℕ) (c lam : ℝ)
    (α : EuclideanSpace ℝ (Fin m)) {n : ℕ} (i j : Fin n) (hij : (i : ℕ) + 1 < (j : ℕ)) :
    quotientHessenbergMatrix lam (besselBaseCoeff m c α) n i j = 0 := by
  simp [quotientHessenbergMatrix_apply, show (j : ℕ) ≠ 0 by omega,
    show (j : ℕ) ≠ (i : ℕ) + 1 by omega, show ¬ (j : ℕ) ≤ (i : ℕ) by omega]
/-- Explicit `2 × 2` determinant evaluation (`3 ≤ m`). -/
theorem det_quotientHessenbergMatrix_besselBaseCoeff_two {m : ℕ} (hm : 3 ≤ m) (c lam : ℝ)
    (α : EuclideanSpace ℝ (Fin m)) :
    (quotientHessenbergMatrix lam (besselBaseCoeff m c α) 2).det = -lam := by
  have h := besselSeriesCoeff_eq_neg_one_pow_mul_det hm c lam α (n := 2) (by omega)
  rw [besselSeriesCoeff_two hm] at h; norm_num at h; linarith
/-- Explicit `3 × 3` determinant evaluation (`3 ≤ m`). -/
theorem det_quotientHessenbergMatrix_besselBaseCoeff_three {m : ℕ} (hm : 3 ≤ m) (c lam : ℝ)
    (α : EuclideanSpace ℝ (Fin m)) : (quotientHessenbergMatrix lam (besselBaseCoeff m c α) 3).det =
      lam ^ 2 + ((m : ℝ) - 2) / (2 * (m : ℝ)) * (c * ‖α‖) ^ 2 := by
  have h := besselSeriesCoeff_eq_neg_one_pow_mul_det hm c lam α (n := 3) (by omega)
  rw [besselSeriesCoeff_three hm] at h; norm_num at h; linarith
/-- Explicit `4 × 4` determinant evaluation (`3 ≤ m`). -/
theorem det_quotientHessenbergMatrix_besselBaseCoeff_four {m : ℕ} (hm : 3 ≤ m) (c lam : ℝ)
    (α : EuclideanSpace ℝ (Fin m)) : (quotientHessenbergMatrix lam (besselBaseCoeff m c α) 4).det =
      -(lam ^ 3 + lam * (((m : ℝ) - 2) / (m : ℝ)) * (c * ‖α‖) ^ 2) := by
  have h := besselSeriesCoeff_eq_neg_one_pow_mul_det hm c lam α (n := 4) (by omega)
  rw [besselSeriesCoeff_four hm] at h; norm_num at h; linarith
/-- Explicit `5 × 5` determinant evaluation (`3 ≤ m`). -/
theorem det_quotientHessenbergMatrix_besselBaseCoeff_five {m : ℕ} (hm : 3 ≤ m) (c lam : ℝ)
    (α : EuclideanSpace ℝ (Fin m)) : (quotientHessenbergMatrix lam (besselBaseCoeff m c α) 5).det =
      lam ^ 4 + 3 / 2 * lam ^ 2 * (((m : ℝ) - 2) / (m : ℝ)) * (c * ‖α‖) ^ 2 +
        3 / 8 * (((m : ℝ) - 2) / ((m : ℝ) + 2)) * (c * ‖α‖) ^ 4 := by
  have h := besselSeriesCoeff_eq_neg_one_pow_mul_det hm c lam α (n := 5) (by omega)
  rw [besselSeriesCoeff_five hm] at h; norm_num at h; linarith
end DeterminantRepresentation

/-! ### 6. Three-dimensional intended-domain verification -/
section IntendedDomainCheck

/-- Joint intended-domain specialization in three dimensions (`m = 3`, `c = 1`, `lam = 1`, `t = 1`,
`α = e_0 ≠ 0`): `besselSeriesCoeff 3 1 1 e_0 3 = 7 / 6` and the Bessel series converges to
`markovFlightCharFun 3 1 1 e_0 1`. -/
theorem besselSeries_three_dim_unit_specialization :
    let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    e₀ ≠ 0 ∧ besselSeriesCoeff 3 1 1 e₀ 3 = 7 / 6 ∧
      HasSum (fun n : ℕ ↦ Real.exp (-1) * Real.sqrt Real.pi *
        (besselSeriesCoeff 3 1 1 e₀ (n + 1) / Real.Gamma (((n + 1 : ℕ) : ℝ) / 2) *
          (1 / 2 : ℝ) ^ ((((n + 1 : ℕ) : ℝ) - 1) / 2) *
          Real.besselJ ((((n + 1 : ℕ) : ℝ) - 1) / 2) 1))
        (markovFlightCharFun 3 1 1 e₀ 1) := by
  intro e₀; have hnorm : ‖e₀‖ = 1 := by simp [e₀]
  have hne : e₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm]; exact one_ne_zero)
  refine ⟨hne, by rw [besselSeriesCoeff_three (le_refl 3) 1 1 e₀, hnorm]; norm_num, ?_⟩
  simpa [hnorm] using
    hasSum_markovFlightCharFun_bessel (le_refl 3) zero_lt_one zero_lt_one zero_lt_one hne
end IntendedDomainCheck

end Papers.arxiv_2311_08102
end
