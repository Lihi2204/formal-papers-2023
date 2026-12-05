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

public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss

/-!
# Hypergeometric Odd-Power Expansions and Quotient Convolution Recurrences

This module develops the odd-power Gauss hypergeometric series decompositions, quotient
convolution recurrences, even/odd index splittings, exponential growth bounds, and analytic
power-series quotient theorem for A. D. Kolesnik, *Series representations for the characteristic
function of the multidimensional Markov random flight* (`arXiv:2311.08102v1`).

## Main declarations

* **Odd-power hypergeometric expansions**:
  * `Papers.arxiv_2311_08102.hypergeomOddCoeff`,
    `Papers.arxiv_2311_08102.hypergeomShiftedCoeff`, their explicit values at
    `n = 0, 1, 2, 3, 4, 5`, and `Papers.arxiv_2311_08102.hypergeomShiftedCoeff_of_one_le`.
  * `Papers.arxiv_2311_08102.hasSum_hypergeomOddCoeff_mul_pow`,
    `Papers.arxiv_2311_08102.hasSum_hypergeomShiftedCoeff_mul_pow`,
    `Papers.arxiv_2311_08102.tsum_hypergeomOddCoeff_mul_pow`,
    `Papers.arxiv_2311_08102.tsum_hypergeomShiftedCoeff_mul_pow`.
* **Quotient convolution recurrence and even/odd split**:
  * `Papers.arxiv_2311_08102.quotientRecurrence`,
    `Papers.arxiv_2311_08102.quotientRecurrence_zero`,
    `Papers.arxiv_2311_08102.quotientRecurrence_one`,
    `Papers.arxiv_2311_08102.quotientRecurrence_of_two_le`.
  * Explicit evaluations `Papers.arxiv_2311_08102.quotientRecurrence_two` through
    `Papers.arxiv_2311_08102.quotientRecurrence_eight`, and the even/odd split recurrences
    `Papers.arxiv_2311_08102.quotientRecurrence_two_mul`,
    `Papers.arxiv_2311_08102.quotientRecurrence_two_mul_add_one`.
* **Growth bounds and analytic power-series quotient**:
  * `Papers.arxiv_2311_08102.abs_quotientRecurrence_le`,
    `Papers.arxiv_2311_08102.summable_abs_mul_pow_of_abs_le`,
    `Papers.arxiv_2311_08102.one_sub_mul_tsum_pos_of_abs_le`,
    `Papers.arxiv_2311_08102.hasSum_quotientRecurrence_mul_pow`,
    `Papers.arxiv_2311_08102.tsum_quotientRecurrence_mul_pow`.

## Source correspondence

Correspondence with `main.tex` (`arXiv:2311.08102v1`):

* Section 2, Lemma 1 (`\label{lemma1}`, `\label{eq1}`–`\label{eq4}`, `\label{eq013}`):
  `hypergeomOddCoeff`, `hypergeomShiftedCoeff`, `hasSum_hypergeomOddCoeff_mul_pow`,
  `hasSum_hypergeomShiftedCoeff_mul_pow`, explicit evaluations `hypergeomOddCoeff_two` through
  `hypergeomOddCoeff_five` and `hypergeomShiftedCoeff_two` through `hypergeomShiftedCoeff_five`,
  and `hypergeomShiftedCoeff_of_one_le`.
* Section 3 (`\label{eq015}`, `\label{eq15}`, `\label{eq16}`) and Section 4 (`\label{eq024}`,
  `\label{eq0015}`, `\label{eq24}`, `\label{eq25}`): `quotientRecurrence`,
  `quotientRecurrence_two` through `quotientRecurrence_eight`, `abs_quotientRecurrence_le`,
  `hasSum_quotientRecurrence_mul_pow`.
* Section 4, Remark 6 (`\label{eq027}`, `\label{eq0027}`, `\label{eq00027}`):
  `quotientRecurrence_two_mul`, `quotientRecurrence_two_mul_add_one`.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_08102

open Finset

/-! ### 1. Odd-power hypergeometric expansions -/

section OddHypergeometric

/-- Odd-power hypergeometric coefficients `ξ_n`, vanishing at even indices `n = 2 * k` and given
at odd indices `n = 2 * k + 1` by `d ^ k * (a)_k * (b)_k / (k ! * (c)_k)`. -/
def hypergeomOddCoeff (a b c d : ℝ) (n : ℕ) : ℝ :=
  if n % 2 = 0 then 0
  else
    d ^ (n / 2) * (ascPochhammer ℝ (n / 2)).eval a * (ascPochhammer ℝ (n / 2)).eval b /
      (((n / 2).factorial : ℝ) * (ascPochhammer ℝ (n / 2)).eval c)

/-- Definitional equation for `hypergeomOddCoeff`. -/
theorem hypergeomOddCoeff_def (a b c d : ℝ) (n : ℕ) :
    hypergeomOddCoeff a b c d n =
      if n % 2 = 0 then 0
      else
        d ^ (n / 2) * (ascPochhammer ℝ (n / 2)).eval a * (ascPochhammer ℝ (n / 2)).eval b /
          (((n / 2).factorial : ℝ) * (ascPochhammer ℝ (n / 2)).eval c) := by
  rw [hypergeomOddCoeff]

@[simp, grind =]
theorem hypergeomOddCoeff_zero (a b c d : ℝ) : hypergeomOddCoeff a b c d 0 = 0 := by
  simp [hypergeomOddCoeff_def]

@[simp, grind =]
theorem hypergeomOddCoeff_one (a b c d : ℝ) : hypergeomOddCoeff a b c d 1 = 1 := by
  simp [hypergeomOddCoeff_def]

@[simp, grind =]
theorem hypergeomOddCoeff_two_mul (a b c d : ℝ) (k : ℕ) :
    hypergeomOddCoeff a b c d (2 * k) = 0 := by
  simp [hypergeomOddCoeff_def]

/-- Odd-index evaluation of `hypergeomOddCoeff` in terms of `ordinaryHypergeometricCoefficient`. -/
theorem hypergeomOddCoeff_two_mul_add_one (a b c d : ℝ) (k : ℕ) :
    hypergeomOddCoeff a b c d (2 * k + 1) = ordinaryHypergeometricCoefficient a b c k * d ^ k := by
  have hmod : (2 * k + 1) % 2 ≠ 0 := by omega
  have hdiv : (2 * k + 1) / 2 = k := by omega
  rw [hypergeomOddCoeff_def]
  simp only [hmod, ↓reduceIte, hdiv, ordinaryHypergeometricCoefficient, div_eq_mul_inv, mul_inv]
  ring

/-- Explicit evaluation `hypergeomOddCoeff a b c d 2 = 0`. -/
theorem hypergeomOddCoeff_two (a b c d : ℝ) : hypergeomOddCoeff a b c d 2 = 0 := by
  simpa using hypergeomOddCoeff_two_mul a b c d 1

/-- Explicit evaluation `hypergeomOddCoeff a b c d 3 = d * a * b / c`. -/
theorem hypergeomOddCoeff_three (a b c d : ℝ) :
    hypergeomOddCoeff a b c d 3 = d * a * b / c := by
  rw [show (3 : ℕ) = 2 * 1 + 1 by rfl, hypergeomOddCoeff_two_mul_add_one,
    ordinaryHypergeometricCoefficient]
  simp only [Nat.factorial_one, Nat.cast_one, inv_one, one_mul, ascPochhammer_one,
    Polynomial.eval_X, pow_one, div_eq_mul_inv]
  ring

/-- Explicit evaluation `hypergeomOddCoeff a b c d 4 = 0`. -/
theorem hypergeomOddCoeff_four (a b c d : ℝ) : hypergeomOddCoeff a b c d 4 = 0 := by
  simpa using hypergeomOddCoeff_two_mul a b c d 2

/-- Explicit evaluation of `hypergeomOddCoeff a b c d 5` in terms of `a`, `b`, `c`, and `d`. -/
theorem hypergeomOddCoeff_five (a b c d : ℝ) :
    hypergeomOddCoeff a b c d 5 =
      d ^ 2 / 2 * a * (a + 1) * b * (b + 1) / (c * (c + 1)) := by
  have hp2 : ∀ x : ℝ, (ascPochhammer ℝ 2).eval x = x * (x + 1) := fun x ↦ by
    rw [ascPochhammer_succ_eval, ascPochhammer_one, Polynomial.eval_X]; norm_num
  rw [show (5 : ℕ) = 2 * 2 + 1 by rfl, hypergeomOddCoeff_two_mul_add_one,
    ordinaryHypergeometricCoefficient, hp2 a, hp2 b, hp2 c]
  norm_num [Nat.factorial_two]
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring

/-- Shifted denominator coefficients `η_n`, equal to `1` at `n = 0` and `-lam * ξ_n` for
`1 ≤ n`. -/
def hypergeomShiftedCoeff (lam a b c d : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 1 else -lam * hypergeomOddCoeff a b c d n

/-- Definitional equation for `hypergeomShiftedCoeff`. -/
theorem hypergeomShiftedCoeff_def (lam a b c d : ℝ) (n : ℕ) :
    hypergeomShiftedCoeff lam a b c d n =
      if n = 0 then 1 else -lam * hypergeomOddCoeff a b c d n := by
  rw [hypergeomShiftedCoeff]

@[simp, grind =]
theorem hypergeomShiftedCoeff_zero (lam a b c d : ℝ) :
    hypergeomShiftedCoeff lam a b c d 0 = 1 := by simp [hypergeomShiftedCoeff_def]

/-- Relation `η_n = -lam * ξ_n` for all positive indices `1 ≤ n`. -/
theorem hypergeomShiftedCoeff_of_one_le (lam a b c d : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    hypergeomShiftedCoeff lam a b c d n = -lam * hypergeomOddCoeff a b c d n := by
  have hne : n ≠ 0 := by omega
  simp [hypergeomShiftedCoeff_def, hne]

@[simp, grind =]
theorem hypergeomShiftedCoeff_one (lam a b c d : ℝ) :
    hypergeomShiftedCoeff lam a b c d 1 = -lam := by simp [hypergeomShiftedCoeff_def]

@[simp, grind =]
theorem hypergeomShiftedCoeff_two_mul_add_two (lam a b c d : ℝ) (k : ℕ) :
    hypergeomShiftedCoeff lam a b c d (2 * k + 2) = 0 := by
  rw [hypergeomShiftedCoeff_of_one_le _ _ _ _ _ (by omega),
    show 2 * k + 2 = 2 * (k + 1) by omega, hypergeomOddCoeff_two_mul, mul_zero]

/-- Positive even-index vanishing `hypergeomShiftedCoeff lam a b c d (2 * r) = 0` for `1 ≤ r`. -/
theorem hypergeomShiftedCoeff_two_mul (lam a b c d : ℝ) {r : ℕ} (hr : 1 ≤ r) :
    hypergeomShiftedCoeff lam a b c d (2 * r) = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  simp [show 2 * (k + 1) = 2 * k + 2 by omega]

/-- Odd-index evaluation of `hypergeomShiftedCoeff` at `n = 2 * r - 1` (`1 ≤ r`). -/
theorem hypergeomShiftedCoeff_two_mul_sub_one (lam a b c d : ℝ) {r : ℕ} (hr : 1 ≤ r) :
    hypergeomShiftedCoeff lam a b c d (2 * r - 1) =
      -lam * (((ascPochhammer ℝ (r - 1)).eval a * (ascPochhammer ℝ (r - 1)).eval b) /
        ((ascPochhammer ℝ (r - 1)).eval c * ((r - 1).factorial : ℝ))) * d ^ (r - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, Nat.add_sub_cancel,
    hypergeomShiftedCoeff_of_one_le _ _ _ _ _ (by omega), hypergeomOddCoeff_two_mul_add_one,
    ordinaryHypergeometricCoefficient, div_eq_mul_inv, mul_inv]
  ring

/-- Explicit evaluation `hypergeomShiftedCoeff lam a b c d 2 = 0`. -/
theorem hypergeomShiftedCoeff_two (lam a b c d : ℝ) :
    hypergeomShiftedCoeff lam a b c d 2 = 0 := by
  simpa using hypergeomShiftedCoeff_two_mul_add_two lam a b c d 0

/-- Explicit evaluation `hypergeomShiftedCoeff lam a b c d 3 = -lam * d * a * b / c`. -/
theorem hypergeomShiftedCoeff_three (lam a b c d : ℝ) :
    hypergeomShiftedCoeff lam a b c d 3 = -lam * d * a * b / c := by
  rw [hypergeomShiftedCoeff_of_one_le _ _ _ _ _ (by omega), hypergeomOddCoeff_three]; ring

/-- Explicit evaluation `hypergeomShiftedCoeff lam a b c d 4 = 0`. -/
theorem hypergeomShiftedCoeff_four (lam a b c d : ℝ) :
    hypergeomShiftedCoeff lam a b c d 4 = 0 := by
  simpa using hypergeomShiftedCoeff_two_mul_add_two lam a b c d 1

/-- Explicit evaluation of `hypergeomShiftedCoeff lam a b c d 5` in terms of `lam`, `a`, `b`, `c`,
and `d`. -/
theorem hypergeomShiftedCoeff_five (lam a b c d : ℝ) :
    hypergeomShiftedCoeff lam a b c d 5 =
      -lam * d ^ 2 / 2 * a * (a + 1) * b * (b + 1) / (c * (c + 1)) := by
  rw [hypergeomShiftedCoeff_of_one_le _ _ _ _ _ (by omega), hypergeomOddCoeff_five]; ring

/-- Odd-power hypergeometric power series expansion: for `|d * z ^ 2| < 1`,
`∑' n, ξ_n * z ^ n = z * ₂F₁(a, b; c; d * z ^ 2)`. -/
theorem hasSum_hypergeomOddCoeff_mul_pow (a b c d z : ℝ) (hdz : |d * z ^ 2| < 1) :
    HasSum (fun n : ℕ ↦ hypergeomOddCoeff a b c d n * z ^ n)
      (z * ordinaryHypergeometric a b c (d * z ^ 2)) := by
  have hg : Function.Injective (fun k : ℕ ↦ 2 * k + 1) := fun _ _ h ↦ by dsimp at h; omega
  have hzero : ∀ n : ℕ, n ∉ Set.range (fun k : ℕ ↦ 2 * k + 1) →
      hypergeomOddCoeff a b c d n * z ^ n = 0 := fun n hn ↦ by
    have heven : n = 2 * (n / 2) := by by_contra hne; exact hn ⟨n / 2, by dsimp; omega⟩
    rw [heven, hypergeomOddCoeff_two_mul, zero_mul]
  rw [← hg.hasSum_iff hzero]
  have hbase := (hasSum_ordinaryHypergeometric a b c (z := d * z ^ 2)
    (by rwa [Real.norm_eq_abs])).mul_left z
  refine hbase.congr_fun fun k ↦ ?_
  simp only [Function.comp_def]
  rw [hypergeomOddCoeff_two_mul_add_one, pow_add, pow_one, mul_pow]; ring

/-- Shifted denominator power series expansion: for `|d * z ^ 2| < 1`,
`∑' n, η_n * z ^ n = 1 - lam * z * ₂F₁(a, b; c; d * z ^ 2)`. -/
theorem hasSum_hypergeomShiftedCoeff_mul_pow (lam a b c d z : ℝ) (hdz : |d * z ^ 2| < 1) :
    HasSum (fun n : ℕ ↦ hypergeomShiftedCoeff lam a b c d n * z ^ n)
      (1 - lam * z * ordinaryHypergeometric a b c (d * z ^ 2)) := by
  have h0 : HasSum (fun n : ℕ ↦ if n = 0 then (1 : ℝ) else 0) 1 := hasSum_ite_eq 0 1
  have hadd := h0.add ((hasSum_hypergeomOddCoeff_mul_pow a b c d z hdz).mul_left (-lam))
  rw [show 1 + -lam * (z * ordinaryHypergeometric a b c (d * z ^ 2)) =
      1 - lam * z * ordinaryHypergeometric a b c (d * z ^ 2) by ring] at hadd
  refine hadd.congr_fun fun n ↦ ?_
  rcases n with _ | m
  · simp
  · simp only [Nat.add_one_ne_zero, ↓reduceIte, zero_add]
    rw [hypergeomShiftedCoeff_of_one_le _ _ _ _ _ (by omega)]; ring

/-- Infinite-sum form of `hasSum_hypergeomOddCoeff_mul_pow` for `|d * z ^ 2| < 1`. -/
theorem tsum_hypergeomOddCoeff_mul_pow (a b c d z : ℝ) (hdz : |d * z ^ 2| < 1) :
    ∑' n : ℕ, hypergeomOddCoeff a b c d n * z ^ n =
      z * ordinaryHypergeometric a b c (d * z ^ 2) :=
  (hasSum_hypergeomOddCoeff_mul_pow a b c d z hdz).tsum_eq

/-- Infinite-sum form of `hasSum_hypergeomShiftedCoeff_mul_pow` for `|d * z ^ 2| < 1`. -/
theorem tsum_hypergeomShiftedCoeff_mul_pow (lam a b c d z : ℝ) (hdz : |d * z ^ 2| < 1) :
    ∑' n : ℕ, hypergeomShiftedCoeff lam a b c d n * z ^ n =
      1 - lam * z * ordinaryHypergeometric a b c (d * z ^ 2) :=
  (hasSum_hypergeomShiftedCoeff_mul_pow lam a b c d z hdz).tsum_eq

end OddHypergeometric

/-! ### 2. General quotient convolution recurrence -/

section QuotientRecurrence

/-- Odd-index reduction of a finite `Ico 1 N` sum when even-indexed terms vanish. -/
theorem sum_Ico_eq_sum_range_odd {M : Type*} [AddCommMonoid M] (f : ℕ → M)
    (hf : ∀ k, f (2 * k) = 0) (N : ℕ) :
    ∑ m ∈ Finset.Ico 1 N, f m = ∑ k ∈ Finset.range (N / 2), f (2 * k + 1) := by
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.Ico 1 N) (fun m ↦ m % 2 = 1) f
  have heven_zero : ∑ m ∈ (Finset.Ico 1 N).filter (fun m ↦ ¬ m % 2 = 1), f m = 0 :=
    Finset.sum_eq_zero fun m hm ↦ by
      have hmod : m % 2 ≠ 1 := (Finset.mem_filter.mp hm).2
      rw [show m = 2 * (m / 2) by omega, hf]
  rw [heven_zero, add_zero] at hsplit
  rw [← hsplit]; symm
  refine Finset.sum_bij (fun k _ ↦ 2 * k + 1) ?_ ?_ ?_ ?_
  · intro k hk; have := Finset.mem_range.mp hk; rw [Finset.mem_filter, Finset.mem_Ico]; omega
  · intro k₁ _ k₂ _ h; omega
  · intro m hm; rw [Finset.mem_filter, Finset.mem_Ico] at hm
    exact ⟨m / 2, Finset.mem_range.mpr (by omega), by omega⟩
  · intro _ _; rfl

/-- General quotient power-series recurrence `b_n`: `b_0 = 0`, `b_1 = 1`, and
`b_n = a_n + lam * ∑ k ∈ Ico 1 n, b_{n - k} * a_k` for `n ≥ 2`. -/
def quotientRecurrence (lam : ℝ) (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | n + 2 =>
      a (n + 2) + lam * ∑ k ∈ (Finset.Ico 1 (n + 2)).attach,
        quotientRecurrence lam a (n + 2 - k.1) * a k.1
termination_by n => n
decreasing_by have := Finset.mem_Ico.mp k.2; omega

/-- Definitional equation for `quotientRecurrence`. -/
theorem quotientRecurrence_def (lam : ℝ) (a : ℕ → ℝ) (n : ℕ) :
    quotientRecurrence lam a n = match n with
      | 0 => 0
      | 1 => 1
      | m + 2 => a (m + 2) + lam * ∑ k ∈ Finset.Ico 1 (m + 2),
          quotientRecurrence lam a (m + 2 - k) * a k := by
  rcases n with _ | _ | k
  · rw [quotientRecurrence]
  · rw [quotientRecurrence]
  · rw [quotientRecurrence]; dsimp only; congr 2
    exact Finset.sum_attach (Finset.Ico 1 (k + 2))
      (fun j ↦ quotientRecurrence lam a (k + 2 - j) * a j)

@[simp, grind =]
theorem quotientRecurrence_zero (lam : ℝ) (a : ℕ → ℝ) : quotientRecurrence lam a 0 = 0 := by
  rw [quotientRecurrence_def]

@[simp, grind =]
theorem quotientRecurrence_one (lam : ℝ) (a : ℕ → ℝ) : quotientRecurrence lam a 1 = 1 := by
  rw [quotientRecurrence_def]

/-- Unfolding of `quotientRecurrence` for all `2 ≤ n`. -/
theorem quotientRecurrence_of_two_le (lam : ℝ) (a : ℕ → ℝ) {n : ℕ} (hn : 2 ≤ n) :
    quotientRecurrence lam a n =
      a n + lam * ∑ k ∈ Finset.Ico 1 n, quotientRecurrence lam a (n - k) * a k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact quotientRecurrence_def lam a (m + 2)

/-- Even-index split recurrence for `quotientRecurrence` when `a (2 * k) = 0` for all `k` and
`1 ≤ n`. -/
theorem quotientRecurrence_two_mul (lam : ℝ) {a : ℕ → ℝ} (heven : ∀ k, a (2 * k) = 0)
    {n : ℕ} (hn : 1 ≤ n) :
    quotientRecurrence lam a (2 * n) =
      lam * ∑ k ∈ Finset.range n,
        quotientRecurrence lam a (2 * n - 2 * k - 1) * a (2 * k + 1) := by
  rw [quotientRecurrence_of_two_le lam a (by omega), heven n, zero_add]; congr 1
  have hsum := sum_Ico_eq_sum_range_odd
    (fun k ↦ quotientRecurrence lam a (2 * n - k) * a k)
    (fun k ↦ by rw [heven k, mul_zero]) (2 * n)
  rw [Nat.mul_div_right n (by omega)] at hsum
  exact hsum.trans (Finset.sum_congr rfl fun k _ ↦ by rw [Nat.sub_add_eq])

/-- Odd-index split recurrence for `quotientRecurrence` when `a (2 * k) = 0` for all `k` and
`1 ≤ n`. -/
theorem quotientRecurrence_two_mul_add_one (lam : ℝ) {a : ℕ → ℝ} (heven : ∀ k, a (2 * k) = 0)
    {n : ℕ} (hn : 1 ≤ n) :
    quotientRecurrence lam a (2 * n + 1) =
      a (2 * n + 1) + lam * ∑ k ∈ Finset.range n,
        quotientRecurrence lam a (2 * n - 2 * k) * a (2 * k + 1) := by
  rw [quotientRecurrence_of_two_le lam a (by omega)]; congr 2
  have hsum := sum_Ico_eq_sum_range_odd
    (fun k ↦ quotientRecurrence lam a (2 * n + 1 - k) * a k)
    (fun k ↦ by rw [heven k, mul_zero]) (2 * n + 1)
  rw [show (2 * n + 1) / 2 = n by omega] at hsum
  exact hsum.trans (Finset.sum_congr rfl fun k _ ↦ by
    rw [show 2 * n + 1 - (2 * k + 1) = 2 * n - 2 * k by omega])

section ExplicitSmallIndices

/-- Explicit evaluation `quotientRecurrence lam a 2 = lam` when `a 1 = 1` and `a` vanishes at even
indices. -/
theorem quotientRecurrence_two (lam : ℝ) {a : ℕ → ℝ} (ha1 : a 1 = 1)
    (heven : ∀ k, a (2 * k) = 0) : quotientRecurrence lam a 2 = lam := by
  rw [show (2 : ℕ) = 2 * 1 by rfl, quotientRecurrence_two_mul lam heven le_rfl]; simp [ha1]

/-- Explicit evaluation `quotientRecurrence lam a 3 = lam ^ 2 + a 3` when `a 1 = 1` and `a`
vanishes at even indices. -/
theorem quotientRecurrence_three (lam : ℝ) {a : ℕ → ℝ} (ha1 : a 1 = 1)
    (heven : ∀ k, a (2 * k) = 0) : quotientRecurrence lam a 3 = lam ^ 2 + a 3 := by
  rw [show (3 : ℕ) = 2 * 1 + 1 by rfl, quotientRecurrence_two_mul_add_one lam heven le_rfl]
  simp [quotientRecurrence_two lam ha1 heven, ha1]; ring

/-- Explicit evaluation `quotientRecurrence lam a 4 = lam ^ 3 + 2 * lam * a 3` when `a 1 = 1` and
`a` vanishes at even indices. -/
theorem quotientRecurrence_four (lam : ℝ) {a : ℕ → ℝ} (ha1 : a 1 = 1)
    (heven : ∀ k, a (2 * k) = 0) : quotientRecurrence lam a 4 = lam ^ 3 + 2 * lam * a 3 := by
  rw [show (4 : ℕ) = 2 * 2 by rfl, quotientRecurrence_two_mul lam heven (by omega),
    Finset.sum_range_succ, Finset.sum_range_one]
  simp [quotientRecurrence_three lam ha1 heven, ha1]; ring

/-- Explicit evaluation `quotientRecurrence lam a 5 = lam ^ 4 + 3 * lam ^ 2 * a 3 + a 5` when
`a 1 = 1` and `a` vanishes at even indices. -/
theorem quotientRecurrence_five (lam : ℝ) {a : ℕ → ℝ} (ha1 : a 1 = 1)
    (heven : ∀ k, a (2 * k) = 0) :
    quotientRecurrence lam a 5 = lam ^ 4 + 3 * lam ^ 2 * a 3 + a 5 := by
  rw [show (5 : ℕ) = 2 * 2 + 1 by rfl, quotientRecurrence_two_mul_add_one lam heven (by omega),
    Finset.sum_range_succ, Finset.sum_range_one]
  simp [quotientRecurrence_four lam ha1 heven, quotientRecurrence_two lam ha1 heven, ha1]; ring

/-- Explicit evaluation of `quotientRecurrence lam a 6` when `a 1 = 1` and `a` vanishes at even
indices. -/
theorem quotientRecurrence_six (lam : ℝ) {a : ℕ → ℝ} (ha1 : a 1 = 1)
    (heven : ∀ k, a (2 * k) = 0) :
    quotientRecurrence lam a 6 = lam ^ 5 + 4 * lam ^ 3 * a 3 + lam * (2 * a 5 + a 3 ^ 2) := by
  rw [show (6 : ℕ) = 2 * 3 by rfl, quotientRecurrence_two_mul lam heven (by omega),
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp [quotientRecurrence_five lam ha1 heven, quotientRecurrence_three lam ha1 heven, ha1]; ring

/-- Explicit evaluation of `quotientRecurrence lam a 7` when `a 1 = 1` and `a` vanishes at even
indices. -/
theorem quotientRecurrence_seven (lam : ℝ) {a : ℕ → ℝ} (ha1 : a 1 = 1)
    (heven : ∀ k, a (2 * k) = 0) :
    quotientRecurrence lam a 7 =
      lam ^ 6 + 5 * lam ^ 4 * a 3 + 3 * lam ^ 2 * (a 5 + a 3 ^ 2) + a 7 := by
  rw [show (7 : ℕ) = 2 * 3 + 1 by rfl, quotientRecurrence_two_mul_add_one lam heven (by omega),
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp [quotientRecurrence_six lam ha1 heven, quotientRecurrence_four lam ha1 heven,
    quotientRecurrence_two lam ha1 heven, ha1]; ring

/-- Explicit evaluation of `quotientRecurrence lam a 8` when `a 1 = 1` and `a` vanishes at even
indices. -/
theorem quotientRecurrence_eight (lam : ℝ) {a : ℕ → ℝ} (ha1 : a 1 = 1)
    (heven : ∀ k, a (2 * k) = 0) :
    quotientRecurrence lam a 8 =
      lam ^ 7 + 6 * lam ^ 5 * a 3 + lam ^ 3 * (4 * a 5 + 6 * a 3 ^ 2) +
        2 * lam * (a 7 + a 3 * a 5) := by
  rw [show (8 : ℕ) = 2 * 4 by rfl, quotientRecurrence_two_mul lam heven (by omega),
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp [quotientRecurrence_seven lam ha1 heven, quotientRecurrence_five lam ha1 heven,
    quotientRecurrence_three lam ha1 heven, ha1]; ring

end ExplicitSmallIndices

end QuotientRecurrence

/-! ### 3. Exponential growth bound and analytic power-series quotient -/

section AnalyticQuotient

/-- Exponential coefficient bound: if `0 ≤ R`, `0 ≤ lam`, and `|a k| ≤ R ^ (k - 1)` for all
`k ≥ 1`, then `|quotientRecurrence lam a n| ≤ (R + lam) ^ (n - 1)` for all `n ≥ 1`. -/
theorem abs_quotientRecurrence_le {lam R : ℝ} (hR : 0 ≤ R) (hlam : 0 ≤ lam) {a : ℕ → ℝ}
    (ha : ∀ k ≥ 1, |a k| ≤ R ^ (k - 1)) {n : ℕ} (hn : 1 ≤ n) :
    |quotientRecurrence lam a n| ≤ (R + lam) ^ (n - 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_lt_of_le hn with rfl | hgt
    · simp
    · have h2 : 2 ≤ n := hgt
      have htri : |a n + lam * ∑ k ∈ Finset.Ico 1 n, quotientRecurrence lam a (n - k) * a k| ≤
          |a n| + lam * ∑ k ∈ Finset.Ico 1 n, |quotientRecurrence lam a (n - k)| * |a k| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_nonneg hlam]; gcongr
        exact (abs_sum_le_sum_abs _ _).trans
          (le_of_eq (Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _))
      have hsum_le : ∑ k ∈ Finset.Ico 1 n, |quotientRecurrence lam a (n - k)| * |a k| ≤
          ∑ k ∈ Finset.Ico 1 n, (R + lam) ^ (n - k - 1) * R ^ (k - 1) :=
        Finset.sum_le_sum fun k hk ↦ by
          rw [Finset.mem_Ico] at hk
          exact mul_le_mul (ih (n - k) (by omega) (by omega)) (ha k hk.1)
            (abs_nonneg _) (pow_nonneg (add_nonneg hR hlam) _)
      have hgeom : lam * ∑ k ∈ Finset.Ico 1 n, (R + lam) ^ (n - k - 1) * R ^ (k - 1) =
          (R + lam) ^ (n - 1) - R ^ (n - 1) := by
        rw [Finset.sum_Ico_eq_sum_range]
        have hcongr : ∑ j ∈ Finset.range (n - 1),
            (R + lam) ^ (n - (1 + j) - 1) * R ^ (1 + j - 1) =
            ∑ j ∈ Finset.range (n - 1),
              (R + lam) ^ (n - 1 - 1 - j) * R ^ (n - 1 - 1 - (n - 1 - 1 - j)) :=
          Finset.sum_congr rfl fun j hj ↦ by
            rw [Finset.mem_range] at hj
            rw [show n - (1 + j) - 1 = n - 1 - 1 - j by omega, Nat.add_sub_cancel_left,
              show n - 1 - 1 - (n - 1 - 1 - j) = j by omega]
        rw [hcongr, Finset.sum_range_reflect (fun i ↦ (R + lam) ^ i * R ^ (n - 1 - 1 - i)) (n - 1)]
        have hmul := (Commute.all (R + lam) R).mul_geom_sum₂ (n - 1)
        rwa [add_sub_cancel_left] at hmul
      calc |quotientRecurrence lam a n|
          = |a n + lam * ∑ k ∈ Finset.Ico 1 n, quotientRecurrence lam a (n - k) * a k| := by
            rw [quotientRecurrence_of_two_le lam a h2]
        _ ≤ |a n| + lam * ∑ k ∈ Finset.Ico 1 n, |quotientRecurrence lam a (n - k)| * |a k| := htri
        _ ≤ R ^ (n - 1) + lam * ∑ k ∈ Finset.Ico 1 n, (R + lam) ^ (n - k - 1) * R ^ (k - 1) := by
            gcongr; exact ha n hn
        _ = (R + lam) ^ (n - 1) := by rw [hgeom]; ring

private lemma r_mul_abs_lt_one {R lam z : ℝ} (hlam : 0 ≤ lam) (hpos : 0 < R + lam)
    (hz : |z| < (R + lam)⁻¹) : R * |z| < 1 := by
  have h1 : (R + lam) * |z| < 1 := by
    calc (R + lam) * |z| < (R + lam) * (R + lam)⁻¹ := mul_lt_mul_of_pos_left hz hpos
      _ = 1 := mul_inv_cancel₀ hpos.ne'
  nlinarith [abs_nonneg z]

private lemma abs_succ_mul_pow_le {R z : ℝ} {a : ℕ → ℝ} (ha : ∀ k ≥ 1, |a k| ≤ R ^ (k - 1))
    (m : ℕ) : |a (m + 1) * z ^ (m + 1)| ≤ |z| * (R * |z|) ^ m := by
  have ha_le := ha (m + 1) (by omega)
  rw [Nat.add_sub_cancel] at ha_le
  calc |a (m + 1) * z ^ (m + 1)|
      = |a (m + 1)| * (|z| * |z| ^ m) := by rw [abs_mul, abs_pow, pow_succ']
    _ ≤ R ^ m * (|z| * |z| ^ m) := mul_le_mul_of_nonneg_right ha_le (by positivity)
    _ = |z| * (R * |z|) ^ m := by rw [mul_pow]; ring

/-- Absolute summability of `a k * z ^ k` on `|z| < (R + lam)⁻¹`. -/
theorem summable_abs_mul_pow_of_abs_le {R lam z : ℝ} (hR : 0 ≤ R) (hlam : 0 ≤ lam)
    {a : ℕ → ℝ} (ha : ∀ k ≥ 1, |a k| ≤ R ^ (k - 1)) (hpos : 0 < R + lam)
    (hz : |z| < (R + lam)⁻¹) : Summable (fun k : ℕ ↦ |a k * z ^ k|) := by
  have hgeom : Summable (fun m : ℕ ↦ |z| * (R * |z|) ^ m) :=
    (summable_geometric_of_lt_one (mul_nonneg hR (abs_nonneg z))
      (r_mul_abs_lt_one hlam hpos hz)).mul_left |z|
  rw [← summable_nat_add_iff 1]
  exact hgeom.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (abs_succ_mul_pow_le ha)

/-- Strict positivity of the denominator `1 - lam * ∑' k, a k * z ^ k` on `|z| < (R + lam)⁻¹`. -/
theorem one_sub_mul_tsum_pos_of_abs_le {R lam z : ℝ} (hR : 0 ≤ R) (hlam : 0 ≤ lam)
    {a : ℕ → ℝ} (ha0 : a 0 = 0) (ha : ∀ k ≥ 1, |a k| ≤ R ^ (k - 1)) (hpos : 0 < R + lam)
    (hz : |z| < (R + lam)⁻¹) : 0 < 1 - lam * ∑' k : ℕ, a k * z ^ k := by
  have hs_abs := summable_abs_mul_pow_of_abs_le hR hlam ha hpos hz
  have hRz : R * |z| < 1 := r_mul_abs_lt_one hlam hpos hz
  have hsum_geom : HasSum (fun m : ℕ ↦ |z| * (R * |z|) ^ m) (|z| / (1 - R * |z|)) := by
    simpa [div_eq_mul_inv] using
      (hasSum_geometric_of_lt_one (mul_nonneg hR (abs_nonneg z)) hRz).mul_left |z|
  have hle_sum : ∑' k : ℕ, |a k * z ^ k| ≤ |z| / (1 - R * |z|) := by
    rw [hs_abs.tsum_eq_zero_add, ha0, zero_mul, abs_zero, zero_add, ← hsum_geom.tsum_eq]
    exact ((summable_nat_add_iff 1).mpr hs_abs).tsum_le_tsum
      (abs_succ_mul_pow_le ha) hsum_geom.summable
  have hs_norm : Summable (fun k : ℕ ↦ ‖a k * z ^ k‖) := by
    simp_rw [Real.norm_eq_abs]; exact hs_abs
  have hnorm := norm_tsum_le_tsum_norm hs_norm
  simp_rw [Real.norm_eq_abs] at hnorm
  have hA_abs : |∑' k : ℕ, a k * z ^ k| ≤ |z| / (1 - R * |z|) := hnorm.trans hle_sum
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · simp
  · have hdenom : 0 < 1 - R * |z| := sub_pos.mpr hRz
    have hnum : lam * |z| < 1 - R * |z| := by
      have h1 : (R + lam) * |z| < 1 := by
        calc (R + lam) * |z| < (R + lam) * (R + lam)⁻¹ := mul_lt_mul_of_pos_left hz hpos
          _ = 1 := mul_inv_cancel₀ hpos.ne'
      linarith
    have hmul : lam * ∑' k : ℕ, a k * z ^ k < 1 := by
      calc lam * ∑' k : ℕ, a k * z ^ k
          ≤ lam * |∑' k : ℕ, a k * z ^ k| := mul_le_mul_of_nonneg_left (le_abs_self _) hlam
        _ ≤ lam * (|z| / (1 - R * |z|)) := mul_le_mul_of_nonneg_left hA_abs hlam
        _ = (lam * |z|) / (1 - R * |z|) := by ring
        _ < (1 - R * |z|) / (1 - R * |z|) := div_lt_div_of_pos_right hnum hdenom
        _ = 1 := div_self hdenom.ne'
    linarith

/-- Nonvanishing of `1 - lam * ∑' k, a k * z ^ k` on `|z| < (R + lam)⁻¹`. -/
theorem one_sub_mul_tsum_ne_zero_of_abs_le {R lam z : ℝ} (hR : 0 ≤ R) (hlam : 0 ≤ lam)
    {a : ℕ → ℝ} (ha0 : a 0 = 0) (ha : ∀ k ≥ 1, |a k| ≤ R ^ (k - 1)) (hpos : 0 < R + lam)
    (hz : |z| < (R + lam)⁻¹) : 1 - lam * ∑' k : ℕ, a k * z ^ k ≠ 0 :=
  (one_sub_mul_tsum_pos_of_abs_le hR hlam ha0 ha hpos hz).ne'

/-- Absolute summability of `quotientRecurrence lam a n * z ^ n` on `|z| < (R + lam)⁻¹`. -/
theorem summable_abs_quotientRecurrence_mul_pow {R lam z : ℝ} (hR : 0 ≤ R) (hlam : 0 ≤ lam)
    {a : ℕ → ℝ} (ha : ∀ k ≥ 1, |a k| ≤ R ^ (k - 1)) (hpos : 0 < R + lam)
    (hz : |z| < (R + lam)⁻¹) :
    Summable (fun n : ℕ ↦ |quotientRecurrence lam a n * z ^ n|) :=
  summable_abs_mul_pow_of_abs_le (add_nonneg hR hlam) le_rfl
    (fun _ hk ↦ abs_quotientRecurrence_le hR hlam ha hk)
    (by rwa [add_zero]) (by rwa [add_zero])

private lemma quotientRecurrence_add_sum_mul_pow (lam z : ℝ) {a : ℕ → ℝ} (ha0 : a 0 = 0)
    (ha1 : a 1 = 1) (n : ℕ) :
    a n * z ^ n +
        lam * ((∑ k ∈ Finset.range (n + 1), quotientRecurrence lam a (n - k) * a k) * z ^ n) =
      quotientRecurrence lam a n * z ^ n := by
  rcases n with _ | _ | m
  · simp [ha0]
  · rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp [ha0, ha1]
  · have hsum_split : ∑ k ∈ Finset.range (m + 3), quotientRecurrence lam a (m + 2 - k) * a k =
        ∑ k ∈ Finset.Ico 1 (m + 2), quotientRecurrence lam a (m + 2 - k) * a k := by
      rw [Finset.sum_range_succ, Nat.sub_self, quotientRecurrence_zero, zero_mul, add_zero,
        Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < m + 2),
        ha0, mul_zero, zero_add]
    rw [hsum_split, ← mul_assoc, ← add_mul,
      ← quotientRecurrence_of_two_le lam a (n := m + 2) (by omega)]

/-- Analytic power-series quotient theorem: on `|z| < (R + lam)⁻¹`, the power series with
coefficients `quotientRecurrence lam a n` converges to `A / (1 - lam * A)`, where
`A = ∑' k, a k * z ^ k`. -/
theorem hasSum_quotientRecurrence_mul_pow {lam R z : ℝ} (hR : 0 ≤ R) (hlam : 0 ≤ lam)
    {a : ℕ → ℝ} (ha0 : a 0 = 0) (ha1 : a 1 = 1) (ha : ∀ k ≥ 1, |a k| ≤ R ^ (k - 1))
    (hpos : 0 < R + lam) (hz : |z| < (R + lam)⁻¹) :
    HasSum (fun n : ℕ ↦ quotientRecurrence lam a n * z ^ n)
      ((∑' k : ℕ, a k * z ^ k) / (1 - lam * ∑' k : ℕ, a k * z ^ k)) := by
  have ha_abs : Summable (fun k : ℕ ↦ ‖a k * z ^ k‖) := by
    simp_rw [Real.norm_eq_abs]; exact summable_abs_mul_pow_of_abs_le hR hlam ha hpos hz
  have hb_abs : Summable (fun n : ℕ ↦ ‖quotientRecurrence lam a n * z ^ n‖) := by
    simp_rw [Real.norm_eq_abs]
    exact summable_abs_quotientRecurrence_mul_pow hR hlam ha hpos hz
  have ha_sum := ha_abs.of_norm.hasSum
  have hb_sum := hb_abs.of_norm.hasSum
  have hprod := hasSum_sum_range_mul_of_summable_norm hb_abs ha_abs
  have hprod' : HasSum
      (fun n : ℕ ↦ (∑ k ∈ Finset.range (n + 1), quotientRecurrence lam a (n - k) * a k) * z ^ n)
      ((∑' n : ℕ, quotientRecurrence lam a n * z ^ n) * ∑' k : ℕ, a k * z ^ k) := by
    refine hprod.congr_fun fun n ↦ ?_
    rw [Finset.sum_mul,
      ← Finset.sum_range_reflect
        (fun k ↦ (quotientRecurrence lam a (n - k) * a k) * z ^ n) (n + 1)]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp only [Nat.add_succ_sub_one, add_zero, Nat.sub_sub_self hjn]
    rw [show z ^ n = z ^ j * z ^ (n - j) by rw [← pow_add, Nat.add_sub_cancel' hjn]]; ring
  have hrhs := ha_sum.add (hprod'.mul_left lam)
  have heq := hrhs.unique (hb_sum.congr_fun (quotientRecurrence_add_sum_mul_pow lam z ha0 ha1))
  have hne : 1 - lam * ∑' k : ℕ, a k * z ^ k ≠ 0 :=
    one_sub_mul_tsum_ne_zero_of_abs_le hR hlam ha0 ha hpos hz
  have hB : (∑' n : ℕ, quotientRecurrence lam a n * z ^ n) =
      (∑' k : ℕ, a k * z ^ k) / (1 - lam * ∑' k : ℕ, a k * z ^ k) := by
    rw [eq_div_iff hne]; linear_combination -heq
  rwa [hB] at hb_sum

/-- Infinite-sum form of `hasSum_quotientRecurrence_mul_pow` on `|z| < (R + lam)⁻¹`. -/
theorem tsum_quotientRecurrence_mul_pow {lam R z : ℝ} (hR : 0 ≤ R) (hlam : 0 ≤ lam)
    {a : ℕ → ℝ} (ha0 : a 0 = 0) (ha1 : a 1 = 1) (ha : ∀ k ≥ 1, |a k| ≤ R ^ (k - 1))
    (hpos : 0 < R + lam) (hz : |z| < (R + lam)⁻¹) :
    ∑' n : ℕ, quotientRecurrence lam a n * z ^ n =
      (∑' k : ℕ, a k * z ^ k) / (1 - lam * ∑' k : ℕ, a k * z ^ k) :=
  (hasSum_quotientRecurrence_mul_pow hR hlam ha0 ha1 ha hpos hz).tsum_eq

end AnalyticQuotient

end Papers.arxiv_2311_08102

end
