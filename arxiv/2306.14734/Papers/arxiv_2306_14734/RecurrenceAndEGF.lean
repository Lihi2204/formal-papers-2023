module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jennifer Elder, Pamela E. Harris, Jan
   Kretschmann, J. Carlos Mart\'inez Mori, "Parking functions, Fubini rankings, and Boolean
   intervals in the weak order of $\mathfrak{S}_n$", arXiv:2306.14734 (v2),
   https://arxiv.org/abs/2306.14734v2 (DOI: https://doi.org/10.4310/JOC.241216213152). Original
   paper copyright (c) 2023-2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Papers.arxiv_2306_14734.RankEnumeration

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FinCases

/-!
# Recurrence Relations and Bivariate EGF for Unit Fubini Rankings

Formalizes the second-order recurrence, small-`n` OEIS values, and bivariate exponential generating
function for unit Fubini rankings and Boolean intervals in the right weak order $W(\mathfrak{S}_n)$
from Elder, Harris, Kretschmann, and Martínez Mori (*Parking functions, Fubini rankings, and
Boolean intervals in the weak order of $\mathfrak{S}_n$*,
`arxiv_v2.tex`, Sections 1, 3, and 5).

## Main declarations

* **Recurrence and small-`n` table**:
  `card_unitFubiniRankings_zero`, `card_unitFubiniRankings_one`,
  `card_unitFubiniRankings_two`, `card_weakBooleanIntervals_zero`,
  `card_weakBooleanIntervals_one`, `card_weakBooleanIntervals_two`,
  `card_weakBooleanIntervals_succ_succ`, `card_weakBooleanIntervals_succ`,
  `card_unitFubiniRankings_succ_succ`, `card_unitFubiniRankings_succ`,
  `card_unitFubiniRankings_tab`.
* **Bivariate exponential generating function**:
  `weakBooleanBivariateEGF`, `weakBooleanBivariateEGF_def`, `coeff_weakBooleanBivariateEGF`,
  `ufrBivariateEGF`, `ufrBivariateEGF_def`, `coeff_ufrBivariateEGF`,
  `ufrBivariateEGF_eq_weakBooleanBivariateEGF`, `coeff_ufrBivariateEGF_eq`,
  `ufrBivariateEGF_functional_eq`, `ufrBivariateEGF_eq_inv`, `weakBooleanBivariateEGF_eq_inv`.

## Source correspondence

* `arxiv_v2.tex`:
  - Section 1 (`\label{eq: rec}` lines 172–175), Section 3 (`\label{tab: UFR_n}` lines 402–411),
    and Section 5 (`\label{thm: rec}` lines 814–840):
    `card_weakBooleanIntervals_succ_succ`, `card_weakBooleanIntervals_succ`,
    `card_unitFubiniRankings_succ_succ`, `card_unitFubiniRankings_succ`,
    `card_unitFubiniRankings_tab`.
  - Section 1 (lines 165–170) and Section 5 (`\label{eq:gen_fun}`, `unnamedThm2`,
    `\label{eq:gf1}`–`\label{eq:reindex2}` lines 806–812, 878–933):
    `weakBooleanBivariateEGF`, `ufrBivariateEGF`, `ufrBivariateEGF_eq_weakBooleanBivariateEGF`,
    `ufrBivariateEGF_functional_eq`, `ufrBivariateEGF_eq_inv`, `weakBooleanBivariateEGF_eq_inv`.
-/

public section

namespace Papers.arxiv_2306_14734

open Combinatorics
open scoped Nat

private lemma two_mul_choose_two (m : ℕ) : 2 * m.choose 2 = m * (m - 1) := by
  have hev := Nat.even_mul_pred_self m
  rw [Nat.choose_two_right, Nat.mul_div_cancel' hev.two_dvd]

/-! ### Recurrence relation and small-`n` values -/

section RecurrenceAndTable

private lemma rank_count_recurrence (n k : ℕ) :
    (weakBooleanIntervalsOfRank (n + 2) (k + 1)).card =
      (n + 2) * (weakBooleanIntervalsOfRank (n + 1) (k + 1)).card +
        (n + 2).choose 2 * (weakBooleanIntervalsOfRank n k).card := by
  by_cases hm : 2 * (k + 1) ≤ n + 2
  · have hpas : (n + 2 - (k + 1)).choose (k + 1) =
        (n + 1 - (k + 1)).choose (k + 1) + (n - k).choose k := by
      rw [show n + 2 - (k + 1) = (n - k) + 1 from by omega,
        show n + 1 - (k + 1) = n - k from by omega, Nat.choose_succ_succ', add_comm]
    have h2 : 2 * (n + 2).choose 2 = (n + 2) * (n + 1) := two_mul_choose_two (n + 2)
    have hmul : 2 ^ (k + 1) * (weakBooleanIntervalsOfRank (n + 2) (k + 1)).card =
        2 ^ (k + 1) * ((n + 2) * (weakBooleanIntervalsOfRank (n + 1) (k + 1)).card +
          (n + 2).choose 2 * (weakBooleanIntervalsOfRank n k).card) := by
      calc 2 ^ (k + 1) * (weakBooleanIntervalsOfRank (n + 2) (k + 1)).card
          = (n + 2)! * (n + 2 - (k + 1)).choose (k + 1) :=
              two_pow_mul_card_weakBooleanIntervalsOfRank (n + 2) (k + 1)
        _ = (n + 2) * ((n + 1)! * (n + 1 - (k + 1)).choose (k + 1)) +
              (n + 2) * (n + 1) * (n ! * (n - k).choose k) := by
            rw [Nat.factorial_succ (n + 1), Nat.factorial_succ n, hpas]; ring
        _ = (n + 2) * (2 ^ (k + 1) * (weakBooleanIntervalsOfRank (n + 1) (k + 1)).card) +
              (2 * (n + 2).choose 2) * (2 ^ k * (weakBooleanIntervalsOfRank n k).card) := by
            rw [two_pow_mul_card_weakBooleanIntervalsOfRank (n + 1) (k + 1),
              two_pow_mul_card_weakBooleanIntervalsOfRank n k, h2]
        _ = 2 ^ (k + 1) * ((n + 2) * (weakBooleanIntervalsOfRank (n + 1) (k + 1)).card +
              (n + 2).choose 2 * (weakBooleanIntervalsOfRank n k).card) := by
            rw [pow_succ']; ring
    exact Nat.mul_left_cancel (pow_pos (by decide : 0 < 2) (k + 1)) hmul
  · have hlt2 : n + 2 < 2 * (k + 1) := by omega
    have hlt1 : n + 1 < 2 * (k + 1) := by omega
    have hlt0 : n < 2 * k := by omega
    rw [card_weakBooleanIntervalsOfRank_eq_zero_of_lt hlt2,
      card_weakBooleanIntervalsOfRank_eq_zero_of_lt hlt1,
      card_weakBooleanIntervalsOfRank_eq_zero_of_lt hlt0, mul_zero, mul_zero, add_zero]

private lemma card_weakBooleanIntervals_eq_sum_range_of_lt {n M : ℕ} (hM : n / 2 < M) :
    (weakBooleanIntervals n).card =
      ∑ k ∈ Finset.range M, (weakBooleanIntervalsOfRank n k).card := by
  rw [card_weakBooleanIntervals_eq_sum_rank]
  have hsub : Finset.range (n / 2 + 1) ⊆ Finset.range M := Finset.range_mono (by omega)
  refine Finset.sum_subset hsub fun k hk hnot ↦ ?_
  rw [Finset.mem_range] at hnot
  exact card_weakBooleanIntervalsOfRank_eq_zero_of_lt (by omega)

/-- Number of unit Fubini rankings of length `0`: `(unitFubiniRankings 0).card = 1`. -/
theorem card_unitFubiniRankings_zero : (unitFubiniRankings 0).card = 1 := by
  rw [← card_weakBooleanIntervals_eq_card_unitFubiniRankings,
    card_weakBooleanIntervals_eq_sum_rank, show 0 / 2 + 1 = 1 from rfl, Finset.sum_range_one,
    card_weakBooleanIntervalsOfRank_zero, Nat.factorial_zero]

/-- Number of unit Fubini rankings of length `1`: `(unitFubiniRankings 1).card = 1`. -/
theorem card_unitFubiniRankings_one : (unitFubiniRankings 1).card = 1 := by
  rw [← card_weakBooleanIntervals_eq_card_unitFubiniRankings,
    card_weakBooleanIntervals_eq_sum_rank, show 1 / 2 + 1 = 1 from rfl, Finset.sum_range_one,
    card_weakBooleanIntervalsOfRank_zero, Nat.factorial_one]

/-- Number of unit Fubini rankings of length `2`: `(unitFubiniRankings 2).card = 3`. -/
theorem card_unitFubiniRankings_two : (unitFubiniRankings 2).card = 3 := by
  rw [← card_weakBooleanIntervals_eq_card_unitFubiniRankings,
    card_weakBooleanIntervals_eq_sum_rank, show 2 / 2 + 1 = 2 from rfl, Finset.sum_range_succ,
    Finset.sum_range_one, card_weakBooleanIntervalsOfRank_zero, card_weakBooleanIntervalsOfRank_one]
  decide

/-- Total number of Boolean intervals in `W(S_0)`: `(weakBooleanIntervals 0).card = 1`. -/
theorem card_weakBooleanIntervals_zero : (weakBooleanIntervals 0).card = 1 :=
  (card_weakBooleanIntervals_eq_card_unitFubiniRankings 0).trans card_unitFubiniRankings_zero

/-- Total number of Boolean intervals in `W(S_1)`: `(weakBooleanIntervals 1).card = 1`. -/
theorem card_weakBooleanIntervals_one : (weakBooleanIntervals 1).card = 1 :=
  (card_weakBooleanIntervals_eq_card_unitFubiniRankings 1).trans card_unitFubiniRankings_one

/-- Total number of Boolean intervals in `W(S_2)`: `(weakBooleanIntervals 2).card = 3`. -/
theorem card_weakBooleanIntervals_two : (weakBooleanIntervals 2).card = 3 :=
  (card_weakBooleanIntervals_eq_card_unitFubiniRankings 2).trans card_unitFubiniRankings_two

/-- Second-order recurrence for Boolean intervals in `W(S_n)` (shift-by-2 form valid for all
`n : ℕ`). -/
theorem card_weakBooleanIntervals_succ_succ (n : ℕ) :
    (weakBooleanIntervals (n + 2)).card =
      (n + 2) * (weakBooleanIntervals (n + 1)).card +
        (n + 2).choose 2 * (weakBooleanIntervals n).card := by
  let M := n + 2
  rw [card_weakBooleanIntervals_eq_sum_range_of_lt (M := M + 1) (by omega),
    card_weakBooleanIntervals_eq_sum_range_of_lt (M := M + 1) (by omega),
    card_weakBooleanIntervals_eq_sum_range_of_lt (M := M) (by omega)]
  rw [Finset.sum_range_succ', Finset.sum_range_succ' (n := M)]
  simp_rw [rank_count_recurrence]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    card_weakBooleanIntervalsOfRank_zero, card_weakBooleanIntervalsOfRank_zero,
    Nat.factorial_succ (n + 1)]
  ring

/-- Second-order recurrence for Boolean intervals in `W(S_n)` in `1 ≤ n` form. -/
theorem card_weakBooleanIntervals_succ {n : ℕ} (hn : 1 ≤ n) :
    (weakBooleanIntervals (n + 1)).card =
      (n + 1) * (weakBooleanIntervals n).card +
        (n + 1).choose 2 * (weakBooleanIntervals (n - 1)).card := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa [Nat.add_sub_cancel] using card_weakBooleanIntervals_succ_succ m

/-- Second-order recurrence for unit Fubini rankings (shift-by-2 form valid for all `n : ℕ`). -/
theorem card_unitFubiniRankings_succ_succ (n : ℕ) :
    (unitFubiniRankings (n + 2)).card =
      (n + 2) * (unitFubiniRankings (n + 1)).card +
        (n + 2).choose 2 * (unitFubiniRankings n).card := by
  simp_rw [← card_weakBooleanIntervals_eq_card_unitFubiniRankings]
  exact card_weakBooleanIntervals_succ_succ n

/-- Second-order recurrence for unit Fubini rankings in `1 ≤ n` form. -/
theorem card_unitFubiniRankings_succ {n : ℕ} (hn : 1 ≤ n) :
    (unitFubiniRankings (n + 1)).card =
      (n + 1) * (unitFubiniRankings n).card +
        (n + 1).choose 2 * (unitFubiniRankings (n - 1)).card := by
  simp_rw [← card_weakBooleanIntervals_eq_card_unitFubiniRankings]
  exact card_weakBooleanIntervals_succ hn

/-- Small values of `(unitFubiniRankings n).card` for `1 ≤ n ≤ 7` (OEIS A080599). -/
theorem card_unitFubiniRankings_tab :
    (unitFubiniRankings 1).card = 1 ∧
      (unitFubiniRankings 2).card = 3 ∧
      (unitFubiniRankings 3).card = 12 ∧
      (unitFubiniRankings 4).card = 66 ∧
      (unitFubiniRankings 5).card = 450 ∧
      (unitFubiniRankings 6).card = 3690 ∧
      (unitFubiniRankings 7).card = 35280 := by
  have h1 : (unitFubiniRankings 1).card = 1 := card_unitFubiniRankings_one
  have h2 : (unitFubiniRankings 2).card = 3 := card_unitFubiniRankings_two
  have h3 : (unitFubiniRankings 3).card = 12 := by
    rw [card_unitFubiniRankings_succ_succ 1, h2, h1, show (3 : ℕ).choose 2 = 3 by decide]
  have h4 : (unitFubiniRankings 4).card = 66 := by
    rw [card_unitFubiniRankings_succ_succ 2, h3, h2, show (4 : ℕ).choose 2 = 6 by decide]
  have h5 : (unitFubiniRankings 5).card = 450 := by
    rw [card_unitFubiniRankings_succ_succ 3, h4, h3, show (5 : ℕ).choose 2 = 10 by decide]
  have h6 : (unitFubiniRankings 6).card = 3690 := by
    rw [card_unitFubiniRankings_succ_succ 4, h5, h4, show (6 : ℕ).choose 2 = 15 by decide]
  have h7 : (unitFubiniRankings 7).card = 35280 := by
    rw [card_unitFubiniRankings_succ_succ 5, h6, h5, show (7 : ℕ).choose 2 = 21 by decide]
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

end RecurrenceAndTable

/-! ### Bivariate exponential generating function -/

section GeneratingFunction

/-- Bivariate exponential generating function
$F(x, q) = \sum_{n \ge 0} \sum_{k \ge 0} f(n, k) q^k \frac{x^n}{n!}$ in `MvPowerSeries (Fin 2) K`,
where variable `0` represents `x` and variable `1` represents `q`. -/
noncomputable def weakBooleanBivariateEGF (K : Type*) [Field K] : MvPowerSeries (Fin 2) K :=
  fun d ↦ ((weakBooleanIntervalsOfRank (d 0) (d 1)).card : K) / ((d 0)! : K)

/-- Definitional unfolding of `Papers.arxiv_2306_14734.weakBooleanBivariateEGF`. -/
theorem weakBooleanBivariateEGF_def (K : Type*) [Field K] :
    weakBooleanBivariateEGF K =
      fun d : Fin 2 →₀ ℕ ↦ ((weakBooleanIntervalsOfRank (d 0) (d 1)).card : K) / ((d 0)! : K) :=
  (rfl)

/-- Coefficient extraction for `Papers.arxiv_2306_14734.weakBooleanBivariateEGF`. -/
@[simp]
theorem coeff_weakBooleanBivariateEGF {K : Type*} [Field K] (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (weakBooleanBivariateEGF K) =
      ((weakBooleanIntervalsOfRank (d 0) (d 1)).card : K) / ((d 0)! : K) :=
  (rfl)

/-- Bivariate exponential generating function
$G(x, q) = \sum_{n \ge 0} \sum_{k \ge 0} g(n, k) q^k \frac{x^n}{n!}$ of unit Fubini rankings
indexed by length `n` and tie-rank count `k` (`(Finset.univ.image α).card + k = n`), where
variable `0` represents `x` and variable `1` represents `q`. -/
noncomputable def ufrBivariateEGF (K : Type*) [Field K] : MvPowerSeries (Fin 2) K :=
  fun d ↦ (((unitFubiniRankings (d 0)).filter
    fun α ↦ (Finset.univ.image α).card + d 1 = d 0).card : K) / ((d 0)! : K)

/-- Definitional unfolding of `Papers.arxiv_2306_14734.ufrBivariateEGF`. -/
theorem ufrBivariateEGF_def (K : Type*) [Field K] :
    ufrBivariateEGF K =
      fun d : Fin 2 →₀ ℕ ↦
        (((unitFubiniRankings (d 0)).filter
          fun α ↦ (Finset.univ.image α).card + d 1 = d 0).card : K) / ((d 0)! : K) :=
  (rfl)

/-- Coefficient extraction for `Papers.arxiv_2306_14734.ufrBivariateEGF`. -/
@[simp]
theorem coeff_ufrBivariateEGF {K : Type*} [Field K] (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (ufrBivariateEGF K) =
      (((unitFubiniRankings (d 0)).filter
        fun α ↦ (Finset.univ.image α).card + d 1 = d 0).card : K) / ((d 0)! : K) :=
  (rfl)

/-- The bivariate EGFs of unit Fubini rankings and weak-order Boolean intervals are equal. -/
theorem ufrBivariateEGF_eq_weakBooleanBivariateEGF (K : Type*) [Field K] :
    ufrBivariateEGF K = weakBooleanBivariateEGF K := by
  ext d
  simp only [coeff_ufrBivariateEGF, coeff_weakBooleanBivariateEGF,
    card_ufrRank_eq_card_weakBooleanIntervalsOfRank]

/-- Explicit coefficient formula `\frac{1}{2^k} \binom{n - k}{k}` for `ufrBivariateEGF K` in
characteristic `0`. -/
theorem coeff_ufrBivariateEGF_eq {K : Type*} [Field K] [CharZero K] (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (ufrBivariateEGF K) =
      ((d 0 - d 1).choose (d 1) : K) / (2 : K) ^ (d 1) := by
  rw [ufrBivariateEGF_eq_weakBooleanBivariateEGF, coeff_weakBooleanBivariateEGF,
    card_weakBooleanIntervalsOfRank_cast]
  have hfac : ((d 0)! : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (d 0))
  calc ((d 0)! : K) / (2 : K) ^ (d 1) * ((d 0 - d 1).choose (d 1) : K) / ((d 0)! : K)
      = ((d 0 - d 1).choose (d 1) : K) / (2 : K) ^ (d 1) * (((d 0)! : K) / ((d 0)! : K)) := by
        ring
    _ = ((d 0 - d 1).choose (d 1) : K) / (2 : K) ^ (d 1) := by rw [div_self hfac, mul_one]

private lemma single_zero_le_iff (d : Fin 2 →₀ ℕ) : Finsupp.single (0 : Fin 2) 1 ≤ d ↔ 1 ≤ d 0 := by
  constructor
  · intro h; simpa using h 0
  · intro h i; fin_cases i <;> simp [h]

private lemma single_pair_le_iff (d : Fin 2 →₀ ℕ) :
    Finsupp.single (1 : Fin 2) 1 + Finsupp.single (0 : Fin 2) 2 ≤ d ↔ 2 ≤ d 0 ∧ 1 ≤ d 1 := by
  constructor
  · intro h; exact ⟨by simpa using h 0, by simpa using h 1⟩
  · rintro ⟨h0, h1⟩ i
    fin_cases i
    · simpa using h0
    · simp [h1]

private lemma sub_single_zero_apply (d : Fin 2 →₀ ℕ) :
    (d - Finsupp.single (0 : Fin 2) (1 : ℕ) : Fin 2 →₀ ℕ) 0 = d 0 - 1 ∧
      (d - Finsupp.single (0 : Fin 2) (1 : ℕ) : Fin 2 →₀ ℕ) 1 = d 1 := by
  simp [Finsupp.tsub_apply]

private lemma sub_single_pair_apply (d : Fin 2 →₀ ℕ) :
    (d - (Finsupp.single (1 : Fin 2) (1 : ℕ) + Finsupp.single (0 : Fin 2) (2 : ℕ)) :
        Fin 2 →₀ ℕ) 0 = d 0 - 2 ∧
      (d - (Finsupp.single (1 : Fin 2) (1 : ℕ) + Finsupp.single (0 : Fin 2) (2 : ℕ)) :
        Fin 2 →₀ ℕ) 1 = d 1 - 1 := by
  simp [Finsupp.tsub_apply, Finsupp.add_apply]

/-- Functional identity `G(x, q) = 1 + x G(x, q) + (q / 2) x^2 G(x, q)` for `ufrBivariateEGF K`. -/
theorem ufrBivariateEGF_functional_eq (K : Type*) [Field K] [CharZero K] :
    ufrBivariateEGF K =
      1 + MvPowerSeries.X (0 : Fin 2) * ufrBivariateEGF K +
        MvPowerSeries.C (1 / 2 : K) * MvPowerSeries.X (1 : Fin 2) *
          MvPowerSeries.X (0 : Fin 2) ^ 2 * ufrBivariateEGF K := by
  classical
  ext d
  simp only [map_add]
  have hX0 : MvPowerSeries.X (0 : Fin 2) =
      MvPowerSeries.monomial (Finsupp.single (0 : Fin 2) 1) (1 : K) :=
    MvPowerSeries.X_def (0 : Fin 2)
  have hX12 :
      MvPowerSeries.C (1 / 2 : K) * MvPowerSeries.X (1 : Fin 2) *
          MvPowerSeries.X (0 : Fin 2) ^ 2 =
        MvPowerSeries.monomial
          (Finsupp.single (1 : Fin 2) 1 + Finsupp.single (0 : Fin 2) 2) (1 / 2 : K) := by
    rw [← MvPowerSeries.monomial_zero_eq_C_apply, MvPowerSeries.X_def, MvPowerSeries.X_pow_eq,
      MvPowerSeries.monomial_mul_monomial, zero_add, mul_one,
      MvPowerSeries.monomial_mul_monomial, mul_one]
  rw [hX12, hX0, MvPowerSeries.coeff_one, MvPowerSeries.coeff_monomial_mul,
    MvPowerSeries.coeff_monomial_mul]
  simp_rw [coeff_ufrBivariateEGF_eq]
  have hd0_iff : d = 0 ↔ d 0 = 0 ∧ d 1 = 0 := by
    rw [Finsupp.ext_iff]
    exact ⟨fun h ↦ ⟨h 0, h 1⟩, fun ⟨h0, h1⟩ i ↦ by fin_cases i <;> assumption⟩
  simp only [single_zero_le_iff, single_pair_le_iff, hd0_iff,
    (sub_single_zero_apply d).1, (sub_single_zero_apply d).2,
    (sub_single_pair_apply d).1, (sub_single_pair_apply d).2]
  rcases Nat.eq_zero_or_pos (d 0) with hn0 | hn_pos
  · rcases Nat.eq_zero_or_pos (d 1) with hk0 | hk_pos
    · simp [hn0, hk0]
    · simp [hn0, hk_pos.ne', Nat.choose_eq_zero_of_lt hk_pos]
  · rcases Nat.eq_zero_or_pos (d 1) with hk0 | hk_pos
    · have hnd : 1 ≤ d 0 := hn_pos
      simp [hn_pos.ne', hk0, hnd]
    · obtain ⟨m, hm⟩ : ∃ m, d 0 = m + 1 := Nat.exists_eq_add_of_le' hn_pos
      obtain ⟨r, hr⟩ : ∃ r, d 1 = r + 1 := Nat.exists_eq_add_of_le' hk_pos
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · rw [hm, hr]
        simp
      · obtain ⟨p, rfl⟩ : ∃ p, m = p + 1 := Nat.exists_eq_add_of_le' hm_pos
        have hd0 : d 0 = p + 2 := hm
        rw [hd0, hr]
        split_ifs <;> try (exfalso; first | tauto | omega)
        rw [one_mul, zero_add, show p + 2 - 1 = p + 1 from rfl,
          show p + 2 - 2 = p from rfl, show r + 1 - 1 = r from rfl]
        by_cases hrp : r ≤ p
        · have hpas : (p + 2 - (r + 1)).choose (r + 1) =
              (p + 1 - (r + 1)).choose (r + 1) + (p - r).choose r := by
            rw [show p + 2 - (r + 1) = (p - r) + 1 from by omega,
              show p + 1 - (r + 1) = p - r from by omega, Nat.choose_succ_succ', add_comm]
          rw [hpas, Nat.cast_add, add_div, pow_succ']
          simp only [div_eq_mul_inv, mul_inv]
          ring
        · rw [Nat.choose_eq_zero_of_lt (by omega : p + 2 - (r + 1) < r + 1),
            Nat.choose_eq_zero_of_lt (by omega : p + 1 - (r + 1) < r + 1),
            Nat.choose_eq_zero_of_lt (by omega : p - r < r)]
          simp

/-- Closed-form bivariate exponential generating function of unit Fubini rankings:
$$G(x, q) = \left(1 - x - \frac{q}{2} x^2\right)^{-1}.$$ -/
theorem ufrBivariateEGF_eq_inv (K : Type*) [Field K] [CharZero K] :
    ufrBivariateEGF K =
      (1 - MvPowerSeries.X (0 : Fin 2) -
        MvPowerSeries.C (1 / 2 : K) * MvPowerSeries.X (1 : Fin 2) *
          MvPowerSeries.X (0 : Fin 2) ^ 2)⁻¹ := by
  have hcc : MvPowerSeries.constantCoeff
      (1 - MvPowerSeries.X (0 : Fin 2) -
        MvPowerSeries.C (1 / 2 : K) * MvPowerSeries.X (1 : Fin 2) *
          MvPowerSeries.X (0 : Fin 2) ^ 2) ≠ 0 := by
    simp
  rw [MvPowerSeries.eq_inv_iff_mul_eq_one hcc]
  have hfunc := ufrBivariateEGF_functional_eq K
  calc ufrBivariateEGF K *
        (1 - MvPowerSeries.X 0 -
          MvPowerSeries.C (1 / 2 : K) * MvPowerSeries.X 1 * MvPowerSeries.X 0 ^ 2)
      = ufrBivariateEGF K -
          (MvPowerSeries.X 0 * ufrBivariateEGF K +
            MvPowerSeries.C (1 / 2 : K) * MvPowerSeries.X 1 * MvPowerSeries.X 0 ^ 2 *
              ufrBivariateEGF K) := by ring
    _ = (1 + MvPowerSeries.X 0 * ufrBivariateEGF K +
          MvPowerSeries.C (1 / 2 : K) * MvPowerSeries.X 1 * MvPowerSeries.X 0 ^ 2 *
            ufrBivariateEGF K) -
          (MvPowerSeries.X 0 * ufrBivariateEGF K +
            MvPowerSeries.C (1 / 2 : K) * MvPowerSeries.X 1 * MvPowerSeries.X 0 ^ 2 *
              ufrBivariateEGF K) := by nth_rw 1 [hfunc]
    _ = 1 := by ring

/-- Closed-form bivariate exponential generating function of weak-order Boolean intervals:
$$F(x, q) = \left(1 - x - \frac{q}{2} x^2\right)^{-1}.$$ -/
theorem weakBooleanBivariateEGF_eq_inv (K : Type*) [Field K] [CharZero K] :
    weakBooleanBivariateEGF K =
      (1 - MvPowerSeries.X (0 : Fin 2) -
        MvPowerSeries.C (1 / 2 : K) * MvPowerSeries.X (1 : Fin 2) *
          MvPowerSeries.X (0 : Fin 2) ^ 2)⁻¹ := by
  rw [← ufrBivariateEGF_eq_weakBooleanBivariateEGF]
  exact ufrBivariateEGF_eq_inv K

end GeneratingFunction

end Papers.arxiv_2306_14734
