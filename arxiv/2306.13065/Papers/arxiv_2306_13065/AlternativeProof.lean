module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pamela E. Harris, Jan Kretschmann, J.
   Carlos Martínez Mori, "Lucky Cars and the Quicksort Algorithm", arXiv:2306.13065 (v1),
   https://arxiv.org/abs/2306.13065v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2306_13065.QuicksortAnalysis
public import Papers.arxiv_2306_13065.StratifiedEnumeration

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binomial–Harmonic Alternative Proof of the Main Equality

This module formalizes the binomial identities, half-count equinumerosity corollaries, and
harmonic-sum alternative proof showing `L_n = A_n` for `n ≥ 2`, all proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), independently of the recurrence-based proof.

## Main declarations

* `sum_mul_choose_sub_eq_choose`, `factorial_sub_dvd_mul_factorial`,
  `card_nearlyLuckyNonParking_eq_parking`, `nearlyLuckyCount_eq_double_sum`,
  `nearlyLuckyCount_cast_eq_double_sum`, `two_mul_card_nearlyLuckyNonParking`,
  `two_mul_card_nearlyLuckyParking`, `nearlyLuckyCount_div_two_eq_nonParking`,
  `nearlyLuckyCount_div_two_eq_parking`, `nearlyLuckyCount_cast_div_two`:
  binomial identity (Equation (13)), equinumerosity of the parking and non-parking halves, the
  double-sum formula for `L_n` (Theorem 3, Equation (10)), and the half-count corollaries
  (Corollary 4).
* `sum_Icc_harmonic`, `sum_Icc_div_sub_eq_sum_harmonic`, `nearlyLuckyCount_eq_sum_choose`,
  `nearlyLuckyCount_cast_eq_harmonic_alt`, `nearlyLuckyCount_eq_quicksortTotalComparisons_alt`,
  `card_nearlyLuckyParking_three`, `card_nearlyLuckyNonParking_three`,
  `card_nearlyLuckyParking_four`, `card_nearlyLuckyNonParking_four`:
  harmonic sum identities, Equation (14), direct evaluation showing `L_n = A_n` for `2 ≤ n`, and
  concrete small-case checks at `n = 3` and `n = 4`.

## Source correspondence

* `arxivVersion.tex` (`arXiv:2306.13065v1`, Section 3, lines
  393–488):
  - Theorem 3 (`\label{thm:lucky count}`, Equation 10, lines 398–403):
    `nearlyLuckyCount_eq_double_sum`, `nearlyLuckyCount_cast_eq_double_sum`.
  - Equinumerosity and Corollary 4 (lines 445–457): `card_nearlyLuckyNonParking_eq_parking`,
    `two_mul_card_nearlyLuckyNonParking`, `two_mul_card_nearlyLuckyParking`,
    `nearlyLuckyCount_div_two_eq_nonParking`, `nearlyLuckyCount_div_two_eq_parking`,
    `nearlyLuckyCount_cast_div_two`.
  - Equation (13) (`\label{identity}`, lines 465–469): `sum_mul_choose_sub_eq_choose`.
  - Equation (14) and harmonic calculation (lines 470–487):
    `nearlyLuckyCount_eq_sum_choose`, `sum_Icc_harmonic`, `sum_Icc_div_sub_eq_sum_harmonic`,
    `nearlyLuckyCount_cast_eq_harmonic_alt`, `nearlyLuckyCount_eq_quicksortTotalComparisons_alt`.

## Formalization notes

None for Section 3 of `arXiv:2306.13065v1`.
-/

public section

namespace Papers.arxiv_2306_13065

/-! ### Binomial identities, equinumerosity, and half-count corollaries -/

section BinomialAndCorollary

private theorem sum_sub_mul_choose_sub_eq_mul_choose {n i : ℕ} (hi2 : 2 ≤ i) (hin : i ≤ n) :
    ∑ l ∈ Finset.range i, (i - 1 - l) * (n - l - 1).choose (i - 1 - l) =
      (n - i + 1) * n.choose (i - 2) := by
  let m := n - i
  have hrefl :
      ∑ l ∈ Finset.range i, (i - 1 - l) * (n - l - 1).choose (i - 1 - l) =
        ∑ r ∈ Finset.range i, r * (m + r).choose r := by
    rw [← Finset.sum_range_reflect (fun r ↦ r * (m + r).choose r) i]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hli : l < i := Finset.mem_range.mp hl
    rw [show n - l - 1 = m + (i - 1 - l) by omega]
  have hzero :
      ∑ r ∈ Finset.range i, r * (m + r).choose r =
        ∑ j ∈ Finset.range (i - 1), (j + 1) * (m + 1 + j).choose (j + 1) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ i)
    rw [Nat.add_sub_cancel, Finset.sum_range_succ']
    simp only [Nat.zero_mul, add_zero]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show m + (j + 1) = m + 1 + j by omega]
  have hterm : ∀ j : ℕ,
      (j + 1) * (m + 1 + j).choose (j + 1) = (m + 1) * (j + (m + 1)).choose (m + 1) := fun j ↦ by
    have h1 := Nat.choose_succ_right_eq (m + 1 + j) j
    rw [show m + 1 + j - j = m + 1 by omega] at h1
    have h2 : (m + 1 + j).choose j = (j + (m + 1)).choose (m + 1) := by
      have hsym := Nat.choose_symm (by omega : m + 1 ≤ j + (m + 1))
      rw [Nat.add_sub_cancel] at hsym; rwa [add_comm]
    rw [mul_comm (j + 1), h1, h2, mul_comm]
  rw [hrefl, hzero]
  simp_rw [hterm, ← Finset.mul_sum]
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ i)
  have hi1 : i - 1 = d + 1 := by omega
  rw [hi1, Nat.sum_range_add_choose d (m + 1), show d + (m + 1) + 1 = n by omega,
    show m + 1 + 1 = n - (i - 2) by omega, Nat.choose_symm (by omega : i - 2 ≤ n)]

/-- Binomial identity: `\sum_{l=0}^{i-1} l \binom{n-l-1}{i-l-1} = \binom{n}{i-2}` for
`2 ≤ i ≤ n`. -/
theorem sum_mul_choose_sub_eq_choose {n i : ℕ} (hi2 : 2 ≤ i) (hin : i ≤ n) :
    ∑ l ∈ Finset.range i, l * (n - l - 1).choose (i - l - 1) = n.choose (i - 2) := by
  have hsub := sum_sub_mul_choose_sub_eq_mul_choose hi2 hin
  have hcomb :
      ∑ l ∈ Finset.range i, l * (n - l - 1).choose (i - l - 1) +
        ∑ l ∈ Finset.range i, (i - 1 - l) * (n - l - 1).choose (i - 1 - l) =
        (i - 1) * ∑ l ∈ Finset.range i, (n - l - 1).choose (i - 1 - l) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hli : l < i := Finset.mem_range.mp hl
    rw [show i - l - 1 = i - 1 - l by omega, ← add_mul, show l + (i - 1 - l) = i - 1 by omega]
  have hsum_plain :
      ∑ l ∈ Finset.range i, (n - l - 1).choose (i - 1 - l) = n.choose (i - 1) := by
    let m := n - i
    have hrefl :
        ∑ l ∈ Finset.range i, (n - l - 1).choose (i - 1 - l) =
          ∑ r ∈ Finset.range i, (m + r).choose r := by
      rw [← Finset.sum_range_reflect (fun r ↦ (m + r).choose r) i]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hli : l < i := Finset.mem_range.mp hl
      rw [show n - l - 1 = m + (i - 1 - l) by omega]
    have hswap : ∑ r ∈ Finset.range i, (m + r).choose r =
        ∑ r ∈ Finset.range ((i - 1) + 1), (r + m).choose m := by
      rw [show i - 1 + 1 = i by omega]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hsym := Nat.choose_symm (by omega : m ≤ r + m)
      rw [Nat.add_sub_cancel] at hsym; rw [add_comm m r, ← hsym]
    rw [hrefl, hswap, Nat.sum_range_add_choose (i - 1) m, show i - 1 + m + 1 = n by omega,
      show m + 1 = n - (i - 1) by omega, Nat.choose_symm (by omega : i - 1 ≤ n)]
  have hpas := Nat.choose_succ_right_eq n (i - 2)
  rw [show i - 2 + 1 = i - 1 by omega, show n - (i - 2) = n - i + 2 by omega] at hpas
  rw [hsub, hsum_plain] at hcomb
  have heq : (i - 1) * n.choose (i - 1) = (n - i + 2) * n.choose (i - 2) := by linarith
  rw [heq] at hcomb
  have hsplit : (n - i + 2) * n.choose (i - 2) =
      n.choose (i - 2) + (n - i + 1) * n.choose (i - 2) := by ring
  omega

/-- Exact divisibility `(i - 1 - l)! ∣ (i - 1)! * (n - l - 1)!` when `i ≤ n`. -/
theorem factorial_sub_dvd_mul_factorial {n i l : ℕ} (hin : i ≤ n) :
    (i - 1 - l).factorial ∣ (i - 1).factorial * (n - l - 1).factorial :=
  dvd_mul_of_dvd_right (Nat.factorial_dvd_factorial (by omega)) _

private lemma choose_add_one_self (m : ℕ) : (m + 1).choose m = m + 1 := by
  rw [← Nat.choose_symm (Nat.le_succ m), show m + 1 - m = 1 by omega, Nat.choose_one_right]

private theorem choose_mul_factorial_eq_div_factorial {n i l : ℕ} (hli : l < i) (hin : i ≤ n) :
    (i - 1).choose l * l.factorial * (n - l - 1).choose (i - 1 - l) *
        (i - 1 - l).factorial * (n - i).factorial =
      (i - 1).factorial * (n - l - 1).factorial / (i - 1 - l).factorial := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : l ≤ i - 1)
  have h2 := Nat.choose_mul_factorial_mul_factorial (by omega : i - 1 - l ≤ n - l - 1)
  rw [show n - l - 1 - (i - 1 - l) = n - i by omega] at h2
  refine Nat.eq_div_of_mul_eq_left (Nat.factorial_ne_zero _) ?_
  calc ((i - 1).choose l * l.factorial * (n - l - 1).choose (i - 1 - l) *
          (i - 1 - l).factorial * (n - i).factorial) * (i - 1 - l).factorial
      = ((i - 1).choose l * l.factorial * (i - 1 - l).factorial) *
          ((n - l - 1).choose (i - 1 - l) * (i - 1 - l).factorial * (n - i).factorial) := by ring
    _ = (i - 1).factorial * (n - l - 1).factorial := by rw [h1, h2]

private theorem choose_mul_factorial_eq_mul_choose {n i l : ℕ} (hli : l < i) :
    (i - 1).choose l * l.factorial * (n - l - 1).choose (i - 1 - l) *
        (i - 1 - l).factorial * (n - i).factorial =
      (i - 1).factorial * (n - i).factorial * (n - l - 1).choose (i - 1 - l) := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : l ≤ i - 1)
  calc (i - 1).choose l * l.factorial * (n - l - 1).choose (i - 1 - l) *
        (i - 1 - l).factorial * (n - i).factorial
      = ((i - 1).choose l * l.factorial * (i - 1 - l).factorial) *
          (n - i).factorial * (n - l - 1).choose (i - 1 - l) := by ring
    _ = (i - 1).factorial * (n - i).factorial * (n - l - 1).choose (i - 1 - l) := by rw [h1]

/-- The non-parking and parking subsets of `nearlyLuckyPrefs n` have equal cardinality. -/
theorem card_nearlyLuckyNonParking_eq_parking (n : ℕ) :
    (nearlyLuckyNonParking n).card = (nearlyLuckyParking n).card := by
  rcases lt_or_ge n 2 with hn | hn
  · rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl <;> simp
  · rw [card_nearlyLuckyNonParking_sum hn, card_nearlyLuckyParking_sum hn]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi2 : 2 ≤ i := (Finset.mem_Icc.mp hi).1
    have hin : i ≤ n := (Finset.mem_Icc.mp hi).2
    have hsplit : Finset.range i = insert 0 (Finset.Icc 1 (i - 1)) := by
      ext l; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    have hL :
        ∑ l ∈ Finset.Icc 1 (i - 1),
          l * (i - 1).choose l * l.factorial * (n - l - 1).choose (i - 1 - l) *
            (i - 1 - l).factorial * (n - i + 1).choose (n - i) * (n - i).factorial =
          (n - i + 1) * (i - 1).factorial * (n - i).factorial * n.choose (i - 2) := by
      have hpad :
          ∑ l ∈ Finset.Icc 1 (i - 1),
            l * (i - 1).choose l * l.factorial * (n - l - 1).choose (i - 1 - l) *
              (i - 1 - l).factorial * (n - i + 1).choose (n - i) * (n - i).factorial =
            ∑ l ∈ Finset.range i,
              l * (i - 1).choose l * l.factorial * (n - l - 1).choose (i - 1 - l) *
                (i - 1 - l).factorial * (n - i + 1).choose (n - i) * (n - i).factorial := by
        rw [hsplit, Finset.sum_insert (by simp)]; simp
      have hterm :
          ∀ l ∈ Finset.range i,
            l * (i - 1).choose l * l.factorial * (n - l - 1).choose (i - 1 - l) *
                (i - 1 - l).factorial * (n - i + 1).choose (n - i) * (n - i).factorial =
              ((n - i + 1) * (i - 1).factorial * (n - i).factorial) *
                (l * (n - l - 1).choose (i - l - 1)) := fun l hl ↦ by
        have hli : l < i := Finset.mem_range.mp hl
        have hmul := choose_mul_factorial_eq_mul_choose (n := n) hli
        rw [choose_add_one_self, show i - l - 1 = i - 1 - l by omega]
        rw [show l * (i - 1).choose l * l.factorial * (n - l - 1).choose (i - 1 - l) *
            (i - 1 - l).factorial * (n - i + 1) * (n - i).factorial =
          l * (n - i + 1) * ((i - 1).choose l * l.factorial * (n - l - 1).choose (i - 1 - l) *
            (i - 1 - l).factorial * (n - i).factorial) by ring, hmul]; ring
      rw [hpad, Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_mul_choose_sub_eq_choose hi2 hin]
    have hR :
        ∑ l ∈ Finset.range i,
          (i - 1 - l) * (i - 1).choose l * l.factorial * (n - l - 1).choose (i - 1 - l) *
            (i - 1 - l).factorial * (n - i).factorial =
          (n - i + 1) * (i - 1).factorial * (n - i).factorial * n.choose (i - 2) := by
      have hterm :
          ∀ l ∈ Finset.range i,
            (i - 1 - l) * (i - 1).choose l * l.factorial * (n - l - 1).choose (i - 1 - l) *
                (i - 1 - l).factorial * (n - i).factorial =
              ((i - 1).factorial * (n - i).factorial) *
                ((i - 1 - l) * (n - l - 1).choose (i - 1 - l)) := fun l hl ↦ by
        have hli : l < i := Finset.mem_range.mp hl
        have hmul := choose_mul_factorial_eq_mul_choose (n := n) hli
        rw [show (i - 1 - l) * (i - 1).choose l * l.factorial * (n - l - 1).choose (i - 1 - l) *
            (i - 1 - l).factorial * (n - i).factorial =
          (i - 1 - l) * ((i - 1).choose l * l.factorial * (n - l - 1).choose (i - 1 - l) *
            (i - 1 - l).factorial * (n - i).factorial) by ring, hmul]; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
        sum_sub_mul_choose_sub_eq_mul_choose hi2 hin]; ring
    exact hL.trans hR.symm

/-- Combinatorial double-sum formula for `nearlyLuckyCount n` when `2 ≤ n`. -/
theorem nearlyLuckyCount_eq_double_sum {n : ℕ} (hn : 2 ≤ n) :
    nearlyLuckyCount n =
      2 * ∑ i ∈ Finset.Icc 2 n, ∑ l ∈ Finset.range i,
        l * (n - i + 1) * ((i - 1).factorial * (n - l - 1).factorial / (i - 1 - l).factorial) := by
  rw [nearlyLuckyCount_eq_nonParking_add_parking, ← card_nearlyLuckyNonParking_eq_parking n,
    ← two_mul, card_nearlyLuckyNonParking_sum hn]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hin : i ≤ n := (Finset.mem_Icc.mp hi).2
  have hi2 : 2 ≤ i := (Finset.mem_Icc.mp hi).1
  have hsplit : Finset.range i = insert 0 (Finset.Icc 1 (i - 1)) := by
    ext l; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  simp only [Nat.zero_mul, zero_add]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hli : l < i := by have := (Finset.mem_Icc.mp hl).2; omega
  have hdiv := choose_mul_factorial_eq_div_factorial hli hin
  rw [choose_add_one_self, show l * (i - 1).choose l * l.factorial *
      (n - l - 1).choose (i - 1 - l) * (i - 1 - l).factorial * (n - i + 1) * (n - i).factorial =
    l * (n - i + 1) * ((i - 1).choose l * l.factorial * (n - l - 1).choose (i - 1 - l) *
      (i - 1 - l).factorial * (n - i).factorial) by ring, hdiv]

/-- Rational double-sum formula for `(nearlyLuckyCount n : ℚ)` when `2 ≤ n`. -/
theorem nearlyLuckyCount_cast_eq_double_sum {n : ℕ} (hn : 2 ≤ n) :
    (nearlyLuckyCount n : ℚ) =
      2 * ∑ i ∈ Finset.Icc 2 n, ∑ l ∈ Finset.range i,
        (l : ℚ) * ((n - i + 1 : ℕ) : ℚ) *
          (((i - 1).factorial : ℚ) * ((n - l - 1).factorial : ℚ) /
            ((i - 1 - l).factorial : ℚ)) := by
  rw [nearlyLuckyCount_eq_double_sum hn]
  push_cast; congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hin : i ≤ n := (Finset.mem_Icc.mp hi).2
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hdvd := factorial_sub_dvd_mul_factorial (l := l) hin
  have hne : ((i - 1 - l).factorial : ℚ) ≠ 0 := by positivity
  have hdiv_cast :
      (((i - 1).factorial * (n - l - 1).factorial / (i - 1 - l).factorial : ℕ) : ℚ) =
        ((i - 1).factorial : ℚ) * ((n - l - 1).factorial : ℚ) /
          ((i - 1 - l).factorial : ℚ) := by
    have hmul :
        (((i - 1).factorial * (n - l - 1).factorial / (i - 1 - l).factorial : ℕ) : ℚ) *
            ((i - 1 - l).factorial : ℚ) =
          ((i - 1).factorial : ℚ) * ((n - l - 1).factorial : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    exact (eq_div_iff hne).mpr hmul
  rw [hdiv_cast]

/-- Twice the non-parking half equals `nearlyLuckyCount n`. -/
theorem two_mul_card_nearlyLuckyNonParking (n : ℕ) :
    2 * (nearlyLuckyNonParking n).card = nearlyLuckyCount n := by
  rw [nearlyLuckyCount_eq_nonParking_add_parking,
    ← card_nearlyLuckyNonParking_eq_parking n, two_mul]

/-- Twice the parking half equals `nearlyLuckyCount n`. -/
theorem two_mul_card_nearlyLuckyParking (n : ℕ) :
    2 * (nearlyLuckyParking n).card = nearlyLuckyCount n := by
  rw [← card_nearlyLuckyNonParking_eq_parking n, two_mul_card_nearlyLuckyNonParking]

/-- Half of `nearlyLuckyCount n` equals `(nearlyLuckyNonParking n).card`. -/
theorem nearlyLuckyCount_div_two_eq_nonParking (n : ℕ) :
    nearlyLuckyCount n / 2 = (nearlyLuckyNonParking n).card := by
  rw [← two_mul_card_nearlyLuckyNonParking n, Nat.mul_div_right _ Nat.zero_lt_two]

/-- Half of `nearlyLuckyCount n` equals `(nearlyLuckyParking n).card`. -/
theorem nearlyLuckyCount_div_two_eq_parking (n : ℕ) :
    nearlyLuckyCount n / 2 = (nearlyLuckyParking n).card := by
  rw [← two_mul_card_nearlyLuckyParking n, Nat.mul_div_right _ Nat.zero_lt_two]

/-- In `ℚ`, `(nearlyLuckyCount n : ℚ) / 2` equals both the non-parking and parking half counts. -/
theorem nearlyLuckyCount_cast_div_two (n : ℕ) :
    (nearlyLuckyCount n : ℚ) / 2 = ((nearlyLuckyNonParking n).card : ℚ) ∧
      (nearlyLuckyCount n : ℚ) / 2 = ((nearlyLuckyParking n).card : ℚ) := by
  have h1 : (2 : ℚ) * ((nearlyLuckyNonParking n).card : ℚ) = (nearlyLuckyCount n : ℚ) := by
    exact_mod_cast two_mul_card_nearlyLuckyNonParking n
  have h2 : (2 : ℚ) * ((nearlyLuckyParking n).card : ℚ) = (nearlyLuckyCount n : ℚ) := by
    exact_mod_cast two_mul_card_nearlyLuckyParking n
  exact ⟨by linarith, by linarith⟩

end BinomialAndCorollary

/-! ### Harmonic sum identities and independent proof of the main equality -/

section HarmonicAlternativeProof

/-- Sum of the first `n` harmonic numbers: `\sum_{k=1}^n H_k = (n + 1) H_n - n`. -/
theorem sum_Icc_harmonic (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, harmonic k = ((n : ℚ) + 1) * harmonic n - (n : ℚ) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_succ_top (by omega : 1 ≤ m + 1),
      Finset.Ico_add_one_right_eq_Icc, ih, harmonic_succ]
    have hm1 : ((m : ℚ) + 1) ≠ 0 := by positivity
    push_cast; field_simp; ring

/-- Harmonic rearrangement identity:
`\sum_{i=1}^n i / (n + 1 - i) = \sum_{k=1}^n H_k`. -/
theorem sum_Icc_div_sub_eq_sum_harmonic (n : ℕ) :
    ∑ i ∈ Finset.Icc 1 n, (i : ℚ) / ((n + 1 - i : ℕ) : ℚ) =
      ∑ k ∈ Finset.Icc 1 n, harmonic k := by
  have hrefl :
      ∑ i ∈ Finset.Icc 1 n, (i : ℚ) / ((n + 1 - i : ℕ) : ℚ) =
        ∑ j ∈ Finset.Icc 1 n, ((n + 1 - j : ℕ) : ℚ) / (j : ℚ) := by
    have h1 := Finset.sum_Ico_reflect (fun j ↦ (j : ℚ) / ((n + 1 - j : ℕ) : ℚ)) 1
      (Nat.le_succ (n + 1))
    rw [show n + 1 + 1 - (n + 1) = 1 by omega, show n + 1 + 1 - 1 = n + 1 by omega] at h1
    rw [← Finset.Ico_add_one_right_eq_Icc, ← h1]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjn : j ≤ n := by have := (Finset.mem_Ico.mp hj).2; omega
    rw [show n + 1 - (n + 1 - j) = j by omega]
  rw [hrefl]; clear hrefl
  have hharm : ∀ m : ℕ, harmonic m = ∑ j ∈ Finset.Icc 1 m, (j : ℚ)⁻¹ := fun m ↦ by
    induction m with
    | zero => simp
    | succ k ih =>
      rw [harmonic_succ, ih]
      conv_rhs =>
        rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_succ_top (by omega : 1 ≤ k + 1),
          Finset.Ico_add_one_right_eq_Icc]
  induction n with
  | zero => simp
  | succ m ih =>
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_succ_top (by omega : 1 ≤ m + 1),
      Finset.Ico_add_one_right_eq_Icc]
    have htop : ((m + 1 + 1 - (m + 1) : ℕ) : ℚ) / ((m + 1 : ℕ) : ℚ) =
        ((m + 1 : ℕ) : ℚ)⁻¹ := by
      rw [show m + 1 + 1 - (m + 1) = 1 by omega]; simp [one_div]
    have hsplit :
        ∑ j ∈ Finset.Icc 1 m, ((m + 1 + 1 - j : ℕ) : ℚ) / (j : ℚ) =
          ∑ j ∈ Finset.Icc 1 m, (((m + 1 - j : ℕ) : ℚ) / (j : ℚ) + (j : ℚ)⁻¹) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hjm : j ≤ m := (Finset.mem_Icc.mp hj).2
      have hj0 : (j : ℚ) ≠ 0 := by positivity
      rw [show m + 1 + 1 - j = (m + 1 - j) + 1 by omega]; push_cast; field_simp
    have hinv_succ :
        ∑ j ∈ Finset.Icc 1 (m + 1), (j : ℚ)⁻¹ =
          (∑ j ∈ Finset.Icc 1 m, (j : ℚ)⁻¹) + ((m + 1 : ℕ) : ℚ)⁻¹ := by
      rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_succ_top (by omega : 1 ≤ m + 1),
        Finset.Ico_add_one_right_eq_Icc]
    conv_rhs =>
      rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ m + 1), Finset.Ico_add_one_right_eq_Icc]
    rw [htop, hsplit, Finset.sum_add_distrib, ih, hharm (m + 1), hinv_succ]
    ring

/-- Simplified single-sum binomial formula for `nearlyLuckyCount n` when `2 ≤ n`. -/
theorem nearlyLuckyCount_eq_sum_choose {n : ℕ} (hn : 2 ≤ n) :
    nearlyLuckyCount n =
      2 * ∑ i ∈ Finset.Icc 2 n,
        (n - i + 1) * (i - 1).factorial * (n - i).factorial * n.choose (i - 2) := by
  rw [nearlyLuckyCount_eq_double_sum hn]; congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi2 : 2 ≤ i := (Finset.mem_Icc.mp hi).1
  have hin : i ≤ n := (Finset.mem_Icc.mp hi).2
  have hterm :
      ∀ l ∈ Finset.range i,
        l * (n - i + 1) * ((i - 1).factorial * (n - l - 1).factorial / (i - 1 - l).factorial) =
          ((n - i + 1) * (i - 1).factorial * (n - i).factorial) *
            (l * (n - l - 1).choose (i - l - 1)) := fun l hl ↦ by
    have hli : l < i := Finset.mem_range.mp hl
    have h2 : (n - l - 1).choose (i - 1 - l) * (i - 1 - l).factorial * (n - i).factorial =
        (n - l - 1).factorial := by
      have hsub := Nat.choose_mul_factorial_mul_factorial (by omega : i - 1 - l ≤ n - l - 1)
      rwa [show n - l - 1 - (i - 1 - l) = n - i by omega] at hsub
    have hdiv : (i - 1).factorial * (n - l - 1).factorial / (i - 1 - l).factorial =
        (i - 1).factorial * (n - i).factorial * (n - l - 1).choose (i - 1 - l) := by
      refine (Nat.eq_div_of_mul_eq_left (Nat.factorial_ne_zero _) ?_).symm
      calc ((i - 1).factorial * (n - i).factorial * (n - l - 1).choose (i - 1 - l)) *
            (i - 1 - l).factorial
          = (i - 1).factorial * ((n - l - 1).choose (i - 1 - l) * (i - 1 - l).factorial *
              (n - i).factorial) := by ring
        _ = (i - 1).factorial * (n - l - 1).factorial := by rw [h2]
    rw [hdiv, show i - l - 1 = i - 1 - l by omega]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_mul_choose_sub_eq_choose hi2 hin]

/-- Harmonic closed form for `(nearlyLuckyCount n : ℚ)` proved directly from the binomial
double-sum enumeration for `2 ≤ n`. -/
theorem nearlyLuckyCount_cast_eq_harmonic_alt {n : ℕ} (hn : 2 ≤ n) :
    (nearlyLuckyCount n : ℚ) =
      (n.factorial : ℚ) * (2 * ((n : ℚ) + 1) * harmonic n - 4 * (n : ℚ)) := by
  rw [nearlyLuckyCount_eq_sum_choose hn]; push_cast
  have hterm :
      ∀ i ∈ Finset.Icc 2 n,
        (((n - i : ℕ) : ℚ) + 1) * ((i - 1).factorial : ℚ) * ((n - i).factorial : ℚ) *
            (n.choose (i - 2) : ℚ) =
          (n.factorial : ℚ) * (((i - 1 : ℕ) : ℚ) / ((n - i + 2 : ℕ) : ℚ)) := fun i hi ↦ by
    have hi2 : 2 ≤ i := (Finset.mem_Icc.mp hi).1
    have hin : i ≤ n := (Finset.mem_Icc.mp hi).2
    have hch :
        (n.choose (i - 2) : ℚ) * ((i - 2).factorial : ℚ) * ((n - (i - 2)).factorial : ℚ) =
          (n.factorial : ℚ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : i - 2 ≤ n)
    have hf1 : ((i - 1).factorial : ℚ) = ((i - 1 : ℕ) : ℚ) * ((i - 2).factorial : ℚ) := by
      have hnat : (i - 1).factorial = (i - 1) * (i - 2).factorial := by
        rw [show i - 1 = (i - 2) + 1 by omega, Nat.factorial_succ]
      exact_mod_cast hnat
    have hf2 :
        ((n - (i - 2)).factorial : ℚ) =
          ((n - i + 2 : ℕ) : ℚ) * (((n - i : ℕ) : ℚ) + 1) * ((n - i).factorial : ℚ) := by
      have hnat : (n - (i - 2)).factorial = (n - i + 2) * (n - i + 1) * (n - i).factorial := by
        rw [show n - (i - 2) = (n - i + 1) + 1 by omega, Nat.factorial_succ,
          show n - i + 1 = (n - i) + 1 by omega, Nat.factorial_succ,
          show n - i + 1 + 1 = n - i + 2 by omega]; ring
      have hq : ((n - (i - 2)).factorial : ℚ) =
          ((n - i + 2 : ℕ) : ℚ) * ((n - i + 1 : ℕ) : ℚ) * ((n - i).factorial : ℚ) := by
        exact_mod_cast hnat
      rwa [show ((n - i + 1 : ℕ) : ℚ) = ((n - i : ℕ) : ℚ) + 1 by push_cast; rfl] at hq
    have hden : ((n - i + 2 : ℕ) : ℚ) ≠ 0 := by positivity
    have hf_ne1 : ((i - 2).factorial : ℚ) ≠ 0 := by positivity
    have hf_ne2 : (((n - i : ℕ) : ℚ) + 1) ≠ 0 := by positivity
    have hf_ne3 : ((n - i).factorial : ℚ) ≠ 0 := by positivity
    rw [← hch, hf1, hf2]; field_simp
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hshift :
      ∑ i ∈ Finset.Icc 2 n, ((i - 1 : ℕ) : ℚ) / ((n - i + 2 : ℕ) : ℚ) =
        ∑ j ∈ Finset.Icc 1 (n - 1), (j : ℚ) / ((n + 1 - j : ℕ) : ℚ) := by
    rw [← Finset.Ico_add_one_right_eq_Icc, ← Finset.Ico_add_one_right_eq_Icc,
      show n - 1 + 1 = n by omega, show 2 = 1 + 1 by rfl,
      ← Finset.sum_Ico_add' (fun i ↦ ((i - 1 : ℕ) : ℚ) / ((n - i + 2 : ℕ) : ℚ)) 1 n 1]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
    have hjn : j < n := (Finset.mem_Ico.mp hj).2
    rw [Nat.add_sub_cancel, show n - (j + 1) + 2 = n + 1 - j by omega]
  have htop :
      ∑ j ∈ Finset.Icc 1 (n - 1), (j : ℚ) / ((n + 1 - j : ℕ) : ℚ) =
        (∑ j ∈ Finset.Icc 1 n, (j : ℚ) / ((n + 1 - j : ℕ) : ℚ)) - (n : ℚ) := by
    have hsplit :
        ∑ j ∈ Finset.Icc 1 n, (j : ℚ) / ((n + 1 - j : ℕ) : ℚ) =
          ∑ j ∈ Finset.Icc 1 (n - 1), (j : ℚ) / ((n + 1 - j : ℕ) : ℚ) + (n : ℚ) := by
      rw [← Finset.Ico_add_one_right_eq_Icc, show n + 1 = (n - 1 + 1) + 1 by omega,
        Finset.sum_Ico_succ_top (by omega : 1 ≤ n - 1 + 1), Finset.Ico_add_one_right_eq_Icc,
        show n - 1 + 1 = n by omega, show n + 1 - n = 1 by omega]
      simp
    linarith
  rw [hshift, htop, sum_Icc_div_sub_eq_sum_harmonic, sum_Icc_harmonic]; ring

/-- Alternative proof of the main theorem: for every `n ≥ 2`, the number of preference lists of
length `n` with `n - 1` lucky cars equals the total number of comparisons made by Quicksort over
all `n!` permutations. -/
theorem nearlyLuckyCount_eq_quicksortTotalComparisons_alt {n : ℕ} (hn : 2 ≤ n) :
    nearlyLuckyCount n = quicksortTotalComparisons n := by
  have hq : (nearlyLuckyCount n : ℚ) = (quicksortTotalComparisons n : ℚ) := by
    rw [nearlyLuckyCount_cast_eq_harmonic_alt hn, quicksortTotalComparisons_cast_eq_harmonic]
  exact_mod_cast hq

/-- Small-case check at `n = 3`: there are `8` parking functions of length `3` with `2` lucky
cars. -/
theorem card_nearlyLuckyParking_three : (nearlyLuckyParking 3).card = 8 := by
  have h := two_mul_card_nearlyLuckyParking 3
  rw [nearlyLuckyCount_eq_quicksortTotalComparisons_alt (by omega), quicksortTotalComparisons_three]
    at h
  omega

/-- Small-case check at `n = 3`: there are `8` non-parking preference lists of length `3` with `2`
lucky cars. -/
theorem card_nearlyLuckyNonParking_three : (nearlyLuckyNonParking 3).card = 8 := by
  rw [card_nearlyLuckyNonParking_eq_parking, card_nearlyLuckyParking_three]

/-- Small-case check at `n = 4`: there are `58` parking functions of length `4` with `3` lucky
cars. -/
theorem card_nearlyLuckyParking_four : (nearlyLuckyParking 4).card = 58 := by
  have h := two_mul_card_nearlyLuckyParking 4
  rw [nearlyLuckyCount_eq_quicksortTotalComparisons_alt (by omega), quicksortTotalComparisons_four]
    at h
  omega

/-- Small-case check at `n = 4`: there are `58` non-parking preference lists of length `4` with `3`
lucky cars. -/
theorem card_nearlyLuckyNonParking_four : (nearlyLuckyNonParking 4).card = 58 := by
  rw [card_nearlyLuckyNonParking_eq_parking, card_nearlyLuckyParking_four]

end HarmonicAlternativeProof

end Papers.arxiv_2306_13065
