module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Shallit, "Proof of a conjecture of
   Krawchuk and Rampersad", arXiv:2301.11473v1, https://arxiv.org/abs/2301.11473v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2301_11473.Defs

import «Papers».arxiv_2301_11473.AutomataInvariant
import «Papers».arxiv_2301_11473.ClosedForms
import «Papers».arxiv_2301_11473.ThueMorseCyclic
import Mathlib.Tactic

/-!
# Preliminary Results on Thue–Morse Cyclic Complexity (Table 1 and Proposition 1)

This module transfers Table 1, Proposition 1 (Eqs. `(2k)` through `(12km3)`), the counterexamples
and refutation for the un-repaired Eq. `(2km7)` (`k = 3, 4`), and the value sets of `a₀` from the
recurrence `cRec` (`ClosedForms`, `AutomataInvariant`) to the true cyclic complexity `c` of
`TauCeti.thueMorse` via `c_eq_cRec` (`ThueMorseCyclic`).

All results are proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2301.11473».table1Values`, `table1Values_def`, `table1Values_length`,
  `c_table1`, `c_table1_getElem`
* `Papers.«arxiv-2301.11473».c_two_pow`, `c_two_pow_add_three`, `c_two_pow_add_one`,
  `c_two_pow_sub_three`, `c_two_pow_sub_one`, `c_two_pow_sub_five`, `c_two_pow_sub_seven`,
  `c_twelve_mul_two_pow_sub_three`, `proposition_one`
* `Papers.«arxiv-2301.11473».c_two_pow_sub_seven_counterexample_three`,
  `c_two_pow_sub_seven_counterexample_four`, `not_c_two_pow_sub_seven_ge_three`
* `Papers.«arxiv-2301.11473».a₀_mem_range_all`, `a₀_mem_range_ge_three`

## Source correspondence

Corresponds to Section 1–2 preliminary statements in `kraw4.tex`
(`arXiv:2301.11473`):
* Table 1 (`kraw4.tex:127-137`): `table1Values`, `c_table1`, `c_table1_getElem`
* Proposition 1 (`kraw4.tex:162-185`): `c_two_pow` (`2k`), `c_two_pow_add_three` (`2k3`),
  `c_two_pow_add_one` (`2k1`), `c_two_pow_sub_three` (`2km3`), `c_two_pow_sub_one` (`2km1`),
  `c_two_pow_sub_five` (`2km5`), `c_two_pow_sub_seven` (`2km7`),
  `c_twelve_mul_two_pow_sub_three` (`12km3`), and `proposition_one`
* Lemma 2 proof range of `a₀` (`kraw4.tex:297-298`): `a₀_mem_range_all`, `a₀_mem_range_ge_three`
-/

public section

namespace Papers.arxiv_2301_11473

/-! ### Table 1 (`0 ≤ n < 20`) -/

/-- The 20 initial values of `c n` (`0 ≤ n < 20`) listed in Table 1 (`kraw4.tex:127-137`). -/
def table1Values : List ℕ :=
  [1, 2, 3, 2, 4, 4, 6, 8, 12, 8, 12, 16, 14, 18, 18, 18, 28, 20, 20, 28]

/-- Defining equation for `table1Values`. -/
theorem table1Values_def :
    table1Values =
      [1, 2, 3, 2, 4, 4, 6, 8, 12, 8, 12, 16, 14, 18, 18, 18, 28, 20, 20, 28] := by
  rfl

/-- Length of `table1Values`. -/
@[simp]
theorem table1Values_length : table1Values.length = 20 := by
  rw [table1Values_def]
  rfl

/-- Verification of Table 1 (`kraw4.tex:127-137`): `(List.range 20).map c = table1Values`. -/
theorem c_table1 : (List.range 20).map c = table1Values := by
  rw [table1Values_def, List.map_congr_left (fun n _ ↦ c_eq_cRec n)]
  decide

/-- Elementwise verification of Table 1 (`kraw4.tex:127-137`): `c n = table1Values[n]` for
`n < 20`. -/
theorem c_table1_getElem {n : ℕ} (hn : n < 20) :
    c n = table1Values[n]'(by simp; omega) := by
  have hget : ((List.range 20).map c)[n]'(by simp; omega) =
      table1Values[n]'(by simp; omega) := by
    congr 1
    exact c_table1
  simpa using hget

/-! ### Proposition 1 on `c` -/

/-- Closed form `c (2 ^ k) = 2 ^ (k + 1) - 4` for `k ≥ 2`, corresponding to Eq. `(2k)`
(`kraw4.tex:165`). -/
theorem c_two_pow {k : ℕ} (hk : 2 ≤ k) : c (2 ^ k) = 2 ^ (k + 1) - 4 := by
  rw [c_eq_cRec, cRec_two_pow hk]

/-- Closed form for `c (2 ^ k + 3)` (`k ≥ 2`), corresponding to Eq. `(2k3)`
(`kraw4.tex:166`). -/
theorem c_two_pow_add_three {k : ℕ} (hk : 2 ≤ k) :
    (c (2 ^ k + 3) : ℚ) = (5 / 3) * (2 : ℚ) ^ k - (2 / 3) * (-1 : ℚ) ^ k + 2 := by
  rw [c_eq_cRec, cRec_two_pow_add_three hk]

/-- Closed form for `c (2 ^ k + 1)` (`k ≥ 2`), corresponding to Eq. `(2k1)`
(`kraw4.tex:168`). -/
theorem c_two_pow_add_one {k : ℕ} (hk : 2 ≤ k) :
    (c (2 ^ k + 1) : ℚ) = (4 / 3) * (2 : ℚ) ^ k + (2 / 3) * (-1 : ℚ) ^ k - 2 := by
  rw [c_eq_cRec, cRec_two_pow_add_one hk]

/-- Closed form for `c (2 ^ k - 3)` (`k ≥ 5`), corresponding to Eq. `(2km3)`
(`kraw4.tex:170`). -/
theorem c_two_pow_sub_three {k : ℕ} (hk : 5 ≤ k) :
    (c (2 ^ k - 3) : ℚ) = (5 / 3) * (2 : ℚ) ^ k + (1 / 3) * (-1 : ℚ) ^ k - 5 := by
  rw [c_eq_cRec, cRec_two_pow_sub_three hk]

/-- Closed form for `c (2 ^ k - 1)` (`k ≥ 2`), corresponding to Eq. `(2km1)`
(`kraw4.tex:172`). -/
theorem c_two_pow_sub_one {k : ℕ} (hk : 2 ≤ k) :
    (c (2 ^ k - 1) : ℚ) = (4 / 3) * (2 : ℚ) ^ k - (1 / 3) * (-1 : ℚ) ^ k - 3 := by
  rw [c_eq_cRec, cRec_two_pow_sub_one hk]

/-- Closed form for `c (2 ^ k - 5)` (`k ≥ 5`), corresponding to Eq. `(2km5)`
(`kraw4.tex:175`). -/
theorem c_two_pow_sub_five {k : ℕ} (hk : 5 ≤ k) :
    (c (2 ^ k - 5) : ℚ) = (3 / 2) * (2 : ℚ) ^ k + (-1 : ℚ) ^ k - 7 := by
  rw [c_eq_cRec, cRec_two_pow_sub_five hk]

/-- Closed form for `c (2 ^ k - 7)` (`k ≥ 5`), repairing the `k ≥ 3` bound of Eq. `(2km7)`
(`kraw4.tex:177`) to its sharp domain. -/
theorem c_two_pow_sub_seven {k : ℕ} (hk : 5 ≤ k) :
    (c (2 ^ k - 7) : ℚ) = (3 / 2) * (2 : ℚ) ^ k - (-1 : ℚ) ^ k - 9 := by
  rw [c_eq_cRec, cRec_two_pow_sub_seven hk]

/-- Closed form for `c (12 * 2 ^ k - 3)` (`k ≥ 0`), corresponding to Eq. `(12km3)`
(`kraw4.tex:183`). -/
theorem c_twelve_mul_two_pow_sub_three (k : ℕ) :
    (c (12 * 2 ^ k - 3) : ℚ) = (56 / 3) * (2 : ℚ) ^ k - (2 / 3) * (-1 : ℚ) ^ k - 10 := by
  rw [c_eq_cRec, cRec_twelve_mul_two_pow_sub_three k]

/-- **Proposition 1** (`kraw4.tex:162-185`): all eight closed-form identities on `c`, with
Eq. `(2km7)` repaired to its sharp hypothesis `5 ≤ k`. -/
theorem proposition_one :
    (∀ k : ℕ, 2 ≤ k → c (2 ^ k) = 2 ^ (k + 1) - 4) ∧
    (∀ k : ℕ, 2 ≤ k →
      (c (2 ^ k + 3) : ℚ) = (5 / 3) * (2 : ℚ) ^ k - (2 / 3) * (-1 : ℚ) ^ k + 2) ∧
    (∀ k : ℕ, 2 ≤ k →
      (c (2 ^ k + 1) : ℚ) = (4 / 3) * (2 : ℚ) ^ k + (2 / 3) * (-1 : ℚ) ^ k - 2) ∧
    (∀ k : ℕ, 5 ≤ k →
      (c (2 ^ k - 3) : ℚ) = (5 / 3) * (2 : ℚ) ^ k + (1 / 3) * (-1 : ℚ) ^ k - 5) ∧
    (∀ k : ℕ, 2 ≤ k →
      (c (2 ^ k - 1) : ℚ) = (4 / 3) * (2 : ℚ) ^ k - (1 / 3) * (-1 : ℚ) ^ k - 3) ∧
    (∀ k : ℕ, 5 ≤ k →
      (c (2 ^ k - 5) : ℚ) = (3 / 2) * (2 : ℚ) ^ k + (-1 : ℚ) ^ k - 7) ∧
    (∀ k : ℕ, 5 ≤ k →
      (c (2 ^ k - 7) : ℚ) = (3 / 2) * (2 : ℚ) ^ k - (-1 : ℚ) ^ k - 9) ∧
    (∀ k : ℕ,
      (c (12 * 2 ^ k - 3) : ℚ) = (56 / 3) * (2 : ℚ) ^ k - (2 / 3) * (-1 : ℚ) ^ k - 10) :=
  ⟨fun _ hk ↦ c_two_pow hk,
   fun _ hk ↦ c_two_pow_add_three hk,
   fun _ hk ↦ c_two_pow_add_one hk,
   fun _ hk ↦ c_two_pow_sub_three hk,
   fun _ hk ↦ c_two_pow_sub_one hk,
   fun _ hk ↦ c_two_pow_sub_five hk,
   fun _ hk ↦ c_two_pow_sub_seven hk,
   c_twelve_mul_two_pow_sub_three⟩

/-! ### Counterexamples and refutation of Eq. `(2km7)` for `k ≥ 3` -/

/-- Counterexample to Eq. `(2km7)` (`kraw4.tex:177`) at `k = 3`: `c (2 ^ 3 - 7) = 2`, whereas the
right-hand side evaluates to `4`. -/
theorem c_two_pow_sub_seven_counterexample_three :
    c (2 ^ 3 - 7) = 2 ∧
      (c (2 ^ 3 - 7) : ℚ) ≠ (3 / 2) * (2 : ℚ) ^ 3 - (-1 : ℚ) ^ 3 - 9 := by
  simpa only [c_eq_cRec] using cRec_two_pow_sub_seven_counterexample_three

/-- Counterexample to Eq. `(2km7)` (`kraw4.tex:177`) at `k = 4`: `c (2 ^ 4 - 7) = 8`, whereas the
right-hand side evaluates to `14`. -/
theorem c_two_pow_sub_seven_counterexample_four :
    c (2 ^ 4 - 7) = 8 ∧
      (c (2 ^ 4 - 7) : ℚ) ≠ (3 / 2) * (2 : ℚ) ^ 4 - (-1 : ℚ) ^ 4 - 9 := by
  simpa only [c_eq_cRec] using cRec_two_pow_sub_seven_counterexample_four

/-- Refutation of the un-repaired statement of Eq. `(2km7)` (`kraw4.tex:177`) for `k ≥ 3`,
witnessed by `k = 3`. -/
theorem not_c_two_pow_sub_seven_ge_three :
    ¬ (∀ k : ℕ, 3 ≤ k →
      (c (2 ^ k - 7) : ℚ) = (3 / 2) * (2 : ℚ) ^ k - (-1 : ℚ) ^ k - 9) :=
  fun h ↦ c_two_pow_sub_seven_counterexample_three.2 (h 3 le_rfl)

/-! ### Value sets of `a₀` -/

private lemma out0_mem_range (s : Fin 8) :
    out0 s = -2 ∨ out0 s = -1 ∨ out0 s = 2 ∨ out0 s = 4 ∨ out0 s = 6 := by
  fin_cases s <;> decide

/-- All values of `a₀ n` belong to `{-2, -1, 2, 4, 6}` (`kraw4.tex:297`). -/
theorem a₀_mem_range_all (n : ℕ) : a₀ n ∈ ({-2, -1, 2, 4, 6} : Set ℤ) := by
  rw [a₀_eq_out0]
  rcases out0_mem_range (st0 n) with h | h | h | h | h <;> simp [h]

/-- For `n ≥ 3`, all values of `a₀ n` belong to `{2, 4, 6}` (`kraw4.tex:298`). -/
theorem a₀_mem_range_ge_three {n : ℕ} (hn : 3 ≤ n) : a₀ n ∈ ({2, 4, 6} : Set ℤ) := by
  have hmem := a₀_mem_range_all n
  have hlo := a₀_ge_two hn
  have hhi := a₀_le_six hn
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem ⊢
  omega

end Papers.arxiv_2301_11473
