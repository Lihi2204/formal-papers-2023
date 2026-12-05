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
public import «Papers».arxiv_2301_11473.ExceptionalSets

import «Papers».arxiv_2301_11473.AutomataInvariant
import «Papers».arxiv_2301_11473.ClosedForms
import Mathlib.Tactic

/-!
# Upper Bound on `cRec` (Section 3)

This module proves the strengthened inductive upper bound `cRec n ≤ 2 * n - 7` for `n ≥ 12` with
`n ∉ powTwoSet` (`induc1`), and deduces Theorem 3 (`cRec n ≤ 2 * n - 4` for all `n ≥ 3`) on the
computable 2-step recurrence `cRec`, following Section 3 of Shallit's paper.

All results are proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2301.11473».cRec_le_two_mul_sub_seven`: strengthened inductive bound `(induc1)` on
  `cRec` for `n ≥ 12` and `n ∉ powTwoSet`.
* `Papers.«arxiv-2301.11473».cRec_le_two_mul_sub_four`: Theorem 3 upper bound `cRec n ≤ 2 * n - 4`
  for all `n ≥ 3`.

## Source correspondence

Corresponds to Section 3 (`kraw4.tex:341-457`) of `kraw4.tex`
(`arXiv:2301.11473`):
* Assertion `(induc1)` (`kraw4.tex:353-452`): `cRec_le_two_mul_sub_seven`
* Theorem 3 (`kraw4.tex:344-346, 453-456`): `cRec_le_two_mul_sub_four`
-/

public section

namespace Papers.arxiv_2301_11473

/-! ### Finite base cases and closed-form upper bounds -/

private lemma cRec_induc1_base_all :
    ((List.range 45).all fun n ↦
      decide (12 ≤ n → !isPow2B n → cRec n ≤ 2 * n - 7)) = true := by
  decide

private lemma cRec_induc1_base {n : ℕ} (hn12 : 12 ≤ n) (hn44 : n ≤ 44)
    (hnp : n ∉ powTwoSet) : cRec n ≤ 2 * n - 7 := by
  have hnot : (!isPow2B n) = true := by
    cases hb : isPow2B n
    · rfl
    · exact absurd (isPow2B_eq_true_iff.mp hb) hnp
  have hall := List.all_eq_true.mp cRec_induc1_base_all n (List.mem_range.mpr (by omega))
  exact of_decide_eq_true hall hn12 hnot

private lemma cRec_thm3_base_all :
    ((List.range 12).all fun n ↦ decide (3 ≤ n → cRec n ≤ 2 * n - 4)) = true := by
  decide

private lemma cRec_thm3_base {n : ℕ} (hn3 : 3 ≤ n) (hn11 : n ≤ 11) :
    cRec n ≤ 2 * n - 4 := by
  have hall := List.all_eq_true.mp cRec_thm3_base_all n (List.mem_range.mpr (by omega))
  exact of_decide_eq_true hall hn3

private lemma neg_one_pow_bounds (k : ℕ) :
    -1 ≤ (-1 : ℚ) ^ k ∧ (-1 : ℚ) ^ k ≤ 1 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ]
    constructor <;> linarith

private lemma two_pow_ge_64 {k : ℕ} (hk : 6 ≤ k) : 64 ≤ 2 ^ k := by
  simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hk

private lemma two_pow_rat_ge_64 {k : ℕ} (hk : 6 ≤ k) : (64 : ℚ) ≤ (2 : ℚ) ^ k := by
  exact_mod_cast two_pow_ge_64 hk

private lemma ge_four_of_two_pow_ge_12 {m : ℕ} (hm : 12 ≤ 2 ^ m) : 4 ≤ m := by
  by_contra hlt
  have hle : 2 ^ m ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) (by omega)
  omega

private lemma ge_five_of_two_pow_ge_22 {m : ℕ} (hm : 22 ≤ 2 ^ m) : 5 ≤ m := by
  by_contra hlt
  have hle : 2 ^ m ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) (by omega)
  omega

private lemma cRec_two_pow_le_two_mul_sub_four {k : ℕ} (hk : 2 ≤ k) :
    cRec (2 ^ k) ≤ 2 * 2 ^ k - 4 := by
  rw [cRec_two_pow hk, pow_succ']

private lemma cRec_two_pow_sub_three_le {k : ℕ} (hk : 6 ≤ k) :
    cRec (2 ^ k - 3) ≤ 2 * (2 ^ k - 3) - 7 := by
  have hpow : 64 ≤ 2 ^ k := two_pow_ge_64 hk
  have hpowq : (64 : ℚ) ≤ (2 : ℚ) ^ k := two_pow_rat_ge_64 hk
  have hsign := neg_one_pow_bounds k
  have hq : (cRec (2 ^ k - 3) : ℚ) ≤ ((2 * (2 ^ k - 3) - 7 : ℕ) : ℚ) := by
    rw [cRec_two_pow_sub_three (by omega), Nat.cast_sub (by omega), Nat.cast_mul,
      Nat.cast_sub (by omega)]
    push_cast
    linarith
  exact Nat.cast_le.mp hq

private lemma cRec_two_pow_sub_one_le {k : ℕ} (hk : 6 ≤ k) :
    cRec (2 ^ k - 1) ≤ 2 * (2 ^ k - 1) - 7 := by
  have hpow : 64 ≤ 2 ^ k := two_pow_ge_64 hk
  have hpowq : (64 : ℚ) ≤ (2 : ℚ) ^ k := two_pow_rat_ge_64 hk
  have hsign := neg_one_pow_bounds k
  have hq : (cRec (2 ^ k - 1) : ℚ) ≤ ((2 * (2 ^ k - 1) - 7 : ℕ) : ℚ) := by
    rw [cRec_two_pow_sub_one (by omega), Nat.cast_sub (by omega), Nat.cast_mul,
      Nat.cast_sub (by omega)]
    push_cast
    linarith
  exact Nat.cast_le.mp hq

private lemma cRec_two_pow_add_three_le {k : ℕ} (hk : 6 ≤ k) :
    cRec (2 ^ k + 3) ≤ 2 * (2 ^ k + 3) - 7 := by
  have hpow : 64 ≤ 2 ^ k := two_pow_ge_64 hk
  have hpowq : (64 : ℚ) ≤ (2 : ℚ) ^ k := two_pow_rat_ge_64 hk
  have hsign := neg_one_pow_bounds k
  have hq : (cRec (2 ^ k + 3) : ℚ) ≤ ((2 * (2 ^ k + 3) - 7 : ℕ) : ℚ) := by
    rw [cRec_two_pow_add_three (by omega), Nat.cast_sub (by omega)]
    push_cast
    linarith
  exact Nat.cast_le.mp hq

private lemma cRec_two_pow_sub_five_le {k : ℕ} (hk : 6 ≤ k) :
    cRec (2 ^ k - 5) ≤ 2 * (2 ^ k - 5) - 7 := by
  have hpow : 64 ≤ 2 ^ k := two_pow_ge_64 hk
  have hpowq : (64 : ℚ) ≤ (2 : ℚ) ^ k := two_pow_rat_ge_64 hk
  have hsign := neg_one_pow_bounds k
  have hq : (cRec (2 ^ k - 5) : ℚ) ≤ ((2 * (2 ^ k - 5) - 7 : ℕ) : ℚ) := by
    rw [cRec_two_pow_sub_five (by omega), Nat.cast_sub (by omega), Nat.cast_mul,
      Nat.cast_sub (by omega)]
    push_cast
    linarith
  exact Nat.cast_le.mp hq

/-! ### Inductive step cases for `(induc1)` (`kraw4.tex:367-450`) -/

private lemma cRec_induc1_even {i : ℕ} (hi23 : 23 ≤ i)
    (hi_bound : cRec i ≤ 2 * i - 7) : cRec (2 * i) ≤ 2 * (2 * i) - 7 := by
  have heq := cRec_eq0 i
  have ha := a₀_le_six (by omega : 3 ≤ i)
  omega

private lemma cRec_induc1_mod_one {i : ℕ} (hi11 : 11 ≤ i)
    (ih : ∀ m < 4 * i + 1, 12 ≤ m → m ∉ powTwoSet → cRec m ≤ 2 * m - 7) :
    cRec (4 * i + 1) ≤ 2 * (4 * i + 1) - 7 := by
  by_cases h1 : i + 1 ∈ powTwoSet
  · obtain ⟨m, hm⟩ := mem_powTwoSet_iff.mp h1
    have hm4 : 4 ≤ m := ge_four_of_two_pow_ge_12 (by omega)
    have h4 : 4 * i + 1 = 2 ^ (m + 2) - 3 := by
      have hpow : 2 ^ (m + 2) = 4 * 2 ^ m := by rw [pow_add]; ring
      rw [hpow, ← hm]
      omega
    rw [h4]
    exact cRec_two_pow_sub_three_le (by omega)
  · by_cases h2 : 2 * i + 1 ∈ powTwoSet
    · obtain ⟨m, hm⟩ := mem_powTwoSet_iff.mp h2
      have hm5 : 5 ≤ m := ge_five_of_two_pow_ge_22 (by omega)
      have h4 : 4 * i + 1 = 2 ^ (m + 1) - 1 := by
        have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ']
        rw [hpow, ← hm]
        omega
      rw [h4]
      exact cRec_two_pow_sub_one_le (by omega)
    · have ih1 := ih (i + 1) (by omega) (by omega) h1
      have ih2 := ih (2 * i + 1) (by omega) (by omega) h2
      have heq := cRec_eq1 i
      have ha := a₁_le_ten (by omega : 2 ≤ i)
      omega

private lemma cRec_induc1_mod_three {i : ℕ} (hi11 : 11 ≤ i)
    (ih : ∀ m < 4 * i + 3, 12 ≤ m → m ∉ powTwoSet → cRec m ≤ 2 * m - 7) :
    cRec (4 * i + 3) ≤ 2 * (4 * i + 3) - 7 := by
  by_cases h1 : 2 * i ∈ powTwoSet
  · obtain ⟨m, hm⟩ := mem_powTwoSet_iff.mp h1
    have hm5 : 5 ≤ m := ge_five_of_two_pow_ge_22 (by omega)
    have h4 : 4 * i + 3 = 2 ^ (m + 1) + 3 := by
      have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ']
      rw [hpow, ← hm]
      omega
    rw [h4]
    exact cRec_two_pow_add_three_le (by omega)
  · by_cases h2 : 2 * i + 3 ∈ powTwoSet
    · obtain ⟨m, hm⟩ := mem_powTwoSet_iff.mp h2
      have hm5 : 5 ≤ m := ge_five_of_two_pow_ge_22 (by omega)
      have h4 : 4 * i + 3 = 2 ^ (m + 1) - 3 := by
        have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ']
        rw [hpow, ← hm]
        omega
      rw [h4]
      exact cRec_two_pow_sub_three_le (by omega)
    · by_cases h3 : 2 * i + 4 ∈ powTwoSet
      · obtain ⟨m, hm⟩ := mem_powTwoSet_iff.mp h3
        have hm5 : 5 ≤ m := ge_five_of_two_pow_ge_22 (by omega)
        have h4 : 4 * i + 3 = 2 ^ (m + 1) - 5 := by
          have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ']
          rw [hpow, ← hm]
          omega
        rw [h4]
        exact cRec_two_pow_sub_five_le (by omega)
      · have ih1 := ih (2 * i) (by omega) (by omega) h1
        have ih2 := ih (2 * i + 3) (by omega) (by omega) h2
        have ih3 := ih (2 * i + 4) (by omega) (by omega) h3
        have heq := cRec_eq3 i
        have ha := a₃_le_three (by omega : 1 ≤ i)
        have h1q : (cRec (2 * i) : ℚ) ≤ 4 * (i : ℚ) - 7 := by
          have : (cRec (2 * i) : ℤ) ≤ 4 * i - 7 := by omega
          exact_mod_cast this
        have h2q : (cRec (2 * i + 3) : ℚ) ≤ 4 * (i : ℚ) - 1 := by
          have : (cRec (2 * i + 3) : ℤ) ≤ 4 * i - 1 := by omega
          exact_mod_cast this
        have h3q : (cRec (2 * i + 4) : ℚ) ≤ 4 * (i : ℚ) + 1 := by
          have : (cRec (2 * i + 4) : ℤ) ≤ 4 * i + 1 := by omega
          exact_mod_cast this
        have hq : (cRec (4 * i + 3) : ℚ) ≤ ((2 * (4 * i + 3) - 7 : ℕ) : ℚ) := by
          rw [Nat.cast_sub (by omega)]
          push_cast
          linarith
        exact Nat.cast_le.mp hq

/-! ### Strengthened inductive bound `(induc1)` and Theorem 3 -/

/-- Strengthened upper bound `cRec n ≤ 2 * n - 7` for all `n ≥ 12` with `n ∉ powTwoSet`. -/
theorem cRec_le_two_mul_sub_seven {n : ℕ} (hn : 12 ≤ n) (hnp : n ∉ powTwoSet) :
    cRec n ≤ 2 * n - 7 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases le_or_gt n 44 with hn44 | hn45
    · exact cRec_induc1_base hn hn44 hnp
    · rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
      · by_cases hm : m ∈ powTwoSet
        · exfalso
          obtain ⟨k, rfl⟩ := mem_powTwoSet_iff.mp hm
          exact hnp (mem_powTwoSet_iff.mpr ⟨k + 1, by rw [pow_succ']⟩)
        · exact cRec_induc1_even (by omega) (ih m (by omega) (by omega) hm)
      · rcases Nat.even_or_odd' m with ⟨i, rfl | rfl⟩
        · rw [show 2 * (2 * i) + 1 = 4 * i + 1 by omega]
          exact cRec_induc1_mod_one (by omega) fun k hk h12 hkp ↦
            ih k (by omega) h12 hkp
        · rw [show 2 * (2 * i + 1) + 1 = 4 * i + 3 by omega]
          exact cRec_induc1_mod_three (by omega) fun k hk h12 hkp ↦
            ih k (by omega) h12 hkp

/-- Upper bound `cRec n ≤ 2 * n - 4` for all `n ≥ 3`. -/
theorem cRec_le_two_mul_sub_four {n : ℕ} (hn : 3 ≤ n) : cRec n ≤ 2 * n - 4 := by
  rcases le_or_gt n 11 with hn11 | hn12
  · exact cRec_thm3_base hn hn11
  · by_cases hnp : n ∈ powTwoSet
    · obtain ⟨k, rfl⟩ := mem_powTwoSet_iff.mp hnp
      have hk4 : 4 ≤ k := ge_four_of_two_pow_ge_12 hn12
      exact cRec_two_pow_le_two_mul_sub_four (by omega)
    · have h7 := cRec_le_two_mul_sub_seven hn12 hnp
      omega

end Papers.arxiv_2301_11473
