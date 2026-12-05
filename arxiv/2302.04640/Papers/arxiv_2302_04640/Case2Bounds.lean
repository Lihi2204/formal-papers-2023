module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Shallit, "Prefixes of the Fibonacci
   word", arXiv:2302.04640, https://arxiv.org/abs/2302.04640v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jeffrey Shallit,
"Prefixes of the Fibonacci word", arXiv:2302.04640 (v1),
https://arxiv.org/abs/2302.04640v1. Original paper copyright (c) 2023 the
author(s), licensed under Creative Commons Attribution 4.0 International
(CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2302_04640/README.md.
-/

public import Papers.arxiv_2302_04640.FibonacciEstimates

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Prefixes of the Fibonacci Word: Case 2 Crossover Analysis and Lower Bound

This module formalizes the rational crossover functions `f(i, j)` (`case2F`) and `g(i, j)`
(`case2G`), their integer cross-difference `ρ(i, j)` (`case2Rho`), monotonicity and antitonicity
properties, bilateral Binet identities on `Int.fib` and `Int.lucas`, crossover-point sign
characterizations at `j' = ⌈i / 2⌉`, odd/even subcase identities, and the quantitative lower bound
`φ^2 - 3 / √n ≤ max (f(i, j)) (g(i, j))` (`case2_bound`) for prefix lengths
`n = F_i - F_j - 1 ∈ B_1` from Section 3 of Jeffrey Shallit, *Prefixes of the Fibonacci word*
(`arXiv:2302.04640v1`), all proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2302_04640.case2F`, `Papers.arxiv_2302_04640.case2G`,
  `Papers.arxiv_2302_04640.case2Rho`:
  crossover functions `f(i, j) = (F_j - 1) / F_{j-2}`, `g(i, j) = (F_i - F_j - 1) / F_{i-2}`, and
  determinant `ρ(i, j) = (F_i - F_j - 1) F_{j-2} - (F_j - 1) F_{i-2}`.
- `Papers.arxiv_2302_04640.case2F_le_case2G_iff_nonneg`,
  `Papers.arxiv_2302_04640.case2F_add_one_sub`, `Papers.arxiv_2302_04640.case2F_le_succ`,
  `Papers.arxiv_2302_04640.case2F_mono`, `Papers.arxiv_2302_04640.case2G_add_one_sub`,
  `Papers.arxiv_2302_04640.case2G_anti`, `Papers.arxiv_2302_04640.case2Rho_add_one_sub`,
  `Papers.arxiv_2302_04640.case2Rho_le_succ`:
  sign characterization, forward-difference identities, and monotonicity/antitonicity laws.
- `Papers.arxiv_2302_04640.five_mul_case2Rho_odd`,
  `Papers.arxiv_2302_04640.five_mul_case2Rho_even`, `Papers.arxiv_2302_04640.case2Rho_odd_pos`,
  `Papers.arxiv_2302_04640.case2Rho_odd_le_even`, `Papers.arxiv_2302_04640.case2Rho_even_neg`,
  `Papers.arxiv_2302_04640.case2Rho_odd_le_even_succ`,
  `Papers.arxiv_2302_04640.case2F_six_three_le_case2G`,
  `Papers.arxiv_2302_04640.case2G_seven_four_lt_case2F`,
  `Papers.arxiv_2302_04640.case2F_ceil_half_le_case2G`,
  `Papers.arxiv_2302_04640.case2G_ceil_half_succ_lt_case2F`,
  `Papers.arxiv_2302_04640.min_case2_ceil_half_le_max`:
  linear Binet evaluations of `ρ(2k + 1, k + 1)` and `ρ(2k + 2, k + 2)`, sign inequalities, and
  crossover reduction to `min (g(i, ⌈i / 2⌉)) (f(i, ⌈i / 2⌉ + 1))`.
- `Papers.arxiv_2302_04640.ten_mul_case2_odd_subcase_int`,
  `Papers.arxiv_2302_04640.case2_odd_subcase_identity`,
  `Papers.arxiv_2302_04640.case2G_odd_lt_case2F`,
  `Papers.arxiv_2302_04640.ten_mul_case2_even_subcase_int`,
  `Papers.arxiv_2302_04640.case2_even_subcase_identity`,
  `Papers.arxiv_2302_04640.case2F_even_le_case2G`, `Papers.arxiv_2302_04640.case2_bound`:
  odd and even subcase crossover comparisons and the main Case 2 lower bound
  `φ^2 - 3 / √n ≤ max (case2F i j) (case2G i j)`.

## Source correspondence

Corresponds to Section 3, Case 2 (`n ∈ B_1`, lines 366–476, Figure 2 ) of
`arXiv:2302.04640v1` (`mprop6.tex`):
- Section 3, lines 371–377 — `case2F`, `case2G`, `case2Rho`, `case2F_le_case2G_iff_nonneg`.
- Section 3, lines 379–413 — `case2F_add_one_sub`, `case2F_le_succ`, `case2F_mono`,
  `case2G_add_one_sub`, `case2G_anti`, `case2Rho_add_one_sub`, `case2Rho_le_succ`.
- Section 3, lines 415–426 — `five_mul_case2Rho_odd`, `five_mul_case2Rho_even`,
  `case2Rho_odd_pos`, `case2Rho_odd_le_even`, `case2Rho_even_neg`, `case2Rho_odd_le_even_succ`,
  `case2F_six_three_le_case2G`, `case2G_seven_four_lt_case2F`, `case2F_ceil_half_le_case2G`,
  `case2G_ceil_half_succ_lt_case2F`, `min_case2_ceil_half_le_max`.
- Section 3, lines 430–457 — `ten_mul_case2_odd_subcase_int`, `case2_odd_subcase_identity`,
  `case2G_odd_lt_case2F`.
- Section 3, lines 459–476 — `ten_mul_case2_even_subcase_int`, `case2_even_subcase_identity`,
  `case2F_even_le_case2G`, `case2_bound`.

## Formalization Notes

- Section 3, line 423 of `mprop6.tex` writes `g(i, j') - f(i, j') ≥ 0` for `i ≥ 6` where
  `j' = ⌈i / 2⌉`. While this holds for `i = 6` (`case2F_six_three_le_case2G`) and for all `i ≥ 8`
  (`case2F_ceil_half_le_case2G`), it fails at `i = 7, j' = 4`, where `g(7, 4) = 9 / 5 < 2 =
  f(7, 4)` (`case2G_seven_four_lt_case2F`). The next sentence (line 425) immediately restricts to
  `i ≥ 8`, and `min_case2_ceil_half_le_max` holds for all `i ≥ 3` directly by monotonicity. See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2302_04640

/-! ### Crossover functions, monotonicity, and Binet evaluations -/

section Case2Crossover

private lemma fib_mul_sub_nat {a b a2 b2 : ℕ} {d : ℤ}
    (ha : a + 2 = a2) (hb : b + 2 = b2) (hd : (a : ℤ) - (b : ℤ) = d) :
    (Nat.fib a : ℤ) * (Nat.fib b2 : ℤ) - (Nat.fib a2 : ℤ) * (Nat.fib b : ℤ) =
      (-1 : ℤ) ^ b * Int.fib d := by
  subst ha; subst hb; subst hd
  have h := intFib_mul_add_two_sub_natCast a b
  rw [show (a : ℤ) + 2 = ((a + 2 : ℕ) : ℤ) by omega,
    show (b : ℤ) + 2 = ((b + 2 : ℕ) : ℤ) by omega,
    Int.fib_natCast, Int.fib_natCast, Int.fib_natCast, Int.fib_natCast] at h
  exact h

private lemma five_mul_fib_mul_nat {a b : ℕ} {s d : ℤ}
    (hs : (a : ℤ) + (b : ℤ) = s) (hd : (a : ℤ) - (b : ℤ) = d) :
    5 * (Nat.fib a : ℤ) * (Nat.fib b : ℤ) = Int.lucas s - (-1 : ℤ) ^ b * Int.lucas d := by
  subst hs; subst hd
  simpa using five_mul_intFib_mul_intFib_natCast a b

private lemma fib_mul_fib_le_fib_add (a b : ℕ) :
    Nat.fib (a + 1) * Nat.fib (b + 1) ≤ Nat.fib (a + b + 1) := by
  rw [Nat.fib_add]; omega

/-- First rational crossover function `f(i, j) = (F_j - 1) / F_{j-2}` for prefix lengths of the
form `F_i - F_j - 1`. -/
noncomputable def case2F (_i j : ℕ) : ℝ := ((Nat.fib j : ℝ) - 1) / (Nat.fib (j - 2) : ℝ)

/-- Definitional unfolding of `case2F`. -/
theorem case2F_def (i j : ℕ) : case2F i j = ((Nat.fib j : ℝ) - 1) / (Nat.fib (j - 2) : ℝ) := by
  rfl

/-- Second rational crossover function `g(i, j) = (F_i - F_j - 1) / F_{i-2}` for prefix lengths of
the form `F_i - F_j - 1`. -/
noncomputable def case2G (i j : ℕ) : ℝ :=
  ((Nat.fib i : ℝ) - (Nat.fib j : ℝ) - 1) / (Nat.fib (i - 2) : ℝ)

/-- Definitional unfolding of `case2G`. -/
theorem case2G_def (i j : ℕ) :
    case2G i j = ((Nat.fib i : ℝ) - (Nat.fib j : ℝ) - 1) / (Nat.fib (i - 2) : ℝ) := by
  rfl

/-- Integer crossover determinant `ρ(i, j) = (F_i - F_j - 1) F_{j-2} - (F_j - 1) F_{i-2}`. -/
def case2Rho (i j : ℕ) : ℤ :=
  ((Nat.fib i : ℤ) - (Nat.fib j : ℤ) - 1) * (Nat.fib (j - 2) : ℤ) -
    ((Nat.fib j : ℤ) - 1) * (Nat.fib (i - 2) : ℤ)

/-- Definitional unfolding of `case2Rho`. -/
theorem case2Rho_def (i j : ℕ) :
    case2Rho i j = ((Nat.fib i : ℤ) - (Nat.fib j : ℤ) - 1) * (Nat.fib (j - 2) : ℤ) -
      ((Nat.fib j : ℤ) - 1) * (Nat.fib (i - 2) : ℤ) := by
  rfl

/-- For `i ≥ 3` and `j ≥ 3`, `case2F i j ≤ case2G i j` if and only if `0 ≤ case2Rho i j`. -/
theorem case2F_le_case2G_iff_nonneg {i j : ℕ} (hi : 3 ≤ i) (hj : 3 ≤ j) :
    case2F i j ≤ case2G i j ↔ 0 ≤ case2Rho i j := by
  rw [case2F_def, case2G_def, case2Rho_def]
  have hfi : (0 : ℝ) < (Nat.fib (i - 2) : ℝ) := Nat.cast_pos.mpr (Nat.fib_pos.mpr (by omega))
  have hfj : (0 : ℝ) < (Nat.fib (j - 2) : ℝ) := Nat.cast_pos.mpr (Nat.fib_pos.mpr (by omega))
  rw [div_le_div_iff₀ hfj hfi, ← sub_nonneg]
  exact_mod_cast Iff.rfl

/-- Forward difference `f(i, j + 1) - f(i, j) = ((-1)^{j+1} + F_{j-3}) / (F_{j-1} F_{j-2})` for
`j ≥ 3`. -/
theorem case2F_add_one_sub {i j : ℕ} (hj : 3 ≤ j) :
    case2F i (j + 1) - case2F i j =
      ((-1 : ℝ) ^ (j + 1) + (Nat.fib (j - 3) : ℝ)) /
        ((Nat.fib (j - 1) : ℝ) * (Nat.fib (j - 2) : ℝ)) := by
  rw [case2F_def, case2F_def, show j + 1 - 2 = j - 1 by omega]
  have h1 : (0 : ℝ) < (Nat.fib (j - 1) : ℝ) := Nat.cast_pos.mpr (Nat.fib_pos.mpr (by omega))
  have h2 : (0 : ℝ) < (Nat.fib (j - 2) : ℝ) := Nat.cast_pos.mpr (Nat.fib_pos.mpr (by omega))
  rw [div_sub_div _ _ h1.ne' h2.ne']; congr 1
  have hid := fib_mul_sub_nat (a := j - 2) (b := j - 1) (a2 := j) (b2 := j + 1) (d := -1)
    (by omega) (by omega) (by omega)
  change (Nat.fib (j - 2) : ℤ) * (Nat.fib (j + 1) : ℤ) -
      (Nat.fib j : ℤ) * (Nat.fib (j - 1) : ℤ) = (-1 : ℤ) ^ (j - 1) * 1 at hid
  rw [show (-1 : ℤ) ^ (j - 1) * 1 = (-1 : ℤ) ^ (j + 1) by
    rw [show j + 1 = (j - 1) + 2 by omega, pow_add]; ring] at hid
  have hrec : (Nat.fib (j - 1) : ℤ) - (Nat.fib (j - 2) : ℤ) = (Nat.fib (j - 3) : ℤ) := by
    have h := Nat.fib_add_two (n := j - 3)
    rw [show j - 3 + 2 = j - 1 by omega, show j - 3 + 1 = j - 2 by omega] at h; omega
  have hnum : ((Nat.fib (j + 1) : ℤ) - 1) * (Nat.fib (j - 2) : ℤ) -
      (Nat.fib (j - 1) : ℤ) * ((Nat.fib j : ℤ) - 1) =
      (-1 : ℤ) ^ (j + 1) + (Nat.fib (j - 3) : ℤ) := by linarith
  exact_mod_cast hnum

/-- One-step monotonicity `case2F i j ≤ case2F i (j + 1)` for `j ≥ 3`. -/
theorem case2F_le_succ {i j : ℕ} (hj : 3 ≤ j) : case2F i j ≤ case2F i (j + 1) := by
  rw [← sub_nonneg, case2F_add_one_sub hj]
  have h1 : (0 : ℝ) < (Nat.fib (j - 1) : ℝ) := Nat.cast_pos.mpr (Nat.fib_pos.mpr (by omega))
  have h2 : (0 : ℝ) < (Nat.fib (j - 2) : ℝ) := Nat.cast_pos.mpr (Nat.fib_pos.mpr (by omega))
  refine div_nonneg ?_ (mul_pos h1 h2).le
  rcases eq_or_lt_of_le hj with rfl | hj4
  · norm_num
  · have hf1 : (1 : ℝ) ≤ (Nat.fib (j - 3) : ℝ) := by
      exact_mod_cast (show 1 ≤ Nat.fib 1 by decide).trans (Nat.fib_mono (by omega))
    rcases neg_one_pow_eq_or ℝ (j + 1) with h | h <;> linarith

/-- Monotonicity of `case2F` in `j` for `3 ≤ j₁ ≤ j₂`. -/
theorem case2F_mono {i j₁ j₂ : ℕ} (hj₁ : 3 ≤ j₁) (h : j₁ ≤ j₂) :
    case2F i j₁ ≤ case2F i j₂ := by
  induction j₂, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih => exact ih.trans (case2F_le_succ (hj₁.trans hk))

/-- Forward difference `g(i, j + 1) - g(i, j) = (F_j - F_{j+1}) / F_{i-2}`. -/
theorem case2G_add_one_sub (i j : ℕ) :
    case2G i (j + 1) - case2G i j =
      ((Nat.fib j : ℝ) - (Nat.fib (j + 1) : ℝ)) / (Nat.fib (i - 2) : ℝ) := by
  rw [case2G_def, case2G_def]; ring

/-- Antitonicity of `case2G` in `j` for `i ≥ 3` and `j₁ ≤ j₂`. -/
theorem case2G_anti {i j₁ j₂ : ℕ} (hi : 3 ≤ i) (h : j₁ ≤ j₂) :
    case2G i j₂ ≤ case2G i j₁ := by
  rw [case2G_def, case2G_def]
  have hfi : (0 : ℝ) < (Nat.fib (i - 2) : ℝ) := Nat.cast_pos.mpr (Nat.fib_pos.mpr (by omega))
  rw [div_le_div_iff_of_pos_right hfi]
  have hfib : (Nat.fib j₁ : ℝ) ≤ (Nat.fib j₂ : ℝ) := Nat.cast_le.mpr (Nat.fib_mono h)
  linarith

/-- Forward difference `ρ(i + 1, j) - ρ(i, j) = F_{i-3} - (-1)^j F_{i-j-1}` in `i` for `i ≥ 3`
and `j ≥ 2`. -/
theorem case2Rho_add_one_sub {i j : ℕ} (hi : 3 ≤ i) (hj : 2 ≤ j) :
    case2Rho (i + 1) j - case2Rho i j =
      (Nat.fib (i - 3) : ℤ) - (-1 : ℤ) ^ j * Int.fib ((i : ℤ) - (j : ℤ) - 1) := by
  rw [case2Rho_def, case2Rho_def, show i + 1 - 2 = i - 1 by omega]
  have hr1 : (Nat.fib (i + 1) : ℤ) - (Nat.fib i : ℤ) = (Nat.fib (i - 1) : ℤ) := by
    have h := Nat.fib_add_two (n := i - 1)
    rw [show i - 1 + 2 = i + 1 by omega, show i - 1 + 1 = i by omega] at h; omega
  have hr2 : (Nat.fib (i - 1) : ℤ) - (Nat.fib (i - 2) : ℤ) = (Nat.fib (i - 3) : ℤ) := by
    have h := Nat.fib_add_two (n := i - 3)
    rw [show i - 3 + 2 = i - 1 by omega, show i - 3 + 1 = i - 2 by omega] at h; omega
  have hid := fib_mul_sub_nat (a := i - 3) (b := j - 2) (a2 := i - 1) (b2 := j)
    (d := (i : ℤ) - (j : ℤ) - 1) (by omega) (by omega) (by omega)
  have hpow : (-1 : ℤ) ^ j = (-1 : ℤ) ^ (j - 2) := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [show 2 + d - 2 = d by omega, pow_add]; ring
  have halg : ((Nat.fib (i + 1) : ℤ) - (Nat.fib j : ℤ) - 1) * (Nat.fib (j - 2) : ℤ) -
      ((Nat.fib j : ℤ) - 1) * (Nat.fib (i - 1) : ℤ) -
      (((Nat.fib i : ℤ) - (Nat.fib j : ℤ) - 1) * (Nat.fib (j - 2) : ℤ) -
        ((Nat.fib j : ℤ) - 1) * (Nat.fib (i - 2) : ℤ)) =
      ((Nat.fib (i + 1) : ℤ) - (Nat.fib i : ℤ)) * (Nat.fib (j - 2) : ℤ) -
        ((Nat.fib j : ℤ) - 1) * ((Nat.fib (i - 1) : ℤ) - (Nat.fib (i - 2) : ℤ)) := by ring
  rw [halg, hr1, hr2, hpow]; linarith

/-- Monotonicity `case2Rho i j ≤ case2Rho (i + 1) j` in `i` for `2 ≤ j` and `j + 1 ≤ i`. -/
theorem case2Rho_le_succ {i j : ℕ} (hj : 2 ≤ j) (hji : j + 1 ≤ i) :
    case2Rho i j ≤ case2Rho (i + 1) j := by
  rw [← sub_nonneg, case2Rho_add_one_sub (by omega) hj,
    show (i : ℤ) - (j : ℤ) - 1 = ((i - j - 1 : ℕ) : ℤ) by omega, Int.fib_natCast]
  have hle : (Nat.fib (i - j - 1) : ℤ) ≤ (Nat.fib (i - 3) : ℤ) :=
    Int.ofNat_le.mpr (Nat.fib_mono (by omega))
  have hnonneg : (0 : ℤ) ≤ (Nat.fib (i - j - 1) : ℤ) := Int.natCast_nonneg _
  rcases neg_one_pow_eq_or ℤ j with h | h <;> rw [h] <;> linarith

/-- Linear Binet identity `5 ρ(2k + 1, k + 1) = L_{2k-2} - 5 F_{k-1} - 5 F_{-k} - 3 (-1)^k` for
`k ≥ 1`. -/
theorem five_mul_case2Rho_odd {k : ℕ} (hk : 1 ≤ k) :
    5 * case2Rho (2 * k + 1) (k + 1) =
      Int.lucas (2 * (k : ℤ) - 2) - 5 * Int.fib ((k : ℤ) - 1) -
        5 * Int.fib (-(k : ℤ)) - 3 * (-1 : ℤ) ^ k := by
  rw [case2Rho_def, show 2 * k + 1 - 2 = 2 * k - 1 by omega, show k + 1 - 2 = k - 1 by omega]
  have h1 := fib_mul_sub_nat (a := 2 * k - 1) (b := k - 1) (a2 := 2 * k + 1) (b2 := k + 1)
    (d := (k : ℤ)) (by omega) (by omega) (by omega)
  have hneg : Int.fib (-(k : ℤ)) = (-1 : ℤ) ^ (k - 1) * (Nat.fib k : ℤ) := by
    rw [Int.fib_neg_natCast]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [show 1 + d - 1 = d by omega, show 1 + d + 1 = d + 2 by omega, pow_add]; ring
  have hpow : (-1 : ℤ) ^ (k - 1) = -(-1 : ℤ) ^ k := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [show 1 + d - 1 = d by omega, pow_add]; ring
  have h2 := five_mul_fib_mul_nat (a := k + 1) (b := k - 1) (s := 2 * (k : ℤ) + 0) (d := 2)
    (by omega) (by omega)
  rw [Int.lucas_two, hpow] at h2
  have h3 : 5 * (Nat.fib (2 * k - 1) : ℤ) - Int.lucas (2 * (k : ℤ) + 0) =
      Int.lucas (2 * (k : ℤ) + (-2)) := by
    have e1 : (Nat.fib (2 * k - 1) : ℤ) = Int.fib (2 * (k : ℤ) + (-1)) := by
      rw [← Int.fib_natCast]; congr 1; omega
    rw [e1, Int.fib_add (2 * (k : ℤ)) (-1), intLucas_add_const (2 * (k : ℤ)) 0,
      intLucas_add_const (2 * (k : ℤ)) (-2)]
    change 5 * (Int.fib (2 * (k : ℤ) - 1) * 1 + Int.fib (2 * (k : ℤ)) * 0) -
        (Int.fib (2 * (k : ℤ) - 1) * (1 + 1) + Int.fib (2 * (k : ℤ)) * (1 + 0)) =
      Int.fib (2 * (k : ℤ) - 1) * (1 + 2) + Int.fib (2 * (k : ℤ)) * (0 + -1); ring
  have e2 : (Nat.fib (k - 1) : ℤ) = Int.fib ((k : ℤ) - 1) := by
    rw [← Int.fib_natCast]; congr 1; omega
  rw [Int.fib_natCast] at h1
  rw [show 2 * (k : ℤ) - 2 = 2 * (k : ℤ) + (-2) by ring, ← e2, hneg]
  have halg : 5 * (((Nat.fib (2 * k + 1) : ℤ) - (Nat.fib (k + 1) : ℤ) - 1) *
        (Nat.fib (k - 1) : ℤ) - ((Nat.fib (k + 1) : ℤ) - 1) * (Nat.fib (2 * k - 1) : ℤ)) =
      -5 * ((Nat.fib (2 * k - 1) : ℤ) * (Nat.fib (k + 1) : ℤ) -
        (Nat.fib (2 * k + 1) : ℤ) * (Nat.fib (k - 1) : ℤ)) -
      5 * (Nat.fib (k + 1) : ℤ) * (Nat.fib (k - 1) : ℤ) -
      5 * (Nat.fib (k - 1) : ℤ) + 5 * (Nat.fib (2 * k - 1) : ℤ) := by ring
  linarith

/-- Linear Binet identity `5 ρ(2k + 2, k + 2) = -L_{2k-2} - 5 F_k + 5 F_{-k} + 3 (-1)^k` for all
`k : ℕ`. -/
theorem five_mul_case2Rho_even (k : ℕ) :
    5 * case2Rho (2 * k + 2) (k + 2) =
      -Int.lucas (2 * (k : ℤ) - 2) - 5 * Int.fib k +
        5 * Int.fib (-(k : ℤ)) + 3 * (-1 : ℤ) ^ k := by
  rw [case2Rho_def, show 2 * k + 2 - 2 = 2 * k by omega, show k + 2 - 2 = k by omega]
  have h1 := intFib_mul_add_two_sub_natCast (2 * k : ℕ) k
  rw [show ((2 * k : ℕ) : ℤ) + 2 = (2 * k + 2 : ℕ) by omega,
    show (k : ℤ) + 2 = (k + 2 : ℕ) by omega,
    show ((2 * k : ℕ) : ℤ) - (k : ℤ) = (k : ℤ) by omega,
    Int.fib_natCast, Int.fib_natCast, Int.fib_natCast, Int.fib_natCast] at h1
  have hneg : Int.fib (-(k : ℤ)) = -(-1 : ℤ) ^ k * (Nat.fib k : ℤ) := by
    rw [Int.fib_neg_natCast, pow_succ]; ring
  have h2 := five_mul_intFib_mul_intFib_natCast (k + 2 : ℕ) k
  rw [show ((k + 2 : ℕ) : ℤ) + (k : ℤ) = 2 * (k : ℤ) + 2 by omega,
    show ((k + 2 : ℕ) : ℤ) - (k : ℤ) = 2 by omega, Int.lucas_two, Int.fib_natCast,
    Int.fib_natCast] at h2
  have h3 : 5 * (Nat.fib (2 * k) : ℤ) - Int.lucas (2 * (k : ℤ) + 2) =
      -Int.lucas (2 * (k : ℤ) + (-2)) := by
    have e1 : (Nat.fib (2 * k) : ℤ) = Int.fib (2 * (k : ℤ) + 0) := by
      rw [← Int.fib_natCast]; congr 1
    rw [e1, Int.fib_add (2 * (k : ℤ)) 0, intLucas_add_const (2 * (k : ℤ)) 2,
      intLucas_add_const (2 * (k : ℤ)) (-2)]
    change 5 * (Int.fib (2 * (k : ℤ) - 1) * 0 + Int.fib (2 * (k : ℤ)) * 1) -
        (Int.fib (2 * (k : ℤ) - 1) * (2 + 1) + Int.fib (2 * (k : ℤ)) * (3 + 1)) =
      -(Int.fib (2 * (k : ℤ) - 1) * (1 + 2) + Int.fib (2 * (k : ℤ)) * (0 + -1)); ring
  rw [show 2 * (k : ℤ) - 2 = 2 * (k : ℤ) + (-2) by ring, Int.fib_natCast, hneg]; linarith

/-- Strict positivity `0 < ρ(2k + 1, k + 1)` for `k ≥ 4`. -/
theorem case2Rho_odd_pos {k : ℕ} (hk : 4 ≤ k) : 0 < case2Rho (2 * k + 1) (k + 1) := by
  suffices h : 0 < 5 * case2Rho (2 * k + 1) (k + 1) by omega
  rw [five_mul_case2Rho_odd (by omega)]
  rcases lt_or_ge k 7 with hk7 | hk7
  · interval_cases k <;> simp only [Int.lucas_eq_fib_sub_one_add_fib_add_one] <;> decide
  · have hluc : (Nat.fib (2 * k - 1) : ℤ) ≤ Int.lucas (2 * (k : ℤ) - 2) := by
      rw [show 2 * (k : ℤ) - 2 = ((2 * k - 2 : ℕ) : ℤ) by omega, Int.lucas_natCast]
      have hrec := Nat.lucas_succ_eq_fib_add_fib_add_two (2 * k - 3)
      rw [show 2 * k - 3 + 1 = 2 * k - 2 by omega,
        show 2 * k - 3 + 2 = 2 * k - 1 by omega] at hrec
      exact_mod_cast (by omega : Nat.fib (2 * k - 1) ≤ Nat.lucas (2 * k - 2))
    have e1 : Int.fib ((k : ℤ) - 1) = (Nat.fib (k - 1) : ℤ) := by
      rw [← Int.fib_natCast]; congr 1; omega
    have hneg : Int.fib (-(k : ℤ)) = (-1 : ℤ) ^ (k + 1) * (Nat.fib k : ℤ) := by
      simpa using Int.fib_neg_natCast k
    have hm := fib_mul_fib_le_fib_add (k - 3) (k + 1)
    rw [show k - 3 + 1 = k - 2 by omega, show k + 1 + 1 = k + 2 by omega,
      show k - 3 + (k + 1) + 1 = 2 * k - 1 by omega] at hm
    have hf5 : 5 ≤ Nat.fib (k - 2) :=
      (show 5 ≤ Nat.fib 5 by decide).trans (Nat.fib_mono (by omega))
    have hfk2 : Nat.fib k + Nat.fib (k + 1) = Nat.fib (k + 2) := Nat.fib_add_two.symm
    have hf7 : 13 ≤ Nat.fib k :=
      (show 13 ≤ Nat.fib 7 by decide).trans (Nat.fib_mono hk7)
    have hsum : Nat.fib (k - 1) + Nat.fib k = Nat.fib (k + 1) := by
      simpa [show k - 1 + 2 = k + 1 by omega, show k - 1 + 1 = k by omega] using
        (Nat.fib_add_two (n := k - 1)).symm
    have hbnd : 5 * (Nat.fib (k - 1) + Nat.fib k) + 65 ≤ Nat.fib (2 * k - 1) := by nlinarith
    have hbnd_z : 5 * ((Nat.fib (k - 1) : ℤ) + (Nat.fib k : ℤ)) + 65 ≤
        (Nat.fib (2 * k - 1) : ℤ) := by exact_mod_cast hbnd
    have hk_nn : (0 : ℤ) ≤ (Nat.fib k : ℤ) := Int.natCast_nonneg _
    have hk1_nn : (0 : ℤ) ≤ (Nat.fib (k - 1) : ℤ) := Int.natCast_nonneg _
    rw [e1, hneg, pow_succ]
    rcases neg_one_pow_eq_or ℤ k with hp | hp <;> (rw [hp]; linarith)

/-- Step inequality `ρ(2k + 1, k + 1) ≤ ρ(2k + 2, k + 1)` for `k ≥ 2`. -/
theorem case2Rho_odd_le_even {k : ℕ} (hk : 2 ≤ k) :
    case2Rho (2 * k + 1) (k + 1) ≤ case2Rho (2 * k + 2) (k + 1) :=
  case2Rho_le_succ (by omega) (by omega)

/-- Strict negativity `ρ(2k + 2, k + 2) < 0` for `k ≥ 1`. -/
theorem case2Rho_even_neg {k : ℕ} (hk : 1 ≤ k) : case2Rho (2 * k + 2) (k + 2) < 0 := by
  suffices h : 5 * case2Rho (2 * k + 2) (k + 2) < 0 by omega
  rw [five_mul_case2Rho_even]
  have hluc : 0 < Int.lucas (2 * (k : ℤ) - 2) := by
    rw [show 2 * (k : ℤ) - 2 = 2 * ((k : ℤ) - 1) by ring]
    exact Int.lucas_two_mul_pos ((k : ℤ) - 1)
  have hneg : Int.fib (-(k : ℤ)) = (-1 : ℤ) ^ (k + 1) * (Nat.fib k : ℤ) := by
    simpa using Int.fib_neg_natCast k
  have hfk : (1 : ℤ) ≤ (Nat.fib k : ℤ) := Int.ofNat_le.mpr (Nat.fib_pos.mpr hk)
  rw [Int.fib_natCast, hneg, pow_succ]
  rcases neg_one_pow_eq_or ℤ k with hp | hp <;> (rw [hp]; linarith)

/-- Step inequality `ρ(2k + 1, k + 2) ≤ ρ(2k + 2, k + 2)` for `k ≥ 1`. -/
theorem case2Rho_odd_le_even_succ {k : ℕ} (hk : 1 ≤ k) :
    case2Rho (2 * k + 1) (k + 2) ≤ case2Rho (2 * k + 2) (k + 2) := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · decide
  · exact case2Rho_le_succ (by omega) (by omega)

/-- At `i = 6` (`j' = ⌈6 / 2⌉ = 3`), `f(6, 3) = 1 ≤ 5 / 3 = g(6, 3)`. -/
theorem case2F_six_three_le_case2G : case2F 6 3 ≤ case2G 6 3 := by
  rw [case2F_le_case2G_iff_nonneg (by omega) (by omega)]
  decide

/-- Counterexample to the threshold `i ≥ 6` at `i = 7` (`j' = ⌈7 / 2⌉ = 4`):
`g(7, 4) = 9 / 5 < 2 = f(7, 4)`. -/
theorem case2G_seven_four_lt_case2F : case2G 7 4 < case2F 7 4 := by
  rw [case2F_def, case2G_def]
  norm_num

/-- At `j' = ⌈i / 2⌉ = (i + 1) / 2`, `f(i, j') ≤ g(i, j')` holds for every `i ≥ 8`. -/
theorem case2F_ceil_half_le_case2G {i : ℕ} (hi : 8 ≤ i) :
    case2F i ((i + 1) / 2) ≤ case2G i ((i + 1) / 2) := by
  rw [case2F_le_case2G_iff_nonneg (by omega) (by omega)]
  rcases eq_or_lt_of_le hi with rfl | hi9
  · decide
  · rcases Nat.even_or_odd' i with ⟨m, rfl | rfl⟩
    · have hm : 2 * m = 2 * (m - 1) + 2 := by omega
      rw [hm, show (2 * (m - 1) + 2 + 1) / 2 = m - 1 + 1 by omega]
      exact (case2Rho_odd_pos (by omega)).le.trans (case2Rho_odd_le_even (by omega))
    · rw [show (2 * m + 1 + 1) / 2 = m + 1 by omega]
      exact (case2Rho_odd_pos (by omega)).le

/-- At `j' + 1 = (i + 1) / 2 + 1`, `g(i, j' + 1) < f(i, j' + 1)` holds for every `i ≥ 3`. -/
theorem case2G_ceil_half_succ_lt_case2F {i : ℕ} (hi : 3 ≤ i) :
    case2G i ((i + 1) / 2 + 1) < case2F i ((i + 1) / 2 + 1) := by
  rw [← not_le, case2F_le_case2G_iff_nonneg hi (by omega), not_le]
  rcases Nat.even_or_odd' i with ⟨m, rfl | rfl⟩
  · have hm : 2 * m = 2 * (m - 1) + 2 := by omega
    rw [hm, show (2 * (m - 1) + 2 + 1) / 2 + 1 = m - 1 + 2 by omega]
    exact case2Rho_even_neg (by omega)
  · rw [show (2 * m + 1 + 1) / 2 + 1 = m + 2 by omega]
    exact (case2Rho_odd_le_even_succ (by omega)).trans_lt (case2Rho_even_neg (by omega))

/-- For every `i ≥ 3` and `j : ℕ`, `max (f(i, j)) (g(i, j))` is bounded below by
`min (g(i, (i + 1) / 2)) (f(i, (i + 1) / 2 + 1))`. -/
theorem min_case2_ceil_half_le_max {i j : ℕ} (hi : 3 ≤ i) :
    min (case2G i ((i + 1) / 2)) (case2F i ((i + 1) / 2 + 1)) ≤
      max (case2F i j) (case2G i j) := by
  rcases le_or_gt j ((i + 1) / 2) with hj | hj
  · exact (min_le_left _ _).trans ((case2G_anti hi hj).trans (le_max_right _ _))
  · exact (min_le_right _ _).trans
      ((case2F_mono (by omega) (by omega)).trans (le_max_left _ _))

/-! ### Odd and even crossover subcases and quantitative lower bound -/

private lemma five_mul_intFib_neg_add_intLucas_neg (k : ℕ) :
    5 * Int.fib (-(k : ℤ)) + 5 * Int.lucas (-(k : ℤ)) =
      10 * (-1 : ℤ) ^ k * Int.fib ((k : ℤ) - 1) := by
  rw [Int.fib_neg_natCast, Int.lucas_neg_natCast, ← Int.lucas_natCast,
    Int.lucas_eq_fib_sub_one_add_fib_add_one, ← Int.fib_natCast, pow_succ]
  have hrec := Int.fib_add_two ((k : ℤ) - 1)
  rw [show (k : ℤ) - 1 + 2 = (k : ℤ) + 1 by ring, show (k : ℤ) - 1 + 1 = (k : ℤ) by ring] at hrec
  rw [hrec]; ring

/-- Integer Binet identity for the odd-index crossover comparison `f(2k + 1, k + 2) -
g(2k + 1, k + 1)` when `k ≥ 1`. -/
theorem ten_mul_case2_odd_subcase_int {k : ℕ} (hk : 1 ≤ k) :
    10 * (((Nat.fib (k + 2) : ℤ) - 1) * (Nat.fib (2 * k - 1) : ℤ) -
        ((Nat.fib (2 * k + 1) : ℤ) - (Nat.fib (k + 1) : ℤ) - 1) * (Nat.fib k : ℤ)) =
      -2 * (-1 : ℤ) ^ k + 2 * Int.lucas (2 * (k : ℤ) - 3) + 10 * Int.fib k +
        5 * Int.fib (-(k : ℤ)) + 5 * Int.lucas (-(k : ℤ)) := by
  have h1 := intFib_mul_add_two_sub_natCast (2 * k - 1 : ℕ) k
  rw [show ((2 * k - 1 : ℕ) : ℤ) + 2 = (2 * k + 1 : ℕ) by omega,
    show (k : ℤ) + 2 = (k + 2 : ℕ) by omega,
    show ((2 * k - 1 : ℕ) : ℤ) - (k : ℤ) = (k : ℤ) - 1 by omega,
    Int.fib_natCast, Int.fib_natCast, Int.fib_natCast, Int.fib_natCast] at h1
  have h2 := five_mul_intFib_mul_intFib_natCast (k + 1 : ℕ) k
  rw [show ((k + 1 : ℕ) : ℤ) + (k : ℤ) = 2 * (k : ℤ) + 1 by omega,
    show ((k + 1 : ℕ) : ℤ) - (k : ℤ) = 1 by omega, Int.lucas_one, Int.fib_natCast,
    Int.fib_natCast] at h2
  have h3 : 2 * Int.lucas (2 * (k : ℤ) + 1) - 10 * (Nat.fib (2 * k - 1) : ℤ) =
      2 * Int.lucas (2 * (k : ℤ) + (-3)) := by
    have e1 : (Nat.fib (2 * k - 1) : ℤ) = Int.fib (2 * (k : ℤ) + (-1)) := by
      rw [← Int.fib_natCast]; congr 1; omega
    rw [e1, Int.fib_add (2 * (k : ℤ)) (-1), intLucas_add_const (2 * (k : ℤ)) 1,
      intLucas_add_const (2 * (k : ℤ)) (-3)]
    change 2 * (Int.fib (2 * (k : ℤ) - 1) * (1 + 0) + Int.fib (2 * (k : ℤ)) * (2 + 1)) -
        10 * (Int.fib (2 * (k : ℤ) - 1) * 1 + Int.fib (2 * (k : ℤ)) * 0) =
      2 * (Int.fib (2 * (k : ℤ) - 1) * (-1 + -3) + Int.fib (2 * (k : ℤ)) * (1 + 2)); ring
  have h4 := five_mul_intFib_neg_add_intLucas_neg k
  rw [show 2 * (k : ℤ) - 3 = 2 * (k : ℤ) + (-3) by ring, Int.fib_natCast]
  have halg : 10 * (((Nat.fib (k + 2) : ℤ) - 1) * (Nat.fib (2 * k - 1) : ℤ) -
      ((Nat.fib (2 * k + 1) : ℤ) - (Nat.fib (k + 1) : ℤ) - 1) * (Nat.fib k : ℤ)) =
      10 * ((Nat.fib (2 * k - 1) : ℤ) * (Nat.fib (k + 2) : ℤ) -
        (Nat.fib (2 * k + 1) : ℤ) * (Nat.fib k : ℤ)) +
      2 * (5 * (Nat.fib (k + 1) : ℤ) * (Nat.fib k : ℤ)) -
      10 * (Nat.fib (2 * k - 1) : ℤ) + 10 * (Nat.fib k : ℤ) := by ring
  linarith

/-- Odd-index crossover identity `F_k F_{2k-1} (f(2k + 1, k + 2) - g(2k + 1, k + 1)) =
(-2 (-1)^k + 2 L_{2k-3} + 10 F_k + 5 F_{-k} + 5 L_{-k}) / 10` for `k ≥ 1`. -/
theorem case2_odd_subcase_identity {k : ℕ} (hk : 1 ≤ k) :
    (Nat.fib k : ℝ) * (Nat.fib (2 * k - 1) : ℝ) *
        (case2F (2 * k + 1) (k + 2) - case2G (2 * k + 1) (k + 1)) =
      (-2 * (-1 : ℝ) ^ k + 2 * (Int.lucas (2 * (k : ℤ) - 3) : ℝ) +
        10 * (Int.fib k : ℝ) + 5 * (Int.fib (-(k : ℤ)) : ℝ) +
        5 * (Int.lucas (-(k : ℤ)) : ℝ)) / 10 := by
  rw [case2F_def, case2G_def, show k + 2 - 2 = k by omega,
    show 2 * k + 1 - 2 = 2 * k - 1 by omega]
  have hfk : (0 : ℝ) < (Nat.fib k : ℝ) := Nat.cast_pos.mpr (Nat.fib_pos.mpr hk)
  have hf2k : (0 : ℝ) < (Nat.fib (2 * k - 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.fib_pos.mpr (by omega))
  rw [div_sub_div _ _ hfk.ne' hf2k.ne', mul_div_cancel₀ _ (mul_ne_zero hfk.ne' hf2k.ne'),
    eq_div_iff (by norm_num)]
  have h := ten_mul_case2_odd_subcase_int hk
  rw [mul_comm ((Nat.fib (2 * k + 1) : ℤ) - (Nat.fib (k + 1) : ℤ) - 1)] at h
  have hid : (10 : ℝ) * (((Nat.fib (k + 2) : ℝ) - 1) * (Nat.fib (2 * k - 1) : ℝ) -
      (Nat.fib k : ℝ) * ((Nat.fib (2 * k + 1) : ℝ) - (Nat.fib (k + 1) : ℝ) - 1)) =
      -2 * (-1 : ℝ) ^ k + 2 * (Int.lucas (2 * (k : ℤ) - 3) : ℝ) +
        10 * (Int.fib k : ℝ) + 5 * (Int.fib (-(k : ℤ)) : ℝ) +
        5 * (Int.lucas (-(k : ℤ)) : ℝ) := by exact_mod_cast h
  linarith

/-- For every `k ≥ 1`, `g(2k + 1, k + 1) < f(2k + 1, k + 2)`. -/
theorem case2G_odd_lt_case2F {k : ℕ} (hk : 1 ≤ k) :
    case2G (2 * k + 1) (k + 1) < case2F (2 * k + 1) (k + 2) := by
  have hfk : (0 : ℝ) < (Nat.fib k : ℝ) := Nat.cast_pos.mpr (Nat.fib_pos.mpr hk)
  have hf2k : (0 : ℝ) < (Nat.fib (2 * k - 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.fib_pos.mpr (by omega))
  rw [← sub_pos]
  have hpos : (0 : ℝ) < 10 * ((Nat.fib k : ℝ) * (Nat.fib (2 * k - 1) : ℝ) *
      (case2F (2 * k + 1) (k + 2) - case2G (2 * k + 1) (k + 1))) := by
    rw [case2_odd_subcase_identity hk, mul_div_cancel₀ _ (by norm_num)]
    have hint : (0 : ℤ) < -2 * (-1 : ℤ) ^ k + 2 * Int.lucas (2 * (k : ℤ) - 3) +
        10 * Int.fib k + 5 * Int.fib (-(k : ℤ)) + 5 * Int.lucas (-(k : ℤ)) := by
      rcases eq_or_lt_of_le hk with rfl | hk2
      · simp only [Int.lucas_eq_fib_sub_one_add_fib_add_one]; decide
      · have h4 := five_mul_intFib_neg_add_intLucas_neg k
        have e1 : Int.fib ((k : ℤ) - 1) = (Nat.fib (k - 1) : ℤ) := by
          rw [← Int.fib_natCast]; congr 1; omega
        rw [e1] at h4
        have hluc : (1 : ℤ) ≤ Int.lucas (2 * (k : ℤ) - 3) := by
          rw [show 2 * (k : ℤ) - 3 = ((2 * k - 3 : ℕ) : ℤ) by omega, Int.lucas_natCast]
          exact_mod_cast Nat.lucas_pos (2 * k - 3)
        have hfib : (Nat.fib (k - 1) : ℤ) ≤ (Nat.fib k : ℤ) :=
          Int.ofNat_le.mpr (Nat.fib_mono (by omega))
        have hfk_pos : (1 : ℤ) ≤ (Nat.fib k : ℤ) := Int.ofNat_le.mpr (Nat.fib_pos.mpr hk)
        rw [Int.fib_natCast]
        rcases neg_one_pow_eq_or ℤ k with h | h <;> (rw [h] at h4 ⊢; linarith)
    exact_mod_cast hint
  nlinarith [mul_pos hfk hf2k]

private lemma neg_five_mul_intFib_add_intLucas_one_sub (k : ℕ) :
    -5 * Int.fib (1 - (k : ℤ)) + 5 * Int.lucas (1 - (k : ℤ)) =
      -10 * (-1 : ℤ) ^ k * (Nat.fib k : ℤ) := by
  rw [Int.lucas_eq_fib_sub_one_add_fib_add_one, show 1 - (k : ℤ) + 1 = -(((k : ℤ) - 2)) by ring,
    show 1 - (k : ℤ) - 1 = -(k : ℤ) by ring]
  have hrec := Int.fib_add_two (-(k : ℤ))
  rw [show -(k : ℤ) + 2 = -((k : ℤ) - 2) by ring,
    show -(k : ℤ) + 1 = 1 - (k : ℤ) by ring] at hrec
  rw [hrec, Int.fib_neg_natCast, pow_succ]; ring

/-- Integer Binet identity for the even-index crossover comparison
`g(2k + 2, k + 1) - f(2k + 2, k + 2)`. -/
theorem ten_mul_case2_even_subcase_int (k : ℕ) :
    10 * (((Nat.fib (2 * k + 2) : ℤ) - (Nat.fib (k + 1) : ℤ) - 1) * (Nat.fib k : ℤ) -
        ((Nat.fib (k + 2) : ℤ) - 1) * (Nat.fib (2 * k) : ℤ)) =
      2 * (-1 : ℤ) ^ k + 2 * Int.lucas (2 * (k : ℤ) - 1) - 10 * Int.fib k -
        5 * Int.fib (1 - (k : ℤ)) + 5 * Int.lucas (1 - (k : ℤ)) := by
  have h1 := intFib_mul_add_two_sub_natCast (2 * k : ℕ) k
  rw [show ((2 * k : ℕ) : ℤ) + 2 = (2 * k + 2 : ℕ) by omega,
    show (k : ℤ) + 2 = (k + 2 : ℕ) by omega,
    show ((2 * k : ℕ) : ℤ) - (k : ℤ) = (k : ℤ) by omega,
    Int.fib_natCast, Int.fib_natCast, Int.fib_natCast, Int.fib_natCast] at h1
  have h2 := five_mul_intFib_mul_intFib_natCast (k + 1 : ℕ) k
  rw [show ((k + 1 : ℕ) : ℤ) + (k : ℤ) = 2 * (k : ℤ) + 1 by omega,
    show ((k + 1 : ℕ) : ℤ) - (k : ℤ) = 1 by omega, Int.lucas_one, Int.fib_natCast,
    Int.fib_natCast] at h2
  have h3 : 10 * (Nat.fib (2 * k) : ℤ) - 2 * Int.lucas (2 * (k : ℤ) + 1) =
      2 * Int.lucas (2 * (k : ℤ) + (-1)) := by
    have e1 : (Nat.fib (2 * k) : ℤ) = Int.fib (2 * (k : ℤ) + 0) := by
      rw [← Int.fib_natCast]; congr 1
    rw [e1, Int.fib_add (2 * (k : ℤ)) 0, intLucas_add_const (2 * (k : ℤ)) 1,
      intLucas_add_const (2 * (k : ℤ)) (-1)]
    change 10 * (Int.fib (2 * (k : ℤ) - 1) * 0 + Int.fib (2 * (k : ℤ)) * 1) -
        2 * (Int.fib (2 * (k : ℤ) - 1) * (1 + 0) + Int.fib (2 * (k : ℤ)) * (2 + 1)) =
      2 * (Int.fib (2 * (k : ℤ) - 1) * (0 + -1) + Int.fib (2 * (k : ℤ)) * (1 + 1)); ring
  have h4 := neg_five_mul_intFib_add_intLucas_one_sub k
  rw [show 2 * (k : ℤ) - 1 = 2 * (k : ℤ) + (-1) by ring, Int.fib_natCast]
  have halg : 10 * (((Nat.fib (2 * k + 2) : ℤ) - (Nat.fib (k + 1) : ℤ) - 1) * (Nat.fib k : ℤ) -
      ((Nat.fib (k + 2) : ℤ) - 1) * (Nat.fib (2 * k) : ℤ)) =
      -10 * ((Nat.fib (2 * k) : ℤ) * (Nat.fib (k + 2) : ℤ) -
        (Nat.fib (2 * k + 2) : ℤ) * (Nat.fib k : ℤ)) -
      2 * (5 * (Nat.fib (k + 1) : ℤ) * (Nat.fib k : ℤ)) +
      10 * (Nat.fib (2 * k) : ℤ) - 10 * (Nat.fib k : ℤ) := by ring
  linarith

/-- Even-index crossover identity `F_k F_{2k} (g(2k + 2, k + 1) - f(2k + 2, k + 2)) =
(2 (-1)^k + 2 L_{2k-1} - 10 F_k - 5 F_{1-k} + 5 L_{1-k}) / 10` for `k ≥ 1`. -/
theorem case2_even_subcase_identity {k : ℕ} (hk : 1 ≤ k) :
    (Nat.fib k : ℝ) * (Nat.fib (2 * k) : ℝ) *
        (case2G (2 * k + 2) (k + 1) - case2F (2 * k + 2) (k + 2)) =
      (2 * (-1 : ℝ) ^ k + 2 * (Int.lucas (2 * (k : ℤ) - 1) : ℝ) -
        10 * (Int.fib k : ℝ) - 5 * (Int.fib (1 - (k : ℤ)) : ℝ) +
        5 * (Int.lucas (1 - (k : ℤ)) : ℝ)) / 10 := by
  rw [case2F_def, case2G_def, show k + 2 - 2 = k by omega,
    show 2 * k + 2 - 2 = 2 * k by omega]
  have hfk : (0 : ℝ) < (Nat.fib k : ℝ) := Nat.cast_pos.mpr (Nat.fib_pos.mpr hk)
  have hf2k : (0 : ℝ) < (Nat.fib (2 * k) : ℝ) :=
    Nat.cast_pos.mpr (Nat.fib_pos.mpr (by omega))
  rw [div_sub_div _ _ hf2k.ne' hfk.ne', mul_comm (Nat.fib k : ℝ),
    mul_div_cancel₀ _ (mul_ne_zero hf2k.ne' hfk.ne'), eq_div_iff (by norm_num)]
  have h := ten_mul_case2_even_subcase_int k
  rw [mul_comm ((Nat.fib (k + 2) : ℤ) - 1)] at h
  have hid : (10 : ℝ) * (((Nat.fib (2 * k + 2) : ℝ) - (Nat.fib (k + 1) : ℝ) - 1) *
        (Nat.fib k : ℝ) - (Nat.fib (2 * k) : ℝ) * ((Nat.fib (k + 2) : ℝ) - 1)) =
      2 * (-1 : ℝ) ^ k + 2 * (Int.lucas (2 * (k : ℤ) - 1) : ℝ) -
        10 * (Int.fib k : ℝ) - 5 * (Int.fib (1 - (k : ℤ)) : ℝ) +
        5 * (Int.lucas (1 - (k : ℤ)) : ℝ) := by exact_mod_cast h
  linarith

/-- For every `k ≥ 3`, `f(2k + 2, k + 2) ≤ g(2k + 2, k + 1)`. -/
theorem case2F_even_le_case2G {k : ℕ} (hk : 3 ≤ k) :
    case2F (2 * k + 2) (k + 2) ≤ case2G (2 * k + 2) (k + 1) := by
  have hfk : (0 : ℝ) < (Nat.fib k : ℝ) := Nat.cast_pos.mpr (Nat.fib_pos.mpr (by omega))
  have hf2k : (0 : ℝ) < (Nat.fib (2 * k) : ℝ) :=
    Nat.cast_pos.mpr (Nat.fib_pos.mpr (by omega))
  rw [← sub_nonneg]
  have hnonneg : (0 : ℝ) ≤ 10 * ((Nat.fib k : ℝ) * (Nat.fib (2 * k) : ℝ) *
      (case2G (2 * k + 2) (k + 1) - case2F (2 * k + 2) (k + 2))) := by
    rw [case2_even_subcase_identity (by omega), mul_div_cancel₀ _ (by norm_num)]
    have hint : (0 : ℤ) ≤ 2 * (-1 : ℤ) ^ k + 2 * Int.lucas (2 * (k : ℤ) - 1) -
        10 * Int.fib k - 5 * Int.fib (1 - (k : ℤ)) + 5 * Int.lucas (1 - (k : ℤ)) := by
      rcases lt_or_ge k 6 with hk6 | hk6
      · interval_cases k <;> simp only [Int.lucas_eq_fib_sub_one_add_fib_add_one] <;> decide
      · have h4 := neg_five_mul_intFib_add_intLucas_one_sub k
        have hluc : (Nat.fib (2 * k) : ℤ) ≤ Int.lucas (2 * (k : ℤ) - 1) := by
          rw [Int.lucas_eq_fib_sub_one_add_fib_add_one,
            show 2 * (k : ℤ) - 1 - 1 = (2 * k - 2 : ℕ) by omega,
            show 2 * (k : ℤ) - 1 + 1 = (2 * k : ℕ) by omega, Int.fib_natCast, Int.fib_natCast]
          have : (0 : ℤ) ≤ (Nat.fib (2 * k - 2) : ℤ) := Int.natCast_nonneg _; linarith
        have hprod : 13 * Nat.fib k ≤ Nat.fib (2 * k) := by
          have hm := fib_mul_fib_le_fib_add (k - 1) k
          rw [show k - 1 + 1 = k by omega, show k - 1 + k + 1 = 2 * k by omega] at hm
          have := (show 13 ≤ Nat.fib 7 by decide).trans (Nat.fib_mono (show 7 ≤ k + 1 by omega))
          nlinarith
        have hprod_z : 13 * (Nat.fib k : ℤ) ≤ (Nat.fib (2 * k) : ℤ) := by exact_mod_cast hprod
        have hfk_pos : (1 : ℤ) ≤ (Nat.fib k : ℤ) := Int.ofNat_le.mpr (Nat.fib_pos.mpr (by omega))
        rw [Int.fib_natCast]
        rcases neg_one_pow_eq_or ℤ k with h | h <;> (rw [h] at h4 ⊢; linarith)
    exact_mod_cast hint
  nlinarith [mul_pos hfk hf2k]

private lemma sqrt_lt_of_lt_sq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x < y ^ 2) :
    Real.sqrt x < y := by
  rw [← Real.sqrt_sq hy]; exact Real.sqrt_lt_sqrt hx h

private lemma goldenRatio_sq_lt_twenty_one_div_eight : Real.goldenRatio ^ 2 < 21 / 8 := by
  rw [Real.goldenRatio_sq, Real.goldenRatio]
  linarith [sqrt_lt_of_lt_sq (x := 5) (y := 9 / 4) (by norm_num) (by norm_num) (by norm_num)]

private lemma goldenRatio_sq_sub_three_div_sqrt_le {n : ℕ} {m q : ℝ}
    (hn : 1 ≤ n) (hm : 0 < m) (hnm : (n : ℝ) ≤ m ^ 2) (hq : 21 / 8 - 3 / m ≤ q) :
    Real.goldenRatio ^ 2 - 3 / Real.sqrt (n : ℝ) ≤ q := by
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hsqrt_le : Real.sqrt (n : ℝ) ≤ m := by
    rw [← Real.sqrt_sq hm.le]; exact Real.sqrt_le_sqrt hnm
  have hdiv : 3 / m ≤ 3 / Real.sqrt (n : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) hsqrt_pos hsqrt_le
  linarith [goldenRatio_sq_lt_twenty_one_div_eight]

private lemma inv_le_div_sqrt_of_mul_le_sq {n a : ℕ} {c : ℝ}
    (hn : 1 ≤ n) (ha : 1 ≤ a) (hc : 0 < c) (h : c ^ 2 * (n : ℝ) ≤ (a : ℝ) ^ 2) :
    1 / (a : ℝ) ≤ (1 / c) / Real.sqrt (n : ℝ) := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hle : c * Real.sqrt (n : ℝ) ≤ (a : ℝ) := by
    rw [← Real.sqrt_sq ha_pos.le, ← Real.sqrt_sq hc.le, ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt h
  rw [div_div]
  exact div_le_div_of_nonneg_left (by norm_num) (mul_pos hc hsqrt_pos) hle

private lemma div_le_mul_div_sqrt_of_sq_mul_le {n a b : ℕ} {c : ℝ}
    (hn : 1 ≤ n) (hb : 1 ≤ b) (hc : 0 < c) (h : (a : ℝ) ^ 2 * (n : ℝ) ≤ c ^ 2 * (b : ℝ) ^ 2) :
    (a : ℝ) / (b : ℝ) ≤ c / Real.sqrt (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  rw [div_le_div_iff₀ hb_pos hsqrt_pos]
  have h1 : ((a : ℝ) * Real.sqrt (n : ℝ)) ^ 2 ≤ (c * (b : ℝ)) ^ 2 := by
    calc ((a : ℝ) * Real.sqrt (n : ℝ)) ^ 2
        = (a : ℝ) ^ 2 * (Real.sqrt (n : ℝ)) ^ 2 := by ring
      _ = (a : ℝ) ^ 2 * (n : ℝ) := by rw [Real.sq_sqrt hn_pos.le]
      _ ≤ (c * (b : ℝ)) ^ 2 := by linarith
  nlinarith [mul_nonneg (Nat.cast_nonneg a) hsqrt_pos.le, mul_pos hc hb_pos]

private lemma case2_bound_small {i j : ℕ} (hi5 : 5 ≤ i) (hi8 : i ≤ 8)
    (hj3 : 3 ≤ j) (hji : j ≤ i - 2) :
    Real.goldenRatio ^ 2 - 3 / Real.sqrt ((Nat.fib i - Nat.fib j - 1 : ℕ) : ℝ) ≤
      max (case2F i j) (case2G i j) := by
  interval_cases i
  · interval_cases j; exact goldenRatio_sq_sub_three_div_sqrt_le (m := 3 / 2)
      (by decide) (by norm_num) (by norm_num) (by norm_num [case2F, case2G])
  · interval_cases j <;> exact goldenRatio_sq_sub_three_div_sqrt_le (m := 5 / 2)
      (by decide) (by norm_num) (by norm_num) (by norm_num [case2F, case2G])
  · interval_cases j <;> exact goldenRatio_sq_sub_three_div_sqrt_le (m := 7 / 2)
      (by decide) (by norm_num) (by norm_num) (by norm_num [case2F, case2G])
  · interval_cases j <;> exact goldenRatio_sq_sub_three_div_sqrt_le (m := 9 / 2)
      (by decide) (by norm_num) (by norm_num) (by norm_num [case2F, case2G])

private lemma case2_bound_even {k j n : ℕ} (hk : 4 ≤ k) (hj3 : 3 ≤ j)
    (hn : n = Nat.fib (2 * k + 2) - Nat.fib j - 1) (hn_pos : 1 ≤ n)
    (hn_le_fi : n ≤ Nat.fib (2 * k + 2)) :
    Real.goldenRatio ^ 2 - 3 / Real.sqrt (n : ℝ) ≤
      max (case2F (2 * k + 2) j) (case2G (2 * k + 2) j) := by
  have hmin : case2F (2 * k + 2) (k + 2) ≤ max (case2F (2 * k + 2) j) (case2G (2 * k + 2) j) := by
    have hceil := min_case2_ceil_half_le_max (i := 2 * k + 2) (j := j) (by omega)
    rw [show (2 * k + 2 + 1) / 2 = k + 1 by omega] at hceil
    exact (le_min (case2F_even_le_case2G (by omega)) le_rfl).trans hceil
  refine le_trans ?_ hmin
  rw [case2F_def, show k + 2 - 2 = k by omega, sub_div]
  have h1 := goldenRatio_sq_add_lt_fib_add_two_div (i := k) (by omega)
  have hpow : (-1 : ℝ) ≤ (-1 : ℝ) ^ k := by
    rcases neg_one_pow_eq_or ℝ k with h | h <;> linarith
  have hf2k_pos : (0 : ℝ) < (Nat.fib (2 * k) : ℝ) :=
    Nat.cast_pos.mpr (Nat.fib_pos.mpr (by omega))
  have hdiv_pow : -(1 / (Nat.fib (2 * k) : ℝ)) ≤ (-1 : ℝ) ^ k / (Nat.fib (2 * k) : ℝ) := by
    rw [← neg_div]; exact div_le_div_of_nonneg_right hpow hf2k_pos.le
  have h2 : 1 / (Nat.fib (2 * k) : ℝ) ≤ (1 / Real.sqrt 8) / Real.sqrt (n : ℝ) := by
    refine inv_le_div_sqrt_of_mul_le_sq hn_pos (Nat.fib_pos.mpr (by omega)) (by positivity) ?_
    rw [Real.sq_sqrt (by norm_num)]
    exact_mod_cast (Nat.mul_le_mul_left 8 hn_le_fi).trans (eight_mul_fib_le_fib_sq hk)
  have h3 : 1 / (Nat.fib k : ℝ) ≤ Real.sqrt 6 / Real.sqrt (n : ℝ) := by
    have hfj_ge : 2 ≤ Nat.fib j := (show 2 ≤ Nat.fib 3 by decide).trans (Nat.fib_mono hj3)
    have hn_le_6 : n ≤ 6 * Nat.fib k ^ 2 := by
      rcases eq_or_lt_of_le hk with rfl | hk5
      · have : Nat.fib (2 * 4 + 2) = 55 := by decide
        have : Nat.fib 4 ^ 2 = 9 := by decide
        omega
      · exact hn_le_fi.trans (fib_two_mul_add_two_le hk5)
    simpa using div_le_mul_div_sqrt_of_sq_mul_le (a := 1) hn_pos
      (Nat.fib_pos.mpr (by omega)) (by positivity)
      (by rw [Real.sq_sqrt (by norm_num)]; norm_cast; linarith)
  have hsum : 1 / Real.sqrt 8 + Real.sqrt 6 ≤ 3 := by
    have hs8 : (2 : ℝ) < Real.sqrt 8 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hs6 := sqrt_lt_of_lt_sq (x := 6) (y := 5 / 2) (by norm_num) (by norm_num) (by norm_num)
    have := div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 1) (by norm_num) hs8
    linarith
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos)
  have hcomb : (1 / Real.sqrt 8) / Real.sqrt (n : ℝ) + Real.sqrt 6 / Real.sqrt (n : ℝ) ≤
      3 / Real.sqrt (n : ℝ) := by
    rw [← add_div]; exact div_le_div_of_nonneg_right hsum hsqrt_pos.le
  linarith

private lemma case2_bound_odd {m j n : ℕ} (hk : 4 ≤ m) (hn_pos : 1 ≤ n)
    (hn_le_fi : n ≤ Nat.fib (2 * m + 1)) :
    Real.goldenRatio ^ 2 - 3 / Real.sqrt (n : ℝ) ≤
      max (case2F (2 * m + 1) j) (case2G (2 * m + 1) j) := by
  have hmin : case2G (2 * m + 1) (m + 1) ≤ max (case2F (2 * m + 1) j) (case2G (2 * m + 1) j) := by
    have hceil := min_case2_ceil_half_le_max (i := 2 * m + 1) (j := j) (by omega)
    rw [show (2 * m + 1 + 1) / 2 = m + 1 by omega] at hceil
    exact (le_min le_rfl (case2G_odd_lt_case2F (by omega)).le).trans hceil
  refine le_trans ?_ hmin
  have hdecomp : case2G (2 * m + 1) (m + 1) =
      (Nat.fib (2 * m + 1) : ℝ) / (Nat.fib (2 * m - 1) : ℝ) -
        ((Nat.fib (m + 1) : ℝ) + 1) / (Nat.fib (2 * m - 1) : ℝ) := by
    rw [case2G_def, show 2 * m + 1 - 2 = 2 * m - 1 by omega]; ring
  rw [hdecomp]
  have h1 := goldenRatio_sq_add_lt_fib_add_two_div (i := 2 * m - 1) (by omega)
  have hpow_odd : (-1 : ℝ) ^ (2 * m - 1) = -1 := by
    rw [show 2 * m - 1 = 2 * (m - 1) + 1 by omega, pow_add, pow_mul]; norm_num
  rw [show 2 * m - 1 + 2 = 2 * m + 1 by omega,
    show 2 * (2 * m - 1) = 4 * m - 2 by omega, hpow_odd, neg_div] at h1
  have h2 : 1 / (Nat.fib (4 * m - 2) : ℝ) ≤ (1 / 10) / Real.sqrt (n : ℝ) := by
    refine inv_le_div_sqrt_of_mul_le_sq hn_pos (Nat.fib_pos.mpr (by omega)) (by norm_num) ?_
    have h100 := (Nat.mul_le_mul_left 100 hn_le_fi).trans (hundred_mul_fib_le_fib_sq (by omega))
    have h100_r : (100 : ℝ) * (n : ℝ) ≤ (Nat.fib (4 * m - 2) : ℝ) ^ 2 := by exact_mod_cast h100
    linarith
  have h3 : ((Nat.fib (m + 1) : ℝ) + 1) / (Nat.fib (2 * m - 1) : ℝ) ≤
      (Real.sqrt 3 * Real.goldenRatio) / Real.sqrt (n : ℝ) := by
    have h1' := fib_add_two_div_lt_goldenRatio_sq_add (i := 2 * m - 1) (by omega)
    rw [show 2 * m - 1 + 2 = 2 * m + 1 by omega,
      show 2 * (2 * m - 1) = 4 * m - 2 by omega, hpow_odd] at h1'
    have hf4m_pos : (0 : ℝ) < (Nat.fib (4 * m - 2) : ℝ) - -1 := by
      have : (0 : ℝ) ≤ (Nat.fib (4 * m - 2) : ℝ) := Nat.cast_nonneg _; linarith
    have hdiv_neg : (-1 : ℝ) / ((Nat.fib (4 * m - 2) : ℝ) - -1) < 0 :=
      div_neg_of_neg_of_pos (by norm_num) hf4m_pos
    have hratio_le : (Nat.fib (2 * m + 1) : ℝ) ≤
        Real.goldenRatio ^ 2 * (Nat.fib (2 * m - 1) : ℝ) := by
      have hf2m_pos : (0 : ℝ) < (Nat.fib (2 * m - 1) : ℝ) :=
        Nat.cast_pos.mpr (Nat.fib_pos.mpr (by omega))
      rw [← div_le_iff₀ hf2m_pos]; linarith
    have hbnd1 : ((Nat.fib (m + 1) : ℝ) + 1) ^ 2 ≤ 3 * (Nat.fib (2 * m - 1) : ℝ) := by
      exact_mod_cast fib_add_one_add_one_sq_le hk
    have hprod : ((Nat.fib (m + 1) + 1 : ℕ) : ℝ) ^ 2 * (n : ℝ) ≤
        (Real.sqrt 3 * Real.goldenRatio) ^ 2 * (Nat.fib (2 * m - 1) : ℝ) ^ 2 := by
      have hn_r : (n : ℝ) ≤ (Nat.fib (2 * m + 1) : ℝ) := Nat.cast_le.mpr hn_le_fi
      push_cast
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      calc ((Nat.fib (m + 1) : ℝ) + 1) ^ 2 * (n : ℝ)
          ≤ (3 * (Nat.fib (2 * m - 1) : ℝ)) * (Nat.fib (2 * m + 1) : ℝ) :=
            mul_le_mul hbnd1 hn_r (Nat.cast_nonneg n) (by positivity)
        _ ≤ (3 * (Nat.fib (2 * m - 1) : ℝ)) *
            (Real.goldenRatio ^ 2 * (Nat.fib (2 * m - 1) : ℝ)) :=
            mul_le_mul_of_nonneg_left hratio_le (by positivity)
        _ = 3 * Real.goldenRatio ^ 2 * (Nat.fib (2 * m - 1) : ℝ) ^ 2 := by ring
    simpa using div_le_mul_div_sqrt_of_sq_mul_le hn_pos (Nat.fib_pos.mpr (by omega))
      (mul_pos (by positivity) Real.goldenRatio_pos) hprod
  have hsum : 1 / 10 + Real.sqrt 3 * Real.goldenRatio ≤ 3 := by
    have hs3 := sqrt_lt_of_lt_sq (x := 3) (y := 7 / 4) (by norm_num) (by norm_num) (by norm_num)
    have hφ : Real.goldenRatio < 13 / 8 := by
      rw [Real.goldenRatio]
      linarith [sqrt_lt_of_lt_sq (x := 5) (y := 9 / 4) (by norm_num) (by norm_num) (by norm_num)]
    nlinarith [Real.goldenRatio_pos, (by positivity : (0 : ℝ) < Real.sqrt 3)]
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos)
  have hcomb : (1 / 10) / Real.sqrt (n : ℝ) +
      (Real.sqrt 3 * Real.goldenRatio) / Real.sqrt (n : ℝ) ≤ 3 / Real.sqrt (n : ℝ) := by
    rw [← add_div]; exact div_le_div_of_nonneg_right hsum hsqrt_pos.le
  linarith

/-- For every `i ≥ 5`, `3 ≤ j ≤ i - 2`, and `n = F_i - F_j - 1`,
`φ^2 - 3 / √n ≤ max (case2F i j) (case2G i j)`. -/
theorem case2_bound {i j n : ℕ} (hi : 5 ≤ i) (hj3 : 3 ≤ j) (hji : j ≤ i - 2)
    (hn : n = Nat.fib i - Nat.fib j - 1) :
    Real.goldenRatio ^ 2 - 3 / Real.sqrt (n : ℝ) ≤ max (case2F i j) (case2G i j) := by
  have hfi_ge : Nat.fib (j + 2) ≤ Nat.fib i := Nat.fib_mono (by omega)
  have hfib_add : Nat.fib (j + 2) = Nat.fib j + Nat.fib (j + 1) := Nat.fib_add_two
  have hfj1_ge : 3 ≤ Nat.fib (j + 1) :=
    (show 3 ≤ Nat.fib 4 by decide).trans (Nat.fib_mono (by omega))
  have hn_pos : 1 ≤ n := by omega
  have hn_le_fi : n ≤ Nat.fib i := by omega
  rcases lt_or_ge i 9 with hi9 | hi9
  · rw [hn]; exact case2_bound_small hi (by omega) hj3 hji
  · rcases Nat.even_or_odd' i with ⟨m, rfl | rfl⟩
    · have hm : 2 * m = 2 * (m - 1) + 2 := by omega
      rw [hm] at hn hn_le_fi ⊢
      exact case2_bound_even (by omega) hj3 hn hn_pos hn_le_fi
    · exact case2_bound_odd (by omega) hn_pos hn_le_fi

end Case2Crossover

end Papers.arxiv_2302_04640
