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
# Prefixes of the Fibonacci Word: Case 3 Crossover Analysis and Lower Bounds

This module formalizes the rational crossover functions `r(i, j)` (`case3R`) and `s(i, j)`
(`case3S`), their integer cross-difference `ψ(i, j)` (`case3Psi`), strict monotonicity and
antitonicity properties, bilateral Binet identities on `Int.fib` and `Int.lucas`, crossover-point
sign characterizations at `j' = ⌊i / 6⌋`, remainder-modulo-`6` comparison identities, and the
quantitative lower bounds `case3_bound_one` (`j = 1`) and `case3_bound_ge_two` (`j ≥ 2`) for prefix
lengths `n = F_i - F_{2j+1} ∈ B_2` from Section 3 of Jeffrey Shallit, *Prefixes of the Fibonacci
word* (`arXiv:2302.04640v1`), all proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2302_04640.case3R`, `Papers.arxiv_2302_04640.case3S`,
  `Papers.arxiv_2302_04640.case3Psi`:
  crossover functions `r(i, j) = F_{2j+1} / F_{2j-1}`, `s(i, j) = (F_i - F_{2j+1}) / F_{i-2}`, and
  determinant `ψ(i, j) = (F_i - F_{2j+1}) F_{2j-1} - F_{i-2} F_{2j+1}`.
- `Papers.arxiv_2302_04640.case3R_le_case3S_iff_nonneg`,
  `Papers.arxiv_2302_04640.case3R_add_one_sub`, `Papers.arxiv_2302_04640.case3R_lt_succ`,
  `Papers.arxiv_2302_04640.case3R_strictMono`, `Papers.arxiv_2302_04640.case3R_mono`,
  `Papers.arxiv_2302_04640.case3S_add_one_sub`, `Papers.arxiv_2302_04640.case3S_strictAnti`,
  `Papers.arxiv_2302_04640.case3S_anti`, `Papers.arxiv_2302_04640.case3Psi_add_one_sub`,
  `Papers.arxiv_2302_04640.case3Psi_le_succ`:
  sign characterization, forward-difference identities, and monotonicity/antitonicity laws.
- `Papers.arxiv_2302_04640.five_mul_case3Psi_six_mul`,
  `Papers.arxiv_2302_04640.five_mul_case3Psi_six_mul_add_five`,
  `Papers.arxiv_2302_04640.case3Psi_nonneg_of_rem_lt_six`,
  `Papers.arxiv_2302_04640.case3Psi_nonpos_succ_of_rem_lt_six`,
  `Papers.arxiv_2302_04640.case3R_div_six_le_case3S`,
  `Papers.arxiv_2302_04640.case3S_div_six_succ_le_case3R`,
  `Papers.arxiv_2302_04640.min_case3_div_six_le_max`:
  linear Binet evaluations of `ψ(6k, k)` and `ψ(6k + 5, k + 1)`, sign inequalities across residues
  `a < 6`, and crossover reduction to `min (s(i, ⌊i / 6⌋)) (r(i, ⌊i / 6⌋ + 1))`.
- `Papers.arxiv_2302_04640.case3_subcase_a0_identity`,
  `Papers.arxiv_2302_04640.case3_subcase_a1_identity`,
  `Papers.arxiv_2302_04640.case3_subcase_a2_identity`,
  `Papers.arxiv_2302_04640.case3_subcase_a3_identity`,
  `Papers.arxiv_2302_04640.case3S_le_case3R_of_rem_le_three`,
  `Papers.arxiv_2302_04640.case3R_le_case3S_of_rem_ge_four`,
  `Papers.arxiv_2302_04640.case3_bound_one`,
  `Papers.arxiv_2302_04640.case3_bound_ge_two`:
  subcase Binet identities modulo `6`, crossover comparisons, and quantitative Case 3 lower bounds.

## Source correspondence

Corresponds to Section 3, Case 3 (`n ∈ B_2`, lines 479–608, Figure 3 , Equation (4)
) of `arXiv:2302.04640v1` (`mprop6.tex`):
- Section 3, lines 486–491 — `Papers.arxiv_2302_04640.case3R`,
  `Papers.arxiv_2302_04640.case3S`, `Papers.arxiv_2302_04640.case3Psi`,
  `Papers.arxiv_2302_04640.case3R_le_case3S_iff_nonneg`.
- Section 3, lines 504–530 — `Papers.arxiv_2302_04640.case3R_add_one_sub`,
  `Papers.arxiv_2302_04640.case3R_lt_succ`, `Papers.arxiv_2302_04640.case3R_strictMono`,
  `Papers.arxiv_2302_04640.case3R_mono`, `Papers.arxiv_2302_04640.case3S_add_one_sub`,
  `Papers.arxiv_2302_04640.case3S_strictAnti`, `Papers.arxiv_2302_04640.case3S_anti`,
  `Papers.arxiv_2302_04640.case3Psi_add_one_sub`, `Papers.arxiv_2302_04640.case3Psi_le_succ`.
- Section 3, lines 532–552 — `Papers.arxiv_2302_04640.five_mul_case3Psi_six_mul`,
  `Papers.arxiv_2302_04640.five_mul_case3Psi_six_mul_add_five`,
  `Papers.arxiv_2302_04640.case3Psi_nonneg_of_rem_lt_six`,
  `Papers.arxiv_2302_04640.case3Psi_nonpos_succ_of_rem_lt_six`,
  `Papers.arxiv_2302_04640.case3R_div_six_le_case3S`,
  `Papers.arxiv_2302_04640.case3S_div_six_succ_le_case3R`,
  `Papers.arxiv_2302_04640.min_case3_div_six_le_max`.
- Section 3, lines 554–608 — `Papers.arxiv_2302_04640.case3_subcase_a0_identity`,
  `Papers.arxiv_2302_04640.case3_subcase_a1_identity`,
  `Papers.arxiv_2302_04640.case3_subcase_a2_identity`,
  `Papers.arxiv_2302_04640.case3_subcase_a3_identity`,
  `Papers.arxiv_2302_04640.case3S_le_case3R_of_rem_le_three`,
  `Papers.arxiv_2302_04640.case3R_le_case3S_of_rem_ge_four`,
  `Papers.arxiv_2302_04640.case3_bound_one`,
  `Papers.arxiv_2302_04640.case3_bound_ge_two`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_04640

/-! ### Crossover functions, monotonicity, and Binet evaluations -/

section Case3Crossover

private lemma fib_mul_fib_le_fib_add (a b : ℕ) :
    Nat.fib (a + 1) * Nat.fib (b + 1) ≤ Nat.fib (a + b + 1) := by
  rw [Nat.fib_add]; omega

private lemma goldenRatio_sq_lt_twenty_one_div_eight : Real.goldenRatio ^ 2 < 21 / 8 := by
  rw [Real.goldenRatio_sq, Real.goldenRatio]
  have h5 : Real.sqrt 5 < 9 / 4 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9 / 4)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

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

/-- First rational crossover function `r(i, j) = F_{2j+1} / F_{2j-1}` for prefix lengths of the
form `F_i - F_{2j+1}`. -/
noncomputable def case3R (_i j : ℕ) : ℝ := (Nat.fib (2 * j + 1) : ℝ) / (Nat.fib (2 * j - 1) : ℝ)

/-- Definitional unfolding of `case3R`. -/
theorem case3R_def (i j : ℕ) :
    case3R i j = (Nat.fib (2 * j + 1) : ℝ) / (Nat.fib (2 * j - 1) : ℝ) := by
  rfl

/-- Second rational crossover function `s(i, j) = (F_i - F_{2j+1}) / F_{i-2}` for prefix lengths of
the form `F_i - F_{2j+1}`. -/
noncomputable def case3S (i j : ℕ) : ℝ :=
  ((Nat.fib i : ℝ) - (Nat.fib (2 * j + 1) : ℝ)) / (Nat.fib (i - 2) : ℝ)

/-- Definitional unfolding of `case3S`. -/
theorem case3S_def (i j : ℕ) :
    case3S i j = ((Nat.fib i : ℝ) - (Nat.fib (2 * j + 1) : ℝ)) / (Nat.fib (i - 2) : ℝ) := by
  rfl

/-- Integer crossover determinant `ψ(i, j) = (F_i - F_{2j+1}) F_{2j-1} - F_{i-2} F_{2j+1}`. -/
def case3Psi (i j : ℕ) : ℤ :=
  ((Nat.fib i : ℤ) - (Nat.fib (2 * j + 1) : ℤ)) * (Nat.fib (2 * j - 1) : ℤ) -
    (Nat.fib (i - 2) : ℤ) * (Nat.fib (2 * j + 1) : ℤ)

/-- Definitional unfolding of `case3Psi`. -/
theorem case3Psi_def (i j : ℕ) :
    case3Psi i j = ((Nat.fib i : ℤ) - (Nat.fib (2 * j + 1) : ℤ)) * (Nat.fib (2 * j - 1) : ℤ) -
      (Nat.fib (i - 2) : ℤ) * (Nat.fib (2 * j + 1) : ℤ) := by
  rfl

/-- For `i ≥ 3` and `j ≥ 1`, `case3R i j ≤ case3S i j` if and only if `0 ≤ case3Psi i j`. -/
theorem case3R_le_case3S_iff_nonneg {i j : ℕ} (hi : 3 ≤ i) (hj : 1 ≤ j) :
    case3R i j ≤ case3S i j ↔ 0 ≤ case3Psi i j := by
  rw [case3R_def, case3S_def, case3Psi_def]
  have hfi : (0 : ℝ) < (Nat.fib (i - 2) : ℝ) := Nat.cast_pos.mpr (Nat.fib_pos.mpr (by omega))
  have hfj : (0 : ℝ) < (Nat.fib (2 * j - 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.fib_pos.mpr (by omega))
  rw [div_le_div_iff₀ hfj hfi, ← sub_nonneg, mul_comm (Nat.fib (2 * j + 1) : ℝ)]
  exact_mod_cast Iff.rfl

/-- Forward difference `r(i, j + 1) - r(i, j) = 1 / (F_{2j+1} F_{2j-1})` for `j ≥ 1`. -/
theorem case3R_add_one_sub {i j : ℕ} (hj : 1 ≤ j) :
    case3R i (j + 1) - case3R i j =
      1 / ((Nat.fib (2 * j + 1) : ℝ) * (Nat.fib (2 * j - 1) : ℝ)) := by
  rw [case3R_def, case3R_def, show 2 * (j + 1) + 1 = 2 * j + 3 by omega,
    show 2 * (j + 1) - 1 = 2 * j + 1 by omega]
  have h1 : (0 : ℝ) < (Nat.fib (2 * j + 1) : ℝ) := Nat.cast_pos.mpr (Nat.fib_pos.mpr (by omega))
  have h2 : (0 : ℝ) < (Nat.fib (2 * j - 1) : ℝ) := Nat.cast_pos.mpr (Nat.fib_pos.mpr (by omega))
  rw [div_sub_div _ _ h1.ne' h2.ne']; congr 1
  have hid := intFib_mul_add_two_sub_natCast (2 * j - 1 : ℕ) (2 * j + 1)
  rw [show ((2 * j - 1 : ℕ) : ℤ) + 2 = (2 * j + 1 : ℕ) by omega,
    show ((2 * j + 1 : ℕ) : ℤ) + 2 = (2 * j + 3 : ℕ) by omega,
    show ((2 * j - 1 : ℕ) : ℤ) - ((2 * j + 1 : ℕ) : ℤ) = -2 by omega,
    Int.fib_natCast, Int.fib_natCast, Int.fib_natCast] at hid
  change (Nat.fib (2 * j - 1) : ℤ) * (Nat.fib (2 * j + 3) : ℤ) -
    (Nat.fib (2 * j + 1) : ℤ) * (Nat.fib (2 * j + 1) : ℤ) = (-1 : ℤ) ^ (2 * j + 1) * -1 at hid
  have hpow : (-1 : ℤ) ^ (2 * j + 1) * -1 = 1 := by rw [pow_add, pow_mul]; norm_num
  have hnum : (Nat.fib (2 * j + 3) : ℤ) * (Nat.fib (2 * j - 1) : ℤ) -
      (Nat.fib (2 * j + 1) : ℤ) * (Nat.fib (2 * j + 1) : ℤ) = 1 := by linarith
  exact_mod_cast hnum

/-- One-step strict monotonicity `case3R i j < case3R i (j + 1)` for `j ≥ 1`. -/
theorem case3R_lt_succ {i j : ℕ} (hj : 1 ≤ j) : case3R i j < case3R i (j + 1) := by
  rw [← sub_pos, case3R_add_one_sub hj]
  have h1 : (0 : ℝ) < (Nat.fib (2 * j + 1) : ℝ) := Nat.cast_pos.mpr (Nat.fib_pos.mpr (by omega))
  have h2 : (0 : ℝ) < (Nat.fib (2 * j - 1) : ℝ) := Nat.cast_pos.mpr (Nat.fib_pos.mpr (by omega))
  positivity

/-- Strict monotonicity of `case3R` in `j` for `1 ≤ j₁ < j₂`. -/
theorem case3R_strictMono {i j₁ j₂ : ℕ} (hj₁ : 1 ≤ j₁) (h : j₁ < j₂) :
    case3R i j₁ < case3R i j₂ := by
  induction j₂, h using Nat.le_induction with
  | base => exact case3R_lt_succ hj₁
  | succ k hk ih => exact ih.trans (case3R_lt_succ (by omega))

/-- Monotonicity of `case3R` in `j` for `1 ≤ j₁ ≤ j₂`. -/
theorem case3R_mono {i j₁ j₂ : ℕ} (hj₁ : 1 ≤ j₁) (h : j₁ ≤ j₂) :
    case3R i j₁ ≤ case3R i j₂ := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · exact le_rfl
  · exact (case3R_strictMono hj₁ hlt).le

/-- Forward difference `s(i, j + 1) - s(i, j) = (F_{2j+1} - F_{2j+3}) / F_{i-2}`. -/
theorem case3S_add_one_sub (i j : ℕ) :
    case3S i (j + 1) - case3S i j =
      ((Nat.fib (2 * j + 1) : ℝ) - (Nat.fib (2 * j + 3) : ℝ)) / (Nat.fib (i - 2) : ℝ) := by
  rw [case3S_def, case3S_def, show 2 * (j + 1) + 1 = 2 * j + 3 by omega]; ring

/-- Strict antitonicity of `case3S` in `j` for `i ≥ 3` and `j₁ < j₂`. -/
theorem case3S_strictAnti {i j₁ j₂ : ℕ} (hi : 3 ≤ i) (h : j₁ < j₂) :
    case3S i j₂ < case3S i j₁ := by
  rw [case3S_def, case3S_def]
  have hfi : (0 : ℝ) < (Nat.fib (i - 2) : ℝ) := Nat.cast_pos.mpr (Nat.fib_pos.mpr (by omega))
  rw [div_lt_div_iff_of_pos_right hfi]
  have h1 : Nat.fib (2 * j₁ + 1) ≤ Nat.fib (2 * j₁ + 2) := Nat.fib_le_fib_succ
  have h2 : Nat.fib (2 * j₁ + 2) < Nat.fib (2 * j₂ + 1) :=
    (Nat.fib_lt_fib (by omega)).mpr (by omega)
  have hlt_r : (Nat.fib (2 * j₁ + 1) : ℝ) < (Nat.fib (2 * j₂ + 1) : ℝ) :=
    Nat.cast_lt.mpr (h1.trans_lt h2)
  linarith

/-- Antitonicity of `case3S` in `j` for `i ≥ 3` and `j₁ ≤ j₂`. -/
theorem case3S_anti {i j₁ j₂ : ℕ} (hi : 3 ≤ i) (h : j₁ ≤ j₂) :
    case3S i j₂ ≤ case3S i j₁ := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · exact le_rfl
  · exact (case3S_strictAnti hi hlt).le

/-- Forward difference `ψ(i + 1, j) - ψ(i, j) = F_{i-2j-2}` in `i` for `j ≥ 1` and `i ≥ 2j + 2`. -/
theorem case3Psi_add_one_sub {i j : ℕ} (hj : 1 ≤ j) (hi : 2 * j + 2 ≤ i) :
    case3Psi (i + 1) j - case3Psi i j = (Nat.fib (i - 2 * j - 2) : ℤ) := by
  rw [case3Psi_def, case3Psi_def, show i + 1 - 2 = i - 1 by omega]
  have hr1 : (Nat.fib (i + 1) : ℤ) - (Nat.fib i : ℤ) = (Nat.fib (i - 1) : ℤ) := by
    have h := Nat.fib_add_two (n := i - 1)
    rw [show i - 1 + 2 = i + 1 by omega, show i - 1 + 1 = i by omega] at h; omega
  have hr2 : (Nat.fib (i - 1) : ℤ) - (Nat.fib (i - 2) : ℤ) = (Nat.fib (i - 3) : ℤ) := by
    have h := Nat.fib_add_two (n := i - 3)
    rw [show i - 3 + 2 = i - 1 by omega, show i - 3 + 1 = i - 2 by omega] at h; omega
  have hid := intFib_mul_add_two_sub_natCast (i - 3 : ℕ) (2 * j - 1)
  rw [show ((i - 3 : ℕ) : ℤ) + 2 = (i - 1 : ℕ) by omega,
    show ((2 * j - 1 : ℕ) : ℤ) + 2 = (2 * j + 1 : ℕ) by omega,
    show ((i - 3 : ℕ) : ℤ) - ((2 * j - 1 : ℕ) : ℤ) = (i - 2 * j - 2 : ℕ) by omega,
    Int.fib_natCast, Int.fib_natCast, Int.fib_natCast, Int.fib_natCast, Int.fib_natCast] at hid
  have hpow : (-1 : ℤ) ^ (2 * j - 1) = -1 := by
    rw [show 2 * j - 1 = 2 * (j - 1) + 1 by omega, pow_add, pow_mul]; norm_num
  rw [hpow] at hid
  have halg : ((Nat.fib (i + 1) : ℤ) - (Nat.fib (2 * j + 1) : ℤ)) * (Nat.fib (2 * j - 1) : ℤ) -
      (Nat.fib (i - 1) : ℤ) * (Nat.fib (2 * j + 1) : ℤ) -
      (((Nat.fib i : ℤ) - (Nat.fib (2 * j + 1) : ℤ)) * (Nat.fib (2 * j - 1) : ℤ) -
        (Nat.fib (i - 2) : ℤ) * (Nat.fib (2 * j + 1) : ℤ)) =
      ((Nat.fib (i + 1) : ℤ) - (Nat.fib i : ℤ)) * (Nat.fib (2 * j - 1) : ℤ) -
        ((Nat.fib (i - 1) : ℤ) - (Nat.fib (i - 2) : ℤ)) * (Nat.fib (2 * j + 1) : ℤ) := by ring
  rw [halg, hr1, hr2]; linarith

/-- Monotonicity `case3Psi i j ≤ case3Psi (i + 1) j` in `i` for `j ≥ 1` and `i ≥ 2j + 2`. -/
theorem case3Psi_le_succ {i j : ℕ} (hj : 1 ≤ j) (hi : 2 * j + 2 ≤ i) :
    case3Psi i j ≤ case3Psi (i + 1) j := by
  rw [← sub_nonneg, case3Psi_add_one_sub hj hi]
  exact Int.natCast_nonneg _

private lemma case3Psi_mono {i₁ i₂ j : ℕ} (hj : 1 ≤ j) (hi₁ : 2 * j + 2 ≤ i₁) (h : i₁ ≤ i₂) :
    case3Psi i₁ j ≤ case3Psi i₂ j := by
  induction i₂, h using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih => exact ih.trans (case3Psi_le_succ hj (hi₁.trans hm))

/-- Linear Binet identity `5 ψ(6k, k) = L_{4k-2} - 3` for `k ≥ 1`. -/
theorem five_mul_case3Psi_six_mul {k : ℕ} (hk : 1 ≤ k) :
    5 * case3Psi (6 * k) k = Int.lucas (4 * (k : ℤ) - 2) - 3 := by
  rw [case3Psi_def]
  have hpow : (-1 : ℤ) ^ (2 * k - 1) = -1 := by
    rw [show 2 * k - 1 = 2 * (k - 1) + 1 by omega, pow_add, pow_mul]; norm_num
  have h1 := intFib_mul_add_two_sub_natCast (6 * k - 2 : ℕ) (2 * k - 1)
  rw [show ((6 * k - 2 : ℕ) : ℤ) + 2 = (6 * k : ℕ) by omega,
    show ((2 * k - 1 : ℕ) : ℤ) + 2 = (2 * k + 1 : ℕ) by omega,
    show ((6 * k - 2 : ℕ) : ℤ) - ((2 * k - 1 : ℕ) : ℤ) = 4 * (k : ℤ) + (-1) by omega,
    Int.fib_natCast, Int.fib_natCast, Int.fib_natCast, Int.fib_natCast, hpow] at h1
  have h2 := five_mul_intFib_mul_intFib_natCast (2 * k + 1 : ℕ) (2 * k - 1)
  rw [show ((2 * k + 1 : ℕ) : ℤ) + ((2 * k - 1 : ℕ) : ℤ) = 4 * (k : ℤ) + 0 by omega,
    show ((2 * k + 1 : ℕ) : ℤ) - ((2 * k - 1 : ℕ) : ℤ) = 2 by omega, hpow,
    Int.lucas_two, Int.fib_natCast, Int.fib_natCast] at h2
  have h3 : 5 * Int.fib (4 * (k : ℤ) + (-1)) - Int.lucas (4 * (k : ℤ) + 0) =
      Int.lucas (4 * (k : ℤ) + (-2)) := by
    rw [Int.fib_add (4 * (k : ℤ)) (-1), intLucas_add_const (4 * (k : ℤ)) 0,
      intLucas_add_const (4 * (k : ℤ)) (-2)]
    change 5 * (Int.fib (4 * (k : ℤ) - 1) * 1 + Int.fib (4 * (k : ℤ)) * 0) -
        (Int.fib (4 * (k : ℤ) - 1) * (1 + 1) + Int.fib (4 * (k : ℤ)) * (1 + 0)) =
      Int.fib (4 * (k : ℤ) - 1) * (1 + 2) + Int.fib (4 * (k : ℤ)) * (0 + -1); ring
  rw [show 4 * (k : ℤ) - 2 = 4 * (k : ℤ) + (-2) by ring]
  have halg : 5 * (((Nat.fib (6 * k) : ℤ) - (Nat.fib (2 * k + 1) : ℤ)) *
        (Nat.fib (2 * k - 1) : ℤ) -
      (Nat.fib (6 * k - 2) : ℤ) * (Nat.fib (2 * k + 1) : ℤ)) =
      -5 * ((Nat.fib (6 * k - 2) : ℤ) * (Nat.fib (2 * k + 1) : ℤ) -
        (Nat.fib (6 * k) : ℤ) * (Nat.fib (2 * k - 1) : ℤ)) -
      5 * (Nat.fib (2 * k + 1) : ℤ) * (Nat.fib (2 * k - 1) : ℤ) := by ring
  linarith

/-- Linear Binet identity `5 ψ(6k + 5, k + 1) = -L_{4k} - 3` for all `k : ℕ`. -/
theorem five_mul_case3Psi_six_mul_add_five (k : ℕ) :
    5 * case3Psi (6 * k + 5) (k + 1) = -Int.lucas (4 * (k : ℤ)) - 3 := by
  rw [case3Psi_def, show 6 * k + 5 - 2 = 6 * k + 3 by omega,
    show 2 * (k + 1) + 1 = 2 * k + 3 by omega, show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
  have hpow : (-1 : ℤ) ^ (2 * k + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
  have h1 := intFib_mul_add_two_sub_natCast (6 * k + 3 : ℕ) (2 * k + 1)
  rw [show ((6 * k + 3 : ℕ) : ℤ) + 2 = (6 * k + 5 : ℕ) by omega,
    show ((2 * k + 1 : ℕ) : ℤ) + 2 = (2 * k + 3 : ℕ) by omega,
    show ((6 * k + 3 : ℕ) : ℤ) - ((2 * k + 1 : ℕ) : ℤ) = 4 * (k : ℤ) + 2 by omega,
    Int.fib_natCast, Int.fib_natCast, Int.fib_natCast, Int.fib_natCast, hpow] at h1
  have h2 := five_mul_intFib_mul_intFib_natCast (2 * k + 3 : ℕ) (2 * k + 1)
  rw [show ((2 * k + 3 : ℕ) : ℤ) + ((2 * k + 1 : ℕ) : ℤ) = 4 * (k : ℤ) + 4 by omega,
    show ((2 * k + 3 : ℕ) : ℤ) - ((2 * k + 1 : ℕ) : ℤ) = 2 by omega, hpow,
    Int.lucas_two, Int.fib_natCast, Int.fib_natCast] at h2
  have h3 : 5 * Int.fib (4 * (k : ℤ) + 2) - Int.lucas (4 * (k : ℤ) + 4) =
      -Int.lucas (4 * (k : ℤ) + 0) := by
    rw [Int.fib_add (4 * (k : ℤ)) 2, intLucas_add_const (4 * (k : ℤ)) 4,
      intLucas_add_const (4 * (k : ℤ)) 0]
    change 5 * (Int.fib (4 * (k : ℤ) - 1) * 1 + Int.fib (4 * (k : ℤ)) * 2) -
        (Int.fib (4 * (k : ℤ) - 1) * (5 + 2) + Int.fib (4 * (k : ℤ)) * (8 + 3)) =
      -(Int.fib (4 * (k : ℤ) - 1) * (1 + 1) + Int.fib (4 * (k : ℤ)) * (1 + 0)); ring
  rw [show 4 * (k : ℤ) = 4 * (k : ℤ) + 0 by ring]
  have halg : 5 * (((Nat.fib (6 * k + 5) : ℤ) - (Nat.fib (2 * k + 3) : ℤ)) *
        (Nat.fib (2 * k + 1) : ℤ) -
      (Nat.fib (6 * k + 3) : ℤ) * (Nat.fib (2 * k + 3) : ℤ)) =
      -5 * ((Nat.fib (6 * k + 3) : ℤ) * (Nat.fib (2 * k + 3) : ℤ) -
        (Nat.fib (6 * k + 5) : ℤ) * (Nat.fib (2 * k + 1) : ℤ)) -
      5 * (Nat.fib (2 * k + 3) : ℤ) * (Nat.fib (2 * k + 1) : ℤ) := by ring
  linarith

/-- For every `k ≥ 1` and `a < 6`, `0 ≤ ψ(6k + a, k)`. -/
theorem case3Psi_nonneg_of_rem_lt_six {k a : ℕ} (hk : 1 ≤ k) (ha : a < 6) :
    0 ≤ case3Psi (6 * k + a) k := by
  have h0 : 0 ≤ case3Psi (6 * k) k := by
    suffices h : 0 ≤ 5 * case3Psi (6 * k) k by omega
    rw [five_mul_case3Psi_six_mul hk]
    have hluc : (3 : ℤ) ≤ Int.lucas (4 * (k : ℤ) - 2) := by
      rw [show 4 * (k : ℤ) - 2 = ((4 * k - 2 : ℕ) : ℤ) by omega, Int.lucas_natCast]
      have h2 : 3 ≤ Nat.lucas (4 * k - 2) := by
        rw [← Nat.lucas_two]
        exact Nat.lucas_strictMonoOn.monotoneOn (by simp : (1 : ℕ) ≤ 2)
          (show 1 ≤ 4 * k - 2 by omega) (by omega)
      exact_mod_cast h2
    omega
  interval_cases a
  · simpa using h0
  · exact h0.trans (case3Psi_mono hk (by omega) (by omega))
  · exact h0.trans (case3Psi_mono hk (by omega) (by omega))
  · exact h0.trans (case3Psi_mono hk (by omega) (by omega))
  · exact h0.trans (case3Psi_mono hk (by omega) (by omega))
  · exact h0.trans (case3Psi_mono hk (by omega) (by omega))

private lemma case3Psi_neg_succ_of_rem_lt_six {k a : ℕ} (ha : a < 6) :
    case3Psi (6 * k + a) (k + 1) < 0 := by
  rcases eq_or_ne k 0 with rfl | hk0
  · interval_cases a <;> decide
  · have h5 : case3Psi (6 * k + 5) (k + 1) < 0 := by
      suffices h : 5 * case3Psi (6 * k + 5) (k + 1) < 0 by omega
      rw [five_mul_case3Psi_six_mul_add_five]
      have hluc : 0 < Int.lucas (4 * (k : ℤ)) := by
        rw [show 4 * (k : ℤ) = 2 * (2 * (k : ℤ)) by ring]
        exact Int.lucas_two_mul_pos (2 * (k : ℤ))
      omega
    exact (case3Psi_mono (by omega) (by omega) (by omega)).trans_lt h5

/-- For every `k : ℕ` and `a < 6`, `ψ(6k + a, k + 1) ≤ 0`. -/
theorem case3Psi_nonpos_succ_of_rem_lt_six {k a : ℕ} (ha : a < 6) :
    case3Psi (6 * k + a) (k + 1) ≤ 0 :=
  (case3Psi_neg_succ_of_rem_lt_six ha).le

/-- At `j' = ⌊i / 6⌋ = i / 6`, `r(i, j') ≤ s(i, j')` holds for every `i ≥ 6`. -/
theorem case3R_div_six_le_case3S {i : ℕ} (hi : 6 ≤ i) :
    case3R i (i / 6) ≤ case3S i (i / 6) := by
  rw [case3R_le_case3S_iff_nonneg (by omega) (by omega)]
  have h := case3Psi_nonneg_of_rem_lt_six (k := i / 6) (a := i % 6)
    (by omega) (Nat.mod_lt i (by omega))
  rwa [Nat.div_add_mod] at h

/-- At `j' + 1 = i / 6 + 1`, `s(i, j' + 1) ≤ r(i, j' + 1)` holds for every `i ≥ 3`. -/
theorem case3S_div_six_succ_le_case3R {i : ℕ} (hi : 3 ≤ i) :
    case3S i (i / 6 + 1) ≤ case3R i (i / 6 + 1) := by
  have hneg := case3Psi_neg_succ_of_rem_lt_six (k := i / 6) (Nat.mod_lt i (by omega))
  rw [Nat.div_add_mod] at hneg
  by_contra hlt
  push Not at hlt
  exact hneg.not_ge ((case3R_le_case3S_iff_nonneg hi (by omega)).mp hlt.le)

/-- For every `i ≥ 3` and `j : ℕ`, `max (r(i, j)) (s(i, j))` is bounded below by
`min (s(i, i / 6)) (r(i, i / 6 + 1))`. -/
theorem min_case3_div_six_le_max {i j : ℕ} (hi : 3 ≤ i) :
    min (case3S i (i / 6)) (case3R i (i / 6 + 1)) ≤
      max (case3R i j) (case3S i j) := by
  rcases le_or_gt j (i / 6) with hj | hj
  · exact (min_le_left _ _).trans ((case3S_anti hi hj).trans (le_max_right _ _))
  · exact (min_le_right _ _).trans
      ((case3R_mono (by omega) (by omega)).trans (le_max_left _ _))

/-! ### Remainder-modulo-6 crossover identities and quantitative lower bounds -/

private lemma five_mul_fib_odd_sq_eq (k : ℕ) :
    5 * (Nat.fib (2 * k + 1) : ℤ) ^ 2 =
      3 * Int.fib (4 * (k : ℤ) - 1) + 4 * Int.fib (4 * (k : ℤ)) + 2 := by
  have h := five_mul_intFib_mul_intFib_natCast (2 * k + 1 : ℕ) (2 * k + 1)
  have hpow : (-1 : ℤ) ^ (2 * k + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
  rw [show ((2 * k + 1 : ℕ) : ℤ) + ((2 * k + 1 : ℕ) : ℤ) = 4 * (k : ℤ) + 2 by omega,
    sub_self, Int.lucas_zero, hpow, Int.fib_natCast, intLucas_add_const (4 * (k : ℤ)) 2] at h
  change 5 * (Nat.fib (2 * k + 1) : ℤ) * (Nat.fib (2 * k + 1) : ℤ) =
    (Int.fib (4 * (k : ℤ) - 1) * (2 + 1) + Int.fib (4 * (k : ℤ)) * (3 + 1)) - -1 * 2 at h
  linarith

private lemma intLucas_four_mul_sub_three_eq (k : ℕ) :
    Int.lucas (4 * (k : ℤ) - 3) = -4 * Int.fib (4 * (k : ℤ) - 1) + 3 * Int.fib (4 * (k : ℤ)) := by
  rw [show 4 * (k : ℤ) - 3 = 4 * (k : ℤ) + (-3) by ring, intLucas_add_const (4 * (k : ℤ)) (-3)]
  change Int.fib (4 * (k : ℤ) - 1) * (-1 + -3) + Int.fib (4 * (k : ℤ)) * (1 + 2) =
    -4 * Int.fib (4 * (k : ℤ) - 1) + 3 * Int.fib (4 * (k : ℤ)); ring

private lemma case3_subcase_a_num {k a : ℕ} (ha : 3 ≤ 6 * k + a) :
    (Nat.fib (2 * k + 1) : ℝ) * (Nat.fib (6 * k + a - 2) : ℝ) *
        (case3R (6 * k + a) (k + 1) - case3S (6 * k + a) k) =
      ((-Int.fib (4 * (k : ℤ) + ((a : ℤ) - 3)) + (Nat.fib (2 * k + 1) : ℤ) ^ 2 : ℤ) : ℝ) := by
  rw [case3R_def, case3S_def, show 2 * (k + 1) + 1 = 2 * k + 3 by omega,
    show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
  have hf1 : (0 : ℝ) < (Nat.fib (2 * k + 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.fib_pos.mpr (by omega))
  have hf2 : (0 : ℝ) < (Nat.fib (6 * k + a - 2) : ℝ) :=
    Nat.cast_pos.mpr (Nat.fib_pos.mpr (by omega))
  rw [div_sub_div _ _ hf1.ne' hf2.ne', mul_div_cancel₀ _ (mul_ne_zero hf1.ne' hf2.ne')]
  have h1 := intFib_mul_add_two_sub_natCast (6 * k + a - 2 : ℕ) (2 * k + 1)
  have hpow : (-1 : ℤ) ^ (2 * k + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
  rw [show ((6 * k + a - 2 : ℕ) : ℤ) + 2 = (6 * k + a : ℕ) by omega,
    show ((2 * k + 1 : ℕ) : ℤ) + 2 = (2 * k + 3 : ℕ) by omega,
    show ((6 * k + a - 2 : ℕ) : ℤ) - ((2 * k + 1 : ℕ) : ℤ) =
      4 * (k : ℤ) + ((a : ℤ) - 3) by omega,
    hpow, Int.fib_natCast, Int.fib_natCast, Int.fib_natCast, Int.fib_natCast] at h1
  have hint : (Nat.fib (2 * k + 3) : ℤ) * (Nat.fib (6 * k + a - 2) : ℤ) -
      (Nat.fib (2 * k + 1) : ℤ) * ((Nat.fib (6 * k + a) : ℤ) - (Nat.fib (2 * k + 1) : ℤ)) =
      -Int.fib (4 * (k : ℤ) + ((a : ℤ) - 3)) + (Nat.fib (2 * k + 1) : ℤ) ^ 2 := by
    have : (Nat.fib (2 * k + 3) : ℤ) * (Nat.fib (6 * k + a - 2) : ℤ) -
        (Nat.fib (2 * k + 1) : ℤ) * ((Nat.fib (6 * k + a) : ℤ) - (Nat.fib (2 * k + 1) : ℤ)) =
        ((Nat.fib (6 * k + a - 2) : ℤ) * (Nat.fib (2 * k + 3) : ℤ) -
          (Nat.fib (6 * k + a) : ℤ) * (Nat.fib (2 * k + 1) : ℤ)) +
        (Nat.fib (2 * k + 1) : ℤ) ^ 2 := by ring
    linarith
  exact_mod_cast hint

/-- Crossover difference identity `F_{2k+1} F_{6k-2} (r(6k, k + 1) - s(6k, k)) =
(7 L_{4k-3} + 15 F_{4k} + 8) / 20` for `k ≥ 1`. -/
theorem case3_subcase_a0_identity {k : ℕ} (hk : 1 ≤ k) :
    (Nat.fib (2 * k + 1) : ℝ) * (Nat.fib (6 * k - 2) : ℝ) *
        (case3R (6 * k) (k + 1) - case3S (6 * k) k) =
      (7 * (Int.lucas (4 * (k : ℤ) - 3) : ℝ) + 15 * (Int.fib (4 * (k : ℤ)) : ℝ) + 8) / 20 := by
  simpa using (by
    rw [case3_subcase_a_num (a := 0) (by omega), eq_div_iff (by norm_num)]
    have h1 : Int.fib (4 * (k : ℤ) + ((0 : ℕ) - 3)) =
        2 * Int.fib (4 * (k : ℤ) - 1) - Int.fib (4 * (k : ℤ)) := by
      rw [show ((0 : ℕ) : ℤ) - 3 = -3 by ring, Int.fib_add (4 * (k : ℤ)) (-3)]
      change Int.fib (4 * (k : ℤ) - 1) * 2 + Int.fib (4 * (k : ℤ)) * -1 = _; ring
    have h2 := five_mul_fib_odd_sq_eq k
    have h3 := intLucas_four_mul_sub_three_eq k
    have hint : (-Int.fib (4 * (k : ℤ) + ((0 : ℕ) - 3)) + (Nat.fib (2 * k + 1) : ℤ) ^ 2) * 20 =
        7 * Int.lucas (4 * (k : ℤ) - 3) + 15 * Int.fib (4 * (k : ℤ)) + 8 := by linarith
    exact_mod_cast hint :
    (Nat.fib (2 * k + 1) : ℝ) * (Nat.fib (6 * k + 0 - 2) : ℝ) *
        (case3R (6 * k + 0) (k + 1) - case3S (6 * k + 0) k) =
      (7 * (Int.lucas (4 * (k : ℤ) - 3) : ℝ) + 15 * (Int.fib (4 * (k : ℤ)) : ℝ) + 8) / 20)

/-- Crossover difference identity `F_{2k+1} F_{6k-1} (r(6k + 1, k + 1) - s(6k + 1, k)) =
(-2 L_{4k-3} + 5 F_{4k} + 2) / 5` for `k ≥ 1`. -/
theorem case3_subcase_a1_identity {k : ℕ} (hk : 1 ≤ k) :
    (Nat.fib (2 * k + 1) : ℝ) * (Nat.fib (6 * k - 1) : ℝ) *
        (case3R (6 * k + 1) (k + 1) - case3S (6 * k + 1) k) =
      (-2 * (Int.lucas (4 * (k : ℤ) - 3) : ℝ) + 5 * (Int.fib (4 * (k : ℤ)) : ℝ) + 2) / 5 := by
  have h := case3_subcase_a_num (k := k) (a := 1) (by omega)
  rw [show 6 * k + 1 - 2 = 6 * k - 1 by omega] at h
  rw [h, eq_div_iff (by norm_num)]
  have h1 : Int.fib (4 * (k : ℤ) + ((1 : ℕ) - 3)) =
      -Int.fib (4 * (k : ℤ) - 1) + Int.fib (4 * (k : ℤ)) := by
    rw [show ((1 : ℕ) : ℤ) - 3 = -2 by ring, Int.fib_add (4 * (k : ℤ)) (-2)]
    change Int.fib (4 * (k : ℤ) - 1) * -1 + Int.fib (4 * (k : ℤ)) * 1 = _; ring
  have h2 := five_mul_fib_odd_sq_eq k
  have h3 := intLucas_four_mul_sub_three_eq k
  have hint : (-Int.fib (4 * (k : ℤ) + ((1 : ℕ) - 3)) + (Nat.fib (2 * k + 1) : ℤ) ^ 2) * 5 =
      -2 * Int.lucas (4 * (k : ℤ) - 3) + 5 * Int.fib (4 * (k : ℤ)) + 2 := by linarith
  exact_mod_cast hint

/-- Crossover difference identity `F_{2k+1} F_{6k} (r(6k + 2, k + 1) - s(6k + 2, k)) =
(L_{4k-3} + 5 F_{4k} + 4) / 10` for `k ≥ 1`. -/
theorem case3_subcase_a2_identity {k : ℕ} (hk : 1 ≤ k) :
    (Nat.fib (2 * k + 1) : ℝ) * (Nat.fib (6 * k) : ℝ) *
        (case3R (6 * k + 2) (k + 1) - case3S (6 * k + 2) k) =
      ((Int.lucas (4 * (k : ℤ) - 3) : ℝ) + 5 * (Int.fib (4 * (k : ℤ)) : ℝ) + 4) / 10 := by
  have h := case3_subcase_a_num (k := k) (a := 2) (by omega)
  rw [show 6 * k + 2 - 2 = 6 * k by omega] at h
  rw [h, eq_div_iff (by norm_num)]
  have h1 : Int.fib (4 * (k : ℤ) + ((2 : ℕ) - 3)) = Int.fib (4 * (k : ℤ) - 1) := by congr 1
  have h2 := five_mul_fib_odd_sq_eq k
  have h3 := intLucas_four_mul_sub_three_eq k
  have hint : (-Int.fib (4 * (k : ℤ) + ((2 : ℕ) - 3)) + (Nat.fib (2 * k + 1) : ℤ) ^ 2) * 10 =
      Int.lucas (4 * (k : ℤ) - 3) + 5 * Int.fib (4 * (k : ℤ)) + 4 := by linarith
  exact_mod_cast hint

/-- Crossover difference identity `F_{2k+1} F_{6k+1} (r(6k + 3, k + 1) - s(6k + 3, k)) =
(-3 L_{4k-3} + 5 F_{4k} + 8) / 20` for all `k : ℕ`. -/
theorem case3_subcase_a3_identity (k : ℕ) :
    (Nat.fib (2 * k + 1) : ℝ) * (Nat.fib (6 * k + 1) : ℝ) *
        (case3R (6 * k + 3) (k + 1) - case3S (6 * k + 3) k) =
      (-3 * (Int.lucas (4 * (k : ℤ) - 3) : ℝ) + 5 * (Int.fib (4 * (k : ℤ)) : ℝ) + 8) / 20 := by
  have h := case3_subcase_a_num (k := k) (a := 3) (by omega)
  rw [show 6 * k + 3 - 2 = 6 * k + 1 by omega] at h
  rw [h, eq_div_iff (by norm_num)]
  have h1 : Int.fib (4 * (k : ℤ) + ((3 : ℕ) - 3)) = Int.fib (4 * (k : ℤ)) := by congr 1
  have h2 := five_mul_fib_odd_sq_eq k
  have h3 := intLucas_four_mul_sub_three_eq k
  have hint : (-Int.fib (4 * (k : ℤ) + ((3 : ℕ) - 3)) + (Nat.fib (2 * k + 1) : ℤ) ^ 2) * 20 =
      -3 * Int.lucas (4 * (k : ℤ) - 3) + 5 * Int.fib (4 * (k : ℤ)) + 8 := by linarith
  exact_mod_cast hint

/-- For every `k ≥ 1` and `a ≤ 3`, `s(6k + a, k) ≤ r(6k + a, k + 1)`. -/
theorem case3S_le_case3R_of_rem_le_three {k a : ℕ} (hk : 1 ≤ k) (ha : a ≤ 3) :
    case3S (6 * k + a) k ≤ case3R (6 * k + a) (k + 1) := by
  have hf1 : (0 : ℝ) < (Nat.fib (2 * k + 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.fib_pos.mpr (by omega))
  have hf2 : (0 : ℝ) < (Nat.fib (6 * k + a - 2) : ℝ) :=
    Nat.cast_pos.mpr (Nat.fib_pos.mpr (by omega))
  rw [← sub_nonneg]
  have hnonneg : (0 : ℝ) ≤ (Nat.fib (2 * k + 1) : ℝ) * (Nat.fib (6 * k + a - 2) : ℝ) *
      (case3R (6 * k + a) (k + 1) - case3S (6 * k + a) k) := by
    rw [case3_subcase_a_num (by omega)]
    have hint : (0 : ℤ) ≤ -Int.fib (4 * (k : ℤ) + ((a : ℤ) - 3)) +
        (Nat.fib (2 * k + 1) : ℤ) ^ 2 := by
      have h2 := five_mul_fib_odd_sq_eq k
      have heq : 4 * (k : ℤ) + ((a : ℤ) - 3) = (4 * k + a - 3 : ℕ) := by omega
      have heq1 : Int.fib (4 * (k : ℤ) - 1) = (Nat.fib (4 * k - 1) : ℤ) := by
        rw [← Int.fib_natCast]; congr 1; omega
      have heq2 : Int.fib (4 * (k : ℤ)) = (Nat.fib (4 * k) : ℤ) := rfl
      rw [heq, Int.fib_natCast]
      rw [heq1, heq2] at h2
      have hle : (Nat.fib (4 * k + a - 3) : ℤ) ≤ (Nat.fib (4 * k) : ℤ) :=
        Int.ofNat_le.mpr (Nat.fib_mono (by omega))
      have hfib4k : Nat.fib (4 * k) ≤ 2 * Nat.fib (4 * k - 1) := by
        have hrec : Nat.fib (4 * k) = Nat.fib (4 * k - 2) + Nat.fib (4 * k - 1) := by
          simpa [show 4 * k - 2 + 2 = 4 * k by omega,
            show 4 * k - 2 + 1 = 4 * k - 1 by omega] using Nat.fib_add_two (n := 4 * k - 2)
        have hmono := Nat.fib_mono (show 4 * k - 2 ≤ 4 * k - 1 by omega)
        omega
      have hfib4k_z : (Nat.fib (4 * k) : ℤ) ≤ 2 * (Nat.fib (4 * k - 1) : ℤ) := by
        exact_mod_cast hfib4k
      have : (0 : ℤ) ≤ (Nat.fib (4 * k - 1) : ℤ) := Int.natCast_nonneg _
      have : (0 : ℤ) ≤ (Nat.fib (4 * k) : ℤ) := Int.natCast_nonneg _
      linarith
    exact_mod_cast hint
  nlinarith [mul_pos hf1 hf2]

/-- For every `k ≥ 1` and `a ≥ 4`, `r(6k + a, k + 1) ≤ s(6k + a, k)`. -/
theorem case3R_le_case3S_of_rem_ge_four {k a : ℕ} (hk : 1 ≤ k) (ha : 4 ≤ a) :
    case3R (6 * k + a) (k + 1) ≤ case3S (6 * k + a) k := by
  have hf1 : (0 : ℝ) < (Nat.fib (2 * k + 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.fib_pos.mpr (by omega))
  have hf2 : (0 : ℝ) < (Nat.fib (6 * k + a - 2) : ℝ) :=
    Nat.cast_pos.mpr (Nat.fib_pos.mpr (by omega))
  rw [← sub_nonpos]
  have hnonpos : (Nat.fib (2 * k + 1) : ℝ) * (Nat.fib (6 * k + a - 2) : ℝ) *
      (case3R (6 * k + a) (k + 1) - case3S (6 * k + a) k) ≤ 0 := by
    rw [case3_subcase_a_num (by omega)]
    have hint : -Int.fib (4 * (k : ℤ) + ((a : ℤ) - 3)) + (Nat.fib (2 * k + 1) : ℤ) ^ 2 ≤ 0 := by
      have heq : 4 * (k : ℤ) + ((a : ℤ) - 3) = (4 * k + a - 3 : ℕ) := by omega
      rw [heq, Int.fib_natCast]
      have hm := fib_mul_fib_le_fib_add (2 * k) (2 * k)
      rw [show 2 * k + 2 * k + 1 = 4 * k + 1 by omega, ← sq] at hm
      have hle : (Nat.fib (2 * k + 1) : ℤ) ^ 2 ≤ (Nat.fib (4 * k + a - 3) : ℤ) := by
        exact_mod_cast hm.trans (Nat.fib_mono (by omega))
      linarith
    exact_mod_cast hint
  nlinarith [mul_pos hf1 hf2]

/-- For every `i ≥ 5` and `n = F_i - F_3`, `φ^2 - 3 / √n ≤ case3S i 1`. -/
theorem case3_bound_one {i n : ℕ} (hi : 5 ≤ i) (hn : n = Nat.fib i - Nat.fib 3) :
    Real.goldenRatio ^ 2 - 3 / Real.sqrt (n : ℝ) ≤ case3S i 1 := by
  have hfi5 : 5 ≤ Nat.fib i := (show 5 ≤ Nat.fib 5 by decide).trans (Nat.fib_mono hi)
  have hf3 : Nat.fib 3 = 2 := by decide
  have hn_pos : 1 ≤ n := by omega
  have hn_le_sq : n ≤ Nat.fib (i - 2) ^ 2 := by
    subst hn
    rcases lt_or_ge i 7 with hi7 | hi7
    · interval_cases i <;> decide
    · have hr1 : Nat.fib i = Nat.fib (i - 2) + Nat.fib (i - 1) := by
        simpa [show i - 2 + 2 = i by omega, show i - 2 + 1 = i - 1 by omega] using
          Nat.fib_add_two (n := i - 2)
      have hr2 : Nat.fib (i - 1) = Nat.fib (i - 3) + Nat.fib (i - 2) := by
        simpa [show i - 3 + 2 = i - 1 by omega, show i - 3 + 1 = i - 2 by omega] using
          Nat.fib_add_two (n := i - 3)
      have hle : Nat.fib (i - 3) ≤ Nat.fib (i - 2) := Nat.fib_mono (by omega)
      have hge3 : 5 ≤ Nat.fib (i - 2) :=
        (show 5 ≤ Nat.fib 5 by decide).trans (Nat.fib_mono (by omega))
      have hmul : 3 * Nat.fib (i - 2) ≤ Nat.fib (i - 2) * Nat.fib (i - 2) :=
        Nat.mul_le_mul_right _ (by omega)
      rw [sq]; omega
  have hdecomp : case3S i 1 =
      (Nat.fib i : ℝ) / (Nat.fib (i - 2) : ℝ) - 2 * (1 / (Nat.fib (i - 2) : ℝ)) := by
    rw [case3S_def, show 2 * 1 + 1 = 3 by omega, hf3]; norm_num; ring
  rw [hdecomp]
  have h1 := goldenRatio_sq_add_lt_fib_add_two_div (i := i - 2) (by omega)
  rw [show i - 2 + 2 = i by omega] at h1
  have hpow : (-1 : ℝ) ≤ (-1 : ℝ) ^ (i - 2) := by
    rcases neg_one_pow_eq_or ℝ (i - 2) with h | h <;> linarith
  have hf2i_pos : (0 : ℝ) < (Nat.fib (2 * (i - 2)) : ℝ) :=
    Nat.cast_pos.mpr (Nat.fib_pos.mpr (by omega))
  have hdiv_pow : -(1 / (Nat.fib (2 * (i - 2)) : ℝ)) ≤
      (-1 : ℝ) ^ (i - 2) / (Nat.fib (2 * (i - 2)) : ℝ) := by
    rw [← neg_div]; exact div_le_div_of_nonneg_right hpow hf2i_pos.le
  have hfi2_pos : (0 : ℝ) < (Nat.fib (i - 2) : ℝ) :=
    Nat.cast_pos.mpr (Nat.fib_pos.mpr (by omega))
  have hmono : 1 / (Nat.fib (2 * (i - 2)) : ℝ) ≤ 1 / (Nat.fib (i - 2) : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) hfi2_pos (Nat.cast_le.mpr (Nat.fib_mono (by omega)))
  have h2 : 1 / (Nat.fib (i - 2) : ℝ) ≤ 1 / Real.sqrt (n : ℝ) := by
    simpa using inv_le_div_sqrt_of_mul_le_sq (c := 1) hn_pos (Nat.fib_pos.mpr (by omega))
      (by norm_num) (by rw [one_pow, one_mul]; exact_mod_cast hn_le_sq)
  have h3' : 3 / Real.sqrt (n : ℝ) = 3 * (1 / Real.sqrt (n : ℝ)) := by ring
  linarith

private lemma case3_bound_subcase_a {k a j n : ℕ} (hk : 2 ≤ k) (ha3 : a ≤ 3) (hn_pos : 1 ≤ n)
    (hn_le_fi : n ≤ Nat.fib (6 * k + a)) :
    Real.goldenRatio ^ 2 - 3 / Real.sqrt (n : ℝ) ≤
      max (case3R (6 * k + a) j) (case3S (6 * k + a) j) := by
  have hmin : case3S (6 * k + a) k ≤ max (case3R (6 * k + a) j) (case3S (6 * k + a) j) := by
    have hdiv := min_case3_div_six_le_max (i := 6 * k + a) (j := j) (by omega)
    rw [show (6 * k + a) / 6 = k by omega] at hdiv
    exact (le_min le_rfl (case3S_le_case3R_of_rem_le_three (by omega) ha3)).trans hdiv
  refine le_trans ?_ hmin
  rw [case3S_def, sub_div]
  have h1 := goldenRatio_sq_add_lt_fib_add_two_div (i := 6 * k + a - 2) (by omega)
  rw [show 6 * k + a - 2 + 2 = 6 * k + a by omega] at h1
  have hpow : (-1 : ℝ) ≤ (-1 : ℝ) ^ (6 * k + a - 2) := by
    rcases neg_one_pow_eq_or ℝ (6 * k + a - 2) with h | h <;> linarith
  have hf2_pos : (0 : ℝ) < (Nat.fib (2 * (6 * k + a - 2)) : ℝ) :=
    Nat.cast_pos.mpr (Nat.fib_pos.mpr (by omega))
  have hdiv_pow : -(1 / (Nat.fib (2 * (6 * k + a - 2)) : ℝ)) ≤
      (-1 : ℝ) ^ (6 * k + a - 2) / (Nat.fib (2 * (6 * k + a - 2)) : ℝ) := by
    rw [← neg_div]; exact div_le_div_of_nonneg_right hpow hf2_pos.le
  have hf12k_pos : (0 : ℝ) < (Nat.fib (12 * k - 4) : ℝ) :=
    Nat.cast_pos.mpr (Nat.fib_pos.mpr (by omega))
  have hmono1 : 1 / (Nat.fib (2 * (6 * k + a - 2)) : ℝ) ≤ 1 / (Nat.fib (12 * k - 4) : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) hf12k_pos
      (Nat.cast_le.mpr (Nat.fib_mono (by omega)))
  have hn_le_6k3 : n ≤ Nat.fib (6 * k + 3) := hn_le_fi.trans (Nat.fib_mono (by omega))
  have h2 : 1 / (Nat.fib (12 * k - 4) : ℝ) ≤ (1 / 100) / Real.sqrt (n : ℝ) := by
    refine inv_le_div_sqrt_of_mul_le_sq hn_pos (Nat.fib_pos.mpr (by omega)) (by norm_num) ?_
    have h10000 := (Nat.mul_le_mul_left 10000 hn_le_6k3).trans (ten_thousand_mul_fib_le_fib_sq hk)
    have h10000_r : (10000 : ℝ) * (n : ℝ) ≤ (Nat.fib (12 * k - 4) : ℝ) ^ 2 := by
      exact_mod_cast h10000
    linarith
  have h3 : (Nat.fib (2 * k + 1) : ℝ) / (Nat.fib (6 * k + a - 2) : ℝ) ≤
      Real.sqrt 6 / Real.sqrt (n : ℝ) := by
    have hmono2 : (Nat.fib (2 * k + 1) : ℝ) / (Nat.fib (6 * k + a - 2) : ℝ) ≤
        (Nat.fib (2 * k + 1) : ℝ) / (Nat.fib (6 * k - 2) : ℝ) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _)
        (Nat.cast_pos.mpr (Nat.fib_pos.mpr (by omega)))
        (Nat.cast_le.mpr (Nat.fib_mono (by omega)))
    refine hmono2.trans (div_le_mul_div_sqrt_of_sq_mul_le hn_pos
      (Nat.fib_pos.mpr (by omega)) (by positivity) ?_)
    rw [Real.sq_sqrt (by norm_num)]
    have hbnd := (Nat.mul_le_mul_left (Nat.fib (2 * k + 1) ^ 2) hn_le_6k3).trans
      (fib_sq_mul_fib_le hk)
    exact_mod_cast hbnd
  have hsum : 1 / 100 + Real.sqrt 6 ≤ 3 := by
    have hs6 : Real.sqrt 6 < 5 / 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos)
  have hcomb : (1 / 100) / Real.sqrt (n : ℝ) + Real.sqrt 6 / Real.sqrt (n : ℝ) ≤
      3 / Real.sqrt (n : ℝ) := by
    rw [← add_div]; exact div_le_div_of_nonneg_right hsum hsqrt_pos.le
  linarith

/-- For every `i ≥ 5`, `2 ≤ j ≤ (i - 3) / 2`, and `n = F_i - F_{2j+1}`,
`φ^2 - 3 / √n ≤ max (case3R i j) (case3S i j)`. -/
theorem case3_bound_ge_two {i j n : ℕ} (hi : 5 ≤ i) (hj2 : 2 ≤ j) (hji : j ≤ (i - 3) / 2)
    (hn : n = Nat.fib i - Nat.fib (2 * j + 1)) :
    Real.goldenRatio ^ 2 - 3 / Real.sqrt (n : ℝ) ≤ max (case3R i j) (case3S i j) := by
  have hfi_ge : Nat.fib (2 * j + 3) ≤ Nat.fib i := Nat.fib_mono (by omega)
  have hfib_add : Nat.fib (2 * j + 3) = Nat.fib (2 * j + 1) + Nat.fib (2 * j + 2) :=
    Nat.fib_add_two
  have hfj2_pos : 1 ≤ Nat.fib (2 * j + 2) := Nat.fib_pos.mpr (by omega)
  have hn_pos : 1 ≤ n := by omega
  have hn_le_fi : n ≤ Nat.fib i := by omega
  rcases lt_or_ge i 12 with hi12 | hi12
  · have hn_le_89 : n ≤ 89 :=
      hn_le_fi.trans ((Nat.fib_mono (show i ≤ 11 by omega)).trans (by decide))
    have hr2 : (5 / 2 : ℝ) ≤ max (case3R i j) (case3S i j) := by
      have h52 : case3R i 2 = 5 / 2 := by rw [case3R_def]; norm_num
      rw [← h52]
      exact (case3R_mono (by omega) hj2).trans (le_max_left _ _)
    refine (goldenRatio_sq_sub_three_div_sqrt_le (m := 24) hn_pos (by norm_num) ?_
      (by norm_num)).trans hr2
    have : (n : ℝ) ≤ 89 := by exact_mod_cast hn_le_89
    linarith
  · set k := i / 6
    set a := i % 6
    have hk : 2 ≤ k := by omega
    have ha : a < 6 := Nat.mod_lt i (by omega)
    have hi_eq : 6 * k + a = i := Nat.div_add_mod i 6
    rw [← hi_eq] at hn hn_le_fi ⊢
    rcases le_or_gt a 3 with ha3 | ha4
    · exact case3_bound_subcase_a hk ha3 hn_pos hn_le_fi
    · have hmin : case3R (6 * k + a) (k + 1) ≤
          max (case3R (6 * k + a) j) (case3S (6 * k + a) j) := by
        have hdiv := min_case3_div_six_le_max (i := 6 * k + a) (j := j) (by omega)
        rw [show (6 * k + a) / 6 = k by omega] at hdiv
        exact (le_min (case3R_le_case3S_of_rem_ge_four (by omega) (by omega)) le_rfl).trans hdiv
      refine le_trans ?_ hmin
      rw [case3R_def, show 2 * (k + 1) + 1 = 2 * k + 3 by omega,
        show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
      have h1 := goldenRatio_sq_add_lt_fib_add_two_div (i := 2 * k + 1) (by omega)
      have hpow : (-1 : ℝ) ^ (2 * k + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
      rw [show 2 * (2 * k + 1) = 4 * k + 2 by omega, hpow, neg_div] at h1
      have hn_le_6k5 : n ≤ Nat.fib (6 * k + 5) := hn_le_fi.trans (Nat.fib_mono (by omega))
      have h2 : 1 / (Nat.fib (4 * k + 2) : ℝ) ≤ 3 / Real.sqrt (n : ℝ) := by
        have hbnd : n ≤ 9 * Nat.fib (4 * k + 2) ^ 2 := by
          rcases eq_or_lt_of_le hk with h2k | hk3
          · rw [← h2k] at hn_le_6k5 ⊢
            have : Nat.fib (6 * 2 + 5) = 1597 := by decide
            have : Nat.fib (4 * 2 + 2) ^ 2 = 3025 := by decide
            omega
          · have := four_mul_fib_le_fib_sq hk3; omega
        simpa using div_le_mul_div_sqrt_of_sq_mul_le (a := 1) (c := 3) hn_pos
          (Nat.fib_pos.mpr (by omega)) (by norm_num) (by norm_cast; linarith)
      linarith

end Case3Crossover

end Papers.arxiv_2302_04640
