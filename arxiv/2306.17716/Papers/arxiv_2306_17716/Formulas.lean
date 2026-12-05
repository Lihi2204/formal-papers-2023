module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kanstantsin Pashkovich, Alice Sayutina, "Single Sample Prophet Inequality for Uniform Matroids of
Rank 2", arXiv:2306.17716 (v1), https://arxiv.org/abs/2306.17716v1. Original paper copyright (c)
2023 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.NormNum

/-!
# Prophet Acceptance Probabilities and Gambler Acceptance Lower Bounds

This module formalizes the closed-form 1-based probability sequence `p_j` (`prophetAcceptProb`) for
the prophet's accepted elements and the closed-form lower-bound sequence `q_j`
(`gamblerAcceptLowerBound`) for the gambler's threshold mechanism on a rank-2 uniform matroid,
together with branch evaluation lemmas, nonnegativity, and a concrete rank-2 witness for `n = 2`.

## Main declarations

* `Papers.arxiv_2306_17716.prophetAcceptProb`: 1-based prophet acceptance probability `p_j`
  indexed by
  the first two `Z`-element positions `jStar` and `kStar` (`prophetAcceptProb_def`,
  `prophetAcceptProb_zero`, `prophetAcceptProb_lt_jStar`, `prophetAcceptProb_eq_jStar`,
  `prophetAcceptProb_between`, `prophetAcceptProb_eq_kStar`, `prophetAcceptProb_gt_kStar`,
  `prophetAcceptProb_nonneg`).
* `Papers.arxiv_2306_17716.gamblerAcceptLowerBound`: 1-based gambler acceptance probability lower
  bound
  `q_j` indexed by `jStar`, `kStar`, and the element `jY` paired with `jStar`
  (`gamblerAcceptLowerBound_def`, `gamblerAcceptLowerBound_zero`,
  `gamblerAcceptLowerBound_kStar_le`, `gamblerAcceptLowerBound_le_sub_two`,
  `gamblerAcceptLowerBound_pred_jStar_gt_eq`, `gamblerAcceptLowerBound_pred_jStar_gt_ne`,
  `gamblerAcceptLowerBound_pred_jStar_succ`, `gamblerAcceptLowerBound_eq_jStar_gt`,
  `gamblerAcceptLowerBound_eq_jStar_succ`, `gamblerAcceptLowerBound_between_lt`,
  `gamblerAcceptLowerBound_between_pred_kStar`, `gamblerAcceptLowerBound_nonneg`).
* `Papers.arxiv_2306_17716.formulas_fin2_witness`: concrete numerical verification of `p_1, ...,
  p_4` and
  `q_1, ..., q_4` at `jStar = 3`, `kStar = 4`, `jY = 1`.

## Source correspondence

All labels below refer to `version3.tex` (`arXiv:2306.17716v1`):

* `\label{lm:prophet_prob}` (formula for `p_j`): `Papers.arxiv_2306_17716.prophetAcceptProb` and
  its
  branch evaluation lemmas.
* `\label{lm:gambler_prob}` (formula for `q_j`): `Papers.arxiv_2306_17716.gamblerAcceptLowerBound`
  and
  its branch evaluation lemmas.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2306_17716

/-! ### Prophet acceptance probability formula -/

/-- Closed-form 1-based acceptance probability `p_j` of element `j` for the prophet on a rank-2
uniform matroid, parameterized by the positions `jStar` and `kStar` of the first two
`Z`-elements (`0` outside `1 ≤ j ≤ kStar`). -/
noncomputable def prophetAcceptProb (jStar kStar j : ℕ) : ℝ :=
  if j = 0 then 0
  else if j < jStar then (j : ℝ) / (2 : ℝ) ^ j
  else if j = jStar then ((j - 1 : ℕ) : ℝ) / (2 : ℝ) ^ (j - 1)
  else if j < kStar then 1 / (2 : ℝ) ^ (j - 2)
  else if j = kStar then 1 / (2 : ℝ) ^ (j - 3)
  else 0

/-- Definitional unfolding of `Papers.arxiv_2306_17716.prophetAcceptProb`. -/
theorem prophetAcceptProb_def (jStar kStar j : ℕ) :
    prophetAcceptProb jStar kStar j =
      if j = 0 then 0
      else if j < jStar then (j : ℝ) / (2 : ℝ) ^ j
      else if j = jStar then ((j - 1 : ℕ) : ℝ) / (2 : ℝ) ^ (j - 1)
      else if j < kStar then 1 / (2 : ℝ) ^ (j - 2)
      else if j = kStar then 1 / (2 : ℝ) ^ (j - 3)
      else 0 := rfl

/-- At the dummy 0 index, `prophetAcceptProb` vanishes. -/
@[simp]
theorem prophetAcceptProb_zero (jStar kStar : ℕ) :
    prophetAcceptProb jStar kStar 0 = 0 := by
  simp [prophetAcceptProb_def]

/-- Branch formula for `prophetAcceptProb` when `1 ≤ j` and `j < jStar`. -/
theorem prophetAcceptProb_lt_jStar {jStar kStar j : ℕ} (hj1 : 1 ≤ j) (hj : j < jStar) :
    prophetAcceptProb jStar kStar j = (j : ℝ) / (2 : ℝ) ^ j := by
  have hj0 : j ≠ 0 := by omega
  simp [prophetAcceptProb_def, hj0, hj]

/-- Branch formula for `prophetAcceptProb` at `j = jStar` when `1 ≤ jStar`. -/
theorem prophetAcceptProb_eq_jStar {jStar kStar : ℕ} (hjStar : 1 ≤ jStar) :
    prophetAcceptProb jStar kStar jStar = ((jStar - 1 : ℕ) : ℝ) / (2 : ℝ) ^ (jStar - 1) := by
  have hj0 : jStar ≠ 0 := by omega
  simp [prophetAcceptProb_def, hj0]

/-- Branch formula for `prophetAcceptProb` when `jStar < j` and `j < kStar`. -/
theorem prophetAcceptProb_between {jStar kStar j : ℕ} (hj1 : jStar < j) (hj2 : j < kStar) :
    prophetAcceptProb jStar kStar j = 1 / (2 : ℝ) ^ (j - 2) := by
  have hj0 : j ≠ 0 := by omega
  have hnotlt : ¬ j < jStar := by omega
  have hne : j ≠ jStar := by omega
  simp [prophetAcceptProb_def, hj0, hnotlt, hne, hj2]

/-- Branch formula for `prophetAcceptProb` at `j = kStar` when `jStar < kStar`. -/
theorem prophetAcceptProb_eq_kStar {jStar kStar : ℕ} (hjk : jStar < kStar) :
    prophetAcceptProb jStar kStar kStar = 1 / (2 : ℝ) ^ (kStar - 3) := by
  have hk0 : kStar ≠ 0 := by omega
  have hnotlt : ¬ kStar < jStar := by omega
  have hne : kStar ≠ jStar := by omega
  simp [prophetAcceptProb_def, hk0, hnotlt, hne]

/-- Branch formula for `prophetAcceptProb` when `jStar < j` and `kStar < j`. -/
theorem prophetAcceptProb_gt_kStar {jStar kStar j : ℕ} (hj : jStar < j) (hk : kStar < j) :
    prophetAcceptProb jStar kStar j = 0 := by
  have hj0 : j ≠ 0 := by omega
  have hnotlt1 : ¬ j < jStar := by omega
  have hne1 : j ≠ jStar := by omega
  have hnotlt2 : ¬ j < kStar := by omega
  have hne2 : j ≠ kStar := by omega
  simp [prophetAcceptProb_def, hj0, hnotlt1, hne1, hnotlt2, hne2]

/-- Every entry of `prophetAcceptProb` is nonnegative. -/
theorem prophetAcceptProb_nonneg (jStar kStar j : ℕ) :
    0 ≤ prophetAcceptProb jStar kStar j := by
  rw [prophetAcceptProb_def]
  split_ifs
  · exact le_rfl
  · exact div_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _)
  · exact div_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _)
  · exact div_nonneg zero_le_one (pow_nonneg (by norm_num) _)
  · exact div_nonneg zero_le_one (pow_nonneg (by norm_num) _)
  · exact le_rfl

/-! ### Gambler acceptance probability lower bound formula -/

/-- Closed-form 1-based lower bound `q_j` on the gambler's acceptance probability of element `j`
on a rank-2 uniform matroid, parameterized by `jStar`, `kStar`, and the position `jY` paired with
`jStar` (`0` for `j = 0` or `kStar ≤ j`). -/
noncomputable def gamblerAcceptLowerBound (jStar kStar jY j : ℕ) : ℝ :=
  if j = 0 ∨ kStar ≤ j then 0
  else if j + 2 ≤ jStar then (3 * (j : ℝ) - 1) / (2 : ℝ) ^ (j + 2)
  else if j + 1 = jStar then
    if jStar + 1 < kStar then
      if jY = jStar - 1 then (4 * (j : ℝ) - 2) / (2 : ℝ) ^ (j + 2)
      else (4 * (j : ℝ) - 3) / (2 : ℝ) ^ (j + 2)
    else (4 * (j : ℝ)) / (2 : ℝ) ^ (j + 2)
  else if j = jStar then
    if jStar + 1 < kStar then 3 / (2 : ℝ) ^ (j + 1)
    else 4 / (2 : ℝ) ^ (j + 1)
  else
    if j + 1 < kStar then 3 / (2 : ℝ) ^ j
    else 1 / (2 : ℝ) ^ (j - 2)

/-- Definitional unfolding of `Papers.arxiv_2306_17716.gamblerAcceptLowerBound`. -/
theorem gamblerAcceptLowerBound_def (jStar kStar jY j : ℕ) :
    gamblerAcceptLowerBound jStar kStar jY j =
      if j = 0 ∨ kStar ≤ j then 0
      else if j + 2 ≤ jStar then (3 * (j : ℝ) - 1) / (2 : ℝ) ^ (j + 2)
      else if j + 1 = jStar then
        if jStar + 1 < kStar then
          if jY = jStar - 1 then (4 * (j : ℝ) - 2) / (2 : ℝ) ^ (j + 2)
          else (4 * (j : ℝ) - 3) / (2 : ℝ) ^ (j + 2)
        else (4 * (j : ℝ)) / (2 : ℝ) ^ (j + 2)
      else if j = jStar then
        if jStar + 1 < kStar then 3 / (2 : ℝ) ^ (j + 1)
        else 4 / (2 : ℝ) ^ (j + 1)
      else
        if j + 1 < kStar then 3 / (2 : ℝ) ^ j
        else 1 / (2 : ℝ) ^ (j - 2) := rfl

/-- At the dummy 0 index, `gamblerAcceptLowerBound` vanishes. -/
@[simp]
theorem gamblerAcceptLowerBound_zero (jStar kStar jY : ℕ) :
    gamblerAcceptLowerBound jStar kStar jY 0 = 0 := by
  simp [gamblerAcceptLowerBound_def]

/-- For `kStar ≤ j`, `gamblerAcceptLowerBound` vanishes. -/
theorem gamblerAcceptLowerBound_kStar_le {jStar kStar jY j : ℕ} (hk : kStar ≤ j) :
    gamblerAcceptLowerBound jStar kStar jY j = 0 := by
  simp [gamblerAcceptLowerBound_def, hk]

/-- Branch formula for `gamblerAcceptLowerBound` when `1 ≤ j`, `j + 2 ≤ jStar`, and `j < kStar`. -/
theorem gamblerAcceptLowerBound_le_sub_two {jStar kStar jY j : ℕ}
    (hj1 : 1 ≤ j) (hj2 : j + 2 ≤ jStar) (hk : j < kStar) :
    gamblerAcceptLowerBound jStar kStar jY j = (3 * (j : ℝ) - 1) / (2 : ℝ) ^ (j + 2) := by
  have hj0 : j ≠ 0 := by omega
  have hk' : ¬ kStar ≤ j := by omega
  simp [gamblerAcceptLowerBound_def, hj0, hk', hj2]

/-- Branch formula for `gamblerAcceptLowerBound` when `1 ≤ j`, `j + 1 = jStar`,
`jStar + 1 < kStar`, and `jY = jStar - 1`. -/
theorem gamblerAcceptLowerBound_pred_jStar_gt_eq {jStar kStar jY j : ℕ}
    (hj1 : 1 ≤ j) (hj : j + 1 = jStar) (hk : jStar + 1 < kStar) (hjY : jY = jStar - 1) :
    gamblerAcceptLowerBound jStar kStar jY j = (4 * (j : ℝ) - 2) / (2 : ℝ) ^ (j + 2) := by
  have hj0 : j ≠ 0 := by omega
  have hk' : ¬ kStar ≤ j := by omega
  have hnotle : ¬ j + 2 ≤ jStar := by omega
  simp [gamblerAcceptLowerBound_def, hj0, hk', hnotle, hj, hk, hjY]

/-- Branch formula for `gamblerAcceptLowerBound` when `1 ≤ j`, `j + 1 = jStar`,
`jStar + 1 < kStar`, and `jY ≠ jStar - 1`. -/
theorem gamblerAcceptLowerBound_pred_jStar_gt_ne {jStar kStar jY j : ℕ}
    (hj1 : 1 ≤ j) (hj : j + 1 = jStar) (hk : jStar + 1 < kStar) (hjY : jY ≠ jStar - 1) :
    gamblerAcceptLowerBound jStar kStar jY j = (4 * (j : ℝ) - 3) / (2 : ℝ) ^ (j + 2) := by
  have hj0 : j ≠ 0 := by omega
  have hk' : ¬ kStar ≤ j := by omega
  have hnotle : ¬ j + 2 ≤ jStar := by omega
  simp [gamblerAcceptLowerBound_def, hj0, hk', hnotle, hj, hk, hjY]

/-- Branch formula for `gamblerAcceptLowerBound` when `1 ≤ j`, `j + 1 = jStar`, and
`kStar = jStar + 1`. -/
theorem gamblerAcceptLowerBound_pred_jStar_succ {jStar kStar jY j : ℕ}
    (hj1 : 1 ≤ j) (hj : j + 1 = jStar) (hk : kStar = jStar + 1) :
    gamblerAcceptLowerBound jStar kStar jY j = (4 * (j : ℝ)) / (2 : ℝ) ^ (j + 2) := by
  have hj0 : j ≠ 0 := by omega
  have hk' : ¬ kStar ≤ j := by omega
  have hnotle : ¬ j + 2 ≤ jStar := by omega
  have hk'' : ¬ jStar + 1 < kStar := by omega
  simp [gamblerAcceptLowerBound_def, hj0, hk', hnotle, hj, hk'']

/-- Branch formula for `gamblerAcceptLowerBound` at `j = jStar` when `1 ≤ jStar` and
`jStar + 1 < kStar`. -/
theorem gamblerAcceptLowerBound_eq_jStar_gt {jStar kStar jY : ℕ}
    (hjStar : 1 ≤ jStar) (hk : jStar + 1 < kStar) :
    gamblerAcceptLowerBound jStar kStar jY jStar = 3 / (2 : ℝ) ^ (jStar + 1) := by
  have hj0 : jStar ≠ 0 := by omega
  have hk' : ¬ kStar ≤ jStar := by omega
  have hnotle : ¬ jStar + 2 ≤ jStar := by omega
  simp [gamblerAcceptLowerBound_def, hj0, hk', hnotle, hk]

/-- Branch formula for `gamblerAcceptLowerBound` at `j = jStar` when `1 ≤ jStar` and
`kStar = jStar + 1`. -/
theorem gamblerAcceptLowerBound_eq_jStar_succ {jStar kStar jY : ℕ}
    (hjStar : 1 ≤ jStar) (hk : kStar = jStar + 1) :
    gamblerAcceptLowerBound jStar kStar jY jStar = 4 / (2 : ℝ) ^ (jStar + 1) := by
  have hj0 : jStar ≠ 0 := by omega
  have hk' : ¬ kStar ≤ jStar := by omega
  have hnotle : ¬ jStar + 2 ≤ jStar := by omega
  have hk'' : ¬ jStar + 1 < kStar := by omega
  simp [gamblerAcceptLowerBound_def, hj0, hk', hnotle, hk'']

/-- Branch formula for `gamblerAcceptLowerBound` when `jStar < j` and `j + 1 < kStar`. -/
theorem gamblerAcceptLowerBound_between_lt {jStar kStar jY j : ℕ}
    (hj1 : jStar < j) (hj2 : j + 1 < kStar) :
    gamblerAcceptLowerBound jStar kStar jY j = 3 / (2 : ℝ) ^ j := by
  have hj0 : j ≠ 0 := by omega
  have hk' : ¬ kStar ≤ j := by omega
  have hnotle : ¬ j + 2 ≤ jStar := by omega
  have hnotpred : j + 1 ≠ jStar := by omega
  have hne : j ≠ jStar := by omega
  simp [gamblerAcceptLowerBound_def, hj0, hk', hnotle, hnotpred, hne, hj2]

/-- Branch formula for `gamblerAcceptLowerBound` when `jStar < j` and `j + 1 = kStar`. -/
theorem gamblerAcceptLowerBound_between_pred_kStar {jStar kStar jY j : ℕ}
    (hj1 : jStar < j) (hj2 : j + 1 = kStar) :
    gamblerAcceptLowerBound jStar kStar jY j = 1 / (2 : ℝ) ^ (j - 2) := by
  have hj0 : j ≠ 0 := by omega
  have hk' : ¬ kStar ≤ j := by omega
  have hnotle : ¬ j + 2 ≤ jStar := by omega
  have hnotpred : j + 1 ≠ jStar := by omega
  have hne : j ≠ jStar := by omega
  have hk'' : ¬ j + 1 < kStar := by omega
  simp [gamblerAcceptLowerBound_def, hj0, hk', hnotle, hnotpred, hne, hk'']

private lemma natCast_mul_sub_nonneg {c d : ℝ} {j : ℕ} (hj : 1 ≤ j) (hcd : d ≤ c)
    (hc : 0 ≤ c) : 0 ≤ c * (j : ℝ) - d := by
  have hj1 : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr hj
  exact sub_nonneg.mpr (le_trans hcd (le_mul_of_one_le_right hc hj1))

/-- Every entry of `gamblerAcceptLowerBound` is nonnegative. -/
theorem gamblerAcceptLowerBound_nonneg (jStar kStar jY j : ℕ) :
    0 ≤ gamblerAcceptLowerBound jStar kStar jY j := by
  rw [gamblerAcceptLowerBound_def]
  split_ifs with h0 h1 h2
  · exact le_rfl
  · exact div_nonneg (natCast_mul_sub_nonneg (by omega) (by norm_num) (by norm_num))
      (pow_nonneg (by norm_num) _)
  · exact div_nonneg (natCast_mul_sub_nonneg (by omega) (by norm_num) (by norm_num))
      (pow_nonneg (by norm_num) _)
  · exact div_nonneg (natCast_mul_sub_nonneg (by omega) (by norm_num) (by norm_num))
      (pow_nonneg (by norm_num) _)
  · exact div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (pow_nonneg (by norm_num) _)
  · exact div_nonneg (by norm_num) (pow_nonneg (by norm_num) _)
  · exact div_nonneg (by norm_num) (pow_nonneg (by norm_num) _)
  · exact div_nonneg (by norm_num) (pow_nonneg (by norm_num) _)
  · exact div_nonneg zero_le_one (pow_nonneg (by norm_num) _)

/-! ### Concrete verification witness -/

/-- Concrete numerical verification of the prophet acceptance probabilities `p_1, ..., p_4` and
gambler acceptance lower bounds `q_1, ..., q_4` at `jStar = 3`, `kStar = 4`, `jY = 1` (the minimal
rank-2 instance with `n = 2` items). -/
theorem formulas_fin2_witness :
    prophetAcceptProb 3 4 1 = 1 / 2 ∧
      prophetAcceptProb 3 4 2 = 1 / 2 ∧
      prophetAcceptProb 3 4 3 = 1 / 2 ∧
      prophetAcceptProb 3 4 4 = 1 / 2 ∧
      gamblerAcceptLowerBound 3 4 1 1 = 1 / 4 ∧
      gamblerAcceptLowerBound 3 4 1 2 = 1 / 2 ∧
      gamblerAcceptLowerBound 3 4 1 3 = 1 / 4 ∧
      gamblerAcceptLowerBound 3 4 1 4 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [prophetAcceptProb_lt_jStar (by decide) (by decide)]
    norm_num
  · rw [prophetAcceptProb_lt_jStar (by decide) (by decide)]
    norm_num
  · rw [prophetAcceptProb_eq_jStar (by decide)]
    norm_num
  · rw [prophetAcceptProb_eq_kStar (by decide)]
    norm_num
  · rw [gamblerAcceptLowerBound_le_sub_two (by decide) (by decide) (by decide)]
    norm_num
  · rw [gamblerAcceptLowerBound_pred_jStar_succ (by decide) (by decide) (by decide)]
    norm_num
  · rw [gamblerAcceptLowerBound_eq_jStar_succ (by decide) (by decide)]
    norm_num
  · exact gamblerAcceptLowerBound_kStar_le (by decide)

end Papers.arxiv_2306_17716
