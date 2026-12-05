module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wallace Peaslee, Attila Sali, Jun Yan, "An
   intermediate case of exponential multivalued forbidden matrix configuration",
   arXiv:2312.11446, https://arxiv.org/abs/2312.11446. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2312_11446.LowerRecurrence

import Mathlib.Tactic

/-!
# Optimal Split Part Sizes, `m = 6` Phase Transition, and Base Cases `m ≤ 48`

This module defines the canonical optimal split part-size function `optimalSplitPart`, proves exact
formulas for `H_2(5, α)` and `H_2(6, α)` (establishing the phase transition between `6 = 3 + 3` and
`6 = 4 + 2` at `α = √2 + 1`), provides counterexamples to literal `2 ^ k(6)` substitution at
`m = 6`, and verifies optimal splits for all `3 ≤ m ≤ 48` across all `α ≥ 2` via exact
integer-coefficient polynomial tables, from Wallace Peaslee, Attila Sali, and Jun Yan,
*An intermediate case of exponential multivalued forbidden matrix configuration*
(`arXiv:2312.11446v1`), under standard Lean axioms.

## Main declarations

- `optimalSplitPart`, `optimalSplitPart_def`, `optimalSplitPart_of_ne_six`,
  `optimalSplitPart_six_of_lt`, `optimalSplitPart_six_of_ge`, `optimalSplitPart_eq_two_pow_of_ge`,
  `optimalSplitPart_six_two`: canonical optimal part size (`3` for `m = 6` and `α < √2 + 1`, `4`
  for `m = 6` and `α ≥ √2 + 1`, and `2 ^ dyadicExp m` for `m ≠ 6`).
- `maxTwoRecWeight_five`, `maxTwoRecWeight_six_of_le`, `maxTwoRecWeight_six_val_of_le`,
  `maxTwoRecWeight_six_of_ge`, `maxTwoRecWeight_six_val_of_ge`: exact formulas for `m = 5` and
  `m = 6`.
- `thm_lowerbds_six_exp_counterexample`, `thm_generallower_six_exp_counterexample`: counterexamples
  showing that `k(6) = 3` and `k(6) = 4` denote part sizes rather than dyadic exponents `2 ^ k`.
- `maxTwoRecWeight_eq_optimal_split_le_48`, `normTwoRecWeight_five_le_dyadicSum`,
  `normTwoRecWeight_five_eq_dyadicSum_iff`, `normTwoRecWeight_lt_dyadicSum_three_of_mem`: base-case
  optimal splits for `3 ≤ m ≤ 48` and small-`m` dyadic sum comparisons for `α ≥ 2`.

## Source correspondence

- Theorem 1.9 (`thm:lowerbds`, `m = 6` case, `mainr_3.tex`): `maxTwoRecWeight_six_of_le`,
  `thm_lowerbds_six_exp_counterexample`.
- Theorem 5.4 (`optimalsplit`, base cases `m ≤ 48`, `mainr_3.tex`):
  `maxTwoRecWeight_eq_optimal_split_le_48`.
- Lemma 5.5 (`fleqg`, base cases `m ∈ {5, 10, 11, 14, 15}`, `mainr_3.tex`):
  `normTwoRecWeight_five_le_dyadicSum`, `normTwoRecWeight_five_eq_dyadicSum_iff`,
  `normTwoRecWeight_lt_dyadicSum_three_of_mem`.
- Theorem 6.2 (`generallower`, `m = 6` threshold and base cases, `mainr_3.tex`):
  `optimalSplitPart`, `maxTwoRecWeight_six_of_ge`, `thm_generallower_six_exp_counterexample`.

## Formalization Notes

- In Theorem 1.9 (`thm:lowerbds`, `arXiv:2312.11446v1`, p. 3, l. 135) and Theorem 6.2
  (`generallower`, p. 25, l. 1246), the exceptional `m = 6` specification writes `k(6) = 3` (for
  `α = 2` or `2 ≤ α < √2 + 1`) and `k(6) = 4` (for `α ≥ √2 + 1`) and substitutes `2 ^ k` into
  `H_2(2 ^ k, α) α ^ (m - 2 ^ k) + H_2(m - 2 ^ k, α) α ^ (2 ^ k) + 2 ^ k (m - 2 ^ k)`. Here `3`
  and `4` are the optimal part sizes `s` themselves (`6 = 3 + 3` and `6 = 4 + 2`), whereas
  `2 ^ 3 = 8 > 6` and `2 ^ 4 = 16 > 6` make `6 - 2 ^ k` negative
  (`thm_lowerbds_six_exp_counterexample`, `thm_generallower_six_exp_counterexample`), as confirmed
  by the proof of Theorem 1.9 on p. 25 ("for `m = 6`, it is easy to verify that the optimal split
  is `6 = 3 + 3`").
-/

public section

open Set Finset

namespace Papers.arxiv_2312_11446

/-! ### Optimal part size, exact `m = 5, 6` formulas, and `m = 6` counterexamples -/

section OptimalPartAndSix

/-- Canonical optimal split part size for `H_2(m, α)` when `3 ≤ m` and `2 ≤ α`: equal to `3` when
`m = 6` and `α < √2 + 1`, `4` when `m = 6` and `√2 + 1 ≤ α`, and `2 ^ dyadicExp m` for all
`m ≠ 6`. -/
noncomputable def optimalSplitPart (m : ℕ) (α : ℝ) : ℕ :=
  if m = 6 then (if α < Real.sqrt 2 + 1 then 3 else 4) else 2 ^ dyadicExp m

theorem optimalSplitPart_def (m : ℕ) (α : ℝ) :
    optimalSplitPart m α =
      if m = 6 then (if α < Real.sqrt 2 + 1 then 3 else 4) else 2 ^ dyadicExp m := by rfl

theorem optimalSplitPart_of_ne_six {m : ℕ} (hm : m ≠ 6) (α : ℝ) :
    optimalSplitPart m α = 2 ^ dyadicExp m := by
  rw [optimalSplitPart_def]
  exact ite_eq_right_iff.mpr fun h ↦ (hm h).elim

theorem optimalSplitPart_six_of_lt {α : ℝ} (hα : α < Real.sqrt 2 + 1) :
    optimalSplitPart 6 α = 3 := by
  rw [optimalSplitPart_def]
  simp only [↓reduceIte]
  exact ite_eq_left_iff.mpr fun h ↦ (h hα).elim

theorem optimalSplitPart_six_of_ge {α : ℝ} (hα : Real.sqrt 2 + 1 ≤ α) :
    optimalSplitPart 6 α = 4 := by
  rw [optimalSplitPart_def]
  simp only [↓reduceIte]
  exact ite_eq_right_iff.mpr fun h ↦ (not_lt_of_ge hα h).elim

theorem optimalSplitPart_eq_two_pow_of_ge (m : ℕ) {α : ℝ} (hα : Real.sqrt 2 + 1 ≤ α) :
    optimalSplitPart m α = 2 ^ dyadicExp m := by
  by_cases hm : m = 6
  · subst hm
    have hk6 : dyadicExp 6 = 2 := by rw [dyadicExp_def]; decide
    rw [optimalSplitPart_six_of_ge hα, hk6]
    norm_num
  · exact optimalSplitPart_of_ne_six hm α

theorem optimalSplitPart_six_two : optimalSplitPart 6 2 = 3 := by
  refine optimalSplitPart_six_of_lt ?_
  have hsq : (1 : ℝ) < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
  linarith

theorem one_le_optimalSplitPart (m : ℕ) (α : ℝ) :
    1 ≤ optimalSplitPart m α := by
  rw [optimalSplitPart_def]
  split_ifs
  · decide
  · decide
  · exact Nat.one_le_pow _ 2 (by decide)

theorem optimalSplitPart_lt {m : ℕ} (hm : 3 ≤ m) (α : ℝ) :
    optimalSplitPart m α < m := by
  by_cases hm6 : m = 6
  · subst hm6
    rw [optimalSplitPart_def]
    simp only [↓reduceIte]
    split_ifs <;> decide
  · rw [optimalSplitPart_of_ne_six hm6]
    exact two_pow_dyadicExp_lt hm

private lemma sup'_Icc_succ {a b : ℕ} (hab : a ≤ b) (f : ℕ → ℝ) :
    (Finset.Icc a (b + 1)).sup' (by simp; omega) f =
      max ((Finset.Icc a b).sup' (by simp [hab]) f) (f (b + 1)) := by
  have heq : Finset.Icc a (b + 1) = insert (b + 1) (Finset.Icc a b) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  simp_rw [heq]
  rw [Finset.sup'_insert]
  exact max_comm _ _

/-- Exact value `H_2(5, α) = 2 α^3 + 2 α^2 + 6` for every `0 ≤ α`. -/
theorem maxTwoRecWeight_five {α : ℝ} (hα : 0 ≤ α) :
    maxTwoRecWeight 5 α = 2 * α ^ 3 + 2 * α ^ 2 + 6 := by
  rw [maxTwoRecWeight_recurrence (by decide) hα]
  change (Finset.Icc 1 (3 + 1)).sup' _ _ = _
  rw [sup'_Icc_succ (by decide), sup'_Icc_succ (by decide), sup'_Icc_succ (by decide)]
  simp only [Nat.reduceAdd, Finset.Icc_self, Finset.sup'_singleton, Nat.reduceSub,
    maxTwoRecWeight_one, maxTwoRecWeight_two, maxTwoRecWeight_three, maxTwoRecWeight_four]
  push_cast
  have hle : (2 * α ^ 2 + 4) * α + 0 * α ^ 4 + 4 * 1 ≤
      1 * α ^ 3 + (α + 2) * α ^ 2 + 2 * 3 := by
    nlinarith [sq_nonneg (α - 1)]
  have h1 : max (0 * α ^ 4 + (2 * α ^ 2 + 4) * α ^ 1 + 1 * 4)
      (1 * α ^ 3 + (α + 2) * α ^ 2 + 2 * 3) = 2 * α ^ 3 + 2 * α ^ 2 + 6 := by
    rw [max_eq_right (by linarith)]; ring
  have h2 : max (2 * α ^ 3 + 2 * α ^ 2 + 6) ((α + 2) * α ^ 2 + 1 * α ^ 3 + 3 * 2) =
      2 * α ^ 3 + 2 * α ^ 2 + 6 := by
    rw [max_eq_left (by linarith)]
  have h3 : max (2 * α ^ 3 + 2 * α ^ 2 + 6) ((2 * α ^ 2 + 4) * α ^ 1 + 0 * α ^ 4 + 4 * 1) =
      2 * α ^ 3 + 2 * α ^ 2 + 6 := by
    rw [max_eq_left (by linarith)]
  rw [h1, h2, h3]

/-- Exact value `H_2(6, α) = 2 α^4 + 4 α^3 + 9` for `0 ≤ α ≤ √2 + 1` (achieved by `6 = 3 + 3`). -/
theorem maxTwoRecWeight_six_val_of_le {α : ℝ} (h0 : 0 ≤ α) (hα : α ≤ Real.sqrt 2 + 1) :
    maxTwoRecWeight 6 α = 2 * α ^ 4 + 4 * α ^ 3 + 9 := by
  rw [maxTwoRecWeight_recurrence (by decide) h0]
  change (Finset.Icc 1 (4 + 1)).sup' _ _ = _
  rw [sup'_Icc_succ (by decide), sup'_Icc_succ (by decide), sup'_Icc_succ (by decide),
    sup'_Icc_succ (by decide)]
  simp only [Nat.reduceAdd, Finset.Icc_self, Finset.sup'_singleton, Nat.reduceSub,
    maxTwoRecWeight_one, maxTwoRecWeight_two, maxTwoRecWeight_three, maxTwoRecWeight_four,
    maxTwoRecWeight_five h0]
  push_cast
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by positivity)
  have hsqrt1 : 1 ≤ Real.sqrt 2 := by
    nlinarith [Real.sqrt_nonneg 2]
  have hsub_sq : (α - 1) ^ 2 ≤ 2 := by
    have hlo : -Real.sqrt 2 ≤ α - 1 := by linarith
    have hhi : α - 1 ≤ Real.sqrt 2 := by linarith
    nlinarith
  have h15_le_33 : 2 * α ^ 4 + 2 * α ^ 3 + 6 * α + 5 ≤ 2 * α ^ 4 + 4 * α ^ 3 + 9 := by
    have hnn : 0 ≤ 2 * (α - 1) ^ 2 * (α + 2) := by positivity
    nlinarith
  have h24_le_33 : 3 * α ^ 4 + 4 * α ^ 2 + 8 ≤ 2 * α ^ 4 + 4 * α ^ 3 + 9 := by
    have hId : (3 * α ^ 4 + 4 * α ^ 2 + 8) - (2 * α ^ 4 + 4 * α ^ 3 + 9) =
        (α - 1) ^ 2 * ((α - 1) ^ 2 - 2) := by ring
    have hnp : (α - 1) ^ 2 * ((α - 1) ^ 2 - 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith)
    linarith
  have he1 : 0 * α ^ 5 + (2 * α ^ 3 + 2 * α ^ 2 + 6) * α ^ 1 + 1 * 5 =
      2 * α ^ 4 + 2 * α ^ 3 + 6 * α + 5 := by ring
  have he2 : 1 * α ^ 4 + (2 * α ^ 2 + 4) * α ^ 2 + 2 * 4 = 3 * α ^ 4 + 4 * α ^ 2 + 8 := by ring
  have he3 : (α + 2) * α ^ 3 + (α + 2) * α ^ 3 + 3 * 3 = 2 * α ^ 4 + 4 * α ^ 3 + 9 := by ring
  have he4 : (2 * α ^ 2 + 4) * α ^ 2 + 1 * α ^ 4 + 4 * 2 = 3 * α ^ 4 + 4 * α ^ 2 + 8 := by ring
  have he5 : (2 * α ^ 3 + 2 * α ^ 2 + 6) * α ^ 1 + 0 * α ^ 5 + 5 * 1 =
      2 * α ^ 4 + 2 * α ^ 3 + 6 * α + 5 := by ring
  rw [he1, he2, he3, he4, he5]
  have hm1 : max (2 * α ^ 4 + 2 * α ^ 3 + 6 * α + 5) (3 * α ^ 4 + 4 * α ^ 2 + 8) ≤
      2 * α ^ 4 + 4 * α ^ 3 + 9 := max_le h15_le_33 h24_le_33
  rw [max_eq_right hm1, max_eq_left h24_le_33, max_eq_left h15_le_33]

/-- On `0 ≤ α ≤ √2 + 1`, `H_2(6, α)` is achieved by the equal split `6 = 3 + 3`. -/
theorem maxTwoRecWeight_six_of_le {α : ℝ} (h0 : 0 ≤ α) (hα : α ≤ Real.sqrt 2 + 1) :
    maxTwoRecWeight 6 α = 2 * maxTwoRecWeight 3 α * α ^ 3 + 9 := by
  rw [maxTwoRecWeight_six_val_of_le h0 hα, maxTwoRecWeight_three]
  ring

/-- Exact value `H_2(6, α) = 3 α^4 + 4 α^2 + 8` for `√2 + 1 ≤ α` (achieved by `6 = 4 + 2`). -/
theorem maxTwoRecWeight_six_val_of_ge {α : ℝ} (hα : Real.sqrt 2 + 1 ≤ α) :
    maxTwoRecWeight 6 α = 3 * α ^ 4 + 4 * α ^ 2 + 8 := by
  have hsqrt_nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have h0 : 0 ≤ α := by linarith
  rw [maxTwoRecWeight_recurrence (by decide) h0]
  change (Finset.Icc 1 (4 + 1)).sup' _ _ = _
  rw [sup'_Icc_succ (by decide), sup'_Icc_succ (by decide), sup'_Icc_succ (by decide),
    sup'_Icc_succ (by decide)]
  simp only [Nat.reduceAdd, Finset.Icc_self, Finset.sup'_singleton, Nat.reduceSub,
    maxTwoRecWeight_one, maxTwoRecWeight_two, maxTwoRecWeight_three, maxTwoRecWeight_four,
    maxTwoRecWeight_five h0]
  push_cast
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by positivity)
  have hsub_sq : 2 ≤ (α - 1) ^ 2 := by
    have hlo : Real.sqrt 2 ≤ α - 1 := by linarith
    nlinarith
  have h15_le_33 : 2 * α ^ 4 + 2 * α ^ 3 + 6 * α + 5 ≤ 2 * α ^ 4 + 4 * α ^ 3 + 9 := by
    have hnn : 0 ≤ 2 * (α - 1) ^ 2 * (α + 2) := by positivity
    nlinarith
  have h33_le_24 : 2 * α ^ 4 + 4 * α ^ 3 + 9 ≤ 3 * α ^ 4 + 4 * α ^ 2 + 8 := by
    have hId : (3 * α ^ 4 + 4 * α ^ 2 + 8) - (2 * α ^ 4 + 4 * α ^ 3 + 9) =
        (α - 1) ^ 2 * ((α - 1) ^ 2 - 2) := by ring
    have hnn : 0 ≤ (α - 1) ^ 2 * ((α - 1) ^ 2 - 2) :=
      mul_nonneg (sq_nonneg _) (by linarith)
    linarith
  have he1 : 0 * α ^ 5 + (2 * α ^ 3 + 2 * α ^ 2 + 6) * α ^ 1 + 1 * 5 =
      2 * α ^ 4 + 2 * α ^ 3 + 6 * α + 5 := by ring
  have he2 : 1 * α ^ 4 + (2 * α ^ 2 + 4) * α ^ 2 + 2 * 4 = 3 * α ^ 4 + 4 * α ^ 2 + 8 := by ring
  have he3 : (α + 2) * α ^ 3 + (α + 2) * α ^ 3 + 3 * 3 = 2 * α ^ 4 + 4 * α ^ 3 + 9 := by ring
  have he4 : (2 * α ^ 2 + 4) * α ^ 2 + 1 * α ^ 4 + 4 * 2 = 3 * α ^ 4 + 4 * α ^ 2 + 8 := by ring
  have he5 : (2 * α ^ 3 + 2 * α ^ 2 + 6) * α ^ 1 + 0 * α ^ 5 + 5 * 1 =
      2 * α ^ 4 + 2 * α ^ 3 + 6 * α + 5 := by ring
  rw [he1, he2, he3, he4, he5, max_eq_right (h15_le_33.trans h33_le_24), max_eq_left h33_le_24,
    max_eq_left le_rfl, max_eq_left (h15_le_33.trans h33_le_24)]

/-- On `√2 + 1 ≤ α`, `H_2(6, α)` is achieved by the dyadic split `6 = 4 + 2`. -/
theorem maxTwoRecWeight_six_of_ge {α : ℝ} (hα : Real.sqrt 2 + 1 ≤ α) :
    maxTwoRecWeight 6 α = maxTwoRecWeight 4 α * α ^ 2 + maxTwoRecWeight 2 α * α ^ 4 + 8 := by
  rw [maxTwoRecWeight_six_val_of_ge hα, maxTwoRecWeight_four, maxTwoRecWeight_two]
  ring

/-- Counterexample at `m = 6, α = 2` showing that substituting `2 ^ k` with `k = 3` (`2 ^ 3 = 8`)
fails (`6 - 2 ^ 3 < 0` in `ℤ`, and in `ℕ` the RHS evaluates to `400 ≠ 73 = H_2(6, 2)`). -/
theorem thm_lowerbds_six_exp_counterexample :
    maxTwoRecWeight 6 2 ≠
        maxTwoRecWeight (2 ^ 3) 2 * (2 : ℝ) ^ (6 - 2 ^ 3) +
          maxTwoRecWeight (6 - 2 ^ 3) 2 * (2 : ℝ) ^ (2 ^ 3) +
          ((2 ^ 3 : ℕ) : ℝ) * ((6 - 2 ^ 3 : ℕ) : ℝ) ∧
      (6 : ℤ) - (2 : ℤ) ^ 3 < 0 := by
  refine ⟨?_, by decide⟩
  simp only [Nat.reducePow, Nat.reduceSub, pow_zero, mul_one, maxTwoRecWeight_zero, zero_mul,
    add_zero, Nat.cast_zero, mul_zero, maxTwoRecWeight_two_val_six, maxTwoRecWeight_two_val_eight]
  norm_num

/-- Counterexample at `m = 6, α = 3 ≥ √2 + 1` showing that substituting `2 ^ k` with `k = 4`
(`2 ^ 4 = 16`) fails (`6 - 2 ^ 4 < 0` in `ℤ`, and `H_2(6, 3) = 287 < H_2(16, 3)`). -/
theorem thm_generallower_six_exp_counterexample :
    Real.sqrt 2 + 1 ≤ (3 : ℝ) ∧
      maxTwoRecWeight 6 3 ≠
        maxTwoRecWeight (2 ^ 4) 3 * (3 : ℝ) ^ (6 - 2 ^ 4) +
          maxTwoRecWeight (6 - 2 ^ 4) 3 * (3 : ℝ) ^ (2 ^ 4) +
          ((2 ^ 4 : ℕ) : ℝ) * ((6 - 2 ^ 4 : ℕ) : ℝ) ∧
      (6 : ℤ) - (2 : ℤ) ^ 4 < 0 := by
  have hge : Real.sqrt 2 + 1 ≤ (3 : ℝ) := by
    have hle : Real.sqrt 2 ≤ 2 := by
      rw [show (2 : ℝ) = Real.sqrt 4 by norm_num]
      exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  refine ⟨hge, ?_, by decide⟩
  have h6 : maxTwoRecWeight 6 3 = 287 := by
    rw [maxTwoRecWeight_six_val_of_ge hge]; norm_num
  have h10_nn : 0 ≤ maxTwoRecWeight 10 3 := maxTwoRecWeight_nonneg 10 (by positivity)
  have h16 : 287 < maxTwoRecWeight 16 3 := by
    have hsp := maxTwoRecWeight_ge_split (m := 16) (a := 6) (b := 10) (by decide) (by decide) rfl 3
    rw [h6] at hsp
    nlinarith
  simp only [Nat.reducePow, Nat.reduceSub, pow_zero, mul_one, maxTwoRecWeight_zero, zero_mul,
    add_zero, Nat.cast_zero, mul_zero]
  linarith

end OptimalPartAndSix

/-! ### Base cases `3 ≤ m ≤ 48` for all `α ≥ 2` via integer-coefficient polynomials -/

section BaseCasesLe48

private def dyadicExpFast (m : ℕ) : ℕ :=
  Nat.log2 (m / 3) + 1

private lemma dyadicExpFast_eq (m : ℕ) : dyadicExpFast m = dyadicExp m := by
  rw [dyadicExpFast, dyadicExp_def, Nat.log2_eq_log_two]

private def evalPoly : List ℤ → ℝ → ℝ
  | [], _ => 0
  | c :: cs, x => (c : ℝ) + x * evalPoly cs x

private def consForce (x : ℤ) (xs : List ℤ) : List ℤ :=
  match x with
  | .ofNat 0 => .ofNat 0 :: xs
  | .ofNat (k + 1) => .ofNat (k + 1) :: xs
  | .negSucc 0 => .negSucc 0 :: xs
  | .negSucc (k + 1) => .negSucc (k + 1) :: xs

private lemma consForce_eq (x : ℤ) (xs : List ℤ) : consForce x xs = x :: xs := by
  rcases x with (_ | _) | (_ | _) <;> rfl

private lemma int_add_eq (a b : ℤ) : Int.add a b = a + b := rfl
private lemma int_mul_eq (a b : ℤ) : Int.mul a b = a * b := rfl
private lemma int_neg_eq (a : ℤ) : Int.neg a = -a := rfl

private def isNonnegInt : ℤ → Bool
  | .ofNat _ => true
  | .negSucc _ => false

private def allNonneg : List ℤ → Bool
  | [] => true
  | c :: cs => isNonnegInt c && allNonneg cs

private def polyAdd : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => Int.add a b :: polyAdd as bs

private def polyNeg : List ℤ → List ℤ :=
  List.map Int.neg

private def polySub (p q : List ℤ) : List ℤ :=
  polyAdd p (polyNeg q)

private def polyScale (c : ℤ) : List ℤ → List ℤ :=
  List.map (Int.mul c)

private def polyMulX (k : ℕ) (p : List ℤ) : List ℤ :=
  List.replicate k (.ofNat 0) ++ p

private def linStep (a c : ℤ) : List ℤ → List ℤ
  | [] => consForce a []
  | b :: bs => consForce (Int.add a (Int.mul c b)) (linStep b c bs)

private def polyShift (c : ℤ) : List ℤ → List ℤ
  | [] => []
  | a :: as => linStep a c (polyShift c as)

private def polyScaleShiftAux (c d : ℤ) : List ℤ → ℤ × List ℤ
  | [] => (.ofNat 1, [])
  | a :: as =>
    match polyScaleShiftAux c d as with
    | (dp, q) =>
      let dp' := Int.mul d dp
      (dp', linStep (Int.mul a dp') c q)

private def polyScaleShift (c d : ℤ) (p : List ℤ) : List ℤ :=
  (polyScaleShiftAux c d p).2

private lemma evalPoly_polyAdd (p q : List ℤ) (x : ℝ) :
    evalPoly (polyAdd p q) x = evalPoly p x + evalPoly q x := by
  induction p generalizing q with
  | nil => simp [polyAdd, evalPoly]
  | cons a as ih =>
    cases q with
    | nil => simp [polyAdd, evalPoly]
    | cons b bs =>
      simp only [polyAdd, int_add_eq, evalPoly, Int.cast_add, ih]
      ring

private lemma evalPoly_polyNeg (p : List ℤ) (x : ℝ) :
    evalPoly (polyNeg p) x = -evalPoly p x := by
  induction p with
  | nil => simp [polyNeg, evalPoly]
  | cons a as ih =>
    simp only [polyNeg, List.map_cons, int_neg_eq, evalPoly, Int.cast_neg]
    have ih' : evalPoly (List.map Int.neg as) x = -evalPoly as x := ih
    rw [ih']
    ring

private lemma evalPoly_polySub (p q : List ℤ) (x : ℝ) :
    evalPoly (polySub p q) x = evalPoly p x - evalPoly q x := by
  rw [polySub, evalPoly_polyAdd, evalPoly_polyNeg, sub_eq_add_neg]

private lemma evalPoly_polyScale (c : ℤ) (p : List ℤ) (x : ℝ) :
    evalPoly (polyScale c p) x = (c : ℝ) * evalPoly p x := by
  induction p with
  | nil => simp [polyScale, evalPoly]
  | cons a as ih =>
    simp only [polyScale, List.map_cons, int_mul_eq, evalPoly, Int.cast_mul]
    have ih' : evalPoly (List.map (Int.mul c) as) x = (c : ℝ) * evalPoly as x := ih
    rw [ih']
    ring

private lemma evalPoly_polyMulX (k : ℕ) (p : List ℤ) (x : ℝ) :
    evalPoly (polyMulX k p) x = x ^ k * evalPoly p x := by
  induction k with
  | zero => simp [polyMulX]
  | succ k ih =>
    have hcons : polyMulX (k + 1) p = 0 :: polyMulX k p := by
      simp [polyMulX, List.replicate_succ]
    rw [hcons, evalPoly, Int.cast_zero, zero_add, ih, pow_succ']
    ring

private lemma evalPoly_linStep (a c : ℤ) (q : List ℤ) (x : ℝ) :
    evalPoly (linStep a c q) x = (a : ℝ) + (x + (c : ℝ)) * evalPoly q x := by
  induction q generalizing a with
  | nil => simp [linStep, consForce_eq, evalPoly]
  | cons b bs ih =>
    simp only [linStep, consForce_eq, int_add_eq, int_mul_eq, evalPoly, Int.cast_add,
      Int.cast_mul, ih]
    ring

private lemma evalPoly_polyShift (c : ℤ) (p : List ℤ) (u : ℝ) :
    evalPoly (polyShift c p) u = evalPoly p (u + (c : ℝ)) := by
  induction p with
  | nil => simp [polyShift, evalPoly]
  | cons a as ih =>
    rw [polyShift, evalPoly_linStep, ih, evalPoly]

private lemma polyScaleShiftAux_spec (c d : ℤ) (hd : (d : ℝ) ≠ 0) (p : List ℤ) (v : ℝ) :
    ((polyScaleShiftAux c d p).1 : ℝ) = (d : ℝ) ^ p.length ∧
      evalPoly (polyScaleShiftAux c d p).2 v =
        (d : ℝ) ^ p.length * evalPoly p ((v + (c : ℝ)) / (d : ℝ)) := by
  induction p with
  | nil =>
    change ((1 : ℤ) : ℝ) = (d : ℝ) ^ 0 ∧ evalPoly [] v = (d : ℝ) ^ 0 * evalPoly [] _
    simp [evalPoly]
  | cons a as ih =>
    simp only [polyScaleShiftAux, List.length_cons]
    rcases hres : polyScaleShiftAux c d as with ⟨dp, q⟩
    rw [hres] at ih
    simp only [int_mul_eq, Int.cast_mul, evalPoly_linStep, evalPoly]
    rw [ih.1, ih.2, pow_succ']
    refine ⟨rfl, ?_⟩
    have hmul : (d : ℝ) * ((v + (c : ℝ)) / (d : ℝ)) = v + (c : ℝ) := mul_div_cancel₀ _ hd
    linear_combination -((d : ℝ) ^ as.length * evalPoly as ((v + (c : ℝ)) / (d : ℝ))) * hmul

private lemma evalPoly_polyScaleShift (c d : ℤ) (hd : (d : ℝ) ≠ 0) (p : List ℤ) (v : ℝ) :
    evalPoly (polyScaleShift c d p) v =
      (d : ℝ) ^ p.length * evalPoly p ((v + (c : ℝ)) / (d : ℝ)) :=
  (polyScaleShiftAux_spec c d hd p v).2

private lemma evalPoly_nonneg_of_allNonneg {p : List ℤ} (hp : allNonneg p = true)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ evalPoly p x := by
  induction p with
  | nil => simp [evalPoly]
  | cons c cs ih =>
    rw [allNonneg, Bool.and_eq_true] at hp
    have hc : (0 : ℝ) ≤ (c : ℝ) := by
      cases c with
      | ofNat n => exact Nat.cast_nonneg n
      | negSucc n => simp [isNonnegInt] at hp
    have hcs : 0 ≤ evalPoly cs x := ih hp.2
    rw [evalPoly]
    positivity

private def polySplit (f : ℕ → List ℤ) (a b : ℕ) : List ℤ :=
  polyAdd (polyAdd (polyMulX b (f a)) (polyMulX a (f b))) [.ofNat (a * b)]

private lemma evalPoly_polySplit (f : ℕ → List ℤ) (a b : ℕ) (x : ℝ) :
    evalPoly (polySplit f a b) x =
      evalPoly (f a) x * x ^ b + evalPoly (f b) x * x ^ a + (a : ℝ) * (b : ℝ) := by
  rw [polySplit, evalPoly_polyAdd, evalPoly_polyAdd, evalPoly_polyMulX, evalPoly_polyMulX]
  change (x ^ b * evalPoly (f a) x + x ^ a * evalPoly (f b) x) +
    (((a * b : ℕ) : ℝ) + x * 0) = _
  push_cast
  ring

private def polyGen (useThreeAtSix : Bool) : ℕ → ℕ → List ℤ
  | 0, _ => []
  | fuel + 1, m =>
    if Nat.ble m 1 then []
    else if Nat.beq m 2 then [.ofNat 1]
    else if useThreeAtSix && Nat.beq m 6 then
      [.ofNat 9, .ofNat 0, .ofNat 0, .ofNat 4, .ofNat 2]
    else
      let s := 2 ^ dyadicExpFast m
      polyAdd (polyAdd (polyMulX (m - s) (polyGen useThreeAtSix fuel s))
        (polyMulX s (polyGen useThreeAtSix fuel (m - s)))) [.ofNat (s * (m - s))]

private def polyP (m : ℕ) : List ℤ := polyGen false 8 m
private def polyQ (m : ℕ) : List ℤ := polyGen true 8 m

private lemma polyP_base : polyP 0 = [] ∧ polyP 1 = [] ∧ polyP 2 = [1] ∧
    polyP 6 = [8, 0, 4, 0, 3] := by decide

private lemma polyQ_base : polyQ 0 = [] ∧ polyQ 1 = [] ∧ polyQ 2 = [1] ∧
    polyQ 6 = [9, 0, 0, 4, 2] := by decide

private lemma polyP_rec_check :
    ∀ m ∈ Finset.Icc 3 48,
      polyP m = polySplit polyP (2 ^ dyadicExpFast m) (m - 2 ^ dyadicExpFast m) := by
  decide

private lemma polyQ_rec_check :
    ∀ m ∈ Finset.Icc 3 48, m ≠ 6 →
      polyQ m = polySplit polyQ (2 ^ dyadicExpFast m) (m - 2 ^ dyadicExpFast m) := by
  decide

private def checkCaseARange (lo hi : ℕ) : Bool :=
  (List.range' lo (hi + 1 - lo)).all fun m ↦
    Nat.beq m 6 || (List.range' 1 (m / 2)).all fun b ↦
      allNonneg (polyScaleShift (.ofNat 12) (.ofNat 5)
        (polySub (polyP m) (polySplit polyP b (m - b))))

private lemma checkCaseA_1 : checkCaseARange 3 24 = true := by decide
private lemma checkCaseA_2 : checkCaseARange 25 33 = true := by decide
private lemma checkCaseA_3 : checkCaseARange 34 39 = true := by decide
private lemma checkCaseA_4 : checkCaseARange 40 43 = true := by decide
private lemma checkCaseA_5 : checkCaseARange 44 46 = true := by decide
private lemma checkCaseA_6 : checkCaseARange 47 48 = true := by decide

private lemma checkCaseA_pair {m b : ℕ} (hm3 : 3 ≤ m) (hm48 : m ≤ 48) (hm6 : m ≠ 6)
    (hb1 : 1 ≤ b) (hb2 : b ≤ m / 2) :
    allNonneg (polyScaleShift (.ofNat 12) (.ofNat 5)
      (polySub (polyP m) (polySplit polyP b (m - b)))) = true := by
  have hrun {lo hi : ℕ} (hchk : checkCaseARange lo hi = true) (hlo : lo ≤ m) (hhi : m ≤ hi) :
      allNonneg (polyScaleShift (.ofNat 12) (.ofNat 5)
        (polySub (polyP m) (polySplit polyP b (m - b)))) = true := by
    rw [checkCaseARange, List.all_eq_true] at hchk
    have hm_mem : m ∈ List.range' lo (hi + 1 - lo) :=
      List.mem_range'.mpr ⟨m - lo, by omega, by omega⟩
    have hm_ok := hchk m hm_mem
    rw [Bool.or_eq_true, Nat.beq_eq] at hm_ok
    rcases hm_ok with hm_eq | hb_all
    · exact (hm6 hm_eq).elim
    · rw [List.all_eq_true] at hb_all
      exact hb_all b (List.mem_range'.mpr ⟨b - 1, by omega, by omega⟩)
  by_cases h24 : m ≤ 24
  · exact hrun checkCaseA_1 hm3 h24
  · by_cases h33 : m ≤ 33
    · exact hrun checkCaseA_2 (by omega) h33
    · by_cases h39 : m ≤ 39
      · exact hrun checkCaseA_3 (by omega) h39
      · by_cases h43 : m ≤ 43
        · exact hrun checkCaseA_4 (by omega) h43
        · by_cases h46 : m ≤ 46
          · exact hrun checkCaseA_5 (by omega) h46
          · exact hrun checkCaseA_6 (by omega) hm48

private def isExceptionalPair (m b : ℕ) : Bool :=
  Nat.beq b 2 && (Nat.beq m 10 || Nat.beq m 14 || Nat.beq m 18 || Nat.beq m 22 ||
    Nat.beq m 26 || Nat.beq m 30 || Nat.beq m 34 || Nat.beq m 38 ||
    Nat.beq m 42 || Nat.beq m 46)

private def checkCaseBRange (lo hi : ℕ) : Bool :=
  (List.range' lo (hi + 1 - lo)).all fun m ↦
    Nat.beq m 6 || (List.range' 1 (m / 2)).all fun b ↦
      if isExceptionalPair m b then
        polyQ b == polyP b && polyQ (m - b) == polyP (m - b) &&
          allNonneg (polyShift (.ofNat 2) (polySub (polyP m) (polySplit polyP b (m - b))))
      else
        allNonneg (polyShift (.ofNat 2) (polySub (polyQ m) (polySplit polyQ b (m - b))))

private lemma checkCaseB_1 : checkCaseBRange 3 24 = true := by decide
private lemma checkCaseB_2 : checkCaseBRange 25 33 = true := by decide
private lemma checkCaseB_3 : checkCaseBRange 34 39 = true := by decide
private lemma checkCaseB_4 : checkCaseBRange 40 43 = true := by decide
private lemma checkCaseB_5 : checkCaseBRange 44 46 = true := by decide
private lemma checkCaseB_6 : checkCaseBRange 47 48 = true := by decide

private lemma evalPoly_polyP_le_polyQ {m : ℕ} (hm48 : m ≤ 48) {α : ℝ}
    (hlo : 2 ≤ α) (hhi : α ≤ Real.sqrt 2 + 1) :
    evalPoly (polyP m) α ≤ evalPoly (polyQ m) α := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    have h0 : 0 ≤ α := by linarith
    rcases m with _ | _ | _ | n
    · rw [polyP_base.1, polyQ_base.1]
    · rw [polyP_base.2.1, polyQ_base.2.1]
    · rw [polyP_base.2.2.1, polyQ_base.2.2.1]
    · set m := n + 3
      by_cases hm6 : m = 6
      · rw [hm6, polyP_base.2.2.2, polyQ_base.2.2.2]
        simp only [evalPoly, mul_zero, add_zero]
        push_cast
        have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by positivity)
        have hsub_sq : (α - 1) ^ 2 ≤ 2 := by
          have h1 : 0 ≤ α - 1 := by linarith
          have h2 : α - 1 ≤ Real.sqrt 2 := by linarith
          nlinarith
        have hId : ((9 : ℝ) + α * (0 + α * (0 + α * (4 + α * 2)))) -
            ((8 : ℝ) + α * (0 + α * (4 + α * (0 + α * 3)))) =
            (α - 1) ^ 2 * (2 - (α - 1) ^ 2) := by ring
        have hnn : 0 ≤ (α - 1) ^ 2 * (2 - (α - 1) ^ 2) :=
          mul_nonneg (sq_nonneg _) (by linarith)
        linarith
      · have hm_mem : m ∈ Finset.Icc 3 48 := Finset.mem_Icc.mpr ⟨by omega, hm48⟩
        rw [polyP_rec_check m hm_mem, polyQ_rec_check m hm_mem hm6,
          evalPoly_polySplit, evalPoly_polySplit, dyadicExpFast_eq]
        set s := 2 ^ dyadicExp m
        have hs_lt : s < m := two_pow_dyadicExp_lt (by omega)
        have hms_lt : m - s < m := sub_two_pow_dyadicExp_lt (by omega)
        have h1 := mul_le_mul_of_nonneg_right (ih s hs_lt (by omega)) (pow_nonneg h0 (m - s))
        have h2 := mul_le_mul_of_nonneg_right (ih (m - s) hms_lt (by omega)) (pow_nonneg h0 s)
        linarith

private lemma maxTwoRecWeight_eq_polyP {m : ℕ} (hm48 : m ≤ 48) {α : ℝ}
    (hα : Real.sqrt 2 + 1 ≤ α) :
    maxTwoRecWeight m α = evalPoly (polyP m) α := by
  have hsqrt_nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have h0 : 0 ≤ α := by linarith
  have hv_nn : 0 ≤ 5 * α - 12 := by
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by positivity)
    have h7 : (7 : ℝ) ≤ 5 * Real.sqrt 2 := by nlinarith
    linarith
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | _ | _ | n
    · rw [polyP_base.1, maxTwoRecWeight_zero, evalPoly]
    · rw [polyP_base.2.1, maxTwoRecWeight_one, evalPoly]
    · rw [polyP_base.2.2.1, maxTwoRecWeight_two]; simp [evalPoly]
    · set m := n + 3
      by_cases hm6 : m = 6
      · rw [hm6, maxTwoRecWeight_six_val_of_ge hα, polyP_base.2.2.2]
        simp only [evalPoly, mul_zero, add_zero]; ring
      · have hm3 : 3 ≤ m := by omega
        have hm_mem : m ∈ Finset.Icc 3 48 := Finset.mem_Icc.mpr ⟨hm3, hm48⟩
        refine le_antisymm ?_ ?_
        · obtain ⟨a, b, hb1, hba, hab, heq⟩ := exists_split_maxTwoRecWeight hm3 h0
          have hb_half : b ≤ m / 2 := by omega
          have ha_eq : a = m - b := by omega
          subst ha_eq
          rw [heq, ih (m - b) (by omega) (by omega), ih b (by omega) (by omega)]
          have hsp_eq : evalPoly (polyP (m - b)) α * α ^ b + evalPoly (polyP b) α * α ^ (m - b) +
              ((m - b : ℕ) : ℝ) * (b : ℝ) = evalPoly (polySplit polyP b (m - b)) α := by
            rw [evalPoly_polySplit]; ring
          rw [hsp_eq]
          set d := polySub (polyP m) (polySplit polyP b (m - b))
          have hall := checkCaseA_pair hm3 hm48 hm6 hb1 hb_half
          have hnn := evalPoly_nonneg_of_allNonneg hall hv_nn
          rw [evalPoly_polyScaleShift (.ofNat 12) (.ofNat 5)
            (show (((.ofNat 5 : ℤ) : ℝ)) ≠ 0 by norm_num) d (5 * α - 12)] at hnn
          have harg : (5 * α - 12 + ((.ofNat 12 : ℤ) : ℝ)) /
              (((.ofNat 5 : ℤ) : ℝ)) = α := by
            change (5 * α - 12 + 12) / 5 = α; ring
          rw [harg] at hnn
          have h5pos : (0 : ℝ) < (((.ofNat 5 : ℤ) : ℝ)) ^ d.length := by
            change (0 : ℝ) < (5 : ℝ) ^ d.length; positivity
          have hd_nn : 0 ≤ evalPoly d α := nonneg_of_mul_nonneg_right hnn h5pos
          rw [evalPoly_polySub] at hd_nn
          linarith
        · rw [polyP_rec_check m hm_mem, evalPoly_polySplit, dyadicExpFast_eq]
          set s := 2 ^ dyadicExp m
          have hs_lt : s < m := two_pow_dyadicExp_lt hm3
          have hms_lt : m - s < m := sub_two_pow_dyadicExp_lt hm3
          rw [← ih s hs_lt (by omega), ← ih (m - s) hms_lt (by omega)]
          exact maxTwoRecWeight_ge_split (Nat.one_le_pow _ 2 (by decide)) (by omega) (by omega) α

private lemma maxTwoRecWeight_eq_polyQ {m : ℕ} (hm48 : m ≤ 48) {α : ℝ}
    (hlo : 2 ≤ α) (hhi : α ≤ Real.sqrt 2 + 1) :
    maxTwoRecWeight m α = evalPoly (polyQ m) α := by
  have h0 : 0 ≤ α := by linarith
  have hu_nn : 0 ≤ α - 2 := by linarith
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | _ | _ | n
    · rw [polyQ_base.1, maxTwoRecWeight_zero, evalPoly]
    · rw [polyQ_base.2.1, maxTwoRecWeight_one, evalPoly]
    · rw [polyQ_base.2.2.1, maxTwoRecWeight_two]; simp [evalPoly]
    · set m := n + 3
      by_cases hm6 : m = 6
      · rw [hm6, maxTwoRecWeight_six_val_of_le h0 hhi, polyQ_base.2.2.2]
        simp only [evalPoly, mul_zero, add_zero]; ring
      · have hm3 : 3 ≤ m := by omega
        have hm_mem : m ∈ Finset.Icc 3 48 := Finset.mem_Icc.mpr ⟨hm3, hm48⟩
        refine le_antisymm ?_ ?_
        · obtain ⟨a, b, hb1, hba, hab, heq⟩ := exists_split_maxTwoRecWeight hm3 h0
          have hb_half : b ≤ m / 2 := by omega
          have ha_eq : a = m - b := by omega
          subst ha_eq
          rw [heq, ih (m - b) (by omega) (by omega), ih b (by omega) (by omega)]
          have hsp_eq : evalPoly (polyQ (m - b)) α * α ^ b + evalPoly (polyQ b) α * α ^ (m - b) +
              ((m - b : ℕ) : ℝ) * (b : ℝ) = evalPoly (polySplit polyQ b (m - b)) α := by
            rw [evalPoly_polySplit]; ring
          rw [hsp_eq]
          have hpair :
              if isExceptionalPair m b then
                (polyQ b == polyP b && polyQ (m - b) == polyP (m - b) &&
                  allNonneg (polyShift (.ofNat 2)
                    (polySub (polyP m) (polySplit polyP b (m - b))))) = true
              else
                allNonneg (polyShift (.ofNat 2)
                  (polySub (polyQ m) (polySplit polyQ b (m - b)))) = true := by
            have hrun {lo hi : ℕ} (hchk : checkCaseBRange lo hi = true)
                (hmlo : lo ≤ m) (hmhi : m ≤ hi) :
                (if isExceptionalPair m b then
                  polyQ b == polyP b && polyQ (m - b) == polyP (m - b) &&
                    allNonneg (polyShift (.ofNat 2)
                      (polySub (polyP m) (polySplit polyP b (m - b))))
                else
                  allNonneg (polyShift (.ofNat 2)
                    (polySub (polyQ m) (polySplit polyQ b (m - b))))) = true := by
              rw [checkCaseBRange, List.all_eq_true] at hchk
              have hm_ok := hchk m (List.mem_range'.mpr ⟨m - lo, by omega, by omega⟩)
              rw [Bool.or_eq_true, Nat.beq_eq] at hm_ok
              rcases hm_ok with hm_eq | hb_all
              · exact (hm6 hm_eq).elim
              · rw [List.all_eq_true] at hb_all
                exact hb_all b (List.mem_range'.mpr ⟨b - 1, by omega, by omega⟩)
            by_cases h24 : m ≤ 24
            · split_ifs at hrun ⊢ <;> exact hrun checkCaseB_1 hm3 h24
            · by_cases h33 : m ≤ 33
              · split_ifs at hrun ⊢ <;> exact hrun checkCaseB_2 (by omega) h33
              · by_cases h39 : m ≤ 39
                · split_ifs at hrun ⊢ <;> exact hrun checkCaseB_3 (by omega) h39
                · by_cases h43 : m ≤ 43
                  · split_ifs at hrun ⊢ <;> exact hrun checkCaseB_4 (by omega) h43
                  · by_cases h46 : m ≤ 46
                    · split_ifs at hrun ⊢ <;> exact hrun checkCaseB_5 (by omega) h46
                    · split_ifs at hrun ⊢ <;> exact hrun checkCaseB_6 (by omega) hm48
          have harg2 : α - 2 + ((.ofNat 2 : ℤ) : ℝ) = α := by
            change α - 2 + 2 = α; ring
          split_ifs at hpair with hexc
          · rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hpair
            obtain ⟨⟨hQb, hQmb⟩, hallP⟩ := hpair
            have hsp_PQ : evalPoly (polySplit polyQ b (m - b)) α =
                evalPoly (polySplit polyP b (m - b)) α := by
              rw [evalPoly_polySplit, evalPoly_polySplit, hQb, hQmb]
            rw [hsp_PQ]
            have hnn := evalPoly_nonneg_of_allNonneg hallP hu_nn
            rw [evalPoly_polyShift, harg2, evalPoly_polySub] at hnn
            linarith [evalPoly_polyP_le_polyQ hm48 hlo hhi]
          · have hnn := evalPoly_nonneg_of_allNonneg hpair hu_nn
            rw [evalPoly_polyShift, harg2, evalPoly_polySub] at hnn
            linarith
        · rw [polyQ_rec_check m hm_mem hm6, evalPoly_polySplit, dyadicExpFast_eq]
          set s := 2 ^ dyadicExp m
          have hs_lt : s < m := two_pow_dyadicExp_lt hm3
          have hms_lt : m - s < m := sub_two_pow_dyadicExp_lt hm3
          rw [← ih s hs_lt (by omega), ← ih (m - s) hms_lt (by omega)]
          exact maxTwoRecWeight_ge_split (Nat.one_le_pow _ 2 (by decide)) (by omega) (by omega) α

/-- Optimal split formula for all `3 ≤ m ≤ 48` and `2 ≤ α`. -/
theorem maxTwoRecWeight_eq_optimal_split_le_48 {m : ℕ} (hm3 : 3 ≤ m) (hm48 : m ≤ 48)
    {α : ℝ} (hα : 2 ≤ α) :
    maxTwoRecWeight m α =
      maxTwoRecWeight (optimalSplitPart m α) α * α ^ (m - optimalSplitPart m α) +
        maxTwoRecWeight (m - optimalSplitPart m α) α * α ^ optimalSplitPart m α +
        (optimalSplitPart m α : ℝ) * ((m - optimalSplitPart m α : ℕ) : ℝ) := by
  by_cases hm6 : m = 6
  · subst hm6
    by_cases hlt : α < Real.sqrt 2 + 1
    · rw [optimalSplitPart_six_of_lt hlt, maxTwoRecWeight_six_of_le (by linarith) hlt.le]
      norm_num; ring
    · push Not at hlt
      rw [optimalSplitPart_six_of_ge hlt, maxTwoRecWeight_six_of_ge hlt]
      norm_num
  · rw [optimalSplitPart_of_ne_six hm6]
    set s := 2 ^ dyadicExp m
    have hs_lt : s < m := two_pow_dyadicExp_lt hm3
    have hms_lt : m - s < m := sub_two_pow_dyadicExp_lt hm3
    have hm_mem : m ∈ Finset.Icc 3 48 := Finset.mem_Icc.mpr ⟨hm3, hm48⟩
    rcases le_total (Real.sqrt 2 + 1) α with hge | hle
    · rw [maxTwoRecWeight_eq_polyP hm48 hge,
        maxTwoRecWeight_eq_polyP (by omega) hge,
        maxTwoRecWeight_eq_polyP (by omega) hge,
        polyP_rec_check m hm_mem, dyadicExpFast_eq, evalPoly_polySplit]
    · rw [maxTwoRecWeight_eq_polyQ hm48 hα hle,
        maxTwoRecWeight_eq_polyQ (by omega) hα hle,
        maxTwoRecWeight_eq_polyQ (by omega) hα hle,
        polyQ_rec_check m hm_mem hm6, dyadicExpFast_eq, evalPoly_polySplit]

/-- For `2 ≤ α`, `h_2(5, α) ≤ g(2, α)`. -/
theorem normTwoRecWeight_five_le_dyadicSum {α : ℝ} (hα : 2 ≤ α) :
    normTwoRecWeight 5 α ≤ dyadicSum 2 α := by
  have hpos : 0 < α := by linarith
  have hden : 0 < (5 : ℝ) * α ^ 5 := by positivity
  rw [normTwoRecWeight_def, maxTwoRecWeight_five hpos.le, Nat.cast_ofNat, dyadicSum_succ,
    dyadicSum_succ, dyadicSum_zero, div_le_iff₀ hden]
  have hpow : α ^ 4 ≠ 0 := pow_ne_zero 4 hpos.ne'
  have hpow2 : α ^ 2 ≠ 0 := pow_ne_zero 2 hpos.ne'
  have hrhs : (0 + (2 : ℝ) ^ 0 / α ^ (2 ^ (0 + 1)) + (2 : ℝ) ^ 1 / α ^ (2 ^ (1 + 1))) *
      ((5 : ℝ) * α ^ 5) = 5 * α ^ 3 + 10 * α := by
    norm_num; field_simp [hpow, hpow2]; ring
  rw [hrhs]
  have hdiff : (5 * α ^ 3 + 10 * α) - 2 * (2 * α ^ 3 + 2 * α ^ 2 + 6) =
      (α - 2) * ((α - 1) ^ 2 + 5) := by ring
  have hnn : 0 ≤ (α - 2) * ((α - 1) ^ 2 + 5) :=
    mul_nonneg (by linarith) (by positivity)
  linarith

/-- For `2 ≤ α`, `h_2(5, α) = g(2, α)` holds if and only if `α = 2`. -/
theorem normTwoRecWeight_five_eq_dyadicSum_iff {α : ℝ} (hα : 2 ≤ α) :
    normTwoRecWeight 5 α = dyadicSum 2 α ↔ α = 2 := by
  refine ⟨fun heq ↦ ?_, fun h2 ↦ ?_⟩
  · have hpos : 0 < α := by linarith
    have hden : (5 : ℝ) * α ^ 5 ≠ 0 := by positivity
    rw [normTwoRecWeight_def, maxTwoRecWeight_five hpos.le, Nat.cast_ofNat, dyadicSum_succ,
      dyadicSum_succ, dyadicSum_zero, div_eq_iff hden] at heq
    have hpow : α ^ 4 ≠ 0 := pow_ne_zero 4 hpos.ne'
    have hpow2 : α ^ 2 ≠ 0 := pow_ne_zero 2 hpos.ne'
    have hrhs : (0 + (2 : ℝ) ^ 0 / α ^ (2 ^ (0 + 1)) + (2 : ℝ) ^ 1 / α ^ (2 ^ (1 + 1))) *
        ((5 : ℝ) * α ^ 5) = 5 * α ^ 3 + 10 * α := by
      norm_num; field_simp [hpow, hpow2]; ring
    rw [hrhs] at heq
    have hfac : (α - 2) * ((α - 1) ^ 2 + 5) = 0 := by linear_combination -heq
    rcases mul_eq_zero.mp hfac with h1 | h2
    · linarith
    · nlinarith [sq_nonneg (α - 1)]
  · subst h2
    rw [normTwoRecWeight_two_val_five, dyadicSum_succ, dyadicSum_succ, dyadicSum_zero]
    norm_num

private def dyadicThreeRhsPoly (m : ℕ) : List ℤ :=
  polyAdd (polyAdd (polyMulX (m - 2) [(m : ℤ)]) (polyMulX (m - 4) [2 * (m : ℤ)]))
    (polyMulX (m - 8) [4 * (m : ℤ)])

private def polyPosAtTwo (p : List ℤ) : Bool :=
  match polyShift (.ofNat 2) p with
  | [] => false
  | c :: cs => decide (1 ≤ c) && allNonneg cs

private lemma polyPosAtTwo_spec {p : List ℤ} (hp : polyPosAtTwo p = true)
    {α : ℝ} (hα : 2 ≤ α) : 0 < evalPoly p α := by
  rw [polyPosAtTwo] at hp
  cases hsh : polyShift (.ofNat 2) p with
  | nil => rw [hsh] at hp; contradiction
  | cons c cs =>
    rw [hsh, Bool.and_eq_true, decide_eq_true_eq] at hp
    have hc : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hp.1
    have hcs : 0 ≤ evalPoly cs (α - 2) := evalPoly_nonneg_of_allNonneg hp.2 (by linarith)
    have hev := evalPoly_polyShift (.ofNat 2) p (α - 2)
    have harg : α - 2 + ((.ofNat 2 : ℤ) : ℝ) = α := by change α - 2 + 2 = α; ring
    rw [hsh, harg, evalPoly] at hev
    have hmul : 0 ≤ (α - 2) * evalPoly cs (α - 2) := mul_nonneg (by linarith) hcs
    linarith

private lemma checkSpecialDyadicThree :
    ([10, 11, 14, 15] : List ℕ).all (fun m ↦
      polyPosAtTwo (polySub (dyadicThreeRhsPoly m) (polyScale 2 (polyP m))) &&
      polyPosAtTwo (polySub (dyadicThreeRhsPoly m) (polyScale 2 (polyQ m)))) = true := by
  decide

/-- Strict inequality `h_2(m, α) < g(3, α)` for `m ∈ {10, 11, 14, 15}` and all `2 ≤ α`. -/
theorem normTwoRecWeight_lt_dyadicSum_three_of_mem {m : ℕ}
    (hm : m = 10 ∨ m = 11 ∨ m = 14 ∨ m = 15) {α : ℝ} (hα : 2 ≤ α) :
    normTwoRecWeight m α < dyadicSum 3 α := by
  have hpos : 0 < α := by linarith
  have hm8 : 8 ≤ m := by rcases hm with rfl | rfl | rfl | rfl <;> decide
  have hm48 : m ≤ 48 := by rcases hm with rfl | rfl | rfl | rfl <;> decide
  have hmem : m ∈ ([10, 11, 14, 15] : List ℕ) := by
    rcases hm with rfl | rfl | rfl | rfl <;> simp
  have hall := checkSpecialDyadicThree
  rw [List.all_eq_true] at hall
  have hboth := hall m hmem
  rw [Bool.and_eq_true] at hboth
  have hrhs_eq : evalPoly (dyadicThreeRhsPoly m) α = dyadicSum 3 α * ((m : ℝ) * α ^ m) := by
    rw [dyadicThreeRhsPoly, evalPoly_polyAdd, evalPoly_polyAdd, evalPoly_polyMulX,
      evalPoly_polyMulX, evalPoly_polyMulX]
    simp only [evalPoly, mul_zero, add_zero, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat]
    rw [dyadicSum_succ, dyadicSum_succ, dyadicSum_succ, dyadicSum_zero]
    have hdiv2 : α ^ m / α ^ 2 = α ^ (m - 2) := by
      have hp : α ^ m = α ^ (m - 2) * α ^ 2 := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
      rw [hp, mul_div_cancel_right₀ _ (pow_ne_zero 2 hpos.ne')]
    have hdiv4 : α ^ m / α ^ 4 = α ^ (m - 4) := by
      have hp : α ^ m = α ^ (m - 4) * α ^ 4 := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
      rw [hp, mul_div_cancel_right₀ _ (pow_ne_zero 4 hpos.ne')]
    have hdiv8 : α ^ m / α ^ 8 = α ^ (m - 8) := by
      have hp : α ^ m = α ^ (m - 8) * α ^ 8 := by rw [← pow_add, Nat.sub_add_cancel hm8]
      rw [hp, mul_div_cancel_right₀ _ (pow_ne_zero 8 hpos.ne')]
    norm_num
    calc α ^ (m - 2) * (m : ℝ) + α ^ (m - 4) * (2 * (m : ℝ)) + α ^ (m - 8) * (4 * (m : ℝ))
        = (α ^ m / α ^ 2) * (m : ℝ) + (α ^ m / α ^ 4) * (2 * (m : ℝ)) +
            (α ^ m / α ^ 8) * (4 * (m : ℝ)) := by rw [hdiv2, hdiv4, hdiv8]
      _ = (α ^ 2)⁻¹ * ((m : ℝ) * α ^ m) + 2 / α ^ 4 * ((m : ℝ) * α ^ m) +
            4 / α ^ 8 * ((m : ℝ) * α ^ m) := by ring
      _ = ((α ^ 2)⁻¹ + 2 / α ^ 4 + 4 / α ^ 8) * ((m : ℝ) * α ^ m) := by ring
  have hden : 0 < (m : ℝ) * α ^ m :=
    mul_pos (by exact_mod_cast (by omega : 0 < m)) (pow_pos hpos m)
  rw [normTwoRecWeight_def, div_lt_iff₀ hden, ← hrhs_eq]
  rcases le_total (Real.sqrt 2 + 1) α with hge | hle
  · have hlt := polyPosAtTwo_spec hboth.1 hα
    rw [evalPoly_polySub, evalPoly_polyScale, Int.cast_ofNat,
      ← maxTwoRecWeight_eq_polyP hm48 hge] at hlt
    linarith
  · have hlt := polyPosAtTwo_spec hboth.2 hα
    rw [evalPoly_polySub, evalPoly_polyScale, Int.cast_ofNat,
      ← maxTwoRecWeight_eq_polyQ hm48 hα hle] at hlt
    linarith

end BaseCasesLe48

end Papers.arxiv_2312_11446
