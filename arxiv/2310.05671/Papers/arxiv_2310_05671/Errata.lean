module

/- Source paper attribution (adapted work):
Authors/Creators: S. R. Mane.
Title: Convexity and monotonicity of the probability mass function of the Poisson distribution of
order k.
Source: arXiv:2310.05671 (staged preprint dated 2023-10-09), https://arxiv.org/abs/2310.05671.
Copyright: Copyright © 2023 S. R. Mane (retained under CC BY 4.0).
License: Creative Commons Attribution 4.0 International (CC BY 4.0),
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode); provided without warranties (Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: No endorsement by the original author is implied. -/

public import PaperLib.Probability.Distributions.PoissonOrder.Combinatorics
public import Papers.arxiv_2310_05671.Defs

import Mathlib.Analysis.Real.Sqrt

/-!
# Statement Discrepancies and Repaired Identities for Poisson Distributions of Order $k$

Counterexamples on `poissonOrderMeasure`, `poissonOrderPMF`, `poissonOrderScaledPMF`, and
`poissonOrderBackwardDiff` alongside repaired identities for four discrepancies in S. R. Mane's
*Convexity and monotonicity of the probability mass function of the Poisson distribution of order
$k$* (`CC23_8.tex`, arXiv:2310.05671, dated 2023-10-09).

## Main declarations

- **Backward finite differences**: `Papers.arxiv_2310_05671.rawAlternatingBackwardDiff`,
  `Papers.arxiv_2310_05671.rawAlternatingBackwardDiff_def`,
  `Papers.arxiv_2310_05671.rawAlternatingBackwardDiff_eq_neg_backwardDiff`,
  `Papers.arxiv_2310_05671.rawAlternatingBackwardDiff_two_one_two_eq`,
  `Papers.arxiv_2310_05671.rawAlternatingBackwardDiff_two_one_two_lt_zero`,
  `Papers.arxiv_2310_05671.rawAlternatingBackwardDiff_two_one_two_ne_diff`,
  `Papers.arxiv_2310_05671.poissonOrderBackwardDiff_two_one_two`,
  `Papers.arxiv_2310_05671.poissonOrderBackwardDiff_eq_sum_of_le`,
  `Papers.arxiv_2310_05671.poissonOrderBackwardDiff_pos_of_le`,
  `Papers.arxiv_2310_05671.poissonOrderPMF_backwardDiff_pos_of_le`.
- **Second difference ($k = 3, n = 6$)**:
  `Papers.arxiv_2310_05671.poissonOrderScaledPMF_three_second_diff_six_expanded`,
  `Papers.arxiv_2310_05671.not_k3_second_diff_seven_twentyfourths`,
  `Papers.arxiv_2310_05671.not_k3_second_diff_seven_twentyfourths_of_ne_zero`,
  `Papers.arxiv_2310_05671.poissonOrderPMF_three_second_diff_six_one`.
- **Second-block difference**: `Papers.arxiv_2310_05671.not_delta1_cubic_term_quartic`,
  `Papers.arxiv_2310_05671.poissonOrderScaledPMF_two_four_sub_three_ne_quartic_trunc`,
  `Papers.arxiv_2310_05671.poissonOrderScaledPMF_sub_block_two`,
  `Papers.arxiv_2310_05671.poissonOrderScaledPMF_add_two_sub_add_one_expansion`,
  `Papers.arxiv_2310_05671.poissonOrderPMF_add_two_sub_add_one_expansion`.
- **Root $\lambda_{3,4}$ ($k = 2$)**: `Papers.arxiv_2310_05671.k2_adjRoot_pos`,
  `Papers.arxiv_2310_05671.k2_adjRoot_cubic_lt_zero`,
  `Papers.arxiv_2310_05671.not_k2_adjRoot_cubic_eq_zero`,
  `Papers.arxiv_2310_05671.k2_adjRoot_quartic_eq_zero`,
  `Papers.arxiv_2310_05671.poissonOrderScaledPMF_two_three_sub_two`,
  `Papers.arxiv_2310_05671.poissonOrderScaledPMF_two_four_sub_three`,
  `Papers.arxiv_2310_05671.poissonOrderScaledPMF_two_four_sub_three_adjRoot`,
  `Papers.arxiv_2310_05671.poissonOrderScaledPMF_two_four_sub_three_eq_zero_iff`,
  `Papers.arxiv_2310_05671.exists_pos_poissonOrderMeasure_two_four_eq_three_adjRoot`.

## Source correspondence (`CC23_8.tex`, arXiv:2310.05671)

- Eq. (3.2) (`CC23_8.tex:446`) and Proposition 3.1 (`CC23_8.tex:514`):
  `Papers.arxiv_2310_05671.rawAlternatingBackwardDiff`,
  `Papers.arxiv_2310_05671.rawAlternatingBackwardDiff_two_one_two_lt_zero`,
  `Papers.arxiv_2310_05671.poissonOrderBackwardDiff_eq_sum_of_le`.
- Section 4 (`CC23_8.tex:623, 686, 740`):
  `Papers.arxiv_2310_05671.not_k3_second_diff_seven_twentyfourths`,
  `Papers.arxiv_2310_05671.not_delta1_cubic_term_quartic`,
  `Papers.arxiv_2310_05671.poissonOrderScaledPMF_add_two_sub_add_one_expansion`,
  `Papers.arxiv_2310_05671.not_k2_adjRoot_cubic_eq_zero`,
  `Papers.arxiv_2310_05671.exists_pos_poissonOrderMeasure_two_four_eq_three_adjRoot`.

## Formalization Notes (`CC23_8.tex`, arXiv:2310.05671)

- Eq. (3.2) and Proposition 3.1 (`CC23_8.tex:446, 514`): `(-1)^{j-1}` yields
  `-poissonOrderBackwardDiff k r m n` (`-1 / 2` at `k = 2, r = 1, m = 1, n = 2`) instead of
  `(-1)^j` (`1 / 2` in eqs. (3.3a)–(3.3b)).
- Section 4 (`k = 3`, `CC23_8.tex:623`): `7\lambda^4 / 24` replaces `\lambda^4 / 8`
  (`-11 / 720` vs `-131 / 720` at `r = 1`).
- Section 4 (`p_n - p_{n-1}`, `CC23_8.tex:686`): `\lambda^4 / 4!` replaces `\lambda^3 / 3!`
  (`-5 / 12` vs `-1 / 6` at `k = 2, n = 4, r = 1`).
- Section 4 Remark 4.4 (`k = 2`, `CC23_8.tex:740`):
  `\frac16\lambda^3 + \frac12\lambda^2 - \lambda = 0` (`p_3 - p_2 = 0`, negative at
  `2(\sqrt{7} - 2)`) replaces
  `p_4 - p_3 = \frac1{24}\lambda^4 + \frac13\lambda^3 - \frac12\lambda^2 = 0`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators Nat NNReal

namespace Papers.arxiv_2310_05671

private lemma pascal_sub_sum (a n : ℕ) (han : a + 1 ≤ n) (f : ℕ → ℝ) :
    (∑ j ∈ Finset.Icc a n, ((n - a).choose (j - a) : ℝ) * f j) -
        (∑ j ∈ Finset.Icc a (n - 1), ((n - 1 - a).choose (j - a) : ℝ) * f j) =
      ∑ j ∈ Finset.Icc (a + 1) n, ((n - (a + 1)).choose (j - (a + 1)) : ℝ) * f j := by
  have hico2 : Finset.Icc a (n - 1) = Finset.Ico a n := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [show Finset.Icc a n = Finset.Ico a (n + 1) from rfl, hico2,
    show Finset.Icc (a + 1) n = Finset.Ico (a + 1) (n + 1) from rfl,
    Finset.sum_Ico_succ_top (by omega : a ≤ n), Finset.sum_Ico_succ_top (by omega : a + 1 ≤ n),
    Nat.choose_self, Nat.choose_self, Nat.cast_one, one_mul, add_sub_right_comm]
  congr 1
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_sum_Ico_succ_bot (by omega : a < n),
    show ((n - a).choose (a - a) : ℝ) * f a - ((n - 1 - a).choose (a - a) : ℝ) * f a = 0 by
      simp, zero_add]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' := Finset.mem_Ico.mp hj
  rw [show (n - a).choose (j - a) =
      (n - 1 - a).choose (j - (a + 1)) + (n - 1 - a).choose (j - a) by
    rw [show n - a = (n - 1 - a) + 1 by omega, show j - a = (j - (a + 1)) + 1 by omega]
    exact Nat.choose_succ_succ (n - 1 - a) (j - (a + 1)),
    Nat.cast_add, add_mul, show n - (a + 1) = n - 1 - a by omega]; ring

private lemma sum_Icc_two_split {m : ℕ} (hm : 2 ≤ m) (f : ℕ → ℝ) :
    ∑ j ∈ Finset.Icc 2 m, f j = f 2 + (if 3 ≤ m then f 3 else 0) + ∑ j ∈ Finset.Icc 4 m, f j := by
  by_cases hm3 : 3 ≤ m
  · have h2 : Finset.Icc 2 m = insert 2 (Finset.Icc 3 m) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h3 : Finset.Icc 3 m = insert 3 (Finset.Icc 4 m) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h2, Finset.sum_insert (by simp), h3, Finset.sum_insert (by simp), ite_eq_left hm3]; ring
  · have hm2 : m = 2 := by omega
    subst m; rw [Finset.Icc_self, Finset.sum_singleton, ite_eq_right hm3,
      show Finset.Icc 4 2 = ∅ from rfl, Finset.sum_empty]; ring

private lemma k2_adjRoot_sq_eq :
    (2 * (Real.sqrt 7 - 2)) ^ 2 = 12 - 8 * (2 * (Real.sqrt 7 - 2)) := by
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7)]

/-! ### Discrepancy 1: alternating sign in backward finite differences -/

/-- Raw alternating backward difference with exponent `(j : ℤ) - 1`. -/
@[expose] def rawAlternatingBackwardDiff (k : ℕ) (r : ℝ) (m n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (m + 1),
    (-1 : ℝ) ^ ((j : ℤ) - 1) * (m.choose j : ℝ) * poissonOrderScaledPMF k r (n - j)

/-- Definitional unfolding of `Papers.arxiv_2310_05671.rawAlternatingBackwardDiff`. -/
lemma rawAlternatingBackwardDiff_def (k : ℕ) (r : ℝ) (m n : ℕ) :
    rawAlternatingBackwardDiff k r m n =
      ∑ j ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ ((j : ℤ) - 1) * (m.choose j : ℝ) * poissonOrderScaledPMF k r (n - j) := rfl

/-- Using `(-1) ^ ((j : ℤ) - 1)` in place of `(-1) ^ j` negates `poissonOrderBackwardDiff`. -/
theorem rawAlternatingBackwardDiff_eq_neg_backwardDiff (k : ℕ) (r : ℝ) (m n : ℕ) :
    rawAlternatingBackwardDiff k r m n = -poissonOrderBackwardDiff k r m n := by
  rw [rawAlternatingBackwardDiff_def, poissonOrderBackwardDiff_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hneg : (-1 : ℝ) ^ ((j : ℤ) - 1) = -((-1 : ℝ) ^ j) := by
    rw [zpow_sub₀ (by norm_num), zpow_natCast, zpow_one]; ring
  rw [hneg]; ring

/-- At `k = 2, r = 1, m = 1, n = 2`, `rawAlternatingBackwardDiff 2 1 1 2 = -1 / 2`. -/
theorem rawAlternatingBackwardDiff_two_one_two_eq :
    rawAlternatingBackwardDiff 2 1 1 2 = -1 / 2 := by
  rw [rawAlternatingBackwardDiff_eq_neg_backwardDiff, poissonOrderBackwardDiff_one _ _ (by decide),
    poissonOrderScaledPMF_two_two, poissonOrderScaledPMF_two_one]; norm_num

/-- Counterexample at `k = 2, r = 1, m = 1, n = 2`: `rawAlternatingBackwardDiff 2 1 1 2 < 0`. -/
theorem rawAlternatingBackwardDiff_two_one_two_lt_zero :
    rawAlternatingBackwardDiff 2 1 1 2 < 0 := by
  rw [rawAlternatingBackwardDiff_two_one_two_eq]; norm_num

/-- Counterexample: `rawAlternatingBackwardDiff 2 1 1 2 ≠ h_2(2; 1) - h_2(1; 1)`. -/
theorem rawAlternatingBackwardDiff_two_one_two_ne_diff :
    rawAlternatingBackwardDiff 2 1 1 2 ≠
      poissonOrderScaledPMF 2 1 2 - poissonOrderScaledPMF 2 1 1 := by
  rw [rawAlternatingBackwardDiff_two_one_two_eq, poissonOrderScaledPMF_two_two,
    poissonOrderScaledPMF_two_one]; norm_num

/-- Repaired witness: `poissonOrderBackwardDiff 2 1 1 2 = 1 / 2`. -/
theorem poissonOrderBackwardDiff_two_one_two : poissonOrderBackwardDiff 2 1 1 2 = 1 / 2 := by
  rw [poissonOrderBackwardDiff_one _ _ (by decide), poissonOrderScaledPMF_two_two,
    poissonOrderScaledPMF_two_one]; norm_num

/-- Repaired first-block backward-difference identity (`1 ≤ k`, `m + 1 ≤ n ≤ k`). -/
theorem poissonOrderBackwardDiff_eq_sum_of_le {k m n : ℕ} (hk : 1 ≤ k) (hmn : m + 1 ≤ n)
    (hnk : n ≤ k) (r : ℝ) :
    poissonOrderBackwardDiff k r m n =
      ∑ j ∈ Finset.Icc (m + 1) n,
        ((n - m - 1).choose (j - m - 1) : ℝ) * (r ^ j / (j ! : ℝ)) := by
  induction m generalizing n with
  | zero =>
    rw [poissonOrderBackwardDiff_zero, poissonOrderScaledPMF_def,
      poissonOrderPoly_eq_sum_of_le hk hmn hnk]
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Nat.zero_add, Nat.sub_zero]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  | succ m ih =>
    rw [poissonOrderBackwardDiff_succ k r m (by omega : 1 ≤ n), ih (by omega) hnk,
      ih (by omega) (by omega)]
    have hs (a : ℕ) : a - m - 1 = a - (m + 1) := Nat.sub_sub a m 1
    have hs' (a : ℕ) : a - (m + 1) - 1 = a - (m + 1 + 1) := Nat.sub_sub a (m + 1) 1
    simp_rw [hs, hs']
    exact pascal_sub_sum (m + 1) n (by omega) fun j ↦ r ^ j / (j ! : ℝ)

/-- Repaired first-block positivity (`2 ≤ k`, `0 < r`, `m + 1 ≤ n ≤ k`). -/
theorem poissonOrderBackwardDiff_pos_of_le {k m n : ℕ} (hk : 2 ≤ k) {r : ℝ} (hr : 0 < r)
    (hmn : m + 1 ≤ n) (hnk : n ≤ k) : 0 < poissonOrderBackwardDiff k r m n := by
  rw [poissonOrderBackwardDiff_eq_sum_of_le (by omega) hmn hnk]
  have hterm : 0 < ((n - m - 1).choose (n - m - 1) : ℝ) * (r ^ n / (n ! : ℝ)) := by
    rw [Nat.choose_self, Nat.cast_one]; positivity
  exact hterm.trans_le (Finset.single_le_sum
    (f := fun j : ℕ ↦ ((n - m - 1).choose (j - m - 1) : ℝ) * (r ^ j / (j ! : ℝ)))
    (fun j _ ↦ by positivity) (Finset.mem_Icc.mpr ⟨hmn, le_rfl⟩))

/-- Repaired positivity on `poissonOrderPMF k r` (`2 ≤ k`, `0 < r`, `m + 1 ≤ n ≤ k`). -/
theorem poissonOrderPMF_backwardDiff_pos_of_le {k m n : ℕ} (hk : 2 ≤ k) {r : ℝ≥0} (hr : 0 < r)
    (hmn : m + 1 ≤ n) (hnk : n ≤ k) :
    0 < ∑ j ∈ Finset.range (m + 1),
      (-1 : ℝ) ^ j * (m.choose j : ℝ) * poissonOrderPMF k r (n - j) := by
  rw [show ∑ j ∈ Finset.range (m + 1),
      (-1 : ℝ) ^ j * (m.choose j : ℝ) * poissonOrderPMF k r (n - j) =
        Real.exp (-(k : ℝ) * r) * poissonOrderBackwardDiff k (r : ℝ) m n by
    rw [poissonOrderBackwardDiff_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [poissonOrderPMF_eq_exp_neg_mul_scaledPMF]; ring]
  exact mul_pos (Real.exp_pos _)
    (poissonOrderBackwardDiff_pos_of_le hk (NNReal.coe_pos.mpr hr) hmn hnk)

/-! ### Discrepancy 2: second difference at `k = 3, n = 6` -/

/-- Repaired expanded second difference at `k = 3, n = 6`. -/
theorem poissonOrderScaledPMF_three_second_diff_six_expanded (r : ℝ) :
    poissonOrderScaledPMF 3 r 6 + poissonOrderScaledPMF 3 r 4 - 2 * poissonOrderScaledPMF 3 r 5 =
      r ^ 6 / 720 + r ^ 5 / 40 + r ^ 4 / 8 - r ^ 3 / 3 := by
  rw [poissonOrderScaledPMF_three_second_diff_six]; ring

/-- Counterexample at `k = 3, r = 1`: `7 / 24` on `r ^ 4` disagrees with `-131 / 720`. -/
theorem not_k3_second_diff_seven_twentyfourths :
    poissonOrderScaledPMF 3 1 6 + poissonOrderScaledPMF 3 1 4 - 2 * poissonOrderScaledPMF 3 1 5 ≠
      (1 : ℝ) ^ 6 / 720 + (1 : ℝ) ^ 5 / 40 + 7 * (1 : ℝ) ^ 4 / 24 - (1 : ℝ) ^ 3 / 3 := by
  rw [poissonOrderScaledPMF_three_second_diff_six_expanded]; norm_num

/-- General counterexample for all `r ≠ 0` to the `7 / 24` coefficient on `r ^ 4`. -/
theorem not_k3_second_diff_seven_twentyfourths_of_ne_zero {r : ℝ} (hr : r ≠ 0) :
    poissonOrderScaledPMF 3 r 6 + poissonOrderScaledPMF 3 r 4 - 2 * poissonOrderScaledPMF 3 r 5 ≠
      r ^ 6 / 720 + r ^ 5 / 40 + 7 * r ^ 4 / 24 - r ^ 3 / 3 := by
  rw [poissonOrderScaledPMF_three_second_diff_six_expanded]
  exact fun heq ↦ hr (eq_zero_of_pow_eq_zero (by linarith : r ^ 4 = 0))

/-- Genuine-measure value at `k = 3, r = 1` of the `n = 6` second difference. -/
theorem poissonOrderPMF_three_second_diff_six_one :
    (poissonOrderMeasure 3 1).real {6} + (poissonOrderMeasure 3 1).real {4} -
        2 * (poissonOrderMeasure 3 1).real {5} = Real.exp (-3) * (-131 / 720) := by
  simp only [← poissonOrderPMF_def, poissonOrderPMF_eq_exp_neg_mul_scaledPMF, NNReal.coe_one,
    Nat.cast_ofNat, mul_one]
  have h := poissonOrderScaledPMF_three_second_diff_six_expanded 1
  norm_num at h; linear_combination Real.exp (-3) * h

/-! ### Discrepancy 3: cubic term in the second-block difference `Δ_1(n)` -/

/-- Counterexample at `k = 2, n = 4, r = 1`: `-5 / 12` (quartic term) vs `-1 / 6` (cubic term). -/
theorem not_delta1_cubic_term_quartic :
    -(1 : ℝ) ^ 2 / 2 + ((4 : ℝ) - 2 - 3 * 4 + 3 * 2 + 6) * ((1 : ℝ) ^ 4 / 24) ≠
      -(1 : ℝ) ^ 2 / 2 + (3 * (2 : ℝ) + 4 - 2 * 4) * ((1 : ℝ) ^ 3 / 6) := by
  norm_num

/-- At `k = 2, n = 4, r = 1`, `h_2(4; 1) - h_2(3; 1) = -1 / 8` differs from `-5 / 12`. -/
theorem poissonOrderScaledPMF_two_four_sub_three_ne_quartic_trunc :
    poissonOrderScaledPMF 2 1 4 - poissonOrderScaledPMF 2 1 3 ≠
      -(1 : ℝ) ^ 2 / 2 + ((4 : ℝ) - 2 - 3 * 4 + 3 * 2 + 6) * ((1 : ℝ) ^ 4 / 24) := by
  rw [poissonOrderScaledPMF_two_four, poissonOrderScaledPMF_two_three]; norm_num

/-- Exact second-block first-difference identity (`2 ≤ k`, `k + 2 ≤ n ≤ 2 * k`). -/
theorem poissonOrderScaledPMF_sub_block_two {k n : ℕ} (hk : 2 ≤ k) (hn1 : k + 2 ≤ n)
    (hn2 : n ≤ 2 * k) (r : ℝ) :
    poissonOrderScaledPMF k r n - poissonOrderScaledPMF k r (n - 1) =
      -(r ^ 2 / 2) + (3 * (k : ℝ) + 4 - 2 * (n : ℝ)) * (r ^ 3 / 6) +
        (∑ j ∈ Finset.Icc 4 n, ((n - 2).choose (j - 2) : ℝ) * (r ^ j / (j ! : ℝ))) -
        ∑ j ∈ Finset.Icc 4 (n - k),
          ((n - k - 2).choose (j - 2) : ℝ) * (r ^ j / ((j - 1)! : ℝ)) := by
  have heval (m : ℕ) (hm : k + 1 ≤ m) (hm2 : m ≤ 2 * k + 1) :
      poissonOrderScaledPMF k r m =
        (∑ j ∈ Finset.Icc 1 m, ((m - 1).choose (j - 1) : ℝ) * (r ^ j / (j ! : ℝ))) -
          ∑ j ∈ Finset.Icc 1 (m - k),
            ((m - k - 1).choose (j - 1) : ℝ) * (r ^ j / ((j - 1)! : ℝ)) := by
    rw [poissonOrderScaledPMF_def, poissonOrderPoly_eq_sum_block_two (by omega) hm hm2]
    simp only [Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Finset.mul_sum]
    refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun _ _ ↦ by ring) (Finset.sum_bij
      (fun j _ ↦ j + 1) (fun j hj ↦ Finset.mem_Icc.mpr ⟨by omega,
        by have hj' := Finset.mem_range.mp hj; omega⟩) (fun _ _ _ _ h ↦ by omega)
      (fun i hi ↦ ⟨i - 1, Finset.mem_range.mpr (by have hi' := Finset.mem_Icc.mp hi; omega),
        by have hi' := Finset.mem_Icc.mp hi; omega⟩)
      (fun j _ ↦ by rw [Nat.add_sub_cancel, pow_succ']; ring))
  have hS := pascal_sub_sum 1 n (by omega) fun j ↦ r ^ j / (j ! : ℝ)
  have hT := pascal_sub_sum 1 (n - k) (by omega) fun j ↦ r ^ j / ((j - 1)! : ℝ)
  rw [show (1 + 1 : ℕ) = 2 by decide] at hS hT
  rw [sum_Icc_two_split (by omega : 2 ≤ n), ite_eq_left (by omega : 3 ≤ n),
    show ((n - 2).choose (2 - 2) : ℝ) * (r ^ 2 / ((2)! : ℝ)) = r ^ 2 / 2 by norm_num,
    show ((n - 2).choose (3 - 2) : ℝ) * (r ^ 3 / ((3)! : ℝ)) = ((n : ℝ) - 2) * (r ^ 3 / 6) by
      rw [show 3 - 2 = 1 by decide, Nat.choose_one_right, show ((3)! : ℝ) = 6 by norm_num,
        Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat]] at hS
  have hT3 : (if 3 ≤ n - k then
        ((n - k - 2).choose (3 - 2) : ℝ) * (r ^ 3 / ((3 - 1)! : ℝ)) else 0) =
      ((n : ℝ) - (k : ℝ) - 2) * (r ^ 3 / 2) := by
    split_ifs with hnk3
    · rw [show 3 - 2 = 1 by decide, Nat.choose_one_right, show ((3 - 1)! : ℝ) = 2 by norm_num,
        Nat.cast_sub (by omega : 2 ≤ n - k), Nat.cast_sub (by omega : k ≤ n), Nat.cast_ofNat]
    · have : (n : ℝ) = (k : ℝ) + 2 := by exact_mod_cast (by omega : n = k + 2)
      linear_combination -(r ^ 3 / 2) * this
  rw [sum_Icc_two_split (by omega : 2 ≤ n - k),
    show ((n - k - 2).choose (2 - 2) : ℝ) * (r ^ 2 / ((2 - 1)! : ℝ)) = r ^ 2 by norm_num,
    hT3] at hT
  rw [heval n (by omega) (by omega), heval (n - 1) (by omega) (by omega),
    show n - 1 - k = n - k - 1 by omega]; linarith

/-- Exact repaired identity for `h_k(k + 2; r) - h_k(k + 1; r)` (`2 ≤ k`). -/
theorem poissonOrderScaledPMF_add_two_sub_add_one_expansion {k : ℕ} (hk : 2 ≤ k) (r : ℝ) :
    poissonOrderScaledPMF k r (k + 2) - poissonOrderScaledPMF k r (k + 1) =
      -(r ^ 2 / 2) + (k : ℝ) * (r ^ 3 / 6) +
        ∑ j ∈ Finset.Icc 4 (k + 2), (k.choose (j - 2) : ℝ) * (r ^ j / (j ! : ℝ)) := by
  have h := poissonOrderScaledPMF_sub_block_two hk (le_refl (k + 2)) (by omega : k + 2 ≤ 2 * k) r
  rw [show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega,
    show k + 2 - k = 2 by omega, show Finset.Icc 4 2 = ∅ from rfl, Finset.sum_empty,
    sub_zero] at h
  rw [h]; push_cast; ring

/-- Genuine-PMF form of the repaired `n = k + 2` first-difference identity (`2 ≤ k`). -/
theorem poissonOrderPMF_add_two_sub_add_one_expansion {k : ℕ} (hk : 2 ≤ k) (r : ℝ≥0) :
    poissonOrderPMF k r (k + 2) - poissonOrderPMF k r (k + 1) =
      Real.exp (-(k : ℝ) * r) * (-(r : ℝ) ^ 2 / 2 + (k : ℝ) * ((r : ℝ) ^ 3 / 6) +
        ∑ j ∈ Finset.Icc 4 (k + 2), (k.choose (j - 2) : ℝ) * ((r : ℝ) ^ j / (j ! : ℝ))) := by
  simp only [poissonOrderPMF_eq_exp_neg_mul_scaledPMF]
  rw [← mul_sub, poissonOrderScaledPMF_add_two_sub_add_one_expansion hk]; ring

/-! ### Discrepancy 4: defining equation for `λ_{3,4}` at `k = 2` -/

/-- Positivity of `λ_{3,4} = 2 * (√7 - 2)`. -/
theorem k2_adjRoot_pos : 0 < 2 * (Real.sqrt 7 - 2) := by
  linarith [Real.lt_sqrt_of_sq_lt (by norm_num : (2 : ℝ) ^ 2 < 7)]

/-- Sign check at `r = 2 * (√7 - 2)`: `(1 / 6) * r ^ 3 + (1 / 2) * r ^ 2 - r < 0`. -/
theorem k2_adjRoot_cubic_lt_zero :
    (1 / 6 : ℝ) * (2 * (Real.sqrt 7 - 2)) ^ 3 +
      (1 / 2 : ℝ) * (2 * (Real.sqrt 7 - 2)) ^ 2 - 2 * (Real.sqrt 7 - 2) < 0 := by
  set r : ℝ := 2 * (Real.sqrt 7 - 2)
  have hsq : r ^ 2 = 12 - 8 * r := k2_adjRoot_sq_eq
  have hcub : r ^ 3 = 76 * r - 96 := by linear_combination (r - 8) * hsq
  rw [hcub, hsq]; dsimp only [r]
  nlinarith [Real.sqrt_nonneg 7, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7)]

/-- Counterexample at `k = 2, r = 2 * (√7 - 2)`: `(1 / 6) * r ^ 3 + (1 / 2) * r ^ 2 - r ≠ 0`. -/
theorem not_k2_adjRoot_cubic_eq_zero :
    (1 / 6 : ℝ) * (2 * (Real.sqrt 7 - 2)) ^ 3 +
      (1 / 2 : ℝ) * (2 * (Real.sqrt 7 - 2)) ^ 2 - 2 * (Real.sqrt 7 - 2) ≠ 0 :=
  k2_adjRoot_cubic_lt_zero.ne

/-- True defining quartic equation satisfied by `r = 2 * (√7 - 2)`. -/
theorem k2_adjRoot_quartic_eq_zero :
    (1 / 24 : ℝ) * (2 * (Real.sqrt 7 - 2)) ^ 4 +
      (1 / 3 : ℝ) * (2 * (Real.sqrt 7 - 2)) ^ 3 -
      (1 / 2 : ℝ) * (2 * (Real.sqrt 7 - 2)) ^ 2 = 0 := by
  linear_combination ((2 * (Real.sqrt 7 - 2)) ^ 2 / 24) * k2_adjRoot_sq_eq

/-- `(1 / 6) * r ^ 3 + (1 / 2) * r ^ 2 - r` equals `h_2(3; r) - h_2(2; r)`. -/
theorem poissonOrderScaledPMF_two_three_sub_two (r : ℝ) :
    poissonOrderScaledPMF 2 r 3 - poissonOrderScaledPMF 2 r 2 =
      (1 / 6 : ℝ) * r ^ 3 + (1 / 2 : ℝ) * r ^ 2 - r := by
  rw [poissonOrderScaledPMF_two_three, poissonOrderScaledPMF_two_two]; ring

/-- True polynomial expression for `h_2(4; r) - h_2(3; r)`. -/
theorem poissonOrderScaledPMF_two_four_sub_three (r : ℝ) :
    poissonOrderScaledPMF 2 r 4 - poissonOrderScaledPMF 2 r 3 =
      (1 / 24 : ℝ) * r ^ 4 + (1 / 3 : ℝ) * r ^ 3 - (1 / 2 : ℝ) * r ^ 2 := by
  rw [poissonOrderScaledPMF_two_four, poissonOrderScaledPMF_two_three]; ring

/-- Repaired defining identity at `k = 2` and `r = 2 * (√7 - 2)`: `h_2(4; r) - h_2(3; r) = 0`. -/
theorem poissonOrderScaledPMF_two_four_sub_three_adjRoot :
    poissonOrderScaledPMF 2 (2 * (Real.sqrt 7 - 2)) 4 -
      poissonOrderScaledPMF 2 (2 * (Real.sqrt 7 - 2)) 3 = 0 := by
  rw [poissonOrderScaledPMF_two_four_sub_three, k2_adjRoot_quartic_eq_zero]

/-- For `0 < r`, `h_2(4; r) - h_2(3; r) = 0 ↔ r = 2 * (√7 - 2)`. -/
theorem poissonOrderScaledPMF_two_four_sub_three_eq_zero_iff {r : ℝ} (hr : 0 < r) :
    poissonOrderScaledPMF 2 r 4 - poissonOrderScaledPMF 2 r 3 = 0 ↔
      r = 2 * (Real.sqrt 7 - 2) := by
  rw [poissonOrderScaledPMF_two_four_sub_three,
    show (1 / 24 : ℝ) * r ^ 4 + (1 / 3 : ℝ) * r ^ 3 - (1 / 2 : ℝ) * r ^ 2 =
      (r ^ 2 / 24) * (r ^ 2 + 8 * r - 12) by ring,
    mul_eq_zero, or_iff_right (by positivity : r ^ 2 / 24 ≠ 0)]
  refine ⟨fun hquad ↦ ?_, fun h ↦ by rw [h]; have hsq := k2_adjRoot_sq_eq; linarith⟩
  nlinarith [Real.sqrt_nonneg 7, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7)]

/-- Genuine-measure and PMF existence of the `k = 2` adjacent-equality rate `r = 2 * (√7 - 2)`. -/
theorem exists_pos_poissonOrderMeasure_two_four_eq_three_adjRoot :
    ∃ r : ℝ≥0, 0 < r ∧ (r : ℝ) = 2 * (Real.sqrt 7 - 2) ∧
      (poissonOrderMeasure 2 r).real {4} = (poissonOrderMeasure 2 r).real {3} ∧
      poissonOrderPMF 2 r 4 = poissonOrderPMF 2 r 3 := by
  let r₀ : ℝ≥0 := ⟨2 * (Real.sqrt 7 - 2), k2_adjRoot_pos.le⟩
  have hr₀ : (r₀ : ℝ) = 2 * (Real.sqrt 7 - 2) := rfl
  have hpmf : poissonOrderPMF 2 r₀ 4 = poissonOrderPMF 2 r₀ 3 := by
    rw [poissonOrderPMF_eq_exp_neg_mul_scaledPMF, poissonOrderPMF_eq_exp_neg_mul_scaledPMF, hr₀]
    congr 1; exact sub_eq_zero.mp poissonOrderScaledPMF_two_four_sub_three_adjRoot
  refine ⟨r₀, NNReal.coe_pos.mp k2_adjRoot_pos, rfl, ?_, hpmf⟩
  rw [← poissonOrderPMF_def, ← poissonOrderPMF_def]; exact hpmf

end Papers.arxiv_2310_05671
