module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kanstantsin Pashkovich, Alice Sayutina, "Single Sample Prophet Inequality for Uniform Matroids of
Rank 2", arXiv:2306.17716 (v1), https://arxiv.org/abs/2306.17716v1. Original paper copyright (c)
2023 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2306_17716.Formulas

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Prefix and Weighted Comparison Between Prophet and Gambler Acceptance Bounds

This module proves discrete Abel summation (summation by parts) inequalities on `Finset.Icc 1 M`
and `Fin N`, establishes the index-by-index and local group comparison bounds between the
prophet's acceptance probabilities `prophetAcceptProb` and twice the gambler's acceptance lower
bounds `gamblerAcceptLowerBound`, deduces the prefix-sum inequality for all prefixes, and derives
the weighted inequality for arbitrary nonnegative non-increasing weight sequences.

## Main declarations

* `Papers.arxiv_2306_17716.abel_summation_Icc`: discrete summation-by-parts inequality on
  `Finset.Icc 1 M`
  for nonnegative non-increasing weights.
* `Papers.arxiv_2306_17716.abel_summation_fin`: discrete summation-by-parts inequality on `Fin N`
  for
  nonnegative antitone weights.
* `Papers.arxiv_2306_17716.prophet_vs_gambler_claim1`: pointwise inequality `p_j ≤ 2 * q_j` for
  all
  `1 ≤ j < kStar` with `j ≠ jStar`.
* `Papers.arxiv_2306_17716.prophet_vs_gambler_claim2`: two-term inequality
  `p_{k*} + p_{k*-1} ≤ 2 * q_{k*-1}` when `jStar + 1 < kStar`.
* `Papers.arxiv_2306_17716.prophet_vs_gambler_claim3`: two-term inequality
  `p_{j*-1} + p_{j*} ≤ 2 * (q_{j*-1} + q_{j*})` when `jStar < kStar`.
* `Papers.arxiv_2306_17716.prophet_vs_gambler_claim3_succ`: three-term inequality
  `p_{j*-1} + p_{j*} + p_{k*} ≤ 2 * (q_{j*-1} + q_{j*})` when `kStar = jStar + 1`.
* `Papers.arxiv_2306_17716.prefix_prophet_le_two_gambler`: prefix-sum inequality
  `∑ j ∈ Finset.Icc 1 i, p_j ≤ 2 * ∑ j ∈ Finset.Icc 1 i, q_j` for every `i : ℕ`.
* `Papers.arxiv_2306_17716.weighted_prophet_le_two_gambler_Icc`: weighted inequality over
  `Finset.Icc 1 M`
  for nonnegative non-increasing weights.
* `Papers.arxiv_2306_17716.weighted_prophet_le_two_gambler_fin`: weighted inequality over `Fin N`
  for
  nonnegative antitone weights.
* `Papers.arxiv_2306_17716.comparison_fin2_witness`: concrete numerical verification on `N = 4`
  with
  `jStar = 3`, `kStar = 4`, `jY = 1`, and non-constant weights `w = ![10, 5, 3, 1]`.

## Source correspondence

All labels below refer to `version3.tex` (`arXiv:2306.17716v1`):

* `\label{claim1}`: `Papers.arxiv_2306_17716.prophet_vs_gambler_claim1`.
* `\label{claim2}`: `Papers.arxiv_2306_17716.prophet_vs_gambler_claim2`.
* `\label{claim3}`: `Papers.arxiv_2306_17716.prophet_vs_gambler_claim3` and
  `Papers.arxiv_2306_17716.prophet_vs_gambler_claim3_succ`.
* `\label{eq:main}`: `Papers.arxiv_2306_17716.prefix_prophet_le_two_gambler`.
* `\label{thm:main}` (weighted analytic comparison):
  `Papers.arxiv_2306_17716.weighted_prophet_le_two_gambler_Icc` and
  `Papers.arxiv_2306_17716.weighted_prophet_le_two_gambler_fin` (via
`Papers.arxiv_2306_17716.abel_summation_Icc` and `Papers.arxiv_2306_17716.abel_summation_fin`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2306_17716

/-! ### Abel summation (summation by parts) -/

private lemma Icc_one_succ (k : ℕ) :
    Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
  ext x
  simp only [Finset.mem_Icc, Finset.mem_insert]
  omega

private lemma not_mem_Icc_one_self (k : ℕ) :
    k + 1 ∉ Finset.Icc 1 k := by
  simp

private lemma abel_identity_Icc (M : ℕ) (a w : ℕ → ℝ) :
    ∑ j ∈ Finset.Icc 1 M, a j * w j =
      (∑ j ∈ Finset.Icc 1 M, a j) * w M +
        ∑ i ∈ Finset.Icc 1 (M - 1), (∑ j ∈ Finset.Icc 1 i, a j) * (w i - w (i + 1)) := by
  cases M with
  | zero => simp
  | succ k =>
    induction k with
    | zero => simp
    | succ m ih =>
      have h_eq :
          (∑ j ∈ Finset.Icc 1 (m + 2), a j * w j) =
            (∑ j ∈ Finset.Icc 1 (m + 1), a j * w j) + a (m + 2) * w (m + 2) := by
        rw [Icc_one_succ (m + 1), Finset.sum_insert (not_mem_Icc_one_self (m + 1)), add_comm]
      have h_pref :
          (∑ j ∈ Finset.Icc 1 (m + 2), a j) =
            (∑ j ∈ Finset.Icc 1 (m + 1), a j) + a (m + 2) := by
        rw [Icc_one_succ (m + 1), Finset.sum_insert (not_mem_Icc_one_self (m + 1)), add_comm]
      have h_diff :
          (∑ i ∈ Finset.Icc 1 (m + 1), (∑ j ∈ Finset.Icc 1 i, a j) * (w i - w (i + 1))) =
            (∑ i ∈ Finset.Icc 1 m, (∑ j ∈ Finset.Icc 1 i, a j) * (w i - w (i + 1))) +
              (∑ j ∈ Finset.Icc 1 (m + 1), a j) * (w (m + 1) - w (m + 2)) := by
        conv_lhs => rw [Icc_one_succ m, Finset.sum_insert (not_mem_Icc_one_self m), add_comm]
      simp only [Nat.add_sub_cancel] at ih ⊢
      rw [h_eq, ih, h_pref, h_diff]
      ring

/-- Discrete Abel summation (summation by parts) inequality on `Finset.Icc 1 M`: if every prefix
sum of `a` is bounded above by the corresponding prefix sum of `b`, and `w` is nonnegative and
non-increasing on `1, ..., M`, then the `w`-weighted sum of `a` is at most that of `b`. -/
theorem abel_summation_Icc {M : ℕ} {a b w : ℕ → ℝ}
    (h_prefix : ∀ i ∈ Finset.Icc 1 M, ∑ j ∈ Finset.Icc 1 i, a j ≤ ∑ j ∈ Finset.Icc 1 i, b j)
    (hw_nonneg : ∀ i ∈ Finset.Icc 1 M, 0 ≤ w i)
    (hw_anti : ∀ i ∈ Finset.Icc 1 (M - 1), w (i + 1) ≤ w i) :
    ∑ j ∈ Finset.Icc 1 M, a j * w j ≤ ∑ j ∈ Finset.Icc 1 M, b j * w j := by
  cases M with
  | zero => simp
  | succ k =>
    rw [abel_identity_Icc (k + 1) a w, abel_identity_Icc (k + 1) b w]
    have hk_mem : k + 1 ∈ Finset.Icc 1 (k + 1) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    have h_last :
        (∑ j ∈ Finset.Icc 1 (k + 1), a j) * w (k + 1) ≤
          (∑ j ∈ Finset.Icc 1 (k + 1), b j) * w (k + 1) :=
      mul_le_mul_of_nonneg_right (h_prefix (k + 1) hk_mem) (hw_nonneg (k + 1) hk_mem)
    have h_rest :
        (∑ i ∈ Finset.Icc 1 k, (∑ j ∈ Finset.Icc 1 i, a j) * (w i - w (i + 1))) ≤
          ∑ i ∈ Finset.Icc 1 k, (∑ j ∈ Finset.Icc 1 i, b j) * (w i - w (i + 1)) := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hi_mem : i ∈ Finset.Icc 1 (k + 1) := by
        rw [Finset.mem_Icc] at hi ⊢
        omega
      have hi_anti : i ∈ Finset.Icc 1 (k + 1 - 1) := by
        simpa only [Nat.add_sub_cancel] using hi
      exact mul_le_mul_of_nonneg_right (h_prefix i hi_mem) (sub_nonneg.mpr (hw_anti i hi_anti))
    simpa only [Nat.add_sub_cancel] using add_le_add h_last h_rest

private def finExtend {N : ℕ} (f : Fin N → ℝ) (k : ℕ) : ℝ :=
  if hk : 1 ≤ k ∧ k ≤ N then f ⟨k - 1, by omega⟩ else 0

private lemma finExtend_mul {N : ℕ} (f w : Fin N → ℝ) (k : ℕ) :
    finExtend (fun j ↦ f j * w j) k = finExtend f k * finExtend w k := by
  by_cases hk : 1 ≤ k ∧ k ≤ N <;> simp [finExtend, hk]

private lemma finExtend_succ {N : ℕ} (f : Fin N → ℝ) (j : Fin N) :
    finExtend f (j.1 + 1) = f j := by
  have hj : 1 ≤ j.1 + 1 ∧ j.1 + 1 ≤ N := ⟨by omega, j.2⟩
  simp [finExtend, hj]

private lemma sum_fin_eq_sum_Icc {N : ℕ} (f : Fin N → ℝ) :
    ∑ j : Fin N, f j = ∑ k ∈ Finset.Icc 1 N, finExtend f k := by
  refine Finset.sum_bij (fun j _ ↦ j.1 + 1) ?_ ?_ ?_ ?_
  · intro j _
    exact Finset.mem_Icc.mpr ⟨by omega, j.2⟩
  · intro j₁ _ j₂ _ h
    exact Fin.ext (by omega)
  · intro k hk
    rw [Finset.mem_Icc] at hk
    refine ⟨⟨k - 1, by omega⟩, Finset.mem_univ _, ?_⟩
    dsimp only
    omega
  · intro j _
    exact (finExtend_succ f j).symm

private lemma sum_filter_le_eq_sum_Icc {N : ℕ} (g : ℕ → ℝ) (i : Fin N) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j ≤ i), g (j.1 + 1)) =
      ∑ k ∈ Finset.Icc 1 (i.1 + 1), g k := by
  refine Finset.sum_bij (fun j _ ↦ j.1 + 1) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def] at hj
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro j₁ _ j₂ _ h
    exact Fin.ext (by omega)
  · intro k hk
    rw [Finset.mem_Icc] at hk
    refine ⟨⟨k - 1, by omega⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
      omega
    · dsimp only
      omega
  · intro _ _
    rfl

/-- Discrete Abel summation (summation by parts) inequality on `Fin N`: if every prefix sum
`∑ j ≤ i, p j` is bounded above by `∑ j ≤ i, q j`, and `w : Fin N → ℝ` is nonnegative and
antitone, then `∑ j, p j * w j ≤ ∑ j, q j * w j`. -/
theorem abel_summation_fin {N : ℕ} {p q w : Fin N → ℝ}
    (h_prefix : ∀ i : Fin N,
      ∑ j ∈ Finset.univ.filter (fun j ↦ j ≤ i), p j ≤
        ∑ j ∈ Finset.univ.filter (fun j ↦ j ≤ i), q j)
    (hw_nonneg : ∀ i : Fin N, 0 ≤ w i)
    (hw_anti : Antitone w) :
    ∑ j : Fin N, p j * w j ≤ ∑ j : Fin N, q j * w j := by
  rw [sum_fin_eq_sum_Icc (fun j ↦ p j * w j), sum_fin_eq_sum_Icc (fun j ↦ q j * w j)]
  simp_rw [finExtend_mul]
  refine abel_summation_Icc (M := N) ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_Icc] at hi
    let iFin : Fin N := ⟨i - 1, by omega⟩
    have hi_eq : iFin.1 + 1 = i := by dsimp [iFin]; omega
    have h_rew : ∀ f : Fin N → ℝ,
        (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j ≤ iFin), f j) =
          ∑ k ∈ Finset.Icc 1 i, finExtend f k := by
      intro f
      calc
        (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j ≤ iFin), f j)
            = ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j ≤ iFin), finExtend f (j.1 + 1) :=
              Finset.sum_congr rfl fun j _ ↦ (finExtend_succ f j).symm
        _ = ∑ k ∈ Finset.Icc 1 (iFin.1 + 1), finExtend f k :=
              sum_filter_le_eq_sum_Icc (finExtend f) iFin
        _ = ∑ k ∈ Finset.Icc 1 i, finExtend f k := by rw [hi_eq]
    rw [← h_rew p, ← h_rew q]
    exact h_prefix iFin
  · intro i hi
    rw [Finset.mem_Icc] at hi
    simp only [finExtend, hi, and_self, ↓reduceDIte]
    exact hw_nonneg _
  · intro i hi
    rw [Finset.mem_Icc] at hi
    have h1 : 1 ≤ i + 1 ∧ i + 1 ≤ N := ⟨by omega, by omega⟩
    have h2 : 1 ≤ i ∧ i ≤ N := ⟨hi.1, by omega⟩
    simp only [finExtend, h1, h2, and_self, ↓reduceDIte]
    exact hw_anti (Fin.mk_le_mk.mpr (by omega))

/-! ### Pointwise and local group comparison bounds -/

private lemma div_pow_two_eq_four_mul (x : ℝ) (k : ℕ) :
    x / (2 : ℝ) ^ k = (4 * x) / (2 : ℝ) ^ (k + 2) := by
  have hpow : (2 : ℝ) ^ (k + 2) = 4 * (2 : ℝ) ^ k := by ring
  rw [hpow, mul_div_mul_left x ((2 : ℝ) ^ k) (by norm_num)]

private lemma one_div_pow_two_eq_eight (k : ℕ) :
    1 / (2 : ℝ) ^ k = 8 / (2 : ℝ) ^ (k + 3) := by
  have hpow : (2 : ℝ) ^ (k + 3) = 8 * (2 : ℝ) ^ k := by ring
  have h8 : (1 : ℝ) / (2 : ℝ) ^ k = (8 * 1) / (8 * (2 : ℝ) ^ k) :=
    (mul_div_mul_left 1 ((2 : ℝ) ^ k) (by norm_num)).symm
  rw [hpow, h8, mul_one]

private lemma div_pow_two_le_two_mul {a b : ℝ} (k : ℕ) (h : a ≤ 2 * b) :
    a / (2 : ℝ) ^ k ≤ 2 * (b / (2 : ℝ) ^ k) := by
  rw [mul_div_assoc']
  exact div_le_div_of_nonneg_right h (pow_nonneg (by norm_num) k)

/-- Pointwise comparison for all indices `1 ≤ j < kStar` with `j ≠ jStar`: the prophet's
acceptance probability is at most twice the gambler's acceptance lower bound. -/
theorem prophet_vs_gambler_claim1 {jStar kStar jY j : ℕ}
    (hjStar : 2 ≤ jStar) (hkStar : jStar < kStar) (hjY1 : 1 ≤ jY) (hjY : jY < jStar)
    (hj1 : 1 ≤ j) (hj_lt : j < kStar) (hne : j ≠ jStar) :
    prophetAcceptProb jStar kStar j ≤ 2 * gamblerAcceptLowerBound jStar kStar jY j := by
  rcases lt_or_gt_of_ne hne with hj_lt_jStar | hj_gt_jStar
  · rw [prophetAcceptProb_lt_jStar hj1 hj_lt_jStar, div_pow_two_eq_four_mul (j : ℝ) j]
    have hj_real : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr hj1
    by_cases h_sub2 : j + 2 ≤ jStar
    · rw [gamblerAcceptLowerBound_le_sub_two hj1 h_sub2 hj_lt]
      exact div_pow_two_le_two_mul (j + 2) (by linarith)
    · have h_pred : j + 1 = jStar := by omega
      by_cases hk_gt : jStar + 1 < kStar
      · by_cases hjY_eq : jY = jStar - 1
        · rw [gamblerAcceptLowerBound_pred_jStar_gt_eq hj1 h_pred hk_gt hjY_eq]
          exact div_pow_two_le_two_mul (j + 2) (by linarith)
        · rw [gamblerAcceptLowerBound_pred_jStar_gt_ne hj1 h_pred hk_gt hjY_eq]
          have hj2 : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (show 2 ≤ j by omega)
          exact div_pow_two_le_two_mul (j + 2) (by linarith)
      · have hk_succ : kStar = jStar + 1 := by omega
        rw [gamblerAcceptLowerBound_pred_jStar_succ hj1 h_pred hk_succ]
        exact div_pow_two_le_two_mul (j + 2) (by linarith)
  · rw [prophetAcceptProb_between hj_gt_jStar hj_lt]
    by_cases hj_next : j + 1 < kStar
    · have hj2_gt : 2 ≤ j := Nat.le_trans hjStar (Nat.le_of_lt hj_gt_jStar)
      rw [gamblerAcceptLowerBound_between_lt hj_gt_jStar hj_next,
        div_pow_two_eq_four_mul 1 (j - 2), mul_one, Nat.sub_add_cancel hj2_gt]
      exact div_pow_two_le_two_mul j (by norm_num)
    · have hj_eq : j + 1 = kStar := by omega
      rw [gamblerAcceptLowerBound_between_pred_kStar hj_gt_jStar hj_eq]
      exact div_pow_two_le_two_mul (j - 2) (by norm_num)

/-- Two-term tail comparison at `kStar` and `kStar - 1` when `jStar + 1 < kStar`: the sum of the
prophet's acceptance probabilities at `kStar` and `kStar - 1` is at most twice the gambler's
acceptance lower bound at `kStar - 1`. -/
theorem prophet_vs_gambler_claim2 {jStar kStar jY : ℕ}
    (hjStar : 2 ≤ jStar) (hkStar : jStar + 1 < kStar) :
    prophetAcceptProb jStar kStar kStar + prophetAcceptProb jStar kStar (kStar - 1) ≤
      2 * gamblerAcceptLowerBound jStar kStar jY (kStar - 1) := by
  have hjk : jStar < kStar := Nat.lt_of_succ_lt hkStar
  have h_gt : jStar < kStar - 1 := Nat.lt_sub_of_add_lt hkStar
  have hk4 : 4 ≤ kStar := Nat.le_trans (Nat.add_le_add_right hjStar 2) hkStar
  have h_lt : kStar - 1 < kStar :=
    Nat.sub_one_lt (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 0 < 4) hk4))
  have h_pred : (kStar - 1) + 1 = kStar := Nat.sub_add_cancel (by omega)
  have h_exp : (kStar - 1) - 2 = kStar - 3 := by omega
  rw [prophetAcceptProb_eq_kStar hjk, prophetAcceptProb_between h_gt h_lt,
    gamblerAcceptLowerBound_between_pred_kStar h_gt h_pred, h_exp]
  linarith

/-- Two-term comparison around `jStar` when `jStar < kStar`: the sum of the prophet's acceptance
probabilities at `jStar - 1` and `jStar` is at most twice the corresponding sum for the gambler. -/
theorem prophet_vs_gambler_claim3 {jStar kStar jY : ℕ}
    (hjStar : 2 ≤ jStar) (hkStar : jStar < kStar) :
    prophetAcceptProb jStar kStar (jStar - 1) + prophetAcceptProb jStar kStar jStar ≤
      2 * (gamblerAcceptLowerBound jStar kStar jY (jStar - 1) +
        gamblerAcceptLowerBound jStar kStar jY jStar) := by
  have hj1 : 1 ≤ jStar - 1 := by omega
  have hj_lt : jStar - 1 < jStar := by omega
  have h_pred : (jStar - 1) + 1 = jStar := by omega
  have h_exp : (jStar - 1) + 2 = jStar + 1 := by omega
  rw [prophetAcceptProb_lt_jStar hj1 hj_lt, prophetAcceptProb_eq_jStar (by omega),
    div_pow_two_eq_four_mul ((jStar - 1 : ℕ) : ℝ) (jStar - 1), h_exp, ← add_div]
  by_cases hk_gt : jStar + 1 < kStar
  · rw [gamblerAcceptLowerBound_eq_jStar_gt (by omega) hk_gt]
    by_cases hjY_eq : jY = jStar - 1
    · rw [gamblerAcceptLowerBound_pred_jStar_gt_eq hj1 h_pred hk_gt hjY_eq, h_exp, ← add_div]
      exact div_pow_two_le_two_mul (jStar + 1) (by linarith)
    · rw [gamblerAcceptLowerBound_pred_jStar_gt_ne hj1 h_pred hk_gt hjY_eq, h_exp, ← add_div]
      exact div_pow_two_le_two_mul (jStar + 1) (by linarith)
  · have hk_succ : kStar = jStar + 1 := by omega
    rw [gamblerAcceptLowerBound_pred_jStar_succ hj1 h_pred hk_succ,
      gamblerAcceptLowerBound_eq_jStar_succ (by omega) hk_succ, h_exp, ← add_div]
    exact div_pow_two_le_two_mul (jStar + 1) (by linarith)

/-- Three-term comparison around `jStar` in the boundary case `kStar = jStar + 1`: the sum of the
prophet's acceptance probabilities at `jStar - 1`, `jStar`, and `kStar` is at most twice the sum
of the gambler's acceptance lower bounds at `jStar - 1` and `jStar`. -/
theorem prophet_vs_gambler_claim3_succ {jStar kStar jY : ℕ}
    (hjStar : 2 ≤ jStar) (hkStar : kStar = jStar + 1) :
    prophetAcceptProb jStar kStar (jStar - 1) + prophetAcceptProb jStar kStar jStar +
        prophetAcceptProb jStar kStar kStar ≤
      2 * (gamblerAcceptLowerBound jStar kStar jY (jStar - 1) +
        gamblerAcceptLowerBound jStar kStar jY jStar) := by
  have hj1 : 1 ≤ jStar - 1 := by omega
  have hj_lt : jStar - 1 < jStar := by omega
  have hjk : jStar < kStar := by omega
  have h_pred : (jStar - 1) + 1 = jStar := by omega
  have h_exp : (jStar - 1) + 2 = jStar + 1 := by omega
  have hk_exp : kStar - 3 = jStar - 2 := by omega
  have h_exp3 : (jStar - 2) + 3 = jStar + 1 := by omega
  rw [prophetAcceptProb_lt_jStar hj1 hj_lt, prophetAcceptProb_eq_jStar (by omega),
    prophetAcceptProb_eq_kStar hjk, hk_exp,
    div_pow_two_eq_four_mul ((jStar - 1 : ℕ) : ℝ) (jStar - 1), h_exp,
    one_div_pow_two_eq_eight (jStar - 2), h_exp3, ← add_div, ← add_div,
    gamblerAcceptLowerBound_pred_jStar_succ hj1 h_pred hkStar,
    gamblerAcceptLowerBound_eq_jStar_succ (by omega) hkStar, h_exp, ← add_div]
  exact div_pow_two_le_two_mul (jStar + 1) (by linarith)

/-! ### Prefix and weighted prophet-gambler inequalities -/

private lemma sum_Icc_split {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (f : ℕ → ℝ) :
    ∑ j ∈ Finset.Icc a c, f j =
      (∑ j ∈ Finset.Icc a b, f j) + ∑ j ∈ Finset.Icc (b + 1) c, f j := by
  have h_union : Finset.Icc a b ∪ Finset.Icc (b + 1) c = Finset.Icc a c := by
    ext x
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  have h_disj : Disjoint (Finset.Icc a b) (Finset.Icc (b + 1) c) := by
    refine Finset.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
    simp only [Finset.mem_Icc] at hx1 hx2
    omega
  rw [← h_union, Finset.sum_union h_disj]

private lemma sum_Icc_one_pred_pair {m : ℕ} (hm : 2 ≤ m) (f : ℕ → ℝ) :
    ∑ j ∈ Finset.Icc 1 m, f j =
      (∑ j ∈ Finset.Icc 1 (m - 2), f j) + (f (m - 1) + f m) := by
  have hm1 : m = (m - 1) + 1 := by omega
  have hm2 : m - 1 = (m - 2) + 1 := by omega
  conv_lhs => rw [hm1]
  rw [Icc_one_succ (m - 1), Finset.sum_insert (not_mem_Icc_one_self (m - 1)), ← hm1]
  conv_lhs => rhs; rw [hm2]
  rw [Icc_one_succ (m - 2), Finset.sum_insert (not_mem_Icc_one_self (m - 2)), ← hm2]
  ring

private lemma sum_Icc_le_two_of_claim1 {jStar kStar jY a b : ℕ}
    (hjStar : 2 ≤ jStar) (hkStar : jStar < kStar) (hjY1 : 1 ≤ jY) (hjY : jY < jStar)
    (h_range : ∀ j ∈ Finset.Icc a b, 1 ≤ j ∧ j < kStar ∧ j ≠ jStar) :
    ∑ j ∈ Finset.Icc a b, prophetAcceptProb jStar kStar j ≤
      2 * ∑ j ∈ Finset.Icc a b, gamblerAcceptLowerBound jStar kStar jY j := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  obtain ⟨hj1, hj_lt, hne⟩ := h_range j hj
  exact prophet_vs_gambler_claim1 hjStar hkStar hjY1 hjY hj1 hj_lt hne

/-- Prefix-sum comparison inequality: for every `i : ℕ`, the sum of the prophet's acceptance
probabilities over `1, ..., i` is at most twice the corresponding sum for the gambler. -/
theorem prefix_prophet_le_two_gambler {jStar kStar jY : ℕ}
    (hjStar : 2 ≤ jStar) (hkStar : jStar < kStar) (hjY1 : 1 ≤ jY) (hjY : jY < jStar) (i : ℕ) :
    ∑ j ∈ Finset.Icc 1 i, prophetAcceptProb jStar kStar j ≤
      2 * ∑ j ∈ Finset.Icc 1 i, gamblerAcceptLowerBound jStar kStar jY j := by
  have h_le_pred_kStar : ∀ m : ℕ, m ≤ kStar - 1 →
      ∑ j ∈ Finset.Icc 1 m, prophetAcceptProb jStar kStar j ≤
        2 * ∑ j ∈ Finset.Icc 1 m, gamblerAcceptLowerBound jStar kStar jY j := by
    intro m hm
    by_cases hm_lt : m ≤ jStar - 1
    · refine sum_Icc_le_two_of_claim1 hjStar hkStar hjY1 hjY fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      exact ⟨hj.1, by omega, by omega⟩
    · have hm_ge : jStar ≤ m := by omega
      rw [sum_Icc_split (by omega : 1 ≤ jStar) hm_ge, sum_Icc_one_pred_pair hjStar,
        sum_Icc_split (by omega : 1 ≤ jStar) hm_ge, sum_Icc_one_pred_pair hjStar]
      have h1 := sum_Icc_le_two_of_claim1 hjStar hkStar hjY1 hjY (a := 1) (b := jStar - 2)
        fun j hj ↦ by rw [Finset.mem_Icc] at hj; exact ⟨hj.1, by omega, by omega⟩
      have h2 := prophet_vs_gambler_claim3 (jY := jY) hjStar hkStar
      have h3 := sum_Icc_le_two_of_claim1 hjStar hkStar hjY1 hjY (a := jStar + 1) (b := m)
        fun j hj ↦ by rw [Finset.mem_Icc] at hj; exact ⟨by omega, by omega, by omega⟩
      linarith
  by_cases hi_lt : i ≤ kStar - 1
  · exact h_le_pred_kStar i hi_lt
  · have hi_ge : kStar ≤ i := by omega
    have h_kStar :
        ∑ j ∈ Finset.Icc 1 kStar, prophetAcceptProb jStar kStar j ≤
          2 * ∑ j ∈ Finset.Icc 1 kStar, gamblerAcceptLowerBound jStar kStar jY j := by
      have hq_k : gamblerAcceptLowerBound jStar kStar jY kStar = 0 :=
        gamblerAcceptLowerBound_kStar_le le_rfl
      by_cases hk_succ : kStar = jStar + 1
      · have hk_split : ∀ f : ℕ → ℝ,
            ∑ j ∈ Finset.Icc 1 kStar, f j =
              (∑ j ∈ Finset.Icc 1 (jStar - 2), f j) + (f (jStar - 1) + f jStar + f kStar) := by
          intro f
          rw [sum_Icc_split (by omega : 1 ≤ jStar) (by omega : jStar ≤ kStar),
            sum_Icc_one_pred_pair hjStar, hk_succ, Finset.Icc_self, Finset.sum_singleton, ← hk_succ]
          ring
        rw [hk_split (prophetAcceptProb jStar kStar),
          hk_split (gamblerAcceptLowerBound jStar kStar jY), hq_k, add_zero]
        have h1 := sum_Icc_le_two_of_claim1 hjStar hkStar hjY1 hjY (a := 1) (b := jStar - 2)
          fun j hj ↦ by rw [Finset.mem_Icc] at hj; exact ⟨hj.1, by omega, by omega⟩
        have h2 := prophet_vs_gambler_claim3_succ (jY := jY) hjStar hk_succ
        linarith
      · have hk_gt : jStar + 1 < kStar := by omega
        have hk2 : 2 ≤ kStar := by omega
        rw [sum_Icc_one_pred_pair hk2, sum_Icc_one_pred_pair hk2, hq_k, add_zero]
        have h1 := h_le_pred_kStar (kStar - 2) (by omega)
        have h2 := prophet_vs_gambler_claim2 (jY := jY) hjStar hk_gt
        linarith
    have hp_tail : ∑ j ∈ Finset.Icc (kStar + 1) i, prophetAcceptProb jStar kStar j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      exact prophetAcceptProb_gt_kStar (by omega) (by omega)
    have hq_tail :
        ∑ j ∈ Finset.Icc (kStar + 1) i, gamblerAcceptLowerBound jStar kStar jY j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      exact gamblerAcceptLowerBound_kStar_le (by omega)
    rw [sum_Icc_split (by omega : 1 ≤ kStar) hi_ge, hp_tail, add_zero,
      sum_Icc_split (by omega : 1 ≤ kStar) hi_ge, hq_tail, add_zero]
    exact h_kStar

/-- Weighted prophet-gambler inequality on `Finset.Icc 1 M`: for any nonnegative non-increasing
weight sequence `w`, the prophet's expected acceptance weight on `1, ..., M` is at most twice
the gambler's lower bound. -/
theorem weighted_prophet_le_two_gambler_Icc {M jStar kStar jY : ℕ}
    (hjStar : 2 ≤ jStar) (hkStar : jStar < kStar) (hjY1 : 1 ≤ jY) (hjY : jY < jStar)
    {w : ℕ → ℝ} (hw_nonneg : ∀ i ∈ Finset.Icc 1 M, 0 ≤ w i)
    (hw_anti : ∀ i ∈ Finset.Icc 1 (M - 1), w (i + 1) ≤ w i) :
    ∑ j ∈ Finset.Icc 1 M, prophetAcceptProb jStar kStar j * w j ≤
      2 * ∑ j ∈ Finset.Icc 1 M, gamblerAcceptLowerBound jStar kStar jY j * w j := by
  have h_mul :
      2 * ∑ j ∈ Finset.Icc 1 M, gamblerAcceptLowerBound jStar kStar jY j * w j =
        ∑ j ∈ Finset.Icc 1 M, (2 * gamblerAcceptLowerBound jStar kStar jY j) * w j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [h_mul]
  refine abel_summation_Icc (M := M) ?_ hw_nonneg hw_anti
  intro i _
  rw [← Finset.mul_sum]
  exact prefix_prophet_le_two_gambler hjStar hkStar hjY1 hjY i

/-- Weighted prophet-gambler inequality on `Fin N`: for any nonnegative antitone weight vector
`w : Fin N → ℝ`, the prophet's expected acceptance weight is at most twice the gambler's lower
bound. -/
theorem weighted_prophet_le_two_gambler_fin {N jStar kStar jY : ℕ}
    (hjStar : 2 ≤ jStar) (hkStar : jStar < kStar) (hjY1 : 1 ≤ jY) (hjY : jY < jStar)
    {w : Fin N → ℝ} (hw_nonneg : ∀ j : Fin N, 0 ≤ w j) (hw_anti : Antitone w) :
    ∑ j : Fin N, prophetAcceptProb jStar kStar (j.1 + 1) * w j ≤
      2 * ∑ j : Fin N, gamblerAcceptLowerBound jStar kStar jY (j.1 + 1) * w j := by
  have h_mul :
      2 * ∑ j : Fin N, gamblerAcceptLowerBound jStar kStar jY (j.1 + 1) * w j =
        ∑ j : Fin N, (2 * gamblerAcceptLowerBound jStar kStar jY (j.1 + 1)) * w j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [h_mul]
  refine abel_summation_fin ?_ hw_nonneg hw_anti
  intro i
  rw [← Finset.mul_sum, sum_filter_le_eq_sum_Icc (prophetAcceptProb jStar kStar) i,
    sum_filter_le_eq_sum_Icc (gamblerAcceptLowerBound jStar kStar jY) i]
  exact prefix_prophet_le_two_gambler hjStar hkStar hjY1 hjY (i.1 + 1)

/-! ### Concrete verification witness -/

/-- Concrete numerical verification of the weighted prophet-gambler inequality on `N = 4` with
`jStar = 3`, `kStar = 4`, `jY = 1`, and non-constant weights `w = ![10, 5, 3, 1]`, evaluating both
sums explicitly (`19 / 2 < 2 * (23 / 4)`). -/
theorem comparison_fin2_witness :
    let w : Fin 4 → ℝ := ![10, 5, 3, 1]
    (∑ j : Fin 4, prophetAcceptProb 3 4 (j.1 + 1) * w j) = 19 / 2 ∧
      (∑ j : Fin 4, gamblerAcceptLowerBound 3 4 1 (j.1 + 1) * w j) = 23 / 4 ∧
      (∑ j : Fin 4, prophetAcceptProb 3 4 (j.1 + 1) * w j) <
        2 * ∑ j : Fin 4, gamblerAcceptLowerBound 3 4 1 (j.1 + 1) * w j := by
  intro w
  obtain ⟨hp1, hp2, hp3, hp4, hq1, hq2, hq3, hq4⟩ := formulas_fin2_witness
  have hp_sum : (∑ j : Fin 4, prophetAcceptProb 3 4 (j.1 + 1) * w j) = 19 / 2 := by
    norm_num [Fin.sum_univ_four, hp1, hp2, hp3, hp4, w]
  have hq_sum : (∑ j : Fin 4, gamblerAcceptLowerBound 3 4 1 (j.1 + 1) * w j) = 23 / 4 := by
    norm_num [Fin.sum_univ_four, hq1, hq2, hq3, hq4, w]
  refine ⟨hp_sum, hq_sum, ?_⟩
  linarith

end Papers.arxiv_2306_17716
