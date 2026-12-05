module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caelan Atamanchuk, Luc Devroye, Massimo
   Vicenzo, "An Algorithm to Recover Shredded Random Matrices", arXiv:2310.16715,
   https://arxiv.org/abs/2310.16715, DOI: https://doi.org/10.1137/23m1615784. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_16715.AlgorithmAnalysis

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Threshold Regime Witnesses and Formal Errata Counterexamples

Concrete probability sequences `ℕ → unitInterval` inhabiting the asymptotic and non-asymptotic
hypotheses of the main theorems of Atamanchuk, Devroye, and Vicenzo (*"An Algorithm to Recover
Shredded Random Matrices"*, `arXiv:2310.16715`), together with formal counterexamples on genuine
Bernoulli random matrix models witnessing the source discrepancies in Sections 4 and 5:

* **Concrete intended-domain sequences**:
  * `constHalfProbSeq` (`p n = 1 / 2`, standing upper-endpoint witness).
  * `algThresholdProbSeq` (clamped `32 * (log n)^2 / (n * (log (log n))^2)`, witnessing
    Theorem `\label{alg}`, Part 1).
  * `algPartTwoProbSeq` (clamped `72 * (log n)^2 / (n * (log (log n))^2)`, witnessing
    the threshold regime of Theorem `\label{alg}`, Part 2).
  * `threshProbSeq` (clamped `4 * log n / n`, witnessing both Lemma `\label{final}` and
    Theorem `\label{thresh}`).
* **Concrete instantiations & non-vacuity checks**:
  * `exists_chernoff_witness_constHalfProbSeq`, `exists_stepTwo_lower_witness_constHalfProbSeq`.
  * `tendsto_terminatesAtStepOne_algThresholdProbSeq`,
    `tendsto_isUniquelyReconstructible_algThresholdProbSeq`.
  * `tendsto_expected_stepTwoPermCount_atTop_algPartTwoProbSeq`,
    `not_tendsto_expected_stepTwoPermCount_one_algPartTwoProbSeq`.
  * `tendsto_firstMomentPermBound_threshProbSeq`,
    `tendsto_factorial_sq_mul_integral_permBound_threshProbSeq`,
    `tendsto_isUniquelyReconstructible_threshProbSeq`.
* **Errata counterexamples on genuine Bernoulli matrix spaces**:
  * `exists_counterexample_expected_stepTwoPermCount` (Theorem `\label{alg}`, Part 2).
  * `eventually_prob_all_posSubWeightVec_eq_gt_pow` and
    `eventually_prob_all_rowSignature_eq_gt_pow` (Section 4, `main.tex` line 602).
  * `eventually_thresh_line662_lhs_gt_rhs`, `exists_counterexample_thresh_line662`
    (Section 5, `main.tex` line 662).

## Main declarations

* `Papers.arxiv_2310_16715.constHalfProbSeq`,
  `Papers.arxiv_2310_16715.algThresholdProbSeq`,
  `Papers.arxiv_2310_16715.algPartTwoProbSeq`,
  `Papers.arxiv_2310_16715.threshProbSeq`.
* `Papers.arxiv_2310_16715.exists_counterexample_expected_stepTwoPermCount`,
  `Papers.arxiv_2310_16715.eventually_prob_all_posSubWeightVec_eq_gt_pow`,
  `Papers.arxiv_2310_16715.eventually_prob_all_rowSignature_eq_gt_pow`,
  `Papers.arxiv_2310_16715.exists_counterexample_thresh_line662`.

## Source correspondence

* `main.tex` (`arXiv:2310.16715`):
  * Theorem `\label{alg}`, Part 1 & Part 2 (Section 4, lines 526–530, 596–620):
    `algThresholdProbSeq`, `algPartTwoProbSeq`,
    `tendsto_terminatesAtStepOne_algThresholdProbSeq`,
    `exists_counterexample_expected_stepTwoPermCount`,
    `eventually_prob_all_posSubWeightVec_eq_gt_pow`,
    `eventually_prob_all_rowSignature_eq_gt_pow`.
  * Theorem `\label{thresh}` and Lemma `\label{final}` (Section 5, lines 628–630, 662;
    Section 6, lines 782–789): `threshProbSeq`, `tendsto_firstMomentPermBound_threshProbSeq`,
    `tendsto_isUniquelyReconstructible_threshProbSeq`, `exists_counterexample_thresh_line662`.

## Formalization Notes

* Section 4 (Theorem `\label{alg}`, Part 2, lines 529–530 and proof lines 596–620): along any
  sequence `p` satisfying the hypotheses (e.g. `algPartTwoProbSeq` or `constHalfProbSeq`),
  `E[stepTwoPermCount n (p n) M] → +∞` rather than `1`
  (`exists_counterexample_expected_stepTwoPermCount`). Moreover, the `j = 1, n_1 = n` step at line
  602 bounding `P(all n rows have the same sub-weight vector)` by `P(T₁ = T₂) ^ (n - 1)` fails
  for all sufficiently large `n` (`eventually_prob_all_posSubWeightVec_eq_gt_pow`,
  `eventually_prob_all_rowSignature_eq_gt_pow`).
* Section 5 (proof of Theorem `\label{thresh}`, line 662): the displayed bound writes
  `\prob(M \text{ is reconstructible})` on the left-hand side, which tends to `1` along
  `threshProbSeq`, whereas the right-hand side tends to `0`
  (`exists_counterexample_thresh_line662`).
-/

public section

namespace Papers.arxiv_2310_16715

open MeasureTheory ProbabilityTheory
open scoped Nat ProbabilityTheory

/-! ### Asymptotic helper estimates -/

section Asymptotics

private lemma tendsto_log_nat_atTop_w :
    Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private lemma tendsto_log_log_nat_atTop_w :
    Filter.Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) Filter.atTop Filter.atTop :=
  Real.tendsto_log_atTop.comp tendsto_log_nat_atTop_w

private lemma tendsto_log_div_nat_zero_w :
    Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) := by
  have h : Filter.Tendsto (fun x : ℝ ↦ Real.log x / x) Filter.atTop (nhds 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) (0 : ℝ) 1 one_ne_zero
  exact h.comp tendsto_natCast_atTop_atTop

private lemma tendsto_log_div_log_log_sq_atTop_w :
    Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) ^ 2)
      Filter.atTop Filter.atTop := by
  have h0 : Filter.Tendsto (fun x : ℝ ↦ Real.log x ^ 2 / x) Filter.atTop (nhds 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) (0 : ℝ) 2 one_ne_zero
  have hdiv : Filter.Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ)) ^ 2 / Real.log (n : ℝ))
      Filter.atTop (nhds 0) := h0.comp tendsto_log_nat_atTop_w
  have hpos : ∀ᶠ n : ℕ in Filter.atTop,
      0 < Real.log (Real.log (n : ℝ)) ^ 2 / Real.log (n : ℝ) := by
    filter_upwards [tendsto_log_nat_atTop_w.eventually_gt_atTop 1,
      tendsto_log_log_nat_atTop_w.eventually_gt_atTop 0] with n h1 h2
    positivity
  exact (Filter.Tendsto.inv_tendsto_nhdsGT_zero
    (tendsto_nhdsWithin_iff.mpr ⟨hdiv, hpos⟩)).congr fun n ↦ by simp [inv_div]

private lemma tendsto_log_sq_div_mul_log_log_sq_zero_w :
    Filter.Tendsto
      (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ 2 / ((n : ℝ) * (Real.log (Real.log (n : ℝ))) ^ 2))
      Filter.atTop (nhds 0) := by
  have hdiv := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).tendsto_div_nhds_zero
  have hsq : Filter.Tendsto (fun x : ℝ ↦ (Real.log x / x ^ (1 / 4 : ℝ)) ^ 2)
      Filter.atTop (nhds 0) := by simpa using hdiv.pow 2
  have hupper : Filter.Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ 2 / (n : ℝ))
      Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hsq.comp tendsto_natCast_atTop_atTop) (Filter.Eventually.of_forall fun _ ↦ by positivity) ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    simp only [Function.comp_apply, div_pow, ← Real.rpow_natCast]
    rw [← Real.rpow_mul hn_pos.le, show (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 by norm_num]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by simpa using Real.rpow_le_rpow_of_exponent_le hn1 (show (1 / 2 : ℝ) ≤ 1 by norm_num))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Filter.Eventually.of_forall fun _ ↦ by positivity) ?_
  filter_upwards [tendsto_log_log_nat_atTop_w.eventually_ge_atTop 1,
    Filter.eventually_ge_atTop 2] with n hll hn2
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  exact div_le_div_of_nonneg_left (by positivity) hn_pos
    (le_mul_of_one_le_right hn_pos.le (by nlinarith))

end Asymptotics

/-! ### Concrete intended-domain probability sequences -/

section ProbabilitySequences

private noncomputable def clampHalfProb (f : ℕ → ℝ) (n : ℕ) : unitInterval :=
  if h : 0 ≤ f n ∧ f n ≤ 1 / 2 then ⟨f n, h.1, h.2.trans (by norm_num)⟩
  else ⟨1 / 2, by norm_num, by norm_num⟩

private lemma clampHalfProb_le_half (f : ℕ → ℝ) (n : ℕ) : (clampHalfProb f n : ℝ) ≤ 1 / 2 := by
  dsimp only [clampHalfProb]
  split_ifs with h
  · exact h.2
  · exact le_rfl

private lemma eventually_clampHalfProb_eq {f : ℕ → ℝ}
    (hf_nn : ∀ᶠ n : ℕ in Filter.atTop, 0 ≤ f n)
    (hf_zero : Filter.Tendsto f Filter.atTop (nhds 0)) :
    ∀ᶠ n : ℕ in Filter.atTop, (clampHalfProb f n : ℝ) = f n := by
  filter_upwards [hf_nn, hf_zero.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
    with n h0 hlt
  dsimp only [clampHalfProb]
  rw [dite_eq_left ⟨h0, hlt.le⟩]

/-- Constant probability sequence `p n = 1 / 2` at the standing upper boundary. -/
noncomputable def constHalfProbSeq (_n : ℕ) : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

/-- Evaluates `constHalfProbSeq` as a real number. -/
@[simp]
lemma constHalfProbSeq_coe (n : ℕ) : (constHalfProbSeq n : ℝ) = 1 / 2 := by rfl

/-- `constHalfProbSeq` satisfies the standing `p ≤ 1 / 2` condition for every `n`. -/
lemma constHalfProbSeq_le_half (n : ℕ) : (constHalfProbSeq n : ℝ) ≤ 1 / 2 := by
  rw [constHalfProbSeq_coe]

/-- Concrete `unitInterval`-valued probability sequence clamped to `[0, 1 / 2]` matching
`32 * (log n)^2 / (n * (log (log n))^2)` (the `ε = 1` case of `16 * (1 + ε)` in
Theorem `\label{alg}`, Part 1) for all sufficiently large `n`. -/
noncomputable def algThresholdProbSeq (n : ℕ) : unitInterval :=
  clampHalfProb
    (fun m ↦ 32 * (Real.log (m : ℝ)) ^ 2 / ((m : ℝ) * (Real.log (Real.log (m : ℝ))) ^ 2)) n

/-- `algThresholdProbSeq n ≤ 1 / 2` for every `n : ℕ`. -/
theorem algThresholdProbSeq_le_half (n : ℕ) : (algThresholdProbSeq n : ℝ) ≤ 1 / 2 :=
  clampHalfProb_le_half _ n

/-- Eventually `(algThresholdProbSeq n : ℝ) = 32 * (log n)^2 / (n * (log (log n))^2)`. -/
theorem eventually_eq_algThresholdProbSeq :
    ∀ᶠ n : ℕ in Filter.atTop,
      (algThresholdProbSeq n : ℝ) =
        32 * (Real.log (n : ℝ)) ^ 2 / ((n : ℝ) * (Real.log (Real.log (n : ℝ))) ^ 2) := by
  refine eventually_clampHalfProb_eq (Filter.Eventually.of_forall fun _ ↦ by positivity) ?_
  simpa [mul_div_assoc] using tendsto_log_sq_div_mul_log_log_sq_zero_w.const_mul (32 : ℝ)

/-- Concrete `unitInterval`-valued probability sequence clamped to `[0, 1 / 2]` matching
`72 * (log n)^2 / (n * (log (log n))^2)` (the `ε = 1` case of `36 * (1 + ε)` in
Theorem `\label{alg}`, Part 2) for all sufficiently large `n`. -/
noncomputable def algPartTwoProbSeq (n : ℕ) : unitInterval :=
  clampHalfProb
    (fun m ↦ 72 * (Real.log (m : ℝ)) ^ 2 / ((m : ℝ) * (Real.log (Real.log (m : ℝ))) ^ 2)) n

/-- `algPartTwoProbSeq n ≤ 1 / 2` for every `n : ℕ`. -/
theorem algPartTwoProbSeq_le_half (n : ℕ) : (algPartTwoProbSeq n : ℝ) ≤ 1 / 2 :=
  clampHalfProb_le_half _ n

/-- Eventually `(algPartTwoProbSeq n : ℝ) = 72 * (log n)^2 / (n * (log (log n))^2)`. -/
theorem eventually_eq_algPartTwoProbSeq :
    ∀ᶠ n : ℕ in Filter.atTop,
      (algPartTwoProbSeq n : ℝ) =
        72 * (Real.log (n : ℝ)) ^ 2 / ((n : ℝ) * (Real.log (Real.log (n : ℝ))) ^ 2) := by
  refine eventually_clampHalfProb_eq (Filter.Eventually.of_forall fun _ ↦ by positivity) ?_
  simpa [mul_div_assoc] using tendsto_log_sq_div_mul_log_log_sq_zero_w.const_mul (72 : ℝ)

/-- Concrete `unitInterval`-valued probability sequence clamped to `[0, 1 / 2]` matching
`4 * log n / n` (the `ε = 1` case of `2 * (1 + ε) * log n / n` in Theorem `\label{thresh}`, lying
inside the intermediate first-moment window of Lemma `\label{final}`) for all large `n`. -/
noncomputable def threshProbSeq (n : ℕ) : unitInterval :=
  clampHalfProb (fun m ↦ 4 * Real.log (m : ℝ) / (m : ℝ)) n

/-- `threshProbSeq n ≤ 1 / 2` for every `n : ℕ`. -/
theorem threshProbSeq_le_half (n : ℕ) : (threshProbSeq n : ℝ) ≤ 1 / 2 :=
  clampHalfProb_le_half _ n

/-- Eventually `(threshProbSeq n : ℝ) = 4 * log n / n`. -/
theorem eventually_eq_threshProbSeq :
    ∀ᶠ n : ℕ in Filter.atTop,
      (threshProbSeq n : ℝ) = 4 * Real.log (n : ℝ) / (n : ℝ) := by
  refine eventually_clampHalfProb_eq ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
    positivity
  · simpa [mul_div_assoc] using tendsto_log_div_nat_zero_w.const_mul (4 : ℝ)

end ProbabilitySequences

/-! ### Joint hypothesis satisfaction and concrete main-theorem instantiations -/

section ConcreteInstantiations

/-- Explicit finite-`n` witness satisfying the non-asymptotic hypotheses `p ≤ 1 / 2` and
`32 ≤ chernoffGamma * √(n * p)` of `bernoulliMatrixMeasure_real_not_injective_posSubWeightVec_le`.
-/
theorem exists_chernoff_witness_constHalfProbSeq :
    ∃ n : ℕ, 1 ≤ n ∧ (constHalfProbSeq n : ℝ) ≤ 1 / 2 ∧
      32 ≤ chernoffGamma * Real.sqrt ((n : ℝ) * (constHalfProbSeq n : ℝ)) := by
  have hlim : Filter.Tendsto
      (fun n : ℕ ↦ chernoffGamma * Real.sqrt ((n : ℝ) * (constHalfProbSeq n : ℝ)))
      Filter.atTop Filter.atTop := by
    refine Filter.Tendsto.const_mul_atTop chernoffGamma_pos (Real.tendsto_sqrt_atTop.comp ?_)
    simpa [constHalfProbSeq_coe] using
      Filter.Tendsto.atTop_mul_const (by norm_num : (0 : ℝ) < 1 / 2) tendsto_natCast_atTop_atTop
  rcases ((Filter.eventually_ge_atTop 1).and (hlim.eventually_ge_atTop 32)).exists with
    ⟨n, hn1, h32⟩
  exact ⟨n, hn1, constHalfProbSeq_le_half n, h32⟩

/-- Explicit finite-`n` witness (`n = 32`, `p = 1 / 2`) satisfying the hypotheses of
`expected_stepTwoPermCount_ge`. -/
theorem exists_stepTwo_lower_witness_constHalfProbSeq :
    ∃ n : ℕ, 1 ≤ n ∧ (constHalfProbSeq n : ℝ) ≤ 1 / 2 ∧
      16 ≤ (n : ℝ) * (constHalfProbSeq n : ℝ) ∧
      binomialLowerTailConst ^ n * (n ! : ℝ) ≤
        ∫ M, (stepTwoPermCount n (constHalfProbSeq n : ℝ) M : ℝ)
          ∂(bernoulliMatrixMeasure n (constHalfProbSeq n)) := by
  refine ⟨32, by omega, constHalfProbSeq_le_half 32, by norm_num, ?_⟩
  exact expected_stepTwoPermCount_ge (constHalfProbSeq_le_half 32) (by norm_num)

/-- `algThresholdProbSeq` satisfies the `ε = 1` lower and upper hypotheses of
Theorem `\label{alg}`, Part 1. -/
theorem eventually_bounds_algThresholdProbSeq :
    ∀ᶠ n : ℕ in Filter.atTop,
      16 * (1 + (1 : ℝ)) * (Real.log (n : ℝ)) ^ 2 /
          ((n : ℝ) * (Real.log (Real.log (n : ℝ))) ^ 2) ≤ (algThresholdProbSeq n : ℝ) ∧
        (algThresholdProbSeq n : ℝ) ≤ 1 / 2 := by
  filter_upwards [eventually_eq_algThresholdProbSeq] with n heq
  refine ⟨?_, algThresholdProbSeq_le_half n⟩
  rw [heq]
  norm_num

/-- `algPartTwoProbSeq` satisfies both the `16 * (1 + 1)` and `36 * (1 + 1)` thresholds
eventually. -/
theorem eventually_bounds_algPartTwoProbSeq :
    ∀ᶠ n : ℕ in Filter.atTop,
      16 * (1 + (1 : ℝ)) * (Real.log (n : ℝ)) ^ 2 /
          ((n : ℝ) * (Real.log (Real.log (n : ℝ))) ^ 2) ≤ (algPartTwoProbSeq n : ℝ) ∧
        36 * (1 + (1 : ℝ)) * (Real.log (n : ℝ)) ^ 2 /
            ((n : ℝ) * (Real.log (Real.log (n : ℝ))) ^ 2) ≤ (algPartTwoProbSeq n : ℝ) ∧
        (algPartTwoProbSeq n : ℝ) ≤ 1 / 2 := by
  filter_upwards [eventually_eq_algPartTwoProbSeq] with n heq
  have hbase : 0 ≤ (Real.log (n : ℝ)) ^ 2 / ((n : ℝ) * (Real.log (Real.log (n : ℝ))) ^ 2) := by
    positivity
  refine ⟨?_, ?_, algPartTwoProbSeq_le_half n⟩
  · rw [heq]
    have hmul := mul_le_mul_of_nonneg_right (show 16 * (1 + (1 : ℝ)) ≤ 72 by norm_num) hbase
    simpa [mul_div_assoc] using hmul
  · rw [heq]
    norm_num

/-- `threshProbSeq` satisfies all hypotheses of Lemma `\label{final}` and Theorem `\label{thresh}`
with `ε = 1`. -/
theorem eventually_bounds_threshProbSeq :
    ∀ᶠ n : ℕ in Filter.atTop,
      2 * (1 + (1 : ℝ)) * Real.log (n : ℝ) / (n : ℝ) ≤ (threshProbSeq n : ℝ) ∧
        (2 + (1 : ℝ)) * Real.log (n : ℝ) / (n : ℝ) ≤ (threshProbSeq n : ℝ) ∧
        (threshProbSeq n : ℝ) ≤
          17 * (Real.log (n : ℝ)) ^ 2 / ((n : ℝ) * (Real.log (Real.log (n : ℝ))) ^ 2) ∧
        (threshProbSeq n : ℝ) ≤ 1 / 2 := by
  filter_upwards [eventually_eq_threshProbSeq, Filter.eventually_ge_atTop 2,
    tendsto_log_nat_atTop_w.eventually_ge_atTop 0,
    tendsto_log_div_log_log_sq_atTop_w.eventually_ge_atTop (4 / 17 : ℝ)] with
      n heq hn2 hlog hratio
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨?_, ?_, ?_, threshProbSeq_le_half n⟩
  · rw [heq]; ring_nf; exact le_rfl
  · rw [heq]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hlog) hn_pos.le
  · rw [heq]
    have hmul : (4 : ℝ) ≤ 17 * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) ^ 2) := by
      rwa [div_le_iff₀ (by norm_num : (0 : ℝ) < 17), mul_comm] at hratio
    calc
      4 * Real.log (n : ℝ) / (n : ℝ)
        = 4 * (Real.log (n : ℝ) / (n : ℝ)) := by ring
      _ ≤ 17 * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) ^ 2) *
            (Real.log (n : ℝ) / (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hmul (div_nonneg hlog hn_pos.le)
      _ = 17 * (Real.log (n : ℝ)) ^ 2 / ((n : ℝ) * (Real.log (Real.log (n : ℝ))) ^ 2) := by ring

/-- `constHalfProbSeq` also eventually exceeds the `alg`, `alg` Part 2, and `thresh` lower
thresholds while remaining `≤ 1 / 2`. -/
theorem eventually_bounds_constHalfProbSeq :
    ∀ᶠ n : ℕ in Filter.atTop,
      36 * (1 + (1 : ℝ)) * (Real.log (n : ℝ)) ^ 2 /
          ((n : ℝ) * (Real.log (Real.log (n : ℝ))) ^ 2) ≤ (constHalfProbSeq n : ℝ) ∧
        2 * (1 + (1 : ℝ)) * Real.log (n : ℝ) / (n : ℝ) ≤ (constHalfProbSeq n : ℝ) ∧
        (constHalfProbSeq n : ℝ) ≤ 1 / 2 := by
  have h1 : Filter.Tendsto
      (fun n : ℕ ↦ 72 * (Real.log (n : ℝ)) ^ 2 / ((n : ℝ) * (Real.log (Real.log (n : ℝ))) ^ 2))
      Filter.atTop (nhds 0) := by
    simpa [mul_div_assoc] using tendsto_log_sq_div_mul_log_log_sq_zero_w.const_mul (72 : ℝ)
  have h2 : Filter.Tendsto (fun n : ℕ ↦ 4 * Real.log (n : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) := by
    simpa [mul_div_assoc] using tendsto_log_div_nat_zero_w.const_mul (4 : ℝ)
  filter_upwards [h1.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    h2.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hb1 hb2
  rw [constHalfProbSeq_coe]
  exact ⟨by linarith, by linarith, le_rfl⟩

/-- Concrete instantiation of Theorem `\label{alg}`, Part 1 on `algThresholdProbSeq`: step one
terminates with probability tending to `1`. -/
theorem tendsto_terminatesAtStepOne_algThresholdProbSeq :
    Filter.Tendsto
      (fun n : ℕ ↦ (bernoulliMatrixMeasure n (algThresholdProbSeq n)).real
        {M | TerminatesAtStepOne n (algThresholdProbSeq n : ℝ) M})
      Filter.atTop (nhds 1) :=
  tendsto_terminatesAtStepOne (ε := 1) one_pos
    (eventually_bounds_algThresholdProbSeq.mono fun _ h ↦ h.1)
    (eventually_bounds_algThresholdProbSeq.mono fun _ h ↦ h.2)

/-- Concrete instantiation of Theorem `\label{alg}`, Part 1 on `algThresholdProbSeq`:
`P(IsUniquelyReconstructible M) → 1`. -/
theorem tendsto_isUniquelyReconstructible_algThresholdProbSeq :
    Filter.Tendsto
      (fun n : ℕ ↦ (bernoulliMatrixMeasure n (algThresholdProbSeq n)).real
        {M | IsUniquelyReconstructible M})
      Filter.atTop (nhds 1) :=
  tendsto_isUniquelyReconstructible_of_algThreshold (ε := 1) one_pos
    (eventually_bounds_algThresholdProbSeq.mono fun _ h ↦ h.1)
    (eventually_bounds_algThresholdProbSeq.mono fun _ h ↦ h.2)

/-- Concrete instantiation of Theorem `\label{alg}`, Part 1 on `algPartTwoProbSeq`: even at the
higher `72 * (log n)^2 / (n * (log (log n))^2)` threshold, `P(TerminatesAtStepOne) → 1`. -/
theorem tendsto_terminatesAtStepOne_algPartTwoProbSeq :
    Filter.Tendsto
      (fun n : ℕ ↦ (bernoulliMatrixMeasure n (algPartTwoProbSeq n)).real
        {M | TerminatesAtStepOne n (algPartTwoProbSeq n : ℝ) M})
      Filter.atTop (nhds 1) :=
  tendsto_terminatesAtStepOne (ε := 1) one_pos
    (eventually_bounds_algPartTwoProbSeq.mono fun _ h ↦ h.1)
    (eventually_bounds_algPartTwoProbSeq.mono fun _ h ↦ h.2.2)

/-- Concrete instantiation of the divergence of `E[stepTwoPermCount]` on `algPartTwoProbSeq`. -/
theorem tendsto_expected_stepTwoPermCount_atTop_algPartTwoProbSeq :
    Filter.Tendsto
      (fun n : ℕ ↦
        ∫ M, (stepTwoPermCount n (algPartTwoProbSeq n : ℝ) M : ℝ)
          ∂(bernoulliMatrixMeasure n (algPartTwoProbSeq n)))
      Filter.atTop Filter.atTop :=
  tendsto_expected_stepTwoPermCount_atTop (ε := 1) one_pos
    (eventually_bounds_algPartTwoProbSeq.mono fun _ h ↦ h.2.1)
    (eventually_bounds_algPartTwoProbSeq.mono fun _ h ↦ h.2.2)

/-- Concrete instantiation refuting Theorem `\label{alg}`, Part 2 on `algPartTwoProbSeq`. -/
theorem not_tendsto_expected_stepTwoPermCount_one_algPartTwoProbSeq :
    ¬ Filter.Tendsto
        (fun n : ℕ ↦
          ∫ M, (stepTwoPermCount n (algPartTwoProbSeq n : ℝ) M : ℝ)
            ∂(bernoulliMatrixMeasure n (algPartTwoProbSeq n)))
        Filter.atTop (nhds 1) :=
  not_tendsto_expected_stepTwoPermCount_one one_pos
    (eventually_bounds_algPartTwoProbSeq.mono fun _ h ↦ h.2.1)
    (eventually_bounds_algPartTwoProbSeq.mono fun _ h ↦ h.2.2)

/-- Concrete instantiation of Lemma `\label{final}` (`firstMomentPermBound → 0`) on
`threshProbSeq`. -/
theorem tendsto_firstMomentPermBound_threshProbSeq :
    Filter.Tendsto (fun n ↦ firstMomentPermBound n (threshProbSeq n : ℝ))
      Filter.atTop (nhds 0) :=
  tendsto_firstMomentPermBound (ε := 1) one_pos (fun n ↦ (threshProbSeq n : ℝ))
    (eventually_bounds_threshProbSeq.mono fun _ h ↦ h.2.1)
    (eventually_bounds_threshProbSeq.mono fun _ h ↦ h.2.2.1)

/-- Concrete instantiation of `E[nontrivialStabilizerCount] → 0` on `threshProbSeq`. -/
theorem tendsto_expected_nontrivialStabilizerCount_threshProbSeq :
    Filter.Tendsto
      (fun n ↦ ∫ M, (nontrivialStabilizerCount M : ℝ)
        ∂(bernoulliMatrixMeasure n (threshProbSeq n)))
      Filter.atTop (nhds 0) :=
  tendsto_expected_nontrivialStabilizerCount (ε := 1) one_pos threshProbSeq
    (eventually_bounds_threshProbSeq.mono fun _ h ↦ h.2.1)
    (eventually_bounds_threshProbSeq.mono fun _ h ↦ h.2.2.1)

/-- Concrete instantiation of Lemma `\label{final}` (expectation form) on `threshProbSeq`. -/
theorem tendsto_factorial_sq_mul_integral_permBound_threshProbSeq :
    Filter.Tendsto
      (fun n : ℕ ↦
        let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
        (n ! : ℝ) ^ 2 *
          ∫ x : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
            Real.exp (-(threshProbSeq n : ℝ) * (n : ℝ) ^ 2 +
              (threshProbSeq n : ℝ) *
                ((Equiv.Perm.fixedPointCount x.1 : ℝ) * (Equiv.Perm.fixedPointCount x.2 : ℝ)) +
              4 * ((n : ℝ) ^ 2 -
                (Equiv.Perm.fixedPointCount x.1 : ℝ) * (Equiv.Perm.fixedPointCount x.2 : ℝ)) *
                (threshProbSeq n : ℝ) ^ 2)
            ∂((uniformOn ({1}ᶜ : Set (Equiv.Perm (Fin n)))).prod
              (uniformOn ({1}ᶜ : Set (Equiv.Perm (Fin n))))))
      Filter.atTop (nhds 0) :=
  tendsto_factorial_sq_mul_integral_permBound (ε := 1) one_pos (fun n ↦ (threshProbSeq n : ℝ))
    (eventually_bounds_threshProbSeq.mono fun _ h ↦ h.2.1)
    (eventually_bounds_threshProbSeq.mono fun _ h ↦ h.2.2.1)

/-- Concrete instantiation of Theorem `\label{thresh}` on `threshProbSeq`. -/
theorem tendsto_isUniquelyReconstructible_threshProbSeq :
    Filter.Tendsto
      (fun n ↦ (bernoulliMatrixMeasure n (threshProbSeq n)).real
        {M | IsUniquelyReconstructible M})
      Filter.atTop (nhds 1) :=
  tendsto_isUniquelyReconstructible_two_mul (ε := 1) one_pos threshProbSeq
    (eventually_bounds_threshProbSeq.mono fun _ h ↦ h.1)
    (eventually_bounds_threshProbSeq.mono fun _ h ↦ h.2.2.2)

end ConcreteInstantiations

/-! ### Formal errata counterexamples on genuine Bernoulli random matrices -/

section ErrataCounterexamples

/-- Counterexample witnessing the erratum in Theorem `\label{alg}`, Part 2 (`main.tex` lines
529–530): there exist `ε > 0` and a probability sequence `p : ℕ → unitInterval` satisfying both
`(p n : ℝ) ≤ 1 / 2` for all `n` and eventually
`36 * (1 + ε) * (log n)^2 / (n * (log (log n))^2) ≤ p n`, yet `E[stepTwoPermCount n (p n) M]`
diverges to `+∞` and hence does not converge to `1`. -/
theorem exists_counterexample_expected_stepTwoPermCount :
    ∃ (ε : ℝ) (p : ℕ → unitInterval),
      0 < ε ∧ (∀ n, (p n : ℝ) ≤ 1 / 2) ∧
      (∀ᶠ n : ℕ in Filter.atTop,
        36 * (1 + ε) * (Real.log (n : ℝ)) ^ 2 /
          ((n : ℝ) * (Real.log (Real.log (n : ℝ))) ^ 2) ≤ (p n : ℝ)) ∧
      Filter.Tendsto
        (fun n : ℕ ↦
          ∫ M, (stepTwoPermCount n (p n : ℝ) M : ℝ) ∂(bernoulliMatrixMeasure n (p n)))
        Filter.atTop Filter.atTop ∧
      ¬ Filter.Tendsto
          (fun n : ℕ ↦
            ∫ M, (stepTwoPermCount n (p n : ℝ) M : ℝ) ∂(bernoulliMatrixMeasure n (p n)))
          Filter.atTop (nhds 1) :=
  ⟨1, algPartTwoProbSeq, one_pos, algPartTwoProbSeq_le_half,
    eventually_bounds_algPartTwoProbSeq.mono fun _ h ↦ h.2.1,
    tendsto_expected_stepTwoPermCount_atTop_algPartTwoProbSeq,
    not_tendsto_expected_stepTwoPermCount_one_algPartTwoProbSeq⟩

private lemma binomialLowerTailConst_lt_one : binomialLowerTailConst < 1 := by
  rw [binomialLowerTailConst_def]
  have hexp : (1 : ℝ) ≤ Real.exp 6 := Real.one_le_exp (by norm_num)
  have hpi : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi) :=
    Real.le_sqrt_of_sq_le (by linarith [Real.two_le_pi])
  have hden : (4 : ℝ) ≤ 4 * Real.exp 6 * Real.sqrt (2 * Real.pi) := by nlinarith
  rw [div_lt_one (by linarith)]
  linarith

private lemma all_posSubWeightVec_eq_prob_ge {n : ℕ} {p : unitInterval}
    (hp : (p : ℝ) ≤ 1 / 2) (hnp : 16 ≤ (n : ℝ) * p) :
    binomialLowerTailConst ^ n ≤
      (bernoulliMatrixMeasure n p).real
        {M : Matrix (Fin n) (Fin n) (Fin 2) |
          ∀ r₁ r₂ : Fin n,
            posSubWeightVec n (p : ℝ) (colVec M) r₁ =
              posSubWeightVec n (p : ℝ) (colVec M) r₂} := by
  let μ := bernoulliMatrixMeasure n p
  let E : Set (Matrix (Fin n) (Fin n) (Fin 2)) :=
    {M | ∀ c : Fin n, binaryWeight (colVec M c) < ⌊(n : ℝ) * p⌋₊}
  have hsub : E ⊆ {M : Matrix (Fin n) (Fin n) (Fin 2) |
      ∀ r₁ r₂ : Fin n,
        posSubWeightVec n (p : ℝ) (colVec M) r₁ =
          posSubWeightVec n (p : ℝ) (colVec M) r₂} := fun M hM r₁ r₂ ↦ by
    funext t
    have hnot : ∀ c : Fin n, binaryWeight (colVec M c) ≠ weightWindowVal n (p : ℝ) t :=
      fun c heq ↦ by
        have hm := (mem_weightWindow_iff n (p : ℝ) (weightWindowVal n (p : ℝ) t)).mp
          (weightWindowVal_mem_weightWindow n (p : ℝ) t)
        exact absurd (heq ▸ hM c) (not_lt.mpr hm.1)
    have hbucket : colWeightBucket (colVec M) (weightWindowVal n (p : ℝ) t) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun c hc ↦
        hnot c ((mem_colWeightBucket_iff _ _ _).mp hc)
    simp [posSubWeightVec_apply, posSubWeight_def, hbucket]
  have hE_eq : μ.real E = (Bin(n, p).real {k : ℕ | k < ⌊(n : ℝ) * p⌋₊}) ^ n := by
    let s : Set ℕ := {k : ℕ | k < ⌊(n : ℝ) * p⌋₊}
    have hset : E = ⋂ c ∈ (Finset.univ : Finset (Fin n)),
        (fun M : Matrix (Fin n) (Fin n) (Fin 2) ↦ binaryWeight (colVec M c)) ⁻¹' s := by
      ext M; simp [E, s]
    rw [hset, measureReal_def,
      (iIndepFun_colWeight_bernoulliMatrixMeasure n p).measure_inter_preimage_eq_mul Finset.univ
        (fun _ _ ↦ .of_discrete), ENNReal.toReal_prod]
    trans ∏ _c : Fin n, Bin(n, p).real s
    · exact Finset.prod_congr rfl fun c _ ↦ by
        rw [← measureReal_def, ← map_measureReal_apply .of_discrete .of_discrete,
          (hasLaw_colWeight_bernoulliMatrixMeasure n p c).map_eq]
    · rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hprob : binomialLowerTailConst ^ n ≤ μ.real E := by
    rw [hE_eq]
    exact pow_le_pow_left₀ binomialLowerTailConst_pos.le (binomial_real_lt_floor_ge hp hnp) n
  exact hprob.trans (measureReal_mono hsub (measure_ne_top _ _))

/-- Direct refutation of the Section 4 independence inequality (`main.tex` line 602): whenever
`ε > 0` and eventually `16 * (1 + ε) * (log n)^2 / (n * (log (log n))^2) ≤ p n ≤ 1 / 2` (for
instance along `algPartTwoProbSeq`, `algThresholdProbSeq`, or `constHalfProbSeq`), the joint
probability that all `n` row position sub-weight vectors coincide strictly exceeds
`P(S₀ = S₁) ^ (n - 1)` for all sufficiently large `n`. -/
theorem eventually_prob_all_posSubWeightVec_eq_gt_pow {ε : ℝ} {p : ℕ → unitInterval}
    (hε : 0 < ε)
    (hp_lb : ∀ᶠ n : ℕ in Filter.atTop,
      16 * (1 + ε) * (Real.log (n : ℝ)) ^ 2 /
        ((n : ℝ) * (Real.log (Real.log (n : ℝ))) ^ 2) ≤ (p n : ℝ))
    (hp_ub : ∀ᶠ n : ℕ in Filter.atTop, (p n : ℝ) ≤ 1 / 2) :
    ∀ᶠ n : ℕ in Filter.atTop, ∃ (hn0 : 0 < n) (hn1 : 1 < n),
      (bernoulliMatrixMeasure n (p n)).real
          {M | posSubWeightVec n (p n : ℝ) (colVec M) ⟨0, hn0⟩ =
               posSubWeightVec n (p n : ℝ) (colVec M) ⟨1, hn1⟩} ^ (n - 1) <
        (bernoulliMatrixMeasure n (p n)).real
          {M | ∀ r₁ r₂ : Fin n,
            posSubWeightVec n (p n : ℝ) (colVec M) r₁ =
              posSubWeightVec n (p n : ℝ) (colVec M) r₂} := by
  have hlogdiv : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ)) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono' Filter.atTop ?_
      ((Filter.Tendsto.const_mul_atTop (by positivity : 0 < 16 * (1 + ε))
        tendsto_log_div_log_log_sq_atTop_w))
    filter_upwards [hp_lb, Filter.eventually_gt_atTop (1 : ℕ),
      tendsto_log_nat_atTop_w.eventually_ge_atTop 1] with n hlb hn1 hlog
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hmul : 16 * (1 + ε) * (Real.log (n : ℝ)) ^ 2 /
        (Real.log (Real.log (n : ℝ))) ^ 2 ≤ (n : ℝ) * (p n : ℝ) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hlb hn_pos.le)
      field_simp [hn_pos.ne']; exact le_rfl
    have hdiv : 16 * (1 + ε) * (Real.log (n : ℝ) / (Real.log (Real.log (n : ℝ))) ^ 2) ≤
        16 * (1 + ε) * (Real.log (n : ℝ)) ^ 2 / (Real.log (Real.log (n : ℝ))) ^ 2 := by
      have hsq : Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hsq (sq_nonneg _)) (by positivity)
    exact hdiv.trans hmul
  have hp1_zero : Filter.Tendsto
      (fun n : ℕ ↦ (bernoulliMatrixMeasure n (p n)).real
        {M | stepTwoPermCount n (p n : ℝ) M ≠ 1}) Filter.atTop (nhds 0) := by
    have hcompl : ∀ n : ℕ,
        (bernoulliMatrixMeasure n (p n)).real {M | stepTwoPermCount n (p n : ℝ) M ≠ 1} =
          1 - (bernoulliMatrixMeasure n (p n)).real
            {M | stepTwoPermCount n (p n : ℝ) M = 1} := fun n ↦ by
      rw [show {M : Matrix (Fin n) (Fin n) (Fin 2) | stepTwoPermCount n (p n : ℝ) M ≠ 1} =
          ({M | stepTwoPermCount n (p n : ℝ) M = 1})ᶜ by ext M; simp,
        probReal_compl_eq_one_sub .of_discrete]
    simp_rw [hcompl]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_prob_stepTwoPermCount_eq_one hε hp_lb hp_ub)
  have hlt_sq := hp1_zero.eventually
    (eventually_lt_nhds (pow_pos binomialLowerTailConst_pos 2))
  filter_upwards [hp_ub, hlogdiv.eventually_ge_atTop 16, hlt_sq,
    Filter.eventually_ge_atTop 3] with n hub h16 hsmall hn3
  have hn0 : 0 < n := by omega
  have hn1 : 1 < n := by omega
  refine ⟨hn0, hn1, ?_⟩
  have hsub :
      {M : Matrix (Fin n) (Fin n) (Fin 2) |
        posSubWeightVec n (p n : ℝ) (colVec M) ⟨0, hn0⟩ =
          posSubWeightVec n (p n : ℝ) (colVec M) ⟨1, hn1⟩} ⊆
        {M | stepTwoPermCount n (p n : ℝ) M ≠ 1} := fun M hM heq ↦ by
    have hinj := (stepTwoPermCount_eq_one_iff n (p n : ℝ) M).mp heq
    have hfin := hinj hM
    exact absurd (congrArg Fin.val hfin) (by norm_num)
  have hpair_lt : (bernoulliMatrixMeasure n (p n)).real
      {M | posSubWeightVec n (p n : ℝ) (colVec M) ⟨0, hn0⟩ =
           posSubWeightVec n (p n : ℝ) (colVec M) ⟨1, hn1⟩} <
      binomialLowerTailConst ^ 2 :=
    (measureReal_mono hsub (measure_ne_top _ _)).trans_lt hsmall
  have hpow_le : (bernoulliMatrixMeasure n (p n)).real
      {M | posSubWeightVec n (p n : ℝ) (colVec M) ⟨0, hn0⟩ =
           posSubWeightVec n (p n : ℝ) (colVec M) ⟨1, hn1⟩} ^ (n - 1) ≤
      binomialLowerTailConst ^ (2 * (n - 1)) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ measureReal_nonneg hpair_lt.le (n - 1)
  have hpow_lt : binomialLowerTailConst ^ (2 * (n - 1)) < binomialLowerTailConst ^ n :=
    pow_lt_pow_right_of_lt_one₀ binomialLowerTailConst_pos binomialLowerTailConst_lt_one
      (by omega : n < 2 * (n - 1))
  exact (hpow_le.trans_lt hpow_lt).trans_le (all_posSubWeightVec_eq_prob_ge hub h16)

/-- Equivalent row-signature formulation of `eventually_prob_all_posSubWeightVec_eq_gt_pow`: on the
shredded rows `(rowVec M)` of a random matrix, `P(∀ r₁ r₂, T_{r₁} = T_{r₂})` strictly exceeds
`P(T₀ = T₁) ^ (n - 1)` for all sufficiently large `n`, directly refuting `main.tex` line 602. -/
theorem eventually_prob_all_rowSignature_eq_gt_pow {ε : ℝ} {p : ℕ → unitInterval}
    (hε : 0 < ε)
    (hp_lb : ∀ᶠ n : ℕ in Filter.atTop,
      16 * (1 + ε) * (Real.log (n : ℝ)) ^ 2 /
        ((n : ℝ) * (Real.log (Real.log (n : ℝ))) ^ 2) ≤ (p n : ℝ))
    (hp_ub : ∀ᶠ n : ℕ in Filter.atTop, (p n : ℝ) ≤ 1 / 2) :
    ∀ᶠ n : ℕ in Filter.atTop, ∃ (hn0 : 0 < n) (hn1 : 1 < n),
      (bernoulliMatrixMeasure n (p n)).real
          {M | rowSignature n (p n : ℝ) (rowVec M) ⟨0, hn0⟩ =
               rowSignature n (p n : ℝ) (rowVec M) ⟨1, hn1⟩} ^ (n - 1) <
        (bernoulliMatrixMeasure n (p n)).real
          {M | ∀ r₁ r₂ : Fin n,
            rowSignature n (p n : ℝ) (rowVec M) r₁ =
              rowSignature n (p n : ℝ) (rowVec M) r₂} := by
  filter_upwards [eventually_prob_all_posSubWeightVec_eq_gt_pow hε hp_lb hp_ub] with n h
  rcases h with ⟨hn0, hn1, hlt⟩
  have hsig : ∀ (M : Matrix (Fin n) (Fin n) (Fin 2)) (j : Fin n),
      rowSignature n (p n : ℝ) (rowVec M) j = posSubWeightVec n (p n : ℝ) (colVec M) j :=
    fun M j ↦ rowSignature_eq_posSubWeightVec (p n : ℝ)
      ((isValidReconstruction_iff _ _ 1 1).mpr fun i c ↦ by simp [rowVec_apply, colVec_apply]) j
  refine ⟨hn0, hn1, ?_⟩
  simpa only [hsig] using hlt

/-- Counterexample to the typographical slip in `main.tex` line 662 along `threshProbSeq`:
for all sufficiently large `n`, `P(IsUniquelyReconstructible M)` strictly exceeds
`E[nontrivialStabilizerCount M] + P(∃ σ τ, (σ, τ) ≠ (1, 1) ∧ (σ = 1 ∨ τ = 1) ∧ M_{σ,τ} = M)`. -/
theorem eventually_thresh_line662_lhs_gt_rhs :
    ∀ᶠ n : ℕ in Filter.atTop,
      (∫ M, (nontrivialStabilizerCount M : ℝ)
          ∂(bernoulliMatrixMeasure n (threshProbSeq n))) +
        (bernoulliMatrixMeasure n (threshProbSeq n)).real
          {M : Matrix (Fin n) (Fin n) (Fin 2) |
            ∃ σ τ : Equiv.Perm (Fin n),
              (σ, τ) ≠ (1, 1) ∧ (σ = 1 ∨ τ = 1) ∧ permuteRowsCols M σ τ = M} <
      (bernoulliMatrixMeasure n (threshProbSeq n)).real
        {M : Matrix (Fin n) (Fin n) (Fin 2) | IsUniquelyReconstructible M} := by
  have hdup_low : ∀ᶠ n : ℕ in Filter.atTop,
      (1 + (1 : ℝ)) * Real.log (n : ℝ) / (n : ℝ) ≤ (threshProbSeq n : ℝ) := by
    filter_upwards [eventually_bounds_threshProbSeq, Filter.eventually_ge_atTop 2] with
      n hb hn2
    have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hlog)
      (Nat.cast_nonneg n)).trans hb.2.1
  have hdup_zero : Filter.Tendsto
      (fun n : ℕ ↦ (bernoulliMatrixMeasure n (threshProbSeq n)).real
        {M : Matrix (Fin n) (Fin n) (Fin 2) |
          ∃ σ τ : Equiv.Perm (Fin n),
            (σ, τ) ≠ (1, 1) ∧ (σ = 1 ∨ τ = 1) ∧ permuteRowsCols M σ τ = M})
      Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
      (tendsto_measureReal_duplicate_rows_or_cols (ε := 1) one_pos threshProbSeq hdup_low
        (Filter.Eventually.of_forall threshProbSeq_le_half))
    refine measureReal_mono (fun M hM ↦ ?_) (measure_ne_top _ _)
    rcases hM with ⟨σ, τ, hne, h1 | h1, hstab⟩
    · refine Or.inr fun hinj ↦ ?_
      have ⟨j, hj⟩ : ∃ j : Fin n, τ j ≠ j := by
        by_contra hall
        push Not at hall
        exact hne (Prod.ext h1 (Equiv.Perm.ext hall))
      exact hj (hinj (funext fun i ↦ by
        simpa [h1, permuteRowsCols_apply, colVec_apply] using congrFun (congrFun hstab i) j))
    · refine Or.inl fun hinj ↦ ?_
      have ⟨i, hi⟩ : ∃ i : Fin n, σ i ≠ i := by
        by_contra hall
        push Not at hall
        exact hne (Prod.ext (Equiv.Perm.ext hall) h1)
      exact hi (hinj (funext fun j ↦ by
        simpa [h1, permuteRowsCols_apply, rowVec_apply] using congrFun (congrFun hstab i) j))
  have hrhs_zero : Filter.Tendsto
      (fun n : ℕ ↦
        (∫ M, (nontrivialStabilizerCount M : ℝ)
            ∂(bernoulliMatrixMeasure n (threshProbSeq n))) +
          (bernoulliMatrixMeasure n (threshProbSeq n)).real
            {M : Matrix (Fin n) (Fin n) (Fin 2) |
              ∃ σ τ : Equiv.Perm (Fin n),
                (σ, τ) ≠ (1, 1) ∧ (σ = 1 ∨ τ = 1) ∧ permuteRowsCols M σ τ = M})
      Filter.atTop (nhds 0) := by
    simpa using tendsto_expected_nontrivialStabilizerCount_threshProbSeq.add hdup_zero
  filter_upwards [hrhs_zero.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    tendsto_isUniquelyReconstructible_threshProbSeq.eventually
      (eventually_gt_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with n hrhs hlhs
  linarith

/-- Existential counterexample witnessing the typographical slip in `main.tex` line 662. -/
theorem exists_counterexample_thresh_line662 :
    ∃ (n : ℕ) (p : unitInterval), 2 ≤ n ∧ (p : ℝ) ≤ 1 / 2 ∧
      2 * (1 + (1 : ℝ)) * Real.log (n : ℝ) / (n : ℝ) ≤ (p : ℝ) ∧
      (∫ M, (nontrivialStabilizerCount M : ℝ) ∂(bernoulliMatrixMeasure n p)) +
        (bernoulliMatrixMeasure n p).real
          {M : Matrix (Fin n) (Fin n) (Fin 2) |
            ∃ σ τ : Equiv.Perm (Fin n),
              (σ, τ) ≠ (1, 1) ∧ (σ = 1 ∨ τ = 1) ∧ permuteRowsCols M σ τ = M} <
      (bernoulliMatrixMeasure n p).real
        {M : Matrix (Fin n) (Fin n) (Fin 2) | IsUniquelyReconstructible M} := by
  have h := (Filter.eventually_ge_atTop 2).and
    ((eventually_bounds_threshProbSeq.mono fun _ hb ↦ hb.1).and
      eventually_thresh_line662_lhs_gt_rhs)
  rcases h.exists with ⟨n, hn2, hlow, hgt⟩
  exact ⟨n, threshProbSeq n, hn2, threshProbSeq_le_half n, hlow, hgt⟩

end ErrataCounterexamples

end Papers.arxiv_2310_16715
