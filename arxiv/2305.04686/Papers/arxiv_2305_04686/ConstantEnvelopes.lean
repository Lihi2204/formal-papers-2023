module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasmin Fiedler, Michael Gnewuch, Christian
   Weiß, "New Bounds for the Extreme and the Star Discrepancy of Double-Infinite Matrices",
   arXiv:2305.04686v1, https://arxiv.org/abs/2305.04686v1, DOI:
   https://doi.org/10.1007/978-3-031-59762-6_11. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_04686.Constants
public import Papers.arxiv_2305_04686.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Non-Monotonicity Counterexamples, Monotone Envelopes, and Explicit Zeta Bound

This module completes the numerical analysis of the discrepancy constants defined in
`Papers.arxiv_2305_04686.Defs`, building on the elementary estimates and uniform upper bounds in
`Papers.arxiv_2305_04686.Constants`:

1. **Non-monotonicity at `s = 101 → 102` and monotone envelopes**: proofs of
   `constAStar 101 < constAStar 102` and `constAExt 101 < constAExt 102`, together with the
   antitone upper envelopes `constAStarEnvelope` and `constAExtEnvelope`.
2. **Explicit zeta bound**: proof of `realZeta (173 / 100) < 2`, yielding
   `zetaInvTwo < 173 / 100`.

All results in this module are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2305_04686

open NumberTheory.BracketingCover

/-! ### 1. Non-Monotonicity at `s = 101 → 102` and Monotone Envelopes -/

private lemma sqrt_two_le_rat : Real.sqrt 2 ≤ 141422 / 100000 := by
  rw [Real.sqrt_le_iff]; constructor <;> norm_num

private lemma inv_sqrt_two_lt_one : 1 / Real.sqrt 2 < 1 := by
  rw [div_lt_one (Real.sqrt_pos.2 (by norm_num)), Real.lt_sqrt (by norm_num)]; norm_num

private lemma gpwConstant_102 : gpwConstant 102 = 11 / 10 := by
  rw [gpwConstant_eq_zpow_of_ge (by omega : 101 ≤ 102)]
  norm_num

private lemma tsum_sqrt_bSeq_mul_linear_tail12 :
    ∑' n : ℕ, Real.sqrt (bSeq ((n + 12 : ℕ) : ℤ)) * (((n + 14 : ℕ) : ℝ) * Real.log 2 /
      (2 * 101 * 102)) ≤ 1 / 10000 := by
  set C : ℝ := Real.log 2 / (2 * 101 * 102)
  have hC_pos : 0 < C := by positivity [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  have hsumm1 : Summable (fun n : ℕ ↦ (1 / Real.sqrt 2) ^ n) :=
    summable_geometric_of_lt_one (by positivity) inv_sqrt_two_lt_one
  have hsumm2 := summable_coe_mul_inv_sqrt_two_pow
  set c : ℝ := C * (2 * Real.sqrt 2 / (2 : ℝ) ^ 6)
  have hsumm_ub : Summable (fun n : ℕ ↦
      c * (14 * (1 / Real.sqrt 2) ^ n + (n : ℝ) * (1 / Real.sqrt 2) ^ n)) :=
    ((hsumm1.mul_left 14).add hsumm2).mul_left c
  have hterm : ∀ n : ℕ,
      Real.sqrt (bSeq ((n + 12 : ℕ) : ℤ)) * (((n + 14 : ℕ) : ℝ) * Real.log 2 / (2 * 101 * 102)) ≤
        c * (14 * (1 / Real.sqrt 2) ^ n + (n : ℝ) * (1 / Real.sqrt 2) ^ n) := fun n ↦ by
    have hmul : (((n + 14 : ℕ) : ℝ) * Real.log 2 / (2 * 101 * 102)) = C * ((14 : ℝ) + (n : ℝ)) := by
      simp only [C]; push_cast; ring
    rw [hmul]
    calc Real.sqrt (bSeq ((n + 12 : ℕ) : ℤ)) * (C * (14 + (n : ℝ)))
        ≤ ((2 * Real.sqrt 2 / (2 : ℝ) ^ 6) * (1 / Real.sqrt 2) ^ n) * (C * (14 + (n : ℝ))) := by
          gcongr; simpa using sqrt_bSeq_add_two_mul_le 6 n
      _ = c * (14 * (1 / Real.sqrt 2) ^ n + (n : ℝ) * (1 / Real.sqrt 2) ^ n) := by
          simp only [c]; ring
  have hsumm_lhs : Summable (fun n : ℕ ↦
      Real.sqrt (bSeq ((n + 12 : ℕ) : ℤ)) * (((n + 14 : ℕ) : ℝ) * Real.log 2 / (2 * 101 * 102))) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)])
      hterm hsumm_ub
  calc ∑' n : ℕ, Real.sqrt (bSeq ((n + 12 : ℕ) : ℤ)) *
          (((n + 14 : ℕ) : ℝ) * Real.log 2 / (2 * 101 * 102))
      ≤ ∑' n : ℕ, c * (14 * (1 / Real.sqrt 2) ^ n + (n : ℝ) * (1 / Real.sqrt 2) ^ n) :=
        hsumm_lhs.tsum_le_tsum hterm hsumm_ub
    _ = C * ((14 * (4 + 4 * Real.sqrt 2) + (12 + 8 * Real.sqrt 2)) / 64) := by
        rw [tsum_mul_left, Summable.tsum_add (hsumm1.mul_left 14) hsumm2, tsum_mul_left,
          tsum_inv_sqrt_two_pow, tsum_coe_mul_inv_sqrt_two_pow]
        have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        simp only [c]; ring_nf; rw [hsq]; ring
    _ ≤ 1 / 10000 := by
        have hC_le : C ≤ (7 / 10) / (2 * 101 * 102) := by
          simp only [C]; gcongr; linarith [log_two_le_rat]
        have hval_le : (14 * (4 + 4 * Real.sqrt 2) + (12 + 8 * Real.sqrt 2)) / 64 ≤ 160 / 64 := by
          linarith [sqrt_two_le_rat]
        have hval_nn : 0 ≤ (14 * (4 + 4 * Real.sqrt 2) + (12 + 8 * Real.sqrt 2)) / 64 := by
          positivity
        nlinarith

private lemma sumFromNegOne_sqrt_lt_of_head_and_tail {f g : ℤ → ℝ}
    (hf0 : f (-1) = f 0) (hg0 : g (-1) = g 0)
    (hsf : Summable (fun k : ℕ ↦ Real.sqrt (f (k : ℤ))))
    (hsg : Summable (fun k : ℕ ↦ Real.sqrt (g (k : ℤ))))
    (hhead : ∀ k : ℕ, k < 12 → f (k : ℤ) ≤ g (k : ℤ))
    (htail : ∀ n : ℕ, Real.sqrt (f ((n + 12 : ℕ) : ℤ)) - Real.sqrt (g ((n + 12 : ℕ) : ℤ)) ≤
      Real.sqrt (bSeq ((n + 12 : ℕ) : ℤ)) *
        (((n + 14 : ℕ) : ℝ) * Real.log 2 / (2 * 101 * 102)))
    (hgain : (1 / 10000 : ℝ) < 2 * (Real.sqrt (g 0) - Real.sqrt (f 0))) :
    sumFromNegOne (fun k ↦ Real.sqrt (f k)) < sumFromNegOne (fun k ↦ Real.sqrt (g k)) := by
  rw [sumFromNegOne_def, sumFromNegOne_def, hf0, hg0,
    ← hsf.sum_add_tsum_nat_add 12, ← hsg.sum_add_tsum_nat_add 12]
  have hfin : ∑ k ∈ Finset.range 12, Real.sqrt (f (k : ℤ)) -
      ∑ k ∈ Finset.range 12, Real.sqrt (g (k : ℤ)) ≤ Real.sqrt (f 0) - Real.sqrt (g 0) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_range_succ', Nat.cast_zero]
    have hrest : ∑ k ∈ Finset.range 11,
        (Real.sqrt (f ((k + 1 : ℕ) : ℤ)) - Real.sqrt (g ((k + 1 : ℕ) : ℤ))) ≤ 0 :=
      Finset.sum_nonpos fun k hk ↦
        sub_nonpos.2 (Real.sqrt_le_sqrt (hhead (k + 1) (by have := Finset.mem_range.1 hk; omega)))
    linarith
  have hsf12 : Summable (fun n : ℕ ↦ Real.sqrt (f ((n + 12 : ℕ) : ℤ))) :=
    (summable_nat_add_iff 12).2 hsf
  have hsg12 : Summable (fun n : ℕ ↦ Real.sqrt (g ((n + 12 : ℕ) : ℤ))) :=
    (summable_nat_add_iff 12).2 hsg
  have hsumm_ub : Summable (fun n : ℕ ↦
      Real.sqrt (bSeq ((n + 12 : ℕ) : ℤ)) *
        (((n + 14 : ℕ) : ℝ) * Real.log 2 / (2 * 101 * 102))) := by
    have h1 := (summable_geometric_of_lt_one (by positivity) inv_sqrt_two_lt_one).mul_left (14 : ℝ)
    have hcomb := (h1.add summable_coe_mul_inv_sqrt_two_pow).mul_left
      (Real.log 2 / (2 * 101 * 102) * (2 * Real.sqrt 2 / (2 : ℝ) ^ 6))
    refine Summable.of_nonneg_of_le
      (fun _ ↦ by positivity [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]) (fun n ↦ ?_) hcomb
    have hlin : (((n + 14 : ℕ) : ℝ) * Real.log 2 / (2 * 101 * 102)) =
        Real.log 2 / (2 * 101 * 102) * (14 + (n : ℝ)) := by push_cast; ring
    rw [hlin]
    have hC_nn : 0 ≤ Real.log 2 / (2 * 101 * 102) := by
      positivity [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
    calc Real.sqrt (bSeq ((n + 12 : ℕ) : ℤ)) * (Real.log 2 / (2 * 101 * 102) * (14 + (n : ℝ)))
        ≤ ((2 * Real.sqrt 2 / (2 : ℝ) ^ 6) * (1 / Real.sqrt 2) ^ n) *
            (Real.log 2 / (2 * 101 * 102) * (14 + (n : ℝ))) := by
          gcongr; simpa using sqrt_bSeq_add_two_mul_le 6 n
      _ = Real.log 2 / (2 * 101 * 102) * (2 * Real.sqrt 2 / (2 : ℝ) ^ 6) *
            (14 * (1 / Real.sqrt 2) ^ n + (n : ℝ) * (1 / Real.sqrt 2) ^ n) := by ring
  have htail_diff : ∑' n : ℕ, Real.sqrt (f ((n + 12 : ℕ) : ℤ)) -
      ∑' n : ℕ, Real.sqrt (g ((n + 12 : ℕ) : ℤ)) ≤ 1 / 10000 := by
    rw [← Summable.tsum_sub hsf12 hsg12]
    exact ((hsf12.sub hsg12).tsum_le_tsum htail hsumm_ub).trans tsum_sqrt_bSeq_mul_linear_tail12
  linarith

private lemma sqrt_sub_sqrt_le_bSeq_linear {x y : ℝ} {n : ℕ}
    (hy_pos : 0 < y) (hy_ge : bSeq ((n + 12 : ℕ) : ℤ) ≤ y)
    (hdiff : x - y ≤ bSeq ((n + 12 : ℕ) : ℤ) * (((n + 14 : ℕ) : ℝ) * Real.log 2 / (101 * 102))) :
    Real.sqrt x - Real.sqrt y ≤
      Real.sqrt (bSeq ((n + 12 : ℕ) : ℤ)) *
        (((n + 14 : ℕ) : ℝ) * Real.log 2 / (2 * 101 * 102)) := by
  have hb_pos := bSeq_pos ((n + 12 : ℕ) : ℤ)
  have hlog_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  by_cases hle : x ≤ y
  · have h1 : Real.sqrt x - Real.sqrt y ≤ 0 := sub_nonpos.2 (Real.sqrt_le_sqrt hle)
    have h2 : 0 ≤ Real.sqrt (bSeq ((n + 12 : ℕ) : ℤ)) *
        (((n + 14 : ℕ) : ℝ) * Real.log 2 / (2 * 101 * 102)) := by positivity
    linarith
  · push Not at hle
    have hsq : (Real.sqrt x - Real.sqrt y) * (Real.sqrt x + Real.sqrt y) = x - y := by
      have h1 := Real.sq_sqrt (by linarith : 0 ≤ x)
      have h2 := Real.sq_sqrt hy_pos.le
      nlinarith
    have hsum_ge : 2 * Real.sqrt (bSeq ((n + 12 : ℕ) : ℤ)) ≤ Real.sqrt x + Real.sqrt y := by
      have h1 := Real.sqrt_le_sqrt hy_ge
      have h2 := Real.sqrt_le_sqrt hle.le
      linarith
    have hdiff_nn : 0 ≤ Real.sqrt x - Real.sqrt y := sub_nonneg.2 (Real.sqrt_le_sqrt hle.le)
    have hsq_b := Real.sq_sqrt hb_pos.le
    have hsb_pos : 0 < Real.sqrt (bSeq ((n + 12 : ℕ) : ℤ)) := Real.sqrt_pos.2 hb_pos
    nlinarith [show bSeq ((n + 12 : ℕ) : ℤ) * (((n + 14 : ℕ) : ℝ) * Real.log 2 / (101 * 102)) =
      2 * Real.sqrt (bSeq ((n + 12 : ℕ) : ℤ)) *
        (Real.sqrt (bSeq ((n + 12 : ℕ) : ℤ)) *
          (((n + 14 : ℕ) : ℝ) * Real.log 2 / (2 * 101 * 102))) by nlinarith]

private lemma gain_from_diff_and_ub {x y B : ℝ} (hx : 0 ≤ x) (hy_pos : 0 < y) (hB : 0 < B)
    (hy_ub : y ≤ B ^ 2) (hdiff : (1 / 10000 : ℝ) * B < y - x) :
    (1 / 10000 : ℝ) < 2 * (Real.sqrt y - Real.sqrt x) := by
  have hy_sq : Real.sqrt y ≤ B := (Real.sqrt_le_iff).2 ⟨hB.le, hy_ub⟩
  have hxy : x < y := by nlinarith
  have hx_sq : Real.sqrt x ≤ B := (Real.sqrt_le_sqrt hxy.le).trans hy_sq
  have hfac : (Real.sqrt y - Real.sqrt x) * (Real.sqrt y + Real.sqrt x) = y - x := by
    have h1 := Real.sq_sqrt hy_pos.le
    have h2 := Real.sq_sqrt hx
    nlinarith
  have hpos : 0 < Real.sqrt y + Real.sqrt x := by positivity [Real.sqrt_pos.2 hy_pos]
  nlinarith

/-- Non-monotonicity counterexample: `constAStar 101 < constAStar 102`. -/
theorem constAStar_101_lt_102 : constAStar 101 < constAStar 102 := by
  rw [constAStar_def, constAStar_def]
  have hsum_lt : sumFromNegOne (fun k ↦ Real.sqrt (aStar k 101)) <
      sumFromNegOne (fun k ↦ Real.sqrt (aStar k 102)) := by
    refine sumFromNegOne_sqrt_lt_of_head_and_tail (aStar_neg_one 101) (aStar_neg_one 102)
      (summable_sqrt_aStar 101) (summable_sqrt_aStar 102) ?_ ?_ ?_
    · intro k hk
      rw [aStar_def, aStar_def, gpwConstant_eq_one_of_le (by omega : 101 ≤ 101), gpwConstant_102,
        one_mul]
      simp only [Int.toNat_natCast]
      apply mul_le_mul_of_nonneg_left _ (bSeq_nonneg _)
      rw [show (11 / 10 : ℝ) * (2 : ℝ) ^ (k + 2) * Real.sqrt (2 / Real.pi) =
          (11 / 10 : ℝ) * ((2 : ℝ) ^ (k + 2) * Real.sqrt (2 / Real.pi)) by ring,
        Real.log_mul (by norm_num) (mul_pos (by positivity) (Real.sqrt_pos.2 (by positivity))).ne']
      have hL : Real.log ((2 : ℝ) ^ (k + 2) * Real.sqrt (2 / Real.pi)) ≤ 13 * Real.log 2 := by
        have hsqrt_le : Real.sqrt (2 / Real.pi) ≤ 1 := by
          rw [Real.sqrt_le_one, div_le_one Real.pi_pos]; linarith [Real.pi_gt_d4]
        have hpow : (2 : ℝ) ^ (k + 2) ≤ (2 : ℝ) ^ 13 := pow_le_pow_right₀ (by norm_num) (by omega)
        simpa [Real.log_pow] using Real.log_le_log
          (mul_pos (by positivity) (Real.sqrt_pos.2 (by positivity)))
          (by nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (k + 2)] :
            (2 : ℝ) ^ (k + 2) * Real.sqrt (2 / Real.pi) ≤ (2 : ℝ) ^ 13)
      push_cast
      linarith [log_eleven_div_ten_ge, log_two_le_rat]
    · intro n
      refine sqrt_sub_sqrt_le_bSeq_linear (aStar_pos ((n + 12 : ℕ) : ℤ) (by omega)) ?_ ?_
      · rw [aStar_def]
        have h1 : 0 ≤ Real.log (gpwConstant 102 * (2 : ℝ) ^ (((n + 12 : ℕ) : ℤ).toNat + 2) *
            Real.sqrt (2 / Real.pi)) / (102 : ℝ) := by
          apply div_nonneg _ (by positivity)
          have hL := log_two_pow_mul_sqrt_pos ((n + 12 : ℕ) : ℤ).toNat
          have hmul : (2 : ℝ) ^ (((n + 12 : ℕ) : ℤ).toNat + 2) * Real.sqrt (2 / Real.pi) ≤
              gpwConstant 102 * (2 : ℝ) ^ (((n + 12 : ℕ) : ℤ).toNat + 2) *
                Real.sqrt (2 / Real.pi) := by
            have := one_le_gpwConstant 102
            have : 0 ≤ (2 : ℝ) ^ (((n + 12 : ℕ) : ℤ).toNat + 2) * Real.sqrt (2 / Real.pi) := by
              positivity
            nlinarith
          have hlog_le := Real.log_le_log
            (mul_pos (by positivity) (Real.sqrt_pos.2 (by positivity))) hmul
          linarith
        have h2 : 1 ≤ Real.log (2 * Real.exp 1 *
            ((2 : ℝ) ^ (((n + 12 : ℕ) : ℤ).toNat + 1) + 1)) := by
          have hexp : Real.exp 1 ≤ 2 * Real.exp 1 *
              ((2 : ℝ) ^ (((n + 12 : ℕ) : ℤ).toNat + 1) + 1) := by
            have : (1 : ℝ) ≤ (2 : ℝ) ^ (((n + 12 : ℕ) : ℤ).toNat + 1) := one_le_pow₀ (by norm_num)
            nlinarith [Real.exp_pos 1]
          simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hexp
        nlinarith [bSeq_nonneg ((n + 12 : ℕ) : ℤ)]
      · rw [aStar_def, aStar_def, gpwConstant_eq_one_of_le (by omega : 101 ≤ 101), gpwConstant_102,
          one_mul, ← mul_sub]
        simp only [Int.toNat_natCast]
        apply mul_le_mul_of_nonneg_left _ (bSeq_nonneg _)
        rw [show (11 / 10 : ℝ) * (2 : ℝ) ^ (n + 12 + 2) * Real.sqrt (2 / Real.pi) =
            (11 / 10 : ℝ) * ((2 : ℝ) ^ (n + 12 + 2) * Real.sqrt (2 / Real.pi)) by ring,
          Real.log_mul (by norm_num)
            (mul_pos (by positivity) (Real.sqrt_pos.2 (by positivity))).ne']
        have hL : Real.log ((2 : ℝ) ^ (n + 12 + 2) * Real.sqrt (2 / Real.pi)) ≤
            ((n + 14 : ℕ) : ℝ) * Real.log 2 := by
          have hsqrt_le : Real.sqrt (2 / Real.pi) ≤ 1 := by
            rw [Real.sqrt_le_one, div_le_one Real.pi_pos]; linarith [Real.pi_gt_d4]
          have harg : (2 : ℝ) ^ (n + 12 + 2) * Real.sqrt (2 / Real.pi) ≤ (2 : ℝ) ^ (n + 14) := by
            rw [show n + 12 + 2 = n + 14 by omega]
            nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (n + 14)]
          simpa [Real.log_pow] using Real.log_le_log
            (mul_pos (by positivity) (Real.sqrt_pos.2 (by positivity))) harg
        have hlog11_nn : 0 ≤ Real.log (11 / 10 : ℝ) := Real.log_nonneg (by norm_num)
        push_cast at hL ⊢
        linarith
    · refine gain_from_diff_and_ub (aStar_nonneg 0 101) (aStar_pos 0 (by omega)) (B := 4)
        (by norm_num) ?_ ?_
      · rw [aStar_def, bSeq_zero, gpwConstant_102]
        simp only [Int.toNat_zero, zero_add]
        have he := Real.exp_one_gt_d9
        have h1 : Real.log ((11 / 10 : ℝ) * (2 : ℝ) ^ 2 * Real.sqrt (2 / Real.pi)) ≤ 2 := by
          have hsqrt_le : Real.sqrt (2 / Real.pi) ≤ 1 := by
            rw [Real.sqrt_le_one, div_le_one Real.pi_pos]; linarith [Real.pi_gt_d4]
          have hle : (11 / 10 : ℝ) * (2 : ℝ) ^ 2 * Real.sqrt (2 / Real.pi) ≤ Real.exp 2 := by
            have h2 : Real.exp 2 = (Real.exp 1) ^ 2 := by
              rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
            nlinarith
          simpa [Real.log_exp] using Real.log_le_log
            (mul_pos (by norm_num) (Real.sqrt_pos.2 (by positivity))) hle
        have h2 : Real.log (2 * Real.exp 1 * ((2 : ℝ) ^ 1 + 1)) ≤ 3 := by
          have hle : 2 * Real.exp 1 * ((2 : ℝ) ^ 1 + 1) ≤ Real.exp 3 := by
            have h3 : Real.exp 3 = (Real.exp 1) ^ 3 := by
              rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
            have he2 : (7 : ℝ) ≤ (Real.exp 1) ^ 2 := by nlinarith
            nlinarith
          simpa [Real.log_exp] using Real.log_le_log (by positivity) hle
        push_cast
        exact (mul_le_mul_of_nonneg_left
          (add_le_add (div_le_div_of_nonneg_right h1 (by norm_num)) h2)
          (by norm_num)).trans (by norm_num)
      · rw [aStar_def, aStar_def, bSeq_zero, gpwConstant_eq_one_of_le (by omega : 101 ≤ 101),
          gpwConstant_102, one_mul]
        simp only [Int.toNat_zero, zero_add]
        rw [show (11 / 10 : ℝ) * (2 : ℝ) ^ 2 * Real.sqrt (2 / Real.pi) =
            (11 / 10 : ℝ) * ((2 : ℝ) ^ 2 * Real.sqrt (2 / Real.pi)) by ring,
          Real.log_mul (by norm_num) (mul_pos (by norm_num) (Real.sqrt_pos.2 (by positivity))).ne']
        have hL : Real.log ((2 : ℝ) ^ 2 * Real.sqrt (2 / Real.pi)) ≤ 2 * Real.log 2 := by
          have hsqrt_le : Real.sqrt (2 / Real.pi) ≤ 1 := by
            rw [Real.sqrt_le_one, div_le_one Real.pi_pos]; linarith [Real.pi_gt_d4]
          simpa [Real.log_pow] using Real.log_le_log
            (mul_pos (by norm_num) (Real.sqrt_pos.2 (by positivity)))
            (by nlinarith : (2 : ℝ) ^ 2 * Real.sqrt (2 / Real.pi) ≤ (2 : ℝ) ^ 2)
        push_cast
        linarith [log_eleven_div_ten_ge, log_two_le_rat]
  have hnn := sumFromNegOne_nonneg fun k ↦ Real.sqrt_nonneg (aStar k 101)
  nlinarith

/-- Non-monotonicity counterexample: `constAExt 101 < constAExt 102`. -/
theorem constAExt_101_lt_102 : constAExt 101 < constAExt 102 := by
  rw [constAExt_def, constAExt_def]
  have hsum_lt : sumFromNegOne (fun k ↦ Real.sqrt (aExt k 101)) <
      sumFromNegOne (fun k ↦ Real.sqrt (aExt k 102)) := by
    refine sumFromNegOne_sqrt_lt_of_head_and_tail (aExt_neg_one 101) (aExt_neg_one 102)
      (summable_sqrt_aExt 101) (summable_sqrt_aExt 102) ?_ ?_ ?_
    · intro k hk
      rw [aExt_def, aExt_def, gpwConstant_eq_one_of_le (by omega : 101 ≤ 101), gpwConstant_102,
        one_pow]
      simp only [Int.toNat_natCast]
      apply mul_le_mul_of_nonneg_left _ (bSeq_nonneg _)
      have hsplit : Real.log ((11 / 10 : ℝ) ^ 2 / Real.pi * (2 : ℝ) ^ (k + 2)) =
          2 * Real.log (11 / 10 : ℝ) + Real.log (1 / Real.pi * (2 : ℝ) ^ (k + 2)) := by
        rw [show (11 / 10 : ℝ) ^ 2 / Real.pi * (2 : ℝ) ^ (k + 2) =
            (11 / 10 : ℝ) ^ 2 * (1 / Real.pi * (2 : ℝ) ^ (k + 2)) by ring,
          Real.log_mul (by norm_num) (by positivity), Real.log_pow]
        push_cast; ring
      rw [hsplit]
      have hL : Real.log (1 / Real.pi * (2 : ℝ) ^ (k + 2)) ≤ 13 * Real.log 2 := by
        have hpi : 1 / Real.pi ≤ 1 := by rw [div_le_one Real.pi_pos]; linarith [Real.pi_gt_d4]
        have hpow : (2 : ℝ) ^ (k + 2) ≤ (2 : ℝ) ^ 13 := pow_le_pow_right₀ (by norm_num) (by omega)
        simpa [Real.log_pow] using Real.log_le_log (by positivity)
          (by nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (k + 2)] :
            1 / Real.pi * (2 : ℝ) ^ (k + 2) ≤ (2 : ℝ) ^ 13)
      push_cast
      linarith [log_eleven_div_ten_ge, log_two_le_rat]
    · intro n
      refine sqrt_sub_sqrt_le_bSeq_linear (aExt_pos ((n + 12 : ℕ) : ℤ) (by omega)) ?_ ?_
      · rw [aExt_def]
        have h1 : 0 ≤ Real.log (gpwConstant 102 ^ 2 / Real.pi *
            (2 : ℝ) ^ (((n + 12 : ℕ) : ℤ).toNat + 2)) / (102 : ℝ) := by
          apply div_nonneg _ (by positivity)
          have hL := log_two_pow_div_pi_ge ((n + 12 : ℕ) : ℤ).toNat
          have hmul : (2 : ℝ) ^ (((n + 12 : ℕ) : ℤ).toNat + 2) / Real.pi ≤
              gpwConstant 102 ^ 2 / Real.pi * (2 : ℝ) ^ (((n + 12 : ℕ) : ℤ).toNat + 2) := by
            have hC : (1 : ℝ) ≤ gpwConstant 102 ^ 2 := by nlinarith [one_le_gpwConstant 102]
            have : 0 ≤ (2 : ℝ) ^ (((n + 12 : ℕ) : ℤ).toNat + 2) / Real.pi := by positivity
            rw [show gpwConstant 102 ^ 2 / Real.pi * (2 : ℝ) ^ (((n + 12 : ℕ) : ℤ).toNat + 2) =
              gpwConstant 102 ^ 2 * ((2 : ℝ) ^ (((n + 12 : ℕ) : ℤ).toNat + 2) / Real.pi) by ring]
            nlinarith
          have hlog_le := Real.log_le_log (by positivity) hmul
          linarith
        have h2 : 1 ≤ Real.log (2 * Real.exp 1 *
            ((2 : ℝ) ^ (((n + 12 : ℕ) : ℤ).toNat + 2) + 1)) := by
          have hexp : Real.exp 1 ≤ 2 * Real.exp 1 *
              ((2 : ℝ) ^ (((n + 12 : ℕ) : ℤ).toNat + 2) + 1) := by
            have : (1 : ℝ) ≤ (2 : ℝ) ^ (((n + 12 : ℕ) : ℤ).toNat + 2) := one_le_pow₀ (by norm_num)
            nlinarith [Real.exp_pos 1]
          simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hexp
        nlinarith [bSeq_nonneg ((n + 12 : ℕ) : ℤ)]
      · rw [aExt_def, aExt_def, gpwConstant_eq_one_of_le (by omega : 101 ≤ 101), gpwConstant_102,
          one_pow, ← mul_sub]
        simp only [Int.toNat_natCast]
        apply mul_le_mul_of_nonneg_left _ (bSeq_nonneg _)
        have hsplit : Real.log ((11 / 10 : ℝ) ^ 2 / Real.pi * (2 : ℝ) ^ (n + 12 + 2)) =
            2 * Real.log (11 / 10 : ℝ) + Real.log (1 / Real.pi * (2 : ℝ) ^ (n + 12 + 2)) := by
          rw [show (11 / 10 : ℝ) ^ 2 / Real.pi * (2 : ℝ) ^ (n + 12 + 2) =
              (11 / 10 : ℝ) ^ 2 * (1 / Real.pi * (2 : ℝ) ^ (n + 12 + 2)) by ring,
            Real.log_mul (by norm_num) (by positivity), Real.log_pow]
          push_cast; ring
        rw [hsplit]
        have hL : Real.log (1 / Real.pi * (2 : ℝ) ^ (n + 12 + 2)) ≤
            ((n + 14 : ℕ) : ℝ) * Real.log 2 := by
          have hpi : 1 / Real.pi ≤ 1 := by rw [div_le_one Real.pi_pos]; linarith [Real.pi_gt_d4]
          have harg : 1 / Real.pi * (2 : ℝ) ^ (n + 12 + 2) ≤ (2 : ℝ) ^ (n + 14) := by
            rw [show n + 12 + 2 = n + 14 by omega]
            nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (n + 14)]
          simpa [Real.log_pow] using Real.log_le_log (by positivity) harg
        have hlog11_nn : 0 ≤ Real.log (11 / 10 : ℝ) := Real.log_nonneg (by norm_num)
        push_cast at hL ⊢
        linarith
    · refine gain_from_diff_and_ub (aExt_nonneg 0 101) (aExt_pos 0 (by omega)) (B := 5)
        (by norm_num) ?_ ?_
      · rw [aExt_def, bSeq_zero, gpwConstant_102]
        simp only [Int.toNat_zero, zero_add]
        have he := Real.exp_one_gt_d9
        have h1 : Real.log ((11 / 10 : ℝ) ^ 2 / Real.pi * (2 : ℝ) ^ 2) ≤ 2 := by
          have hpi : 1 / Real.pi ≤ 1 := by rw [div_le_one Real.pi_pos]; linarith [Real.pi_gt_d4]
          have hle : (11 / 10 : ℝ) ^ 2 / Real.pi * (2 : ℝ) ^ 2 ≤ Real.exp 2 := by
            have h2 : Real.exp 2 = (Real.exp 1) ^ 2 := by
              rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
            rw [show (11 / 10 : ℝ) ^ 2 / Real.pi * (2 : ℝ) ^ 2 =
              (11 / 10 : ℝ) ^ 2 * 4 * (1 / Real.pi) by ring]
            nlinarith
          simpa [Real.log_exp] using Real.log_le_log (by positivity) hle
        have h2 : Real.log (2 * Real.exp 1 * ((2 : ℝ) ^ 2 + 1)) ≤ 4 := by
          have hle : 2 * Real.exp 1 * ((2 : ℝ) ^ 2 + 1) ≤ Real.exp 4 := by
            have h4 : Real.exp 4 = (Real.exp 1) ^ 4 := by
              rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
            have he2 : (7 : ℝ) ≤ (Real.exp 1) ^ 2 := by nlinarith
            nlinarith
          simpa [Real.log_exp] using Real.log_le_log (by positivity) hle
        push_cast
        exact (mul_le_mul_of_nonneg_left
          (add_le_add (div_le_div_of_nonneg_right h1 (by norm_num))
            (mul_le_mul_of_nonneg_left h2 (by norm_num)))
          (by norm_num)).trans (by norm_num)
      · rw [aExt_def, aExt_def, bSeq_zero, gpwConstant_eq_one_of_le (by omega : 101 ≤ 101),
          gpwConstant_102, one_pow]
        simp only [Int.toNat_zero, zero_add]
        have hsplit : Real.log ((11 / 10 : ℝ) ^ 2 / Real.pi * (2 : ℝ) ^ 2) =
            2 * Real.log (11 / 10 : ℝ) + Real.log (1 / Real.pi * (2 : ℝ) ^ 2) := by
          rw [show (11 / 10 : ℝ) ^ 2 / Real.pi * (2 : ℝ) ^ 2 =
              (11 / 10 : ℝ) ^ 2 * (1 / Real.pi * (2 : ℝ) ^ 2) by ring,
            Real.log_mul (by norm_num) (by positivity), Real.log_pow]
          push_cast; ring
        rw [hsplit]
        have hL : Real.log (1 / Real.pi * (2 : ℝ) ^ 2) ≤ 2 * Real.log 2 := by
          have hpi : 1 / Real.pi ≤ 1 := by rw [div_le_one Real.pi_pos]; linarith [Real.pi_gt_d4]
          simpa [Real.log_pow] using Real.log_le_log (by positivity)
            (by nlinarith : 1 / Real.pi * (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ 2)
        push_cast
        linarith [log_eleven_div_ten_ge, log_two_le_rat]
  have hnn := sumFromNegOne_nonneg fun k ↦ Real.sqrt_nonneg (aExt k 101)
  nlinarith

/-- Uniform upper bound `constAStar s ≤ constAStar 1` for all `s ≥ 1`. -/
theorem constAStar_le_constAStar_one {s : ℕ} (hs : 1 ≤ s) :
    constAStar s ≤ constAStar 1 := by
  by_cases hs2 : 2 ≤ s
  · exact (constAStar_le_constAStar_two hs2).trans
      (constAStar_strictAntiOn_le_101 le_rfl (by omega) (by omega)).le
  · have h1 : s = 1 := by omega
    rw [h1]

/-- Monotone upper envelope of `constAStar` over dimensions `≥ max s 1`. -/
@[nolint defsWithUnderscore]
noncomputable def constAStarEnvelope (s : ℕ) : ℝ :=
  sSup (constAStar '' Set.Ici (max s 1))

/-- Definitional equation for `constAStarEnvelope`. -/
theorem constAStarEnvelope_def (s : ℕ) :
    constAStarEnvelope s = sSup (constAStar '' Set.Ici (max s 1)) := by rfl

private lemma bddAbove_constAStar_image (m : ℕ) (hm : 1 ≤ m) :
    BddAbove (constAStar '' Set.Ici m) :=
  ⟨constAStar 1, by rintro _ ⟨t, ht, rfl⟩; exact constAStar_le_constAStar_one (hm.trans ht)⟩

/-- `constAStar s` is dominated by its monotone envelope for all `s ≥ 1`. -/
theorem constAStar_le_envelope {s : ℕ} (hs : 1 ≤ s) :
    constAStar s ≤ constAStarEnvelope s := by
  rw [constAStarEnvelope_def]
  exact le_csSup (bddAbove_constAStar_image (max s 1) (le_max_right s 1))
    ⟨s, by simp [max_eq_left hs], rfl⟩

/-- `constAStarEnvelope` is antitone on `ℕ`. -/
theorem constAStarEnvelope_antitone : Antitone constAStarEnvelope := by
  intro s₁ s₂ h₁₂
  rw [constAStarEnvelope_def, constAStarEnvelope_def]
  refine csSup_le_csSup (bddAbove_constAStar_image (max s₁ 1) (le_max_right s₁ 1))
    ⟨constAStar (max s₂ 1), ⟨max s₂ 1, Set.self_mem_Ici, rfl⟩⟩ ?_
  exact Set.image_mono (Set.Ici_subset_Ici.2 (max_le_max_right 1 h₁₂))

/-- At `s = 2`, the monotone envelope agrees with `constAStar 2`. -/
theorem constAStarEnvelope_two_eq : constAStarEnvelope 2 = constAStar 2 := by
  apply le_antisymm
  · rw [constAStarEnvelope_def]
    refine csSup_le ⟨constAStar 2, ⟨2, by simp, rfl⟩⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    exact constAStar_le_constAStar_two (by simpa using ht)
  · exact constAStar_le_envelope (by omega)

/-- Uniform upper bound `constAStarEnvelope s ≤ 942` for all `s ≥ 2`. -/
theorem constAStarEnvelope_le_942 {s : ℕ} (hs : 2 ≤ s) : constAStarEnvelope s ≤ 942 :=
  (constAStarEnvelope_antitone hs).trans
    (constAStarEnvelope_two_eq.le.trans constAStar_two_le_942)

/-- Monotone upper envelope of `constAExt` over dimensions `≥ max s 1`. -/
@[nolint defsWithUnderscore]
noncomputable def constAExtEnvelope (s : ℕ) : ℝ :=
  sSup (constAExt '' Set.Ici (max s 1))

/-- Definitional equation for `constAExtEnvelope`. -/
theorem constAExtEnvelope_def (s : ℕ) :
    constAExtEnvelope s = sSup (constAExt '' Set.Ici (max s 1)) := by rfl

private lemma bddAbove_constAExt_image (m : ℕ) (hm : 1 ≤ m) :
    BddAbove (constAExt '' Set.Ici m) :=
  ⟨constAExt 1, by rintro _ ⟨t, ht, rfl⟩; exact constAExt_le_constAExt_one (hm.trans ht)⟩

/-- `constAExt s` is dominated by its monotone envelope for all `s ≥ 1`. -/
theorem constAExt_le_envelope {s : ℕ} (hs : 1 ≤ s) :
    constAExt s ≤ constAExtEnvelope s := by
  rw [constAExtEnvelope_def]
  exact le_csSup (bddAbove_constAExt_image (max s 1) (le_max_right s 1))
    ⟨s, by simp [max_eq_left hs], rfl⟩

/-- `constAExtEnvelope` is antitone on `ℕ`. -/
theorem constAExtEnvelope_antitone : Antitone constAExtEnvelope := by
  intro s₁ s₂ h₁₂
  rw [constAExtEnvelope_def, constAExtEnvelope_def]
  refine csSup_le_csSup (bddAbove_constAExt_image (max s₁ 1) (le_max_right s₁ 1))
    ⟨constAExt (max s₂ 1), ⟨max s₂ 1, Set.self_mem_Ici, rfl⟩⟩ ?_
  exact Set.image_mono (Set.Ici_subset_Ici.2 (max_le_max_right 1 h₁₂))

/-- At `s = 1`, the monotone envelope agrees with `constAExt 1`. -/
theorem constAExtEnvelope_one_eq : constAExtEnvelope 1 = constAExt 1 := by
  apply le_antisymm
  · rw [constAExtEnvelope_def]
    refine csSup_le ⟨constAExt 1, ⟨1, by simp, rfl⟩⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    exact constAExt_le_constAExt_one (by simpa using ht)
  · exact constAExt_le_envelope le_rfl

/-- Uniform upper bound `constAExtEnvelope s ≤ 2548` for all `s`. -/
theorem constAExtEnvelope_le_2548 (s : ℕ) : constAExtEnvelope s ≤ 2548 := by
  have hle : constAExtEnvelope s ≤ constAExtEnvelope 1 := by
    by_cases hs : 1 ≤ s
    · exact constAExtEnvelope_antitone hs
    · have hmax : max s 1 = max 1 1 := by omega
      rw [constAExtEnvelope_def, constAExtEnvelope_def, hmax]
  exact hle.trans (constAExtEnvelope_one_eq.le.trans constAExt_one_le_2548)

/-! ### 2. Explicit Zeta Bound `zetaInvTwo < 173 / 100` -/

private lemma rpow_neg_le_midpoint_diff {α x : ℝ} (hα : 1 < α) (hx : 1 < x) :
    x ^ (-α) ≤ ((x - 1 / 2) ^ (1 - α) - (x + 1 / 2) ^ (1 - α)) / (α - 1) := by
  have h1 : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
      2 * x ^ (-α) ≤ (x - t) ^ (-α) + (x + t) ^ (-α) := by
    let h : ℝ → ℝ := fun u ↦ (x - u) ^ (-α) + (x + u) ^ (-α)
    have hh_deriv : ∀ u ∈ Set.Icc (0 : ℝ) (1 / 2),
        HasDerivAt h (α * ((x - u) ^ (-α - 1) - (x + u) ^ (-α - 1))) u := by
      intro u hu
      have hxm : 0 < x - u := by linarith [hu.2]
      have hxp : 0 < x + u := by linarith [hu.1]
      have hd1 := ((hasDerivAt_const u x).fun_sub (hasDerivAt_id' u)).rpow_const (p := -α)
        (Or.inl hxm.ne')
      have hd2 := ((hasDerivAt_const u x).fun_add (hasDerivAt_id' u)).rpow_const (p := -α)
        (Or.inl hxp.ne')
      convert hd1.fun_add hd2 using 1
      ring
    have hh_mono : MonotoneOn h (Set.Icc 0 (1 / 2)) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
        (fun u hu ↦ (hh_deriv u hu).continuousAt.continuousWithinAt)
        (fun u hu ↦ (hh_deriv u (interior_subset hu)).differentiableAt.differentiableWithinAt)
        (fun u hu ↦ by
          have hmem := interior_subset hu
          rw [(hh_deriv u hmem).deriv]
          have hxm : 0 < x - u := by linarith [hmem.2]
          have hle : (x + u) ^ (-α - 1) ≤ (x - u) ^ (-α - 1) :=
            Real.rpow_le_rpow_of_nonpos hxm (by linarith [hmem.1]) (by linarith)
          nlinarith)
    intro t ht
    simpa [h, two_mul] using hh_mono ⟨le_rfl, by norm_num⟩ ht ht.1
  let g : ℝ → ℝ := fun u ↦ (x - u) ^ (1 - α) - (x + u) ^ (1 - α) - 2 * (α - 1) * x ^ (-α) * u
  have hg_deriv : ∀ u ∈ Set.Icc (0 : ℝ) (1 / 2),
      HasDerivAt g ((α - 1) * ((x - u) ^ (-α) + (x + u) ^ (-α) - 2 * x ^ (-α))) u := by
    intro u hu
    have hxm : 0 < x - u := by linarith [hu.2]
    have hxp : 0 < x + u := by linarith [hu.1]
    have hd1 := ((hasDerivAt_const u x).fun_sub (hasDerivAt_id' u)).rpow_const (p := 1 - α)
      (Or.inl hxm.ne')
    have hd2 := ((hasDerivAt_const u x).fun_add (hasDerivAt_id' u)).rpow_const (p := 1 - α)
      (Or.inl hxp.ne')
    have hd3 : HasDerivAt (fun v : ℝ ↦ 2 * (α - 1) * x ^ (-α) * v)
        (2 * (α - 1) * x ^ (-α)) u := by
      simpa using (hasDerivAt_id' u).const_mul (2 * (α - 1) * x ^ (-α))
    convert (hd1.fun_sub hd2).fun_sub hd3 using 1
    rw [show (1 - α) - 1 = -α by ring]
    ring
  have hg_mono : MonotoneOn g (Set.Icc 0 (1 / 2)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
      (fun u hu ↦ (hg_deriv u hu).continuousAt.continuousWithinAt)
      (fun u hu ↦ (hg_deriv u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ by
        have hmem := interior_subset hu
        rw [(hg_deriv u hmem).deriv]
        nlinarith [h1 u hmem])
  have h0h := hg_mono ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num)
  have hg0 : g 0 = 0 := by simp [g]
  rw [le_div_iff₀ (by linarith)]
  simp only [g] at h0h hg0
  linarith

private lemma realZeta_le_partial_add_midpoint_tail {α : ℝ} (hα : 1 < α) {N : ℕ} (hN : 1 ≤ N) :
    realZeta α ≤ (∑ k ∈ Finset.range N, ((k : ℝ) + 1) ^ (-α)) +
      ((N : ℝ) + 1 / 2) ^ (1 - α) / (α - 1) := by
  have hsum : HasSum (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-α)) (realZeta α) := by
    have hshift := (hasSum_nat_add_iff' (f := fun n : ℕ ↦ (n : ℝ) ^ (-α)) 1).2 (hasSum_realZeta hα)
    have hz : ∑ i ∈ Finset.range 1, (i : ℝ) ^ (-α) = 0 := by
      simp [Real.zero_rpow (by linarith : -α ≠ 0)]
    rw [hz, sub_zero] at hshift
    exact hshift.congr_fun fun n ↦ by push_cast; ring_nf
  rw [← hsum.tsum_eq, ← hsum.summable.sum_add_tsum_nat_add N]
  gcongr
  have hsumm_tail : Summable (fun m : ℕ ↦ (((m + N : ℕ) : ℝ) + 1) ^ (-α)) :=
    (summable_nat_add_iff N).2 hsum.summable
  refine hsumm_tail.tsum_le_of_sum_range_le fun M ↦ ?_
  have hcore : ∑ m ∈ Finset.range M, (((m + N : ℕ) : ℝ) + 1) ^ (-α) ≤
      (((N : ℝ) + 1 / 2) ^ (1 - α) - (((N + M : ℕ) : ℝ) + 1 / 2) ^ (1 - α)) / (α - 1) := by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ]
      have hx : (1 : ℝ) < ((M + N : ℕ) : ℝ) + 1 := by
        have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        push_cast; linarith [Nat.cast_nonneg (α := ℝ) M]
      have hstep := rpow_neg_le_midpoint_diff hα hx
      rw [show ((M + N : ℕ) : ℝ) + 1 - 1 / 2 = ((N + M : ℕ) : ℝ) + 1 / 2 by push_cast; ring,
        show ((M + N : ℕ) : ℝ) + 1 + 1 / 2 = ((N + (M + 1) : ℕ) : ℝ) + 1 / 2 by push_cast; ring]
        at hstep
      have hadd := add_div (((N : ℝ) + 1 / 2) ^ (1 - α) - (((N + M : ℕ) : ℝ) + 1 / 2) ^ (1 - α))
        ((((N + M : ℕ) : ℝ) + 1 / 2) ^ (1 - α) - (((N + (M + 1) : ℕ) : ℝ) + 1 / 2) ^ (1 - α))
        (α - 1)
      have hsimpl : ((((N : ℝ) + 1 / 2) ^ (1 - α) - (((N + M : ℕ) : ℝ) + 1 / 2) ^ (1 - α)) +
          ((((N + M : ℕ) : ℝ) + 1 / 2) ^ (1 - α) - (((N + (M + 1) : ℕ) : ℝ) + 1 / 2) ^ (1 - α))) /
          (α - 1) =
          (((N : ℝ) + 1 / 2) ^ (1 - α) - (((N + (M + 1) : ℕ) : ℝ) + 1 / 2) ^ (1 - α)) /
            (α - 1) := by ring
      linarith
  have hpos : 0 ≤ (((N + M : ℕ) : ℝ) + 1 / 2) ^ (1 - α) / (α - 1) :=
    div_nonneg (Real.rpow_nonneg (by positivity) _) (by linarith)
  rw [sub_div] at hcore
  linarith

private lemma rpow_neg_le_of_log_le {a c r : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hlog : Real.log (r⁻¹) ≤ c * Real.log a) : a ^ (-c) ≤ r := by
  rw [Real.rpow_def_of_pos ha, ← Real.exp_log hr]
  apply Real.exp_le_exp.2
  rw [Real.log_inv] at hlog
  linarith

/-- Explicit numerical bound `realZeta (173 / 100) < 2`. -/
theorem realZeta_173_lt_two : realZeta (173 / 100) < 2 := by
  have hmain := realZeta_le_partial_add_midpoint_tail (α := 173 / 100) (by norm_num) (N := 5)
    (by omega)
  have h2 : (2 : ℝ) ^ (-(173 / 100 : ℝ)) ≤ 3015 / 10000 := by
    refine rpow_neg_le_of_log_le (by norm_num) (by norm_num) ?_
    rw [show (3015 / 10000 : ℝ)⁻¹ = 2 * (1000 / 603 : ℝ) by norm_num,
      Real.log_mul (by norm_num) (by norm_num)]
    have hub := log_one_add_div_one_sub_le (t := 397 / 1603) (by norm_num) (by norm_num)
    rw [show (1 + (397 / 1603 : ℝ)) / (1 - (397 / 1603 : ℝ)) = 1000 / 603 by norm_num] at hub
    have hnum : 2 * ((397 / 1603 : ℝ) + (397 / 1603 : ℝ) ^ 3 / 3 +
        (397 / 1603 : ℝ) ^ 5 / (5 * (1 - (397 / 1603 : ℝ) ^ 2))) ≤ 5059 / 10000 := by norm_num
    linarith [log_two_ge_rat]
  have h3 : (3 : ℝ) ^ (-(173 / 100 : ℝ)) ≤ 1495 / 10000 := by
    refine rpow_neg_le_of_log_le (by norm_num) (by norm_num) ?_
    have hlog3 : (1098608 / 1000000 : ℝ) ≤ Real.log 3 := by
      rw [show (3 : ℝ) = 2 * (3 / 2 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      linarith [log_two_ge_rat, log_three_div_two_ge]
    rw [show (1495 / 10000 : ℝ)⁻¹ = 2 * 3 * (1000 / 897 : ℝ) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
    have hub := log_one_add_div_one_sub_le (t := 103 / 1897) (by norm_num) (by norm_num)
    rw [show (1 + (103 / 1897 : ℝ)) / (1 - (103 / 1897 : ℝ)) = 1000 / 897 by norm_num] at hub
    have hnum : 2 * ((103 / 1897 : ℝ) + (103 / 1897 : ℝ) ^ 3 / 3 +
        (103 / 1897 : ℝ) ^ 5 / (5 * (1 - (103 / 1897 : ℝ) ^ 2))) ≤ 1087 / 10000 := by norm_num
    linarith [log_two_le_rat]
  have h4 : (4 : ℝ) ^ (-(173 / 100 : ℝ)) ≤ (3015 / 10000 : ℝ) ^ 2 := by
    rw [show (4 : ℝ) ^ (-(173 / 100 : ℝ)) = ((2 : ℝ) ^ (-(173 / 100 : ℝ))) ^ 2 by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast_mul (by norm_num),
        ← Real.rpow_mul_natCast (by norm_num)]; congr 1; ring]
    exact pow_le_pow_left₀ (by positivity) h2 2
  have h5 : (5 : ℝ) ^ (-(173 / 100 : ℝ)) ≤ 618 / 10000 := by
    refine rpow_neg_le_of_log_le (by norm_num) (by norm_num) ?_
    have hlog54 := log_one_add_div_one_sub_ge (t := 1 / 9) (by norm_num) (by norm_num)
    rw [show (1 + (1 / 9 : ℝ)) / (1 - (1 / 9 : ℝ)) = 5 / 4 by norm_num] at hlog54
    have hlog5 : (160943 / 100000 : ℝ) ≤ Real.log 5 := by
      rw [show (5 : ℝ) = (2 : ℝ) ^ 2 * (5 / 4 : ℝ) by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      have hnum : (22314 / 100000 : ℝ) ≤
          2 * ((1 / 9 : ℝ) + (1 / 9 : ℝ) ^ 3 / 3 + (1 / 9 : ℝ) ^ 5 / 5) := by norm_num
      push_cast; linarith [log_two_ge_rat]
    rw [show (618 / 10000 : ℝ)⁻¹ = (2 : ℝ) ^ 4 * (625 / 618 : ℝ) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    have hub := log_one_add_div_one_sub_le (t := 7 / 1243) (by norm_num) (by norm_num)
    rw [show (1 + (7 / 1243 : ℝ)) / (1 - (7 / 1243 : ℝ)) = 625 / 618 by norm_num] at hub
    have hnum : 2 * ((7 / 1243 : ℝ) + (7 / 1243 : ℝ) ^ 3 / 3 +
        (7 / 1243 : ℝ) ^ 5 / (5 * (1 - (7 / 1243 : ℝ) ^ 2))) ≤ 113 / 10000 := by norm_num
    push_cast; linarith [log_two_le_rat]
  have h11 : ((5 : ℝ) + 1 / 2) ^ (1 - (173 / 100 : ℝ)) ≤ 2885 / 10000 := by
    rw [show (5 : ℝ) + 1 / 2 = 11 / 2 by norm_num,
      show (1 - (173 / 100 : ℝ)) = -(73 / 100 : ℝ) by norm_num]
    refine rpow_neg_le_of_log_le (by norm_num) (by norm_num) ?_
    have hlog118 := log_one_add_div_one_sub_ge (t := 3 / 19) (by norm_num) (by norm_num)
    rw [show (1 + (3 / 19 : ℝ)) / (1 - (3 / 19 : ℝ)) = 11 / 8 by norm_num] at hlog118
    have hlog112 : (170474 / 100000 : ℝ) ≤ Real.log (11 / 2 : ℝ) := by
      rw [show (11 / 2 : ℝ) = (2 : ℝ) ^ 2 * (11 / 8 : ℝ) by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      have hnum : (31845 / 100000 : ℝ) ≤
          2 * ((3 / 19 : ℝ) + (3 / 19 : ℝ) ^ 3 / 3 + (3 / 19 : ℝ) ^ 5 / 5) := by norm_num
      push_cast; linarith [log_two_ge_rat]
    rw [show (2885 / 10000 : ℝ)⁻¹ = 2 * (1000 / 577 : ℝ) by norm_num,
      Real.log_mul (by norm_num) (by norm_num)]
    have hub := log_one_add_div_one_sub_le (t := 423 / 1577) (by norm_num) (by norm_num)
    rw [show (1 + (423 / 1577 : ℝ)) / (1 - (423 / 1577 : ℝ)) = 1000 / 577 by norm_num] at hub
    have hnum : 2 * ((423 / 1577 : ℝ) + (423 / 1577 : ℝ) ^ 3 / 3 +
        (423 / 1577 : ℝ) ^ 5 / (5 * (1 - (423 / 1577 : ℝ) ^ 2))) ≤ 5500 / 10000 := by norm_num
    linarith [log_two_le_rat]
  have hsum5 : ∑ k ∈ Finset.range 5, ((k : ℝ) + 1) ^ (-(173 / 100 : ℝ)) =
      1 + (2 : ℝ) ^ (-(173 / 100 : ℝ)) + (3 : ℝ) ^ (-(173 / 100 : ℝ)) +
        (4 : ℝ) ^ (-(173 / 100 : ℝ)) + (5 : ℝ) ^ (-(173 / 100 : ℝ)) := by
    simp [Finset.sum_range_succ]; norm_num
  rw [hsum5] at hmain
  norm_num at hmain
  linarith

/-- Explicit numerical upper bound `zetaInvTwo < 173 / 100`. -/
theorem zetaInvTwo_lt_173 : zetaInvTwo < 173 / 100 :=
  (realZeta_lt_two_iff (by norm_num)).mp realZeta_173_lt_two

end Papers.arxiv_2305_04686
