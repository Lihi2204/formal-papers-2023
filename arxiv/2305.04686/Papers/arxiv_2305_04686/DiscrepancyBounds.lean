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

public import Papers.arxiv_2305_04686.ChainingEngine
public import Papers.arxiv_2305_04686.Defs
public import PaperLib.NumberTheory.BracketingCover.Basic
public import PaperLib.NumberTheory.BracketingCover.Discrepancy

import PaperLib.NumberTheory.BracketingCover.Geometry
import PaperLib.NumberTheory.BracketingCover.SharpUpperBound
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Exact Simultaneous Discrepancy Bounds for Double-Infinite Random Matrices

This module instantiates the parametric dyadic chaining engine from
`Papers.arxiv_2305_04686.ChainingEngine` for the three box families studied in Fiedler,
Gnewuch, and Weiß (arXiv:2305.04686v1):

1. **Extreme discrepancy** (`unanchoredBoxes`, `aExt`, `constAExt`),
2. **Star discrepancy with dimension-dependent constants** (`anchoredBoxes`, `aStar`,
   `constAStar`), and
3. **Star discrepancy with the Aistleitner–Weimar scheme** (`anchoredBoxes`, `aAW`, `constAAW`),
   together with its diagonal (`α = β`) formulation.

All results in this module are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2305_04686

open MeasureTheory ProbabilityTheory NumberTheory.BracketingCover

/-! ### 1. Properties of `aAW` and Bracketing Cardinality Bounds for the Three Families -/

private lemma two_le_exp_one_local : (2 : ℝ) ≤ Real.exp 1 := by
  linarith [Real.add_one_le_exp (1 : ℝ)]

private lemma twenty_four_div_ten_le_exp_one_local : (24 / 10 : ℝ) ≤ Real.exp 1 := by
  have h4 : (5 / 4 : ℝ) ^ 4 ≤ (Real.exp (1 / 4 : ℝ)) ^ 4 :=
    pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 / 4 : ℝ)]) 4
  rw [← Real.exp_nat_mul] at h4; norm_num at h4; linarith

private lemma one_lt_two_mul_sqrt_two_div_pi_local : 1 < 2 * Real.sqrt (2 / Real.pi) := by
  have hpi : Real.pi < 4 := lt_trans Real.pi_lt_d2 (by norm_num)
  have hhalf : (1 / 2 : ℝ) < 2 / Real.pi := by
    rw [div_lt_div_iff₀ (by norm_num) Real.pi_pos]; linarith
  have hsq : (1 : ℝ) < (2 * Real.sqrt (2 / Real.pi)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith
  nlinarith [Real.sqrt_nonneg (2 / Real.pi)]

private lemma four_mul_bSeq_succ_le_three_mul_local (k : ℕ) :
    4 * bSeq ((k + 1 : ℕ) : ℤ) ≤ 3 * bSeq (k : ℤ) := by
  rcases k with _ | k
  · simp [bSeq_zero, bSeq_one]; norm_num
  · rw [bSeq_of_pos (by omega), bSeq_of_pos (by omega)]
    have h1 : (2 : ℝ) ^ (-((k + 1 + 1 : ℕ) : ℤ) + 3) = 4 * (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) := by
      rw [show -((k + 1 + 1 : ℕ) : ℤ) + 3 = 2 + -((k + 1 : ℕ) : ℤ) by omega,
        zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
    have h2 : (2 : ℝ) ^ (-((k + 1 + 1 : ℕ) : ℤ)) = (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) / 2 := by
      rw [show -((k + 1 + 1 : ℕ) : ℤ) = -((k + 1 : ℕ) : ℤ) + (-1) by omega,
        zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num; ring
    have h3 : (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ) + 3) = 8 * (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) := by
      rw [show -((k + 1 : ℕ) : ℤ) + 3 = 3 + -((k + 1 : ℕ) : ℤ) by omega,
        zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
    rw [h1, h2, h3]
    set u : ℝ := (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))
    have hu_pos : 0 < u := by positivity
    have hu_le : u ≤ 1 / 2 :=
      (zpow_le_zpow_right₀ (by norm_num) (by omega : -((k + 1 : ℕ) : ℤ) ≤ -1)).trans (by norm_num)
    nlinarith

/-- For fixed `1 ≤ s`, the sequence `k ↦ aAW k s` is antitone on `ℕ`. -/
theorem aAW_antitone_nat {s : ℕ} (hs : 1 ≤ s) :
    Antitone (fun k : ℕ ↦ aAW (k : ℤ) s) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  rw [aAW_def, aAW_def]; simp only [Int.toNat_natCast]
  set f₀ : ℝ := Real.log ((2 : ℝ) ^ (k + 1) * Real.sqrt (2 / Real.pi)) / (s : ℝ) +
    Real.log (4 * Real.exp 1 * ((2 : ℝ) ^ (k + 1) + 1))
  set f₁ : ℝ := Real.log ((2 : ℝ) ^ (k + 1 + 1) * Real.sqrt (2 / Real.pi)) / (s : ℝ) +
    Real.log (4 * Real.exp 1 * ((2 : ℝ) ^ (k + 1 + 1) + 1))
  have hs_ge : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hsqrt_pos : 0 < Real.sqrt (2 / Real.pi) := Real.sqrt_pos.2 (by positivity)
  have hterm1 : 0 ≤ Real.log ((2 : ℝ) ^ (k + 1) * Real.sqrt (2 / Real.pi)) / (s : ℝ) := by
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (k + 1) :=
      (show (2 : ℝ) = (2 : ℝ) ^ 1 by norm_num).trans_le (pow_le_pow_right₀ (by norm_num) (by omega))
    exact div_nonneg (Real.log_pos (one_lt_two_mul_sqrt_two_div_pi_local.trans_le
      (mul_le_mul_of_nonneg_right h2 hsqrt_pos.le))).le (Nat.cast_nonneg s)
  have hdiff1 : Real.log ((2 : ℝ) ^ (k + 1 + 1) * Real.sqrt (2 / Real.pi)) -
      Real.log ((2 : ℝ) ^ (k + 1) * Real.sqrt (2 / Real.pi)) = Real.log 2 := by
    have hmul : (2 : ℝ) ^ (k + 1 + 1) * Real.sqrt (2 / Real.pi) =
        ((2 : ℝ) ^ (k + 1) * Real.sqrt (2 / Real.pi)) * 2 := by rw [pow_succ]; ring
    rw [hmul, Real.log_mul (by positivity) (by norm_num)]; ring
  have hsub : f₁ - f₀ = Real.log 2 / (s : ℝ) +
      (Real.log (4 * Real.exp 1 * ((2 : ℝ) ^ (k + 1 + 1) + 1)) -
        Real.log (4 * Real.exp 1 * ((2 : ℝ) ^ (k + 1) + 1))) := by
    have h1 : f₁ - f₀ =
        (Real.log ((2 : ℝ) ^ (k + 1 + 1) * Real.sqrt (2 / Real.pi)) -
          Real.log ((2 : ℝ) ^ (k + 1) * Real.sqrt (2 / Real.pi))) / (s : ℝ) +
          (Real.log (4 * Real.exp 1 * ((2 : ℝ) ^ (k + 1 + 1) + 1)) -
            Real.log (4 * Real.exp 1 * ((2 : ℝ) ^ (k + 1) + 1))) := by simp only [f₀, f₁]; ring
    rw [h1, hdiff1]
  have hf₀_lb : Real.log (4 * Real.exp 1 * ((2 : ℝ) ^ (k + 1) + 1)) ≤ f₀ := by
    simp only [f₀]; linarith
  have hdiv : Real.log 2 / (s : ℝ) ≤ Real.log 2 := div_le_self hlog2 hs_ge
  rcases k with _ | k
  · have hdiff2 : Real.log (4 * Real.exp 1 * ((2 : ℝ) ^ (0 + 1 + 1) + 1)) -
        Real.log (4 * Real.exp 1 * ((2 : ℝ) ^ (0 + 1) + 1)) = Real.log (5 / 3 : ℝ) := by
      rw [← Real.log_div (by positivity) (by positivity)]
      congr 1; have : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'; field_simp; norm_num
    have hbound : 2 * (Real.log 2 + Real.log (5 / 3 : ℝ)) ≤
        Real.log (4 * Real.exp 1 * ((2 : ℝ) ^ (0 + 1) + 1)) := by
      rw [show 2 * (Real.log 2 + Real.log (5 / 3 : ℝ)) = Real.log ((2 * (5 / 3 : ℝ)) ^ 2) by
        rw [Real.log_pow, Real.log_mul (by norm_num) (by norm_num)]; push_cast; ring]
      apply Real.log_le_log (by norm_num)
      have he := two_le_exp_one_local; norm_num; linarith
    have hsub' : f₁ - f₀ = Real.log 2 / (s : ℝ) + Real.log (5 / 3 : ℝ) := by
      rw [hsub, hdiff2]
    have hf₀_lb' : 2 * (Real.log 2 + Real.log (5 / 3 : ℝ)) ≤ f₀ := hbound.trans hf₀_lb
    have h2f : 2 * (f₁ - f₀) ≤ f₀ := by linarith
    simp only [Nat.cast_zero, zero_add, Nat.cast_one, bSeq_zero, bSeq_one]; linarith
  · rcases k with _ | k
    · have hb2 : bSeq ((1 + 1 : ℕ) : ℤ) = 3 / 2 := by rw [bSeq_of_pos (by norm_num)]; norm_num
      have hdiff2 : Real.log (4 * Real.exp 1 * ((2 : ℝ) ^ (1 + 1 + 1) + 1)) -
          Real.log (4 * Real.exp 1 * ((2 : ℝ) ^ (1 + 1) + 1)) = Real.log (9 / 5 : ℝ) := by
        rw [← Real.log_div (by positivity) (by positivity)]
        congr 1; have : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'; field_simp; norm_num
      have hbound : 3 * (Real.log 2 + Real.log (9 / 5 : ℝ)) ≤
          Real.log (4 * Real.exp 1 * ((2 : ℝ) ^ (1 + 1) + 1)) := by
        rw [show 3 * (Real.log 2 + Real.log (9 / 5 : ℝ)) = Real.log ((2 * (9 / 5 : ℝ)) ^ 3) by
          rw [Real.log_pow, Real.log_mul (by norm_num) (by norm_num)]; push_cast; ring]
        apply Real.log_le_log (by norm_num)
        have he := twenty_four_div_ten_le_exp_one_local; norm_num; linarith
      have hsub' : f₁ - f₀ = Real.log 2 / (s : ℝ) + Real.log (9 / 5 : ℝ) := by
        rw [zero_add] at hsub; rw [hsub, hdiff2]
      have hf₀_lb' : 3 * (Real.log 2 + Real.log (9 / 5 : ℝ)) ≤ f₀ := by
        rw [zero_add] at hf₀_lb; exact hbound.trans hf₀_lb
      have h3f : 3 * (f₁ - f₀) ≤ f₀ := by linarith
      rw [hb2, show ((1 : ℕ) : ℤ) = 1 from rfl, bSeq_one]; linarith
    · have hdiff2 : Real.log (4 * Real.exp 1 * ((2 : ℝ) ^ (k + 2 + 1 + 1) + 1)) -
          Real.log (4 * Real.exp 1 * ((2 : ℝ) ^ (k + 2 + 1) + 1)) ≤ Real.log 2 := by
        have hle : 4 * Real.exp 1 * ((2 : ℝ) ^ (k + 2 + 1 + 1) + 1) ≤
            (4 * Real.exp 1 * ((2 : ℝ) ^ (k + 2 + 1) + 1)) * 2 := by
          rw [pow_succ]; nlinarith [Real.exp_pos 1]
        have hmul : Real.log ((4 * Real.exp 1 * ((2 : ℝ) ^ (k + 2 + 1) + 1)) * 2) =
            Real.log (4 * Real.exp 1 * ((2 : ℝ) ^ (k + 2 + 1) + 1)) + Real.log 2 :=
          Real.log_mul (by positivity) (by norm_num)
        linarith [Real.log_le_log (by positivity) hle]
      have hf₀_ge : 6 * Real.log 2 ≤ f₀ := by
        have hpow : (8 : ℝ) ≤ (2 : ℝ) ^ (k + 2 + 1) :=
          (show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num).trans_le
            (pow_le_pow_right₀ (by norm_num) (by omega))
        have hlog := Real.log_le_log (by norm_num) (show (2 : ℝ) ^ 6 ≤
          4 * Real.exp 1 * ((2 : ℝ) ^ (k + 2 + 1) + 1) by nlinarith [two_le_exp_one_local])
        rw [Real.log_pow] at hlog; push_cast at hlog; linarith
      have h3f : 3 * (f₁ - f₀) ≤ f₀ := by linarith [hsub, hdiff2, hdiv, hf₀_ge]
      nlinarith [four_mul_bSeq_succ_le_three_mul_local (k + 2), bSeq_pos ((k + 2 + 1 : ℕ) : ℤ)]

/-- Lower bound `8 * a_{-1,s}^{AW} ≤ A_s^{AW}` for `1 ≤ s`. -/
theorem eight_mul_aAW_neg_one_le_constAAW {s : ℕ} (hs : 1 ≤ s) :
    8 * aAW (-1) s ≤ constAAW s := by
  rw [constAAW_def]
  have htsum : Real.sqrt (aAW 0 s) ≤ ∑' k : ℕ, Real.sqrt (aAW (k : ℤ) s) :=
    (summable_sqrt_aAW s).le_tsum 0 fun _ _ ↦ Real.sqrt_nonneg _
  have hsum : 2 * Real.sqrt (aAW (-1) s) ≤ sumFromNegOne (fun k ↦ Real.sqrt (aAW k s)) := by
    rw [sumFromNegOne_def, aAW_neg_one s]; linarith
  have hsq := pow_le_pow_left₀ (by positivity) hsum 2
  rw [mul_pow, Real.sq_sqrt (aAW_pos (-1) hs).le] at hsq; linarith

private lemma three_le_of_eight_mul {a A t1 t2 : ℝ} (h8 : 8 * a ≤ A) (ha : a = 3 * (t1 + t2))
    (ht1 : 0 ≤ t1) (ht2 : 1 ≤ t2) : 3 ≤ A := by linarith

private lemma three_le_constAExt {s : ℕ} (hs : 1 ≤ s) : 3 ≤ constAExt s := by
  have hlog : 1 ≤ Real.log (2 * Real.exp 1 * ((2 : ℝ) ^ ((0 : ℤ).toNat + 2) + 1)) := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1)
      (by norm_num; linarith [Real.exp_pos 1])
  have ht1 : 0 ≤ Real.log (gpwConstant s ^ 2 / Real.pi * (2 : ℝ) ^ ((0 : ℤ).toNat + 2)) /
      (s : ℝ) := by
    have hC : (1 : ℝ) ≤ gpwConstant s ^ 2 := by nlinarith [one_le_gpwConstant s]
    have hdiv : 1 < (4 : ℝ) / Real.pi :=
      (one_lt_div Real.pi_pos).2 (lt_trans Real.pi_lt_d2 (by norm_num))
    have hlt : 1 < gpwConstant s ^ 2 / Real.pi * (2 : ℝ) ^ ((0 : ℤ).toNat + 2) := by
      rw [show (2 : ℝ) ^ ((0 : ℤ).toNat + 2) = 4 by norm_num]
      calc (1 : ℝ) < 1 / Real.pi * 4 := by simpa [div_eq_mul_inv, mul_comm] using hdiv
        _ ≤ gpwConstant s ^ 2 / Real.pi * 4 := by gcongr
    exact div_nonneg (Real.log_pos hlt).le (Nat.cast_nonneg s)
  exact three_le_of_eight_mul (eight_mul_aExt_neg_one_le_constAExt hs)
    (by rw [aExt_neg_one, aExt_def, bSeq_zero]) ht1 (by linarith)

private lemma three_le_constAStar {s : ℕ} (hs : 1 ≤ s) : 3 ≤ constAStar s := by
  have hlog : 1 ≤ Real.log (2 * Real.exp 1 * ((2 : ℝ) ^ ((0 : ℤ).toNat + 1) + 1)) := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1)
      (by norm_num; linarith [Real.exp_pos 1])
  have ht1 : 0 ≤ Real.log (gpwConstant s * (2 : ℝ) ^ ((0 : ℤ).toNat + 2) *
      Real.sqrt (2 / Real.pi)) / (s : ℝ) := by
    have hC := one_le_gpwConstant s
    have hlt : 1 < gpwConstant s * (2 : ℝ) ^ ((0 : ℤ).toNat + 2) * Real.sqrt (2 / Real.pi) := by
      rw [show (2 : ℝ) ^ ((0 : ℤ).toNat + 2) = 4 by norm_num]
      nlinarith [one_lt_two_mul_sqrt_two_div_pi_local, Real.sqrt_nonneg (2 / Real.pi)]
    exact div_nonneg (Real.log_pos hlt).le (Nat.cast_nonneg s)
  exact three_le_of_eight_mul (eight_mul_aStar_neg_one_le_constAStar hs)
    (by rw [aStar_neg_one, aStar_def, bSeq_zero]) ht1 hlog

private lemma three_le_constAAW {s : ℕ} (hs : 1 ≤ s) : 3 ≤ constAAW s := by
  have hlog : 1 ≤ Real.log (4 * Real.exp 1 * ((2 : ℝ) ^ ((0 : ℤ).toNat + 1) + 1)) := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1)
      (by norm_num; linarith [Real.exp_pos 1])
  have ht1 : 0 ≤ Real.log ((2 : ℝ) ^ ((0 : ℤ).toNat + 1) * Real.sqrt (2 / Real.pi)) / (s : ℝ) := by
    rw [show (2 : ℝ) ^ ((0 : ℤ).toNat + 1) = 2 by norm_num]
    exact div_nonneg (Real.log_pos one_lt_two_mul_sqrt_two_div_pi_local).le (Nat.cast_nonneg s)
  exact three_le_of_eight_mul (eight_mul_aAW_neg_one_le_constAAW hs)
    (by rw [aAW_neg_one, aAW_def, bSeq_zero]) ht1 hlog

private lemma one_add_rpow_le_two_rpow (s : ℕ) {α : ℝ} (hα : 0 ≤ α) :
    (1 + (s : ℝ)) ^ α ≤ (2 : ℝ) ^ (α * (s : ℝ)) := by
  have h1 : (1 : ℝ) + (s : ℝ) ≤ (2 : ℝ) ^ s := by
    induction s with
    | zero => norm_num
    | succ s ih =>
      push_cast; rw [pow_succ]
      linarith [show (1 : ℝ) ≤ (2 : ℝ) ^ s from one_le_pow₀ (by norm_num)]
  calc (1 + (s : ℝ)) ^ α ≤ ((2 : ℝ) ^ s) ^ α := Real.rpow_le_rpow (by positivity) h1 hα
    _ = ((2 : ℝ) ^ (s : ℝ)) ^ α := by rw [Real.rpow_natCast]
    _ = (2 : ℝ) ^ (α * (s : ℝ)) := by rw [← Real.rpow_mul (by norm_num), mul_comm]

private lemma four_div_sqrt_two_pi_mul_le {s : ℕ} (hs : 1 ≤ s) :
    4 / Real.sqrt (2 * Real.pi * (s : ℝ)) ≤ 2 * Real.sqrt (2 / Real.pi) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hs_ge : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hsq : (4 / Real.sqrt (2 * Real.pi * (s : ℝ))) ^ 2 ≤ (2 * Real.sqrt (2 / Real.pi)) ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      show (4 : ℝ) ^ 2 / (2 * Real.pi * (s : ℝ)) = 8 / (Real.pi * (s : ℝ)) by ring,
      show (2 : ℝ) ^ 2 * (2 / Real.pi) = 8 / Real.pi by ring]
    exact div_le_div_of_nonneg_left (by norm_num) hpi (by nlinarith)
  nlinarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 4) (Real.sqrt_nonneg (2 * Real.pi * (s : ℝ))),
    Real.sqrt_nonneg (2 / Real.pi)]

private lemma exp_alpha_s_mul_log_pair {X Y c α : ℝ} {s : ℕ}
    (hX : 0 < X) (hY : 0 < Y) (hs : 1 ≤ s) :
    Real.exp (α * (s : ℝ) * (Real.log X / (s : ℝ) + c * Real.log Y)) =
      X ^ α * Y ^ (c * α * (s : ℝ)) := by
  have hs_ne : (s : ℝ) ≠ 0 := by exact_mod_cast (by omega : s ≠ 0)
  rw [show α * (s : ℝ) * (Real.log X / (s : ℝ) + c * Real.log Y) =
      Real.log X * α + Real.log Y * (c * α * (s : ℝ)) by field_simp [hs_ne],
    Real.exp_add, Real.rpow_def_of_pos hX, Real.rpow_def_of_pos hY]

private lemma boost_exp_factor {s m c : ℕ} {α : ℝ} (hc : 1 ≤ c) (hα : 1 < α) :
    (1 + (s : ℝ)) ^ α * (Real.exp 1 * ((2 : ℝ) ^ m + 1)) ^ (c * s) ≤
      (2 * Real.exp 1 * ((2 : ℝ) ^ m + 1)) ^ ((c : ℝ) * α * (s : ℝ)) := by
  have hc_ge : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  have hY_ge1 : (1 : ℝ) ≤ Real.exp 1 * ((2 : ℝ) ^ m + 1) := by
    nlinarith [two_le_exp_one_local, show (1 : ℝ) ≤ (2 : ℝ) ^ m from one_le_pow₀ (by norm_num)]
  have h2a : (1 + (s : ℝ)) ^ α ≤ (2 : ℝ) ^ ((c : ℝ) * α * (s : ℝ)) := by
    have hαs : 0 ≤ α * (s : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg s)
    exact (one_add_rpow_le_two_rpow s (by linarith)).trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith))
  have h2b : (Real.exp 1 * ((2 : ℝ) ^ m + 1)) ^ (c * s) ≤
      (Real.exp 1 * ((2 : ℝ) ^ m + 1)) ^ ((c : ℝ) * α * (s : ℝ)) := by
    rw [← Real.rpow_natCast]
    have hcs : 0 ≤ (c : ℝ) * (s : ℝ) := mul_nonneg (Nat.cast_nonneg c) (Nat.cast_nonneg s)
    exact Real.rpow_le_rpow_of_exponent_le hY_ge1 (by push_cast; nlinarith)
  calc (1 + (s : ℝ)) ^ α * (Real.exp 1 * ((2 : ℝ) ^ m + 1)) ^ (c * s)
      ≤ (2 : ℝ) ^ ((c : ℝ) * α * (s : ℝ)) *
          (Real.exp 1 * ((2 : ℝ) ^ m + 1)) ^ ((c : ℝ) * α * (s : ℝ)) :=
        mul_le_mul h2a h2b (by positivity) (by positivity)
    _ = (2 * Real.exp 1 * ((2 : ℝ) ^ m + 1)) ^ ((c : ℝ) * α * (s : ℝ)) := by
        rw [← Real.mul_rpow (by norm_num) (by positivity)]; congr 1; ring

/-- Dyadic bracketing cardinality bound for unanchored boxes (`unanchoredBoxes`) with `aExt`. -/
theorem bracketing_card_bound_unanchored {s : ℕ} (hs : 1 ≤ s) {α : ℝ} (hα : 1 < α) (k : ℕ) :
    setBracketingNumber (unanchoredBoxes s) ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) ≠ ⊤ ∧
    (2 : ℝ) ^ (k + 1) * ((1 + (s : ℝ)) ^ α) *
      (4 * ((setBracketingNumber (unanchoredBoxes s)
        ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)))).toNat : ℝ)) ≤
        Real.exp (α * (s : ℝ) * (aExt (k : ℤ) s / bSeq (k : ℤ))) := by
  set δ : ℝ := (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))
  have hδ : 0 < δ := by positivity
  refine ⟨setBracketingNumber_unanchoredBoxes_ne_top_of_pos s hδ, ?_⟩
  have hδ_inv : 2 * δ⁻¹ = (2 : ℝ) ^ (k + 2) := by
    simp only [δ, zpow_neg, inv_inv, zpow_natCast, pow_succ']
  have hC_pos : 0 < gpwConstant s := gpwConstant_pos s
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hs_ge : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hN_le : ((setBracketingNumber (unanchoredBoxes s) δ).toNat : ℝ) ≤
      (gpwConstant s ^ 2 / (2 * Real.pi * (s : ℝ))) *
        (Real.exp 1 * ((2 : ℝ) ^ (k + 2) + 1)) ^ (2 * s) := by
    have h1 : gpwConstant s * ((s : ℝ) ^ s / (s.factorial : ℝ)) * (2 * δ⁻¹ + 1) ^ s ≤
        gpwConstant s * (Real.exp (s : ℝ) / Real.sqrt (2 * Real.pi * (s : ℝ))) *
          ((2 : ℝ) ^ (k + 2) + 1) ^ s := by
      rw [hδ_inv]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_div_factorial_le_exp_div_sqrt_two_pi_mul hs) hC_pos.le)
        (by positivity)
    refine (setBracketingNumber_unanchoredBoxes_toNat_le_gpw hs hδ).trans
      ((pow_le_pow_left₀ (by positivity) h1 2).trans_eq ?_)
    rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul,
      show ((2 : ℕ) : ℝ) * (s : ℝ) = ((2 * s : ℕ) : ℝ) by push_cast; ring,
      show Real.exp ((2 * s : ℕ) : ℝ) = (Real.exp 1) ^ (2 * s) by
        rw [← Real.exp_nat_mul, mul_one],
      ← pow_mul, mul_comm s 2, mul_pow]
    ring
  have hX_gt1 : 1 < gpwConstant s ^ 2 / Real.pi * (2 : ℝ) ^ (k + 2) := by
    have hC : (1 : ℝ) ≤ gpwConstant s ^ 2 := by nlinarith [one_le_gpwConstant s]
    have h2 : (4 : ℝ) ≤ (2 : ℝ) ^ (k + 2) :=
      (show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num).trans_le (pow_le_pow_right₀ (by norm_num) (by omega))
    have hdiv : 1 < (4 : ℝ) / Real.pi :=
      (one_lt_div hpi_pos).2 (lt_trans Real.pi_lt_d2 (by norm_num))
    calc (1 : ℝ) < 1 / Real.pi * 4 := by simpa [div_eq_mul_inv, mul_comm] using hdiv
      _ ≤ gpwConstant s ^ 2 / Real.pi * (2 : ℝ) ^ (k + 2) := by gcongr
  rw [aExt_def, mul_div_cancel_left₀ _ (bSeq_pos k).ne', Int.toNat_natCast,
    exp_alpha_s_mul_log_pair (by linarith) (by positivity) hs]
  have hpart1 : (2 : ℝ) ^ (k + 1) * (4 * (gpwConstant s ^ 2 / (2 * Real.pi * (s : ℝ)))) ≤
      (gpwConstant s ^ 2 / Real.pi * (2 : ℝ) ^ (k + 2)) ^ α := by
    rw [show (2 : ℝ) ^ (k + 1) * (4 * (gpwConstant s ^ 2 / (2 * Real.pi * (s : ℝ)))) =
        (gpwConstant s ^ 2 / Real.pi * (2 : ℝ) ^ (k + 2)) / (s : ℝ) by
      rw [pow_succ (2 : ℝ) (k + 1)]; ring]
    exact (div_le_self (by linarith) hs_ge).trans
      (by simpa using Real.rpow_le_rpow_of_exponent_le hX_gt1.le hα.le)
  have hpart2 := boost_exp_factor (s := s) (m := k + 2) (c := 2) (by omega) hα
  push_cast at hpart2
  calc (2 : ℝ) ^ (k + 1) * (1 + (s : ℝ)) ^ α *
          (4 * ((setBracketingNumber (unanchoredBoxes s) δ).toNat : ℝ))
      ≤ (2 : ℝ) ^ (k + 1) * (1 + (s : ℝ)) ^ α *
          (4 * ((gpwConstant s ^ 2 / (2 * Real.pi * (s : ℝ))) *
            (Real.exp 1 * ((2 : ℝ) ^ (k + 2) + 1)) ^ (2 * s))) := by gcongr
    _ = ((2 : ℝ) ^ (k + 1) * (4 * (gpwConstant s ^ 2 / (2 * Real.pi * (s : ℝ))))) *
          ((1 + (s : ℝ)) ^ α * (Real.exp 1 * ((2 : ℝ) ^ (k + 2) + 1)) ^ (2 * s)) := by ring
    _ ≤ _ := mul_le_mul hpart1 hpart2 (by positivity) (by positivity)

/-- Dyadic bracketing cardinality bound for anchored boxes (`anchoredBoxes`) with `aStar`. -/
theorem bracketing_card_bound_anchored_star {s : ℕ} (hs : 1 ≤ s) {α : ℝ} (hα : 1 < α) (k : ℕ) :
    setBracketingNumber (anchoredBoxes s) ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) ≠ ⊤ ∧
    (2 : ℝ) ^ (k + 1) * ((1 + (s : ℝ)) ^ α) *
      (4 * ((setBracketingNumber (anchoredBoxes s)
        ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)))).toNat : ℝ)) ≤
        Real.exp (α * (s : ℝ) * (aStar (k : ℤ) s / bSeq (k : ℤ))) := by
  set δ : ℝ := (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))
  have hδ : 0 < δ := by positivity
  refine ⟨setBracketingNumber_anchoredBoxes_ne_top_of_pos s hδ, ?_⟩
  have hδ_inv : δ⁻¹ = (2 : ℝ) ^ (k + 1) := by simp only [δ, zpow_neg, inv_inv, zpow_natCast]
  have hC_pos : 0 < gpwConstant s := gpwConstant_pos s
  have hN_le : ((setBracketingNumber (anchoredBoxes s) δ).toNat : ℝ) ≤
      (gpwConstant s / Real.sqrt (2 * Real.pi * (s : ℝ))) *
        (Real.exp 1 * ((2 : ℝ) ^ (k + 1) + 1)) ^ s := by
    have h1 : gpwConstant s * ((s : ℝ) ^ s / (s.factorial : ℝ)) * (δ⁻¹ + 1) ^ s ≤
        gpwConstant s * (Real.exp (s : ℝ) / Real.sqrt (2 * Real.pi * (s : ℝ))) *
          ((2 : ℝ) ^ (k + 1) + 1) ^ s := by
      rw [hδ_inv]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_div_factorial_le_exp_div_sqrt_two_pi_mul hs) hC_pos.le)
        (by positivity)
    refine (setBracketingNumber_anchoredBoxes_toNat_le_gpw hs hδ).trans (h1.trans_eq ?_)
    rw [show Real.exp (s : ℝ) = (Real.exp 1) ^ s by rw [← Real.exp_nat_mul, mul_one], mul_pow]
    ring
  have hX_gt1 : 1 < gpwConstant s * (2 : ℝ) ^ (k + 2) * Real.sqrt (2 / Real.pi) := by
    have hC := one_le_gpwConstant s
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (k + 2) :=
      (show (2 : ℝ) = (2 : ℝ) ^ 1 by norm_num).trans_le (pow_le_pow_right₀ (by norm_num) (by omega))
    calc (1 : ℝ) < 1 * 2 * Real.sqrt (2 / Real.pi) := by
          simpa using one_lt_two_mul_sqrt_two_div_pi_local
      _ ≤ gpwConstant s * (2 : ℝ) ^ (k + 2) * Real.sqrt (2 / Real.pi) := by gcongr
  rw [aStar_def, mul_div_cancel_left₀ _ (bSeq_pos k).ne', Int.toNat_natCast]
  have hRHS := exp_alpha_s_mul_log_pair (c := 1) (α := α)
    (X := gpwConstant s * (2 : ℝ) ^ (k + 2) * Real.sqrt (2 / Real.pi))
    (Y := 2 * Real.exp 1 * ((2 : ℝ) ^ (k + 1) + 1)) (by linarith) (by positivity) hs
  simp only [one_mul] at hRHS; rw [hRHS]
  have hpart1 : (2 : ℝ) ^ (k + 1) * (4 * (gpwConstant s / Real.sqrt (2 * Real.pi * (s : ℝ)))) ≤
      (gpwConstant s * (2 : ℝ) ^ (k + 2) * Real.sqrt (2 / Real.pi)) ^ α := by
    have hle1 : (2 : ℝ) ^ (k + 1) * (4 * (gpwConstant s / Real.sqrt (2 * Real.pi * (s : ℝ)))) ≤
        gpwConstant s * (2 : ℝ) ^ (k + 2) * Real.sqrt (2 / Real.pi) := by
      rw [show (2 : ℝ) ^ (k + 1) * (4 * (gpwConstant s / Real.sqrt (2 * Real.pi * (s : ℝ)))) =
          gpwConstant s * (2 : ℝ) ^ (k + 1) * (4 / Real.sqrt (2 * Real.pi * (s : ℝ))) by ring,
        pow_succ (2 : ℝ) (k + 1)]
      calc gpwConstant s * (2 : ℝ) ^ (k + 1) * (4 / Real.sqrt (2 * Real.pi * (s : ℝ)))
          ≤ gpwConstant s * (2 : ℝ) ^ (k + 1) * (2 * Real.sqrt (2 / Real.pi)) :=
            mul_le_mul_of_nonneg_left (four_div_sqrt_two_pi_mul_le hs) (by positivity)
        _ = gpwConstant s * ((2 : ℝ) ^ (k + 1) * 2) * Real.sqrt (2 / Real.pi) := by ring
    exact hle1.trans (by simpa using Real.rpow_le_rpow_of_exponent_le hX_gt1.le hα.le)
  have hpart2 := boost_exp_factor (s := s) (m := k + 1) (c := 1) le_rfl hα
  simp only [Nat.cast_one, one_mul] at hpart2
  calc (2 : ℝ) ^ (k + 1) * (1 + (s : ℝ)) ^ α *
          (4 * ((setBracketingNumber (anchoredBoxes s) δ).toNat : ℝ))
      ≤ (2 : ℝ) ^ (k + 1) * (1 + (s : ℝ)) ^ α *
          (4 * ((gpwConstant s / Real.sqrt (2 * Real.pi * (s : ℝ))) *
            (Real.exp 1 * ((2 : ℝ) ^ (k + 1) + 1)) ^ s)) := by gcongr
    _ = ((2 : ℝ) ^ (k + 1) * (4 * (gpwConstant s / Real.sqrt (2 * Real.pi * (s : ℝ))))) *
          ((1 + (s : ℝ)) ^ α * (Real.exp 1 * ((2 : ℝ) ^ (k + 1) + 1)) ^ s) := by ring
    _ ≤ _ := mul_le_mul hpart1 hpart2 (by positivity) (by positivity)

/-- Dyadic bracketing cardinality bound for anchored boxes (`anchoredBoxes`) with `aAW`. -/
theorem bracketing_card_bound_anchored_aw {s : ℕ} (hs : 1 ≤ s) {α : ℝ} (hα : 1 < α) (k : ℕ) :
    setBracketingNumber (anchoredBoxes s) ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) ≠ ⊤ ∧
    (2 : ℝ) ^ (k + 1) * ((1 + (s : ℝ)) ^ α) *
      (4 * ((setBracketingNumber (anchoredBoxes s)
        ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)))).toNat : ℝ)) ≤
        Real.exp (α * (s : ℝ) * (aAW (k : ℤ) s / bSeq (k : ℤ))) := by
  set δ : ℝ := (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))
  have hδ : 0 < δ := by positivity
  refine ⟨setBracketingNumber_anchoredBoxes_ne_top_of_pos s hδ, ?_⟩
  have hδ_inv : δ⁻¹ = (2 : ℝ) ^ (k + 1) := by simp only [δ, zpow_neg, inv_inv, zpow_natCast]
  have hs_ge : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hN_le : ((setBracketingNumber (anchoredBoxes s) δ).toNat : ℝ) ≤
      (1 / Real.sqrt (2 * Real.pi * (s : ℝ))) *
        (Real.exp 1 * ((2 : ℝ) ^ (k + 1) + 1)) ^ s := by
    refine (setBracketingNumber_anchoredBoxes_toNat_le_exp_stirling hs hδ).trans_eq ?_
    rw [hδ_inv, show Real.exp (s : ℝ) = (Real.exp 1) ^ s by rw [← Real.exp_nat_mul, mul_one],
      mul_pow]
    ring
  have hX_gt1 : 1 < (2 : ℝ) ^ (k + 1) * Real.sqrt (2 / Real.pi) := by
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (k + 1) :=
      (show (2 : ℝ) = (2 : ℝ) ^ 1 by norm_num).trans_le (pow_le_pow_right₀ (by norm_num) (by omega))
    exact one_lt_two_mul_sqrt_two_div_pi_local.trans_le (by gcongr)
  rw [aAW_def, mul_div_cancel_left₀ _ (bSeq_pos k).ne', Int.toNat_natCast]
  have hRHS := exp_alpha_s_mul_log_pair (c := 1) (α := α)
    (X := (2 : ℝ) ^ (k + 1) * Real.sqrt (2 / Real.pi))
    (Y := 4 * Real.exp 1 * ((2 : ℝ) ^ (k + 1) + 1)) (by linarith) (by positivity) hs
  simp only [one_mul] at hRHS; rw [hRHS]
  have h2_le : (2 : ℝ) ≤ (2 : ℝ) ^ (α * (s : ℝ)) := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by nlinarith : (1 : ℝ) ≤ α * (s : ℝ))
  have hpart1 : (2 : ℝ) ^ (k + 1) * (4 * (1 / Real.sqrt (2 * Real.pi * (s : ℝ)))) ≤
      (2 : ℝ) ^ (α * (s : ℝ)) * ((2 : ℝ) ^ (k + 1) * Real.sqrt (2 / Real.pi)) ^ α := by
    have hle1 : (2 : ℝ) ^ (k + 1) * (4 * (1 / Real.sqrt (2 * Real.pi * (s : ℝ)))) ≤
        2 * ((2 : ℝ) ^ (k + 1) * Real.sqrt (2 / Real.pi)) := by
      rw [show (2 : ℝ) ^ (k + 1) * (4 * (1 / Real.sqrt (2 * Real.pi * (s : ℝ)))) =
          (2 : ℝ) ^ (k + 1) * (4 / Real.sqrt (2 * Real.pi * (s : ℝ))) by ring]
      calc (2 : ℝ) ^ (k + 1) * (4 / Real.sqrt (2 * Real.pi * (s : ℝ)))
          ≤ (2 : ℝ) ^ (k + 1) * (2 * Real.sqrt (2 / Real.pi)) :=
            mul_le_mul_of_nonneg_left (four_div_sqrt_two_pi_mul_le hs) (by positivity)
        _ = 2 * ((2 : ℝ) ^ (k + 1) * Real.sqrt (2 / Real.pi)) := by ring
    exact hle1.trans (mul_le_mul h2_le
      (by simpa using Real.rpow_le_rpow_of_exponent_le hX_gt1.le hα.le) (by linarith)
      (by positivity))
  have hpart2 :
      (2 : ℝ) ^ (α * (s : ℝ)) * ((1 + (s : ℝ)) ^ α * (Real.exp 1 * ((2 : ℝ) ^ (k + 1) + 1)) ^ s) ≤
        (4 * Real.exp 1 * ((2 : ℝ) ^ (k + 1) + 1)) ^ (α * (s : ℝ)) := by
    have hb := boost_exp_factor (s := s) (m := k + 1) (c := 1) le_rfl hα
    simp only [Nat.cast_one, one_mul] at hb
    calc (2 : ℝ) ^ (α * (s : ℝ)) *
            ((1 + (s : ℝ)) ^ α * (Real.exp 1 * ((2 : ℝ) ^ (k + 1) + 1)) ^ s)
        ≤ (2 : ℝ) ^ (α * (s : ℝ)) * (2 * Real.exp 1 * ((2 : ℝ) ^ (k + 1) + 1)) ^ (α * (s : ℝ)) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
      _ = (4 * Real.exp 1 * ((2 : ℝ) ^ (k + 1) + 1)) ^ (α * (s : ℝ)) := by
          rw [← Real.mul_rpow (by norm_num) (by positivity)]; congr 1; ring
  calc (2 : ℝ) ^ (k + 1) * (1 + (s : ℝ)) ^ α *
          (4 * ((setBracketingNumber (anchoredBoxes s) δ).toNat : ℝ))
      ≤ (2 : ℝ) ^ (k + 1) * (1 + (s : ℝ)) ^ α *
          (4 * ((1 / Real.sqrt (2 * Real.pi * (s : ℝ))) *
            (Real.exp 1 * ((2 : ℝ) ^ (k + 1) + 1)) ^ s)) := by gcongr
    _ = ((2 : ℝ) ^ (k + 1) * (4 * (1 / Real.sqrt (2 * Real.pi * (s : ℝ))))) *
          ((1 + (s : ℝ)) ^ α * (Real.exp 1 * ((2 : ℝ) ^ (k + 1) + 1)) ^ s) := by ring
    _ ≤ ((2 : ℝ) ^ (α * (s : ℝ)) * ((2 : ℝ) ^ (k + 1) * Real.sqrt (2 / Real.pi)) ^ α) *
          ((1 + (s : ℝ)) ^ α * (Real.exp 1 * ((2 : ℝ) ^ (k + 1) + 1)) ^ s) :=
        mul_le_mul_of_nonneg_right hpart1 (by positivity)
    _ = ((2 : ℝ) ^ (k + 1) * Real.sqrt (2 / Real.pi)) ^ α *
          ((2 : ℝ) ^ (α * (s : ℝ)) *
            ((1 + (s : ℝ)) ^ α * (Real.exp 1 * ((2 : ℝ) ^ (k + 1) + 1)) ^ s)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hpart2 (by positivity)

/-! ### 2. Exact Probability Bounds for Extreme, Star, and Aistleitner–Weimar Discrepancy -/

/-- Exact simultaneous extreme discrepancy bound (in terms of `constAExt` and `constB`) for an
i.i.d. uniform double-infinite random matrix. -/
theorem prob_extremeDiscrepancy_bound {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → ℕ → Ω → ℝ} {P : Measure Ω} (hX : IsDoubleInfiniteUniform X P)
    {α β : ℝ} (hα : 1 < α) (hβ : 1 < β) :
    1 - (realZeta α - 1) * (realZeta β - 1) <
      P.real {ω | ∀ s, 1 ≤ s → ∀ N, 2 ≤ N →
        extremeDiscrepancy (prefixMatrix X N s ω) ≤
          Real.sqrt (α * constAExt s + β * constB * (Real.log (log2 (N : ℝ)) / (s : ℝ))) *
            Real.sqrt ((s : ℝ) / (N : ℝ))} := by
  simpa only [extremeDiscrepancy_def] using
    prob_discrepancy_family_bound hX unanchoredBoxes (fun s k ↦ aExt k s) constAExt hα hβ
      (fun _ _ _ hB ↦ measurableSet_of_mem_unanchoredBoxes hB)
      (fun _ _ _ hB ↦ subset_closedUnitCube_of_mem_unanchoredBoxes hB)
      (fun _ hs k ↦ aExt_pos k hs) (fun s _ ↦ aExt_neg_one s)
      (fun _ hs ↦ aExt_antitone_nat hs) (fun s _ ↦ summable_sqrt_aExt s)
      (fun s _ ↦ constAExt_def s) (fun _ hs ↦ eight_mul_aExt_neg_one_le_constAExt hs)
      (fun _ hs ↦ three_le_constAExt hs) (fun _ hs k ↦ bracketing_card_bound_unanchored hs hα k)

/-- Exact simultaneous star discrepancy bound (in terms of `constAStar` and `constB`) for an
i.i.d. uniform double-infinite random matrix. -/
theorem prob_starDiscrepancy_bound {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → ℕ → Ω → ℝ} {P : Measure Ω} (hX : IsDoubleInfiniteUniform X P)
    {α β : ℝ} (hα : 1 < α) (hβ : 1 < β) :
    1 - (realZeta α - 1) * (realZeta β - 1) <
      P.real {ω | ∀ s, 1 ≤ s → ∀ N, 2 ≤ N →
        starDiscrepancy (prefixMatrix X N s ω) ≤
          Real.sqrt (α * constAStar s + β * constB * (Real.log (log2 (N : ℝ)) / (s : ℝ))) *
            Real.sqrt ((s : ℝ) / (N : ℝ))} := by
  simpa only [starDiscrepancy_def] using
    prob_discrepancy_family_bound hX anchoredBoxes (fun s k ↦ aStar k s) constAStar hα hβ
      (fun _ _ _ hB ↦ measurableSet_of_mem_anchoredBoxes hB)
      (fun _ _ _ hB ↦ subset_closedUnitCube_of_mem_anchoredBoxes hB)
      (fun _ hs k ↦ aStar_pos k hs) (fun s _ ↦ aStar_neg_one s)
      (fun _ hs ↦ aStar_antitone_nat hs) (fun s _ ↦ summable_sqrt_aStar s)
      (fun s _ ↦ constAStar_def s) (fun _ hs ↦ eight_mul_aStar_neg_one_le_constAStar hs)
      (fun _ hs ↦ three_le_constAStar hs) (fun _ hs k ↦ bracketing_card_bound_anchored_star hs hα k)

/-- Exact simultaneous star discrepancy bound (in terms of `constAAW` and `constB`) corresponding
to the Aistleitner–Weimar scheme. -/
theorem prob_starDiscrepancy_aw_bound {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → ℕ → Ω → ℝ} {P : Measure Ω} (hX : IsDoubleInfiniteUniform X P)
    {α β : ℝ} (hα : 1 < α) (hβ : 1 < β) :
    1 - (realZeta α - 1) * (realZeta β - 1) <
      P.real {ω | ∀ s, 1 ≤ s → ∀ N, 2 ≤ N →
        starDiscrepancy (prefixMatrix X N s ω) ≤
          Real.sqrt (α * constAAW s + β * constB * (Real.log (log2 (N : ℝ)) / (s : ℝ))) *
            Real.sqrt ((s : ℝ) / (N : ℝ))} := by
  simpa only [starDiscrepancy_def] using
    prob_discrepancy_family_bound hX anchoredBoxes (fun s k ↦ aAW k s) constAAW hα hβ
      (fun _ _ _ hB ↦ measurableSet_of_mem_anchoredBoxes hB)
      (fun _ _ _ hB ↦ subset_closedUnitCube_of_mem_anchoredBoxes hB)
      (fun _ hs k ↦ aAW_pos k hs) (fun s _ ↦ aAW_neg_one s)
      (fun _ hs ↦ aAW_antitone_nat hs) (fun s _ ↦ summable_sqrt_aAW s)
      (fun s _ ↦ constAAW_def s) (fun _ hs ↦ eight_mul_aAW_neg_one_le_constAAW hs)
      (fun _ hs ↦ three_le_constAAW hs) (fun _ hs k ↦ bracketing_card_bound_anchored_aw hs hα k)

/-- Diagonal (`α = β`) form of `prob_starDiscrepancy_aw_bound`, factoring out `√α` as in the
Aistleitner–Weimar formulation. -/
theorem prob_starDiscrepancy_aw_diag_bound {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → ℕ → Ω → ℝ} {P : Measure Ω} (hX : IsDoubleInfiniteUniform X P)
    {α : ℝ} (hα : 1 < α) :
    1 - (realZeta α - 1) ^ 2 <
      P.real {ω | ∀ s, 1 ≤ s → ∀ N, 2 ≤ N →
        starDiscrepancy (prefixMatrix X N s ω) ≤
          Real.sqrt α *
            Real.sqrt (constAAW s + constB * (Real.log (log2 (N : ℝ)) / (s : ℝ))) *
            Real.sqrt ((s : ℝ) / (N : ℝ))} := by
  have h := prob_starDiscrepancy_aw_bound hX hα hα
  rw [← sq] at h
  refine h.trans_eq (congrArg P.real ?_)
  ext ω
  refine forall_congr' fun s ↦ forall_congr' fun _ ↦
    forall_congr' fun N ↦ forall_congr' fun _ ↦ ?_
  have harg : α * constAAW s + α * constB * (Real.log (log2 (N : ℝ)) / (s : ℝ)) =
      α * (constAAW s + constB * (Real.log (log2 (N : ℝ)) / (s : ℝ))) := by ring
  rw [harg, Real.sqrt_mul (by linarith)]

end Papers.arxiv_2305_04686
