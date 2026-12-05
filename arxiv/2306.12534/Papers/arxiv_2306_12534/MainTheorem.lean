module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Chen, Binghui Peng, "Memory-Query
   Tradeoffs for Randomized Convex Optimization", arXiv:2306.12534v1,
   https://arxiv.org/abs/2306.12534v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_12534.Defs

import Papers.arxiv_2306_12534.COVGTheorem
import Papers.arxiv_2306_12534.HardInstance
import Papers.arxiv_2306_12534.Reduction

/-!
# Main Theorem: Memory-Query Tradeoff for Randomized Convex Optimization (Theorem 1.1)

This module proves Theorem 1.1 (`theo:main`, `main.tex:269-272`) of Xi Chen and Binghui Peng,
*Memory-Query Tradeoffs for Randomized Convex Optimization* (`arXiv:2306.12534`), unconditionally
under standard Lean axioms by combining Lemma 3.1 (`reduction_to_covg`) with Theorem 4.1
(`covg_lower_bound_of_le`), together with non-degenerate joint-hypothesis witnesses:

- `memory_query_tradeoff` (`main.tex:269-272`): for every `δ ∈ (0, 1)` and `C > 0`, any randomized
  `S`-bit, `T`-query first-order convex optimization algorithm with `S ≤ C * d^(2 - δ)` finding an
  `exp(-(log d)^5)`-optimal point of every `d`-dimensional `1`-Lipschitz convex function on
  `unitBall d` with probability at least `2 / 3` requires
  `T ≥ d^(1 + δ / 6) * exp(-2 * log d / log (log d))` for all sufficiently large `d`.
- `memory_query_tradeoff_o1`: explicit `d^(1 + δ / 6 - η)` (`-o(1)` exponent) corollary for every
  `η > 0`.
- `exists_nontrivial_randConvexOptAlg` and `exists_nontrivial_hardInstance`: joint non-vacuity
  witnesses for `RandConvexOptAlg` and `ValidFirstOrderInstance`.
-/

public section

noncomputable section

open Filter ProbabilityTheory Real Set
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2306_12534

/-! ### 1. Factored Parameter Helpers for Theorem 1.1 -/

private lemma tradeoff_asymptotic_thresholds {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (d_covg : ℕ) :
    ∀ᶠ d : ℕ in atTop,
      d_covg ≤ d ∧
      100 ≤ d ∧
      100 ≤ Real.log (d : ℝ) ∧
      20 * Real.log (d : ℝ) ≤ Real.sqrt (d : ℝ) ∧
      12 * (Real.log (d : ℝ)) ^ 3 < (d : ℝ) ^ (δ / 6) ∧
      4 * (Real.log (d : ℝ)) ^ 2 < (d : ℝ) ^ (1 / 2 - δ / 12) ∧
      10 * (Real.log (d : ℝ)) ^ 2 < (d : ℝ) ^ (3 / 2 - δ / 12) ∧
      2 * Real.log (d : ℝ) ≤ (Real.log (d : ℝ)) ^ 5 ∧
      d ^ 2 + 2 ≤ 2 ^ d ∧
      160 * (Real.log (d : ℝ)) ^ 3 <
        Real.exp (Real.log (d : ℝ) / Real.log (Real.log (d : ℝ))) ∧
      20 * Real.exp (Real.log (d : ℝ) / Real.log (Real.log (d : ℝ))) < (d : ℝ) ∧
      2000 * (d : ℝ) ^ 3 < Real.exp ((d : ℝ) ^ (1 - δ / 2) * (Real.log (d : ℝ)) ^ 2 / 2) ∧
      2000 * (d : ℝ) ^ 2 < Real.exp ((Real.log (d : ℝ)) ^ 2 / 51200) := by
  have h1d2 : 0 < 1 - δ / 2 := by linarith
  have hδ6 : 0 < δ / 6 := by linarith
  have h1712 : 0 < 3 / 2 - δ / 12 := by linarith
  have h_d := eventually_ge_atTop (max d_covg 100)
  have h_log : ∀ᶠ d : ℕ in atTop, 100 ≤ Real.log (d : ℝ) :=
    (eventually_log_gt 100).mono fun _ h => h.le
  have h_p1 : ∀ᶠ d : ℕ in atTop, 20 * Real.log (d : ℝ) ≤ Real.sqrt (d : ℝ) := by
    filter_upwards [eventually_log_pow_lt_rpow (by norm_num : (0 : ℝ) < 1 / 2) 1 20,
      eventually_ge_atTop 1] with d h _
    rw [Real.sqrt_eq_rpow]
    simpa using h.le
  have h_N := eventually_log_pow_lt_rpow hδ6 3 12
  have h_p2 := eventually_log_pow_lt_rpow (by linarith : 0 < 1 / 2 - δ / 12) 2 4
  have h_gap := eventually_log_pow_lt_rpow h1712 2 10
  have h_d2pow : ∀ᶠ d : ℕ in atTop, d ^ 2 + 2 ≤ 2 ^ d := by
    filter_upwards [eventually_ge_atTop 10] with d hd10
    have h1 : ∀ m : ℕ, 10 ≤ m → m ^ 2 + 2 ≤ 2 ^ m := by
      intro m hm
      induction m with
      | zero => omega
      | succ m ih =>
          by_cases hm10 : 10 ≤ m
          · have hprev := ih hm10
            have : (m + 1) ^ 2 + 2 ≤ 2 * (m ^ 2 + 2) := by nlinarith
            calc
              (m + 1) ^ 2 + 2 ≤ 2 * (m ^ 2 + 2) := this
              _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 hprev
              _ = 2 ^ (m + 1) := by rw [pow_succ']
          · have : m = 9 := by omega
            subst this; norm_num
    exact h1 d hd10
  have h_nΔ := eventually_polylog_lt_Delta 3 160
  have h_20Δ : ∀ᶠ d : ℕ in atTop,
      20 * Real.exp (Real.log (d : ℝ) / Real.log (Real.log (d : ℝ))) < (d : ℝ) := by
    filter_upwards [eventually_Delta_lt_rpow (by norm_num : (0 : ℝ) < 1 / 2),
      eventually_log_pow_lt_rpow (by norm_num : (0 : ℝ) < 1 / 2) 0 20,
      eventually_ge_atTop 1] with d hΔ h20 hd1
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd1
    have h20' : (20 : ℝ) < (d : ℝ) ^ (1 / 2 : ℝ) := by simpa using h20
    calc
      20 * Real.exp (Real.log (d : ℝ) / Real.log (Real.log (d : ℝ)))
          < (d : ℝ) ^ (1 / 2 : ℝ) * (d : ℝ) ^ (1 / 2 : ℝ) :=
            mul_lt_mul'' h20' hΔ (by norm_num) (Real.exp_nonneg _)
      _ = (d : ℝ) := by rw [← Real.rpow_add hd_pos]; norm_num
  have h_e2 : ∀ᶠ d : ℕ in atTop,
      2000 * (d : ℝ) ^ 2 < Real.exp ((Real.log (d : ℝ)) ^ 2 / 51200) := by
    filter_upwards [eventually_log_gt 200000] with d hlg
    have hd_pos : (0 : ℝ) < d := by
      by_contra h
      have hd0 : d = 0 := by exact_mod_cast le_antisymm (not_lt.mp h) (Nat.cast_nonneg d)
      simp [hd0] at hlg; linarith
    have h2000 : (2000 : ℝ) ≤ Real.exp 11 := by
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h11 := pow_le_pow_left₀ (by norm_num) h2e 11
      rw [← Real.exp_nat_mul] at h11
      norm_num at h11; linarith
    have hd2 : (d : ℝ) ^ 2 = Real.exp (2 * Real.log (d : ℝ)) := by
      rw [show (2 : ℝ) * Real.log (d : ℝ) = ((2 : ℕ) : ℝ) * Real.log (d : ℝ) by norm_num,
        Real.exp_nat_mul, Real.exp_log hd_pos]
    calc
      2000 * (d : ℝ) ^ 2 ≤ Real.exp 11 * Real.exp (2 * Real.log (d : ℝ)) := by
        rw [hd2]; exact mul_le_mul_of_nonneg_right h2000 (Real.exp_nonneg _)
      _ = Real.exp (11 + 2 * Real.log (d : ℝ)) := (Real.exp_add _ _).symm
      _ < Real.exp ((Real.log (d : ℝ)) ^ 2 / 51200) := by
            refine Real.exp_lt_exp.mpr ?_
            nlinarith
  have h_e1 : ∀ᶠ d : ℕ in atTop,
      2000 * (d : ℝ) ^ 3 < Real.exp ((d : ℝ) ^ (1 - δ / 2) * (Real.log (d : ℝ)) ^ 2 / 2) := by
    filter_upwards [eventually_log_pow_lt_rpow h1d2 0 100, eventually_log_gt 10] with d h100 hlg
    have hd_pos : (0 : ℝ) < d := by
      by_contra h
      have hd0 : d = 0 := by exact_mod_cast le_antisymm (not_lt.mp h) (Nat.cast_nonneg d)
      simp [hd0] at hlg; linarith
    have h100' : (100 : ℝ) < (d : ℝ) ^ (1 - δ / 2) := by simpa using h100
    have h2000 : (2000 : ℝ) ≤ Real.exp 11 := by
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h11 := pow_le_pow_left₀ (by norm_num) h2e 11
      rw [← Real.exp_nat_mul] at h11
      norm_num at h11; linarith
    have hd3 : (d : ℝ) ^ 3 = Real.exp (3 * Real.log (d : ℝ)) := by
      rw [show (3 : ℝ) * Real.log (d : ℝ) = ((3 : ℕ) : ℝ) * Real.log (d : ℝ) by norm_num,
        Real.exp_nat_mul, Real.exp_log hd_pos]
    calc
      2000 * (d : ℝ) ^ 3 ≤ Real.exp 11 * Real.exp (3 * Real.log (d : ℝ)) := by
        rw [hd3]; exact mul_le_mul_of_nonneg_right h2000 (Real.exp_nonneg _)
      _ = Real.exp (11 + 3 * Real.log (d : ℝ)) := (Real.exp_add _ _).symm
      _ < Real.exp ((d : ℝ) ^ (1 - δ / 2) * (Real.log (d : ℝ)) ^ 2 / 2) := by
            refine Real.exp_lt_exp.mpr ?_
            nlinarith
  filter_upwards [h_d, h_log, h_p1, h_N, h_p2, h_gap, h_d2pow, h_nΔ, h_20Δ, h_e1, h_e2] with
    d hd hlog hp1 hN hp2 hgap hd2p hnΔ h20Δ he1 he2
  refine ⟨le_trans (le_max_left _ _) hd, le_trans (le_max_right _ _) hd, hlog, hp1, hN, hp2,
    hgap, ?_, hd2p, hnΔ, h20Δ, he1, he2⟩
  have h4 : (100 : ℝ) ^ 4 ≤ (Real.log (d : ℝ)) ^ 4 := pow_le_pow_left₀ (by norm_num) hlog 4
  have h5 : (Real.log (d : ℝ)) ^ 5 = Real.log (d : ℝ) * (Real.log (d : ℝ)) ^ 4 := by ring
  rw [h5]; nlinarith

private lemma tradeoff_hgap {d N : ℕ} {δ s L : ℝ}
    (hd100 : 100 ≤ d) (hlog100 : 100 ≤ Real.log (d : ℝ))
    (hs_eq : s = (d : ℝ) ^ (1 - δ / 2) * (Real.log (d : ℝ)) ^ 2)
    (hL_eq : L = ((d : ℝ) ^ 2)⁻¹ * Real.exp ((Real.log (d : ℝ)) ^ 5))
    (hL_ge1 : 1 ≤ L) (hN6 : 6 ≤ N)
    (hN_le : (N : ℝ) ≤ (d : ℝ) ^ (δ / 6) / (Real.log (d : ℝ)) ^ 3)
    (hN_big : 12 * (Real.log (d : ℝ)) ^ 3 < (d : ℝ) ^ (δ / 6))
    (hgap_big : 10 * (Real.log (d : ℝ)) ^ 2 < (d : ℝ) ^ (3 / 2 - δ / 12)) :
    Real.exp (-((Real.log (d : ℝ)) ^ 5)) <
      (Real.sqrt (d : ℝ) * L)⁻¹ *
        ((Real.sqrt (N : ℝ) * (Real.log (d : ℝ)) ^ 2)⁻¹ -
          ((N : ℝ) + 1 / 4) * (4 * Real.sqrt (s / (d : ℝ)))) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hsqrt_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
  have hlog_pos : 0 < Real.log (d : ℝ) := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hsqrt_sd : Real.sqrt (s / (d : ℝ)) = (d : ℝ) ^ (-(δ / 4)) * Real.log (d : ℝ) := by
    have h1 : s / (d : ℝ) = (d : ℝ) ^ (-(δ / 2)) * (Real.log (d : ℝ)) ^ 2 := by
      rw [hs_eq, mul_div_right_comm, ← Real.rpow_sub_one hd_pos.ne']
      congr 2; ring
    rw [h1, Real.sqrt_mul (by positivity), Real.sqrt_sq hlog_pos.le, Real.sqrt_eq_rpow,
      ← Real.rpow_mul hd_pos.le]
    congr 2; ring
  have hterm_small : ((N : ℝ) + 1 / 4) * (4 * Real.sqrt (s / (d : ℝ))) ≤
      5 * (d : ℝ) ^ (-(δ / 12)) / (Real.log (d : ℝ)) ^ 2 := by
    have hN14 :
        (N : ℝ) + 1 / 4 ≤ (5 / 4 : ℝ) * ((d : ℝ) ^ (δ / 6) / (Real.log (d : ℝ)) ^ 3) := by
      have h1 : (1 : ℝ) ≤ (d : ℝ) ^ (δ / 6) / (Real.log (d : ℝ)) ^ 3 := by
        rw [one_le_div (by positivity)]
        linarith [hN_big, pow_nonneg hlog_pos.le 3]
      linarith
    have hpow : (d : ℝ) ^ (δ / 6) * (d : ℝ) ^ (-(δ / 4)) = (d : ℝ) ^ (-(δ / 12)) := by
      rw [← Real.rpow_add hd_pos]; congr 1; ring
    rw [hsqrt_sd]
    calc
      ((N : ℝ) + 1 / 4) * (4 * ((d : ℝ) ^ (-(δ / 4)) * Real.log (d : ℝ)))
          ≤ ((5 / 4 : ℝ) * ((d : ℝ) ^ (δ / 6) / (Real.log (d : ℝ)) ^ 3)) *
              (4 * ((d : ℝ) ^ (-(δ / 4)) * Real.log (d : ℝ))) :=
            mul_le_mul_of_nonneg_right hN14 (by positivity)
      _ = 5 * ((d : ℝ) ^ (δ / 6) * (d : ℝ) ^ (-(δ / 4))) / (Real.log (d : ℝ)) ^ 2 := by
            field_simp [hlog_pos.ne']
      _ = 5 * (d : ℝ) ^ (-(δ / 12)) / (Real.log (d : ℝ)) ^ 2 := by rw [hpow]
  have hterm_main : (d : ℝ) ^ (-(δ / 12)) / (Real.log (d : ℝ)) ^ 2 * Real.log (d : ℝ) ≤
      (Real.sqrt (N : ℝ) * (Real.log (d : ℝ)) ^ 2)⁻¹ := by
    have hsqN_le : Real.sqrt (N : ℝ) ≤ (d : ℝ) ^ (δ / 12) / Real.log (d : ℝ) := by
      have h1 : (N : ℝ) ≤ (d : ℝ) ^ (δ / 6) / (Real.log (d : ℝ)) ^ 2 := by
        refine hN_le.trans ?_
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h3 : (Real.log (d : ℝ)) ^ 3 = (Real.log (d : ℝ)) ^ 2 * Real.log (d : ℝ) := by ring
        rw [h3]
        exact mul_le_mul_of_nonneg_left
          (le_mul_of_one_le_right (sq_nonneg _) (by linarith)) (Real.rpow_nonneg hd_pos.le _)
      calc
        Real.sqrt (N : ℝ) ≤ Real.sqrt ((d : ℝ) ^ (δ / 6) / (Real.log (d : ℝ)) ^ 2) :=
          Real.sqrt_le_sqrt h1
        _ = (d : ℝ) ^ (δ / 12) / Real.log (d : ℝ) := by
              rw [Real.sqrt_div (by positivity), Real.sqrt_sq hlog_pos.le, Real.sqrt_eq_rpow,
                ← Real.rpow_mul hd_pos.le]
              congr 2; ring
    have hprod_le : Real.sqrt (N : ℝ) * (Real.log (d : ℝ)) ^ 2 ≤
        (d : ℝ) ^ (δ / 12) * Real.log (d : ℝ) := by
      calc
        Real.sqrt (N : ℝ) * (Real.log (d : ℝ)) ^ 2
            ≤ ((d : ℝ) ^ (δ / 12) / Real.log (d : ℝ)) * (Real.log (d : ℝ)) ^ 2 :=
              mul_le_mul_of_nonneg_right hsqN_le (by positivity)
        _ = (d : ℝ) ^ (δ / 12) * Real.log (d : ℝ) := by field_simp [hlog_pos.ne']
    have hinv := inv_anti₀ (by positivity) hprod_le
    have hrew : ((d : ℝ) ^ (δ / 12) * Real.log (d : ℝ))⁻¹ =
        (d : ℝ) ^ (-(δ / 12)) / (Real.log (d : ℝ)) ^ 2 * Real.log (d : ℝ) := by
      rw [Real.rpow_neg hd_pos.le]
      field_simp [hlog_pos.ne', (Real.rpow_pos_of_pos hd_pos _).ne']
    linarith
  have hdiff_ge : (d : ℝ) ^ (-(δ / 12)) / (Real.log (d : ℝ)) ^ 2 ≤
      (Real.sqrt (N : ℝ) * (Real.log (d : ℝ)) ^ 2)⁻¹ -
        ((N : ℝ) + 1 / 4) * (4 * Real.sqrt (s / (d : ℝ))) := by
    rw [mul_div_assoc] at hterm_small
    have hnn : 0 ≤ (d : ℝ) ^ (-(δ / 12)) / (Real.log (d : ℝ)) ^ 2 := by positivity
    have h6 : 6 * ((d : ℝ) ^ (-(δ / 12)) / (Real.log (d : ℝ)) ^ 2) ≤
        (d : ℝ) ^ (-(δ / 12)) / (Real.log (d : ℝ)) ^ 2 * Real.log (d : ℝ) := by
      nlinarith
    linarith
  have hlhs_eq : Real.sqrt (d : ℝ) * L * Real.exp (-((Real.log (d : ℝ)) ^ 5)) =
      (d : ℝ) ^ (-(3 / 2 : ℝ)) := by
    rw [hL_eq]
    have hexp1 :
        Real.exp ((Real.log (d : ℝ)) ^ 5) * Real.exp (-((Real.log (d : ℝ)) ^ 5)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hrew : Real.sqrt (d : ℝ) * (((d : ℝ) ^ 2)⁻¹ * Real.exp ((Real.log (d : ℝ)) ^ 5)) *
        Real.exp (-((Real.log (d : ℝ)) ^ 5)) =
        Real.sqrt (d : ℝ) * ((d : ℝ) ^ 2)⁻¹ := by
      calc
        Real.sqrt (d : ℝ) * (((d : ℝ) ^ 2)⁻¹ * Real.exp ((Real.log (d : ℝ)) ^ 5)) *
            Real.exp (-((Real.log (d : ℝ)) ^ 5))
            = Real.sqrt (d : ℝ) * ((d : ℝ) ^ 2)⁻¹ *
                (Real.exp ((Real.log (d : ℝ)) ^ 5) * Real.exp (-((Real.log (d : ℝ)) ^ 5))) := by
              ring
        _ = Real.sqrt (d : ℝ) * ((d : ℝ) ^ 2)⁻¹ := by rw [hexp1, mul_one]
    rw [hrew, Real.sqrt_eq_rpow, ← Real.rpow_ofNat (d : ℝ) 2, ← Real.rpow_neg hd_pos.le,
      ← Real.rpow_add hd_pos]
    congr 1; norm_num
  have hlt_inner :
      (d : ℝ) ^ (-(3 / 2 : ℝ)) < (d : ℝ) ^ (-(δ / 12)) / (Real.log (d : ℝ)) ^ 2 := by
    rw [lt_div_iff₀ (by positivity)]
    have hpow : (d : ℝ) ^ (-(3 / 2 : ℝ)) * (d : ℝ) ^ (3 / 2 - δ / 12) = (d : ℝ) ^ (-(δ / 12)) := by
      rw [← Real.rpow_add hd_pos]; congr 1; ring
    rw [← hpow]
    have : (Real.log (d : ℝ)) ^ 2 < (d : ℝ) ^ (3 / 2 - δ / 12) := by
      linarith [sq_nonneg (Real.log (d : ℝ))]
    exact mul_lt_mul_of_pos_left this (Real.rpow_pos_of_pos hd_pos _)
  have hscale_pos : 0 < Real.sqrt (d : ℝ) * L := mul_pos hsqrt_pos (by linarith)
  rw [← mul_lt_mul_iff_right₀ hscale_pos, ← mul_assoc, mul_inv_cancel₀ hscale_pos.ne', one_mul]
  linarith

private lemma tradeoff_herr {d T N : ℕ} {s : ℝ}
    (hd100 : 100 ≤ d) (hlog100 : 100 ≤ Real.log (d : ℝ))
    (hp1_mul : 20 * Real.log (d : ℝ) ≤ Real.sqrt (d : ℝ))
    (hs_pos : 0 ≤ s) (hN_le_d : (N : ℝ) ≤ (d : ℝ)) (hT_le_d2 : T ≤ d ^ 2)
    (he1 : 2000 * (d : ℝ) ^ 3 < Real.exp (s / 2))
    (he2 : 2000 * (d : ℝ) ^ 2 < Real.exp ((Real.log (d : ℝ)) ^ 2 / 51200)) :
    ((T + 1 : ℕ) : ℝ) * (N : ℝ) *
        (2 * Real.exp (-((d : ℝ) * (Real.sqrt (s / (d : ℝ))) ^ 2 / 2))) +
      ((N : ℝ) * (2 * Real.exp (-(1 / 3200 : ℝ) *
          min ((Real.log (d : ℝ)) ^ 2 / 16) (Real.sqrt (d : ℝ) * Real.log (d : ℝ) / 4)) +
        2 * (d : ℝ) * Real.exp (-((Real.log (d : ℝ)) ^ 2 / 2)) +
        2 * Real.exp (-((Real.log (d : ℝ)) ^ 2 / 2))) +
      2 * (d : ℝ) * Real.exp (-((Real.log (d : ℝ)) ^ 2 / 2))) ≤ 1 / 200 := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hlog_pos : 0 < Real.log (d : ℝ) := by linarith
  have hsd : (d : ℝ) * (Real.sqrt (s / (d : ℝ))) ^ 2 / 2 = s / 2 := by
    rw [Real.sq_sqrt (by positivity)]; field_simp [hd_pos.ne']
  rw [hsd]
  have hp1 : ((T + 1 : ℕ) : ℝ) * (N : ℝ) * (2 * Real.exp (-(s / 2))) ≤ 1 / 500 := by
    have hTN : ((T + 1 : ℕ) : ℝ) * (N : ℝ) * 2 ≤ 4 * (d : ℝ) ^ 3 := by
      have hT1 : ((T + 1 : ℕ) : ℝ) ≤ 2 * (d : ℝ) ^ 2 := by
        have : (T : ℝ) ≤ (d : ℝ) ^ 2 := by exact_mod_cast hT_le_d2
        have : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by
          have : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
          nlinarith
        push_cast; linarith
      nlinarith
    rw [Real.exp_neg]
    have hinv : (Real.exp (s / 2))⁻¹ ≤ (2000 * (d : ℝ) ^ 3)⁻¹ :=
      inv_anti₀ (by positivity) he1.le
    calc
      ((T + 1 : ℕ) : ℝ) * (N : ℝ) * (2 * (Real.exp (s / 2))⁻¹)
          = (((T + 1 : ℕ) : ℝ) * (N : ℝ) * 2) * (Real.exp (s / 2))⁻¹ := by ring
      _ ≤ (4 * (d : ℝ) ^ 3) * (2000 * (d : ℝ) ^ 3)⁻¹ :=
            mul_le_mul hTN hinv (by positivity) (by positivity)
      _ = 1 / 500 := by field_simp [hd_pos.ne']; norm_num
  have hmin_eq : min ((Real.log (d : ℝ)) ^ 2 / 16) (Real.sqrt (d : ℝ) * Real.log (d : ℝ) / 4) =
      (Real.log (d : ℝ)) ^ 2 / 16 := by
    refine min_eq_left ?_
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 16) (by norm_num : (0 : ℝ) < 4)]
    nlinarith
  rw [hmin_eq]
  have hexp_le : Real.exp (-((Real.log (d : ℝ)) ^ 2 / 2)) ≤
      Real.exp (-((Real.log (d : ℝ)) ^ 2 / 51200)) :=
    Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (Real.log (d : ℝ))])
  have hexp_51200 : Real.exp (-(1 / 3200 : ℝ) * ((Real.log (d : ℝ)) ^ 2 / 16)) =
      Real.exp (-((Real.log (d : ℝ)) ^ 2 / 51200)) := by congr 1; ring
  rw [hexp_51200]
  have hbase_e : Real.exp (-((Real.log (d : ℝ)) ^ 2 / 51200)) ≤ (2000 * (d : ℝ) ^ 2)⁻¹ := by
    rw [Real.exp_neg]; exact inv_anti₀ (by positivity) he2.le
  have hp2 : (N : ℝ) * (2 * Real.exp (-((Real.log (d : ℝ)) ^ 2 / 51200)) +
        2 * (d : ℝ) * Real.exp (-((Real.log (d : ℝ)) ^ 2 / 2)) +
        2 * Real.exp (-((Real.log (d : ℝ)) ^ 2 / 2))) +
      2 * (d : ℝ) * Real.exp (-((Real.log (d : ℝ)) ^ 2 / 2)) ≤
      (6 * (d : ℝ) ^ 2) * Real.exp (-((Real.log (d : ℝ)) ^ 2 / 51200)) := by
    have hE_pos := Real.exp_pos (-((Real.log (d : ℝ)) ^ 2 / 51200))
    have hd100r : (100 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd100
    have h2d_le : 2 * (d : ℝ) * Real.exp (-((Real.log (d : ℝ)) ^ 2 / 2)) ≤
        2 * (d : ℝ) * Real.exp (-((Real.log (d : ℝ)) ^ 2 / 51200)) :=
      mul_le_mul_of_nonneg_left hexp_le (by positivity)
    have hbr : 2 * Real.exp (-((Real.log (d : ℝ)) ^ 2 / 51200)) +
        2 * (d : ℝ) * Real.exp (-((Real.log (d : ℝ)) ^ 2 / 2)) +
        2 * Real.exp (-((Real.log (d : ℝ)) ^ 2 / 2)) ≤
        (4 + 2 * (d : ℝ)) * Real.exp (-((Real.log (d : ℝ)) ^ 2 / 51200)) := by
      linarith
    have h1 : (N : ℝ) * (2 * Real.exp (-((Real.log (d : ℝ)) ^ 2 / 51200)) +
          2 * (d : ℝ) * Real.exp (-((Real.log (d : ℝ)) ^ 2 / 2)) +
          2 * Real.exp (-((Real.log (d : ℝ)) ^ 2 / 2))) ≤
        (d : ℝ) * ((4 + 2 * (d : ℝ)) * Real.exp (-((Real.log (d : ℝ)) ^ 2 / 51200))) :=
      mul_le_mul hN_le_d hbr (by positivity) hd_pos.le
    have hpoly : (d : ℝ) * (4 + 2 * (d : ℝ)) + 2 * (d : ℝ) ≤ 6 * (d : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hp2' : (6 * (d : ℝ) ^ 2) * Real.exp (-((Real.log (d : ℝ)) ^ 2 / 51200)) ≤ 3 / 1000 := by
    calc
      (6 * (d : ℝ) ^ 2) * Real.exp (-((Real.log (d : ℝ)) ^ 2 / 51200))
          ≤ (6 * (d : ℝ) ^ 2) * (2000 * (d : ℝ) ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_left hbase_e (by positivity)
      _ = 3 / 1000 := by field_simp [hd_pos.ne']; norm_num
  linarith

/-! ### 2. Theorem 1.1 (`theo:main`): Memory-Query Tradeoff for Randomized Convex Optimization -/

/-- **Theorem \ref{theo:main} (`main.tex:269-272`)**: for every `δ ∈ (0, 1)` and `C > 0`, there
exists `d₀` such that for all `d ≥ d₀`, any randomized `S`-bit, `T`-query first-order convex
optimization algorithm with `S ≤ C * d^(2 - δ)` that finds an `exp(-(log d)^5)`-optimal point of
every `d`-dimensional `1`-Lipschitz convex function on `unitBall d` with probability at least
`2 / 3` must make at least `d^(1 + δ / 6) * exp(-2 * log d / log (log d))` queries. -/
theorem memory_query_tradeoff {δ C : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hC : 0 < C) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ (S T : ℕ),
      (S : ℝ) ≤ C * (d : ℝ) ^ (2 - δ) →
      ∀ R : RandConvexOptAlg d S T,
        R.Succeeds (Real.exp (-((Real.log (d : ℝ)) ^ 5))) (2 / 3) →
        (d : ℝ) ^ (1 + δ / 6) *
          Real.exp (-(2 * Real.log (d : ℝ) / Real.log (Real.log (d : ℝ)))) ≤ (T : ℝ) := by
  obtain ⟨d_covg, hd_covg⟩ := covg_lower_bound_of_le hδ0 hδ1 (by linarith : 0 < C + 2)
  have hev := tradeoff_asymptotic_thresholds hδ0 hδ1 d_covg
  rw [eventually_atTop] at hev
  obtain ⟨d₀, hd₀⟩ := hev
  refine ⟨d₀, fun d hd S T hS R hR => ?_⟩
  obtain ⟨hd_covg_ge, hd100, hlog100, hp1_mul, hN_big, hp2_big, hgap_big, hL_exp, hd2p,
    hnΔ, h20Δ, he1, he2⟩ := hd₀ d hd
  by_contra hT_lt
  push Not at hT_lt
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hsqrt_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
  have hlog_pos : 0 < Real.log (d : ℝ) := by linarith only [hlog100]
  set Δ₀ : ℝ := Real.exp (Real.log (d : ℝ) / Real.log (Real.log (d : ℝ)))
  have hΔ₀_pos : 0 < Δ₀ := Real.exp_pos _
  set s : ℝ := (d : ℝ) ^ (1 - δ / 2) * (Real.log (d : ℝ)) ^ 2
  set L : ℝ := ((d : ℝ) ^ 2)⁻¹ * Real.exp ((Real.log (d : ℝ)) ^ 5)
  set N : ℕ := Nat.floor ((d : ℝ) ^ (δ / 6) / (Real.log (d : ℝ)) ^ 3)
  have hN_le : (N : ℝ) ≤ (d : ℝ) ^ (δ / 6) / (Real.log (d : ℝ)) ^ 3 := Nat.floor_le (by positivity)
  have hN_ge : (1 / 2 : ℝ) * ((d : ℝ) ^ (δ / 6) / (Real.log (d : ℝ)) ^ 3) ≤ (N : ℝ) := by
    have h12 : (12 : ℝ) < (d : ℝ) ^ (δ / 6) / (Real.log (d : ℝ)) ^ 3 :=
      (lt_div_iff₀ (by positivity)).mpr hN_big
    linarith only [h12, Nat.lt_floor_add_one ((d : ℝ) ^ (δ / 6) / (Real.log (d : ℝ)) ^ 3)]
  have hN6 : 6 ≤ N := by
    have h12 : (12 : ℝ) < (d : ℝ) ^ (δ / 6) / (Real.log (d : ℝ)) ^ 3 :=
      (lt_div_iff₀ (by positivity)).mpr hN_big
    exact_mod_cast (by linarith only [h12, hN_ge] : (6 : ℝ) ≤ (N : ℝ))
  have hN_le_d : (N : ℝ) ≤ (d : ℝ) := by
    have h1 : (d : ℝ) ^ (δ / 6) ≤ (d : ℝ) := by
      calc
        (d : ℝ) ^ (δ / 6) ≤ (d : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ d)) (by linarith)
        _ = (d : ℝ) := Real.rpow_one _
    have hden : (1 : ℝ) ≤ (Real.log (d : ℝ)) ^ 3 := one_le_pow₀ (by linarith only [hlog100])
    exact hN_le.trans ((div_le_self (by positivity) hden).trans h1)
  have hL_ge1 : 1 ≤ L := by
    dsimp only [L]
    rw [inv_mul_eq_div, one_le_div (by positivity)]
    have hd2 : (d : ℝ) ^ 2 = Real.exp (2 * Real.log (d : ℝ)) := by
      rw [show (2 : ℝ) * Real.log (d : ℝ) = ((2 : ℕ) : ℝ) * Real.log (d : ℝ) by norm_num,
        Real.exp_nat_mul, Real.exp_log hd_pos]
    rw [hd2]
    exact Real.exp_le_exp.mpr hL_exp
  have hT_le_d2 : T ≤ d ^ 2 := by
    have hexp_le1 : Real.exp (-(2 * Real.log (d : ℝ) / Real.log (Real.log (d : ℝ)))) ≤ 1 := by
      refine Real.exp_le_one_iff.mpr ?_
      have hll_pos : 0 < Real.log (Real.log (d : ℝ)) := Real.log_pos (by linarith only [hlog100])
      have : 0 ≤ 2 * Real.log (d : ℝ) / Real.log (Real.log (d : ℝ)) := by positivity
      linarith
    have hpow_le : (d : ℝ) ^ (1 + δ / 6) ≤ (d : ℝ) ^ 2 := by
      calc
        (d : ℝ) ^ (1 + δ / 6) ≤ (d : ℝ) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ d)) (by linarith)
        _ = (d : ℝ) ^ 2 := Real.rpow_ofNat (d : ℝ) 2
    have h1 := mul_le_mul_of_nonneg_left hexp_le1 (Real.rpow_nonneg hd_pos.le (1 + δ / 6))
    have hTr : (T : ℝ) ≤ (d : ℝ) ^ 2 := by linarith only [hT_lt, h1, hpow_le]
    exact_mod_cast hTr
  set k : ℕ := (S + Nat.clog 2 (T + 2) + d - 1) / d
  set n : ℕ := Nat.floor (20 * ((T + 1 : ℕ) : ℝ) / (N : ℝ)) + 1
  have hk_pack : S + Nat.clog 2 (T + 2) ≤ d * k := by
    have hd0' : 0 < d := by omega
    have hmod := Nat.div_add_mod (S + Nat.clog 2 (T + 2) + d - 1) d
    have hlt := Nat.mod_lt (S + Nat.clog 2 (T + 2) + d - 1) hd0'
    dsimp only [k]; omega
  have hk_ub : (k : ℝ) ≤ (C + 2) * (d : ℝ) ^ (1 - δ) := by
    have hclog_le : Nat.clog 2 (T + 2) ≤ d :=
      Nat.clog_le_of_le_pow ((Nat.add_le_add_right hT_le_d2 2).trans hd2p)
    have hk_nat : k * d ≤ S + 2 * d := by
      dsimp only [k]
      have hle := Nat.div_mul_le_self (S + Nat.clog 2 (T + 2) + d - 1) d
      omega
    have hk_r : (k : ℝ) * (d : ℝ) ≤ (C + 2) * (d : ℝ) ^ (2 - δ) := by
      have hd1 : (d : ℝ) ≤ (d : ℝ) ^ (2 - δ) := by
        calc
          (d : ℝ) = (d : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (d : ℝ) ^ (2 - δ) :=
                Real.rpow_le_rpow_of_exponent_le
                  (by exact_mod_cast (by omega : 1 ≤ d)) (by linarith)
      have hnat_r : (k : ℝ) * (d : ℝ) ≤ (S : ℝ) + 2 * (d : ℝ) := by exact_mod_cast hk_nat
      linarith only [hnat_r, hS, hd1]
    have hpow : (d : ℝ) ^ (2 - δ) = (d : ℝ) ^ (1 - δ) * (d : ℝ) := by
      rw [← Real.rpow_add_one hd_pos.ne']; congr 1; ring
    rw [hpow] at hk_r
    exact le_of_mul_le_mul_right (by linarith only [hk_r]) hd_pos
  have hn_gt : 20 * ((T + 1 : ℕ) : ℝ) / (N : ℝ) < (n : ℝ) := by
    dsimp only [n]; push_cast; exact Nat.lt_floor_add_one _
  have hparam1 : Real.log (d : ℝ) / Real.sqrt (d : ℝ) ≤ 1 / 20 := by
    rw [div_le_div_iff₀ hsqrt_pos (by norm_num : (0 : ℝ) < 20)]; linarith only [hp1_mul]
  have hparam2 : Real.sqrt (N : ℝ) * (Real.log (d : ℝ)) ^ 2 / Real.sqrt (d : ℝ) ≤ 1 / 4 := by
    have hsqN : Real.sqrt (N : ℝ) ≤ (d : ℝ) ^ (δ / 12) := by
      have hden : (1 : ℝ) ≤ (Real.log (d : ℝ)) ^ 3 := one_le_pow₀ (by linarith only [hlog100])
      have h1 : (N : ℝ) ≤ (d : ℝ) ^ (δ / 6) := hN_le.trans (div_le_self (by positivity) hden)
      calc
        Real.sqrt (N : ℝ) ≤ Real.sqrt ((d : ℝ) ^ (δ / 6)) := Real.sqrt_le_sqrt h1
        _ = (d : ℝ) ^ (δ / 12) := by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hd_pos.le]; congr 1; ring
    have hpow_div : (d : ℝ) ^ (δ / 12) / Real.sqrt (d : ℝ) = ((d : ℝ) ^ (1 / 2 - δ / 12))⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hd_pos, ← Real.rpow_neg hd_pos.le]; congr 1; ring
    calc
      Real.sqrt (N : ℝ) * (Real.log (d : ℝ)) ^ 2 / Real.sqrt (d : ℝ)
          = (Real.sqrt (N : ℝ) / Real.sqrt (d : ℝ)) * (Real.log (d : ℝ)) ^ 2 := by ring
      _ ≤ ((d : ℝ) ^ (δ / 12) / Real.sqrt (d : ℝ)) * (Real.log (d : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right hsqN hsqrt_pos.le) (by positivity)
      _ = (Real.log (d : ℝ)) ^ 2 / (d : ℝ) ^ (1 / 2 - δ / 12) := by
            rw [hpow_div, inv_mul_eq_div]
      _ ≤ 1 / 4 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
            linarith only [hp2_big]
  have hgap := tradeoff_hgap hd100 hlog100 rfl rfl hL_ge1 hN6 hN_le hN_big hgap_big
  have herr := tradeoff_herr hd100 hlog100 hp1_mul (by positivity) hN_le_d hT_le_d2 he1 he2
  obtain ⟨P, hP⟩ := reduction_to_covg (by omega) hN6 (by positivity) hL_ge1
    (by linarith only [hlog100]) hparam1 hparam2 hgap herr hk_pack hn_gt R hR
  have h2L : 2 / L = 2 * (d : ℝ) ^ 2 * Real.exp (-((Real.log (d : ℝ)) ^ 5)) := by
    dsimp only [L]
    rw [Real.exp_neg, inv_mul_eq_div, div_div_eq_mul_div, div_eq_mul_inv]
  have hn_lb := hd_covg d hd_covg_ge k n (2 / L) hk_ub (by positivity) h2L.le P hP
  have hn_ub :
      (n : ℝ) < (d : ℝ) * Real.exp (-(Real.log (d : ℝ) / Real.log (Real.log (d : ℝ)))) := by
    have hrhs_eq :
        (d : ℝ) * Real.exp (-(Real.log (d : ℝ) / Real.log (Real.log (d : ℝ)))) = (d : ℝ) / Δ₀ := by
      dsimp only [Δ₀]
      rw [Real.exp_neg, ← div_eq_mul_inv]
    rw [hrhs_eq]
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hn_le : (n : ℝ) ≤ 20 * (T : ℝ) / (N : ℝ) + 5 := by
      have hfl : (Nat.floor (20 * ((T + 1 : ℕ) : ℝ) / (N : ℝ)) : ℝ) ≤
          20 * ((T + 1 : ℕ) : ℝ) / (N : ℝ) := Nat.floor_le (by positivity)
      have h20N : 20 / (N : ℝ) ≤ 4 := by
        rw [div_le_iff₀ hN_pos]
        have : (6 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN6
        linarith only [this]
      have hsplit : 20 * ((T + 1 : ℕ) : ℝ) / (N : ℝ) = 20 * (T : ℝ) / (N : ℝ) + 20 / (N : ℝ) := by
        push_cast; ring
      have hn_cast : (n : ℝ) = (Nat.floor (20 * ((T + 1 : ℕ) : ℝ) / (N : ℝ)) : ℝ) + 1 := by
        dsimp only [n]
        rw [Nat.cast_add, Nat.cast_one]
      linarith only [hn_cast, hfl, h20N, hsplit]
    have hterm1 : 20 * (T : ℝ) / (N : ℝ) < (1 / 4 : ℝ) * ((d : ℝ) / Δ₀) := by
      have hexp2 : Real.exp (-(2 * Real.log (d : ℝ) / Real.log (Real.log (d : ℝ)))) =
          (Δ₀ ^ 2)⁻¹ := by
        rw [Real.exp_neg]
        congr 1
        dsimp only [Δ₀]
        rw [← Real.exp_nat_mul]
        congr 1; push_cast; ring
      have hT_ub' : (T : ℝ) < (d : ℝ) ^ (1 + δ / 6) / Δ₀ ^ 2 := by
        rw [hexp2, ← div_eq_mul_inv] at hT_lt
        exact hT_lt
      have hpow_div : (d : ℝ) ^ (1 + δ / 6) / (d : ℝ) ^ (δ / 6) = (d : ℝ) := by
        rw [← Real.rpow_sub hd_pos]; ring_nf; exact Real.rpow_one _
      have hnum : 20 * (T : ℝ) / (N : ℝ) < 40 * (d : ℝ) * (Real.log (d : ℝ)) ^ 3 / Δ₀ ^ 2 := by
        calc
          20 * (T : ℝ) / (N : ℝ)
              < 20 * ((d : ℝ) ^ (1 + δ / 6) / Δ₀ ^ 2) / (N : ℝ) :=
                div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hT_ub' (by norm_num)) hN_pos
          _ ≤ 20 * ((d : ℝ) ^ (1 + δ / 6) / Δ₀ ^ 2) /
                ((1 / 2 : ℝ) * ((d : ℝ) ^ (δ / 6) / (Real.log (d : ℝ)) ^ 3)) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) hN_ge
          _ = 40 * ((d : ℝ) ^ (1 + δ / 6) / (d : ℝ) ^ (δ / 6)) *
                (Real.log (d : ℝ)) ^ 3 / Δ₀ ^ 2 := by
                field_simp [hΔ₀_pos.ne', hlog_pos.ne', (Real.rpow_pos_of_pos hd_pos (δ / 6)).ne']
                ring
          _ = 40 * (d : ℝ) * (Real.log (d : ℝ)) ^ 3 / Δ₀ ^ 2 := by rw [hpow_div]
      have hcmp :
          40 * (d : ℝ) * (Real.log (d : ℝ)) ^ 3 / Δ₀ ^ 2 ≤ (1 / 4 : ℝ) * ((d : ℝ) / Δ₀) := by
        have hrew : 40 * (d : ℝ) * (Real.log (d : ℝ)) ^ 3 / Δ₀ ^ 2 =
            (40 * (Real.log (d : ℝ)) ^ 3 / Δ₀) * ((d : ℝ) / Δ₀) := by
          field_simp [hΔ₀_pos.ne']
        rw [hrew]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [div_le_iff₀ hΔ₀_pos]
        linarith only [hnΔ]
      exact hnum.trans_le hcmp
    have hterm2 : (5 : ℝ) < (1 / 4 : ℝ) * ((d : ℝ) / Δ₀) := by
      have : (20 : ℝ) < (d : ℝ) / Δ₀ := (lt_div_iff₀ hΔ₀_pos).mpr h20Δ
      linarith only [this]
    have hdΔ_pos : 0 < (d : ℝ) / Δ₀ := by positivity
    linarith only [hn_le, hterm1, hterm2, hdΔ_pos]
  linarith only [hn_lb, hn_ub]

/-- **Theorem \ref{theo:main} (`main.tex:269-272`, explicit `-o(1)` exponent form)**: for every
`δ ∈ (0, 1)`, `C > 0`, and `η > 0`, there exists `d₀` such that for all `d ≥ d₀`, any
randomized `S`-bit, `T`-query algorithm with `S ≤ C * d^(2 - δ)` succeeding with probability
`≥ 2 / 3` at precision `exp(-(log d)^5)` requires `T ≥ d^(1 + δ / 6 - η)`. -/
theorem memory_query_tradeoff_o1 {δ C η : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hC : 0 < C)
    (hη : 0 < η) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ (S T : ℕ),
      (S : ℝ) ≤ C * (d : ℝ) ^ (2 - δ) →
      ∀ R : RandConvexOptAlg d S T,
        R.Succeeds (Real.exp (-((Real.log (d : ℝ)) ^ 5))) (2 / 3) →
        (d : ℝ) ^ (1 + δ / 6 - η) ≤ (T : ℝ) := by
  obtain ⟨d₁, hd₁⟩ := memory_query_tradeoff hδ0 hδ1 hC
  have hev : ∀ᶠ d : ℕ in atTop,
      d₁ ≤ d ∧ 2 / η < Real.log (Real.log (d : ℝ)) ∧ 1 < Real.log (d : ℝ) := by
    filter_upwards [eventually_ge_atTop d₁, eventually_log_log_gt (2 / η), eventually_log_gt 1] with
      d h1 h2 h3
    exact ⟨h1, h2, h3⟩
  rw [eventually_atTop] at hev
  obtain ⟨d₀, hd₀⟩ := hev
  refine ⟨d₀, fun d hd S T hS R hR => ?_⟩
  obtain ⟨hd1, hll, hlg⟩ := hd₀ d hd
  have hT := hd₁ d hd1 S T hS R hR
  have hd_pos : (0 : ℝ) < d := by
    by_contra h
    have hd0 : d = 0 := by exact_mod_cast le_antisymm (not_lt.mp h) (Nat.cast_nonneg d)
    simp [hd0] at hlg; linarith
  have hll_pos : 0 < Real.log (Real.log (d : ℝ)) := lt_trans (by positivity) hll
  have hcmp : (d : ℝ) ^ (1 + δ / 6 - η) ≤
      (d : ℝ) ^ (1 + δ / 6) *
        Real.exp (-(2 * Real.log (d : ℝ) / Real.log (Real.log (d : ℝ)))) := by
    rw [Real.rpow_def_of_pos hd_pos, Real.rpow_def_of_pos hd_pos, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h2 : 2 / Real.log (Real.log (d : ℝ)) ≤ η := by
      rw [div_le_iff₀ hll_pos]
      have := (div_lt_iff₀ hη).mp hll
      linarith
    have hmul := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ Real.log (d : ℝ))
    have hrew : Real.log (d : ℝ) * (2 / Real.log (Real.log (d : ℝ))) =
        2 * Real.log (d : ℝ) / Real.log (Real.log (d : ℝ)) := by ring
    linarith
  exact hcmp.trans hT

/-! ### 3. Joint Non-Vacuity Witnesses for `RandConvexOptAlg` and `ValidFirstOrderInstance` -/

/-- Non-vacuity witness for `RandConvexOptAlg`: on any dimension `d` and any universe `u`,
there exists a randomized algorithm succeeding with probability `1` at accuracy `ε = 1` on every
valid `1`-Lipschitz convex instance on `unitBall d`. -/
theorem exists_nontrivial_randConvexOptAlg.{u} (d : ℕ) :
    ∃ R : RandConvexOptAlg.{u} d 0 0, R.Succeeds 1 1 := by
  let alg0 : DetConvexOptAlg d 0 0 :=
    { initMem := fun i => Fin.elim0 i
      query := fun t => Fin.elim0 t
      query_mem_ball := fun t => Fin.elim0 t
      update := fun t => Fin.elim0 t
      output := fun _ => 0
      output_mem_ball := fun _ => zero_mem_unitBall d }
  let R : RandConvexOptAlg.{u} d 0 0 :=
    { Ω := PUnit.{u + 1}
      instMeas := ⊤
      μ := MeasureTheory.Measure.dirac PUnit.unit
      instProb := MeasureTheory.Measure.dirac.isProbabilityMeasure
      alg := fun _ => alg0 }
  refine ⟨R, ?_⟩
  rw [RandConvexOptAlg.succeeds_iff]
  intro I
  have hopt : alg0.IsEpsOptimal I.obj I.subgrad 1 := by
    rw [DetConvexOptAlg.isEpsOptimal_iff]
    have h0 : alg0.outputOn I.obj I.subgrad = 0 := by
      rw [DetConvexOptAlg.outputOn_eq]
    rw [h0]
    have hle : I.obj 0 - 1 ≤ sInf (I.obj '' unitBall d) := by
      refine le_csInf ⟨I.obj 0, 0, zero_mem_unitBall d, rfl⟩ ?_
      rintro _ ⟨y, hy, rfl⟩
      have hlip :=
        (lipschitzOnWith_iff_dist_le_mul.mp I.lipschitzOn_ball) 0 (zero_mem_unitBall d) y hy
      simp only [NNReal.coe_one, one_mul, Real.dist_eq, dist_zero_left] at hlip
      have hy1 : ‖y‖ ≤ 1 := mem_unitBall_iff.mp hy
      linarith [(abs_le.mp hlip).2]
    linarith
  have hset : {ω : R.Ω | (R.alg ω).IsEpsOptimal I.obj I.subgrad 1} = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun _ => hopt
  refine ⟨by rw [hset]; exact MeasurableSet.univ, ?_⟩
  rw [hset]
  simp [R]

/-- Non-vacuity witness for `ValidFirstOrderInstance`: `hardInstance` produces a genuine
non-trivial `1`-Lipschitz convex first-order instance in dimension `d ≥ 2`. -/
theorem exists_nontrivial_hardInstance :
    ∃ I : ValidFirstOrderInstance 2,
      I.obj 0 ≠ I.obj (EuclideanSpace.single (0 : Fin 2) 1) := by
  let A : SignMatrix 1 2 := fun _ _ => true
  let V : Fin 2 → Fin 2 → Bool := fun _ _ => true
  refine ⟨hardInstance (by norm_num) (by norm_num) A V (1 / 2) (by norm_num : (1 : ℝ) ≤ 2), ?_⟩
  intro heq
  simp only [hardInstance_obj, hardObj_eq, projTerm_eq] at heq
  have h0_mat : matMulInfNorm A 0 = 0 := by
    apply le_antisymm _ (matMulInfNorm_nonneg _ _)
    rw [matMulInfNorm_le_iff _ _ le_rfl]
    intro i; simp
  have he_mat : matMulInfNorm A (EuclideanSpace.single (0 : Fin 2) 1) = 1 := by
    apply le_antisymm
    · rw [matMulInfNorm_le_iff _ _ (by norm_num)]
      intro i
      rw [rowVec_eq_rademacher, EuclideanSpace.inner_single_right, rademacherEuclideanVec_apply]
      simp [A]
    · have h0 := abs_inner_rowVec_le_matMulInfNorm A (EuclideanSpace.single (0 : Fin 2) 1) 0
      rw [rowVec_eq_rademacher, EuclideanSpace.inner_single_right,
        rademacherEuclideanVec_apply] at h0
      simpa [A] using h0
  have hnem0 : nemMax V (1 / 2) 0 ≤ 0 := by
    rw [nemMax_le_iff (by norm_num)]
    intro i
    rw [nemTerm_eq, inner_zero_right]
    have : (0 : ℝ) ≤ ((i.1 + 1 : ℕ) : ℝ) * (1 / 2) := by positivity
    linarith
  have hnem1 : nemMax V (1 / 2) (EuclideanSpace.single (0 : Fin 2) 1) ≤ 1 := by
    rw [nemMax_le_iff (by norm_num)]
    intro i; rw [nemTerm_eq]
    have hcs : ⟪rademacherSphereVec 2 (V i), EuclideanSpace.single (0 : Fin 2) 1⟫_ℝ ≤ 1 := by
      calc
        ⟪rademacherSphereVec 2 (V i), EuclideanSpace.single (0 : Fin 2) 1⟫_ℝ
            ≤ |⟪rademacherSphereVec 2 (V i), EuclideanSpace.single (0 : Fin 2) 1⟫_ℝ| :=
              le_abs_self _
        _ ≤ ‖rademacherSphereVec 2 (V i)‖ * ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ :=
              abs_real_inner_le_norm _ _
        _ = 1 * 1 := by rw [norm_rademacherSphereVec (by norm_num)]; simp
        _ = 1 := one_mul 1
    have : (0 : ℝ) ≤ ((i.1 + 1 : ℕ) : ℝ) * (1 / 2) := by positivity
    linarith
  have hscale : (0 : ℝ) < (Real.sqrt 2 * 2)⁻¹ := by positivity
  rw [h0_mat, he_mat] at heq
  have hmax_eq := mul_left_cancel₀ hscale.ne' heq
  have hmax1 :
      max (2 * (1 : ℝ) - 1) (nemMax V (1 / 2) (EuclideanSpace.single (0 : Fin 2) 1)) =
        2 * (1 : ℝ) - 1 :=
    max_eq_left (by linarith)
  have hmax0 : max (2 * (0 : ℝ) - 1) (nemMax V (1 / 2) 0) ≤ 0 := max_le (by norm_num) hnem0
  linarith

end Papers.arxiv_2306_12534
