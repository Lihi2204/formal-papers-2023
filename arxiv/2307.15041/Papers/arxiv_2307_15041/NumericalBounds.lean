module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander K. Hartmann, Alexandre
   Krajenbrink, Pierre Le Doussal, "Probing the large deviations for the Beta random walk in
   random medium", arXiv:2307.15041 (v1), https://arxiv.org/abs/2307.15041. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_15041.PhaseTransition

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Verified Numerical Bounds at `ξ = 5` (Section V.E)

This module extends `Papers.«arxiv-2307.15041».PhaseTransition` with rigorous numerical bounds
for the Section V.E benchmark parameters at asymmetry `ξ = 5`:

* `Papers.«arxiv-2307.15041».xi1_lt_five` and `Papers.«arxiv-2307.15041».xi2_lt_five`:
  `ξ₁ < 5` and `ξ₂ < 5` (so `ξ = 5` lies in the deep supercritical regime `ξ > ξ₂`).
* `Papers.«arxiv-2307.15041».zCrit1_five_bounds`: `-216.6 < z_{c1}(5) < -216.4` (paper: `-216.5`).
* `Papers.«arxiv-2307.15041».zCrit2_five_bounds`: `-13.05 < z_{c2}(5) < -12.95` (paper: `-13`).
* `Papers.«arxiv-2307.15041».zStar_five_bounds`: `-18 < z*(5) < -17.75` (paper: `z* ≃ -17.84`).

## Main declarations

* `Papers.«arxiv-2307.15041».xi1_lt_five`, `Papers.«arxiv-2307.15041».xi2_lt_five`: regime
  verification for `ξ = 5`.
* `Papers.«arxiv-2307.15041».zCrit1_five_bounds`,
  `Papers.«arxiv-2307.15041».zCrit2_five_bounds`: critical turning-point fugacity bounds at `ξ = 5`.
* `Papers.«arxiv-2307.15041».zStar_five_bounds`: first-order transition fugacity bounds at `ξ = 5`.

## Source correspondence

* Section V.E, L841–845 & Fig. 9 (`\label{fig:rescaled:rate}`, L816–826): `zCrit1_five_bounds`,
  `zCrit2_five_bounds`, `zStar_five_bounds`.
-/

public section

noncomputable section

open Filter Set

namespace Papers.arxiv_2307_15041

/-! ### 1. Regime and Exponential / Square-Root Utilities -/

/-- Supercritical regime verification `ξ₁ < 5`. -/
theorem xi1_lt_five : xi1 < 5 := by
  rw [xi1_def]
  exact Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)

/-- Deep supercritical regime verification `ξ₂ < 5`. -/
theorem xi2_lt_five : xi2 < 5 :=
  xi2_bounds.2.trans (by norm_num)

private lemma sqrt_seventeen_bounds : 4.1231 < Real.sqrt 17 ∧ Real.sqrt 17 < 4.1232 :=
  ⟨Real.lt_sqrt_of_sq_lt (by norm_num),
    Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)⟩

private lemma exp_small_bounds {x : ℝ} (hx : |x| ≤ 1) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 - |x| ^ 5 / 100 ≤ Real.exp x ∧
      Real.exp x ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + |x| ^ 5 / 100 := by
  have hb := Real.exp_bound hx (n := 5) (by decide)
  have hsum : ∑ m ∈ Finset.range 5, x ^ m / m.factorial =
      1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
      Nat.factorial]
    norm_num
  have hb' : |Real.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24)| ≤ |x| ^ 5 / 100 := by
    rw [← hsum]
    exact hb.trans_eq (by norm_num [Nat.factorial]; ring)
  rw [abs_sub_le_iff] at hb'
  exact ⟨by linarith [hb'.2], by linarith [hb'.1]⟩

private lemma exp_tail5_lower {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 5
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    Nat.factorial] at h
  norm_num at h
  linarith

private lemma exp_tail3_lower {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    Nat.factorial] at h
  norm_num at h
  linarith

private lemma exp_six_bounds : 403.4287 < Real.exp 6 ∧ Real.exp 6 < 403.4289 := by
  have h6 : Real.exp 6 = (Real.exp 1) ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h6]
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.exp_one_lt_d9
  have hlo : (2.7182818283 : ℝ) ^ 6 < (Real.exp 1) ^ 6 := by gcongr
  have hhi : (Real.exp 1) ^ 6 < (2.7182818286 : ℝ) ^ 6 := by gcongr
  exact ⟨by linarith [show (403.4287 : ℝ) < 2.7182818283 ^ 6 by norm_num],
    by linarith [show (2.7182818286 : ℝ) ^ 6 < 403.4289 by norm_num]⟩

private lemma exp_four_bounds : 54.5981 < Real.exp 4 ∧ Real.exp 4 < 54.5982 := by
  have h4 : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h4]
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.exp_one_lt_d9
  have hlo : (2.7182818283 : ℝ) ^ 4 < (Real.exp 1) ^ 4 := by gcongr
  have hhi : (Real.exp 1) ^ 4 < (2.7182818286 : ℝ) ^ 4 := by gcongr
  exact ⟨by linarith [show (54.5981 : ℝ) < 2.7182818283 ^ 4 by norm_num],
    by linarith [show (2.7182818286 : ℝ) ^ 4 < 54.5982 by norm_num]⟩

/-! ### 2. Critical Fugacities `z_{c}(5)`, `z_{c1}(5)`, and `z_{c2}(5)` -/

private lemma zCrit_five_lt : zCrit 5 < -160 := by
  rw [zCrit_apply]
  have hexp : 403 < Real.exp ((5 : ℝ) ^ 2 / 4) := by
    have h6 : (6 : ℝ) ≤ (5 : ℝ) ^ 2 / 4 := by norm_num
    linarith [exp_six_bounds.1, Real.exp_le_exp.mpr h6]
  have hmul : (161 : ℝ) < (2 / 5) * Real.exp ((5 : ℝ) ^ 2 / 4) := by linarith
  linarith

/-- Verified numerical bounds `-216.6 < z_{c1}(5) < -216.4` for the lower turning-point
fugacity at `ξ = 5`. -/
theorem zCrit1_five_bounds : -216.6 < zCrit1 5 ∧ zCrit1 5 < -216.4 := by
  rw [zCrit1_apply]
  have hs := sqrt_seventeen_bounds
  set s : ℝ := Real.sqrt (5 ^ 2 - 8)
  have hs' : 4.1231 < s ∧ s < 4.1232 := by
    simpa [s, show (5 : ℝ) ^ 2 - 8 = 17 by norm_num] using hs
  set r : ℝ := (5 * s - 19) / 8
  have hr : 0.2019375 < r ∧ r < 0.202 :=
    ⟨by dsimp [r]; linarith [hs'.1], by dsimp [r]; linarith [hs'.2]⟩
  have hsplit : (5 * (5 + s) + 4) / 8 = 6 + r := by dsimp [r]; ring
  have hbd := exp_small_bounds (x := r) (abs_le.mpr ⟨by linarith [hr.1], by linarith [hr.2]⟩)
  have hr_abs : |r| = r := abs_of_pos (by linarith [hr.1])
  have hr5 : |r| ^ 5 ≤ (0.202 : ℝ) ^ 5 := by
    rw [hr_abs]; exact pow_le_pow_left₀ (by linarith [hr.1]) hr.2.le 5
  have hr_lo2 : 0.2019375 ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (by norm_num) hr.1.le 2
  have hr_lo3 : 0.2019375 ^ 3 ≤ r ^ 3 := pow_le_pow_left₀ (by norm_num) hr.1.le 3
  have hr_lo4 : 0.2019375 ^ 4 ≤ r ^ 4 := pow_le_pow_left₀ (by norm_num) hr.1.le 4
  have hr_hi2 : r ^ 2 ≤ 0.202 ^ 2 := pow_le_pow_left₀ (by linarith [hr.1]) hr.2.le 2
  have hr_hi3 : r ^ 3 ≤ 0.202 ^ 3 := pow_le_pow_left₀ (by linarith [hr.1]) hr.2.le 3
  have hr_hi4 : r ^ 4 ≤ 0.202 ^ 4 := pow_le_pow_left₀ (by linarith [hr.1]) hr.2.le 4
  have hexp_r : 1.2237 < Real.exp r ∧ Real.exp r < 1.2239 :=
    ⟨by linarith [hbd.1, hr.1, hr_lo2, hr_lo3, hr_lo4, hr5],
      by linarith [hbd.2, hr.2, hr_hi2, hr_hi3, hr_hi4, hr5]⟩
  have hexp6 := exp_six_bounds
  have hexp_tot : 493.67 < Real.exp (6 + r) ∧ Real.exp (6 + r) < 493.76 := by
    rw [Real.exp_add]
    exact ⟨by nlinarith [hexp6.1, hexp_r.1], by nlinarith [hexp6.2, hexp_r.2]⟩
  rw [hsplit]
  have h5s : 0.8768 < 5 - s ∧ 5 - s < 0.8769 := ⟨by linarith [hs'.2], by linarith [hs'.1]⟩
  change -216.6 < -(1 / 2) * Real.exp (6 + r) * (5 - s) ∧
    -(1 / 2) * Real.exp (6 + r) * (5 - s) < -216.4
  exact ⟨by nlinarith [hexp_tot.2, h5s.2], by nlinarith [hexp_tot.1, h5s.1]⟩

/-- Verified numerical bounds `-13.05 < z_{c2}(5) < -12.95` for the upper turning-point
fugacity at `ξ = 5`. -/
theorem zCrit2_five_bounds : -13.05 < zCrit2 5 ∧ zCrit2 5 < -12.95 := by
  rw [zCrit2_apply]
  have hs := sqrt_seventeen_bounds
  set s : ℝ := Real.sqrt (5 ^ 2 - 8)
  have hs' : 4.1231 < s ∧ s < 4.1232 := by
    simpa [s, show (5 : ℝ) ^ 2 - 8 = 17 by norm_num] using hs
  set r : ℝ := (21 - 5 * s) / 8
  have hr : 0.048 < r ∧ r < 0.0480625 :=
    ⟨by dsimp [r]; linarith [hs'.2], by dsimp [r]; linarith [hs'.1]⟩
  have hsplit : (5 * (5 - s) + 4) / 8 = 1 + r := by dsimp [r]; ring
  have hbd := exp_small_bounds (x := r) (abs_le.mpr ⟨by linarith [hr.1], by linarith [hr.2]⟩)
  have hr_abs : |r| = r := abs_of_pos (by linarith [hr.1])
  have hr_hi : r ≤ 0.0481 := by linarith [hr.2]
  have hr5 : |r| ^ 5 ≤ (0.0481 : ℝ) ^ 5 := by
    rw [hr_abs]; exact pow_le_pow_left₀ (by linarith [hr.1]) hr_hi 5
  have hr_lo2 : 0.048 ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (by norm_num) hr.1.le 2
  have hr_lo3 : 0.048 ^ 3 ≤ r ^ 3 := pow_le_pow_left₀ (by norm_num) hr.1.le 3
  have hr_lo4 : 0.048 ^ 4 ≤ r ^ 4 := pow_le_pow_left₀ (by norm_num) hr.1.le 4
  have hr_hi2 : r ^ 2 ≤ 0.0481 ^ 2 := pow_le_pow_left₀ (by linarith [hr.1]) hr_hi 2
  have hr_hi3 : r ^ 3 ≤ 0.0481 ^ 3 := pow_le_pow_left₀ (by linarith [hr.1]) hr_hi 3
  have hr_hi4 : r ^ 4 ≤ 0.0481 ^ 4 := pow_le_pow_left₀ (by linarith [hr.1]) hr_hi 4
  have hexp_r : 1.0491 < Real.exp r ∧ Real.exp r < 1.0493 :=
    ⟨by linarith [hbd.1, hr.1, hr_lo2, hr_lo3, hr_lo4, hr5],
      by linarith [hbd.2, hr.2, hr_hi2, hr_hi3, hr_hi4, hr5]⟩
  have hexp_tot : 2.8517 < Real.exp (1 + r) ∧ Real.exp (1 + r) < 2.8523 := by
    rw [Real.exp_add]
    exact ⟨by nlinarith [Real.exp_one_gt_d9, hexp_r.1],
      by nlinarith [Real.exp_one_lt_d9, hexp_r.2]⟩
  rw [hsplit]
  have h5s : 9.1231 < 5 + s ∧ 5 + s < 9.1232 := ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
  change -13.05 < -(1 / 2) * Real.exp (1 + r) * (5 + s) ∧
    -(1 / 2) * Real.exp (1 + r) * (5 + s) < -12.95
  exact ⟨by nlinarith [hexp_tot.2, h5s.2], by nlinarith [hexp_tot.1, h5s.1]⟩

/-! ### 3. Verified Bounds for `z*(5) ≃ -17.84` -/

private lemma turningMinus_five_gt : (-5 - Real.sqrt 17) / 4 > -2.281 := by
  linarith [sqrt_seventeen_bounds.2]

private lemma strictAntiOn_profile_left_five :
    StrictAntiOn (fun p : ℝ ↦ Real.exp (-p ^ 2 + 5 ^ 2 / 4) / (p + 5 / 2))
      (Ioo (-5 / 2) ((-5 - Real.sqrt 17) / 4)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo _ _) ?_ fun p hp ↦ ?_
  · refine ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp ↦ ?_
    linarith [hp.1]
  · rw [interior_Ioo] at hp
    have hp_lo : (-5 : ℝ) / 2 < p := hp.1
    have hp_hi : p < (-5 - Real.sqrt 17) / 4 := hp.2
    have hp_ne : p ≠ -5 / 2 := hp_lo.ne'
    rw [(hasDerivAt_branchCutProfile hp_ne).deriv]
    have h8 : 8 * (2 * p ^ 2 + 5 * p + 1) = (4 * p + 5) ^ 2 - 17 := by ring
    have hs_sq : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
    have hlt : Real.sqrt 17 < -(4 * p + 5) := by linarith
    have hsq : 17 < (4 * p + 5) ^ 2 := by
      have : Real.sqrt 17 ^ 2 < (-(4 * p + 5)) ^ 2 :=
        sq_lt_sq' (by linarith [Real.sqrt_nonneg 17]) hlt
      linarith
    have hquad : 0 < 2 * p ^ 2 + 5 * p + 1 := by linarith
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) (Real.exp_pos _))
      (sq_pos_of_ne_zero (fun h ↦ hp_ne (by linarith)))

private lemma strictAntiOn_profile_nonneg_five :
    StrictAntiOn (fun p : ℝ ↦ Real.exp (-p ^ 2 + 5 ^ 2 / 4) / (p + 5 / 2)) (Ici 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 0) ?_ fun p hp ↦ ?_
  · refine ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp ↦ ?_
    linarith [mem_Ici.mp hp]
  · rw [interior_Ici] at hp
    have hp_pos : 0 < p := hp
    rw [(hasDerivAt_branchCutProfile (by linarith)).deriv]
    have hquad : 0 < 2 * p ^ 2 + 5 * p + 1 := by positivity
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) (Real.exp_pos _))
      (sq_pos_of_ne_zero (by linarith))

private lemma strictMonoOn_hatDelta_left_five :
    StrictMonoOn (hatDelta 5) (Ioo (-5 / 2) ((-5 - Real.sqrt 17) / 4)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    ((continuousOn_hatDelta (by norm_num : (0 : ℝ) < 5)).mono fun _ h ↦ h.1) fun p hp ↦ ?_
  rw [interior_Ioo] at hp
  have hp_lo : (-5 : ℝ) / 2 < p := hp.1
  have hp_hi : p < (-5 - Real.sqrt 17) / 4 := hp.2
  rw [(hasDerivAt_hatDelta (by norm_num : (0 : ℝ) < 5) hp_lo).deriv]
  have h8 : 8 * (2 * p ^ 2 + 5 * p + 1) = (4 * p + 5) ^ 2 - 17 := by ring
  have hs_sq : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have hlt : Real.sqrt 17 < -(4 * p + 5) := by linarith
  have hsq : 17 < (4 * p + 5) ^ 2 := by
    have : Real.sqrt 17 ^ 2 < (-(4 * p + 5)) ^ 2 :=
      sq_lt_sq' (by linarith [Real.sqrt_nonneg 17]) hlt
    linarith
  have hquad : 0 < 2 * p ^ 2 + 5 * p + 1 := by linarith
  have hp_neg : p < 0 := by linarith [Real.sqrt_nonneg 17]
  have hden : 0 < 5 * (p + 5 / 2) ^ 2 :=
    mul_pos (by norm_num) (sq_pos_of_ne_zero (by linarith))
  exact div_pos (by nlinarith) hden

private lemma strictAntiOn_hatDelta_nonneg_five :
    StrictAntiOn (hatDelta 5) (Ici 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 0)
    ((continuousOn_hatDelta (by norm_num : (0 : ℝ) < 5)).mono fun _ h ↦ by
      change -(5 : ℝ) / 2 < _; linarith [mem_Ici.mp h]) fun p hp ↦ ?_
  rw [interior_Ici] at hp
  have hp_pos : 0 < p := hp
  rw [(hasDerivAt_hatDelta (by norm_num : (0 : ℝ) < 5) (by linarith)).deriv]
  have hquad : 0 < 2 * p ^ 2 + 5 * p + 1 := by positivity
  have hden : 0 < 5 * (p + 5 / 2) ^ 2 := by positivity
  exact div_neg_of_neg_of_pos (by nlinarith) hden

private lemma hatDelta_five_p3_lo_lt : hatDelta 5 (-773 / 320) < -0.3 := by
  rw [hatDelta_apply, hatDeltaPaper_apply]
  have harg : (5 : ℝ) + 2 * (-773 / 320) = (3 : ℝ) ^ 3 / ((2 : ℝ) ^ 5 * 5) := by norm_num
  have hlog : Real.log (5 + 2 * (-773 / 320 : ℝ)) =
      3 * Real.log 3 - 5 * Real.log 2 - Real.log 5 := by
    rw [harg, Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    norm_num; ring
  rw [hlog]
  linarith [Real.log_two_gt_d9, Real.log_two_lt_d9, Real.log_three_gt_d9, Real.log_three_lt_d9,
    Real.log_five_gt_d9, Real.log_five_lt_d9]

private lemma hatDelta_five_three_halves_gt : -0.29 < hatDelta 5 (3 / 2) := by
  rw [hatDelta_apply, hatDeltaPaper_apply]
  have harg : (5 : ℝ) + 2 * (3 / 2) = (2 : ℝ) ^ 3 := by norm_num
  have hlog : Real.log (5 + 2 * (3 / 2 : ℝ)) = 3 * Real.log 2 := by
    rw [harg, Real.log_pow]; norm_num
  rw [hlog]
  linarith [Real.log_two_gt_d9, Real.log_two_lt_d9, Real.log_five_gt_d9, Real.log_five_lt_d9]

private lemma hatDelta_five_p3_hi_gt : -0.22 < hatDelta 5 (-1760 / 729) := by
  rw [hatDelta_apply, hatDeltaPaper_apply]
  have harg : (5 : ℝ) + 2 * (-1760 / 729) = (5 : ℝ) ^ 3 / (3 : ℝ) ^ 6 := by norm_num
  have hlog : Real.log (5 + 2 * (-1760 / 729 : ℝ)) = 3 * Real.log 5 - 6 * Real.log 3 := by
    rw [harg, Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    norm_num
  rw [hlog]
  linarith [Real.log_three_gt_d9, Real.log_three_lt_d9, Real.log_five_gt_d9, Real.log_five_lt_d9]

private lemma hatDelta_five_p1_hi_lt : hatDelta 5 (45 / 32) < -0.24 := by
  rw [hatDelta_apply, hatDeltaPaper_apply]
  have harg : (5 : ℝ) + 2 * (45 / 32) = (5 : ℝ) ^ 3 / (2 : ℝ) ^ 4 := by norm_num
  have hlog : Real.log (5 + 2 * (45 / 32 : ℝ)) = 3 * Real.log 5 - 4 * Real.log 2 := by
    rw [harg, Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    norm_num
  rw [hlog]
  linarith [Real.log_two_gt_d9, Real.log_two_lt_d9, Real.log_five_gt_d9, Real.log_five_lt_d9]

private lemma deltaBranch3_lt_deltaBranch1_at_neg18 :
    deltaBranch3 5 (-18) < deltaBranch1 5 (-18) := by
  have hzc2 : (-18 : ℝ) < zCrit2 5 := by linarith [zCrit2_five_bounds.1]
  have hzc1 : zCrit1 5 < (-18 : ℝ) := by linarith [zCrit1_five_bounds.2]
  have hzc : zCrit 5 < (-18 : ℝ) := by linarith [zCrit_five_lt]
  have hord0 := branchRoot_strict_order xi1_lt_five hzc1 hzc2
  have hord : -5 / 2 < branchRoot3 5 (-18) ∧ branchRoot3 5 (-18) < (-5 - Real.sqrt 17) / 4 :=
    ⟨hord0.1, by simpa [show (5 : ℝ) ^ 2 - 8 = 17 by norm_num] using hord0.2.1⟩
  have hp3_eq : Real.exp (-(branchRoot3 5 (-18)) ^ 2 + 5 ^ 2 / 4) /
      (branchRoot3 5 (-18) + 5 / 2) = 18 := by
    have h := (branchCutLHS_eq_zero_iff_of_neg (by norm_num : (-18 : ℝ) < 0)).mp
      (branchRoot3_spec_of_gt_xi1 xi1_lt_five hzc2.le).1
    linarith
  have hbp_p3 : Real.exp (-((-773 / 320 : ℝ)) ^ 2 + 5 ^ 2 / 4) / (-773 / 320 + 5 / 2) < 18 := by
    have hx_val : -((-773 / 320 : ℝ)) ^ 2 + 5 ^ 2 / 4 = 42471 / 102400 := by norm_num
    rw [hx_val]
    have hbd := exp_small_bounds (x := 42471 / 102400) (by norm_num)
    have hexp_lt : Real.exp (42471 / 102400) < 1.5141 := by
      have h1 := hbd.2
      rw [abs_of_pos (by norm_num)] at h1
      linarith
    exact (div_lt_div_of_pos_right hexp_lt (by norm_num)).trans (by norm_num)
  have hp3_mem : (-773 / 320 : ℝ) ∈ Ioo (-5 / 2) ((-5 - Real.sqrt 17) / 4) :=
    ⟨by norm_num, by linarith [turningMinus_five_gt]⟩
  have hp3_lt : branchRoot3 5 (-18) < -773 / 320 := by
    by_contra hle; push Not at hle
    have := strictAntiOn_profile_left_five.antitoneOn hp3_mem hord hle
    linarith
  have hd3 : deltaBranch3 5 (-18) < -0.3 := by
    rw [deltaBranch3_apply]
    exact (strictMonoOn_hatDelta_left_five hord hp3_mem hp3_lt).trans hatDelta_five_p3_lo_lt
  have hp1_pos : 0 < branchRoot1 5 (-18) :=
    branchRoot1_pos_of_zCrit_lt (by norm_num) hzc (by norm_num)
  have hp1_eq : Real.exp (-(branchRoot1 5 (-18)) ^ 2 + 5 ^ 2 / 4) /
      (branchRoot1 5 (-18) + 5 / 2) = 18 := by
    have h := (branchCutLHS_eq_zero_iff_of_neg (by norm_num : (-18 : ℝ) < 0)).mp
      (branchRoot1_spec_of_gt_xi1 xi1_lt_five hzc1.le (by norm_num)).1
    linarith
  have hbp_p1 : Real.exp (-((3 / 2 : ℝ)) ^ 2 + 5 ^ 2 / 4) / (3 / 2 + 5 / 2) < 18 := by
    have hexp_eq : -((3 / 2 : ℝ)) ^ 2 + 5 ^ 2 / 4 = 4 := by norm_num
    rw [hexp_eq]
    linarith [exp_four_bounds.2]
  have hp1_lt : branchRoot1 5 (-18) < 3 / 2 := by
    by_contra hle; push Not at hle
    have := strictAntiOn_profile_nonneg_five.antitoneOn (by norm_num : (3 / 2 : ℝ) ∈ Ici 0)
      hp1_pos.le hle
    linarith
  have hd1 : -0.29 < deltaBranch1 5 (-18) := by
    rw [deltaBranch1_apply]
    exact hatDelta_five_three_halves_gt.trans
      (strictAntiOn_hatDelta_nonneg_five hp1_pos.le (by norm_num : (3 / 2 : ℝ) ∈ Ici 0) hp1_lt)
  linarith

private lemma deltaBranch1_lt_deltaBranch3_at_neg1775 :
    deltaBranch1 5 (-17.75) < deltaBranch3 5 (-17.75) := by
  have hzc2 : (-17.75 : ℝ) < zCrit2 5 := by linarith [zCrit2_five_bounds.1]
  have hzc1 : zCrit1 5 < (-17.75 : ℝ) := by linarith [zCrit1_five_bounds.2]
  have hzc : zCrit 5 < (-17.75 : ℝ) := by linarith [zCrit_five_lt]
  have hord0 := branchRoot_strict_order xi1_lt_five hzc1 hzc2
  have hord : -5 / 2 < branchRoot3 5 (-17.75) ∧
      branchRoot3 5 (-17.75) < (-5 - Real.sqrt 17) / 4 :=
    ⟨hord0.1, by simpa [show (5 : ℝ) ^ 2 - 8 = 17 by norm_num] using hord0.2.1⟩
  have hp3_eq : Real.exp (-(branchRoot3 5 (-17.75)) ^ 2 + 5 ^ 2 / 4) /
      (branchRoot3 5 (-17.75) + 5 / 2) = 17.75 := by
    have h := (branchCutLHS_eq_zero_iff_of_neg (by norm_num : (-17.75 : ℝ) < 0)).mp
      (branchRoot3_spec_of_gt_xi1 xi1_lt_five hzc2.le).1
    linarith
  have hbp_p3 : 17.75 < Real.exp (-((-1760 / 729 : ℝ)) ^ 2 + 5 ^ 2 / 4) /
      (-1760 / 729 + 5 / 2) := by
    have hx_val : -((-1760 / 729 : ℝ)) ^ 2 + 5 ^ 2 / 4 = 895625 / 2125764 := by norm_num
    rw [hx_val]
    have hexp_gt := exp_tail5_lower (x := 895625 / 2125764) (by norm_num)
    have hnum : (1.5238 : ℝ) < Real.exp (895625 / 2125764) := by
      linarith [show (1.5238 : ℝ) < 1 + (895625 / 2125764 : ℝ) + (895625 / 2125764 : ℝ) ^ 2 / 2 +
        (895625 / 2125764 : ℝ) ^ 3 / 6 + (895625 / 2125764 : ℝ) ^ 4 / 24 by norm_num]
    exact (by norm_num : (17.75 : ℝ) < 1.5238 / (-1760 / 729 + 5 / 2)).trans
      (div_lt_div_of_pos_right hnum (by norm_num))
  have hp3_mem : (-1760 / 729 : ℝ) ∈ Ioo (-5 / 2) ((-5 - Real.sqrt 17) / 4) :=
    ⟨by norm_num, by linarith [turningMinus_five_gt]⟩
  have hp3_gt : -1760 / 729 < branchRoot3 5 (-17.75) := by
    by_contra hle; push Not at hle
    have := strictAntiOn_profile_left_five.antitoneOn hord hp3_mem hle
    linarith
  have hd3 : -0.22 < deltaBranch3 5 (-17.75) := by
    rw [deltaBranch3_apply]
    exact hatDelta_five_p3_hi_gt.trans
      (strictMonoOn_hatDelta_left_five hp3_mem hord hp3_gt)
  have hp1_pos : 0 < branchRoot1 5 (-17.75) :=
    branchRoot1_pos_of_zCrit_lt (by norm_num) hzc (by norm_num)
  have hp1_eq : Real.exp (-(branchRoot1 5 (-17.75)) ^ 2 + 5 ^ 2 / 4) /
      (branchRoot1 5 (-17.75) + 5 / 2) = 17.75 := by
    have h := (branchCutLHS_eq_zero_iff_of_neg (by norm_num : (-17.75 : ℝ) < 0)).mp
      (branchRoot1_spec_of_gt_xi1 xi1_lt_five hzc1.le (by norm_num)).1
    linarith
  have hbp_p1 : 17.75 < Real.exp (-((45 / 32 : ℝ)) ^ 2 + 5 ^ 2 / 4) / (45 / 32 + 5 / 2) := by
    have hsplit : -((45 / 32 : ℝ)) ^ 2 + 5 ^ 2 / 4 = 4 + 279 / 1024 := by norm_num
    rw [hsplit, Real.exp_add]
    have hexp_r : 1.3095 < Real.exp (279 / 1024 : ℝ) := by
      have h1 := exp_tail3_lower (x := 279 / 1024) (by norm_num)
      linarith [show (1.3095 : ℝ) < 1 + 279 / 1024 + (279 / 1024 : ℝ) ^ 2 / 2 by norm_num]
    have hprod : 71.49 < Real.exp 4 * Real.exp (279 / 1024 : ℝ) := by
      nlinarith [exp_four_bounds.1]
    calc (17.75 : ℝ) < 71.49 / (45 / 32 + 5 / 2) := by norm_num
      _ < Real.exp 4 * Real.exp (279 / 1024 : ℝ) / (45 / 32 + 5 / 2) := by gcongr
  have hp1_gt : 45 / 32 < branchRoot1 5 (-17.75) := by
    by_contra hle; push Not at hle
    have := strictAntiOn_profile_nonneg_five.antitoneOn hp1_pos.le
      (by norm_num : (45 / 32 : ℝ) ∈ Ici 0) hle
    linarith
  have hd1 : deltaBranch1 5 (-17.75) < -0.24 := by
    rw [deltaBranch1_apply]
    exact (strictAntiOn_hatDelta_nonneg_five (by norm_num : (45 / 32 : ℝ) ∈ Ici 0)
      hp1_pos.le hp1_gt).trans hatDelta_five_p1_hi_lt
  linarith

/-- Verified numerical bounds `-18 < z*(5) < -17.75` for the first-order transition fugacity
at `ξ = 5`. -/
theorem zStar_five_bounds : -18 < zStar 5 ∧ zStar 5 < -17.75 := by
  have hzc1 : zCrit1 5 < -18 := by linarith [zCrit1_five_bounds.2]
  have hzc2 : -17.75 < zCrit2 5 := by linarith [zCrit2_five_bounds.1]
  have hs := zStar_spec xi1_lt_five
  have hlo : -18 < zStar 5 := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · have h13 := deltaBranch3_lt_deltaBranch1_at_neg18
      rw [← heq] at h13
      linarith [hs.2]
    · have hlt_psi := psiBranch1_lt_psiBranch3_of_zStar_lt xi1_lt_five hlt (by linarith)
      have hsub := psiBranch3_sub_psiBranch1 (xi1_pos.trans xi1_lt_five) (z := -18)
      linarith [deltaBranch3_lt_deltaBranch1_at_neg18]
  have hhi : zStar 5 < -17.75 := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · have h13 := deltaBranch1_lt_deltaBranch3_at_neg1775
      rw [heq] at h13
      linarith [hs.2]
    · have hlt_psi := psiBranch3_lt_psiBranch1_of_lt_zStar xi1_lt_five (by linarith) hlt
      have hsub := psiBranch3_sub_psiBranch1 (xi1_pos.trans xi1_lt_five) (z := -17.75)
      linarith [deltaBranch1_lt_deltaBranch3_at_neg1775]
  exact ⟨hlo, hhi⟩

end Papers.arxiv_2307_15041
end
