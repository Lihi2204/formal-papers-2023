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

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_2306_12534.EncodingLowerBound

/-!
# Theorem 4.1: Lower Bound for the Correlated Orthogonal Vector Game (COVG)

This module proves Theorem 4.1 (`main.tex:1013-1018`) of Xi Chen and Binghui Peng,
*Memory-Query Tradeoffs for Randomized Convex Optimization* (`arXiv:2306.12534`), unconditionally
under standard Lean axioms, together with reusable asymptotic growth lemmas and the Remark 2.2
sharpness / non-vacuity witness for `DetCOVGProtocol`:

- `eventually_log_gt`, `eventually_log_log_gt`, `eventually_log_pow_lt_rpow`,
  `eventually_polylog_lt_Delta`, `eventually_Delta_lt_rpow`: elementary asymptotic bounds in
  `Filter.atTop` used to instantiate the Section 4 schedule and Theorem 1.1 parameters.
- `covg_lower_bound_of_le` and `covg_lower_bound` (Theorem 4.1, `main.tex:1013-1018`): for any
  `δ ∈ (0, 1)` and `C > 0`, any deterministic `(k, n)`-COVG protocol with `k ≤ C * d^(1 - δ)`
  solving the `(d^(1 - δ / 2) * (log d)^2, ξ)`-game (`0 ≤ ξ ≤ 2 * d^2 * exp(-(log d)^5)`, and in
  particular `ξ = 2 * exp(-(log d)^5)`) with probability at least `1 / 2` requires
  `n ≥ d * exp(-log d / log (log d))` for all sufficiently large `d`.
- `exists_nontrivial_detCOVGProtocol_fullRows`: Remark 2.2 (`main.tex:421-425`) and joint
  non-vacuity witness showing a deterministic unit-output `(0, 1)`-COVG protocol in dimension
  `d = 2` achieving exact orthogonality (`ξ = 0`) and correlation `1` with probability `≥ 1 / 2`.
-/

public section

noncomputable section

open Filter ProbabilityTheory Real Set
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2306_12534

/-! ### 1. Asymptotic Helper Lemmas -/

lemma eventually_log_gt (M : ℝ) : ∀ᶠ d : ℕ in atTop, M < Real.log (d : ℝ) :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_gt_atTop M)

lemma eventually_log_log_gt (M : ℝ) :
    ∀ᶠ d : ℕ in atTop, M < Real.log (Real.log (d : ℝ)) :=
  (Real.tendsto_log_atTop.comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually (eventually_gt_atTop M)

lemma eventually_log_pow_lt_rpow {a : ℝ} (ha : 0 < a) (p : ℕ) (C : ℝ) :
    ∀ᶠ d : ℕ in atTop, C * (Real.log (d : ℝ)) ^ p < (d : ℝ) ^ a := by
  have h1 : ∀ᶠ x : ℝ in atTop, Real.log x ≤ (1 / max (|C| + 1) 1) * x ^ (a / ((p : ℝ) + 1)) := by
    have ho := isLittleO_log_rpow_atTop (div_pos ha (by positivity : (0 : ℝ) < (p : ℝ) + 1))
    filter_upwards [ho.bound (by positivity : (0 : ℝ) < 1 / max (|C| + 1) 1),
      eventually_gt_atTop (1 : ℝ)] with x hx hx1
    have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx1.le
    have hrpow_nn : 0 ≤ x ^ (a / ((p : ℝ) + 1)) := Real.rpow_nonneg (by linarith) _
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlog_nn, abs_of_nonneg hrpow_nn] at hx
    exact hx
  have h2 : ∀ᶠ d : ℕ in atTop,
      Real.log (d : ℝ) ≤ (1 / max (|C| + 1) 1) * (d : ℝ) ^ (a / ((p : ℝ) + 1)) :=
    tendsto_natCast_atTop_atTop.eventually h1
  have h3 : ∀ᶠ d : ℕ in atTop,
      max (|C| + 1) 1 < (d : ℝ) ^ (a / ((p : ℝ) + 1)) := by
    have ht : Tendsto (fun x : ℝ => x ^ (a / ((p : ℝ) + 1))) atTop atTop :=
      tendsto_rpow_atTop (div_pos ha (by positivity))
    exact (ht.comp tendsto_natCast_atTop_atTop).eventually (eventually_gt_atTop _)
  filter_upwards [h2, h3, eventually_ge_atTop 3] with d hd2 hd3 hd3_nat
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hlog_nn : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d))
  have hM_ge1 : 1 ≤ max (|C| + 1) 1 := le_max_right _ _
  have hC_lt : C < max (|C| + 1) 1 := by
    have : C ≤ |C| := le_abs_self C
    have : |C| + 1 ≤ max (|C| + 1) 1 := le_max_left _ _
    linarith
  have hlog_le : Real.log (d : ℝ) ≤ (d : ℝ) ^ (a / ((p : ℝ) + 1)) := by
    have hinv : 1 / max (|C| + 1) 1 ≤ 1 := div_le_one_of_le₀ hM_ge1 (by positivity)
    exact hd2.trans (mul_le_of_le_one_left (Real.rpow_nonneg hd_pos.le _) hinv)
  have hpow_le : (Real.log (d : ℝ)) ^ p ≤ ((d : ℝ) ^ (a / ((p : ℝ) + 1))) ^ p :=
    pow_le_pow_left₀ hlog_nn hlog_le p
  have hrpow_mul : ((d : ℝ) ^ (a / ((p : ℝ) + 1))) ^ p * (d : ℝ) ^ (a / ((p : ℝ) + 1)) =
      (d : ℝ) ^ a := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le, ← Real.rpow_add hd_pos]
    congr 1
    field_simp [(by positivity : ((p : ℝ) + 1) ≠ 0)]
  have hC_le : C * (Real.log (d : ℝ)) ^ p ≤ max (|C| + 1) 1 * (Real.log (d : ℝ)) ^ p :=
    mul_le_mul_of_nonneg_right hC_lt.le (pow_nonneg hlog_nn p)
  have hstrict : max (|C| + 1) 1 * (Real.log (d : ℝ)) ^ p <
      (d : ℝ) ^ (a / ((p : ℝ) + 1)) * ((d : ℝ) ^ (a / ((p : ℝ) + 1))) ^ p := by
    by_cases hp0 : (Real.log (d : ℝ)) ^ p = 0
    · rw [hp0, mul_zero]
      exact mul_pos (Real.rpow_pos_of_pos hd_pos _) (pow_pos (Real.rpow_pos_of_pos hd_pos _) p)
    · have hpos : 0 < (Real.log (d : ℝ)) ^ p := lt_of_le_of_ne (pow_nonneg hlog_nn p) (Ne.symm hp0)
      calc
        max (|C| + 1) 1 * (Real.log (d : ℝ)) ^ p
            ≤ max (|C| + 1) 1 * ((d : ℝ) ^ (a / ((p : ℝ) + 1))) ^ p :=
              mul_le_mul_of_nonneg_left hpow_le (by positivity)
        _ < (d : ℝ) ^ (a / ((p : ℝ) + 1)) * ((d : ℝ) ^ (a / ((p : ℝ) + 1))) ^ p :=
              mul_lt_mul_of_pos_right hd3 (pow_pos (Real.rpow_pos_of_pos hd_pos _) p)
  linarith [mul_comm (((d : ℝ) ^ (a / ((p : ℝ) + 1))) ^ p) ((d : ℝ) ^ (a / ((p : ℝ) + 1)))]

lemma eventually_polylog_lt_Delta (p : ℕ) (C : ℝ) :
    ∀ᶠ d : ℕ in atTop,
      C * (Real.log (d : ℝ)) ^ p < Real.exp (Real.log (d : ℝ) / Real.log (Real.log (d : ℝ))) := by
  have ho : ∀ᶠ x : ℝ in atTop, Real.log x ≤ x ^ (1 / 4 : ℝ) := by
    have h := isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)
    filter_upwards [h.bound (by norm_num : (0 : ℝ) < 1), eventually_gt_atTop (1 : ℝ)] with x hx hx1
    have hl : 0 ≤ Real.log x := Real.log_nonneg hx1.le
    have hr : 0 ≤ x ^ (1 / 4 : ℝ) := Real.rpow_nonneg (by linarith) _
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hl, abs_of_nonneg hr, one_mul] at hx
    exact hx
  have hll : ∀ᶠ d : ℕ in atTop,
      Real.log (Real.log (d : ℝ)) ≤ (Real.log (d : ℝ)) ^ (1 / 4 : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually ho
  have hbig : ∀ᶠ d : ℕ in atTop,
      (|C| + 1 + (p : ℝ)) < (Real.log (d : ℝ)) ^ (1 / 2 : ℝ) := by
    have ht : Tendsto (fun x : ℝ => x ^ (1 / 2 : ℝ)) atTop atTop :=
      tendsto_rpow_atTop (by norm_num)
    exact (ht.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually
      (eventually_gt_atTop _)
  filter_upwards [hll, hbig, eventually_log_gt 2, eventually_log_log_gt 1] with d h1 h2 hlg hllg
  set L := Real.log (d : ℝ)
  set LL := Real.log L
  have hL_pos : 0 < L := by linarith
  have hLL_pos : 0 < LL := by linarith
  have hC_le : C * L ^ p ≤ (|C| + 1) * L ^ p :=
    mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) (pow_nonneg hL_pos.le p)
  have hlog_lhs : Real.log ((|C| + 1) * L ^ p) < L / LL := by
    have hpos1 : 0 < |C| + 1 := by positivity
    rw [Real.log_mul hpos1.ne' (pow_pos hL_pos p).ne', Real.log_pow]
    have hlogC : Real.log (|C| + 1) ≤ |C| + 1 := by linarith [Real.log_le_sub_one_of_pos hpos1]
    have hLL_sq : LL ^ 2 ≤ L ^ (1 / 2 : ℝ) := by
      calc
        LL ^ 2 ≤ (L ^ (1 / 4 : ℝ)) ^ 2 := pow_le_pow_left₀ hLL_pos.le h1 2
        _ = L ^ (1 / 2 : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le]; norm_num
    have hmul_lt : (Real.log (|C| + 1) + (p : ℝ) * LL) * LL < L := by
      have hL_split : L ^ (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ) = L := by
        rw [← Real.rpow_add hL_pos]; norm_num
      have hLL_le_sq : LL ≤ LL ^ 2 := by nlinarith
      calc
        (Real.log (|C| + 1) + (p : ℝ) * LL) * LL
            = Real.log (|C| + 1) * LL + (p : ℝ) * LL ^ 2 := by ring
        _ ≤ (|C| + 1) * LL ^ 2 + (p : ℝ) * LL ^ 2 := by
              have hA : Real.log (|C| + 1) * LL ≤ (|C| + 1) * LL ^ 2 := by
                calc
                  Real.log (|C| + 1) * LL ≤ (|C| + 1) * LL :=
                    mul_le_mul_of_nonneg_right hlogC hLL_pos.le
                  _ ≤ (|C| + 1) * LL ^ 2 := mul_le_mul_of_nonneg_left hLL_le_sq hpos1.le
              linarith
        _ = (|C| + 1 + (p : ℝ)) * LL ^ 2 := by ring
        _ ≤ (|C| + 1 + (p : ℝ)) * L ^ (1 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_left hLL_sq (by positivity)
        _ < L ^ (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ) :=
              mul_lt_mul_of_pos_right h2 (Real.rpow_pos_of_pos hL_pos _)
        _ = L := hL_split
    exact (lt_div_iff₀ hLL_pos).mpr hmul_lt
  have hexp := Real.exp_lt_exp.mpr hlog_lhs
  rw [Real.exp_log (by positivity)] at hexp
  exact hC_le.trans_lt hexp

lemma eventually_Delta_lt_rpow {a : ℝ} (ha : 0 < a) :
    ∀ᶠ d : ℕ in atTop,
      Real.exp (Real.log (d : ℝ) / Real.log (Real.log (d : ℝ))) < (d : ℝ) ^ a := by
  filter_upwards [eventually_log_gt 1, eventually_log_log_gt (1 / a)] with d hlg hllg
  have hd_pos : (0 : ℝ) < d := by
    by_contra h
    have h0 : (d : ℝ) ≤ 0 := not_lt.mp h
    have hlog0 : Real.log (d : ℝ) = 0 := by
      have hd0 : d = 0 := by exact_mod_cast le_antisymm h0 (Nat.cast_nonneg d)
      simp [hd0]
    linarith
  rw [Real.rpow_def_of_pos hd_pos, Real.exp_lt_exp]
  have hll_pos : 0 < Real.log (Real.log (d : ℝ)) := lt_trans (by positivity) hllg
  rw [div_lt_iff₀ hll_pos]
  have h1 : 1 < a * Real.log (Real.log (d : ℝ)) := (div_lt_iff₀ ha).mp hllg |> fun h => by
    rw [mul_comm] at h; exact h
  nlinarith

private lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  rw [Real.exp_neg] at h1
  have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (1 / 2 : ℝ)).le
    rw [mul_inv_cancel₀ (Real.exp_pos (1 / 2 : ℝ)).ne'] at hmul
    linarith
  have hlog := Real.log_le_log (Real.exp_pos _) h2
  rwa [Real.log_exp] at hlog

private lemma log_two_lt_one : Real.log 2 < 1 := by
  have h2 : (2 : ℝ) < Real.exp 1 := by
    have := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
    linarith
  have hlog := Real.log_lt_log (by norm_num) h2
  rwa [Real.log_exp] at hlog

private lemma rpow_two_eq_exp (y : ℝ) : Real.rpow 2 y = Real.exp (Real.log 2 * y) :=
  Real.rpow_def_of_pos (by norm_num) y

private lemma alphaLevel_eq_pow (d h : ℕ) :
    alphaLevel d h = (1 / (d : ℝ)) ^ (8 ^ (h + 1)) := by
  induction h with
  | zero => rw [alphaLevel_zero, pow_one, one_div_pow]
  | succ h ih => rw [alphaLevel_succ, ih, ← pow_mul, ← pow_succ]

private lemma exp_neg_two_mul_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-(2 * x)) ≤ 1 - x := by
  have hpos : 0 < Real.exp (2 * x) := Real.exp_pos _
  have h1 : 1 + 2 * x ≤ Real.exp (2 * x) := by linarith [Real.add_one_le_exp (2 * x)]
  have hprod : 1 ≤ Real.exp (2 * x) * (1 - x) := by
    calc
      1 ≤ (1 + 2 * x) * (1 - x) := by nlinarith
      _ ≤ Real.exp (2 * x) * (1 - x) := mul_le_mul_of_nonneg_right h1 (by linarith)
  rw [Real.exp_neg]
  have hmul := mul_le_mul_of_nonneg_left hprod (inv_nonneg.mpr hpos.le)
  rw [mul_one, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul] at hmul
  exact hmul

/-! ### 2. Factored Threshold & Schedule Lemmas for Theorem 4.1 -/

private lemma covg_asymptotic_thresholds {δ C : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∀ᶠ d : ℕ in atTop,
      100 ≤ d ∧
      2000000 ≤ Real.log (d : ℝ) ∧
      100 ≤ Real.log (Real.log (d : ℝ)) ∧
      4 ≤ (d : ℝ) ^ (1 - δ / 2) ∧
      10 * (d : ℝ) ^ (1 - δ / 2) < (d : ℝ) ∧
      16000000 * (Real.log (d : ℝ)) ^ 6 < (d : ℝ) ^ (1 - δ / 2) ∧
      40 * (Real.log (d : ℝ)) ^ 5 < Real.exp (Real.log (d : ℝ) / Real.log (Real.log (d : ℝ))) ∧
      30 * (Real.log (Real.log (d : ℝ))) ^ 2 < Real.log (d : ℝ) ∧
      128000000 * (C + 4) * (Real.log (d : ℝ)) ^ 11 <
        Real.exp (Real.log (d : ℝ) / Real.log (Real.log (d : ℝ))) ∧
      640000000 * (C + 4) * (Real.log (d : ℝ)) ^ 6 < (d : ℝ) ^ (δ / 2) ∧
      40 * (Real.log (d : ℝ)) ^ 3 < (d : ℝ) ^ (δ / 2) ∧
      80 * (Real.log (d : ℝ)) ^ 2 <
        Real.exp (Real.log (d : ℝ) / Real.log (Real.log (d : ℝ))) ∧
      200 < (d : ℝ) ^ (1 - δ / 2) * (Real.log (d : ℝ)) ^ 2 ∧
      256 * (d : ℝ) ^ 4 <
        Real.exp ((Real.log (d : ℝ)) ^ 5 - 16 * (Real.log (d : ℝ)) ^ 3) := by
  have h1d2 : 0 < 1 - δ / 2 := by linarith
  have hδ2 : 0 < δ / 2 := by linarith
  have h_d100 : ∀ᶠ d : ℕ in atTop, 100 ≤ d := eventually_ge_atTop 100
  have h_log : ∀ᶠ d : ℕ in atTop, 2000000 ≤ Real.log (d : ℝ) :=
    (eventually_log_gt 2000000).mono fun _ h => h.le
  have h_llog : ∀ᶠ d : ℕ in atTop, 100 ≤ Real.log (Real.log (d : ℝ)) :=
    (eventually_log_log_gt 100).mono fun _ h => h.le
  have h_s0_4 : ∀ᶠ d : ℕ in atTop, 4 ≤ (d : ℝ) ^ (1 - δ / 2) :=
    (eventually_log_pow_lt_rpow h1d2 0 4).mono fun d h => by simpa using h.le
  have h_s0_d : ∀ᶠ d : ℕ in atTop, 10 * (d : ℝ) ^ (1 - δ / 2) < (d : ℝ) := by
    filter_upwards [eventually_log_pow_lt_rpow hδ2 0 10, eventually_ge_atTop 1] with d h hd1
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd1
    have h10 : 10 < (d : ℝ) ^ (δ / 2) := by simpa using h
    calc
      10 * (d : ℝ) ^ (1 - δ / 2) < (d : ℝ) ^ (δ / 2) * (d : ℝ) ^ (1 - δ / 2) :=
        mul_lt_mul_of_pos_right h10 (Real.rpow_pos_of_pos hd_pos _)
      _ = (d : ℝ) := by rw [← Real.rpow_add hd_pos]; ring_nf; exact Real.rpow_one _
  have h_Lrli := eventually_log_pow_lt_rpow h1d2 6 16000000
  have h_rstep := eventually_polylog_lt_Delta 5 40
  have h_llsq : ∀ᶠ d : ℕ in atTop, 30 * (Real.log (Real.log (d : ℝ))) ^ 2 < Real.log (d : ℝ) := by
    have h := isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)
    have hx : ∀ᶠ x : ℝ in atTop, 30 * (Real.log x) ^ 2 < x := by
      filter_upwards [h.bound (by norm_num : (0 : ℝ) < 1), eventually_gt_atTop (10000 : ℝ)] with
        x hx hx1
      have hl : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
      have hr : 0 ≤ x ^ (1 / 4 : ℝ) := Real.rpow_nonneg (by linarith) _
      have hle : Real.log x ≤ x ^ (1 / 4 : ℝ) := by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hl, abs_of_nonneg hr, one_mul] at hx
        exact hx
      have hsq : (Real.log x) ^ 2 ≤ x ^ (1 / 2 : ℝ) := by
        calc
          (Real.log x) ^ 2 ≤ (x ^ (1 / 4 : ℝ)) ^ 2 := pow_le_pow_left₀ hl hle 2
          _ = x ^ (1 / 2 : ℝ) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
      have h30 : (30 : ℝ) < x ^ (1 / 2 : ℝ) := by
        have hsqx : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
        have h900 : (30 : ℝ) ^ 2 < (x ^ (1 / 2 : ℝ)) ^ 2 := by rw [hsqx]; linarith
        nlinarith [Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ x) (1 / 2 : ℝ)]
      have hmul : x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) = x := by
        rw [← Real.rpow_add (by linarith)]; norm_num
      calc
        30 * (Real.log x) ^ 2 ≤ 30 * x ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left hsq (by norm_num)
        _ < x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) :=
              mul_lt_mul_of_pos_right h30 (Real.rpow_pos_of_pos (by linarith) _)
        _ = x := hmul
    exact (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually hx
  have h_adv1 := eventually_polylog_lt_Delta 11 (128000000 * (C + 4))
  have h_adv2 := eventually_log_pow_lt_rpow hδ2 6 (640000000 * (C + 4))
  have h_fin1 := eventually_log_pow_lt_rpow hδ2 3 40
  have h_fin2 := eventually_polylog_lt_Delta 2 80
  have h_s200 : ∀ᶠ d : ℕ in atTop, 200 < (d : ℝ) ^ (1 - δ / 2) * (Real.log (d : ℝ)) ^ 2 := by
    filter_upwards [eventually_log_pow_lt_rpow h1d2 0 200, eventually_log_gt 1] with d h hlg
    have h200 : 200 < (d : ℝ) ^ (1 - δ / 2) := by simpa using h
    nlinarith
  have h_small : ∀ᶠ d : ℕ in atTop,
      256 * (d : ℝ) ^ 4 < Real.exp ((Real.log (d : ℝ)) ^ 5 - 16 * (Real.log (d : ℝ)) ^ 3) := by
    filter_upwards [eventually_log_gt 10] with d hlg
    have hd_pos : (0 : ℝ) < d := by
      by_contra h
      have hd0 : d = 0 := by exact_mod_cast le_antisymm (not_lt.mp h) (Nat.cast_nonneg d)
      simp [hd0] at hlg; linarith
    have hl_ge : (10 : ℝ) ≤ Real.log (d : ℝ) := hlg.le
    have h256 : (256 : ℝ) ≤ Real.exp 8 := by
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h8 := pow_le_pow_left₀ (by norm_num) h2e 8
      rw [← Real.exp_nat_mul] at h8
      norm_num at h8; exact h8
    have hd4 : (d : ℝ) ^ 4 = Real.exp (4 * Real.log (d : ℝ)) := by
      rw [show (4 : ℝ) * Real.log (d : ℝ) = ((4 : ℕ) : ℝ) * Real.log (d : ℝ) by norm_num,
        Real.exp_nat_mul, Real.exp_log hd_pos]
    have hexp_lt : 8 + 4 * Real.log (d : ℝ) <
        (Real.log (d : ℝ)) ^ 5 - 16 * (Real.log (d : ℝ)) ^ 3 := by
      have h2 : (100 : ℝ) ≤ (Real.log (d : ℝ)) ^ 2 := by nlinarith
      have h3 : (1000 : ℝ) ≤ (Real.log (d : ℝ)) ^ 3 := by nlinarith
      have h5 : 100 * (Real.log (d : ℝ)) ^ 3 ≤ (Real.log (d : ℝ)) ^ 5 := by
        have : (Real.log (d : ℝ)) ^ 5 = (Real.log (d : ℝ)) ^ 2 * (Real.log (d : ℝ)) ^ 3 := by ring
        rw [this]; nlinarith
      nlinarith
    calc
      256 * (d : ℝ) ^ 4 ≤ Real.exp 8 * Real.exp (4 * Real.log (d : ℝ)) := by
        rw [hd4]; exact mul_le_mul_of_nonneg_right h256 (Real.exp_nonneg _)
      _ = Real.exp (8 + 4 * Real.log (d : ℝ)) := (Real.exp_add _ _).symm
      _ < Real.exp ((Real.log (d : ℝ)) ^ 5 - 16 * (Real.log (d : ℝ)) ^ 3) :=
        Real.exp_lt_exp.mpr hexp_lt
  filter_upwards [h_d100, h_log, h_llog, h_s0_4, h_s0_d, h_Lrli, h_rstep, h_llsq,
    h_adv1, h_adv2, h_fin1, h_fin2, h_s200, h_small] with
    d h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩

private lemma covg_exists_horizon {d : ℕ} {δ : ℝ} (hδ1 : δ < 1)
    (hd100 : 100 ≤ d) (hlog_big : 2000000 ≤ Real.log (d : ℝ))
    (hllog_big : 100 ≤ Real.log (Real.log (d : ℝ)))
    (hs0_4 : 4 ≤ (d : ℝ) ^ (1 - δ / 2)) (hs0_d : 10 * (d : ℝ) ^ (1 - δ / 2) < (d : ℝ))
    (hrstep_big : 40 * (Real.log (d : ℝ)) ^ 5 <
      Real.exp (Real.log (d : ℝ) / Real.log (Real.log (d : ℝ))))
    (hllsq : 30 * (Real.log (Real.log (d : ℝ))) ^ 2 < Real.log (d : ℝ)) :
    let s₀ : ℕ := Nat.floor ((d : ℝ) ^ (1 - δ / 2))
    let r_step : ℝ :=
      Real.exp (Real.log (d : ℝ) / Real.log (Real.log (d : ℝ))) / (Real.log (d : ℝ)) ^ 5
    ∃ H : ℕ, 1 ≤ H ∧ H ≤ d ∧ (d : ℝ) / 10 ≤ (s₀ : ℝ) * r_step ^ H ∧
      (∀ m < H, (s₀ : ℝ) * r_step ^ m < (d : ℝ) / 10) ∧
      (8 : ℝ) ^ H ≤ (Real.log (d : ℝ)) ^ 2 := by
  intro s₀ r_step
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hlog_pos : 0 < Real.log (d : ℝ) := by linarith
  have hllog_pos : 0 < Real.log (Real.log (d : ℝ)) := by linarith
  have hrstep_ge40 : 40 < r_step := (lt_div_iff₀ (by positivity)).mpr hrstep_big
  have hs0_le : (s₀ : ℝ) ≤ (d : ℝ) ^ (1 - δ / 2) := Nat.floor_le (by positivity)
  have hs0_ge : (1 / 2 : ℝ) * (d : ℝ) ^ (1 - δ / 2) ≤ (s₀ : ℝ) := by
    linarith [Nat.lt_floor_add_one ((d : ℝ) ^ (1 - δ / 2))]
  have hs0_pos : (2 : ℝ) ≤ (s₀ : ℝ) := by linarith
  set H_ub : ℕ := Nat.floor ((2 / 3 : ℝ) * Real.log (Real.log (d : ℝ)))
  have hHub_ge1 : 1 ≤ H_ub := Nat.le_floor (by linarith)
  have hHub_le : (H_ub : ℝ) ≤ (2 / 3 : ℝ) * Real.log (Real.log (d : ℝ)) :=
    Nat.floor_le (by positivity)
  have hHub_ge : (2 / 3 : ℝ) * Real.log (Real.log (d : ℝ)) - 1 ≤ (H_ub : ℝ) := by
    linarith [Nat.lt_floor_add_one ((2 / 3 : ℝ) * Real.log (Real.log (d : ℝ)))]
  have hHub_works : (d : ℝ) / 10 ≤ (s₀ : ℝ) * r_step ^ H_ub := by
    have hlog_rstep : (5 / 6 : ℝ) * (Real.log (d : ℝ) / Real.log (Real.log (d : ℝ))) ≤
        Real.log r_step := by
      have hrew : Real.log r_step =
          Real.log (d : ℝ) / Real.log (Real.log (d : ℝ)) - 5 * Real.log (Real.log (d : ℝ)) := by
        dsimp only [r_step]
        rw [Real.log_div (Real.exp_pos _).ne' (pow_pos hlog_pos 5).ne', Real.log_exp, Real.log_pow]
        ring
      rw [hrew]
      have h5 : 5 * Real.log (Real.log (d : ℝ)) ≤
          (1 / 6 : ℝ) * (Real.log (d : ℝ) / Real.log (Real.log (d : ℝ))) := by
        rw [mul_div_assoc', le_div_iff₀ hllog_pos]; linarith
      linarith
    have hlog_prod : Real.log ((d : ℝ) / 10) ≤ Real.log ((s₀ : ℝ) * r_step ^ H_ub) := by
      have hrstep_pos : 0 < r_step := by linarith
      rw [Real.log_mul (by linarith) (pow_pos hrstep_pos H_ub).ne', Real.log_pow]
      have hlog_s0 : (1 - δ / 2) * Real.log (d : ℝ) - Real.log 2 ≤ Real.log (s₀ : ℝ) := by
        have h := Real.log_le_log (by positivity) hs0_ge
        rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hd_pos _).ne',
          Real.log_rpow hd_pos] at h
        have h12 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
        linarith
      have hlog_d10 : Real.log ((d : ℝ) / 10) ≤ Real.log (d : ℝ) :=
        Real.log_le_log (by positivity) (by linarith)
      have hlog2_lt : Real.log 2 < 1 := log_two_lt_one
      have hmul_step : (5 / 9 : ℝ) * Real.log (d : ℝ) -
          (5 / 6 : ℝ) * (Real.log (d : ℝ) / Real.log (Real.log (d : ℝ))) ≤
          (H_ub : ℝ) * Real.log r_step := by
        calc
          (5 / 9 : ℝ) * Real.log (d : ℝ) -
              (5 / 6 : ℝ) * (Real.log (d : ℝ) / Real.log (Real.log (d : ℝ)))
              = ((2 / 3 : ℝ) * Real.log (Real.log (d : ℝ)) - 1) *
                  ((5 / 6 : ℝ) * (Real.log (d : ℝ) / Real.log (Real.log (d : ℝ)))) := by
                field_simp [hllog_pos.ne']; ring
          _ ≤ (H_ub : ℝ) * ((5 / 6 : ℝ) * (Real.log (d : ℝ) / Real.log (Real.log (d : ℝ)))) :=
                mul_le_mul_of_nonneg_right hHub_ge (by positivity)
          _ ≤ (H_ub : ℝ) * Real.log r_step :=
                mul_le_mul_of_nonneg_left hlog_rstep (Nat.cast_nonneg H_ub)
      have hsmall_err : (5 / 6 : ℝ) * (Real.log (d : ℝ) / Real.log (Real.log (d : ℝ))) ≤
          (1 / 36 : ℝ) * Real.log (d : ℝ) := by
        rw [mul_div_assoc', div_le_iff₀ hllog_pos]; nlinarith
      have hgap_coeff : (1 / 18 : ℝ) * Real.log (d : ℝ) ≤ (5 / 9 - δ / 2) * Real.log (d : ℝ) := by
        nlinarith
      linarith
    exact (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog_prod
  have hexH : ∃ m : ℕ, 1 ≤ m ∧ (d : ℝ) / 10 ≤ (s₀ : ℝ) * r_step ^ m :=
    ⟨H_ub, hHub_ge1, hHub_works⟩
  classical
  set H : ℕ := Nat.find hexH
  have hH_spec := Nat.find_spec hexH
  have hH_le_ub : H ≤ H_ub := Nat.find_min' hexH ⟨hHub_ge1, hHub_works⟩
  have hH_le_llog : (H : ℝ) ≤ (2 / 3 : ℝ) * Real.log (Real.log (d : ℝ)) :=
    (Nat.cast_le.mpr hH_le_ub).trans hHub_le
  have hH_lt_d : H ≤ d := by
    have hlog_le_d : Real.log (d : ℝ) ≤ (d : ℝ) := by linarith [Real.log_le_sub_one_of_pos hd_pos]
    have hll_le : Real.log (Real.log (d : ℝ)) ≤ Real.log (d : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos hlog_pos]
    have : (H : ℝ) ≤ (d : ℝ) := by linarith
    exact_mod_cast this
  have hH_min : ∀ m < H, (s₀ : ℝ) * r_step ^ m < (d : ℝ) / 10 := by
    intro m hm
    by_cases hm0 : m = 0
    · subst hm0; simp only [pow_zero, mul_one]; linarith
    · have hnot := Nat.find_min hexH hm
      push Not at hnot
      exact hnot (by omega)
  have h8H_le : (8 : ℝ) ^ H ≤ (Real.log (d : ℝ)) ^ 2 := by
    have hlog8 : Real.log 8 = 3 * Real.log 2 := by
      have : (8 : ℝ) = 2 ^ (3 : ℕ) := by norm_num
      rw [this, Real.log_pow]; norm_num
    have h2log2 : 2 * Real.log 2 ≤ 2 := by linarith [log_two_lt_one]
    have hexp_le : (H : ℝ) * Real.log 8 ≤ 2 * Real.log (Real.log (d : ℝ)) := by
      rw [hlog8]
      calc
        (H : ℝ) * (3 * Real.log 2)
            ≤ ((2 / 3 : ℝ) * Real.log (Real.log (d : ℝ))) * (3 * Real.log 2) :=
              mul_le_mul_of_nonneg_right hH_le_llog (by positivity)
        _ = (2 * Real.log 2) * Real.log (Real.log (d : ℝ)) := by ring
        _ ≤ 2 * Real.log (Real.log (d : ℝ)) := mul_le_mul_of_nonneg_right h2log2 hllog_pos.le
    calc
      (8 : ℝ) ^ H = Real.exp ((H : ℝ) * Real.log 8) := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
      _ ≤ Real.exp (2 * Real.log (Real.log (d : ℝ))) := Real.exp_le_exp.mpr hexp_le
      _ = (Real.log (d : ℝ)) ^ 2 := by
            rw [show (2 : ℝ) * Real.log (Real.log (d : ℝ)) =
              ((2 : ℕ) : ℝ) * Real.log (Real.log (d : ℝ)) by norm_num,
              Real.exp_nat_mul, Real.exp_log hlog_pos]
  exact ⟨H, hH_spec.1, hH_lt_d, hH_spec.2, hH_min, h8H_le⟩

private lemma covg_schedule_hdel {d n H : ℕ} {Δ₀ r_step : ℝ} {sStep : ℕ → ℕ}
    (hd100 : 100 ≤ d) (hlog_big : 2000000 ≤ Real.log (d : ℝ))
    (hΔ₀_pos : 0 < Δ₀) (hrstep_eq : r_step = Δ₀ / (Real.log (d : ℝ)) ^ 5)
    (hrstep_big : 40 * (Real.log (d : ℝ)) ^ 5 < Δ₀)
    (hn_le_dΔ : (n : ℝ) ≤ (d : ℝ) / Δ₀)
    (hsStep_ratio : ∀ h < H, (sStep (h + 1) : ℝ) ≤ 2 * (sStep h : ℝ) * r_step) :
    ∀ h < H,
      Real.rpow 2 ((sStep h : ℝ) / (2 * Real.log (d : ℝ))) ≤
        (1 - 10 * (n : ℝ) / (d : ℝ)) ^ (sStep (h + 1)) *
          Real.rpow 2 ((sStep h : ℝ) / Real.log (d : ℝ)) := by
  intro h hh
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hlog_pos : 0 < Real.log (d : ℝ) := by linarith
  have hx_le : 10 * (n : ℝ) / (d : ℝ) ≤ 10 / Δ₀ := by
    rw [div_le_div_iff₀ hd_pos hΔ₀_pos]
    have := (le_div_iff₀ hΔ₀_pos).mp hn_le_dΔ
    nlinarith
  have hx_half : 10 / Δ₀ ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hΔ₀_pos (by norm_num : (0 : ℝ) < 2)]
    have : (1 : ℝ) ≤ (Real.log (d : ℝ)) ^ 5 := one_le_pow₀ (by linarith)
    nlinarith
  have hbase : Real.exp (-(20 / Δ₀)) ≤ 1 - 10 * (n : ℝ) / (d : ℝ) := by
    have h1 : Real.exp (-(2 * (10 / Δ₀))) ≤ 1 - 10 / Δ₀ :=
      exp_neg_two_mul_le_one_sub (by positivity) hx_half
    rw [show -(2 * (10 / Δ₀)) = -(20 / Δ₀) by ring] at h1
    linarith
  have hpow_lb : Real.exp (-((sStep (h + 1) : ℝ) * (20 / Δ₀))) ≤
      (1 - 10 * (n : ℝ) / (d : ℝ)) ^ (sStep (h + 1)) := by
    calc
      Real.exp (-((sStep (h + 1) : ℝ) * (20 / Δ₀)))
          = (Real.exp (-(20 / Δ₀))) ^ (sStep (h + 1)) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ (1 - 10 * (n : ℝ) / (d : ℝ)) ^ (sStep (h + 1)) :=
            pow_le_pow_left₀ (Real.exp_nonneg _) hbase _
  rw [rpow_two_eq_exp, rpow_two_eq_exp]
  calc
    Real.exp (Real.log 2 * ((sStep h : ℝ) / (2 * Real.log (d : ℝ))))
        ≤ Real.exp (-((sStep (h + 1) : ℝ) * (20 / Δ₀))) *
            Real.exp (Real.log 2 * ((sStep h : ℝ) / Real.log (d : ℝ))) := by
          rw [← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have hrat := hsStep_ratio h hh
          have hprod : (sStep (h + 1) : ℝ) * (20 / Δ₀) ≤
              40 * (sStep h : ℝ) / (Real.log (d : ℝ)) ^ 5 := by
            have hrew : (2 * (sStep h : ℝ) * r_step) * (20 / Δ₀) =
                40 * (sStep h : ℝ) / (Real.log (d : ℝ)) ^ 5 := by
              rw [hrstep_eq]; field_simp [hΔ₀_pos.ne', hlog_pos.ne']; ring
            rw [← hrew]
            exact mul_le_mul_of_nonneg_right hrat (by positivity)
          have h40 : 40 * (sStep h : ℝ) / (Real.log (d : ℝ)) ^ 5 ≤
              Real.log 2 * ((sStep h : ℝ) / (2 * Real.log (d : ℝ))) := by
            have hpow4 : (160 : ℝ) ≤ (Real.log (d : ℝ)) ^ 4 := by
              have : (10 : ℝ) ^ 4 ≤ (Real.log (d : ℝ)) ^ 4 :=
                pow_le_pow_left₀ (by norm_num) (by linarith) 4
              linarith [show (10 : ℝ) ^ 4 = 10000 by norm_num]
            have hdiv_le : 40 / (Real.log (d : ℝ)) ^ 5 ≤ 1 / (4 * Real.log (d : ℝ)) := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              have : (Real.log (d : ℝ)) ^ 5 = Real.log (d : ℝ) * (Real.log (d : ℝ)) ^ 4 := by
                ring
              rw [this]; nlinarith
            calc
              40 * (sStep h : ℝ) / (Real.log (d : ℝ)) ^ 5
                  = (40 / (Real.log (d : ℝ)) ^ 5) * (sStep h : ℝ) := by ring
              _ ≤ (1 / (4 * Real.log (d : ℝ))) * (sStep h : ℝ) :=
                    mul_le_mul_of_nonneg_right hdiv_le (Nat.cast_nonneg _)
              _ = (1 / 2 : ℝ) * ((sStep h : ℝ) / (2 * Real.log (d : ℝ))) := by ring
              _ ≤ Real.log 2 * ((sStep h : ℝ) / (2 * Real.log (d : ℝ))) :=
                    mul_le_mul_of_nonneg_right half_le_log_two (by positivity)
          have hhalf : Real.log 2 * ((sStep h : ℝ) / Real.log (d : ℝ)) -
              Real.log 2 * ((sStep h : ℝ) / (2 * Real.log (d : ℝ))) =
              Real.log 2 * ((sStep h : ℝ) / (2 * Real.log (d : ℝ))) := by ring
          linarith
    _ ≤ (1 - 10 * (n : ℝ) / (d : ℝ)) ^ (sStep (h + 1)) *
          Real.exp (Real.log 2 * ((sStep h : ℝ) / Real.log (d : ℝ))) :=
        mul_le_mul_of_nonneg_right hpow_lb (Real.exp_nonneg _)

private lemma covg_schedule_hgrid {d H L_rli : ℕ} {δ : ℝ} {sStep : ℕ → ℕ}
    (hd100 : 100 ≤ d) (hlog_big : 2000000 ≤ Real.log (d : ℝ))
    (h8H_le : (8 : ℝ) ^ H ≤ (Real.log (d : ℝ)) ^ 2)
    (hLrli_le : (L_rli : ℝ) ≤ (d : ℝ) ^ (1 - δ / 2) / (4 * (Real.log (d : ℝ)) ^ 6))
    (hsh_ge : ∀ h < H, (1 / 2 : ℝ) * (d : ℝ) ^ (1 - δ / 2) ≤ (sStep h : ℝ)) :
    ∀ h < H,
      (16 * Real.sqrt (d : ℝ) / alphaLevel d h) ^ L_rli <
        Real.rpow 2 ((sStep h : ℝ) / (2 * Real.log (d : ℝ))) := by
  intro h hh
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hlog_pos : 0 < Real.log (d : ℝ) := by linarith
  have hα_pos : 0 < alphaLevel d h := alphaLevel_pos (by omega) h
  have hbase_pos : 0 < 16 * Real.sqrt (d : ℝ) / alphaLevel d h := by positivity
  rw [rpow_two_eq_exp]
  have hlog_lhs : Real.log ((16 * Real.sqrt (d : ℝ) / alphaLevel d h) ^ L_rli) <
      Real.log 2 * ((sStep h : ℝ) / (2 * Real.log (d : ℝ))) := by
    rw [Real.log_pow, Real.log_div (by positivity) hα_pos.ne',
      Real.log_mul (by norm_num) (Real.sqrt_pos.mpr hd_pos).ne', Real.log_sqrt hd_pos.le]
    have hlog_α :
        Real.log (alphaLevel d h) = -(((8 ^ (h + 1) : ℕ) : ℝ) * Real.log (d : ℝ)) := by
      rw [alphaLevel_eq_pow, Real.log_pow, one_div, Real.log_inv]; ring
    rw [hlog_α]
    have h8h : ((8 ^ (h + 1) : ℕ) : ℝ) ≤ 8 * (Real.log (d : ℝ)) ^ 2 := by
      have hle : (8 : ℝ) ^ (h + 1) ≤ (8 : ℝ) ^ (H + 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hcast : ((8 ^ (h + 1) : ℕ) : ℝ) = (8 : ℝ) ^ (h + 1) := by push_cast; rfl
      rw [hcast]
      calc
        (8 : ℝ) ^ (h + 1) ≤ (8 : ℝ) ^ (H + 1) := hle
        _ = 8 * (8 : ℝ) ^ H := by rw [pow_succ']
        _ ≤ 8 * (Real.log (d : ℝ)) ^ 2 := mul_le_mul_of_nonneg_left h8H_le (by norm_num)
    have hlog16 : Real.log 16 ≤ 4 := by
      have h16 : (16 : ℝ) = 2 ^ (4 : ℕ) := by norm_num
      rw [h16, Real.log_pow]
      push_cast
      linarith [log_two_lt_one]
    have hfactor_ub : Real.log 16 + Real.log (d : ℝ) / 2 -
        -(((8 ^ (h + 1) : ℕ) : ℝ) * Real.log (d : ℝ)) ≤ 10 * (Real.log (d : ℝ)) ^ 3 := by
      have hsq : (1 : ℝ) ≤ (Real.log (d : ℝ)) ^ 2 := one_le_pow₀ (by linarith)
      have hcb : (1 : ℝ) ≤ (Real.log (d : ℝ)) ^ 3 := one_le_pow₀ (by linarith)
      have hmul := mul_le_mul_of_nonneg_right h8h hlog_pos.le
      nlinarith
    have hL_mul : (L_rli : ℝ) * (10 * (Real.log (d : ℝ)) ^ 3) ≤
        (10 / 4 : ℝ) * ((d : ℝ) ^ (1 - δ / 2) / (Real.log (d : ℝ)) ^ 3) := by
      calc
        (L_rli : ℝ) * (10 * (Real.log (d : ℝ)) ^ 3)
            ≤ ((d : ℝ) ^ (1 - δ / 2) / (4 * (Real.log (d : ℝ)) ^ 6)) *
                (10 * (Real.log (d : ℝ)) ^ 3) :=
              mul_le_mul_of_nonneg_right hLrli_le (by positivity)
        _ = (10 / 4 : ℝ) * ((d : ℝ) ^ (1 - δ / 2) / (Real.log (d : ℝ)) ^ 3) := by
              field_simp [hlog_pos.ne']
    have hcmp : (10 / 4 : ℝ) * ((d : ℝ) ^ (1 - δ / 2) / (Real.log (d : ℝ)) ^ 3) <
        (1 / 8 : ℝ) * ((d : ℝ) ^ (1 - δ / 2) / Real.log (d : ℝ)) := by
      have h20 : (20 : ℝ) < (Real.log (d : ℝ)) ^ 2 := by nlinarith
      have hdiv : (10 / 4 : ℝ) / (Real.log (d : ℝ)) ^ 3 < (1 / 8 : ℝ) / Real.log (d : ℝ) := by
        rw [div_lt_div_iff₀ (by positivity) hlog_pos]
        have : (Real.log (d : ℝ)) ^ 3 = Real.log (d : ℝ) * (Real.log (d : ℝ)) ^ 2 := by ring
        rw [this]; nlinarith
      have hmul := mul_lt_mul_of_pos_left hdiv (Real.rpow_pos_of_pos hd_pos (1 - δ / 2))
      linarith [show (10 / 4 : ℝ) * ((d : ℝ) ^ (1 - δ / 2) / (Real.log (d : ℝ)) ^ 3) =
        (d : ℝ) ^ (1 - δ / 2) * ((10 / 4 : ℝ) / (Real.log (d : ℝ)) ^ 3) by ring,
        show (1 / 8 : ℝ) * ((d : ℝ) ^ (1 - δ / 2) / Real.log (d : ℝ)) =
        (d : ℝ) ^ (1 - δ / 2) * ((1 / 8 : ℝ) / Real.log (d : ℝ)) by ring]
    have hrhs_lb : (1 / 8 : ℝ) * ((d : ℝ) ^ (1 - δ / 2) / Real.log (d : ℝ)) ≤
        Real.log 2 * ((sStep h : ℝ) / (2 * Real.log (d : ℝ))) := by
      have hsh_lb := hsh_ge h hh
      calc
        (1 / 8 : ℝ) * ((d : ℝ) ^ (1 - δ / 2) / Real.log (d : ℝ))
            = (1 / 2 : ℝ) *
                (((1 / 2 : ℝ) * (d : ℝ) ^ (1 - δ / 2)) / (2 * Real.log (d : ℝ))) := by ring
        _ ≤ Real.log 2 * ((sStep h : ℝ) / (2 * Real.log (d : ℝ))) :=
              mul_le_mul half_le_log_two (div_le_div_of_nonneg_right hsh_lb (by positivity))
                (by positivity) (by positivity)
    calc
      (L_rli : ℝ) * (Real.log 16 + Real.log (d : ℝ) / 2 -
          -(((8 ^ (h + 1) : ℕ) : ℝ) * Real.log (d : ℝ)))
          ≤ (L_rli : ℝ) * (10 * (Real.log (d : ℝ)) ^ 3) :=
            mul_le_mul_of_nonneg_left hfactor_ub (Nat.cast_nonneg _)
      _ ≤ (10 / 4 : ℝ) * ((d : ℝ) ^ (1 - δ / 2) / (Real.log (d : ℝ)) ^ 3) := hL_mul
      _ < (1 / 8 : ℝ) * ((d : ℝ) ^ (1 - δ / 2) / Real.log (d : ℝ)) := hcmp
      _ ≤ Real.log 2 * ((sStep h : ℝ) / (2 * Real.log (d : ℝ))) := hrhs_lb
  have hexp := Real.exp_lt_exp.mpr hlog_lhs
  rwa [Real.exp_log (pow_pos hbase_pos L_rli)] at hexp

private lemma covg_schedule_hsmall {d H : ℕ} {ξ : ℝ} (hd100 : 100 ≤ d)
    (hlog_big : 2000000 ≤ Real.log (d : ℝ)) (h8H_le : (8 : ℝ) ^ H ≤ (Real.log (d : ℝ)) ^ 2)
    (hsmall_exp : 256 * (d : ℝ) ^ 4 <
      Real.exp ((Real.log (d : ℝ)) ^ 5 - 16 * (Real.log (d : ℝ)) ^ 3))
    (hξ0 : 0 ≤ ξ) (hξ : ξ ≤ 2 * (d : ℝ) ^ 2 * Real.exp (-((Real.log (d : ℝ)) ^ 5))) :
    ∀ h < H,
      (32 * (d : ℝ) / (alphaLevel d h) ^ 2) *
        (Real.sqrt (d : ℝ) * ξ + 2 * alphaLevel d (h + 1) * Real.sqrt (d : ℝ)) ≤ 1 / 2 := by
  intro h hh
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hlog_pos : 0 < Real.log (d : ℝ) := by linarith
  have hα_pos : 0 < alphaLevel d h := alphaLevel_pos (by omega) h
  have hα_sq_lb : Real.exp (-(16 * (Real.log (d : ℝ)) ^ 3)) ≤ (alphaLevel d h) ^ 2 := by
    have h8h : ((8 ^ (h + 1) : ℕ) : ℝ) ≤ 8 * (Real.log (d : ℝ)) ^ 2 := by
      have hle : (8 : ℝ) ^ (h + 1) ≤ (8 : ℝ) ^ (H + 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hcast : ((8 ^ (h + 1) : ℕ) : ℝ) = (8 : ℝ) ^ (h + 1) := by push_cast; rfl
      rw [hcast]
      calc
        (8 : ℝ) ^ (h + 1) ≤ (8 : ℝ) ^ (H + 1) := hle
        _ = 8 * (8 : ℝ) ^ H := by rw [pow_succ']
        _ ≤ 8 * (Real.log (d : ℝ)) ^ 2 := mul_le_mul_of_nonneg_left h8H_le (by norm_num)
    have hlog_eq : Real.log ((alphaLevel d h) ^ 2) =
        -(2 * ((8 ^ (h + 1) : ℕ) : ℝ) * Real.log (d : ℝ)) := by
      rw [Real.log_pow, alphaLevel_eq_pow, Real.log_pow, one_div, Real.log_inv]
      ring
    have hle_exp : -(16 * (Real.log (d : ℝ)) ^ 3) ≤ Real.log ((alphaLevel d h) ^ 2) := by
      rw [hlog_eq]
      have := mul_le_mul_of_nonneg_right h8h hlog_pos.le
      nlinarith
    simpa only [Real.exp_log (sq_pos_of_pos hα_pos)] using Real.exp_le_exp.mpr hle_exp
  have hsqrt_le : Real.sqrt (d : ℝ) ≤ (d : ℝ) := by
    have : (Real.sqrt (d : ℝ)) ^ 2 ≤ (d : ℝ) ^ 2 := by
      rw [Real.sq_sqrt hd_pos.le]; nlinarith
    nlinarith [Real.sqrt_nonneg (d : ℝ)]
  have hterm1 : (32 * (d : ℝ) / (alphaLevel d h) ^ 2) * (Real.sqrt (d : ℝ) * ξ) ≤ 1 / 4 := by
    have hinv_le : ((alphaLevel d h) ^ 2)⁻¹ ≤ Real.exp (16 * (Real.log (d : ℝ)) ^ 3) := by
      have h1 := inv_anti₀ (Real.exp_pos _) hα_sq_lb
      simpa [Real.exp_neg] using h1
    have hA : 32 * (d : ℝ) * Real.sqrt (d : ℝ) ≤ 32 * (d : ℝ) * (d : ℝ) := by nlinarith
    have hB : 32 * (d : ℝ) * Real.sqrt (d : ℝ) * ξ ≤
        32 * (d : ℝ) * (d : ℝ) *
          (2 * (d : ℝ) ^ 2 * Real.exp (-((Real.log (d : ℝ)) ^ 5))) :=
      mul_le_mul hA hξ hξ0 (by positivity)
    have hC : 32 * (d : ℝ) * Real.sqrt (d : ℝ) * ξ * ((alphaLevel d h) ^ 2)⁻¹ ≤
        64 * (d : ℝ) ^ 4 *
          Real.exp (16 * (Real.log (d : ℝ)) ^ 3 - (Real.log (d : ℝ)) ^ 5) := by
      calc
        32 * (d : ℝ) * Real.sqrt (d : ℝ) * ξ * ((alphaLevel d h) ^ 2)⁻¹
            ≤ (32 * (d : ℝ) * (d : ℝ) *
                (2 * (d : ℝ) ^ 2 * Real.exp (-((Real.log (d : ℝ)) ^ 5)))) *
                Real.exp (16 * (Real.log (d : ℝ)) ^ 3) :=
              mul_le_mul hB hinv_le (by positivity) (by positivity)
        _ = 64 * (d : ℝ) ^ 4 *
              (Real.exp (-((Real.log (d : ℝ)) ^ 5)) *
                Real.exp (16 * (Real.log (d : ℝ)) ^ 3)) := by ring
        _ = 64 * (d : ℝ) ^ 4 *
              Real.exp (16 * (Real.log (d : ℝ)) ^ 3 - (Real.log (d : ℝ)) ^ 5) := by
              rw [← Real.exp_add]; congr 2; ring
    have hD : 64 * (d : ℝ) ^ 4 *
        Real.exp (16 * (Real.log (d : ℝ)) ^ 3 - (Real.log (d : ℝ)) ^ 5) ≤ 1 / 4 := by
      have hneg : 16 * (Real.log (d : ℝ)) ^ 3 - (Real.log (d : ℝ)) ^ 5 =
          -((Real.log (d : ℝ)) ^ 5 - 16 * (Real.log (d : ℝ)) ^ 3) := by ring
      rw [hneg, Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
      linarith
    calc
      (32 * (d : ℝ) / (alphaLevel d h) ^ 2) * (Real.sqrt (d : ℝ) * ξ)
          = 32 * (d : ℝ) * Real.sqrt (d : ℝ) * ξ * ((alphaLevel d h) ^ 2)⁻¹ := by ring
      _ ≤ 64 * (d : ℝ) ^ 4 *
            Real.exp (16 * (Real.log (d : ℝ)) ^ 3 - (Real.log (d : ℝ)) ^ 5) := hC
      _ ≤ 1 / 4 := hD
  have hterm2 : (32 * (d : ℝ) / (alphaLevel d h) ^ 2) *
      (2 * alphaLevel d (h + 1) * Real.sqrt (d : ℝ)) ≤ 1 / 4 := by
    rw [alphaLevel_succ]
    have hrew : (32 * (d : ℝ) / (alphaLevel d h) ^ 2) *
        (2 * (alphaLevel d h) ^ 8 * Real.sqrt (d : ℝ)) =
        64 * (d : ℝ) * Real.sqrt (d : ℝ) * (alphaLevel d h) ^ 6 := by
      field_simp [hα_pos.ne']; ring
    rw [hrew]
    have hα_le_d8 : alphaLevel d h ≤ 1 / (d : ℝ) ^ 8 := by
      rw [alphaLevel_eq_pow, one_div, inv_pow, ← one_div]
      have h1 : (1 / (d : ℝ)) ^ (8 ^ (h + 1)) ≤ (1 / (d : ℝ)) ^ 8 := by
        refine pow_le_pow_of_le_one (by positivity)
          (div_le_one_of_le₀ (by linarith) hd_pos.le) ?_
        have : 8 ^ 1 ≤ 8 ^ (h + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        simpa using this
      simpa [one_div, inv_pow] using h1
    have hpow6 : (alphaLevel d h) ^ 6 ≤ 1 / (d : ℝ) ^ 48 := by
      calc
        (alphaLevel d h) ^ 6 ≤ (1 / (d : ℝ) ^ 8) ^ 6 := pow_le_pow_left₀ hα_pos.le hα_le_d8 6
        _ = 1 / (d : ℝ) ^ 48 := by rw [div_pow, one_pow, ← pow_mul]
    have hd48 : (256 : ℝ) * (d : ℝ) ^ 2 ≤ (d : ℝ) ^ 48 := by
      have hd100r : (100 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd100
      have h46 : (256 : ℝ) ≤ (d : ℝ) ^ 46 := by
        have : (100 : ℝ) ^ 2 ≤ (d : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) hd100r 2
        have : (d : ℝ) ^ 2 ≤ (d : ℝ) ^ 46 := pow_le_pow_right₀ (by linarith) (by norm_num)
        nlinarith
      have hpow : (d : ℝ) ^ 48 = (d : ℝ) ^ 46 * (d : ℝ) ^ 2 := by ring
      rw [hpow]; nlinarith
    calc
      64 * (d : ℝ) * Real.sqrt (d : ℝ) * (alphaLevel d h) ^ 6
          ≤ 64 * (d : ℝ) * (d : ℝ) * (1 / (d : ℝ) ^ 48) :=
            mul_le_mul (by nlinarith) hpow6 (by positivity) (by positivity)
      _ = 64 * (d : ℝ) ^ 2 / (d : ℝ) ^ 48 := by ring
      _ ≤ 1 / 4 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hsplit : (32 * (d : ℝ) / (alphaLevel d h) ^ 2) *
      (Real.sqrt (d : ℝ) * ξ + 2 * alphaLevel d (h + 1) * Real.sqrt (d : ℝ)) =
      (32 * (d : ℝ) / (alphaLevel d h) ^ 2) * (Real.sqrt (d : ℝ) * ξ) +
      (32 * (d : ℝ) / (alphaLevel d h) ^ 2) *
        (2 * alphaLevel d (h + 1) * Real.sqrt (d : ℝ)) := by ring
  linarith

private lemma covg_schedule_hadv {d k' H s₀ L_rli : ℕ} {δ C Δ₀ r_step : ℝ} {sStep : ℕ → ℕ}
    (hd100 : 100 ≤ d) (hlog_big : 2000000 ≤ Real.log (d : ℝ))
    (hrstep_eq : r_step = Δ₀ / (Real.log (d : ℝ)) ^ 5) (hrstep_ge40 : 40 < r_step)
    (hk'_le : (k' : ℝ) ≤ (C + 4) * (d : ℝ) ^ (1 - δ))
    (hs0_ge : (1 / 2 : ℝ) * (d : ℝ) ^ (1 - δ / 2) ≤ (s₀ : ℝ))
    (hsStepH : sStep H = d / 10)
    (hsStep_ge_half : ∀ h < H, (1 / 2 : ℝ) * ((s₀ : ℝ) * r_step ^ h) ≤ (sStep h : ℝ))
    (hLrli_ge : (d : ℝ) ^ (1 - δ / 2) / (8 * (Real.log (d : ℝ)) ^ 6) ≤ (L_rli : ℝ))
    (hadv1 : 128000000 * (C + 4) * (Real.log (d : ℝ)) ^ 11 < Δ₀)
    (hadv2 : 640000000 * (C + 4) * (Real.log (d : ℝ)) ^ 6 < (d : ℝ) ^ (δ / 2)) :
    ∀ h < H,
      Real.rpow 2 ((sStep (h + 1) : ℝ) / Real.log (d : ℝ)) ^ L_rli *
        Real.exp (-((sStep (h + 1) : ℝ) * (L_rli : ℝ) / 1000000)) ≤
        ((2 : ℝ) ^ (2 * k' * d))⁻¹ := by
  intro h hh
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hlog_pos : 0 < Real.log (d : ℝ) := by linarith
  rw [rpow_two_eq_exp, ← Real.exp_nat_mul, ← Real.exp_add]
  have hrhs : ((2 : ℝ) ^ (2 * k' * d))⁻¹ =
      Real.exp (-(((2 * k' * d : ℕ) : ℝ) * Real.log 2)) := by
    rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num)]
  rw [hrhs]
  refine Real.exp_le_exp.mpr ?_
  have hcoeff : Real.log 2 / Real.log (d : ℝ) - 1 / 1000000 ≤ -(1 / 2000000 : ℝ) := by
    have hdiv : Real.log 2 / Real.log (d : ℝ) ≤ 1 / 2000000 := by
      rw [div_le_div_iff₀ hlog_pos (by norm_num : (0 : ℝ) < 2000000)]
      linarith [log_two_lt_one]
    linarith
  have hprod_ge : 4000000 * (k' : ℝ) * (d : ℝ) ≤ (sStep (h + 1) : ℝ) * (L_rli : ℝ) := by
    have hd2δ : (d : ℝ) ^ (1 - δ) * (d : ℝ) = (d : ℝ) ^ (2 - δ) := by
      rw [← Real.rpow_add_one hd_pos.ne']; congr 1; ring
    have hkd_ub : (k' : ℝ) * (d : ℝ) ≤ (C + 4) * (d : ℝ) ^ (2 - δ) := by
      calc
        (k' : ℝ) * (d : ℝ) ≤ ((C + 4) * (d : ℝ) ^ (1 - δ)) * (d : ℝ) :=
          mul_le_mul_of_nonneg_right hk'_le hd_pos.le
        _ = (C + 4) * (d : ℝ) ^ (2 - δ) := by rw [mul_assoc, hd2δ]
    by_cases hh1 : h + 1 < H
    · have hs_lb : (1 / 4 : ℝ) * (d : ℝ) ^ (1 - δ / 2) * r_step ≤ (sStep (h + 1) : ℝ) := by
        have hr1 : r_step ≤ r_step ^ (h + 1) := by
          have := pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ r_step) (by omega : 1 ≤ h + 1)
          simpa using this
        have h1 := hsStep_ge_half (h + 1) hh1
        calc
          (1 / 4 : ℝ) * (d : ℝ) ^ (1 - δ / 2) * r_step
              = (1 / 2 : ℝ) * (((1 / 2 : ℝ) * (d : ℝ) ^ (1 - δ / 2)) * r_step) := by ring
          _ ≤ (1 / 2 : ℝ) * ((s₀ : ℝ) * r_step ^ (h + 1)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul hs0_ge hr1 (by linarith) (Nat.cast_nonneg _)) (by norm_num)
          _ ≤ (sStep (h + 1) : ℝ) := h1
      have hmul_lb : (d : ℝ) ^ (2 - δ) * (Δ₀ / (32 * (Real.log (d : ℝ)) ^ 11)) ≤
          (sStep (h + 1) : ℝ) * (L_rli : ℝ) := by
        have hpow_add : (d : ℝ) ^ (1 - δ / 2) * (d : ℝ) ^ (1 - δ / 2) = (d : ℝ) ^ (2 - δ) := by
          rw [← Real.rpow_add hd_pos]; congr 1; ring
        calc
          (d : ℝ) ^ (2 - δ) * (Δ₀ / (32 * (Real.log (d : ℝ)) ^ 11))
              = ((1 / 4 : ℝ) * (d : ℝ) ^ (1 - δ / 2) * r_step) *
                  ((d : ℝ) ^ (1 - δ / 2) / (8 * (Real.log (d : ℝ)) ^ 6)) := by
                rw [hrstep_eq, ← hpow_add]; field_simp [hlog_pos.ne']; ring
          _ ≤ (sStep (h + 1) : ℝ) * (L_rli : ℝ) :=
                mul_le_mul hs_lb hLrli_ge (by positivity) (Nat.cast_nonneg _)
      have h4m : 4000000 * (C + 4) ≤ Δ₀ / (32 * (Real.log (d : ℝ)) ^ 11) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      calc
        4000000 * (k' : ℝ) * (d : ℝ) ≤ 4000000 * ((C + 4) * (d : ℝ) ^ (2 - δ)) := by nlinarith
        _ = (d : ℝ) ^ (2 - δ) * (4000000 * (C + 4)) := by ring
        _ ≤ (d : ℝ) ^ (2 - δ) * (Δ₀ / (32 * (Real.log (d : ℝ)) ^ 11)) :=
              mul_le_mul_of_nonneg_left h4m (by positivity)
        _ ≤ (sStep (h + 1) : ℝ) * (L_rli : ℝ) := hmul_lb
    · have heq : h + 1 = H := by omega
      rw [heq, hsStepH]
      have hd20 : (d : ℝ) / 20 ≤ ((d / 10 : ℕ) : ℝ) := by
        rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 20)]
        exact_mod_cast (by omega : d ≤ (d / 10) * 20)
      have hmul_lb : (d : ℝ) ^ (2 - δ) * ((d : ℝ) ^ (δ / 2) / (160 * (Real.log (d : ℝ)) ^ 6)) ≤
          ((d / 10 : ℕ) : ℝ) * (L_rli : ℝ) := by
        have hpow : (d : ℝ) * (d : ℝ) ^ (1 - δ / 2) = (d : ℝ) ^ (2 - δ) * (d : ℝ) ^ (δ / 2) := by
          rw [mul_comm (d : ℝ), ← Real.rpow_add_one hd_pos.ne', ← Real.rpow_add hd_pos]
          congr 1; ring
        calc
          (d : ℝ) ^ (2 - δ) * ((d : ℝ) ^ (δ / 2) / (160 * (Real.log (d : ℝ)) ^ 6))
              = ((d : ℝ) / 20) * ((d : ℝ) ^ (1 - δ / 2) / (8 * (Real.log (d : ℝ)) ^ 6)) := by
                rw [← mul_div_assoc, ← hpow]; ring
          _ ≤ ((d / 10 : ℕ) : ℝ) * (L_rli : ℝ) :=
                mul_le_mul hd20 hLrli_ge (by positivity) (Nat.cast_nonneg _)
      have h4m : 4000000 * (C + 4) ≤ (d : ℝ) ^ (δ / 2) / (160 * (Real.log (d : ℝ)) ^ 6) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      calc
        4000000 * (k' : ℝ) * (d : ℝ) ≤ 4000000 * ((C + 4) * (d : ℝ) ^ (2 - δ)) := by nlinarith
        _ = (d : ℝ) ^ (2 - δ) * (4000000 * (C + 4)) := by ring
        _ ≤ (d : ℝ) ^ (2 - δ) * ((d : ℝ) ^ (δ / 2) / (160 * (Real.log (d : ℝ)) ^ 6)) :=
              mul_le_mul_of_nonneg_left h4m (by positivity)
        _ ≤ ((d / 10 : ℕ) : ℝ) * (L_rli : ℝ) := hmul_lb
  have hlhs_rew : (L_rli : ℝ) * (Real.log 2 * ((sStep (h + 1) : ℝ) / Real.log (d : ℝ))) +
      -((sStep (h + 1) : ℝ) * (L_rli : ℝ) / 1000000) =
      ((sStep (h + 1) : ℝ) * (L_rli : ℝ)) * (Real.log 2 / Real.log (d : ℝ) - 1 / 1000000) := by
    ring
  rw [hlhs_rew]
  have hcast : (((2 * k' * d : ℕ) : ℝ)) = 2 * (k' : ℝ) * (d : ℝ) := by push_cast; ring
  rw [hcast]
  have h1 :=
    mul_le_mul_of_nonneg_left hcoeff (by positivity : 0 ≤ (sStep (h + 1) : ℝ) * (L_rli : ℝ))
  have h2 : 2 * (k' : ℝ) * (d : ℝ) * Real.log 2 ≤ 2 * (k' : ℝ) * (d : ℝ) := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k') hd_pos.le, log_two_lt_one]
  linarith

private lemma covg_schedule_hfinal {d n K m_grp : ℕ} {δ s Δ₀ : ℝ}
    (hd100 : 100 ≤ d) (hlog_big : 2000000 ≤ Real.log (d : ℝ))
    (hs_eq : s = (d : ℝ) ^ (1 - δ / 2) * (Real.log (d : ℝ)) ^ 2)
    (hs200 : 200 < s) (hΔ₀_pos : 0 < Δ₀) (hn_le_dΔ : (n : ℝ) ≤ (d : ℝ) / Δ₀)
    (hK_exp : (K : ℝ) ≤ Real.exp (s / 8)) (hm_eq : m_grp = Nat.ceil (16 * s))
    (hfin1 : 40 * (Real.log (d : ℝ)) ^ 3 < (d : ℝ) ^ (δ / 2))
    (hfin2 : 80 * (Real.log (d : ℝ)) ^ 2 < Δ₀) :
    ((K * m_grp : ℕ) : ℝ) * ((d / 2 + 1 : ℕ) : ℝ) ^ n <
      Real.rpow 2 (((d / 10 : ℕ) : ℝ) / Real.log (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hlog_pos : 0 < Real.log (d : ℝ) := by linarith
  rw [rpow_two_eq_exp]
  have hm_le_exp : (m_grp : ℝ) ≤ Real.exp (s / 8) := by
    rw [hm_eq]
    have hm_lt : ((Nat.ceil (16 * s) : ℕ) : ℝ) < 16 * s + 1 := Nat.ceil_lt_add_one (by positivity)
    have h48 : 1 + s / 48 ≤ Real.exp (s / 48) := by linarith [Real.add_one_le_exp (s / 48)]
    have h6 : (1 + s / 48) ^ 6 ≤ Real.exp (s / 8) := by
      calc
        (1 + s / 48) ^ 6 ≤ (Real.exp (s / 48)) ^ 6 := pow_le_pow_left₀ (by positivity) h48 6
        _ = Real.exp (6 * (s / 48)) := (Real.exp_nat_mul _ 6).symm
        _ = Real.exp (s / 8) := by congr 1; ring
    have hpoly : 16 * s + 1 ≤ (1 + s / 48) ^ 6 := by
      have h1 : (4 : ℝ) ≤ s / 48 := by linarith
      have h5 : (1024 : ℝ) ≤ (s / 48) ^ 5 := by
        have := pow_le_pow_left₀ (by norm_num) h1 5
        norm_num at this; exact this
      have h6' : 1024 * (s / 48) ≤ (s / 48) ^ 6 := by
        have : (s / 48) ^ 6 = (s / 48) ^ 5 * (s / 48) := by ring
        rw [this]; nlinarith
      have hexpnd : (1 + s / 48) ^ 6 = 1 + 6 * (s / 48) + 15 * (s / 48) ^ 2 +
          20 * (s / 48) ^ 3 + 15 * (s / 48) ^ 4 + 6 * (s / 48) ^ 5 + (s / 48) ^ 6 := by ring
      have hnn : 0 ≤ 6 * (s / 48) + 15 * (s / 48) ^ 2 + 20 * (s / 48) ^ 3 +
          15 * (s / 48) ^ 4 + 6 * (s / 48) ^ 5 := by positivity
      linarith
    linarith
  have hdn_le : ((d / 2 + 1 : ℕ) : ℝ) ^ n ≤ Real.exp ((d : ℝ) * Real.log (d : ℝ) / Δ₀) := by
    have hd21 : ((d / 2 + 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : d / 2 + 1 ≤ d)
    calc
      ((d / 2 + 1 : ℕ) : ℝ) ^ n ≤ (d : ℝ) ^ n := pow_le_pow_left₀ (Nat.cast_nonneg _) hd21 n
      _ = Real.exp ((n : ℝ) * Real.log (d : ℝ)) := by
            rw [Real.exp_nat_mul, Real.exp_log hd_pos]
      _ ≤ Real.exp ((d : ℝ) * Real.log (d : ℝ) / Δ₀) := by
            refine Real.exp_le_exp.mpr ?_
            rw [mul_div_right_comm]
            exact mul_le_mul_of_nonneg_right hn_le_dΔ hlog_pos.le
  have hd20 : (d : ℝ) / 20 ≤ ((d / 10 : ℕ) : ℝ) := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 20)]
    exact_mod_cast (by omega : d ≤ (d / 10) * 20)
  have hexp_lt : s / 4 + (d : ℝ) * Real.log (d : ℝ) / Δ₀ <
      Real.log 2 * (((d / 10 : ℕ) : ℝ) / Real.log (d : ℝ)) := by
    have hrhs_lb : (d : ℝ) / (40 * Real.log (d : ℝ)) ≤
        Real.log 2 * (((d / 10 : ℕ) : ℝ) / Real.log (d : ℝ)) := by
      calc
        (d : ℝ) / (40 * Real.log (d : ℝ))
            = (1 / 2 : ℝ) * (((d : ℝ) / 20) / Real.log (d : ℝ)) := by ring
        _ ≤ Real.log 2 * (((d / 10 : ℕ) : ℝ) / Real.log (d : ℝ)) :=
              mul_le_mul half_le_log_two (div_le_div_of_nonneg_right hd20 hlog_pos.le)
                (by positivity) (by positivity)
    have ha : s / 4 < (d : ℝ) / (80 * Real.log (d : ℝ)) := by
      rw [hs_eq]
      have hpow : (d : ℝ) ^ (1 - δ / 2) * (d : ℝ) ^ (δ / 2) = (d : ℝ) := by
        rw [← Real.rpow_add hd_pos]; ring_nf; exact Real.rpow_one _
      rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 4) (by positivity)]
      have hmul := mul_lt_mul_of_pos_left hfin1 (Real.rpow_pos_of_pos hd_pos (1 - δ / 2))
      nlinarith
    have hb : (d : ℝ) * Real.log (d : ℝ) / Δ₀ < (d : ℝ) / (80 * Real.log (d : ℝ)) := by
      rw [div_lt_div_iff₀ hΔ₀_pos (by positivity)]
      have hmul := mul_lt_mul_of_pos_left hfin2 hd_pos
      nlinarith
    have hsum_eq : (d : ℝ) / (80 * Real.log (d : ℝ)) + (d : ℝ) / (80 * Real.log (d : ℝ)) =
        (d : ℝ) / (40 * Real.log (d : ℝ)) := by ring
    linarith
  calc
    ((K * m_grp : ℕ) : ℝ) * ((d / 2 + 1 : ℕ) : ℝ) ^ n
        = (K : ℝ) * (m_grp : ℝ) * ((d / 2 + 1 : ℕ) : ℝ) ^ n := by push_cast; ring
    _ ≤ (Real.exp (s / 8) * Real.exp (s / 8)) * Real.exp ((d : ℝ) * Real.log (d : ℝ) / Δ₀) :=
          mul_le_mul (mul_le_mul hK_exp hm_le_exp (Nat.cast_nonneg _) (Real.exp_nonneg _))
            hdn_le (by positivity) (by positivity)
    _ = Real.exp (s / 4 + (d : ℝ) * Real.log (d : ℝ) / Δ₀) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ < Real.exp (Real.log 2 * (((d / 10 : ℕ) : ℝ) / Real.log (d : ℝ))) :=
          Real.exp_lt_exp.mpr hexp_lt

private lemma covg_schedule_K_m {d s₀ : ℕ} {δ s : ℝ}
    (hd100 : 100 ≤ d) (hlog_big : 2000000 ≤ Real.log (d : ℝ))
    (hs_eq : s = (d : ℝ) ^ (1 - δ / 2) * (Real.log (d : ℝ)) ^ 2)
    (hs200 : 200 < s) (hs0_le : (s₀ : ℝ) ≤ (d : ℝ) ^ (1 - δ / 2)) :
    let K : ℕ := Nat.ceil (Real.rpow 2 ((s₀ : ℝ) / Real.log (d : ℝ)))
    let m_grp : ℕ := Nat.ceil (16 * s)
    (K : ℝ) ≤ Real.exp (s / 8) ∧ (K : ℝ) * (7 / 8 : ℝ) ^ m_grp ≤ 1 / 2 := by
  intro K m_grp
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hlog_pos : 0 < Real.log (d : ℝ) := by linarith
  have hK_exp : (K : ℝ) ≤ Real.exp (s / 8) := by
    have hrpow_le : Real.rpow 2 ((s₀ : ℝ) / Real.log (d : ℝ)) ≤ Real.exp (s / 16) := by
      rw [rpow_two_eq_exp]
      refine Real.exp_le_exp.mpr ?_
      have h1 : Real.log 2 * ((s₀ : ℝ) / Real.log (d : ℝ)) ≤
          (d : ℝ) ^ (1 - δ / 2) / Real.log (d : ℝ) := by
        calc
          Real.log 2 * ((s₀ : ℝ) / Real.log (d : ℝ))
              ≤ 1 * ((d : ℝ) ^ (1 - δ / 2) / Real.log (d : ℝ)) :=
                mul_le_mul log_two_lt_one.le (div_le_div_of_nonneg_right hs0_le hlog_pos.le)
                  (by positivity) (by norm_num)
          _ = (d : ℝ) ^ (1 - δ / 2) / Real.log (d : ℝ) := one_mul _
      have h2 : (d : ℝ) ^ (1 - δ / 2) / Real.log (d : ℝ) ≤ s / 16 := by
        rw [hs_eq, div_le_div_iff₀ hlog_pos (by norm_num : (0 : ℝ) < 16)]
        have h3 : (16 : ℝ) ≤ (Real.log (d : ℝ)) ^ 3 := by
          have : (2 : ℝ) ^ 3 ≤ (Real.log (d : ℝ)) ^ 3 :=
            pow_le_pow_left₀ (by norm_num) (by linarith) 3
          nlinarith [show (2 : ℝ) ^ 3 = 8 by norm_num]
        nlinarith [Real.rpow_pos_of_pos hd_pos (1 - δ / 2)]
      exact h1.trans h2
    have hK_lt : (K : ℝ) < Real.rpow 2 ((s₀ : ℝ) / Real.log (d : ℝ)) + 1 :=
      Nat.ceil_lt_add_one (Real.rpow_nonneg (by norm_num) ((s₀ : ℝ) / Real.log (d : ℝ)))
    have hexp_s16 : (2 : ℝ) ≤ Real.exp (s / 16) := by
      linarith [Real.add_one_le_exp (1 : ℝ),
        Real.exp_le_exp.mpr (by linarith : (1 : ℝ) ≤ s / 16)]
    have hsq : Real.exp (s / 8) = Real.exp (s / 16) * Real.exp (s / 16) := by
      rw [← Real.exp_add]; congr 1; ring
    nlinarith
  have hKm : (K : ℝ) * (7 / 8 : ℝ) ^ m_grp ≤ 1 / 2 := by
    have h78 : (7 / 8 : ℝ) ≤ Real.exp (-(1 / 8 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 8 : ℝ))]
    have hpow78 : (7 / 8 : ℝ) ^ m_grp ≤ Real.exp (-(2 * s)) := by
      calc
        (7 / 8 : ℝ) ^ m_grp ≤ (Real.exp (-(1 / 8 : ℝ))) ^ m_grp :=
          pow_le_pow_left₀ (by norm_num) h78 m_grp
        _ = Real.exp (-((m_grp : ℝ) / 8)) := by rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ Real.exp (-(2 * s)) := by
              refine Real.exp_le_exp.mpr ?_
              linarith [Nat.le_ceil (16 * s)]
    calc
      (K : ℝ) * (7 / 8 : ℝ) ^ m_grp
          ≤ Real.exp (s / 8) * Real.exp (-(2 * s)) :=
            mul_le_mul hK_exp hpow78 (by positivity) (Real.exp_nonneg _)
      _ = Real.exp (-(15 * s / 8)) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ 1 / 2 := by
            have he1 : (2 : ℝ) ≤ Real.exp (15 * s / 8) := by
              linarith [Real.add_one_le_exp (1 : ℝ),
                Real.exp_le_exp.mpr (by linarith : (1 : ℝ) ≤ 15 * s / 8)]
            rw [Real.exp_neg]
            exact (inv_anti₀ (by norm_num) he1).trans_eq (by norm_num)
  exact ⟨hK_exp, hKm⟩

/-! ### 3. Theorem 4.1: Lower Bound for the Correlated Orthogonal Vector Game -/

/-- **Theorem 4.1 (Generalized accuracy form, `main.tex:1013-1018`)**: for every `δ ∈ (0, 1)`
and `C > 0`, there exists `d₀` such that for all `d ≥ d₀`, `k ≤ C * d^(1 - δ)`,
`0 ≤ ξ ≤ 2 * d^2 * exp(-(log d)^5)`, and any deterministic `(k, n)`-COVG protocol solving the
`(d^(1 - δ / 2) * (log d)^2, ξ)`-game with probability at least `1 / 2`, we must have
`d * exp(-log d / log (log d)) ≤ n`. -/
theorem covg_lower_bound_of_le {δ C : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hC : 0 < C) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ (k n : ℕ) (ξ : ℝ),
      (k : ℝ) ≤ C * (d : ℝ) ^ (1 - δ) →
      0 ≤ ξ →
      ξ ≤ 2 * (d : ℝ) ^ 2 * Real.exp (-((Real.log (d : ℝ)) ^ 5)) →
      ∀ P : DetCOVGProtocol d k n,
        P.Succeeds ((d : ℝ) ^ (1 - δ / 2) * (Real.log (d : ℝ)) ^ 2) ξ (1 / 2) →
        (d : ℝ) * Real.exp (-(Real.log (d : ℝ) / Real.log (Real.log (d : ℝ)))) ≤ (n : ℝ) := by
  have h1d : 0 < 1 - δ := by linarith
  have hev := covg_asymptotic_thresholds (C := C) hδ0 hδ1
  rw [eventually_atTop] at hev
  obtain ⟨d₀, hd₀⟩ := hev
  refine ⟨d₀, fun d hd k n ξ hk hξ0 hξ P hP => ?_⟩
  obtain ⟨hd100, hlog_big, hllog_big, hs0_4, hs0_d, hLrli_big, hrstep_big, hllsq,
    hadv1, hadv2, hfin1, hfin2, hs200, hsmall_exp⟩ := hd₀ d hd
  by_contra hn_lt
  push Not at hn_lt
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hlog_pos : 0 < Real.log (d : ℝ) := by linarith only [hlog_big]
  set s : ℝ := (d : ℝ) ^ (1 - δ / 2) * (Real.log (d : ℝ)) ^ 2
  set Δ₀ : ℝ := Real.exp (Real.log (d : ℝ) / Real.log (Real.log (d : ℝ)))
  have hΔ₀_pos : 0 < Δ₀ := Real.exp_pos _
  set r_step : ℝ := Δ₀ / (Real.log (d : ℝ)) ^ 5
  have hrstep_ge40 : 40 < r_step := (lt_div_iff₀ (by positivity)).mpr hrstep_big
  have hn_le_dΔ : (n : ℝ) ≤ (d : ℝ) / Δ₀ := by
    have hrew : (d : ℝ) * Real.exp (-(Real.log (d : ℝ) / Real.log (Real.log (d : ℝ)))) =
        (d : ℝ) / Δ₀ := by
      dsimp only [Δ₀]; rw [Real.exp_neg, ← div_eq_mul_inv]
    linarith only [hn_lt, hrew]
  have h10n_le_d : 10 * n ≤ d := by
    have hΔ10 : (10 : ℝ) ≤ Δ₀ := by
      have h1 : (1 : ℝ) ≤ (Real.log (d : ℝ)) ^ 5 := one_le_pow₀ (by linarith only [hlog_big])
      nlinarith only [hrstep_big, h1]
    have : 10 * (n : ℝ) ≤ (d : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hn_le_dΔ (by norm_num : (0 : ℝ) ≤ 10)
      have hdiv : 10 * ((d : ℝ) / Δ₀) ≤ (d : ℝ) := by
        rw [mul_div_assoc', div_le_iff₀ hΔ₀_pos]; nlinarith only [hΔ10, hd_pos]
      exact hmul.trans hdiv
    exact_mod_cast this
  set k' : ℕ := max k 3
  have hk'3 : 3 ≤ k' := le_max_right k 3
  have hk'_le : (k' : ℝ) ≤ (C + 4) * (d : ℝ) ^ (1 - δ) := by
    have hd1d : 1 ≤ (d : ℝ) ^ (1 - δ) :=
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ d)) h1d.le
    rcases le_total k 3 with hle | hge
    · dsimp only [k']; rw [max_eq_right hle]; norm_num; nlinarith only [hd1d, hC]
    · dsimp only [k']; rw [max_eq_left hge]; nlinarith only [hk, hd1d]
  let P' : DetCOVGProtocol d k' n := P.padMsg (le_max_left k 3)
  have hP' : P'.Succeeds s ξ (1 / 2) := P.padMsg_succeeds (le_max_left k 3) hP
  set s₀ : ℕ := Nat.floor ((d : ℝ) ^ (1 - δ / 2))
  have hs0_le : (s₀ : ℝ) ≤ (d : ℝ) ^ (1 - δ / 2) := Nat.floor_le (by positivity)
  have hs0_ge : (1 / 2 : ℝ) * (d : ℝ) ^ (1 - δ / 2) ≤ (s₀ : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((d : ℝ) ^ (1 - δ / 2))
    linarith only [hlt, hs0_4]
  have hs0_pos : (2 : ℝ) ≤ (s₀ : ℝ) := by linarith only [hs0_ge, hs0_4]
  obtain ⟨H, hH_ge1, hH_lt_d, hH_ge_d10, hH_min, h8H_le⟩ :=
    covg_exists_horizon hδ1 hd100 hlog_big hllog_big hs0_4 hs0_d hrstep_big hllsq
  let sStep : ℕ → ℕ := fun h => if h < H then Nat.floor ((s₀ : ℝ) * r_step ^ h) else d / 10
  have hsStep0 : sStep 0 = s₀ := by
    have h0H : 0 < H := by omega
    simp only [sStep, h0H, ↓reduceIte, pow_zero, mul_one, Nat.floor_natCast]
  have hsStepH : sStep H = d / 10 := by simp [sStep]
  have hsStep_le : ∀ h < H, (sStep h : ℝ) ≤ (s₀ : ℝ) * r_step ^ h := fun h hh => by
    simp only [sStep, hh, ↓reduceIte]; exact Nat.floor_le (by positivity)
  have hsStep_ge_half : ∀ h < H, (1 / 2 : ℝ) * ((s₀ : ℝ) * r_step ^ h) ≤ (sStep h : ℝ) := by
    intro h hh
    simp only [sStep, hh, ↓reduceIte]
    have h1 : (1 : ℝ) ≤ r_step ^ h := one_le_pow₀ (by linarith only [hrstep_ge40])
    nlinarith only [hs0_pos, h1, Nat.lt_floor_add_one ((s₀ : ℝ) * r_step ^ h)]
  have hsStep_ge_s0 : ∀ h < H, (s₀ : ℝ) ≤ (sStep h : ℝ) := by
    intro h hh
    simp only [sStep, hh, ↓reduceIte]
    have hge : (s₀ : ℝ) ≤ (s₀ : ℝ) * r_step ^ h :=
      le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ (by linarith only [hrstep_ge40]))
    exact_mod_cast (Nat.le_floor hge)
  have hsStep_ratio : ∀ h < H, (sStep (h + 1) : ℝ) ≤ 2 * (sStep h : ℝ) * r_step := by
    intro h hh
    have hstep_ub : (sStep (h + 1) : ℝ) ≤ (s₀ : ℝ) * r_step ^ (h + 1) := by
      by_cases hh1 : h + 1 < H
      · exact hsStep_le (h + 1) hh1
      · have heq : h + 1 = H := by omega
        rw [heq, hsStepH]
        have hd10 : ((d / 10 : ℕ) : ℝ) ≤ (d : ℝ) / 10 := by
          rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 10)]
          exact_mod_cast Nat.div_mul_le_self d 10
        exact hd10.trans hH_ge_d10
    have h1 := hsStep_ge_half h hh
    rw [pow_succ, ← mul_assoc] at hstep_ub
    have hmul := mul_le_mul_of_nonneg_right h1 (by linarith only [hrstep_ge40] : 0 ≤ r_step)
    linarith only [hstep_ub, hmul]
  have hsSum_lt : ∀ m < H, (sSum sStep m : ℝ) ≤ (3 / 2 : ℝ) * ((s₀ : ℝ) * r_step ^ m) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
        intro hm
        rw [sSum_succ, Nat.cast_add]
        have h1 := ih (by omega)
        have h2 := hsStep_le (m + 1) hm
        have hpow : (s₀ : ℝ) * r_step ^ (m + 1) = ((s₀ : ℝ) * r_step ^ m) * r_step := by
          rw [pow_succ, mul_assoc]
        have hnn : 0 ≤ (s₀ : ℝ) * r_step ^ m :=
          mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith only [hrstep_ge40]) m)
        have h3 : (3 / 2 : ℝ) * ((s₀ : ℝ) * r_step ^ m) ≤
            (1 / 2 : ℝ) * (((s₀ : ℝ) * r_step ^ m) * r_step) := by
          nlinarith only [hrstep_ge40, hnn]
        linarith only [h1, h2, hpow, h3]
  have hsSumH_le_r : (sSum sStep H : ℝ) ≤ (d : ℝ) / 4 := by
    have hH_eq : H = (H - 1) + 1 := (Nat.sub_add_cancel hH_ge1).symm
    have hrec : sSum sStep H = sSum sStep (H - 1) + sStep H := by
      conv_lhs => rw [hH_eq]
      rw [sSum_succ, ← hH_eq]
    rw [hrec, Nat.cast_add, hsStepH]
    have hprev := (hsSum_lt (H - 1) (by omega)).trans
      (mul_le_mul_of_nonneg_left (hH_min (H - 1) (by omega)).le (by norm_num))
    have hd10 : ((d / 10 : ℕ) : ℝ) ≤ (d : ℝ) / 10 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 10)]
      exact_mod_cast Nat.div_mul_le_self d 10
    linarith only [hprev, hd10]
  have hsumH_le : sSum sStep H ≤ d / 2 := by
    have h4 : sSum sStep H * 4 ≤ d := by
      exact_mod_cast (by linarith only [hsSumH_le_r] : (sSum sStep H : ℝ) * 4 ≤ d)
    omega
  have hsumH : (d : ℝ) / 10 ≤ ((d / 2 - sSum sStep H : ℕ) : ℝ) := by
    have h4 : sSum sStep H * 4 ≤ d := by
      exact_mod_cast (by linarith only [hsSumH_le_r] : (sSum sStep H : ℝ) * 4 ≤ d)
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 10)]
    exact_mod_cast (by omega : d ≤ (d / 2 - sSum sStep H) * 10)
  set L_rli : ℕ := Nat.floor (s / (4 * (Real.log (d : ℝ)) ^ 8))
  have hLrli_eq : s / (4 * (Real.log (d : ℝ)) ^ 8) =
      (d : ℝ) ^ (1 - δ / 2) / (4 * (Real.log (d : ℝ)) ^ 6) := by
    dsimp only [s]; field_simp [hlog_pos.ne']
  have hLrli_le : (L_rli : ℝ) ≤ (d : ℝ) ^ (1 - δ / 2) / (4 * (Real.log (d : ℝ)) ^ 6) := by
    rw [← hLrli_eq]; exact Nat.floor_le (by positivity)
  have hLrli_ge : (d : ℝ) ^ (1 - δ / 2) / (8 * (Real.log (d : ℝ)) ^ 6) ≤ (L_rli : ℝ) := by
    have hge4m : (4000000 : ℝ) < (d : ℝ) ^ (1 - δ / 2) / (4 * (Real.log (d : ℝ)) ^ 6) := by
      rw [lt_div_iff₀ (by positivity)]; linarith only [hLrli_big]
    have hlt : s / (4 * (Real.log (d : ℝ)) ^ 8) < (L_rli : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [hLrli_eq] at hlt
    have htwo : (d : ℝ) ^ (1 - δ / 2) / (4 * (Real.log (d : ℝ)) ^ 6) =
        2 * ((d : ℝ) ^ (1 - δ / 2) / (8 * (Real.log (d : ℝ)) ^ 6)) := by ring
    linarith only [hge4m, hlt, htwo]
  have hL_2m : 2000000 ≤ L_rli := by
    have h2m : (2000000 : ℝ) < (d : ℝ) ^ (1 - δ / 2) / (8 * (Real.log (d : ℝ)) ^ 6) := by
      rw [lt_div_iff₀ (by positivity)]; linarith only [hLrli_big]
    exact_mod_cast (le_trans h2m.le hLrli_ge)
  have hLd : L_rli ≤ d := by
    have hden : (1 : ℝ) ≤ 4 * (Real.log (d : ℝ)) ^ 6 := by
      have h1 : (1 : ℝ) ≤ (Real.log (d : ℝ)) ^ 6 := one_le_pow₀ (by linarith only [hlog_big])
      linarith only [h1]
    have h1 : (L_rli : ℝ) ≤ (d : ℝ) ^ (1 - δ / 2) :=
      hLrli_le.trans (div_le_self (by positivity) hden)
    have h2 : (L_rli : ℝ) ≤ (d : ℝ) := h1.trans (by linarith only [hs0_4, hs0_d])
    exact_mod_cast h2
  set K : ℕ := Nat.ceil (Real.rpow 2 ((s₀ : ℝ) / Real.log (d : ℝ)))
  set m_grp : ℕ := Nat.ceil (16 * s)
  have hK_ge : Real.rpow 2 ((sStep 0 : ℝ) / Real.log (d : ℝ)) ≤ (K : ℝ) := by
    rw [hsStep0]; exact Nat.le_ceil _
  obtain ⟨hK_exp, hKm⟩ := covg_schedule_K_m hd100 hlog_big rfl hs200 hs0_le
  have hdel := covg_schedule_hdel hd100 hlog_big hΔ₀_pos rfl hrstep_big hn_le_dΔ hsStep_ratio
  have hgrid := covg_schedule_hgrid hd100 hlog_big h8H_le hLrli_le
    (fun h hh => hs0_ge.trans (hsStep_ge_s0 h hh))
  have hsmall := covg_schedule_hsmall hd100 hlog_big h8H_le hsmall_exp hξ0 hξ
  have hadv := covg_schedule_hadv hd100 hlog_big rfl hrstep_ge40 hk'_le hs0_ge hsStepH
    hsStep_ge_half hLrli_ge hadv1 hadv2
  have hfinal : ((K * m_grp : ℕ) : ℝ) * ((d / 2 + 1 : ℕ) : ℝ) ^ n <
      Real.rpow 2 ((sStep H : ℝ) / Real.log (d : ℝ)) := by
    rw [hsStepH]
    exact covg_schedule_hfinal hd100 hlog_big rfl hs200 hΔ₀_pos hn_le_dΔ hK_exp rfl hfin1 hfin2
  exact covg_no_protocol_of_schedule (by omega) hk'3 hH_lt_d hL_2m hLd h10n_le_d sStep
    (by linarith only [hs200]) hξ0 hK_exp hKm hsumH hsumH_le hK_ge hdel hgrid hsmall hadv hfinal
    P' hP'

/-- **Theorem 4.1 (`main.tex:1013-1018`, literal statement)**: for any `δ ∈ (0, 1)` and `C > 0`,
there exists `d₀` such that for all `d ≥ d₀`, `k ≤ C * d^(1 - δ)`, any deterministic
`(k, n)`-COVG protocol solving the `(d^(1 - δ / 2) * (log d)^2, 2 * exp(-(log d)^5))`-game with
probability at least `1 / 2` requires `n ≥ d * exp(-log d / log (log d))`. -/
theorem covg_lower_bound {δ C : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hC : 0 < C) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ (k n : ℕ),
      (k : ℝ) ≤ C * (d : ℝ) ^ (1 - δ) →
      ∀ P : DetCOVGProtocol d k n,
        P.Succeeds ((d : ℝ) ^ (1 - δ / 2) * (Real.log (d : ℝ)) ^ 2)
          (2 * Real.exp (-((Real.log (d : ℝ)) ^ 5))) (1 / 2) →
        (d : ℝ) * Real.exp (-(Real.log (d : ℝ) / Real.log (Real.log (d : ℝ)))) ≤ (n : ℝ) := by
  obtain ⟨d₀, hd₀⟩ := covg_lower_bound_of_le hδ0 hδ1 hC
  refine ⟨max d₀ 2, fun d hd k n hk P hP => ?_⟩
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
    nlinarith
  have hξ : 2 * Real.exp (-((Real.log (d : ℝ)) ^ 5)) ≤
      2 * (d : ℝ) ^ 2 * Real.exp (-((Real.log (d : ℝ)) ^ 5)) := by
    nlinarith [Real.exp_pos (-((Real.log (d : ℝ)) ^ 5))]
  exact hd₀ d (le_trans (le_max_left _ _) hd) k n _ hk (by positivity) hξ P hP

/-! ### 4. Remark 2.2 & Joint Non-Vacuity Witness for `DetCOVGProtocol` -/

/-- **Remark 2.2 (`main.tex:421-425`) & non-vacuity witness for `DetCOVGProtocol`**: for `d = 2`,
`k = 0`, `n = 1` (sending all `d / 2 = 1` rows of `A` in Round 3), there exists a deterministic
unit-output `(0, 1)`-COVG protocol solving the `(2, 0)`-game with probability at least `1 / 2`. -/
theorem exists_nontrivial_detCOVGProtocol_fullRows :
    ∃ P : DetCOVGProtocol 2 0 1, P.IsUnitOutput ∧ P.Succeeds 2 0 (1 / 2) := by
  classical
  let orthOf : (Fin 2 → Bool) → EuclideanSpace ℝ (Fin 2) := fun r =>
    WithLp.toLp 2 fun j : Fin 2 =>
      if j = 0 then (Real.sqrt 2)⁻¹ * (if r 1 then (-1 : ℝ) else 1)
      else (Real.sqrt 2)⁻¹ * (if r 0 then (1 : ℝ) else -1)
  have horth_norm : ∀ r : Fin 2 → Bool, ‖orthOf r‖ = 1 := by
    intro r
    have hsq : ‖orthOf r‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [orthOf, Real.norm_eq_abs, sq_abs]
      cases r 0 <;> cases r 1 <;> norm_num
    nlinarith [norm_nonneg (orthOf r)]
  let P : DetCOVGProtocol 2 0 1 :=
    { msg := fun _ _ => false
      rows := fun A _ _ => some (A 0)
      rows_mem := fun _ _ _ _ hr => ⟨0, Option.some.inj hr⟩
      bobOut := fun _ _ R =>
        match R 0 with
        | some r => orthOf r
        | none => EuclideanSpace.single (0 : Fin 2) 1
      bobOut_mem_ball := fun _ _ R => by
        rw [mem_unitBall_iff]
        cases R 0 with
        | none => simp
        | some r => rw [horth_norm r] }
  refine ⟨P, ?_, ?_⟩
  · rw [DetCOVGProtocol.isUnitOutput_iff]
    intro _ _ R
    dsimp only [P]
    cases R 0 with
    | none => simp
    | some r => exact horth_norm r
  · rw [DetCOVGProtocol.succeeds_iff, DetCOVGProtocol.successProb_eq]
    have hA_slice : ∀ A : SignMatrix 1 2,
        (1 / 2 : ℝ) ≤ uniformProb (fun v : Fin 2 → Bool => P.SucceedsOn 2 0 A v) := by
      intro A
      have horthA : matMulInfNorm A (orthOf (A 0)) = 0 := by
        apply le_antisymm _ (matMulInfNorm_nonneg _ _)
        rw [matMulInfNorm_le_iff _ _ le_rfl]
        intro i
        have hi : i = 0 := Fin.eq_zero i
        subst hi
        rw [rowVec_eq_rademacher, PiLp.inner_apply, Fin.sum_univ_two]
        simp only [RCLike.inner_apply, conj_trivial, orthOf, rademacherEuclideanVec_apply]
        cases A 0 0 <;> cases A 0 1 <;> norm_num
      let v₁ : Fin 2 → Bool := fun j => if j = 0 then !(A 0 1) else A 0 0
      let v₂ : Fin 2 → Bool := fun j => if j = 0 then A 0 1 else !(A 0 0)
      have hv_ne : v₁ ≠ v₂ := by
        intro h
        have h0 := congrFun h 0
        simp only [v₁, v₂, ↓reduceIte] at h0
        cases hA : A 0 1 <;> simp [hA] at h0
      have hv_succ : ∀ v, v ∈ ({v₁, v₂} : Finset (Fin 2 → Bool)) → P.SucceedsOn 2 0 A v := by
        intro v hv
        rw [DetCOVGProtocol.succeedsOn_iff, DetCOVGProtocol.output_eq]
        change matMulInfNorm A (orthOf (A 0)) ≤ 0 ∧
          Real.sqrt (2 / (2 : ℝ)) ≤ |⟪rademacherSphereVec 2 v, orthOf (A 0)⟫_ℝ|
        refine ⟨horthA.le, ?_⟩
        rw [div_self (by norm_num), Real.sqrt_one]
        rw [Finset.mem_insert, Finset.mem_singleton] at hv
        rw [rademacherSphereVec_def, inner_smul_left, starRingEnd_apply, star_trivial,
          PiLp.inner_apply, Fin.sum_univ_two]
        simp only [RCLike.inner_apply, conj_trivial, orthOf, rademacherEuclideanVec_apply]
        have hpos_abs : |Real.sqrt 2|⁻¹ * |(Real.sqrt 2)⁻¹ + (Real.sqrt 2)⁻¹| = 1 := by
          rw [abs_of_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)),
            abs_of_pos (by positivity)]
          field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
          norm_num
        have hneg_abs : |Real.sqrt 2|⁻¹ * |-(Real.sqrt 2)⁻¹ + -(Real.sqrt 2)⁻¹| = 1 := by
          rw [show -(Real.sqrt 2)⁻¹ + -(Real.sqrt 2)⁻¹ =
              -((Real.sqrt 2)⁻¹ + (Real.sqrt 2)⁻¹) by ring, abs_neg]
          exact hpos_abs
        rcases hv with rfl | rfl <;>
        · simp only [v₁, v₂, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff]
          cases A 0 0 <;> cases A 0 1 <;> norm_num <;>
            first | rw [hpos_abs] | rw [hneg_abs]
      rw [uniformProb_eq_div, countPred_eq_card_filter]
      have hcard_ge :
          2 ≤ (Finset.univ.filter fun v : Fin 2 → Bool => P.SucceedsOn 2 0 A v).card := by
        have hsub : ({v₁, v₂} : Finset (Fin 2 → Bool)) ⊆
            Finset.univ.filter (fun v : Fin 2 → Bool => P.SucceedsOn 2 0 A v) := by
          intro v hv; exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_succ v hv⟩
        calc
          2 = ({v₁, v₂} : Finset (Fin 2 → Bool)).card := (Finset.card_pair hv_ne).symm
          _ ≤ _ := Finset.card_le_card hsub
      have htot : Fintype.card (Fin 2 → Bool) = 4 := by simp
      rw [htot]
      have : (2 : ℝ) ≤ ((Finset.univ.filter fun v : Fin 2 → Bool =>
          P.SucceedsOn 2 0 A v).card : ℝ) := by exact_mod_cast hcard_ge
      linarith
    rw [uniformProb_eq_div, countPred_eq_card_filter, Fintype.card_prod, Nat.cast_mul]
    have hsum : ((Finset.univ.filter fun p : SignMatrix (2 / 2) 2 × (Fin 2 → Bool) =>
        P.SucceedsOn 2 0 p.1 p.2).card : ℝ) =
        ∑ A : SignMatrix 1 2, (countPred (fun v : Fin 2 → Bool => P.SucceedsOn 2 0 A v) : ℝ) := by
      rw [← Nat.cast_sum]
      congr 1
      simp_rw [countPred_eq_card_filter]
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) (fun p hp => ?_)
        (fun _ _ _ _ h => Prod.ext (congrArg Sigma.fst h) (by simpa using congrArg Sigma.snd h))
        (fun p hp => ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩
      · simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter] at hp
        exact ⟨(p.1, p.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, rfl⟩
    rw [hsum, le_div_iff₀ (by positivity)]
    have hv_pos : (0 : ℝ) < Fintype.card (Fin 2 → Bool) := Nat.cast_pos.mpr Fintype.card_pos
    calc
      (1 / 2 : ℝ) * ((Fintype.card (SignMatrix (2 / 2) 2) : ℝ) *
          (Fintype.card (Fin 2 → Bool) : ℝ))
          = ∑ _A : SignMatrix 1 2, (1 / 2 : ℝ) * (Fintype.card (Fin 2 → Bool) : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      _ ≤ ∑ A : SignMatrix 1 2,
            (countPred (fun v : Fin 2 → Bool => P.SucceedsOn 2 0 A v) : ℝ) := by
            refine Finset.sum_le_sum fun A _ => ?_
            have hA := hA_slice A
            rw [uniformProb_eq_div, le_div_iff₀ hv_pos] at hA
            exact hA

end Papers.arxiv_2306_12534
