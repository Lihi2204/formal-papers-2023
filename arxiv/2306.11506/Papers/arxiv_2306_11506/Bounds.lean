module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Taylor Brysiewicz, Jonathan D. Hauenstein, and Caroline Hills,
"Max-convolution through numerics and tropical geometry", arXiv:2306.11506,
https://arxiv.org/abs/2306.11506. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2306_11506.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Log-Sum-Exp and Ratio-Approximation Error Bounds

This module formalizes Section 3.1 (log-sum-exp and ratio error bounds, integer rounding
thresholds, asymptotic convergence rates, and the crossover comparison in Remark 3.5, together
with the Section 6.3 clustering specialization) of Taylor Brysiewicz, Jonathan D. Hauenstein, and
Caroline Hills, *Max-convolution through numerics and tropical geometry* (`arXiv:2306.11506`).

## Main declarations

- **Log-sum-exp error bounds**: `ltBounds`, `ltBounds_rat`,
  `ltBounds_int`, `floor_logApprox_int_eq`, `ltBounds_int_of_maxMult_eq_one`,
  `floor_logApprox_int_add_one`, and Example 3.2: `ex32Vec1`, `ex32Vec2`,
  `ex32Vec1_logApprox_mem`, `ex32Vec2_logApprox_mem`.
- **Ratio approximation error bounds**: `rtBounds`,
  `rtBounds_of_numDistinct_eq_one`, `rtBounds_rat`, `rtBounds_int`, `ceil_ratioApprox_int_eq`,
  Example 3.4 (`ex32Vec2_ratioApprox_mem`), and the Section 6.3 clustering specialization
  (`rtBounds_cluster_heuristic`).
- **Asymptotic rates and crossover comparison (Remark 3.5)**:
  `isBigO_logApprox_sub_vecMax`, `isBigO_logApprox_sub_vecMax_of_maxMult_eq_one`,
  `isBigO_vecMax_sub_ratioApprox`, `rtBound_le_ltBound_iff`, `rtBound_eq_ltBound_pairs`.

## Source correspondence

- Theorem 3.1: `ltBounds`, `ltBounds_rat`, `ltBounds_int`,
  `floor_logApprox_int_eq`, `ltBounds_int_of_maxMult_eq_one`, `floor_logApprox_int_add_one`.
- Example 3.2: `ex32Vec1`, `ex32Vec2`,
  `ex32Vec1_logApprox_mem`, `ex32Vec2_logApprox_mem`.
- Theorem 3.3: `rtBounds`, `rtBounds_of_numDistinct_eq_one`,
  `rtBounds_rat`, `rtBounds_int`, `ceil_ratioApprox_int_eq`.
- Example 3.4: `ex32Vec2_ratioApprox_mem`.
- Remark 3.5: `isBigO_logApprox_sub_vecMax`, `isBigO_logApprox_sub_vecMax_of_maxMult_eq_one`,
  `isBigO_vecMax_sub_ratioApprox`, `rtBound_le_ltBound_iff`, `rtBound_eq_ltBound_pairs`.
- Section 6.3 clustering heuristic: `rtBounds_cluster_heuristic`.

## Formalization Notes

- In Theorem 3.1, when `μ_M = 1`, the quadratic root
  `(1 + √(1 + 4(n - 1))) / 2 = 1/2 + √(n - 3/4)` is strictly smaller than `1/2 + √n`, so
  `t > 1/2 + √n` holds as a valid (slightly relaxed) sufficient bound.
- In Theorem 3.3, the second gap `g_2 = M - w_2` in exponents `1 / g_2`
  requires at least two distinct entries (`2 ≤ numDistinct v`, ensuring `g_2 > 0`); when
  `numDistinct v = 1`, `R_v(t) = M` identically for all `t > 0`.
-/

@[expose] public section

open Asymptotics Filter Topology

namespace Papers.arxiv_2306_11506

section HelperLemmas

private lemma card_filter_lt_vecMax_real {n : ℕ} [NeZero n] (v : Fin n → ℝ) :
    ((Finset.univ.filter fun i ↦ v i < vecMax v).card : ℝ) = n - maxMult v := by
  have hle : maxMult v ≤ n := maxMult_le v
  rw [card_filter_lt_vecMax v, Nat.cast_sub hle]

private lemma sum_filter_lt_rpow_le {n : ℕ} [NeZero n] (v : Fin n → ℝ)
    {t : ℝ} (ht : 1 < t) :
    ∑ i ∈ Finset.univ.filter (fun i ↦ v i < vecMax v), t ^ (v i - vecMax v) ≤
      (n - maxMult v : ℝ) * t ^ (-secondGap v) := by
  calc
    ∑ i ∈ Finset.univ.filter (fun i ↦ v i < vecMax v), t ^ (v i - vecMax v)
      ≤ ∑ _i ∈ Finset.univ.filter (fun i ↦ v i < vecMax v), t ^ (-secondGap v) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hlt : v i < vecMax v := (Finset.mem_filter.mp hi).2
        have hgap := secondGap_le_vecMax_sub v hlt
        exact Real.rpow_le_rpow_of_exponent_le ht.le (by linarith)
    _ = (n - maxMult v : ℝ) * t ^ (-secondGap v) := by
        rw [Finset.sum_const, nsmul_eq_mul, card_filter_lt_vecMax_real]

private lemma sum_filter_lt_pos {n : ℕ} [NeZero n] (v : Fin n → ℝ)
    (hv2 : 2 ≤ numDistinct v) {f : Fin n → ℝ}
    (hf : ∀ i, v i < vecMax v → 0 < f i) :
    0 < ∑ i ∈ Finset.univ.filter (fun i ↦ v i < vecMax v), f i := by
  obtain ⟨i₀, hi₀⟩ := (two_le_numDistinct_iff_exists_lt v).mp hv2
  exact Finset.sum_pos (fun i hi ↦ hf i (Finset.mem_filter.mp hi).2)
    ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩

private lemma maxMult_add_filter_pos {n : ℕ} [NeZero n] (v : Fin n → ℝ)
    {t : ℝ} (ht : 0 < t) :
    0 < (maxMult v : ℝ) +
      ∑ i ∈ Finset.univ.filter (fun i ↦ v i < vecMax v), t ^ (v i - vecMax v) := by
  have h1 : (0 : ℝ) < (maxMult v : ℝ) := Nat.cast_pos.mpr (maxMult_pos v)
  have h2 : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i ↦ v i < vecMax v), t ^ (v i - vecMax v) :=
    Finset.sum_nonneg fun i _ ↦ (Real.rpow_pos_of_pos ht _).le
  linarith

private lemma exp_sub_one_le_mul_of_pos (g : ℝ) :
    g ≤ Real.exp (g - 1) := by
  linarith [Real.add_one_le_exp (g - 1)]

private lemma ratioApprox_eq_vecMax_of_numDistinct_eq_one {n : ℕ} [NeZero n]
    (v : Fin n → ℝ) (h1 : numDistinct v = 1) {t : ℝ} (ht : 0 < t) :
    ratioApprox v t = vecMax v := by
  have hall : ∀ i : Fin n, v i = vecMax v := (numDistinct_eq_one_iff v).mp h1
  have hfilt : (Finset.univ.filter fun i ↦ v i < vecMax v) = ∅ := by
    ext i
    simp [hall i]
  have hsub := vecMax_sub_ratioApprox_eq v ht
  rw [hfilt, Finset.sum_empty, zero_div] at hsub
  linarith

end HelperLemmas

/-! ### Log-sum-exp bounds -/

section LtBounds

/-- Quantitative error bound for `logApprox`: for any nonempty vector `v : Fin n → ℝ`, `δ > 0`,
and `t > 1` satisfying `t ^ (δ + g₂) - t ^ g₂ * μ_M - (n - μ_M) > 0`, we have
`0 ≤ L_v(t) - M < δ`. -/
theorem ltBounds {n : ℕ} [NeZero n] (v : Fin n → ℝ) {δ t : ℝ}
    (ht : 1 < t)
    (hcond : t ^ (δ + secondGap v) - t ^ (secondGap v) * (maxMult v : ℝ) -
      ((n : ℝ) - (maxMult v : ℝ)) > 0) :
    0 ≤ logApprox v t - vecMax v ∧ logApprox v t - vecMax v < δ := by
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hg2 : 0 ≤ secondGap v := by
    by_cases h2 : 2 ≤ numDistinct v
    · exact (secondGap_pos v h2).le
    · have h1 : numDistinct v = 1 := by
        have hpos : 1 ≤ numDistinct v :=
          Finset.card_pos.mpr ⟨vecMax v, vecMax_mem_distinctVals v⟩
        omega
      have hall := (numDistinct_eq_one_iff v).mp h1
      have hsm : secondMax v = vecMax v := by
        rw [secondMax_def]
        have hempty : ¬ ((distinctVals v).erase (vecMax v)).Nonempty := by
          rw [Finset.not_nonempty_iff_eq_empty, Finset.erase_eq_empty_iff]
          right
          ext w
          simp only [mem_distinctVals_iff, Finset.mem_singleton]
          exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ hall i, fun hw ↦ hw ▸ exists_eq_vecMax v⟩
        exact dite_eq_right hempty
      rw [secondGap_def, hsm, sub_self]
  refine ⟨sub_nonneg.mpr (vecMax_le_logApprox v ht), ?_⟩
  rw [logApprox_sub_vecMax_eq v ht0 ht.ne']
  have hlogt : 0 < Real.log t := Real.log_pos ht
  rw [div_lt_iff₀ hlogt, ← Real.log_rpow ht0]
  have hSpos : 0 < (maxMult v : ℝ) +
      ∑ i ∈ Finset.univ.filter (fun i ↦ v i < vecMax v), t ^ (v i - vecMax v) :=
    maxMult_add_filter_pos v ht0
  refine Real.log_lt_log hSpos ?_
  have hsum_le := sum_filter_lt_rpow_le v ht
  have htg2 : 0 < t ^ secondGap v := Real.rpow_pos_of_pos ht0 _
  have hdiv : (n - maxMult v : ℝ) * t ^ (-secondGap v) < t ^ δ - (maxMult v : ℝ) := by
    rw [Real.rpow_neg ht0.le, ← div_eq_mul_inv, div_lt_iff₀ htg2]
    have hmul : (t ^ δ - (maxMult v : ℝ)) * t ^ secondGap v =
        t ^ (δ + secondGap v) - t ^ secondGap v * (maxMult v : ℝ) := by
      rw [sub_mul, ← Real.rpow_add ht0, mul_comm (maxMult v : ℝ)]
    linarith
  linarith

/-- Rational-vector specialization of `ltBounds`. -/
theorem ltBounds_rat {n : ℕ} [NeZero n] (v : Fin n → ℚ) {δ t : ℝ}
    (ht : 1 < t)
    (hcond : t ^ (δ + secondGap (fun i ↦ (v i : ℝ))) -
      t ^ (secondGap (fun i ↦ (v i : ℝ))) * (maxMult (fun i ↦ (v i : ℝ)) : ℝ) -
      ((n : ℝ) - (maxMult (fun i ↦ (v i : ℝ)) : ℝ)) > 0) :
    0 ≤ logApprox (fun i ↦ (v i : ℝ)) t - vecMax (fun i ↦ (v i : ℝ)) ∧
      logApprox (fun i ↦ (v i : ℝ)) t - vecMax (fun i ↦ (v i : ℝ)) < δ :=
  ltBounds (fun i ↦ (v i : ℝ)) ht hcond

private lemma quadratic_root_gt_one_of_int {n : ℕ} [NeZero n] (v : Fin n → ℤ)
    {t : ℝ}
    (ht : ((maxMult (fun i ↦ (v i : ℝ)) : ℝ) +
      Real.sqrt ((maxMult (fun i ↦ (v i : ℝ)) : ℝ) ^ 2 +
        4 * ((n : ℝ) - (maxMult (fun i ↦ (v i : ℝ)) : ℝ)))) / 2 < t) :
    1 < t := by
  let vr : Fin n → ℝ := fun i ↦ (v i : ℝ)
  have hμ1 : (1 : ℝ) ≤ (maxMult vr : ℝ) := Nat.one_le_cast.mpr (maxMult_pos vr)
  have hle : (maxMult vr : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (maxMult_le vr)
  have hsq : (maxMult vr : ℝ) ≤
      Real.sqrt ((maxMult vr : ℝ) ^ 2 + 4 * ((n : ℝ) - (maxMult vr : ℝ))) := by
    have hnonneg : (0 : ℝ) ≤ maxMult vr := by positivity
    have hrad : (maxMult vr : ℝ) ^ 2 ≤ (maxMult vr : ℝ) ^ 2 + 4 * ((n : ℝ) - (maxMult vr : ℝ)) := by
      linarith
    calc (maxMult vr : ℝ) = Real.sqrt ((maxMult vr : ℝ) ^ 2) := (Real.sqrt_sq hnonneg).symm
      _ ≤ Real.sqrt ((maxMult vr : ℝ) ^ 2 + 4 * ((n : ℝ) - (maxMult vr : ℝ))) :=
          Real.sqrt_le_sqrt hrad
  rcases eq_or_lt_of_le hle with heq | hlt
  · have hμn : maxMult vr = n := by exact_mod_cast heq
    by_cases hn1 : n = 1
    · have h1 : ((maxMult vr : ℝ) +
          Real.sqrt ((maxMult vr : ℝ) ^ 2 + 4 * ((n : ℝ) - (maxMult vr : ℝ)))) / 2 = 1 := by
        rw [hμn, hn1]
        norm_num
      linarith
    · have hn2 : (2 : ℝ) ≤ (n : ℝ) := by
        have : 2 ≤ n := by have := NeZero.pos n; omega
        exact_mod_cast this
      have hge2 : 2 ≤ ((maxMult vr : ℝ) +
          Real.sqrt ((maxMult vr : ℝ) ^ 2 + 4 * ((n : ℝ) - (maxMult vr : ℝ)))) / 2 := by
        rw [hμn]
        have hsqrt : (n : ℝ) ≤ Real.sqrt ((n : ℝ) ^ 2 + 4 * ((n : ℝ) - (n : ℝ))) := by
          rw [sub_self, mul_zero, add_zero, Real.sqrt_sq (by positivity)]
        linarith
      linarith
  · have hstrict : 2 < (maxMult vr : ℝ) +
        Real.sqrt ((maxMult vr : ℝ) ^ 2 + 4 * ((n : ℝ) - (maxMult vr : ℝ))) := by
      have hgap : (1 : ℕ) ≤ n - maxMult vr := by
        have hlt_nat : maxMult vr < n := by exact_mod_cast hlt
        omega
      have hsub1 : (1 : ℝ) ≤ (n : ℝ) - (maxMult vr : ℝ) := by
        rw [← Nat.cast_sub (maxMult_le vr)]
        exact_mod_cast hgap
      have hrad : (1 : ℝ) <
          Real.sqrt ((maxMult vr : ℝ) ^ 2 + 4 * ((n : ℝ) - (maxMult vr : ℝ))) := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
      linarith
    linarith

/-- Integer `δ = 1` bound for `logApprox`: for `v : Fin n → ℤ` and
`t > (μ_M + √(μ_M^2 + 4(n - μ_M))) / 2`, we have `0 ≤ L_v(t) - M < 1`. -/
theorem ltBounds_int {n : ℕ} [NeZero n] (v : Fin n → ℤ) {t : ℝ}
    (ht : ((maxMult (fun i ↦ (v i : ℝ)) : ℝ) +
      Real.sqrt ((maxMult (fun i ↦ (v i : ℝ)) : ℝ) ^ 2 +
        4 * ((n : ℝ) - (maxMult (fun i ↦ (v i : ℝ)) : ℝ)))) / 2 < t) :
    0 ≤ logApprox (fun i ↦ (v i : ℝ)) t - vecMax (fun i ↦ (v i : ℝ)) ∧
      logApprox (fun i ↦ (v i : ℝ)) t - vecMax (fun i ↦ (v i : ℝ)) < 1 := by
  let vr : Fin n → ℝ := fun i ↦ (v i : ℝ)
  have ht1 : 1 < t := quadratic_root_gt_one_of_int v ht
  have ht0 : 0 < t := zero_lt_one.trans ht1
  have hμ_le : (maxMult vr : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (maxMult_le vr)
  have hquad : t ^ 2 - (maxMult vr : ℝ) * t - ((n : ℝ) - (maxMult vr : ℝ)) > 0 := by
    have hrad_nonneg : 0 ≤ (maxMult vr : ℝ) ^ 2 + 4 * ((n : ℝ) - (maxMult vr : ℝ)) := by
      nlinarith
    have hgt : Real.sqrt ((maxMult vr : ℝ) ^ 2 + 4 * ((n : ℝ) - (maxMult vr : ℝ))) <
        2 * t - (maxMult vr : ℝ) := by linarith
    have hgt_abs : |Real.sqrt ((maxMult vr : ℝ) ^ 2 + 4 * ((n : ℝ) - (maxMult vr : ℝ)))| <
        |2 * t - (maxMult vr : ℝ)| := by
      rw [abs_of_nonneg (Real.sqrt_nonneg _),
        abs_of_nonneg (by linarith [Real.sqrt_nonneg ((maxMult vr : ℝ) ^ 2 +
          4 * ((n : ℝ) - (maxMult vr : ℝ)))])]
      exact hgt
    have hsq := sq_lt_sq.mpr hgt_abs
    rw [Real.sq_sqrt hrad_nonneg] at hsq
    nlinarith
  by_cases h2 : 2 ≤ numDistinct vr
  · have hg2_ge : (1 : ℝ) ≤ secondGap vr := one_le_secondGap_int v h2
    have hpow : t ^ (1 + secondGap vr) - t ^ secondGap vr * (maxMult vr : ℝ) -
        ((n : ℝ) - (maxMult vr : ℝ)) > 0 := by
      have hfactor : t ^ (1 + secondGap vr) - t ^ secondGap vr * (maxMult vr : ℝ) -
          ((n : ℝ) - (maxMult vr : ℝ)) =
          t ^ (secondGap vr - 1) * (t ^ 2 - (maxMult vr : ℝ) * t) -
            ((n : ℝ) - (maxMult vr : ℝ)) := by
        have h1 : t ^ (1 + secondGap vr) = t ^ (secondGap vr - 1) * t ^ 2 := by
          rw [← Real.rpow_natCast t 2, ← Real.rpow_add ht0]
          congr 1
          ring
        have h2' : t ^ secondGap vr = t ^ (secondGap vr - 1) * t := by
          have hr : t ^ (secondGap vr - 1) * t ^ (1 : ℝ) = t ^ ((secondGap vr - 1) + 1) :=
            (Real.rpow_add ht0 _ _).symm
          rw [Real.rpow_one, sub_add_cancel] at hr
          exact hr.symm
        rw [h1, h2']
        ring
      have hge1 : 1 ≤ t ^ (secondGap vr - 1) :=
        Real.one_le_rpow ht1.le (sub_nonneg.mpr hg2_ge)
      have hpos_quad : 0 < t ^ 2 - (maxMult vr : ℝ) * t := by nlinarith
      nlinarith
    exact ltBounds vr (δ := 1) ht1 hpow
  · have h1 : numDistinct vr = 1 := by
      have hpos : 1 ≤ numDistinct vr :=
        Finset.card_pos.mpr ⟨vecMax vr, vecMax_mem_distinctVals vr⟩
      omega
    have hall := (numDistinct_eq_one_iff vr).mp h1
    have hμ_eq : maxMult vr = n := by
      rw [maxMult_def, mult_def]
      have hfilt : (Finset.univ.filter fun i ↦ vr i = vecMax vr) = Finset.univ := by
        ext i; simp [hall i]
      simp [hfilt]
    have hsm : secondMax vr = vecMax vr := by
      rw [secondMax_def]
      have hempty : ¬ ((distinctVals vr).erase (vecMax vr)).Nonempty := by
        rw [Finset.not_nonempty_iff_eq_empty, Finset.erase_eq_empty_iff]
        right
        ext w
        simp only [mem_distinctVals_iff, Finset.mem_singleton]
        exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ hall i, fun hw ↦ hw ▸ exists_eq_vecMax vr⟩
      exact dite_eq_right hempty
    have hg0 : secondGap vr = 0 := by rw [secondGap_def, hsm, sub_self]
    have hpow : t ^ (1 + secondGap vr) - t ^ secondGap vr * (maxMult vr : ℝ) -
        ((n : ℝ) - (maxMult vr : ℝ)) > 0 := by
      rw [hg0, add_zero, Real.rpow_one, Real.rpow_zero, one_mul, hμ_eq, sub_self, sub_zero]
      have hmul : 0 < t * (t - (n : ℝ)) := by
        rw [hμ_eq] at hquad
        nlinarith
      have htn : (n : ℝ) < t := by
        by_contra hle
        push Not at hle
        nlinarith
      linarith
    exact ltBounds vr (δ := 1) ht1 hpow

/-- Integer-floor recovery algorithm: for `v : Fin n → ℤ` and
`t > (μ_M + √(μ_M^2 + 4(n - μ_M))) / 2`, `⌊L_v(t)⌋ = M`. -/
theorem floor_logApprox_int_eq {n : ℕ} [NeZero n] (v : Fin n → ℤ) {t : ℝ}
    (ht : ((maxMult (fun i ↦ (v i : ℝ)) : ℝ) +
      Real.sqrt ((maxMult (fun i ↦ (v i : ℝ)) : ℝ) ^ 2 +
        4 * ((n : ℝ) - (maxMult (fun i ↦ (v i : ℝ)) : ℝ)))) / 2 < t) :
    Int.floor (logApprox (fun i ↦ (v i : ℝ)) t) =
      Finset.univ.sup' Finset.univ_nonempty v := by
  have h := ltBounds_int v ht
  rw [vecMax_intCast] at h
  rw [Int.floor_eq_iff]
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- Unique-maximum specialization of `ltBounds_int`: when `μ_M = 1` and `t > 1/2 + √n`,
we have `0 ≤ L_v(t) - M < 1` and `⌊L_v(t)⌋ = M`. -/
theorem ltBounds_int_of_maxMult_eq_one {n : ℕ} [NeZero n] (v : Fin n → ℤ)
    (hμ : maxMult (fun i ↦ (v i : ℝ)) = 1) {t : ℝ}
    (ht : (1 / 2 : ℝ) + Real.sqrt (n : ℝ) < t) :
    0 ≤ logApprox (fun i ↦ (v i : ℝ)) t - vecMax (fun i ↦ (v i : ℝ)) ∧
      logApprox (fun i ↦ (v i : ℝ)) t - vecMax (fun i ↦ (v i : ℝ)) < 1 ∧
      Int.floor (logApprox (fun i ↦ (v i : ℝ)) t) =
        Finset.univ.sup' Finset.univ_nonempty v := by
  have hlt_root : ((1 : ℝ) + Real.sqrt ((1 : ℝ) ^ 2 + 4 * ((n : ℝ) - 1))) / 2 <
      (1 / 2 : ℝ) + Real.sqrt (n : ℝ) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (NeZero.pos n)
    have hrad : Real.sqrt (4 * (n : ℝ) - 3) < 2 * Real.sqrt (n : ℝ) := by
      have hsq : (4 * (n : ℝ) - 3) < (2 * Real.sqrt (n : ℝ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        linarith
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * Real.sqrt (n : ℝ))]
      exact Real.sqrt_lt_sqrt (by linarith) hsq
    have hring : (1 : ℝ) ^ 2 + 4 * ((n : ℝ) - 1) = 4 * (n : ℝ) - 3 := by ring
    rw [hring]
    linarith
  have ht' : ((maxMult (fun i ↦ (v i : ℝ)) : ℝ) +
      Real.sqrt ((maxMult (fun i ↦ (v i : ℝ)) : ℝ) ^ 2 +
        4 * ((n : ℝ) - (maxMult (fun i ↦ (v i : ℝ)) : ℝ)))) / 2 < t := by
    rw [hμ, Nat.cast_one]
    exact hlt_root.trans ht
  exact ⟨(ltBounds_int v ht').1, (ltBounds_int v ht').2, floor_logApprox_int_eq v ht'⟩

/-- Uniform integer maximum recovery at `t = n + 1`: `⌊L_v(n + 1)⌋ = M` for every `v : Fin n → ℤ`.
-/
theorem floor_logApprox_int_add_one {n : ℕ} [NeZero n] (v : Fin n → ℤ) :
    Int.floor (logApprox (fun i ↦ (v i : ℝ)) ((n : ℝ) + 1)) =
      Finset.univ.sup' Finset.univ_nonempty v := by
  refine floor_logApprox_int_eq v ?_
  let vr : Fin n → ℝ := fun i ↦ (v i : ℝ)
  have hμ1 : (1 : ℝ) ≤ (maxMult vr : ℝ) := Nat.one_le_cast.mpr (maxMult_pos vr)
  have hμn : (maxMult vr : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (maxMult_le vr)
  have hsq : Real.sqrt ((maxMult vr : ℝ) ^ 2 + 4 * ((n : ℝ) - (maxMult vr : ℝ))) <
      2 * ((n : ℝ) + 1) - (maxMult vr : ℝ) := by
    have hrhs : 0 ≤ 2 * ((n : ℝ) + 1) - (maxMult vr : ℝ) := by linarith
    rw [← Real.sqrt_sq hrhs]
    refine Real.sqrt_lt_sqrt (by nlinarith) ?_
    nlinarith
  linarith

/-- First integer benchmark vector `v_1 = (1, 2, 3, 4, 5, 6, 7)`. -/
def ex32Vec1 : Fin 7 → ℤ := ![1, 2, 3, 4, 5, 6, 7]

/-- Second integer benchmark vector `v_2 = (1, 2, 3, 4, 5, 6, 7, 7, 7, 7, 7)`. -/
def ex32Vec2 : Fin 11 → ℤ := ![1, 2, 3, 4, 5, 6, 7, 7, 7, 7, 7]

private lemma ex32Vec1_vecMax : vecMax (fun i ↦ (ex32Vec1 i : ℝ)) = 7 := by
  refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
  · fin_cases i <;> norm_num [ex32Vec1]
  · calc (7 : ℝ) = (ex32Vec1 6 : ℝ) := by norm_num [ex32Vec1]
      _ ≤ vecMax (fun i ↦ (ex32Vec1 i : ℝ)) := le_vecMax (fun i ↦ (ex32Vec1 i : ℝ)) 6

private lemma ex32Vec1_maxMult : maxMult (fun i ↦ (ex32Vec1 i : ℝ)) = 1 := by
  rw [maxMult_def, mult_def, ex32Vec1_vecMax, Finset.card_eq_sum_ones, Finset.sum_filter]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, ex32Vec1, Matrix.cons_val_zero,
    Matrix.cons_val_succ]
  norm_num

private lemma ex32Vec2_vecMax : vecMax (fun i ↦ (ex32Vec2 i : ℝ)) = 7 := by
  refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
  · fin_cases i <;> norm_num [ex32Vec2]
  · calc (7 : ℝ) = (ex32Vec2 6 : ℝ) := by norm_num [ex32Vec2]
      _ ≤ vecMax (fun i ↦ (ex32Vec2 i : ℝ)) := le_vecMax (fun i ↦ (ex32Vec2 i : ℝ)) 6

private lemma ex32Vec2_maxMult : maxMult (fun i ↦ (ex32Vec2 i : ℝ)) = 5 := by
  rw [maxMult_def, mult_def, ex32Vec2_vecMax, Finset.card_eq_sum_ones, Finset.sum_filter]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, ex32Vec2, Matrix.cons_val_zero,
    Matrix.cons_val_succ]
  norm_num

private lemma ex32Vec1_root_lt {t : ℝ} (ht : 3 < t) :
    ((maxMult (fun i ↦ (ex32Vec1 i : ℝ)) : ℝ) +
      Real.sqrt ((maxMult (fun i ↦ (ex32Vec1 i : ℝ)) : ℝ) ^ 2 +
        4 * ((7 : ℝ) - (maxMult (fun i ↦ (ex32Vec1 i : ℝ)) : ℝ)))) / 2 < t := by
  rw [ex32Vec1_maxMult, show ((1 : ℕ) : ℝ) = 1 by norm_num,
    show (1 : ℝ) ^ 2 + 4 * (7 - 1) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  linarith

private lemma ex32Vec2_root_lt {t : ℝ} (ht : 6 < t) :
    ((maxMult (fun i ↦ (ex32Vec2 i : ℝ)) : ℝ) +
      Real.sqrt ((maxMult (fun i ↦ (ex32Vec2 i : ℝ)) : ℝ) ^ 2 +
        4 * ((11 : ℝ) - (maxMult (fun i ↦ (ex32Vec2 i : ℝ)) : ℝ)))) / 2 < t := by
  rw [ex32Vec2_maxMult, show ((5 : ℕ) : ℝ) = 5 by norm_num,
    show (5 : ℝ) ^ 2 + 4 * (11 - 5) = 7 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  linarith

/-- Interval verification for `ex32Vec1`: for `v_1 = (1,2,3,4,5,6,7)` and `t > 3`,
`L_{v_1}(t) ∈ [7, 8)`. -/
theorem ex32Vec1_logApprox_mem {t : ℝ} (ht : 3 < t) :
    logApprox (fun i ↦ (ex32Vec1 i : ℝ)) t ∈ Set.Ico (7 : ℝ) 8 := by
  have h := ltBounds_int ex32Vec1 (ex32Vec1_root_lt ht)
  rw [ex32Vec1_vecMax] at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- Interval verification for `ex32Vec2`: for `v_2 = (1,2,3,4,5,6,7,7,7,7,7)` and `t > 6`,
`L_{v_2}(t) ∈ [7, 8)`. -/
theorem ex32Vec2_logApprox_mem {t : ℝ} (ht : 6 < t) :
    logApprox (fun i ↦ (ex32Vec2 i : ℝ)) t ∈ Set.Ico (7 : ℝ) 8 := by
  have h := ltBounds_int ex32Vec2 (ex32Vec2_root_lt ht)
  rw [ex32Vec2_vecMax] at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

end LtBounds

/-! ### Ratio approximation bounds and crossover analysis (Theorem 3.3, Example 3.4, Remark 3.5) -/

section RtBounds

private lemma rpow_neg_mul_antitoneOn {t : ℝ} (ht : 1 < t) {g : ℝ}
    (hg : 0 < g) (htg : Real.exp (1 / g) < t) :
    AntitoneOn (fun x : ℝ ↦ x * t ^ (-x)) (Set.Ici g) := by
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hlogt : 1 / g < Real.log t := by rwa [Real.lt_log_iff_exp_lt ht0]
  have heq : (fun y : ℝ ↦ y * t ^ (-y)) = fun y ↦ y * Real.exp (-y * Real.log t) := by
    ext y
    rw [Real.rpow_def_of_pos ht0]
    ring_nf
  have hd : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ y * t ^ (-y))
      ((1 - x * Real.log t) * Real.exp (-x * Real.log t)) x := by
    intro x
    rw [heq]
    have h1 : HasDerivAt (fun y : ℝ ↦ -y * Real.log t) (-Real.log t) x := by
      simpa using ((hasDerivAt_id x).neg).mul_const (Real.log t)
    have h2 := (hasDerivAt_id x).mul (h1.exp)
    refine (h2.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)).congr_deriv ?_
    · simp only [Pi.mul_apply, id_eq]
    · simp only [id_eq]; ring
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici g) ?_
    (fun x _ ↦ (hd x).hasDerivWithinAt) ?_
  · refine ContinuousOn.mul continuousOn_id ?_
    exact (Continuous.rpow continuous_const continuous_neg fun _ ↦ Or.inl ht0.ne').continuousOn
  · intro x hx
    have hxg : g < x := by simpa [interior_Ici] using hx
    have h1x : 1 < x * Real.log t := by
      calc (1 : ℝ) = g * (1 / g) := by field_simp [hg.ne']
        _ < x * Real.log t := mul_lt_mul' hxg.le hlogt (by positivity) (hg.trans hxg)
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h1x.le) (Real.exp_pos _).le

private lemma vecMax_sub_ratioApprox_lt_of_exp {n : ℕ} [NeZero n] (v : Fin n → ℝ)
    (hv2 : 2 ≤ numDistinct v) {t : ℝ} (ht_exp : Real.exp (1 / secondGap v) < t) :
    0 ≤ vecMax v - ratioApprox v t ∧
      vecMax v - ratioApprox v t <
        ((n - maxMult v : ℝ) * secondGap v / (maxMult v : ℝ)) * t ^ (-secondGap v) := by
  have hg2 : 0 < secondGap v := secondGap_pos v hv2
  have h1exp : 1 < Real.exp (1 / secondGap v) := Real.one_lt_exp_iff.mpr (one_div_pos.mpr hg2)
  have ht1 : 1 < t := h1exp.trans ht_exp
  have ht0 : 0 < t := zero_lt_one.trans ht1
  refine ⟨sub_nonneg.mpr (ratioApprox_le_vecMax v ht0), ?_⟩
  rw [vecMax_sub_ratioApprox_eq v ht0]
  have hanti := rpow_neg_mul_antitoneOn ht1 hg2 ht_exp
  have hnum_le : ∑ i ∈ Finset.univ.filter (fun i ↦ v i < vecMax v),
      (vecMax v - v i) * t ^ (v i - vecMax v) ≤
      (n - maxMult v : ℝ) * (secondGap v * t ^ (-secondGap v)) := by
    calc
      ∑ i ∈ Finset.univ.filter (fun i ↦ v i < vecMax v),
          (vecMax v - v i) * t ^ (v i - vecMax v)
        ≤ ∑ _i ∈ Finset.univ.filter (fun i ↦ v i < vecMax v),
            secondGap v * t ^ (-secondGap v) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hlt : v i < vecMax v := (Finset.mem_filter.mp hi).2
          have hmem : vecMax v - v i ∈ Set.Ici (secondGap v) := secondGap_le_vecMax_sub v hlt
          have hle := hanti Set.self_mem_Ici hmem hmem
          simpa [neg_sub] using hle
      _ = (n - maxMult v : ℝ) * (secondGap v * t ^ (-secondGap v)) := by
          rw [Finset.sum_const, nsmul_eq_mul, card_filter_lt_vecMax_real]
  have hden_gt : (maxMult v : ℝ) < (maxMult v : ℝ) +
      ∑ i ∈ Finset.univ.filter (fun i ↦ v i < vecMax v), t ^ (v i - vecMax v) := by
    linarith [sum_filter_lt_pos v hv2 fun i _ ↦ Real.rpow_pos_of_pos ht0 (v i - vecMax v)]
  have hμ_pos : (0 : ℝ) < (maxMult v : ℝ) := Nat.cast_pos.mpr (maxMult_pos v)
  have hnum_pos : 0 < ∑ i ∈ Finset.univ.filter (fun i ↦ v i < vecMax v),
      (vecMax v - v i) * t ^ (v i - vecMax v) :=
    sum_filter_lt_pos v hv2 fun i hi ↦
      mul_pos (sub_pos.mpr hi) (Real.rpow_pos_of_pos ht0 _)
  calc
    (∑ i ∈ Finset.univ.filter (fun i ↦ v i < vecMax v),
        (vecMax v - v i) * t ^ (v i - vecMax v)) /
      ((maxMult v : ℝ) +
        ∑ i ∈ Finset.univ.filter (fun i ↦ v i < vecMax v), t ^ (v i - vecMax v))
      < (∑ i ∈ Finset.univ.filter (fun i ↦ v i < vecMax v),
          (vecMax v - v i) * t ^ (v i - vecMax v)) / (maxMult v : ℝ) :=
        div_lt_div_of_pos_left hnum_pos hμ_pos hden_gt
    _ ≤ ((n - maxMult v : ℝ) * (secondGap v * t ^ (-secondGap v))) / (maxMult v : ℝ) :=
        div_le_div_of_nonneg_right hnum_le hμ_pos.le
    _ = ((n - maxMult v : ℝ) * secondGap v / (maxMult v : ℝ)) * t ^ (-secondGap v) := by ring

/-- Constant-vector base case for `ratioApprox`: when `numDistinct v = 1`,
`0 ≤ M - R_v(t) < δ` holds for every `t > 0` and `δ > 0`. -/
theorem rtBounds_of_numDistinct_eq_one {n : ℕ} [NeZero n] (v : Fin n → ℝ)
    (h1 : numDistinct v = 1) {δ t : ℝ} (hδ : 0 < δ) (ht : 0 < t) :
    0 ≤ vecMax v - ratioApprox v t ∧ vecMax v - ratioApprox v t < δ := by
  rw [ratioApprox_eq_vecMax_of_numDistinct_eq_one v h1 ht, sub_self]
  exact ⟨le_rfl, hδ⟩

/-- Quantitative error bound for `ratioApprox`: for `v : Fin n → ℝ` with at least two distinct
entries, `δ > 0`, `t > exp(1 / g₂)`, and `t > ((n - μ_M) * g₂ / (δ * μ_M)) ^ (1 / g₂)`, we have
`0 ≤ M - R_v(t) < δ`. -/
theorem rtBounds {n : ℕ} [NeZero n] (v : Fin n → ℝ) (hv2 : 2 ≤ numDistinct v)
    {δ t : ℝ} (hδ : 0 < δ) (ht_exp : Real.exp (1 / secondGap v) < t)
    (ht_bound : (((n - maxMult v : ℝ) * secondGap v) / (δ * maxMult v)) ^ (1 / secondGap v) < t) :
    0 ≤ vecMax v - ratioApprox v t ∧ vecMax v - ratioApprox v t < δ := by
  have hg2 : 0 < secondGap v := secondGap_pos v hv2
  have h1exp : 1 < Real.exp (1 / secondGap v) := Real.one_lt_exp_iff.mpr (one_div_pos.mpr hg2)
  have ht1 : 1 < t := h1exp.trans ht_exp
  have ht0 : 0 < t := zero_lt_one.trans ht1
  have hmain := vecMax_sub_ratioApprox_lt_of_exp v hv2 ht_exp
  refine ⟨hmain.1, hmain.2.trans_le ?_⟩
  have hμ_pos : (0 : ℝ) < (maxMult v : ℝ) := Nat.cast_pos.mpr (maxMult_pos v)
  have hn_gt : (maxMult v : ℝ) < (n : ℝ) := by
    exact_mod_cast (two_le_numDistinct_iff_maxMult_lt v).mp hv2
  have hbase_pos : 0 < ((n - maxMult v : ℝ) * secondGap v) / (δ * maxMult v) := by
    positivity
  have hpow : (((n - maxMult v : ℝ) * secondGap v) / (δ * maxMult v)) ≤ t ^ secondGap v := by
    have hr := Real.rpow_le_rpow (Real.rpow_nonneg hbase_pos.le _) ht_bound.le hg2.le
    rwa [← Real.rpow_mul hbase_pos.le, one_div_mul_cancel hg2.ne', Real.rpow_one] at hr
  have htg2_pos : 0 < t ^ secondGap v := Real.rpow_pos_of_pos ht0 _
  rw [Real.rpow_neg ht0.le, ← div_eq_mul_inv, div_le_iff₀ htg2_pos]
  rw [div_le_iff₀ (mul_pos hδ hμ_pos)] at hpow
  rw [div_le_iff₀ hμ_pos]
  linarith

/-- Rational-vector specialization of `rtBounds`. -/
theorem rtBounds_rat {n : ℕ} [NeZero n] (v : Fin n → ℚ)
    (hv2 : 2 ≤ numDistinct (fun i ↦ (v i : ℝ))) {δ t : ℝ} (hδ : 0 < δ)
    (ht_exp : Real.exp (1 / secondGap (fun i ↦ (v i : ℝ))) < t)
    (ht_bound : (((n - maxMult (fun i ↦ (v i : ℝ)) : ℝ) *
      secondGap (fun i ↦ (v i : ℝ))) / (δ * maxMult (fun i ↦ (v i : ℝ)))) ^
        (1 / secondGap (fun i ↦ (v i : ℝ))) < t) :
    0 ≤ vecMax (fun i ↦ (v i : ℝ)) - ratioApprox (fun i ↦ (v i : ℝ)) t ∧
      vecMax (fun i ↦ (v i : ℝ)) - ratioApprox (fun i ↦ (v i : ℝ)) t < δ :=
  rtBounds (fun i ↦ (v i : ℝ)) hv2 hδ ht_exp ht_bound

/-- Integer `δ = 1` bound for `ratioApprox`: for any `v : Fin n → ℤ` and
`t > max e ((n - μ_M) / μ_M)`, we have `0 ≤ M - R_v(t) < 1`. -/
theorem rtBounds_int {n : ℕ} [NeZero n] (v : Fin n → ℤ) {t : ℝ}
    (ht : max (Real.exp 1) ((n - maxMult (fun i ↦ (v i : ℝ)) : ℝ) /
      (maxMult (fun i ↦ (v i : ℝ)) : ℝ)) < t) :
    0 ≤ vecMax (fun i ↦ (v i : ℝ)) - ratioApprox (fun i ↦ (v i : ℝ)) t ∧
      vecMax (fun i ↦ (v i : ℝ)) - ratioApprox (fun i ↦ (v i : ℝ)) t < 1 := by
  let vr : Fin n → ℝ := fun i ↦ (v i : ℝ)
  have hte : Real.exp 1 < t := (le_max_left _ _).trans_lt ht
  have htr : (n - maxMult vr : ℝ) / (maxMult vr : ℝ) < t := (le_max_right _ _).trans_lt ht
  have ht1 : 1 < t := (Real.one_lt_exp_iff.mpr zero_lt_one).trans hte
  have ht0 : 0 < t := zero_lt_one.trans ht1
  by_cases h2 : 2 ≤ numDistinct vr
  · have hg2_ge : (1 : ℝ) ≤ secondGap vr := one_le_secondGap_int v h2
    have hg2_pos : 0 < secondGap vr := by linarith
    have ht_exp : Real.exp (1 / secondGap vr) < t := by
      have h1g : 1 / secondGap vr ≤ 1 := div_le_self zero_le_one hg2_ge
      exact (Real.exp_le_exp.mpr h1g).trans_lt hte
    have hmain := vecMax_sub_ratioApprox_lt_of_exp vr h2 ht_exp
    refine ⟨hmain.1, hmain.2.trans_le ?_⟩
    have hpow_g : secondGap vr ≤ t ^ (secondGap vr - 1) := by
      calc secondGap vr ≤ Real.exp (secondGap vr - 1) := exp_sub_one_le_mul_of_pos (secondGap vr)
        _ = (Real.exp 1) ^ (secondGap vr - 1) := by
            rw [← Real.exp_mul, one_mul]
        _ ≤ t ^ (secondGap vr - 1) :=
            Real.rpow_le_rpow (Real.exp_pos 1).le hte.le (sub_nonneg.mpr hg2_ge)
    have htg : ((n - maxMult vr : ℝ) / (maxMult vr : ℝ)) * secondGap vr ≤ t ^ secondGap vr := by
      calc ((n - maxMult vr : ℝ) / (maxMult vr : ℝ)) * secondGap vr
          ≤ t * t ^ (secondGap vr - 1) :=
            mul_le_mul htr.le hpow_g hg2_pos.le ht0.le
        _ = t ^ secondGap vr := by
            have hr : t ^ (1 : ℝ) * t ^ (secondGap vr - 1) = t ^ (1 + (secondGap vr - 1)) :=
              (Real.rpow_add ht0 _ _).symm
            rw [Real.rpow_one, add_sub_cancel] at hr
            exact hr
    have htg2_pos : 0 < t ^ secondGap vr := Real.rpow_pos_of_pos ht0 _
    rw [Real.rpow_neg ht0.le, ← div_eq_mul_inv, div_le_one htg2_pos]
    calc ((n - maxMult vr : ℝ) * secondGap vr / (maxMult vr : ℝ))
        = ((n - maxMult vr : ℝ) / (maxMult vr : ℝ)) * secondGap vr := by ring
      _ ≤ t ^ secondGap vr := htg
  · have h1 : numDistinct vr = 1 := by
      have hpos : 1 ≤ numDistinct vr :=
        Finset.card_pos.mpr ⟨vecMax vr, vecMax_mem_distinctVals vr⟩
      omega
    exact rtBounds_of_numDistinct_eq_one vr h1 zero_lt_one ht0

/-- Ceiling recovery for `ratioApprox` on integer vectors: for `v : Fin n → ℤ` and
`t > max e ((n - μ_M) / μ_M)`, `⌈R_v(t)⌉ = M`. -/
theorem ceil_ratioApprox_int_eq {n : ℕ} [NeZero n] (v : Fin n → ℤ) {t : ℝ}
    (ht : max (Real.exp 1) ((n - maxMult (fun i ↦ (v i : ℝ)) : ℝ) /
      (maxMult (fun i ↦ (v i : ℝ)) : ℝ)) < t) :
    Int.ceil (ratioApprox (fun i ↦ (v i : ℝ)) t) =
      Finset.univ.sup' Finset.univ_nonempty v := by
  have h := rtBounds_int v ht
  rw [vecMax_intCast] at h
  rw [Int.ceil_eq_iff]
  exact ⟨by linarith [h.2], by linarith [h.1]⟩

/-- Ratio interval verification for `ex32Vec2`: for `v_2 = (1,2,3,4,5,6,7,7,7,7,7)` and `t > e`,
`R_{v_2}(t) ∈ (6, 7]`. -/
theorem ex32Vec2_ratioApprox_mem {t : ℝ} (ht : Real.exp 1 < t) :
    ratioApprox (fun i ↦ (ex32Vec2 i : ℝ)) t ∈ Set.Ioc (6 : ℝ) 7 := by
  have hmax : max (Real.exp 1) ((11 - maxMult (fun i ↦ (ex32Vec2 i : ℝ)) : ℝ) /
      (maxMult (fun i ↦ (ex32Vec2 i : ℝ)) : ℝ)) < t := by
    rw [ex32Vec2_maxMult]
    have h65 : (11 - (5 : ℝ)) / 5 ≤ Real.exp 1 := by
      have hadd := Real.add_one_le_exp (1 : ℝ)
      linarith
    exact max_lt ht (h65.trans_lt ht)
  have h := rtBounds_int ex32Vec2 hmax
  rw [ex32Vec2_vecMax] at h
  exact ⟨by linarith [h.2], by linarith [h.1]⟩

/-- Clustering specialization of `rtBounds`: whenever `(n - μ_M) / μ_M = 4`, the error cutoff
simplifies to `((4 * g₂) / ε) ^ (1 / g₂)`. -/
theorem rtBounds_cluster_heuristic {n : ℕ} [NeZero n] (v : Fin n → ℝ)
    (hv2 : 2 ≤ numDistinct v) (hratio : (n - maxMult v : ℝ) / (maxMult v : ℝ) = 4)
    {ε t : ℝ} (hε : 0 < ε) (ht_exp : Real.exp (1 / secondGap v) < t)
    (ht_bound : (4 * secondGap v / ε) ^ (1 / secondGap v) < t) :
    0 ≤ vecMax v - ratioApprox v t ∧ vecMax v - ratioApprox v t < ε := by
  refine rtBounds v hv2 hε ht_exp ?_
  have hrew : ((n - maxMult v : ℝ) * secondGap v) / (ε * maxMult v) =
      ((n - maxMult v : ℝ) / (maxMult v : ℝ)) * secondGap v / ε := by ring
  rw [hrew, hratio]
  exact ht_bound

/-- Asymptotic convergence rate of `logApprox`: `L_v(t) - M = O(1 / log t)` as `t → ∞`. -/
theorem isBigO_logApprox_sub_vecMax {n : ℕ} [NeZero n] (v : Fin n → ℤ) :
    (fun t : ℝ ↦ logApprox (fun i ↦ (v i : ℝ)) t - vecMax (fun i ↦ (v i : ℝ)))
      =O[atTop] (fun t : ℝ ↦ 1 / Real.log t) := by
  let vr : Fin n → ℝ := fun i ↦ (v i : ℝ)
  rw [Asymptotics.isBigO_iff]
  refine ⟨Real.log (n : ℝ), ?_⟩
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hlogt : 0 < Real.log t := Real.log_pos ht
  have hnonneg : 0 ≤ logApprox vr t - vecMax vr := sub_nonneg.mpr (vecMax_le_logApprox vr ht)
  have hle : expSum vr t ≤ (n : ℝ) * t ^ vecMax vr := by
    rw [expSum_def]
    calc ∑ i : Fin n, t ^ vr i
        ≤ ∑ _i : Fin n, t ^ vecMax vr :=
          Finset.sum_le_sum fun i _ ↦ Real.rpow_le_rpow_of_exponent_le ht.le (le_vecMax vr i)
      _ = (n : ℝ) * t ^ vecMax vr := by simp
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hlog : logExpSum vr t ≤ Real.log n + vecMax vr * Real.log t := by
    rw [logExpSum_def, ← Real.log_rpow ht0,
      ← Real.log_mul hn.ne' (Real.rpow_pos_of_pos ht0 _).ne']
    exact Real.log_le_log (expSum_pos vr ht0) hle
  have hbound : logApprox vr t - vecMax vr ≤ Real.log n / Real.log t := by
    calc logApprox vr t - vecMax vr
        = logExpSum vr t / Real.log t - vecMax vr := rfl
      _ ≤ (Real.log n + vecMax vr * Real.log t) / Real.log t - vecMax vr :=
          sub_le_sub_right (div_le_div_of_nonneg_right hlog hlogt.le) _
      _ = Real.log n / Real.log t := by field_simp [hlogt.ne']; ring
  rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg (one_div_nonneg.mpr hlogt.le),
    mul_one_div]
  exact hbound

/-- Asymptotic convergence rate of `logApprox` when `μ_M = 1`: `L_v(t) - M = O(t ^ (-g₂) / log t)`
as `t → ∞`. -/
theorem isBigO_logApprox_sub_vecMax_of_maxMult_eq_one {n : ℕ} [NeZero n] (v : Fin n → ℤ)
    (hμ : maxMult (fun i ↦ (v i : ℝ)) = 1) :
    (fun t : ℝ ↦ logApprox (fun i ↦ (v i : ℝ)) t - vecMax (fun i ↦ (v i : ℝ)))
      =O[atTop] (fun t : ℝ ↦ t ^ (-secondGap (fun i ↦ (v i : ℝ))) / Real.log t) := by
  let vr : Fin n → ℝ := fun i ↦ (v i : ℝ)
  rw [Asymptotics.isBigO_iff]
  refine ⟨((n : ℝ) - 1), ?_⟩
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hlogt : 0 < Real.log t := Real.log_pos ht
  rw [logApprox_sub_vecMax_eq vr ht0 ht.ne', hμ, Nat.cast_one]
  set S := ∑ i ∈ Finset.univ.filter (fun i ↦ vr i < vecMax vr), t ^ (vr i - vecMax vr)
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ (Real.rpow_pos_of_pos ht0 _).le
  have hlog_le : Real.log (1 + S) ≤ S := by
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + S)
    linarith
  have hS_le : S ≤ ((n : ℝ) - 1) * t ^ (-secondGap vr) := by
    have htmp := sum_filter_lt_rpow_le vr ht
    rw [hμ, Nat.cast_one] at htmp
    exact htmp
  have hval_nonneg : 0 ≤ Real.log (1 + S) / Real.log t :=
    div_nonneg (Real.log_nonneg (by linarith)) hlogt.le
  rw [Real.norm_of_nonneg hval_nonneg,
    Real.norm_of_nonneg (div_nonneg (Real.rpow_pos_of_pos ht0 _).le hlogt.le)]
  calc Real.log (1 + S) / Real.log t
      ≤ S / Real.log t := div_le_div_of_nonneg_right hlog_le hlogt.le
    _ ≤ (((n : ℝ) - 1) * t ^ (-secondGap vr)) / Real.log t :=
        div_le_div_of_nonneg_right hS_le hlogt.le
    _ = ((n : ℝ) - 1) * (t ^ (-secondGap vr) / Real.log t) := by ring

/-- Asymptotic convergence rate of `ratioApprox`: `M - R_v(t) = O(t ^ (-g₂))` as `t → ∞`. -/
theorem isBigO_vecMax_sub_ratioApprox {n : ℕ} [NeZero n] (v : Fin n → ℤ) :
    (fun t : ℝ ↦ vecMax (fun i ↦ (v i : ℝ)) - ratioApprox (fun i ↦ (v i : ℝ)) t)
      =O[atTop] (fun t : ℝ ↦ t ^ (-secondGap (fun i ↦ (v i : ℝ)))) := by
  let vr : Fin n → ℝ := fun i ↦ (v i : ℝ)
  by_cases h2 : 2 ≤ numDistinct vr
  · have hg2 : 0 < secondGap vr := secondGap_pos vr h2
    rw [Asymptotics.isBigO_iff]
    refine ⟨(n - maxMult vr : ℝ) * secondGap vr / (maxMult vr : ℝ), ?_⟩
    filter_upwards [eventually_gt_atTop (Real.exp (1 / secondGap vr))] with t ht_exp
    have h1exp : 1 < Real.exp (1 / secondGap vr) := Real.one_lt_exp_iff.mpr (one_div_pos.mpr hg2)
    have ht0 : 0 < t := zero_lt_one.trans (h1exp.trans ht_exp)
    have hmain := vecMax_sub_ratioApprox_lt_of_exp vr h2 ht_exp
    rw [Real.norm_of_nonneg hmain.1, Real.norm_of_nonneg (Real.rpow_pos_of_pos ht0 _).le]
    exact hmain.2.le
  · have h1 : numDistinct vr = 1 := by
      have hpos : 1 ≤ numDistinct vr :=
        Finset.card_pos.mpr ⟨vecMax vr, vecMax_mem_distinctVals vr⟩
      omega
    rw [Asymptotics.isBigO_iff]
    refine ⟨1, ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [ratioApprox_eq_vecMax_of_numDistinct_eq_one vr h1 ht, sub_self, norm_zero,
      Real.norm_of_nonneg (Real.rpow_pos_of_pos ht _).le, one_mul]
    exact (Real.rpow_pos_of_pos ht _).le

/-- Crossover equivalence between the integer `ratioApprox` and `logApprox` bounds: for
`0 < μ ≤ n`, `(n - μ) / μ ≤ (μ + √(μ^2 + 4(n - μ))) / 2` iff `μ ≥ (√(8n + 1) - 1) / 4`. -/
theorem rtBound_le_ltBound_iff {n : ℕ} {μ : ℝ} (hμ : 0 < μ) (hle : μ ≤ n) :
    ((n : ℝ) - μ) / μ ≤ (μ + Real.sqrt (μ ^ 2 + 4 * ((n : ℝ) - μ))) / 2 ↔
      (Real.sqrt (8 * (n : ℝ) + 1) - 1) / 4 ≤ μ := by
  have hn_nonneg : (0 : ℝ) ≤ n := hμ.le.trans hle
  have hrad1 : 0 ≤ μ ^ 2 + 4 * ((n : ℝ) - μ) := by nlinarith
  have hrad2 : 0 ≤ 8 * (n : ℝ) + 1 := by linarith
  have hpoly : 0 ≤ 2 * μ ^ 2 + μ - (n : ℝ) ↔ (Real.sqrt (8 * (n : ℝ) + 1) - 1) / 4 ≤ μ := by
    have hfactor : 2 * μ ^ 2 + μ - (n : ℝ) = ((4 * μ + 1) ^ 2 - (8 * (n : ℝ) + 1)) / 8 := by ring
    rw [hfactor]
    have h4 : 0 < 4 * μ + 1 := by linarith
    constructor
    · intro h
      have hsq : 8 * (n : ℝ) + 1 ≤ (4 * μ + 1) ^ 2 := by linarith
      have hrt : Real.sqrt (8 * (n : ℝ) + 1) ≤ 4 * μ + 1 := by
        rw [← Real.sqrt_sq h4.le]
        exact Real.sqrt_le_sqrt hsq
      linarith
    · intro h
      have hrt : Real.sqrt (8 * (n : ℝ) + 1) ≤ 4 * μ + 1 := by linarith
      have hrt_abs : |Real.sqrt (8 * (n : ℝ) + 1)| ≤ |4 * μ + 1| := by
        rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg h4.le]
        exact hrt
      have hsq : 8 * (n : ℝ) + 1 ≤ (4 * μ + 1) ^ 2 := by
        have hsq' := sq_le_sq.mpr hrt_abs
        rwa [Real.sq_sqrt hrad2] at hsq'
      linarith
  rw [← hpoly, div_le_div_iff₀ hμ zero_lt_two]
  have hmul : ((n : ℝ) - μ) * 2 ≤ (μ + Real.sqrt (μ ^ 2 + 4 * ((n : ℝ) - μ))) * μ ↔
      2 * ((n : ℝ) - μ) - μ ^ 2 ≤ μ * Real.sqrt (μ ^ 2 + 4 * ((n : ℝ) - μ)) := by
    constructor <;> intro h <;> linarith
  rw [hmul]
  constructor
  · intro h
    by_cases hneg : 2 * ((n : ℝ) - μ) - μ ^ 2 ≤ 0
    · linarith
    · push Not at hneg
      have hsq : (2 * ((n : ℝ) - μ) - μ ^ 2) ^ 2 ≤
          (μ * Real.sqrt (μ ^ 2 + 4 * ((n : ℝ) - μ))) ^ 2 := by
        refine sq_le_sq.mpr ?_
        rw [abs_of_nonneg hneg.le,
          abs_of_nonneg (mul_nonneg hμ.le (Real.sqrt_nonneg _))]
        exact h
      rw [mul_pow, Real.sq_sqrt hrad1] at hsq
      have hdiff : 4 * ((n : ℝ) - μ) * ((n : ℝ) - μ - 2 * μ ^ 2) ≤ 0 := by linarith
      rcases eq_or_lt_of_le hle with rfl | hlt
      · nlinarith
      · have hpos : 0 < 4 * ((n : ℝ) - μ) := by linarith
        have hle0 : (n : ℝ) - μ - 2 * μ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hdiff hpos
        linarith
  · intro h
    by_cases hneg : 2 * ((n : ℝ) - μ) - μ ^ 2 ≤ 0
    · exact hneg.trans (mul_nonneg hμ.le (Real.sqrt_nonneg _))
    · push Not at hneg
      have hsq : (2 * ((n : ℝ) - μ) - μ ^ 2) ^ 2 ≤
          (μ * Real.sqrt (μ ^ 2 + 4 * ((n : ℝ) - μ))) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hrad1]
        have hpos : 0 ≤ 4 * ((n : ℝ) - μ) := by linarith
        have hle0 : (n : ℝ) - μ - 2 * μ ^ 2 ≤ 0 := by linarith
        nlinarith
      have habs := sq_le_sq.mp hsq
      rw [abs_of_nonneg hneg.le,
        abs_of_nonneg (mul_nonneg hμ.le (Real.sqrt_nonneg _))] at habs
      exact habs

/-- Reference crossover pairs: exact equality `μ = (√(8n + 1) - 1) / 4` and
`(n - μ) / μ = (μ + √(μ^2 + 4(n - μ))) / 2` holds at
`(10, 2), (105, 7), (1081, 23), (10153, 71), (100576, 224)`. -/
theorem rtBound_eq_ltBound_pairs :
    ∀ p ∈ ([(10, 2), (105, 7), (1081, 23), (10153, 71), (100576, 224)] : List (ℕ × ℝ)),
      ((p.1 : ℝ) - p.2) / p.2 = (p.2 + Real.sqrt (p.2 ^ 2 + 4 * ((p.1 : ℝ) - p.2))) / 2 ∧
        p.2 = (Real.sqrt (8 * (p.1 : ℝ) + 1) - 1) / 4 := by
  intro p hp
  have hpairs : ∀ (n : ℕ) (μ s1 s2 : ℝ), 0 ≤ s1 → 0 ≤ s2 →
      (μ ^ 2 + 4 * ((n : ℝ) - μ) = s1 ^ 2) → (8 * (n : ℝ) + 1 = s2 ^ 2) →
      (μ + s1) * μ = 2 * ((n : ℝ) - μ) → μ ≠ 0 → 4 * μ = s2 - 1 →
      ((n : ℝ) - μ) / μ = (μ + Real.sqrt (μ ^ 2 + 4 * ((n : ℝ) - μ))) / 2 ∧
        μ = (Real.sqrt (8 * (n : ℝ) + 1) - 1) / 4 := by
    intro n μ s1 s2 hs1 hs2 hrad1 hrad2 hquad hμ hlin
    rw [hrad1, hrad2, Real.sqrt_sq hs1, Real.sqrt_sq hs2]
    constructor
    · field_simp [hμ]; linarith
    · linarith
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact hpairs 10 2 6 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · exact hpairs 105 7 21 29 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · exact hpairs 1081 23 69 93 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · exact hpairs 10153 71 213 285
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · exact hpairs 100576 224 672 897
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)

end RtBounds

end Papers.arxiv_2306_11506
