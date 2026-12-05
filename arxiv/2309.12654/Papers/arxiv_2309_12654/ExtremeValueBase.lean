module

/- Source paper attribution (adapted work):
   Adapted from: Gabriela Ileana Sebe, Dan Lascu, and Bilel Selmi,
   "On the Extreme Value Behavior of vartheta-Expansions" (preprint TeX:
   "Some extreme value theory for theta-expansions", G. I. Sebe and D. Lascu),
   arXiv:2309.12654, https://arxiv.org/abs/2309.12654.
   Copyright (c) 2023-2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode),
   provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source
   preprint; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2309_12654.PsiMixing

import PaperLib.Probability.Distributions.PoissonFactorialLimit

/-!
# Uniform Mixing Rate, Block Partition, and Bonferroni Estimates for $\theta$-Expansions

Analytic and combinatorial blocking infrastructure supporting Theorems 4.4 and 4.5 of Sebe,
Lascu, and Selmi (`arXiv:2309.12654`) on top of `Papers.«arxiv-2309.12654».PsiMixing`:

1. **Uniform exponential $\psi$-mixing rate**: `thetaPsiRateMax` gives a universal contraction
   constant strictly below `1` bounding `thetaRuelleRate m` for every `1 ≤ m`, so the Lemma 4.3
   mixing error at gap `n ≥ 1` is bounded by `28 * thetaPsiRateMax ^ (n - 1)` uniformly in `m`.
2. **Separated-index and single-block Bonferroni bounds**: bounds the joint exceedance
   probabilities `⋂ n ∈ s, {x | w ≤ thetaDigit m x n}` via Lemma 4.3, splits `I.powersetCard k`
   into `t`-separated and short-gap subsets, and compares the complement probability on a single
   block `I` with `exp (-I.card * p)`.
3. **Separated block-product mixing and partitions**: proves exponential block decoupling
   `block_inter_prob_sub_prod_le` and integer block-partition properties `block_partition_props`.

## Main declarations (in `Papers.«arxiv-2309.12654».ThetaExpansion`)

- `thetaPsiRateMax`,
  `thetaPsiRateMax_def`,
  `thetaPsiRateMax_pos`,
  `thetaPsiRateMax_lt_one`,
  `thetaRuelleRate_le_thetaPsiRateMax`.
- `thetaGaussMeasure_real_inter_thetaIrrationalSet_eq`,
  `thetaGaussMeasure_real_inter_paperIrrationalSet_eq`,
  `log_one_add_thetaParam_sq_pos`,
  `natCast_mul_log_one_add_thetaParam_sq_le_one`,
  `log_one_add_thetaParam_sq_le_one`.
- `thetaGaussMeasure_real_iInter_ge_sub_pow_le`,
  `thetaGaussMeasure_real_iInter_ge_le`,
  `single_block_prob_sub_exp_le`,
  `block_inter_prob_sub_prod_le`,
  `block_partition_props`.

## Source correspondence

- `main.tex` (Section 4, lines 615--837):
  - Mixing-rate uniformity and Poisson/Bonferroni block bounds used in `Th.4.4` and `Th.4.5`.

-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped BigOperators ENNReal Nat Topology

namespace Papers.arxiv_2309_12654.ThetaExpansion

/-! ### 1. Universal Mixing Rate and Analytical Helpers -/

section Helpers

/-- Universal contraction constant `q_* < 1` bounding `thetaRuelleRate m` for every `1 ≤ m`. -/
noncomputable def thetaPsiRateMax : ℝ :=
  max (max (thetaRuelleRate 1) (thetaRuelleRate 2)) (2 / 3)

/-- Definitional unfolding of `thetaPsiRateMax`. -/
theorem thetaPsiRateMax_def :
    thetaPsiRateMax = max (max (thetaRuelleRate 1) (thetaRuelleRate 2)) (2 / 3) := rfl

/-- Strict positivity `0 < thetaPsiRateMax`. -/
theorem thetaPsiRateMax_pos : 0 < thetaPsiRateMax := by
  rw [thetaPsiRateMax_def]
  exact lt_of_lt_of_le (by norm_num) (le_max_right _ _)

/-- Strict contraction `thetaPsiRateMax < 1`. -/
theorem thetaPsiRateMax_lt_one : thetaPsiRateMax < 1 := by
  rw [thetaPsiRateMax_def]
  exact max_lt (max_lt (thetaRuelleRate_lt_one le_rfl) (thetaRuelleRate_lt_one (by norm_num)))
    (by norm_num)

private lemma tsum_inv_mul_succ_from {a : ℕ} (ha : 1 ≤ a) :
    Summable (fun k : ℕ ↦ 1 / (((a + k : ℕ) : ℝ) * ((a + k + 1 : ℕ) : ℝ))) ∧
      (∑' k : ℕ, 1 / (((a + k : ℕ) : ℝ) * ((a + k + 1 : ℕ) : ℝ))) = 1 / (a : ℝ) := by
  let f : ℕ → ℝ := fun k ↦ 1 / ((a + k : ℕ) : ℝ)
  have hterm : ∀ k : ℕ,
      1 / (((a + k : ℕ) : ℝ) * ((a + k + 1 : ℕ) : ℝ)) = f k - f (k + 1) := fun k ↦ by
    have h1 : (0 : ℝ) < ((a + k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have h2 : (0 : ℝ) < ((a + k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    dsimp only [f]; push_cast; field_simp [h1.ne', h2.ne']; ring
  have hf_nn : ∀ k : ℕ, 0 ≤ f k - f (k + 1) := fun k ↦ by rw [← hterm k]; positivity
  have hlim : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (f k - f (k + 1))) atTop
      (𝓝 (1 / (a : ℝ))) := by
    have hfin : (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (f k - f (k + 1))) = fun N ↦ f 0 - f N :=
      funext (Finset.sum_range_sub' f)
    have hf0 : Tendsto f atTop (𝓝 0) := tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.comp
        ((tendsto_add_atTop_nat a).congr fun k ↦ add_comm k a))
    rw [hfin]; simpa [f] using tendsto_const_nhds.sub hf0
  have hsum := (hasSum_iff_tendsto_nat_of_nonneg hf_nn _).mpr hlim
  exact ⟨hsum.summable.congr fun k ↦ (hterm k).symm,
    (tsum_congr hterm).trans hsum.tsum_eq⟩

/-- Universal contraction bound `thetaRuelleRate m ≤ thetaPsiRateMax` for all `1 ≤ m`. -/
theorem thetaRuelleRate_le_thetaPsiRateMax {m : ℕ} (hm : 1 ≤ m) :
    thetaRuelleRate m ≤ thetaPsiRateMax := by
  rcases Nat.lt_trichotomy m 2 with hm1 | rfl | hm3
  · have : m = 1 := by omega
    subst this; exact le_max_of_le_left (le_max_left _ _)
  · exact le_max_of_le_left (le_max_right _ _)
  · have ⟨hs_tel, hts_tel⟩ := tsum_inv_mul_succ_from hm
    have ⟨hs1, hs2⟩ := summable_thetaRuelleRate_terms hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have h3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
    have hterm : ∀ k : ℕ,
        (m : ℝ) / (((m + k : ℕ) : ℝ) ^ 3 * ((m + k + 1 : ℕ) : ℝ)) +
          ((k + 1 : ℕ) : ℝ) / (((m + k : ℕ) : ℝ) * ((m + k + 1 : ℕ) : ℝ) ^ 3) ≤
        (2 / (m : ℝ)) * (1 / (((m + k : ℕ) : ℝ) * ((m + k + 1 : ℕ) : ℝ))) := fun k ↦ by
      have hmk_pos : (0 : ℝ) < ((m + k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hmk1_pos : (0 : ℝ) < ((m + k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hm_le_mk : (m : ℝ) ≤ ((m + k : ℕ) : ℝ) := by exact_mod_cast (by omega : m ≤ m + k)
      have hk1_le : ((k + 1 : ℕ) : ℝ) ≤ ((m + k + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : k + 1 ≤ m + k + 1)
      have hm_le_mk1 : (m : ℝ) ≤ ((m + k + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : m ≤ m + k + 1)
      have ht1 : (m : ℝ) / (((m + k : ℕ) : ℝ) ^ 3 * ((m + k + 1 : ℕ) : ℝ)) ≤
          (1 / (m : ℝ)) * (1 / (((m + k : ℕ) : ℝ) * ((m + k + 1 : ℕ) : ℝ))) := by
        rw [one_div_mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have hsq : (m : ℝ) ^ 2 ≤ ((m + k : ℕ) : ℝ) ^ 2 := by nlinarith
        nlinarith [mul_pos hmk_pos hmk1_pos]
      have ht2 : ((k + 1 : ℕ) : ℝ) / (((m + k : ℕ) : ℝ) * ((m + k + 1 : ℕ) : ℝ) ^ 3) ≤
          (1 / (m : ℝ)) * (1 / (((m + k : ℕ) : ℝ) * ((m + k + 1 : ℕ) : ℝ))) := by
        rw [one_div_mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have hprod : (m : ℝ) * ((k + 1 : ℕ) : ℝ) ≤ ((m + k + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
        have hmul := mul_le_mul_of_nonneg_right hprod (mul_pos hmk_pos hmk1_pos).le
        nlinarith
      calc (m : ℝ) / (((m + k : ℕ) : ℝ) ^ 3 * ((m + k + 1 : ℕ) : ℝ)) +
            ((k + 1 : ℕ) : ℝ) / (((m + k : ℕ) : ℝ) * ((m + k + 1 : ℕ) : ℝ) ^ 3)
          ≤ (1 / (m : ℝ)) * (1 / (((m + k : ℕ) : ℝ) * ((m + k + 1 : ℕ) : ℝ))) +
              (1 / (m : ℝ)) * (1 / (((m + k : ℕ) : ℝ) * ((m + k + 1 : ℕ) : ℝ))) :=
            add_le_add ht1 ht2
        _ = (2 / (m : ℝ)) * (1 / (((m + k : ℕ) : ℝ) * ((m + k + 1 : ℕ) : ℝ))) := by ring
    have hsum_le := (hs1.add hs2).tsum_le_tsum hterm (hs_tel.mul_left _)
    rw [tsum_mul_left, hts_tel] at hsum_le
    have hrate_le : thetaRuelleRate m ≤ 2 / 3 := by
      rw [thetaRuelleRate_def]
      calc (m : ℝ) * ∑' k : ℕ, _
          ≤ (m : ℝ) * ((2 / (m : ℝ)) * (1 / (m : ℝ))) :=
            mul_le_mul_of_nonneg_left hsum_le hm_pos.le
        _ = 2 / (m : ℝ) := by field_simp [hm_pos.ne']
        _ ≤ 2 / 3 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h3
    exact hrate_le.trans (le_max_right _ _)

/-- Intersecting a predicate event with `thetaIrrationalSet m` does not change its
`thetaGaussMeasure m` real measure. -/
theorem thetaGaussMeasure_real_inter_thetaIrrationalSet_eq {m : ℕ} (hm : 1 ≤ m)
    (P : ℝ → Prop) :
    (thetaGaussMeasure m).real {x ∈ thetaIrrationalSet m | P x} =
      (thetaGaussMeasure m).real {x : ℝ | P x} := by
  have hP := isProbabilityMeasure_thetaGaussMeasure hm
  have hae : ∀ᵐ x ∂thetaGaussMeasure m, x ∈ thetaIrrationalSet m := by
    rw [ae_iff]
    exact (prob_compl_eq_zero_iff (measurableSet_thetaIrrationalSet m)).mpr
      (thetaGaussMeasure_thetaIrrationalSet_eq_one hm)
  rw [measureReal_def, measureReal_def]; congr 1; apply measure_congr
  filter_upwards [hae] with x hx
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hx, h⟩⟩

/-- Intersecting a predicate event with `paperIrrationalSet m` does not change its
`thetaGaussMeasure m` real measure. -/
theorem thetaGaussMeasure_real_inter_paperIrrationalSet_eq {m : ℕ} (hm : 1 ≤ m)
    (P : ℝ → Prop) :
    (thetaGaussMeasure m).real {x ∈ paperIrrationalSet m | P x} =
      (thetaGaussMeasure m).real {x : ℝ | P x} := by
  have hP := isProbabilityMeasure_thetaGaussMeasure hm
  have hae : ∀ᵐ x ∂thetaGaussMeasure m, x ∈ paperIrrationalSet m := by
    rw [ae_iff]
    exact (prob_compl_eq_zero_iff (measurableSet_paperIrrationalSet m)).mpr
      (thetaGaussMeasure_paperIrrationalSet_eq_one hm)
  rw [measureReal_def, measureReal_def]; congr 1; apply measure_congr
  filter_upwards [hae] with x hx
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hx, h⟩⟩

/-- Positivity of `Real.log (1 + (thetaParam m) ^ 2)` for `1 ≤ m`. -/
theorem log_one_add_thetaParam_sq_pos {m : ℕ} (hm : 1 ≤ m) :
    0 < Real.log (1 + (thetaParam m) ^ 2) :=
  Real.log_pos (by linarith [sq_pos_of_pos (thetaParam_pos hm)])

/-- Bound `(m : ℝ) * Real.log (1 + (thetaParam m) ^ 2) ≤ 1` for `1 ≤ m`. -/
theorem natCast_mul_log_one_add_thetaParam_sq_le_one {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) * Real.log (1 + (thetaParam m) ^ 2) ≤ 1 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hlog : Real.log (1 + (thetaParam m) ^ 2) ≤ (thetaParam m) ^ 2 := by
    linarith [Real.log_le_sub_one_of_pos (x := 1 + (thetaParam m) ^ 2) (by positivity)]
  calc (m : ℝ) * Real.log (1 + (thetaParam m) ^ 2)
      ≤ (m : ℝ) * (thetaParam m) ^ 2 := mul_le_mul_of_nonneg_left hlog hm_pos.le
    _ = 1 := natCast_mul_thetaParam_sq hm

/-- Bound `Real.log (1 + (thetaParam m) ^ 2) ≤ 1` for `1 ≤ m`. -/
theorem log_one_add_thetaParam_sq_le_one {m : ℕ} (hm : 1 ≤ m) :
    Real.log (1 + (thetaParam m) ^ 2) ≤ 1 := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  calc Real.log (1 + (thetaParam m) ^ 2)
      ≤ (m : ℝ) * Real.log (1 + (thetaParam m) ^ 2) :=
        le_mul_of_one_le_left (log_one_add_thetaParam_sq_pos hm).le hm1
    _ ≤ 1 := natCast_mul_log_one_add_thetaParam_sq_le_one hm

private lemma one_add_pow_sub_one_le {x : ℝ} (hx0 : 0 ≤ x) {k : ℕ} (hkx : (k : ℝ) * x ≤ 1) :
    (1 + x) ^ k - 1 ≤ 2 * (k : ℝ) * x := by
  have hu_nn : 0 ≤ (k : ℝ) * x := mul_nonneg (Nat.cast_nonneg k) hx0
  have hexp : (1 + x) ^ k ≤ Real.exp ((k : ℝ) * x) := by
    calc (1 + x) ^ k ≤ (Real.exp x) ^ k :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp x]) k
      _ = Real.exp ((k : ℝ) * x) := by rw [← Real.exp_nat_mul]
  have h := Real.exp_bound (x := (k : ℝ) * x) (n := 1)
    (by rw [abs_of_nonneg hu_nn]; exact hkx) one_pos
  simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
    pow_one, Nat.factorial_one, mul_one] at h
  rw [abs_of_nonneg hu_nn] at h
  have h2 := (abs_le.mp h).2
  norm_num at h2
  linarith

private noncomputable def altExpTrunc (n : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * t ^ k / (k ! : ℝ)

private lemma continuous_altExpTrunc (n : ℕ) : Continuous (altExpTrunc n) := by
  unfold altExpTrunc
  fun_prop

private lemma hasDerivAt_exp_mul_altExpTrunc (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp t * altExpTrunc n t)
      (Real.exp x * ((-1 : ℝ) ^ n * x ^ n / (n ! : ℝ))) x := by
  induction n with
  | zero =>
    have hfun : (fun t : ℝ ↦ Real.exp t * altExpTrunc 0 t) = Real.exp := by
      ext t; simp [altExpTrunc]
    simpa [hfun] using Real.hasDerivAt_exp x
  | succ n ih =>
    have hfun : (fun t : ℝ ↦ Real.exp t * altExpTrunc (n + 1) t) =
        fun t ↦ Real.exp t * altExpTrunc n t +
          Real.exp t * ((-1 : ℝ) ^ (n + 1) * t ^ (n + 1) / ((n + 1)! : ℝ)) := by
      ext t; simp [altExpTrunc, Finset.sum_range_succ, mul_add]
    have hterm : HasDerivAt
        (fun t : ℝ ↦ Real.exp t * ((-1 : ℝ) ^ (n + 1) * t ^ (n + 1) / ((n + 1)! : ℝ)))
        (Real.exp x * ((-1 : ℝ) ^ (n + 1) * x ^ (n + 1) / ((n + 1)! : ℝ)) +
          Real.exp x * ((-1 : ℝ) ^ (n + 1) * ((n + 1 : ℝ) * x ^ n) / ((n + 1)! : ℝ))) x := by
      have hp := ((Real.hasDerivAt_exp x).mul
        ((((hasDerivAt_pow (n + 1) x).const_mul ((-1 : ℝ) ^ (n + 1))).div_const
          (((n + 1)! : ℕ) : ℝ))))
      refine hp.congr_deriv ?_
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    have halg : Real.exp x * ((-1 : ℝ) ^ n * x ^ n / (n ! : ℝ)) +
        (Real.exp x * ((-1 : ℝ) ^ (n + 1) * x ^ (n + 1) / ((n + 1)! : ℝ)) +
          Real.exp x * ((-1 : ℝ) ^ (n + 1) * ((n + 1 : ℝ) * x ^ n) / ((n + 1)! : ℝ))) =
        Real.exp x * ((-1 : ℝ) ^ (n + 1) * x ^ (n + 1) / ((n + 1)! : ℝ)) := by
      have hfac : (((n + 1)! : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) * (n ! : ℝ) := by
        exact_mod_cast Nat.factorial_succ n
      have hne1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hne2 : (n ! : ℝ) ≠ 0 := by positivity
      rw [hfac, pow_succ (-1 : ℝ) n]; push_cast; field_simp [hne1, hne2]; ring
    rw [hfun]
    exact (ih.add hterm).congr_deriv halg

private lemma abs_exp_neg_sub_altExpTrunc_even_le {x : ℝ} (hx : 0 ≤ x) (r : ℕ) :
    |Real.exp (-x) - altExpTrunc (2 * r) x| ≤ x ^ (2 * r + 1) := by
  have heven : MonotoneOn (fun t : ℝ ↦ Real.exp t * altExpTrunc (2 * r) t) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact (Real.continuous_exp.mul (continuous_altExpTrunc (2 * r))).continuousOn
    · intro t _
      exact (hasDerivAt_exp_mul_altExpTrunc (2 * r) t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hasDerivAt_exp_mul_altExpTrunc (2 * r) t).deriv]
      rw [interior_Ici] at ht
      rw [pow_mul, neg_one_sq, one_pow, one_mul]
      exact mul_nonneg (Real.exp_pos t).le (div_nonneg (pow_nonneg ht.le _) (by positivity))
  have hodd : AntitoneOn (fun t : ℝ ↦ Real.exp t * altExpTrunc (2 * r + 1) t) (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ?_ ?_ ?_
    · exact (Real.continuous_exp.mul (continuous_altExpTrunc (2 * r + 1))).continuousOn
    · intro t _
      exact (hasDerivAt_exp_mul_altExpTrunc (2 * r + 1) t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hasDerivAt_exp_mul_altExpTrunc (2 * r + 1) t).deriv]
      rw [interior_Ici] at ht
      rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, neg_one_mul, neg_div]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos t).le
        (neg_nonpos.mpr (div_nonneg (pow_nonneg ht.le _) (by positivity)))
  have h0_even : Real.exp 0 * altExpTrunc (2 * r) 0 = 1 := by
    simp [altExpTrunc, Finset.sum_range_succ']
  have h0_odd : Real.exp 0 * altExpTrunc (2 * r + 1) 0 = 1 := by
    simp [altExpTrunc, Finset.sum_range_succ']
  have h_up : Real.exp (-x) ≤ altExpTrunc (2 * r) x := by
    have h1 : 1 ≤ Real.exp x * altExpTrunc (2 * r) x := h0_even ▸ heven le_rfl hx hx
    calc Real.exp (-x) = Real.exp (-x) * 1 := (mul_one _).symm
      _ ≤ Real.exp (-x) * (Real.exp x * altExpTrunc (2 * r) x) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = altExpTrunc (2 * r) x := by
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have h_lo : altExpTrunc (2 * r + 1) x ≤ Real.exp (-x) := by
    have h1 : Real.exp x * altExpTrunc (2 * r + 1) x ≤ 1 := h0_odd ▸ hodd le_rfl hx hx
    calc altExpTrunc (2 * r + 1) x
        = Real.exp (-x) * (Real.exp x * altExpTrunc (2 * r + 1) x) := by
          rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      _ ≤ Real.exp (-x) * 1 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = Real.exp (-x) := mul_one _
  have hdiff : altExpTrunc (2 * r) x - altExpTrunc (2 * r + 1) x =
      x ^ (2 * r + 1) / (((2 * r + 1)! : ℕ) : ℝ) := by
    simp only [altExpTrunc, Finset.sum_range_succ]
    rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
    ring
  have hfac_ge : (1 : ℝ) ≤ (((2 * r + 1)! : ℕ) : ℝ) := by
    exact_mod_cast Nat.factorial_pos (2 * r + 1)
  have hdiv_le : x ^ (2 * r + 1) / (((2 * r + 1)! : ℕ) : ℝ) ≤ x ^ (2 * r + 1) :=
    div_le_self (pow_nonneg hx _) hfac_ge
  rw [abs_sub_le_iff]; constructor <;> linarith

end Helpers

/-! ### 2. Mixing Bounds on Separated Indices and Combinatorics -/

section MixingAndCombinatorics

private lemma measurableSet_thetaPastSigma_of_le {m n k : ℕ} (hn1 : 1 ≤ n) (hnk : n ≤ k)
    {S : Set ℝ} (hS : MeasurableSet S) :
    MeasurableSet[thetaPastSigma m k] ((fun x : ℝ ↦ (thetaDigit m x n : ℝ)) ⁻¹' S) := by
  rw [thetaPastSigma_def]
  have hcomap := le_iSup (fun i : Fin k ↦
    MeasurableSpace.comap (fun x : ℝ ↦ (thetaDigit m x (i.1 + 1) : ℝ)) inferInstance)
    ⟨n - 1, by omega⟩
  have heq : (⟨n - 1, by omega⟩ : Fin k).1 + 1 = n := by dsimp; omega
  rw [heq] at hcomap
  exact hcomap _ ⟨S, hS, rfl⟩

private lemma measurableSet_thetaFutureSigma_of_ge {m k n : ℕ} (hkn : k ≤ n)
    {S : Set ℝ} (hS : MeasurableSet S) :
    MeasurableSet[thetaFutureSigma m k] ((fun x : ℝ ↦ (thetaDigit m x n : ℝ)) ⁻¹' S) := by
  rw [thetaFutureSigma_def]
  have hcomap := le_iSup (fun j : ℕ ↦
    MeasurableSpace.comap (fun x : ℝ ↦ (thetaDigit m x (k + j) : ℝ)) inferInstance) (n - k)
  have heq : k + (n - k) = n := by omega
  rw [heq] at hcomap
  exact hcomap _ ⟨S, hS, rfl⟩

/-- Joint tail-exceedance mixing bound over any `g`-separated index set `s`. -/
theorem thetaGaussMeasure_real_iInter_ge_sub_pow_le {m w g : ℕ} (hm : 1 ≤ m) (hw : m ≤ w)
    (hg : 1 ≤ g) :
    ∀ k : ℕ, ∀ s : Finset ℕ, s.card = k → (∀ n ∈ s, 1 ≤ n) →
      (∀ a ∈ s, ∀ b ∈ s, a < b → g ≤ b - a) →
      let p := thetaDigitTailProb m w
      let ε := 28 * thetaPsiRateMax ^ (g - 1)
      |(thetaGaussMeasure m).real (⋂ n ∈ s, {x : ℝ | w ≤ thetaDigit m x n}) - p ^ k| ≤
        ((1 + ε) ^ k - 1) * p ^ k := by
  classical
  have hP := isProbabilityMeasure_thetaGaussMeasure hm
  let A : ℕ → Set ℝ := fun n ↦ {x : ℝ | w ≤ thetaDigit m x n}
  let p := thetaDigitTailProb m w
  let ε := 28 * thetaPsiRateMax ^ (g - 1)
  have hp_nn : 0 ≤ p := thetaDigitTailProb_nonneg m w
  have hε_nn : 0 ≤ ε := mul_nonneg (by norm_num) (pow_nonneg thetaPsiRateMax_pos.le _)
  intro k
  induction k with
  | zero =>
    intro s hs _ _
    rw [Finset.card_eq_zero.mp hs]
    simp [probReal_univ]
  | succ k ih =>
    intro s hcard hs1 hgap
    dsimp only
    have hs_ne : s.Nonempty := Finset.card_pos.mp (by omega)
    let M : ℕ := s.max' hs_ne
    have hMs : M ∈ s := Finset.max'_mem s hs_ne
    let s' : Finset ℕ := s.erase M
    have hcard' : s'.card = k := by rw [Finset.card_erase_of_mem hMs, hcard]; simp
    have hs'_sub : s' ⊆ s := Finset.erase_subset M s
    rcases s'.eq_empty_or_nonempty with hs'_empty | hs'_ne
    · have hk0 : k = 0 := by rw [hs'_empty, Finset.card_empty] at hcard'; exact hcard'.symm
      subst hk0
      have hs_eq : s = {M} := by
        ext n; simp only [Finset.mem_singleton]
        exact ⟨fun hn ↦ by_contra fun hne ↦ by
          have : n ∈ s' := Finset.mem_erase.mpr ⟨hne, hn⟩
          rw [hs'_empty] at this; simp at this, fun hn ↦ hn ▸ hMs⟩
      rw [hs_eq]
      simp only [Finset.mem_singleton, Set.iInter_iInter_eq_left, zero_add, pow_one,
        add_sub_cancel_left]
      rw [thetaGaussMeasure_real_thetaDigit_ge_univ hm (hs1 M hMs) hw]
      simpa [sub_self, abs_zero] using mul_nonneg hε_nn hp_nn
    · let M' : ℕ := s'.max' hs'_ne
      have hM's' : M' ∈ s' := Finset.max'_mem s' hs'_ne
      have hM's : M' ∈ s := hs'_sub hM's'
      have hM'_lt : M' < M := lt_of_le_of_ne (Finset.le_max' s M' hM's)
        (Finset.mem_erase.mp hM's').1
      have hgap_MM' : g ≤ M - M' := hgap M' hM's M hMs hM'_lt
      have hM'1 : 1 ≤ M' := hs1 M' hM's
      have h_split : (⋂ n ∈ s, A n) = (⋂ n ∈ s', A n) ∩ A M := by
        rw [← Finset.insert_erase hMs, Finset.set_biInter_insert, Set.inter_comm]
      have hPast : MeasurableSet[thetaPastSigma m M'] (⋂ n ∈ s', A n) := by
        refine Finset.measurableSet_biInter s' fun n hn ↦ ?_
        have hn_le : n ≤ M' := Finset.le_max' s' n hn
        have hA_pre : A n = (fun x : ℝ ↦ (thetaDigit m x n : ℝ)) ⁻¹' Set.Ici (w : ℝ) := by
          ext x; simp [A]
        rw [hA_pre]
        exact measurableSet_thetaPastSigma_of_le (hs1 n (hs'_sub hn)) hn_le measurableSet_Ici
      have hFuture : MeasurableSet[thetaFutureSigma m (M' + (M - M'))] (A M) := by
        have hA_pre : A M = (fun x : ℝ ↦ (thetaDigit m x M : ℝ)) ⁻¹' Set.Ici (w : ℝ) := by
          ext x; simp [A]
        rw [hA_pre]
        exact measurableSet_thetaFutureSigma_of_ge (by omega) measurableSet_Ici
      have hmix := thetaGaussMeasure_real_thetaPast_inter_thetaFuture_sub_le hm hM'1
        (by omega : 1 ≤ M - M') hPast hFuture
      have hAM_eq : (thetaGaussMeasure m).real (A M) = p :=
        thetaGaussMeasure_real_thetaDigit_ge_univ hm (hs1 M hMs) hw
      have hconst_le : thetaPsiConst m * thetaRuelleRate m ^ (M - M') ≤ ε := by
        have h1 : M - M' = (M - M' - 1) + 1 := by omega
        rw [thetaPsiConst_def, h1, pow_succ]
        have hq_pos := thetaRuelleRate_pos hm
        have hq_le := thetaRuelleRate_le_thetaPsiRateMax hm
        have hpow_le : thetaRuelleRate m ^ (M - M' - 1) ≤ thetaPsiRateMax ^ (g - 1) :=
          (pow_le_pow_left₀ hq_pos.le hq_le (M - M' - 1)).trans
            (pow_le_pow_of_le_one thetaPsiRateMax_pos.le thetaPsiRateMax_lt_one.le
              (by omega : g - 1 ≤ M - M' - 1))
        calc (28 / thetaRuelleRate m) * (thetaRuelleRate m ^ (M - M' - 1) * thetaRuelleRate m)
            = 28 * thetaRuelleRate m ^ (M - M' - 1) := by field_simp [hq_pos.ne']
          _ ≤ 28 * thetaPsiRateMax ^ (g - 1) := mul_le_mul_of_nonneg_left hpow_le (by norm_num)
      have hih : |(thetaGaussMeasure m).real (⋂ n ∈ s', A n) - p ^ k| ≤ ((1 + ε) ^ k - 1) * p ^ k :=
        ih s' hcard' (fun n hn ↦ hs1 n (hs'_sub hn))
          (fun a ha b hb hab ↦ hgap a (hs'_sub ha) b (hs'_sub hb) hab)
      have hs'_le : (thetaGaussMeasure m).real (⋂ n ∈ s', A n) ≤ (1 + ε) ^ k * p ^ k := by
        have := (abs_le.mp hih).2; linarith
      have hmix' : |(thetaGaussMeasure m).real (⋂ n ∈ s, A n) -
          (thetaGaussMeasure m).real (⋂ n ∈ s', A n) * p| ≤
          ε * (thetaGaussMeasure m).real (⋂ n ∈ s', A n) * p := by
        rw [h_split]; rw [hAM_eq] at hmix
        exact hmix.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hconst_le measureReal_nonneg) hp_nn)
      have htri : |(thetaGaussMeasure m).real (⋂ n ∈ s, A n) - p ^ (k + 1)| ≤
          |(thetaGaussMeasure m).real (⋂ n ∈ s, A n) -
            (thetaGaussMeasure m).real (⋂ n ∈ s', A n) * p| +
          |(thetaGaussMeasure m).real (⋂ n ∈ s', A n) - p ^ k| * p := by
        calc |(thetaGaussMeasure m).real (⋂ n ∈ s, A n) - p ^ (k + 1)|
            ≤ |(thetaGaussMeasure m).real (⋂ n ∈ s, A n) -
                (thetaGaussMeasure m).real (⋂ n ∈ s', A n) * p| +
              |(thetaGaussMeasure m).real (⋂ n ∈ s', A n) * p - p ^ (k + 1)| :=
              abs_sub_le _ _ _
          _ = |(thetaGaussMeasure m).real (⋂ n ∈ s, A n) -
                (thetaGaussMeasure m).real (⋂ n ∈ s', A n) * p| +
              |(thetaGaussMeasure m).real (⋂ n ∈ s', A n) - p ^ k| * p := by
              rw [pow_succ, ← sub_mul, abs_mul, abs_of_nonneg hp_nn]
      calc |(thetaGaussMeasure m).real (⋂ n ∈ s, A n) - p ^ (k + 1)|
          ≤ ε * (thetaGaussMeasure m).real (⋂ n ∈ s', A n) * p +
              ((1 + ε) ^ k - 1) * p ^ k * p :=
            htri.trans (add_le_add hmix' (mul_le_mul_of_nonneg_right hih hp_nn))
        _ ≤ ε * ((1 + ε) ^ k * p ^ k) * p + ((1 + ε) ^ k - 1) * p ^ k * p :=
            add_le_add (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hs'_le hε_nn) hp_nn) le_rfl
        _ = ((1 + ε) ^ (k + 1) - 1) * p ^ (k + 1) := by rw [pow_succ, pow_succ]; ring

/-- Uniform upper bound `29 ^ s.card * (thetaDigitTailProb m w) ^ s.card` for arbitrary finite
index subsets `s` with `∀ n ∈ s, 1 ≤ n`. -/
theorem thetaGaussMeasure_real_iInter_ge_le {m w : ℕ} (hm : 1 ≤ m) (hw : m ≤ w)
    {s : Finset ℕ} (hs1 : ∀ n ∈ s, 1 ≤ n) :
    (thetaGaussMeasure m).real (⋂ n ∈ s, {x : ℝ | w ≤ thetaDigit m x n}) ≤
      29 ^ s.card * (thetaDigitTailProb m w) ^ s.card := by
  have h := thetaGaussMeasure_real_iInter_ge_sub_pow_le hm hw (g := 1) le_rfl s.card s rfl hs1
    (fun _ _ _ _ _ ↦ by omega)
  dsimp only at h
  simp only [Nat.sub_self, pow_zero, mul_one] at h
  have hup := (abs_le.mp h).2
  have hp_nn : 0 ≤ (thetaDigitTailProb m w) ^ s.card :=
    pow_nonneg (thetaDigitTailProb_nonneg m w) _
  rw [sub_mul, one_mul, show (1 + 28 : ℝ) = 29 by norm_num] at hup
  linarith

private lemma descFactorial_gap_le (b k : ℕ) :
    ((b : ℝ) ^ k - (b.descFactorial k : ℝ)) ≤ (k : ℝ) ^ 2 * (b : ℝ) ^ (k - 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  rcases lt_or_ge b k with hlt | hle
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt, Nat.cast_zero, sub_zero]
    have hpow : (b : ℝ) ^ k = (b : ℝ) * (b : ℝ) ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    have h1 : (b : ℝ) ≤ (k : ℝ) ^ 2 := by
      have : (b : ℝ) ≤ (k : ℝ) := by exact_mod_cast hlt.le
      nlinarith [show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk]
    rw [hpow]
    exact mul_le_mul_of_nonneg_right h1 (pow_nonneg (Nat.cast_nonneg b) _)
  · clear hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_le : k ≤ b := by omega
      have ih' := ih hk_le
      have hstep : ((b.descFactorial (k + 1) : ℕ) : ℝ) =
          ((b : ℝ) - (k : ℝ)) * (b.descFactorial k : ℝ) := by
        have hnat : b.descFactorial (k + 1) = (b - k) * b.descFactorial k := by
          rw [Nat.descFactorial_succ, mul_comm]
        rw [hnat, Nat.cast_mul, Nat.cast_sub hk_le]
      have hdf_le : (b.descFactorial k : ℝ) ≤ (b : ℝ) ^ k := by
        exact_mod_cast Nat.descFactorial_le_pow b k
      have hid : (b : ℝ) ^ (k + 1) - (b.descFactorial (k + 1) : ℝ) =
          (b : ℝ) * ((b : ℝ) ^ k - (b.descFactorial k : ℝ)) +
            (k : ℝ) * (b.descFactorial k : ℝ) := by
        rw [hstep, pow_succ']; ring
      rw [hid, Nat.add_sub_cancel]
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · simp
      · have h1 : (b : ℝ) * ((b : ℝ) ^ k - (b.descFactorial k : ℝ)) ≤
            (k : ℝ) ^ 2 * (b : ℝ) ^ k := by
          have hpow : (b : ℝ) * (b : ℝ) ^ (k - 1) = (b : ℝ) ^ k := by
            conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
          calc (b : ℝ) * ((b : ℝ) ^ k - (b.descFactorial k : ℝ))
              ≤ (b : ℝ) * ((k : ℝ) ^ 2 * (b : ℝ) ^ (k - 1)) :=
                mul_le_mul_of_nonneg_left ih' (Nat.cast_nonneg b)
            _ = (k : ℝ) ^ 2 * ((b : ℝ) * (b : ℝ) ^ (k - 1)) := by ring
            _ = (k : ℝ) ^ 2 * (b : ℝ) ^ k := by rw [hpow]
        have h2 : (k : ℝ) * (b.descFactorial k : ℝ) ≤ (k : ℝ) * (b : ℝ) ^ k :=
          mul_le_mul_of_nonneg_left hdf_le (Nat.cast_nonneg k)
        have h3 : ((k : ℝ) ^ 2 + (k : ℝ)) * (b : ℝ) ^ k ≤
            ((k + 1 : ℕ) : ℝ) ^ 2 * (b : ℝ) ^ k := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (Nat.cast_nonneg b) _)
          push_cast; nlinarith [show (0 : ℝ) ≤ (k : ℝ) by positivity]
        linarith

private lemma powersetCard_split_gap_bounds (I : Finset ℕ) {k t : ℕ} (hk : 2 ≤ k) :
    let G := (I.powersetCard k).filter (fun s ↦ ∀ a ∈ s, ∀ b' ∈ s, a < b' → t < b' - a)
    let R := (I.powersetCard k).filter (fun s ↦ ∃ a ∈ s, ∃ b' ∈ s, a < b' ∧ b' - a ≤ t)
    G ∪ R = I.powersetCard k ∧ Disjoint G R ∧
      (R.card : ℝ) ≤ (I.card : ℝ) ^ (k - 1) * (k : ℝ) * (t : ℝ) ∧
      0 ≤ (I.card : ℝ) ^ k / (k ! : ℝ) - (G.card : ℝ) ∧
      (I.card : ℝ) ^ k / (k ! : ℝ) - (G.card : ℝ) ≤
        ((k : ℝ) ^ 2 + (k : ℝ) * (t : ℝ)) * (I.card : ℝ) ^ (k - 1) := by
  let G := (I.powersetCard k).filter (fun s ↦ ∀ a ∈ s, ∀ b' ∈ s, a < b' → t < b' - a)
  let R := (I.powersetCard k).filter (fun s ↦ ∃ a ∈ s, ∃ b' ∈ s, a < b' ∧ b' - a ≤ t)
  have h_union : G ∪ R = I.powersetCard k := by
    ext s; simp only [Finset.mem_union, Finset.mem_filter, G, R]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hs; by_cases h : ∀ a ∈ s, ∀ b' ∈ s, a < b' → t < b' - a
      · exact Or.inl ⟨hs, h⟩
      · push Not at h; exact Or.inr ⟨hs, h⟩
  have h_disj : Disjoint G R := by
    rw [Finset.disjoint_left]; intro s hsG hsR
    simp only [Finset.mem_filter, G, R] at hsG hsR
    obtain ⟨a, ha, b', hb', hab, hle⟩ := hsR.2
    exact absurd (hsG.2 a ha b' hb' hab) (not_lt.mpr hle)
  let cover : Finset (Finset ℕ) := (I.powersetCard (k - 1)).biUnion fun s' ↦
    s'.biUnion fun a ↦ (Finset.Icc 1 t).image fun d ↦ insert (a + d) s'
  have hR_sub : R ⊆ cover := by
    intro s hsR
    simp only [Finset.mem_filter, Finset.mem_powersetCard, R] at hsR
    obtain ⟨⟨hsI, hscard⟩, a, ha, b', hb', hab, hle⟩ := hsR
    refine Finset.mem_biUnion.mpr ⟨s.erase b', Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
    · exact (Finset.erase_subset _ _).trans hsI
    · rw [Finset.card_erase_of_mem hb', hscard]
    · refine Finset.mem_biUnion.mpr ⟨a, Finset.mem_erase.mpr ⟨hab.ne, ha⟩, ?_⟩
      refine Finset.mem_image.mpr ⟨b' - a, Finset.mem_Icc.mpr ⟨by omega, hle⟩, ?_⟩
      rw [Nat.add_sub_cancel' hab.le, Finset.insert_erase hb']
  have hcover_card : cover.card ≤ (I.card.choose (k - 1)) * (k - 1) * t := by
    refine Finset.card_biUnion_le.trans ?_
    have hterm : ∀ s' ∈ I.powersetCard (k - 1),
        (s'.biUnion fun a ↦ (Finset.Icc 1 t).image fun d ↦ insert (a + d) s').card ≤
          (k - 1) * t := fun s' hs' ↦ by
      refine Finset.card_biUnion_le.trans ?_
      have hinner : ∀ a ∈ s',
          ((Finset.Icc 1 t).image fun d ↦ insert (a + d) s').card ≤ t := fun a _ ↦
        Finset.card_image_le.trans (by simp)
      calc ∑ a ∈ s', ((Finset.Icc 1 t).image fun d ↦ insert (a + d) s').card
          ≤ ∑ _a ∈ s', t := Finset.sum_le_sum hinner
        _ = s'.card * t := by simp
        _ = (k - 1) * t := by rw [(Finset.mem_powersetCard.mp hs').2]
    calc ∑ s' ∈ I.powersetCard (k - 1),
          (s'.biUnion fun a ↦ (Finset.Icc 1 t).image fun d ↦ insert (a + d) s').card
        ≤ ∑ _s' ∈ I.powersetCard (k - 1), (k - 1) * t := Finset.sum_le_sum hterm
      _ = (I.powersetCard (k - 1)).card * ((k - 1) * t) := by simp
      _ = I.card.choose (k - 1) * (k - 1) * t := by rw [Finset.card_powersetCard, mul_assoc]
  have hR_le_nat : R.card ≤ I.card ^ (k - 1) * k * t := by
    have hch : I.card.choose (k - 1) ≤ I.card ^ (k - 1) := by
      have hfac := Nat.descFactorial_eq_factorial_mul_choose I.card (k - 1)
      have hpos : 0 < (k - 1)! := Nat.factorial_pos _
      calc I.card.choose (k - 1)
          ≤ (k - 1)! * I.card.choose (k - 1) := Nat.le_mul_of_pos_left _ hpos
        _ = I.card.descFactorial (k - 1) := hfac.symm
        _ ≤ I.card ^ (k - 1) := Nat.descFactorial_le_pow _ _
    calc R.card ≤ cover.card := Finset.card_le_card hR_sub
      _ ≤ I.card.choose (k - 1) * (k - 1) * t := hcover_card
      _ ≤ I.card ^ (k - 1) * k * t :=
        Nat.mul_le_mul_right t (Nat.mul_le_mul hch (by omega))
  have hR_le : (R.card : ℝ) ≤ (I.card : ℝ) ^ (k - 1) * (k : ℝ) * (t : ℝ) := by
    exact_mod_cast hR_le_nat
  have hGR : G.card + R.card = I.card.choose k := by
    rw [← Finset.card_union_of_disjoint h_disj, h_union, Finset.card_powersetCard]
  have hch_le : (I.card.choose k : ℝ) ≤ (I.card : ℝ) ^ k / (k ! : ℝ) := by
    have hkf : (0 : ℝ) < (k ! : ℝ) := by positivity
    rw [le_div_iff₀ hkf, mul_comm]
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose I.card k).symm.trans_le
      (Nat.descFactorial_le_pow I.card k)
  have hG_le : (G.card : ℝ) ≤ (I.card : ℝ) ^ k / (k ! : ℝ) :=
    (by exact_mod_cast (show G.card ≤ I.card.choose k by omega) :
      (G.card : ℝ) ≤ (I.card.choose k : ℝ)).trans hch_le
  have hgap_ch : (I.card : ℝ) ^ k / (k ! : ℝ) - (I.card.choose k : ℝ) ≤
      (k : ℝ) ^ 2 * (I.card : ℝ) ^ (k - 1) := by
    have hkf : (1 : ℝ) ≤ (k ! : ℝ) := by exact_mod_cast Nat.factorial_pos k
    have hdiv : ((I.card : ℝ) ^ k - (I.card.descFactorial k : ℝ)) / (k ! : ℝ) =
        (I.card : ℝ) ^ k / (k ! : ℝ) - (I.card.choose k : ℝ) := by
      have hfac : (I.card.descFactorial k : ℝ) = (k ! : ℝ) * (I.card.choose k : ℝ) := by
        exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose I.card k
      rw [sub_div, hfac, mul_div_cancel_left₀ _ (by positivity)]
    rw [← hdiv]
    exact (div_le_self (sub_nonneg.mpr (by exact_mod_cast Nat.descFactorial_le_pow I.card k))
      hkf).trans (descFactorial_gap_le I.card k)
  have hGR_real : (G.card : ℝ) + (R.card : ℝ) = (I.card.choose k : ℝ) := by exact_mod_cast hGR
  exact ⟨h_union, h_disj, hR_le, sub_nonneg.mpr hG_le, by linarith⟩

end MixingAndCombinatorics

/-! ### 3. Single-Block Bonferroni Estimate, Block Mixing, and Block Partitions -/

section BlockEstimate

/-- Single-block Bonferroni approximation of
`gamma_theta(⋂ n ∈ I, {x | thetaDigit m x n < w})` by `exp (-I.card * p)`. -/
theorem single_block_prob_sub_exp_le {m w r t : ℕ} (hm : 1 ≤ m) (hw : m ≤ w) (hr : 1 ≤ r)
    (ht : 1 ≤ t) {I : Finset ℕ} (hI_pos : ∀ n ∈ I, 1 ≤ n)
    (hre : (2 * r : ℝ) * (28 * thetaPsiRateMax ^ t) ≤ 1) :
    let p := thetaDigitTailProb m w
    let ε := 28 * thetaPsiRateMax ^ t
    let E := ⋂ n ∈ I, {x : ℝ | thetaDigit m x n < w}
    |(thetaGaussMeasure m).real E - Real.exp (-((I.card : ℝ) * p))| ≤
      (∑ k ∈ Finset.Icc 2 (2 * r),
        2 * (k : ℝ) / (k ! : ℝ) * ε * ((I.card : ℝ) * p) ^ k) +
      (∑ k ∈ Finset.Icc 2 (2 * r),
        ((k : ℝ) ^ 2 + (k : ℝ) * (t : ℝ) + (k : ℝ) * (t : ℝ) * 29 ^ k) *
          (I.card : ℝ) ^ (k - 1) * p ^ k) +
      (29 ^ (2 * r + 1) + 1) * ((I.card : ℝ) * p) ^ (2 * r + 1) := by
  have hP := isProbabilityMeasure_thetaGaussMeasure hm
  let A : ℕ → Set ℝ := fun n ↦ {x : ℝ | w ≤ thetaDigit m x n}
  let p := thetaDigitTailProb m w
  let ε := 28 * thetaPsiRateMax ^ t
  let E : Set ℝ := ⋂ n ∈ I, {x : ℝ | thetaDigit m x n < w}
  have hp_nn : 0 ≤ p := thetaDigitTailProb_nonneg m w
  have hε_nn : 0 ≤ ε := mul_nonneg (by norm_num) (pow_nonneg thetaPsiRateMax_pos.le _)
  have hA_meas : ∀ n ∈ I, MeasurableSet (A n) := fun n _ ↦ by
    change MeasurableSet ((fun x ↦ thetaDigit m x n) ⁻¹' Set.Ici w)
    exact (measurable_thetaDigit m n) MeasurableSet.of_discrete
  have hE_eq : E = (⋃ n ∈ I, A n)ᶜ := by
    ext x; simp only [E, A, Set.mem_compl_iff, Set.mem_iUnion, Set.mem_iInter,
      Set.mem_ofPred_eq, not_exists, not_le]
  have hE_real : (thetaGaussMeasure m).real E = 1 - (thetaGaussMeasure m).real (⋃ n ∈ I, A n) := by
    have hadd := measureReal_add_measureReal_compl (μ := thetaGaussMeasure m)
      (Finset.measurableSet_biUnion I hA_meas)
    rw [probReal_univ, ← hE_eq] at hadd; linarith
  let S : ℕ → ℝ := fun k ↦ ∑ s ∈ I.powersetCard k, (thetaGaussMeasure m).real (⋂ n ∈ s, A n)
  have hBonf_up : (thetaGaussMeasure m).real E ≤
      1 + ∑ k ∈ Finset.Icc 1 (2 * r), (-1 : ℝ) ^ k * S k := by
    have hlo := ProbabilityTheory.bonferroni_union_lower (P := thetaGaussMeasure m) I hA_meas r
    have hneg : ∑ k ∈ Finset.Icc 1 (2 * r), (-1 : ℝ) ^ (k - 1) * S k =
        - ∑ k ∈ Finset.Icc 1 (2 * r), (-1 : ℝ) ^ k * S k := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      rw [show (-1 : ℝ) ^ k = -((-1 : ℝ) ^ (k - 1)) by
        conv_lhs => rw [← Nat.sub_add_cancel hk1, pow_succ]
        ring]
      ring
    rw [hneg] at hlo; linarith
  have hBonf_lo : 1 + ∑ k ∈ Finset.Icc 1 (2 * r + 1), (-1 : ℝ) ^ k * S k ≤
      (thetaGaussMeasure m).real E := by
    have hup := ProbabilityTheory.bonferroni_union_upper (P := thetaGaussMeasure m) I hA_meas r
    have hneg : ∑ k ∈ Finset.Icc 1 (2 * r + 1), (-1 : ℝ) ^ (k - 1) * S k =
        - ∑ k ∈ Finset.Icc 1 (2 * r + 1), (-1 : ℝ) ^ k * S k := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      rw [show (-1 : ℝ) ^ k = -((-1 : ℝ) ^ (k - 1)) by
        conv_lhs => rw [← Nat.sub_add_cancel hk1, pow_succ]
        ring]
      ring
    rw [hneg] at hup; linarith
  have hS1 : S 1 = (I.card : ℝ) * p := by
    simp only [S, Finset.powersetCard_one, Finset.sum_map, Function.Embedding.coeFn_mk]
    calc ∑ a ∈ I, (thetaGaussMeasure m).real (⋂ n ∈ ({a} : Finset ℕ), A n)
        = ∑ _a ∈ I, p := Finset.sum_congr rfl fun a ha ↦ by
          simp only [Finset.mem_singleton, Set.iInter_iInter_eq_left]
          exact thetaGaussMeasure_real_thetaDigit_ge_univ hm (hI_pos a ha) hw
      _ = (I.card : ℝ) * p := by simp
  have hS_last : S (2 * r + 1) ≤ 29 ^ (2 * r + 1) * ((I.card : ℝ) * p) ^ (2 * r + 1) := by
    have hterm : ∀ s ∈ I.powersetCard (2 * r + 1),
        (thetaGaussMeasure m).real (⋂ n ∈ s, A n) ≤ 29 ^ (2 * r + 1) * p ^ (2 * r + 1) := by
      intro s hs
      have hsub := (Finset.mem_powersetCard.mp hs).1
      have hcard := (Finset.mem_powersetCard.mp hs).2
      simpa only [hcard] using
        thetaGaussMeasure_real_iInter_ge_le hm hw fun n hn ↦ hI_pos n (hsub hn)
    have hch : (I.card.choose (2 * r + 1) : ℝ) ≤ (I.card : ℝ) ^ (2 * r + 1) := by
      have hfac := Nat.descFactorial_eq_factorial_mul_choose I.card (2 * r + 1)
      exact_mod_cast (Nat.le_mul_of_pos_left _ (Nat.factorial_pos (2 * r + 1))).trans
        (hfac.symm.trans_le (Nat.descFactorial_le_pow I.card (2 * r + 1)))
    calc S (2 * r + 1)
        ≤ ∑ _s ∈ I.powersetCard (2 * r + 1), (29 ^ (2 * r + 1) * p ^ (2 * r + 1)) :=
          Finset.sum_le_sum hterm
      _ = (I.card.choose (2 * r + 1) : ℝ) * (29 ^ (2 * r + 1) * p ^ (2 * r + 1)) := by
          simp [Finset.card_powersetCard]
      _ ≤ (I.card : ℝ) ^ (2 * r + 1) * (29 ^ (2 * r + 1) * p ^ (2 * r + 1)) :=
          mul_le_mul_of_nonneg_right hch (by positivity)
      _ = 29 ^ (2 * r + 1) * ((I.card : ℝ) * p) ^ (2 * r + 1) := by rw [mul_pow]; ring
  have hS_k_err : ∀ k ∈ Finset.Icc 2 (2 * r),
      |S k - ((I.card : ℝ) * p) ^ k / (k ! : ℝ)| ≤
        2 * (k : ℝ) / (k ! : ℝ) * ε * ((I.card : ℝ) * p) ^ k +
        ((k : ℝ) ^ 2 + (k : ℝ) * (t : ℝ) + (k : ℝ) * (t : ℝ) * 29 ^ k) *
          (I.card : ℝ) ^ (k - 1) * p ^ k := by
    intro k hk
    have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk2r : k ≤ 2 * r := (Finset.mem_Icc.mp hk).2
    let G := (I.powersetCard k).filter (fun s ↦ ∀ a ∈ s, ∀ b' ∈ s, a < b' → t < b' - a)
    let R := (I.powersetCard k).filter (fun s ↦ ∃ a ∈ s, ∃ b' ∈ s, a < b' ∧ b' - a ≤ t)
    obtain ⟨hGR_u, hGR_d, hR_card, hG_lo, hG_hi⟩ := powersetCard_split_gap_bounds I hk2
    have hS_split : S k = (∑ s ∈ G, (thetaGaussMeasure m).real (⋂ n ∈ s, A n)) +
        (∑ s ∈ R, (thetaGaussMeasure m).real (⋂ n ∈ s, A n)) := by
      dsimp only [S]
      rw [← Finset.sum_union hGR_d, hGR_u]
    have hG_err : |∑ s ∈ G, ((thetaGaussMeasure m).real (⋂ n ∈ s, A n) - p ^ k)| ≤
        2 * (k : ℝ) / (k ! : ℝ) * ε * ((I.card : ℝ) * p) ^ k := by
      have hterm : ∀ s ∈ G, |(thetaGaussMeasure m).real (⋂ n ∈ s, A n) - p ^ k| ≤
          ((1 + ε) ^ k - 1) * p ^ k := fun s hs ↦ by
        have hs' := Finset.mem_filter.mp hs
        have hsI := (Finset.mem_powersetCard.mp hs'.1).1
        have hscard := (Finset.mem_powersetCard.mp hs'.1).2
        have hgap : ∀ a ∈ s, ∀ b' ∈ s, a < b' → t + 1 ≤ b' - a := fun a ha b' hb' hab ↦
          hs'.2 a ha b' hb' hab
        simpa only [hscard, Nat.add_sub_cancel] using
          thetaGaussMeasure_real_iInter_ge_sub_pow_le hm hw (g := t + 1) (by omega) k s hscard
            (fun n hn ↦ hI_pos n (hsI hn)) hgap
      have h1e : (1 + ε) ^ k - 1 ≤ 2 * (k : ℝ) * ε :=
        one_add_pow_sub_one_le hε_nn ((mul_le_mul_of_nonneg_right
          (by exact_mod_cast hk2r : (k : ℝ) ≤ (2 * r : ℝ)) hε_nn).trans hre)
      have hG_card_le : (G.card : ℝ) ≤ (I.card : ℝ) ^ k / (k ! : ℝ) := by linarith
      calc |∑ s ∈ G, ((thetaGaussMeasure m).real (⋂ n ∈ s, A n) - p ^ k)|
          ≤ ∑ s ∈ G, |(thetaGaussMeasure m).real (⋂ n ∈ s, A n) - p ^ k| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _s ∈ G, ((1 + ε) ^ k - 1) * p ^ k := Finset.sum_le_sum hterm
        _ = (G.card : ℝ) * (((1 + ε) ^ k - 1) * p ^ k) := by simp
        _ ≤ ((I.card : ℝ) ^ k / (k ! : ℝ)) * ((2 * (k : ℝ) * ε) * p ^ k) :=
            mul_le_mul hG_card_le (mul_le_mul_of_nonneg_right h1e (pow_nonneg hp_nn _))
              (mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (by linarith))) (pow_nonneg hp_nn _))
              (by positivity)
        _ = 2 * (k : ℝ) / (k ! : ℝ) * ε * ((I.card : ℝ) * p) ^ k := by rw [mul_pow]; ring
    have hR_sum : ∑ s ∈ R, (thetaGaussMeasure m).real (⋂ n ∈ s, A n) ≤
        (k : ℝ) * (t : ℝ) * 29 ^ k * (I.card : ℝ) ^ (k - 1) * p ^ k := by
      have hterm : ∀ s ∈ R, (thetaGaussMeasure m).real (⋂ n ∈ s, A n) ≤ 29 ^ k * p ^ k := by
        intro s hs
        have hs1 := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hs).1
        simpa only [hs1.2] using
          thetaGaussMeasure_real_iInter_ge_le hm hw fun n hn ↦ hI_pos n (hs1.1 hn)
      calc ∑ s ∈ R, (thetaGaussMeasure m).real (⋂ n ∈ s, A n)
          ≤ ∑ _s ∈ R, 29 ^ k * p ^ k := Finset.sum_le_sum hterm
        _ = (R.card : ℝ) * (29 ^ k * p ^ k) := by simp
        _ ≤ ((I.card : ℝ) ^ (k - 1) * (k : ℝ) * (t : ℝ)) * (29 ^ k * p ^ k) :=
            mul_le_mul_of_nonneg_right hR_card (by positivity)
        _ = (k : ℝ) * (t : ℝ) * 29 ^ k * (I.card : ℝ) ^ (k - 1) * p ^ k := by ring
    have hR_nn : 0 ≤ ∑ s ∈ R, (thetaGaussMeasure m).real (⋂ n ∈ s, A n) :=
      Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg
    have hG_sum_eq : (∑ s ∈ G, ((thetaGaussMeasure m).real (⋂ n ∈ s, A n) - p ^ k)) =
        (∑ s ∈ G, (thetaGaussMeasure m).real (⋂ n ∈ s, A n)) - (G.card : ℝ) * p ^ k := by
      rw [Finset.sum_sub_distrib]; simp
    have hG_count_err : |((I.card : ℝ) ^ k / (k ! : ℝ) - (G.card : ℝ)) * p ^ k| ≤
        ((k : ℝ) ^ 2 + (k : ℝ) * (t : ℝ)) * (I.card : ℝ) ^ (k - 1) * p ^ k := by
      rw [abs_of_nonneg (mul_nonneg hG_lo (pow_nonneg hp_nn _))]
      exact mul_le_mul_of_nonneg_right hG_hi (pow_nonneg hp_nn _)
    have hdecomp : S k - ((I.card : ℝ) * p) ^ k / (k ! : ℝ) =
        (∑ s ∈ G, ((thetaGaussMeasure m).real (⋂ n ∈ s, A n) - p ^ k)) -
          ((I.card : ℝ) ^ k / (k ! : ℝ) - (G.card : ℝ)) * p ^ k +
          (∑ s ∈ R, (thetaGaussMeasure m).real (⋂ n ∈ s, A n)) := by
      rw [hS_split, hG_sum_eq, mul_pow]; ring
    rw [hdecomp]
    calc |(∑ s ∈ G, ((thetaGaussMeasure m).real (⋂ n ∈ s, A n) - p ^ k)) -
            ((I.card : ℝ) ^ k / (k ! : ℝ) - (G.card : ℝ)) * p ^ k +
            (∑ s ∈ R, (thetaGaussMeasure m).real (⋂ n ∈ s, A n))|
        ≤ |∑ s ∈ G, ((thetaGaussMeasure m).real (⋂ n ∈ s, A n) - p ^ k) -
            ((I.card : ℝ) ^ k / (k ! : ℝ) - (G.card : ℝ)) * p ^ k| +
            |∑ s ∈ R, (thetaGaussMeasure m).real (⋂ n ∈ s, A n)| := abs_add_le _ _
      _ ≤ (|∑ s ∈ G, ((thetaGaussMeasure m).real (⋂ n ∈ s, A n) - p ^ k)| +
            |((I.card : ℝ) ^ k / (k ! : ℝ) - (G.card : ℝ)) * p ^ k|) +
            |∑ s ∈ R, (thetaGaussMeasure m).real (⋂ n ∈ s, A n)| :=
          add_le_add (abs_sub _ _) le_rfl
      _ ≤ (2 * (k : ℝ) / (k ! : ℝ) * ε * ((I.card : ℝ) * p) ^ k +
            ((k : ℝ) ^ 2 + (k : ℝ) * (t : ℝ)) * (I.card : ℝ) ^ (k - 1) * p ^ k) +
            (k : ℝ) * (t : ℝ) * 29 ^ k * (I.card : ℝ) ^ (k - 1) * p ^ k :=
          add_le_add (add_le_add hG_err hG_count_err) (by rwa [abs_of_nonneg hR_nn])
      _ = _ := by ring
  let T_main : ℝ :=
    ∑ k ∈ Finset.range (2 * r + 1), (-1 : ℝ) ^ k * ((I.card : ℝ) * p) ^ k / (k ! : ℝ)
  have hS_main : (1 + ∑ k ∈ Finset.Icc 1 (2 * r), (-1 : ℝ) ^ k * S k) - T_main =
      ∑ k ∈ Finset.Icc 2 (2 * r), (-1 : ℝ) ^ k * (S k - ((I.card : ℝ) * p) ^ k / (k ! : ℝ)) := by
    have hT_split : T_main = 1 - (I.card : ℝ) * p +
        ∑ k ∈ Finset.Icc 2 (2 * r), (-1 : ℝ) ^ k * ((I.card : ℝ) * p) ^ k / (k ! : ℝ) := by
      dsimp only [T_main]
      rw [← Nat.Ico_zero_eq_range,
        Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < 2 * r + 1),
        Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < 2 * r + 1),
        show Finset.Ico 2 (2 * r + 1) = Finset.Icc 2 (2 * r) from rfl]
      simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, div_one, pow_one,
        Nat.factorial_one]
      ring
    have hS_split2 : 1 + ∑ k ∈ Finset.Icc 1 (2 * r), (-1 : ℝ) ^ k * S k =
        1 - (I.card : ℝ) * p + ∑ k ∈ Finset.Icc 2 (2 * r), (-1 : ℝ) ^ k * S k := by
      rw [show Finset.Icc 1 (2 * r) = Finset.Ico 1 (2 * r + 1) from rfl,
        Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < 2 * r + 1),
        show Finset.Ico (1 + 1) (2 * r + 1) = Finset.Icc 2 (2 * r) from rfl]
      simp only [pow_one, neg_one_mul, hS1]; ring
    rw [hS_split2, hT_split]
    rw [show (1 - (I.card : ℝ) * p + ∑ k ∈ Finset.Icc 2 (2 * r), (-1 : ℝ) ^ k * S k) -
        (1 - (I.card : ℝ) * p +
          ∑ k ∈ Finset.Icc 2 (2 * r), (-1 : ℝ) ^ k * ((I.card : ℝ) * p) ^ k / (k ! : ℝ)) =
        ∑ k ∈ Finset.Icc 2 (2 * r),
          ((-1 : ℝ) ^ k * S k - (-1 : ℝ) ^ k * ((I.card : ℝ) * p) ^ k / (k ! : ℝ)) by
      rw [Finset.sum_sub_distrib]; ring]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hS_main_abs : |(1 + ∑ k ∈ Finset.Icc 1 (2 * r), (-1 : ℝ) ^ k * S k) - T_main| ≤
      (∑ k ∈ Finset.Icc 2 (2 * r),
        2 * (k : ℝ) / (k ! : ℝ) * ε * ((I.card : ℝ) * p) ^ k) +
      (∑ k ∈ Finset.Icc 2 (2 * r),
        ((k : ℝ) ^ 2 + (k : ℝ) * (t : ℝ) + (k : ℝ) * (t : ℝ) * 29 ^ k) *
          (I.card : ℝ) ^ (k - 1) * p ^ k) := by
    rw [hS_main, ← Finset.sum_add_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact hS_k_err k hk
  have hIcc_step : ∑ k ∈ Finset.Icc 1 (2 * r + 1), (-1 : ℝ) ^ k * S k =
      (∑ k ∈ Finset.Icc 1 (2 * r), (-1 : ℝ) ^ k * S k) - S (2 * r + 1) := by
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ 2 * r + 1),
      show (-1 : ℝ) ^ (2 * r + 1) = -1 by
        rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]]
    ring
  have hS_nn : 0 ≤ S (2 * r + 1) := Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg
  have hE_vs_main : |(thetaGaussMeasure m).real E - T_main| ≤
      |(1 + ∑ k ∈ Finset.Icc 1 (2 * r), (-1 : ℝ) ^ k * S k) - T_main| + S (2 * r + 1) := by
    rw [hIcc_step] at hBonf_lo
    have h_le_abs := le_abs_self ((1 + ∑ k ∈ Finset.Icc 1 (2 * r), (-1 : ℝ) ^ k * S k) - T_main)
    have h_neg_abs := neg_le_abs ((1 + ∑ k ∈ Finset.Icc 1 (2 * r), (-1 : ℝ) ^ k * S k) - T_main)
    rw [abs_le]; constructor <;> linarith [h_le_abs, h_neg_abs, hBonf_up, hBonf_lo, hS_nn]
  have hExp_err := abs_exp_neg_sub_altExpTrunc_even_le
    (mul_nonneg (Nat.cast_nonneg I.card) hp_nn) r
  have hT_eq : altExpTrunc (2 * r) ((I.card : ℝ) * p) = T_main := rfl
  rw [hT_eq] at hExp_err
  have htri_final : |(thetaGaussMeasure m).real E - Real.exp (-((I.card : ℝ) * p))| ≤
      |(thetaGaussMeasure m).real E - T_main| + |Real.exp (-((I.card : ℝ) * p)) - T_main| := by
    rw [abs_sub_comm (Real.exp _) T_main]; exact abs_sub_le _ _ _
  dsimp only
  linarith [hE_vs_main, hS_main_abs, hS_last, hExp_err, htri_final]

/-- Exponential decoupling across `L` blocks separated by gap `t ≥ 1`. -/
theorem block_inter_prob_sub_prod_le {m w B t L N : ℕ} (hm : 1 ≤ m) (hB : 1 ≤ B) (ht : 1 ≤ t) :
    let P := B + t
    let I : ℕ → Finset ℕ := fun j ↦ Finset.Icc (j * P + 1) (min (j * P + B) N)
    let E : ℕ → Set ℝ := fun j ↦ ⋂ n ∈ I j, {x : ℝ | thetaDigit m x n < w}
    let ε := 28 * thetaPsiRateMax ^ t
    |(thetaGaussMeasure m).real (⋂ j ∈ Finset.range L, E j) -
        ∏ j ∈ Finset.range L, (thetaGaussMeasure m).real (E j)| ≤
      (1 + ε) ^ L - 1 := by
  have hP := isProbabilityMeasure_thetaGaussMeasure hm
  dsimp only
  set P := B + t
  let I : ℕ → Finset ℕ := fun j ↦ Finset.Icc (j * P + 1) (min (j * P + B) N)
  let E : ℕ → Set ℝ := fun j ↦ ⋂ n ∈ I j, {x : ℝ | thetaDigit m x n < w}
  set ε := 28 * thetaPsiRateMax ^ t
  have hε_nn : 0 ≤ ε := mul_nonneg (by norm_num) (pow_nonneg thetaPsiRateMax_pos.le _)
  have hE_past : ∀ j : ℕ, MeasurableSet[thetaPastSigma m (j * P + B)] (E j) := fun j ↦ by
    refine Finset.measurableSet_biInter (I j) fun n hn ↦ ?_
    have hn' := Finset.mem_Icc.mp hn
    have hpre : {x : ℝ | thetaDigit m x n < w} =
        (fun x : ℝ ↦ (thetaDigit m x n : ℝ)) ⁻¹' Set.Iio (w : ℝ) := by
      ext x; simp
    rw [hpre]
    exact measurableSet_thetaPastSigma_of_le (by omega) (hn'.2.trans (min_le_left _ _))
      measurableSet_Iio
  have hE_fut : ∀ j : ℕ, MeasurableSet[thetaFutureSigma m (j * P + 1)] (E j) := fun j ↦ by
    refine Finset.measurableSet_biInter (I j) fun n hn ↦ ?_
    have hn' := Finset.mem_Icc.mp hn
    have hpre : {x : ℝ | thetaDigit m x n < w} =
        (fun x : ℝ ↦ (thetaDigit m x n : ℝ)) ⁻¹' Set.Iio (w : ℝ) := by
      ext x; simp
    rw [hpre]
    exact measurableSet_thetaFutureSigma_of_ge hn'.1 measurableSet_Iio
  induction L with
  | zero => simp [probReal_univ]
  | succ L ih =>
    rcases Nat.eq_zero_or_pos L with rfl | hL
    · rw [Finset.range_one, Finset.set_biInter_singleton, Finset.prod_singleton, sub_self,
        abs_zero, zero_add, pow_one, add_sub_cancel_left]
      exact hε_nn
    · have hPast_inter : MeasurableSet[thetaPastSigma m ((L - 1) * P + B)]
          (⋂ j ∈ Finset.range L, E j) := by
        refine Finset.measurableSet_biInter (Finset.range L) fun j hj ↦ ?_
        have hj' : j ≤ L - 1 := Nat.le_pred_of_lt (Finset.mem_range.mp hj)
        have hle : thetaPastSigma m (j * P + B) ≤ thetaPastSigma m ((L - 1) * P + B) :=
          thetaPastSigma_mono (by nlinarith)
        exact hle _ (hE_past j)
      have hFut_L : MeasurableSet[thetaFutureSigma m (((L - 1) * P + B) + (t + 1))] (E L) := by
        have heq : ((L - 1) * P + B) + (t + 1) = L * P + 1 := by
          have : L = (L - 1) + 1 := by omega
          conv_rhs => rw [this, add_mul, one_mul]
          dsimp only [P]; ring
        rw [heq]; exact hE_fut L
      have hpos_past : 1 ≤ (L - 1) * P + B := Nat.le_add_left_of_le hB
      have hmix := thetaGaussMeasure_real_thetaPast_inter_thetaFuture_sub_le hm
        hpos_past (by omega : 1 ≤ t + 1) hPast_inter hFut_L
      have hconst_le : thetaPsiConst m * thetaRuelleRate m ^ (t + 1) ≤ ε := by
        rw [thetaPsiConst_def, pow_succ]
        have hq_pos := thetaRuelleRate_pos hm
        have hq_le := pow_le_pow_left₀ hq_pos.le (thetaRuelleRate_le_thetaPsiRateMax hm) t
        calc (28 / thetaRuelleRate m) * (thetaRuelleRate m ^ t * thetaRuelleRate m)
            = 28 * thetaRuelleRate m ^ t := by field_simp [hq_pos.ne']
          _ ≤ 28 * thetaPsiRateMax ^ t := mul_le_mul_of_nonneg_left hq_le (by norm_num)
      have hA_le : (thetaGaussMeasure m).real (⋂ j ∈ Finset.range L, E j) ≤ (1 + ε) ^ L := by
        have hup := (abs_le.mp (show |(thetaGaussMeasure m).real (⋂ j ∈ Finset.range L, E j) -
            ∏ j ∈ Finset.range L, (thetaGaussMeasure m).real (E j)| ≤ (1 + ε) ^ L - 1
          from ih)).2
        have hprod_le : ∏ j ∈ Finset.range L, (thetaGaussMeasure m).real (E j) ≤ 1 :=
          Finset.prod_le_one₀ (fun _ _ ↦ measureReal_nonneg) (fun _ _ ↦ measureReal_le_one)
        linarith
      have hEL_le : (thetaGaussMeasure m).real (E L) ≤ 1 := measureReal_le_one
      have hEL_nn : 0 ≤ (thetaGaussMeasure m).real (E L) := measureReal_nonneg
      have hsplit : (⋂ j ∈ Finset.range (L + 1), E j) = (⋂ j ∈ Finset.range L, E j) ∩ E L := by
        rw [Finset.range_add_one, Finset.set_biInter_insert, Set.inter_comm]
      have hprod_eq : ∏ j ∈ Finset.range (L + 1), (thetaGaussMeasure m).real (E j) =
          (∏ j ∈ Finset.range L, (thetaGaussMeasure m).real (E j)) *
            (thetaGaussMeasure m).real (E L) := Finset.prod_range_succ _ L
      rw [hsplit, hprod_eq]
      have htri : |(thetaGaussMeasure m).real ((⋂ j ∈ Finset.range L, E j) ∩ E L) -
            (∏ j ∈ Finset.range L, (thetaGaussMeasure m).real (E j)) *
              (thetaGaussMeasure m).real (E L)| ≤
          |(thetaGaussMeasure m).real ((⋂ j ∈ Finset.range L, E j) ∩ E L) -
            (thetaGaussMeasure m).real (⋂ j ∈ Finset.range L, E j) *
              (thetaGaussMeasure m).real (E L)| +
          |(thetaGaussMeasure m).real (⋂ j ∈ Finset.range L, E j) -
            ∏ j ∈ Finset.range L, (thetaGaussMeasure m).real (E j)| *
              (thetaGaussMeasure m).real (E L) := by
        calc _ ≤ |(thetaGaussMeasure m).real ((⋂ j ∈ Finset.range L, E j) ∩ E L) -
                (thetaGaussMeasure m).real (⋂ j ∈ Finset.range L, E j) *
                  (thetaGaussMeasure m).real (E L)| +
              |(thetaGaussMeasure m).real (⋂ j ∈ Finset.range L, E j) *
                  (thetaGaussMeasure m).real (E L) -
                (∏ j ∈ Finset.range L, (thetaGaussMeasure m).real (E j)) *
                  (thetaGaussMeasure m).real (E L)| := abs_sub_le _ _ _
          _ = _ := by rw [← sub_mul, abs_mul, abs_of_nonneg hEL_nn]
      have h1 : |(thetaGaussMeasure m).real ((⋂ j ∈ Finset.range L, E j) ∩ E L) -
            (thetaGaussMeasure m).real (⋂ j ∈ Finset.range L, E j) *
              (thetaGaussMeasure m).real (E L)| ≤ ε * (1 + ε) ^ L := by
        calc _ ≤ thetaPsiConst m * thetaRuelleRate m ^ (t + 1) *
              (thetaGaussMeasure m).real (⋂ j ∈ Finset.range L, E j) *
              (thetaGaussMeasure m).real (E L) := hmix
          _ ≤ ε * (1 + ε) ^ L * 1 :=
              mul_le_mul (mul_le_mul hconst_le hA_le measureReal_nonneg hε_nn) hEL_le
                measureReal_nonneg (mul_nonneg hε_nn (pow_nonneg (by linarith) _))
          _ = ε * (1 + ε) ^ L := mul_one _
      have h2 : |(thetaGaussMeasure m).real (⋂ j ∈ Finset.range L, E j) -
            ∏ j ∈ Finset.range L, (thetaGaussMeasure m).real (E j)| *
              (thetaGaussMeasure m).real (E L) ≤ (1 + ε) ^ L - 1 := by
        calc _ ≤ ((1 + ε) ^ L - 1) * 1 :=
              mul_le_mul ih hEL_le hEL_nn (sub_nonneg.mpr (one_le_pow₀ (by linarith)))
          _ = (1 + ε) ^ L - 1 := mul_one _
      calc _ ≤ ε * (1 + ε) ^ L + ((1 + ε) ^ L - 1) := htri.trans (add_le_add h1 h2)
        _ = (1 + ε) ^ (L + 1) - 1 := by rw [pow_succ]; ring

/-- Block-and-gap partition properties for `Finset.Icc 1 N` with block length `B ≥ 1` and
gap length `t ≥ 1`. -/
theorem block_partition_props {N B t : ℕ} (hN : 1 ≤ N) (hB : 1 ≤ B) (ht : 1 ≤ t) :
    let P := B + t
    let L := (N + P - 1) / P
    let I : ℕ → Finset ℕ := fun j ↦ Finset.Icc (j * P + 1) (min (j * P + B) N)
    1 ≤ L ∧ L ≤ N / B + 1 ∧
      (∀ j ∈ Finset.range L, 1 ≤ (I j).card ∧ (I j).card ≤ B ∧ ∀ n ∈ I j, 1 ≤ n ∧ n ≤ N) ∧
      (Finset.Icc 1 N \ (Finset.range L).biUnion I).card ≤ L * t ∧
      (Finset.range L : Set ℕ).PairwiseDisjoint I ∧
      (Finset.range L).biUnion I ⊆ Finset.Icc 1 N := by
  dsimp only
  set P := B + t
  set L := (N + P - 1) / P
  let I : ℕ → Finset ℕ := fun j ↦ Finset.Icc (j * P + 1) (min (j * P + B) N)
  have hP_pos : 0 < P := by omega
  have hL1 : 1 ≤ L := by
    rw [Nat.le_div_iff_mul_le hP_pos, one_mul]; omega
  have hL_ub : L ≤ N / B + 1 := by
    have hdiv_mod := Nat.div_add_mod N B
    rw [mul_comm B (N / B)] at hdiv_mod
    have hmod := Nat.mod_lt N hB
    have hN_lt : N ≤ N / B * B + (B - 1) := by omega
    have hmul_le : N / B * B ≤ N / B * P := Nat.mul_le_mul_left _ (by omega : B ≤ P)
    have hsucc : (N / B + 1) * P = N / B * P + P := Nat.succ_mul (N / B) P
    have hP_le : N + P - 1 ≤ (N / B + 1) * P + (P - 1) := by omega
    have hdiv := Nat.div_le_div_right (c := P) hP_le
    have hdiv_rhs : ((N / B + 1) * P + (P - 1)) / P = N / B + 1 := by
      rw [mul_comm (N / B + 1) P, Nat.mul_add_div hP_pos,
        Nat.div_eq_of_lt (a := P - 1) (b := P) (by omega), add_zero]
    omega
  have hI_props : ∀ j ∈ Finset.range L,
      1 ≤ (I j).card ∧ (I j).card ≤ B ∧ ∀ n ∈ I j, 1 ≤ n ∧ n ≤ N := by
    intro j hj
    have hjL : j < L := Finset.mem_range.mp hj
    have hjP : j * P + 1 ≤ N := by
      have h1 : (j + 1) * P ≤ L * P := Nat.mul_le_mul_right P hjL
      have h2 : L * P ≤ N + P - 1 := Nat.div_mul_le_self (N + P - 1) P
      have h3 : (j + 1) * P = j * P + P := by ring
      omega
    have h_card : (I j).card = min (j * P + B) N - (j * P + 1) + 1 := by
      rw [Nat.card_Icc]; omega
    refine ⟨?_, ?_, ?_⟩
    · have : j * P + 1 ≤ min (j * P + B) N := le_min (by omega) hjP
      omega
    · have : min (j * P + B) N ≤ j * P + B := min_le_left _ _
      omega
    · intro n hn; rw [Finset.mem_Icc] at hn
      exact ⟨by omega, hn.2.trans (min_le_right _ _)⟩
  have h_disj : (Finset.range L : Set ℕ).PairwiseDisjoint I := fun j₁ _ j₂ _ hne ↦ by
    rw [Function.onFun_apply, Finset.disjoint_left]
    intro n hn₁ hn₂
    simp only [I, Finset.mem_Icc] at hn₁ hn₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (j₁ + 1) * P ≤ j₂ * P := Nat.mul_le_mul_right P hlt
      have : j₁ * P + B < j₂ * P + 1 := by
        calc j₁ * P + B < j₁ * P + P := by omega
          _ = (j₁ + 1) * P := by ring
          _ ≤ j₂ * P := this
          _ < j₂ * P + 1 := by omega
      linarith [hn₁.2.trans (min_le_left _ _), hn₂.1]
    · have : (j₂ + 1) * P ≤ j₁ * P := Nat.mul_le_mul_right P hgt
      have : j₂ * P + B < j₁ * P + 1 := by
        calc j₂ * P + B < j₂ * P + P := by omega
          _ = (j₂ + 1) * P := by ring
          _ ≤ j₁ * P := this
          _ < j₁ * P + 1 := by omega
      linarith [hn₂.2.trans (min_le_left _ _), hn₁.1]
  have h_bi_sub : (Finset.range L).biUnion I ⊆ Finset.Icc 1 N := by
    intro n hn
    obtain ⟨j, hj, hnj⟩ := Finset.mem_biUnion.mp hn
    exact Finset.mem_Icc.mpr ((hI_props j hj).2.2 n hnj)
  have h_gap_sub : Finset.Icc 1 N \ (Finset.range L).biUnion I ⊆
      (Finset.range L).biUnion fun j ↦ Finset.Icc (j * P + B + 1) (j * P + B + t) := by
    intro n hn
    rw [Finset.mem_sdiff, Finset.mem_Icc] at hn
    obtain ⟨⟨hn1, hnN⟩, hnot⟩ := hn
    let j := (n - 1) / P
    have hdiv_n : j * P + (n - 1) % P = n - 1 := by
      have := Nat.div_add_mod (n - 1) P
      rwa [mul_comm P j] at this
    have hmod_n : (n - 1) % P < P := Nat.mod_lt (n - 1) hP_pos
    have hjL : j < L := by
      have hdiv_L := Nat.div_add_mod (N + P - 1) P
      rw [mul_comm P L] at hdiv_L
      have hmod_L := Nat.mod_lt (N + P - 1) hP_pos
      have hNL : N ≤ L * P := by omega
      by_contra hge; push Not at hge
      have hLP : L * P ≤ j * P := Nat.mul_le_mul_right P hge
      omega
    have hnot_Ij : n ∉ I j :=
      fun h ↦ hnot (Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hjL, h⟩)
    simp only [I, Finset.mem_Icc, not_and, not_le] at hnot_Ij
    have hgt : min (j * P + B) N < n := hnot_Ij (by omega)
    have hgt_B : j * P + B < n := by
      rcases lt_or_ge (j * P + B) N with hlt | hle
      · rwa [min_eq_left hlt.le] at hgt
      · rw [min_eq_right hle] at hgt; omega
    refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hjL, Finset.mem_Icc.mpr ⟨by omega, ?_⟩⟩
    omega
  have h_gap_card : (Finset.Icc 1 N \ (Finset.range L).biUnion I).card ≤ L * t := by
    refine (Finset.card_le_card h_gap_sub).trans ?_
    refine (Finset.card_biUnion_le).trans (le_of_eq ?_)
    calc ∑ j ∈ Finset.range L, (Finset.Icc (j * P + B + 1) (j * P + B + t)).card
        = ∑ _j ∈ Finset.range L, t := Finset.sum_congr rfl fun j _ ↦ by rw [Nat.card_Icc]; omega
      _ = L * t := by simp
  exact ⟨hL1, hL_ub, hI_props, h_gap_card, h_disj, h_bi_sub⟩

end BlockEstimate

end Papers.arxiv_2309_12654.ThetaExpansion
