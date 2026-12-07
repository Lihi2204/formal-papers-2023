module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander A. Davydov, Stefano Marcugini,
   Fernanda Pambianco, "Further results on covering codes with radius R and codimension tR + 1",
   arXiv:2310.02715 (v2), https://arxiv.org/abs/2310.02715. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_02715.StepAsymptotics

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Large-`q` Step Thresholds and Uncovered-Point Bounds (Lemma 3.6)

This module formalizes Lemma 3.6 (`\label{lem42:w>=}`, Eq. (3.19)) of Davydov, Marcugini, and
Pambianco (`arXiv:2310.02715v2`) under standard Lean axioms, proving that for any fixed `R ≥ 3`
and `k ≥ R! / R^(R - 2)`, all sufficiently large finite fields `F` admit a greedy
`ConstructionBTrace` of length `stepCount k R (Fintype.card F)` leaving at most `1` (hence `≤ R`)
uncovered point.

## Main declarations

* `Papers.arxiv_2310_02715.eventually_fProd_threshold`: large-`q` product bound
  `q^R * fProd q R (stepCount k R q) < 2 ≤ R` for `k ≥ R! / R^(R - 2)`.
* `Papers.arxiv_2310_02715.eventually_optStepCount_fProd_threshold`: specialization to
  `optStepCount R q`.
* `Papers.arxiv_2310_02715.eventually_greedy_trace_uncovered_le_one`: existence of a greedy
  `ConstructionBTrace F R (stepCount k R q)` for large `q` leaving at most `1` uncovered point.
* `Papers.arxiv_2310_02715.nonvacuity_R3_values`: concrete evaluation of `gBound`, `dMinus`, and
  `dPlus` at `R = 3`.

## Source correspondence

* `main.tex` (`arXiv:2310.02715v2`, Section 3.2, lines 759–784): `eventually_fProd_threshold`,
  `eventually_optStepCount_fProd_threshold`,
  `eventually_greedy_trace_uncovered_le_one`.
* `nonvacuity_R3_values`: sanity evaluation of `gBound`, `dMinus`, `dPlus` at `R = 3`.

## Formalization notes

* The greedy trace theorem `eventually_greedy_trace_uncovered_le_one` incorporates the repaired
  Eq. (3.2) step estimate via `one_sub_div_le_exp_repaired` and
  `tendsto_repaired_correction_sum`.
-/

public section

namespace Papers.arxiv_2310_02715

open Finset Function Set

private lemma pow_le_mul_sum_Ico {R : ℕ} (hR : 1 ≤ R) (n : ℕ) :
    (n : ℝ) ^ R ≤ (R : ℝ) * ∑ u ∈ Finset.Ico 1 (n + 1), (u : ℝ) ^ (R - 1) := by
  induction n with
  | zero => simp [zero_pow (by omega : R ≠ 0)]
  | succ n ih =>
    rw [Finset.sum_Ico_succ_top (by omega), mul_add]
    have hdiff : ((n + 1 : ℕ) : ℝ) ^ R - (n : ℝ) ^ R ≤ (R : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (R - 1) := by
      have hgeom := geom_sum₂_mul ((n + 1 : ℕ) : ℝ) (n : ℝ) R
      have hsum_le :
          ∑ i ∈ Finset.range R, ((n + 1 : ℕ) : ℝ) ^ i * (n : ℝ) ^ (R - 1 - i) ≤
            (R : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (R - 1) := by
        calc
          ∑ i ∈ Finset.range R, ((n + 1 : ℕ) : ℝ) ^ i * (n : ℝ) ^ (R - 1 - i)
              ≤ ∑ _i ∈ Finset.range R, ((n + 1 : ℕ) : ℝ) ^ (R - 1) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hiR : i ≤ R - 1 := by have := Finset.mem_range.mp hi; omega
            have hle : (n : ℝ) ^ (R - 1 - i) ≤ ((n + 1 : ℕ) : ℝ) ^ (R - 1 - i) :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) (by push_cast; linarith) _
            calc
              ((n + 1 : ℕ) : ℝ) ^ i * (n : ℝ) ^ (R - 1 - i)
                  ≤ ((n + 1 : ℕ) : ℝ) ^ i * ((n + 1 : ℕ) : ℝ) ^ (R - 1 - i) :=
                mul_le_mul_of_nonneg_left hle (by positivity)
              _ = ((n + 1 : ℕ) : ℝ) ^ (i + (R - 1 - i)) := (pow_add _ _ _).symm
              _ = ((n + 1 : ℕ) : ℝ) ^ (R - 1) := by congr 1; omega
          _ = (R : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (R - 1) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have h1 : ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 := by push_cast; ring
      have heq : ∑ i ∈ Finset.range R, ((n + 1 : ℕ) : ℝ) ^ i * (n : ℝ) ^ (R - 1 - i) =
          ((n + 1 : ℕ) : ℝ) ^ R - (n : ℝ) ^ R := by
        simpa [h1, mul_one] using hgeom
      linarith
    linarith

private lemma eventually_exp_error_lt_two {k : ℝ} (hk : 0 < k) {R : ℕ} (hR : 3 ≤ R)
    (hk_ge : (R.factorial : ℝ) / (R : ℝ) ^ (R - 2) ≤ k) :
    ∀ᶠ q : ℕ in Filter.atTop,
      Real.exp (((R : ℝ) ^ R / (R.factorial : ℝ)) *
          (-dMinus q R (stepCount k R q) +
            ((R : ℝ) ^ R / (R.factorial : ℝ)) * dPlus q R (stepCount k R q)) +
        ∑ m ∈ Finset.Icc 1 (stepCount k R q),
          ((bCount R m 1 : ℝ) * (theta (R - 3) q : ℝ)) / ((q : ℝ) ^ (R - 2) * ((q : ℝ) + 1)) +
        (R : ℝ) * Real.log q) < 2 := by
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  have hfac_pos : (0 : ℝ) < (R.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos R)
  have hlog_div : Filter.Tendsto (fun q : ℕ ↦ (R : ℝ) * Real.log q / ((q : ℝ) + 1))
      Filter.atTop (nhds 0) := by
    have hlog1 : Filter.Tendsto (fun q : ℕ ↦ Real.log (q : ℝ) / (q : ℝ) ^ (1 : ℝ))
        Filter.atTop (nhds 0) :=
      (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
    have h1 := hlog1.const_mul (R : ℝ)
    rw [mul_zero] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 2] with q hq2
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
      exact div_nonneg (mul_nonneg hR_pos.le (Real.log_nonneg hq1)) (by positivity)
    · filter_upwards [Filter.eventually_ge_atTop 2] with q hq2
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
      have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
      have hdiv := div_le_div_of_nonneg_left (mul_nonneg hR_pos.le (Real.log_nonneg hq1))
        hq_pos (by linarith : (q : ℝ) ≤ (q : ℝ) + 1)
      refine hdiv.trans_eq ?_
      rw [Real.rpow_one]; ring
  have hdP := (tendsto_dPlus hk hR).const_mul (((R : ℝ) ^ R / (R.factorial : ℝ)) ^ 2)
  rw [mul_zero] at hdP
  have hcorr := tendsto_repaired_correction_sum hk hR
  have hbound_lim := (hlog_div.add hdP).add hcorr
  rw [zero_add, zero_add] at hbound_lim
  have hlt_log2 := hbound_lim.eventually (gt_mem_nhds (Real.log_pos (by norm_num : (1 : ℝ) < 2)))
  filter_upwards [Filter.eventually_ge_atTop 2, hlt_log2] with q hq2 hlt
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
  have harg_nonneg : 0 ≤ k * (q : ℝ) * Real.log q :=
    mul_nonneg (mul_nonneg hk.le (by positivity)) (Real.log_nonneg hq1)
  obtain ⟨hlo, _⟩ := stepCount_lower_upper hk (R := R) hq2
  have hpow_step : k * (q : ℝ) * Real.log q ≤ ((stepCount k R q - 1 : ℕ) : ℝ) ^ R := by
    have h1 := pow_le_pow_left₀ (Real.rpow_nonneg harg_nonneg _) hlo R
    rw [← Real.rpow_natCast ((k * (q : ℝ) * Real.log q) ^ (1 / (R : ℝ))),
      ← Real.rpow_mul harg_nonneg, one_div_mul_cancel hR_pos.ne', Real.rpow_one] at h1
    exact h1
  have hfaul := pow_le_mul_sum_Ico (R := R) (by omega) (stepCount k R q - 1)
  have hw1 : 1 ≤ stepCount k R q := by rw [stepCount_def]; omega
  rw [show stepCount k R q - 1 + 1 = stepCount k R q by omega] at hfaul
  have hdM :
      ((R : ℝ) ^ R / (R.factorial : ℝ)) * dMinus q R (stepCount k R q) ≥
        (R : ℝ) * (q : ℝ) * Real.log q / ((q : ℝ) + 1) := by
    have hsum_ge : k * (q : ℝ) * Real.log q / ((R : ℝ) * ((q : ℝ) + 1)) ≤
        dMinus q R (stepCount k R q) := by
      rw [dMinus_eq_sum_Ico hR hw1]
      have h1 : k * (q : ℝ) * Real.log q ≤
          (R : ℝ) * ∑ u ∈ Finset.Ico 1 (stepCount k R q), (u : ℝ) ^ (R - 1) :=
        hpow_step.trans hfaul
      have h2 := div_le_div_of_nonneg_right h1 (by positivity : 0 ≤ (R : ℝ) * ((q : ℝ) + 1))
      refine h2.trans_eq ?_
      field_simp [hR_pos.ne', (show (q : ℝ) + 1 ≠ 0 by positivity)]
    have hcoef_ge : (R : ℝ) * (R : ℝ) ≤ (R : ℝ) ^ R / (R.factorial : ℝ) * k := by
      have hpow_R : (R : ℝ) ^ R = (R : ℝ) ^ (R - 2) * (R : ℝ) ^ 2 := by
        rw [← pow_add, show R - 2 + 2 = R by omega]
      have h1 : (R : ℝ) ^ 2 ≤ (R : ℝ) ^ R / (R.factorial : ℝ) * k := by
        have hmul := mul_le_mul_of_nonneg_left hk_ge
          (div_nonneg (pow_nonneg hR_pos.le R) hfac_pos.le)
        have hsimpl : (R : ℝ) ^ R / (R.factorial : ℝ) *
            ((R.factorial : ℝ) / (R : ℝ) ^ (R - 2)) = (R : ℝ) ^ 2 := by
          rw [hpow_R]
          field_simp [hfac_pos.ne', hR_pos.ne']
        linarith
      linarith [show (R : ℝ) * (R : ℝ) = (R : ℝ) ^ 2 by ring]
    have hmul_c : ((R : ℝ) ^ R / (R.factorial : ℝ)) * (k * (q : ℝ) * Real.log q /
          ((R : ℝ) * ((q : ℝ) + 1))) ≥
        (R : ℝ) * (q : ℝ) * Real.log q / ((q : ℝ) + 1) := by
      calc
        (R : ℝ) * (q : ℝ) * Real.log q / ((q : ℝ) + 1)
            = (R : ℝ) * (R : ℝ) * ((q : ℝ) * Real.log q / ((R : ℝ) * ((q : ℝ) + 1))) := by
          field_simp [hR_pos.ne', (show (q : ℝ) + 1 ≠ 0 by positivity)]
        _ ≤ ((R : ℝ) ^ R / (R.factorial : ℝ) * k) *
              ((q : ℝ) * Real.log q / ((R : ℝ) * ((q : ℝ) + 1))) := by
          have harg_div_nonneg : 0 ≤ (q : ℝ) * Real.log q / ((R : ℝ) * ((q : ℝ) + 1)) :=
            div_nonneg (mul_nonneg (by positivity) (Real.log_nonneg hq1)) (by positivity)
          exact mul_le_mul_of_nonneg_right hcoef_ge harg_div_nonneg
        _ = ((R : ℝ) ^ R / (R.factorial : ℝ)) *
              (k * (q : ℝ) * Real.log q / ((R : ℝ) * ((q : ℝ) + 1))) := by ring
    exact hmul_c.trans (mul_le_mul_of_nonneg_left hsum_ge (by positivity))
  have hlog_sub : -(R : ℝ) * (q : ℝ) * Real.log q / ((q : ℝ) + 1) + (R : ℝ) * Real.log q =
      (R : ℝ) * Real.log q / ((q : ℝ) + 1) := by
    field_simp [(show (q : ℝ) + 1 ≠ 0 by positivity)]
    ring
  have hneg_dm : -(((R : ℝ) ^ R / (R.factorial : ℝ)) * dMinus q R (stepCount k R q)) ≤
      -((R : ℝ) * (q : ℝ) * Real.log q / ((q : ℝ) + 1)) := neg_le_neg hdM
  have hsum_step :
      -((R : ℝ) ^ R / (R.factorial : ℝ)) * dMinus q R (stepCount k R q) + (R : ℝ) * Real.log q ≤
        (R : ℝ) * Real.log q / ((q : ℝ) + 1) := by
    have h1 : -(((R : ℝ) ^ R / (R.factorial : ℝ)) * dMinus q R (stepCount k R q)) =
        -((R : ℝ) ^ R / (R.factorial : ℝ)) * dMinus q R (stepCount k R q) := by ring
    have h2 : -((R : ℝ) * (q : ℝ) * Real.log q / ((q : ℝ) + 1)) =
        -(R : ℝ) * (q : ℝ) * Real.log q / ((q : ℝ) + 1) := by ring
    linarith
  have hexp_le :
      ((R : ℝ) ^ R / (R.factorial : ℝ)) *
          (-dMinus q R (stepCount k R q) +
            ((R : ℝ) ^ R / (R.factorial : ℝ)) * dPlus q R (stepCount k R q)) +
        ∑ m ∈ Finset.Icc 1 (stepCount k R q),
          ((bCount R m 1 : ℝ) * (theta (R - 3) q : ℝ)) / ((q : ℝ) ^ (R - 2) * ((q : ℝ) + 1)) +
        (R : ℝ) * Real.log q < Real.log 2 := by
    have hrw :
        ((R : ℝ) ^ R / (R.factorial : ℝ)) *
            (-dMinus q R (stepCount k R q) +
              ((R : ℝ) ^ R / (R.factorial : ℝ)) * dPlus q R (stepCount k R q)) =
          -((R : ℝ) ^ R / (R.factorial : ℝ)) * dMinus q R (stepCount k R q) +
            ((R : ℝ) ^ R / (R.factorial : ℝ)) ^ 2 * dPlus q R (stepCount k R q) := by ring
    linarith
  rwa [← Real.exp_lt_exp, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hexp_le

/-- Large-`q` product threshold:
for fixed `3 ≤ R` and `k ≥ R! / R^(R - 2)` (including `optStepCount R q`), for all sufficiently
large `q`, `stepCount k R q` satisfies the `(R - 1)`-subset bound and
`q ^ R * fProd q R (stepCount k R q) < 2 ≤ R`. -/
theorem eventually_fProd_threshold {k : ℝ} (hk : 0 < k) {R : ℕ} (hR : 3 ≤ R)
    (hk_ge : (R.factorial : ℝ) / (R : ℝ) ^ (R - 2) ≤ k) :
    ∀ᶠ q : ℕ in Filter.atTop,
      bCount R (stepCount k R q) 1 ≤ q + 1 ∧
        (q : ℝ) ^ R * fProd q R (stepCount k R q) < 2 ∧
        (q : ℝ) ^ R * fProd q R (stepCount k R q) ≤ (R : ℝ) := by
  have hfeas := eventually_stepCount_feasible hk hR
  have hexp := eventually_exp_error_lt_two hk hR hk_ge
  filter_upwards [Filter.eventually_ge_atTop 2, hfeas, hexp] with q hq2 ⟨_, hb1, _⟩ hexp_lt
  have hw1 : 1 ≤ stepCount k R q := by rw [stepCount_def]; omega
  have hcor := fProd_lt_exp hR hq2 hw1 hb1
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hqR_eq : (q : ℝ) ^ R = Real.exp ((R : ℝ) * Real.log q) := by
    rw [← Real.log_pow, Real.exp_log (pow_pos hq_pos R)]
  have hsum_nonneg :
      0 ≤ ∑ m ∈ Finset.Icc 1 (stepCount k R q),
        ((bCount R m 1 : ℝ) * (theta (R - 3) q : ℝ)) / ((q : ℝ) ^ (R - 2) * ((q : ℝ) + 1)) :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  have hmul_lt : (q : ℝ) ^ R * fProd q R (stepCount k R q) < 2 := by
    have hprod_lt : (q : ℝ) ^ R * fProd q R (stepCount k R q) <
        Real.exp ((R : ℝ) * Real.log q) *
          Real.exp (((R : ℝ) ^ R / (R.factorial : ℝ)) *
            (-dMinus q R (stepCount k R q) +
              ((R : ℝ) ^ R / (R.factorial : ℝ)) * dPlus q R (stepCount k R q))) := by
      rw [← hqR_eq]
      exact mul_lt_mul_of_pos_left hcor (pow_pos hq_pos R)
    rw [← Real.exp_add] at hprod_lt
    have hexp_mono :
        Real.exp ((R : ℝ) * Real.log q +
          ((R : ℝ) ^ R / (R.factorial : ℝ)) *
            (-dMinus q R (stepCount k R q) +
              ((R : ℝ) ^ R / (R.factorial : ℝ)) * dPlus q R (stepCount k R q))) ≤
        Real.exp (((R : ℝ) ^ R / (R.factorial : ℝ)) *
            (-dMinus q R (stepCount k R q) +
              ((R : ℝ) ^ R / (R.factorial : ℝ)) * dPlus q R (stepCount k R q)) +
          ∑ m ∈ Finset.Icc 1 (stepCount k R q),
            ((bCount R m 1 : ℝ) * (theta (R - 3) q : ℝ)) / ((q : ℝ) ^ (R - 2) * ((q : ℝ) + 1)) +
          (R : ℝ) * Real.log q) := by
      rw [Real.exp_le_exp]
      linarith
    exact hprod_lt.trans_le (hexp_mono.trans hexp_lt.le)
  have hR2 : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast (by omega : 2 ≤ R)
  exact ⟨hb1, hmul_lt, hmul_lt.le.trans hR2⟩

/-- Large-`q` product threshold specialized to `optStepCount`:
for fixed `3 ≤ R` and all sufficiently large `q`,
`q ^ R * fProd q R (optStepCount R q) < 2 ≤ R`. -/
theorem eventually_optStepCount_fProd_threshold {R : ℕ} (hR : 3 ≤ R) :
    ∀ᶠ q : ℕ in Filter.atTop,
      bCount R (optStepCount R q) 1 ≤ q + 1 ∧
        (q : ℝ) ^ R * fProd q R (optStepCount R q) < 2 ∧
        (q : ℝ) ^ R * fProd q R (optStepCount R q) ≤ (R : ℝ) := by
  have hk_pos : (0 : ℝ) < (R.factorial : ℝ) / (R : ℝ) ^ (R - 2) := by positivity
  have hev := eventually_fProd_threshold hk_pos hR le_rfl
  filter_upwards [Filter.eventually_ge_atTop 2, hev] with q hq2 h
  rwa [← optStepCount_eq_stepCount (by omega) hq2] at h

/-- Large-`q` uncovered-point threshold for actual greedy `ConstructionBTrace` runs:
for fixed `3 ≤ R` and `k ≥ R! / R^(R - 2)`, there exists `Q₀` such that for every finite field `F`
with `Q₀ ≤ Fintype.card F`, there exists a greedy `ConstructionBTrace` of length
`w = stepCount k R q` leaving at most `1` (hence `≤ R`) uncovered point. -/
theorem eventually_greedy_trace_uncovered_le_one {k : ℝ} (hk : 0 < k) {R : ℕ} (hR : 3 ≤ R)
    (hk_ge : (R.factorial : ℝ) / (R : ℝ) ^ (R - 2) ≤ k) :
    ∃ Q₀ : ℕ, ∀ (F : Type*) [Field F] [Fintype F], Q₀ ≤ Fintype.card F →
      ∃ T : ConstructionBTrace F R (stepCount k R (Fintype.card F)),
        T.K 0 = stdStartingSet F R ∧
        (uncoveredSet (T.K (Fin.last (stepCount k R (Fintype.card F))) :
          Set (PG F R))).ncard ≤ 1 ∧
        (uncoveredSet (T.K (Fin.last (stepCount k R (Fintype.card F))) :
          Set (PG F R))).ncard ≤ R := by
  classical
  have hfeas := eventually_stepCount_feasible hk hR
  have hexp := eventually_exp_error_lt_two hk hR hk_ge
  obtain ⟨Q₀, hQ₀⟩ := Filter.eventually_atTop.mp
    ((Filter.eventually_ge_atTop 2).and (hfeas.and hexp))
  refine ⟨Q₀, fun F _ _ hcard ↦ ?_⟩
  set q : ℕ := Fintype.card F
  obtain ⟨hq2, ⟨hskew, hb1, hsuff⟩, hexp_lt⟩ := hQ₀ q hcard
  have hsuff' : (bCount R (stepCount k R q) R : ℝ) + (Fintype.card F : ℝ) <
      ((Fintype.card F : ℝ) ^ R - 1) / ((Fintype.card F : ℝ) ^ (R - 2) - 1) := by
    simpa [q] using hsuff
  obtain ⟨T, hT0, hTavg⟩ := exists_constructionBTrace (F := F) hR
    (card_stdStartingSet F R) (inGeneralPosition_stdStartingSet F R) hskew hsuff'
  let w : ℕ := stepCount k R q
  let g : Fin w → ℝ := fun m ↦
    gBound q R (m.1 + 1) - (bCount R (m.1 + 1) 1 : ℝ) * (theta (R - 3) q : ℝ)
  have hg_le_den : ∀ m : Fin w, g m ≤ (q : ℝ) ^ (R - 2) * ((q : ℝ) + 1) := by
    intro m
    have hbm : bCount R (m.1 + 1) 1 ≤ q + 1 :=
      (bCount_mono (by rw [Nat.add_sub_cancel, Nat.add_sub_cancel]
                       exact Nat.mul_le_mul_right R m.isLt)).trans hb1
    have hgb := (gBound_nonneg_and_le hR hq2 hbm).2
    have hsub : 0 ≤ (bCount R (m.1 + 1) 1 : ℝ) * (theta (R - 3) q : ℝ) := by positivity
    dsimp [g]
    linarith
  have hg_le : ∀ m : Fin w, ∀ B ∈ uncoveredSet (T.K m.castSucc : Set (PG F R)) \
      (T.hyp m : Set (PG F R)),
      g m ≤ ((affineGammaUnion (T.hyp m) (T.K m.castSucc) B).ncard : ℝ) := by
    intro m B ⟨hB_unc, hBH⟩
    have hK_card : (T.K m.castSucc).card = (m.1 + 1) * R := by
      rw [T.card_K (by omega) m.castSucc, Fin.val_castSucc]
    have hgp := T.inGeneralPosition_K (by omega) m.castSucc
    have hlem31 := wideGammaUnion_ncard_ge hR (w := m.1 + 1) (by omega)
      (T.hyp_isHyperplane m) (T.hyp_disjoint m) hK_card hgp hB_unc hBH
    have hrep := wideGammaUnion_ncard_sub_le_affineGammaUnion_ncard hR (w := m.1 + 1) (by omega) B
      (T.hyp_isHyperplane m) (T.hyp_disjoint m) hK_card hgp
    dsimp [g]
    rw [gBound_def]
    linarith
  have htrace := ncard_uncoveredSet_trace_le hR T hTavg hg_le_den hg_le
  have hfac_le : ∀ m : Fin w,
      1 - g m / ((q : ℝ) ^ (R - 2) * ((q : ℝ) + 1)) ≤
        Real.exp (((R : ℝ) ^ R / (R.factorial : ℝ)) *
          (-(((m.1 : ℕ) : ℝ) ^ (R - 1)) / ((q : ℝ) + 1) +
            (((m.1 + 1 : ℕ) : ℝ) ^ (2 * R - 2) * (R : ℝ) ^ R) /
              (2 * (q : ℝ) ^ 2 * (R.factorial : ℝ))) +
          ((bCount R (m.1 + 1) 1 : ℝ) * (theta (R - 3) q : ℝ)) /
            ((q : ℝ) ^ (R - 2) * ((q : ℝ) + 1))) := by
    intro m
    simpa [g] using one_sub_div_le_exp_repaired hR hq2 (w := m.1 + 1) (by omega) (G := g m) le_rfl
  have hfac_nonneg : ∀ m : Fin w,
      0 ≤ 1 - g m / ((q : ℝ) ^ (R - 2) * ((q : ℝ) + 1)) := by
    intro m
    have hden_pos : (0 : ℝ) < (q : ℝ) ^ (R - 2) * ((q : ℝ) + 1) := by
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
      positivity
    rw [sub_nonneg, div_le_one hden_pos]
    exact hg_le_den m
  have hprod_le :
      (∏ m : Fin w, (1 - g m / ((q : ℝ) ^ (R - 2) * ((q : ℝ) + 1)))) ≤
        Real.exp (∑ m : Fin w, (((R : ℝ) ^ R / (R.factorial : ℝ)) *
          (-(((m.1 : ℕ) : ℝ) ^ (R - 1)) / ((q : ℝ) + 1) +
            (((m.1 + 1 : ℕ) : ℝ) ^ (2 * R - 2) * (R : ℝ) ^ R) /
              (2 * (q : ℝ) ^ 2 * (R.factorial : ℝ))) +
          ((bCount R (m.1 + 1) 1 : ℝ) * (theta (R - 3) q : ℝ)) /
            ((q : ℝ) ^ (R - 2) * ((q : ℝ) + 1)))) := by
    rw [Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun m _ ↦ hfac_nonneg m) (fun m _ ↦ hfac_le m)
  have hsum_fin_eq_Icc :
      (∑ m : Fin w,
        (((R : ℝ) ^ R / (R.factorial : ℝ)) *
          (-(((m.1 : ℕ) : ℝ) ^ (R - 1)) / ((q : ℝ) + 1) +
            (((m.1 + 1 : ℕ) : ℝ) ^ (2 * R - 2) * (R : ℝ) ^ R) /
              (2 * (q : ℝ) ^ 2 * (R.factorial : ℝ))) +
          ((bCount R (m.1 + 1) 1 : ℝ) * (theta (R - 3) q : ℝ)) /
            ((q : ℝ) ^ (R - 2) * ((q : ℝ) + 1)))) =
      ((R : ℝ) ^ R / (R.factorial : ℝ)) *
          (-dMinus q R w + ((R : ℝ) ^ R / (R.factorial : ℝ)) * dPlus q R w) +
        ∑ m ∈ Finset.Icc 1 w,
          ((bCount R m 1 : ℝ) * (theta (R - 3) q : ℝ)) /
            ((q : ℝ) ^ (R - 2) * ((q : ℝ) + 1)) := by
    have hre : ∀ f : ℕ → ℝ,
        (∑ m : Fin w, f (m.1 + 1)) = ∑ m ∈ Finset.Icc 1 w, f m := by
      intro f
      rw [Fin.sum_univ_eq_sum_range (f := fun m ↦ f (m + 1))]
      refine Finset.sum_bij (fun m _ ↦ m + 1) ?_ ?_ ?_ ?_
      · intro m hm; rw [Finset.mem_range] at hm; rw [Finset.mem_Icc]; omega
      · intro m₁ m₂ _ _ h; omega
      · intro m hm; rw [Finset.mem_Icc] at hm
        exact ⟨m - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro m _; rfl
    rw [Finset.sum_add_distrib, hre (fun m ↦
      ((bCount R m 1 : ℝ) * (theta (R - 3) q : ℝ)) / ((q : ℝ) ^ (R - 2) * ((q : ℝ) + 1)))]
    congr 1
    have hw1 : 1 ≤ w := by rw [show w = stepCount k R q by rfl, stepCount_def]; omega
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hRfac_ne : (R.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero R)
    have hq1_ne : (q : ℝ) + 1 ≠ 0 := by positivity
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_div]
    have hsum1 :
        (∑ m : Fin w, -((m.1 : ℝ) ^ (R - 1))) = -(∑ u ∈ Finset.Ico 1 w, (u : ℝ) ^ (R - 1)) := by
      rw [Finset.sum_neg_distrib]
      congr 1
      rw [Fin.sum_univ_eq_sum_range (f := fun m ↦ (m : ℝ) ^ (R - 1))]
      rcases eq_or_lt_of_le hw1 with hw_eq | hw2
      · have hw_one : w = 1 := hw_eq.symm
        rw [hw_one]; simp [zero_pow (by omega : R - 1 ≠ 0)]
      · have hIco : Finset.Ico 1 w = Finset.Icc 1 (w - 1) := by
          ext u; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
        rw [hIco]
        have hr0 : Finset.range w = insert 0 (Finset.Icc 1 (w - 1)) := by
          ext u; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
        rw [hr0, Finset.sum_insert (by simp), Nat.cast_zero, zero_pow (by omega : R - 1 ≠ 0),
          zero_add]
    have hsum2 :
        (∑ m : Fin w, (((m.1 + 1 : ℕ) : ℝ) ^ (2 * R - 2) * (R : ℝ) ^ R) /
            (2 * (q : ℝ) ^ 2 * (R.factorial : ℝ))) =
          ((R : ℝ) ^ R / (R.factorial : ℝ)) *
            ((∑ m ∈ Finset.Icc 1 w, (m : ℝ) ^ (2 * R - 2)) / (2 * (q : ℝ) ^ 2)) := by
      rw [hre (fun m ↦ ((m : ℝ) ^ (2 * R - 2) * (R : ℝ) ^ R) /
        (2 * (q : ℝ) ^ 2 * (R.factorial : ℝ))), ← Finset.sum_div, ← Finset.sum_mul]
      ring
    rw [hsum1, hsum2, dMinus_eq_sum_Ico hR hw1, dPlus_eq_sum_Icc hR]
    field_simp [hRfac_ne, hq1_ne, hq_pos.ne']
  rw [hsum_fin_eq_Icc] at hprod_le
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hqR_eq : (q : ℝ) ^ R = Real.exp ((R : ℝ) * Real.log q) := by
    rw [← Real.log_pow, Real.exp_log (pow_pos hq_pos R)]
  have hunc_lt_two :
      ((uncoveredSet (T.K (Fin.last w) : Set (PG F R))).ncard : ℝ) < 2 := by
    calc
      ((uncoveredSet (T.K (Fin.last w) : Set (PG F R))).ncard : ℝ)
          ≤ (q : ℝ) ^ R * ∏ m : Fin w, (1 - g m / ((q : ℝ) ^ (R - 2) * ((q : ℝ) + 1))) :=
        htrace
      _ ≤ (q : ℝ) ^ R *
            Real.exp (((R : ℝ) ^ R / (R.factorial : ℝ)) *
              (-dMinus q R w + ((R : ℝ) ^ R / (R.factorial : ℝ)) * dPlus q R w) +
              ∑ m ∈ Finset.Icc 1 w,
                ((bCount R m 1 : ℝ) * (theta (R - 3) q : ℝ)) /
                  ((q : ℝ) ^ (R - 2) * ((q : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left hprod_le (by positivity)
      _ = Real.exp (((R : ℝ) ^ R / (R.factorial : ℝ)) *
            (-dMinus q R w + ((R : ℝ) ^ R / (R.factorial : ℝ)) * dPlus q R w) +
            ∑ m ∈ Finset.Icc 1 w,
              ((bCount R m 1 : ℝ) * (theta (R - 3) q : ℝ)) /
                ((q : ℝ) ^ (R - 2) * ((q : ℝ) + 1)) +
            (R : ℝ) * Real.log q) := by
        rw [hqR_eq, ← Real.exp_add]; congr 1; ring
      _ < 2 := hexp_lt
  have hunc_le_one :
      (uncoveredSet (T.K (Fin.last w) : Set (PG F R))).ncard ≤ 1 := by
    have hnat : (uncoveredSet (T.K (Fin.last w) : Set (PG F R))).ncard < 2 := by
      exact_mod_cast hunc_lt_two
    omega
  exact ⟨T, hT0, hunc_le_one, hunc_le_one.trans (by omega)⟩

/-- **Non-vacuity checks at `R = 3`**: exact evaluation of `gBound q 3 1`, `dMinus q 3 2`, and
`dPlus q 3 1`. -/
theorem nonvacuity_R3_values (q : ℕ) :
    gBound q 3 1 = 3 * ((q : ℝ) - 1) ∧
      dMinus q 3 2 = 1 / ((q : ℝ) + 1) ∧
      dPlus q 3 1 = 1 / (2 * (q : ℝ) ^ 2) := by
  have hb31 : bCount 3 1 1 = 3 := by rw [bCount_def]; decide
  refine ⟨?_, ?_, ?_⟩
  · rw [gBound_def, hb31]
    norm_num
    ring
  · rw [dMinus_eq_sum_Ico (by omega) (by omega)]
    simp
  · rw [dPlus_eq_sum_Icc (by omega)]
    simp

end Papers.arxiv_2310_02715
