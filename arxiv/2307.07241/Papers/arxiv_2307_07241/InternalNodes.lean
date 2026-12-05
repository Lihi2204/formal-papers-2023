module

/- Source paper attribution (adapted work): Adapted from "A universal right tail upper bound for
supercritical Galton-Watson processes with bounded offspring" by John Fernley and Emmanuel Jacob,
arXiv:2307.07241 (v2), https://arxiv.org/abs/2307.07241, Copyright © 2023 John Fernley and
Emmanuel Jacob, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legal code:
https://creativecommons.org/licenses/by/4.0/legalcode). Provided "as is" without warranties (see
Section 5 of CC BY 4.0). Modifications: adapted into an AI-generated Lean 4 formalization; no
endorsement by the original authors is implied. -/

public import «Papers».arxiv_2307_07241.ExploreTree

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Independence.Integration

/-!
# Exponential Tail Bound for Internal Nodes of the Exploration Tree

This module formalizes Lemma 2.1 of Fernley–Jacob (`arXiv:2307.07241v2`),
proving that with `a = 8 * m / (m - 1)`, for every positive integer `r`, the probability that the
exploration tree `T` contains at least `r` internal nodes is at most `exp (-(log 3 - 1) * r)`.

Rather than passing through the proof's Poisson parameter simplification `(3/8) * (16/15) = 1/3`
(whose arithmetic product is `2/5`, documented in `README.md#formalization-notes`, lines 404–413
of `main.tex`), we prove the depth-`D` MGF induction directly in `ℝ≥0∞`:
- `∫⁻ ω, q ^ (N_k^{(D)} ω) ∂gwTreeMeasure μ ≤ ENNReal.ofReal (1 + pBound d m k)` and
- `∫⁻ ω in E_trig k, q ^ (N_k^{(D + 1)} ω) ∂gwTreeMeasure μ ≤ 2 * (gwTreeMeasure μ) (E_trig k)`,
where `q = ENNReal.ofReal (exp (log 3 - 1)) = ENNReal.ofReal (3 / exp 1)`, using the sharp
child-weight sum `∑_{c ∈ tr.children} pBound d m c.2 ≤ 17 / 64` and
`(3 / exp 1) * exp (17 / 64) < 2`.

## Main declarations

- `Papers.arxiv_2307_07241.internalNodeTailParam`,
  `Papers.arxiv_2307_07241.internalNodeTriggerBound`:
  the threshold factor `a = 8 * m / (m - 1)` and Doob maximal probability upper bound `p_k`.
- `Papers.arxiv_2307_07241.two_le_of_Ioi_eq_zero_of_one_lt_offspringMean`:
  automatic lower bound `2 ≤ d` from `1 < offspringMean μ` and `μ (Ioi d) = 0`.
- `Papers.arxiv_2307_07241.gwTreeMeasure_real_exists_le_numInternal_le`,
  `Papers.arxiv_2307_07241.gwTreeMeasure_real_numInternal_ge_le` (Lemma 2.1).

## Source correspondence

- `main.tex` (`arXiv:2307.07241v2`), Section 2:
  - Lemma 2.1: `Papers.arxiv_2307_07241.gwTreeMeasure_real_numInternal_ge_le`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2307_07241

open ProbabilityTheory

/-! ### 1. Threshold constants, Doob maximal trigger bounds, and numeric estimates -/

section ConstantsAndTriggerBounds

/-- Threshold factor `a(m) = 8 * m / (m - 1)` of Lemma 2.1. -/
def internalNodeTailParam (m : ℝ) : ℝ :=
  8 * m / (m - 1)

theorem internalNodeTailParam_def (m : ℝ) :
    internalNodeTailParam m = 8 * m / (m - 1) := by rfl

/-- Doob maximal upper bound on the triggering probability of a node of type `k`:
`pBound d m k = (1 + d / (m - 1)) / (a(m) * d * m ^ k)^2`. -/
def internalNodeTriggerBound (d : ℕ) (m : ℝ) (k : ℕ) : ℝ :=
  (1 + (d : ℝ) / (m - 1)) / (internalNodeTailParam m * (d : ℝ) * m ^ k) ^ 2

theorem internalNodeTriggerBound_def (d : ℕ) (m : ℝ) (k : ℕ) :
    internalNodeTriggerBound d m k =
      (1 + (d : ℝ) / (m - 1)) / (internalNodeTailParam m * (d : ℝ) * m ^ k) ^ 2 := by rfl

lemma internalNodeTailParam_gt_eight {m : ℝ} (hm : 1 < m) : 8 < internalNodeTailParam m := by
  rw [internalNodeTailParam_def, lt_div_iff₀ (sub_pos.mpr hm)]
  linarith

lemma internalNodeTailParam_ge_one {m : ℝ} (hm : 1 < m) : 1 ≤ internalNodeTailParam m := by
  linarith [internalNodeTailParam_gt_eight hm]

/-- Any bounded offspring probability measure on `{0, ..., d}` with mean `m > 1` satisfies
`2 ≤ d`. -/
theorem two_le_of_Ioi_eq_zero_of_one_lt_offspringMean (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {d : ℕ} (hμd : μ (Ioi d) = 0) (hm : 1 < offspringMean μ) : 2 ≤ d := by
  by_contra hlt
  push Not at hlt
  have hle1 : d ≤ 1 := by omega
  have hae : ∀ᵐ k : ℕ ∂μ, (k : ℝ) ≤ 1 := by
    have hae_d : ∀ᵐ k : ℕ ∂μ, k ≤ d := by
      rw [ae_iff]
      rwa [show {k : ℕ | ¬ k ≤ d} = Ioi d from by ext k; simp [mem_Ioi]]
    filter_upwards [hae_d] with k hk
    exact_mod_cast hk.trans hle1
  have hmean_le : offspringMean μ ≤ 1 := by
    rw [offspringMean_def]
    calc ∫ k : ℕ, (k : ℝ) ∂μ ≤ ∫ _ : ℕ, (1 : ℝ) ∂μ :=
          integral_mono_ae ((integrable_const (d : ℝ)).mono' (by fun_prop) (by
            have hae_d : ∀ᵐ k : ℕ ∂μ, k ≤ d := by
              rw [ae_iff]; rwa [show {k : ℕ | ¬ k ≤ d} = Ioi d from by ext k; simp [mem_Ioi]]
            filter_upwards [hae_d] with k hk
            rw [Real.norm_of_nonneg (Nat.cast_nonneg k)]
            exact Nat.cast_le.mpr hk)) (integrable_const 1) hae
      _ = 1 := by simp
  linarith

private lemma internalNodeTriggerBound_nonneg {d : ℕ} {m : ℝ} (hm : 1 < m) (k : ℕ) :
    0 ≤ internalNodeTriggerBound d m k := by
  rw [internalNodeTriggerBound_def]
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  positivity

private lemma gwTreeMeasure_real_gwTriggers_le (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {d : ℕ} (hμd : μ (Ioi d) = 0) (hm : 1 < offspringMean μ) (k : ℕ) :
    (gwTreeMeasure μ).real {ω | gwTriggers (internalNodeTailParam (offspringMean μ)) d
        (offspringMean μ) k ω} ≤
      internalNodeTriggerBound d (offspringMean μ) k := by
  set m := offspringMean μ
  set a := internalNodeTailParam m
  have hd2 : 2 ≤ d := two_le_of_Ioi_eq_zero_of_one_lt_offspringMean μ hμd hm
  have ha8 : 8 < a := internalNodeTailParam_gt_eight hm
  have hx_pos : 0 < a * (d : ℝ) * m ^ k := by positivity
  have hsub : {ω : List ℕ → ℕ | gwTriggers a d m k ω} ⊆
      {ω : List ℕ → ℕ | ∃ l : ℕ, a * (d : ℝ) * m ^ k ≤ gwMartingale μ l ω} := by
    rintro ω ⟨g, hg⟩
    refine ⟨g + 1, ?_⟩
    rw [gwTriggersAt_def] at hg
    rw [gwMartingale_def]
    have hpow_pos : 0 < m ^ (g + 1) := pow_pos (by linarith) (g + 1)
    rw [le_div_iff₀ hpow_pos]
    have hexp : a * (d : ℝ) * m ^ k * m ^ (g + 1) = a * (d : ℝ) * m ^ (k + g + 1) := by
      rw [mul_assoc (a * (d : ℝ)), ← pow_add, add_assoc]
    linarith
  have hdoob := gwTreeMeasure_real_exists_le_gwMartingale_le_of_Ioi_eq_zero μ hμd hm hx_pos
  have hmono : (gwTreeMeasure μ).real {ω | gwTriggers a d m k ω} ≤
      (gwTreeMeasure μ).real {ω | ∃ l : ℕ, a * (d : ℝ) * m ^ k ≤ gwMartingale μ l ω} :=
    measureReal_mono hsub (measure_ne_top _ _)
  exact hmono.trans hdoob

private lemma adm_mul_internalNodeTriggerBound_le {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm : 1 < m)
    (k : ℕ) :
    internalNodeTailParam m * (d : ℝ) * m ^ k * internalNodeTriggerBound d m k ≤ 1 / 8 := by
  set a := internalNodeTailParam m
  have ha_pos : 0 < a := by linarith [internalNodeTailParam_gt_eight hm]
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hd_ge : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  have hm_pos : 0 < m := by linarith
  have hm1_pos : 0 < m - 1 := sub_pos.mpr hm
  have hmk_ge : 1 ≤ m ^ k := one_le_pow₀ hm.le
  have hmk_pos : 0 < m ^ k := pow_pos hm_pos k
  rw [internalNodeTriggerBound_def]
  have halg : a * (d : ℝ) * m ^ k * ((1 + (d : ℝ) / (m - 1)) / (a * (d : ℝ) * m ^ k) ^ 2) =
      ((1 / (d : ℝ) + 1 / (m - 1)) / (a * m ^ k)) := by
    field_simp [ha_pos.ne', hd_pos.ne', hmk_pos.ne', hm1_pos.ne']
  rw [halg]
  have hnum : 1 / (d : ℝ) + 1 / (m - 1) ≤ m / (m - 1) := by
    have h1d : 1 / (d : ℝ) ≤ 1 := div_le_one_of_le₀ hd_ge hd_pos.le
    calc 1 / (d : ℝ) + 1 / (m - 1) ≤ 1 + 1 / (m - 1) := by gcongr
      _ = m / (m - 1) := by field_simp [hm1_pos.ne']; ring
  have hden : a ≤ a * m ^ k := le_mul_of_one_le_right ha_pos.le hmk_ge
  calc (1 / (d : ℝ) + 1 / (m - 1)) / (a * m ^ k) ≤ (m / (m - 1)) / a :=
        div_le_div₀ (by positivity) hnum ha_pos hden
    _ = 1 / 8 := by
        dsimp [a]
        rw [internalNodeTailParam_def]
        field_simp [hm_pos.ne', hm1_pos.ne']

private lemma internalNodeTriggerBound_zero_le {d : ℕ} (hd : 2 ≤ d) {m : ℝ} (hm : 1 < m) :
    internalNodeTriggerBound d m 0 ≤ 1 / 128 := by
  have hd1 : 1 ≤ d := by omega
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have ha8 : 8 < internalNodeTailParam m := internalNodeTailParam_gt_eight hm
  have had_ge : (16 : ℝ) ≤ internalNodeTailParam m * (d : ℝ) := by nlinarith
  have had_pos : 0 < internalNodeTailParam m * (d : ℝ) := by linarith
  have hmul := adm_mul_internalNodeTriggerBound_le hd1 hm 0
  rw [pow_zero, mul_one] at hmul
  rw [← le_div_iff₀' had_pos] at hmul
  calc internalNodeTriggerBound d m 0 ≤ (1 / 8) / (internalNodeTailParam m * (d : ℝ)) := hmul
    _ ≤ (1 / 8) / 16 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) had_ge
    _ = 1 / 128 := by norm_num

private lemma sum_internalNodeTriggerBound_children_le {d : ℕ} (hd : 2 ≤ d) {m : ℝ} (hm : 1 < m)
    {k₀ : ℕ} {ω₀ : List ℕ → ℕ} {tr : GWTriggerTrace}
    (htr : gwBfsTrace (internalNodeTailParam m) d m k₀ ω₀ = some tr) (hbdd : tr.IsBounded d) :
    (tr.children.map fun c ↦ internalNodeTriggerBound d m c.2).sum ≤ 17 / 64 := by
  set a := internalNodeTailParam m
  have ha8 : 8 < a := internalNodeTailParam_gt_eight hm
  have ha0 : 0 ≤ a := by linarith
  have hm0 : 0 ≤ m := by linarith
  have hd1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
  have hsum := sum_children_weight_le_of_isBounded ha0 hm0 htr hbdd
    (internalNodeTriggerBound d m) (internalNodeTriggerBound_nonneg hm)
  have hrev_pow : 1 ≤ m ^ (k₀ + tr.gen + 1) := one_le_pow₀ hm.le
  have hd_le_adm : (d : ℝ) ≤ (1 / 8 : ℝ) * (a * (d : ℝ) * m ^ (k₀ + tr.gen + 1)) := by
    have h1 : (1 : ℝ) ≤ (1 / 8 : ℝ) * (a * m ^ (k₀ + tr.gen + 1)) := by
      have ha_mul : a ≤ a * m ^ (k₀ + tr.gen + 1) := le_mul_of_one_le_right ha0 hrev_pow
      linarith
    calc (d : ℝ) = 1 * (d : ℝ) := (one_mul _).symm
      _ ≤ ((1 / 8 : ℝ) * (a * m ^ (k₀ + tr.gen + 1))) * (d : ℝ) :=
          mul_le_mul_of_nonneg_right h1 hd_pos.le
      _ = (1 / 8 : ℝ) * (a * (d : ℝ) * m ^ (k₀ + tr.gen + 1)) := by ring
  have hpb_nn : 0 ≤ internalNodeTriggerBound d m (k₀ + tr.gen + 1) :=
    internalNodeTriggerBound_nonneg hm _
  have hterm1 : (a * (d : ℝ) * m ^ (k₀ + tr.gen + 1) + (d : ℝ)) *
      internalNodeTriggerBound d m (k₀ + tr.gen + 1) ≤ 9 / 64 := by
    calc (a * (d : ℝ) * m ^ (k₀ + tr.gen + 1) + (d : ℝ)) *
          internalNodeTriggerBound d m (k₀ + tr.gen + 1)
        ≤ (a * (d : ℝ) * m ^ (k₀ + tr.gen + 1) +
            (1 / 8 : ℝ) * (a * (d : ℝ) * m ^ (k₀ + tr.gen + 1))) *
            internalNodeTriggerBound d m (k₀ + tr.gen + 1) := by
          gcongr
      _ = (9 / 8 : ℝ) * (a * (d : ℝ) * m ^ (k₀ + tr.gen + 1) *
            internalNodeTriggerBound d m (k₀ + tr.gen + 1)) := by ring
      _ ≤ (9 / 8 : ℝ) * (1 / 8 : ℝ) := by
          gcongr
          exact adm_mul_internalNodeTriggerBound_le hd1 hm (k₀ + tr.gen + 1)
      _ = 9 / 64 := by norm_num
  have hterm2 : a * (d : ℝ) * m ^ (k₀ + tr.gen) *
      internalNodeTriggerBound d m (k₀ + tr.gen) ≤ 1 / 8 :=
    adm_mul_internalNodeTriggerBound_le hd1 hm (k₀ + tr.gen)
  linarith

private lemma one_lt_log_three : 1 < Real.log 3 :=
  (Real.lt_log_iff_exp_lt (by norm_num)).mpr Real.exp_one_lt_three

private lemma exp_log_three_sub_one_mul_exp_17_64_lt_two :
    Real.exp (Real.log 3 - 1) * Real.exp (17 / 64) < 2 := by
  have h1 : Real.exp (Real.log 3 - 1) = 3 / Real.exp 1 := by
    rw [Real.exp_sub, Real.exp_log (by norm_num)]
  have h2 : 3 / Real.exp 1 < 3 / (2.7182818283 : ℝ) :=
    div_lt_div_of_pos_left (by norm_num) (by norm_num) Real.exp_one_gt_d9
  have h3 : Real.exp (17 / 64) ≤ 64 / 47 := by
    have hexp : (47 / 64 : ℝ) ≤ (Real.exp (17 / 64))⁻¹ := by
      rw [← Real.exp_neg]
      linarith [Real.add_one_le_exp (-(17 / 64 : ℝ))]
    calc Real.exp (17 / 64) = ((Real.exp (17 / 64))⁻¹)⁻¹ := (inv_inv _).symm
      _ ≤ (47 / 64 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hexp
      _ = 64 / 47 := by norm_num
  calc Real.exp (Real.log 3 - 1) * Real.exp (17 / 64)
      = (3 / Real.exp 1) * Real.exp (17 / 64) := by rw [h1]
    _ ≤ (3 / (2.7182818283 : ℝ)) * (64 / 47) :=
        mul_le_mul h2.le h3 (Real.exp_pos _).le (by positivity)
    _ < 2 := by norm_num

end ConstantsAndTriggerBounds

/-! ### 2. Depth-`D` MGF induction and Lemma 2.1 -/

section InternalNodeBound

private lemma numInternal_gwExploreDepth_append (a : ℝ) (d : ℕ) (m : ℝ) :
    ∀ (D : ℕ) (w₁ w₂ : List ℕ) (k₀ : ℕ) (ω : List ℕ → ℕ),
      (gwExploreDepth a d m D (w₁ ++ w₂) k₀ ω).numInternal =
        (gwExploreDepth a d m D w₂ k₀ (ulamHarrisShift w₁ ω)).numInternal := by
  intro D
  induction D with
  | zero =>
    intro w₁ w₂ k₀ ω
    simp [gwExploreDepth_zero]
  | succ D ih =>
    intro w₁ w₂ k₀ ω
    rw [gwExploreDepth_succ, gwExploreDepth_succ, ulamHarrisShift_append]
    cases htr : gwBfsTrace a d m k₀ (ulamHarrisShift w₂ (ulamHarrisShift w₁ ω)) with
    | none => simp
    | some tr =>
      simp only [ExploreTree.numInternal_node, List.map_map, Nat.add_left_cancel_iff]
      congr 1
      refine List.map_congr_left fun c _ ↦ ?_
      simp only [Function.comp_apply, List.append_assoc]
      exact ih w₁ (w₂ ++ c.1) c.2 ω

private lemma measurableSet_eval_gt (d : ℕ) (u : List ℕ) :
    MeasurableSet {ω : List ℕ → ℕ | d < ω u} :=
  (measurable_pi_apply u) measurableSet_Ioi

private lemma gwTreeMeasure_real_explored_eq_zero_of_not_isBounded (μ : Measure ℕ)
    [IsProbabilityMeasure μ] {d : ℕ} (hμd : μ (Ioi d) = 0) {a m : ℝ}
    (ha : 0 ≤ a) (hm : 0 ≤ m) {k : ℕ} {tr : GWTriggerTrace}
    (hnb : ¬ tr.IsBounded d) :
    gwTreeMeasure μ {ω | gwBfsTrace a d m k ω = some tr} = 0 := by
  rw [GWTriggerTrace.isBounded_iff] at hnb
  push Not at hnb
  rcases hnb with ⟨p, hp, hgt⟩
  have hsub : {ω : List ℕ → ℕ | gwBfsTrace a d m k ω = some tr} ⊆ {ω | d < ω p.1} := by
    intro ω hω
    have heq := mem_explored_of_gwBfsTrace_eq_some ha hm hω p hp
    simpa [heq] using hgt
  refine measure_mono_null hsub ?_
  change (gwTreeMeasure μ) ((fun ω : List ℕ → ℕ ↦ ω p.1) ⁻¹' Ioi d) = 0
  rw [← Measure.map_apply (measurable_pi_apply p.1) measurableSet_Ioi, gwTreeMeasure_map_eval, hμd]

private lemma lintegral_mgf_internal_of_rate (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {d : ℕ} (hμd : μ (Ioi d) = 0) (hm : 1 < offspringMean μ)
    {qReal : ℝ} (hq1 : 1 ≤ qReal) (hq2 : qReal * Real.exp (17 / 64) ≤ 2) :
    ∀ (D k : ℕ),
      (∫⁻ ω in {ω | gwTriggers (internalNodeTailParam (offspringMean μ)) d (offspringMean μ) k ω},
        (ENNReal.ofReal qReal) ^
          (gwExploreDepth (internalNodeTailParam (offspringMean μ)) d (offspringMean μ) D
            [] k ω).numInternal ∂gwTreeMeasure μ ≤
        2 * gwTreeMeasure μ
          {ω | gwTriggers (internalNodeTailParam (offspringMean μ)) d (offspringMean μ) k ω}) ∧
      (∫⁻ ω, (ENNReal.ofReal qReal) ^
          (gwExploreDepth (internalNodeTailParam (offspringMean μ)) d (offspringMean μ) D
            [] k ω).numInternal ∂gwTreeMeasure μ ≤
        ENNReal.ofReal (1 + internalNodeTriggerBound d (offspringMean μ) k)) := by
  set P := gwTreeMeasure μ
  set m := offspringMean μ
  set a := internalNodeTailParam m
  set q : ℝ≥0∞ := ENNReal.ofReal qReal
  have hq0 : 0 ≤ qReal := zero_le_one.trans hq1
  have hd2 : 2 ≤ d := two_le_of_Ioi_eq_zero_of_one_lt_offspringMean μ hμd hm
  have ha8 : 8 < a := internalNodeTailParam_gt_eight hm
  have ha0 : 0 ≤ a := by linarith
  have hm0 : 0 ≤ m := by linarith
  have htrig_meas : ∀ k, MeasurableSet {ω : List ℕ → ℕ | gwTriggers a d m k ω} :=
    fun k ↦ measurableSet_gwTriggers a d m k
  have hnum_meas : ∀ (D : ℕ) (w : List ℕ) (k : ℕ),
      Measurable fun ω : List ℕ → ℕ ↦ (gwExploreDepth a d m D w k ω).numInternal :=
    fun D w k ↦ (measurable_of_countable _).comp (measurable_gwExploreDepth ha0 hm0 D w k)
  have hpow_meas : ∀ (D : ℕ) (w : List ℕ) (k : ℕ),
      Measurable fun ω : List ℕ → ℕ ↦ q ^ (gwExploreDepth a d m D w k ω).numInternal :=
    fun D w k ↦ measurable_from_top.comp (hnum_meas D w k)
  have step_total : ∀ (D k : ℕ),
      (∫⁻ ω in {ω | gwTriggers a d m k ω},
        q ^ (gwExploreDepth a d m D [] k ω).numInternal ∂P ≤
          2 * P {ω | gwTriggers a d m k ω}) →
      ∫⁻ ω, q ^ (gwExploreDepth a d m D [] k ω).numInternal ∂P ≤
        ENNReal.ofReal (1 + internalNodeTriggerBound d m k) := by
    intro D k htrig_bd
    set E := {ω : List ℕ → ℕ | gwTriggers a d m k ω}
    have hE_meas : MeasurableSet E := htrig_meas k
    have hsplit : ∫⁻ ω, q ^ (gwExploreDepth a d m D [] k ω).numInternal ∂P =
        (∫⁻ ω in E, q ^ (gwExploreDepth a d m D [] k ω).numInternal ∂P) +
          (∫⁻ ω in Eᶜ, q ^ (gwExploreDepth a d m D [] k ω).numInternal ∂P) :=
      (lintegral_add_compl _ hE_meas).symm
    have hcompl_le : ∫⁻ ω in Eᶜ, q ^ (gwExploreDepth a d m D [] k ω).numInternal ∂P ≤ P Eᶜ := by
      have hzero : ∀ ω ∈ Eᶜ, q ^ (gwExploreDepth a d m D [] k ω).numInternal = 1 := by
        intro ω hω
        cases D with
        | zero => simp
        | succ D' =>
          have hnone : gwBfsTrace a d m k (ulamHarrisShift [] ω) = none := by
            rw [ulamHarrisShift_nil, gwBfsTrace_eq_none_iff]
            exact hω
          rw [ulamHarrisShift_nil] at hnone
          simp [gwExploreDepth_succ, hnone]
      have heq1 : ∫⁻ ω in Eᶜ, q ^ (gwExploreDepth a d m D [] k ω).numInternal ∂P = P Eᶜ := by
        rw [setLIntegral_congr_fun hE_meas.compl hzero]
        simp
      exact heq1.le
    have hsum1 : P E + P Eᶜ = 1 := by
      rw [← measure_union disjoint_compl_right hE_meas.compl, Set.union_compl_self, measure_univ]
    have hbound_E : P E ≤ ENNReal.ofReal (internalNodeTriggerBound d m k) := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top P E)]
      exact ENNReal.ofReal_le_ofReal (gwTreeMeasure_real_gwTriggers_le μ hμd hm k)
    calc ∫⁻ ω, q ^ (gwExploreDepth a d m D [] k ω).numInternal ∂P
        ≤ 2 * P E + P Eᶜ := hsplit ▸ add_le_add htrig_bd hcompl_le
      _ = P E + (P E + P Eᶜ) := by ring
      _ = 1 + P E := by rw [hsum1, add_comm]
      _ ≤ 1 + ENNReal.ofReal (internalNodeTriggerBound d m k) := add_le_add le_rfl hbound_E
      _ = ENNReal.ofReal (1 + internalNodeTriggerBound d m k) := by
          rw [ENNReal.ofReal_add zero_le_one (internalNodeTriggerBound_nonneg hm k),
            ENNReal.ofReal_one]
  intro D
  induction D with
  | zero =>
    intro k
    have h0 : ∫⁻ ω in {ω | gwTriggers a d m k ω},
        q ^ (gwExploreDepth a d m 0 [] k ω).numInternal ∂P ≤
        2 * P {ω | gwTriggers a d m k ω} := by
      simp only [gwExploreDepth_zero, ExploreTree.numInternal_leaf, pow_zero, setLIntegral_const,
        one_mul]
      exact le_mul_of_one_le_left bot_le (by norm_num)
    exact ⟨h0, step_total 0 k h0⟩
  | succ D ih =>
    intro k
    have htrig_bd : ∫⁻ ω in {ω | gwTriggers a d m k ω},
        q ^ (gwExploreDepth a d m (D + 1) [] k ω).numInternal ∂P ≤
        2 * P {ω | gwTriggers a d m k ω} := by
      have hpart : {ω : List ℕ → ℕ | gwTriggers a d m k ω} =
          ⋃ tr : GWTriggerTrace, {ω : List ℕ → ℕ | gwBfsTrace a d m k ω = some tr} := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, ← Option.isSome_iff_exists,
          Option.isSome_iff_ne_none, ne_eq, gwBfsTrace_eq_none_iff, not_not]
      have hdisj : Pairwise fun tr₁ tr₂ : GWTriggerTrace ↦
          Disjoint {ω : List ℕ → ℕ | gwBfsTrace a d m k ω = some tr₁}
            {ω : List ℕ → ℕ | gwBfsTrace a d m k ω = some tr₂} := by
        intro tr₁ tr₂ hne
        rw [Set.disjoint_left]
        intro ω h₁ h₂
        exact hne (Option.some.inj (h₁.symm.trans h₂))
      have hmeas_tr : ∀ tr : GWTriggerTrace,
          MeasurableSet {ω : List ℕ → ℕ | gwBfsTrace a d m k ω = some tr} :=
        measurableSet_gwBfsTrace_eq_some ha0 hm0
      conv_lhs => rw [hpart, lintegral_iUnion hmeas_tr hdisj]
      have hsum_le : ∀ tr : GWTriggerTrace,
          ∫⁻ ω in {ω | gwBfsTrace a d m k ω = some tr},
            q ^ (gwExploreDepth a d m (D + 1) [] k ω).numInternal ∂P ≤
          2 * P {ω | gwBfsTrace a d m k ω = some tr} := by
        intro tr
        set A_tr := {ω : List ℕ → ℕ | gwBfsTrace a d m k ω = some tr}
        by_cases hreal : ∃ ω₀, gwBfsTrace a d m k ω₀ = some tr
        · rcases hreal with ⟨ω₀, h₀⟩
          by_cases hbdd : tr.IsBounded d
          · have hch_nodup := children_nodup_fst_of_gwBfsTrace ha0 hm0 h₀
            have hch_pf := children_prefixFree_of_gwBfsTrace ha0 hm0 h₀
            have hch_disj := children_disjoint_explored_of_gwBfsTrace ha0 hm0 h₀
            let κ := Option (Fin tr.children.length)
            let ExpDom := {u : List ℕ // u ∈ tr.explored.map Prod.fst}
            let dom : κ → Type := fun x ↦ match x with
              | none => ExpDom
              | some _ => List ℕ
            let φ : ∀ x : κ, dom x → List ℕ := fun x ↦ match x with
              | none => Subtype.val
              | some i => fun w ↦ tr.children[i.1].1 ++ w
            have hφ_inj : ∀ x : κ, Function.Injective (φ x) := fun x ↦ match x with
              | none => Subtype.val_injective
              | some i => fun _ _ h ↦ List.append_cancel_left h
            have hφ_disj : Pairwise fun x₁ x₂ : κ ↦
                Disjoint (Set.range (φ x₁)) (Set.range (φ x₂)) := by
              intro x₁ x₂ hne
              rw [Set.disjoint_left]
              rintro z ⟨a₁, rfl⟩ ⟨a₂, ha₂⟩
              cases x₁ with
              | none =>
                cases x₂ with
                | none => exact hne rfl
                | some j =>
                  have ha1 : a₁.1 ∈ tr.explored.map Prod.fst := a₁.2
                  rcases List.mem_map.mp ha1 with ⟨p, hp, hp_eq⟩
                  exact hch_disj tr.children[j.1] (List.getElem_mem j.2) p hp a₂
                    (ha₂.trans hp_eq.symm)
              | some i =>
                cases x₂ with
                | none =>
                  have ha2 : a₂.1 ∈ tr.explored.map Prod.fst := a₂.2
                  rcases List.mem_map.mp ha2 with ⟨p, hp, hp_eq⟩
                  exact hch_disj tr.children[i.1] (List.getElem_mem i.2) p hp a₁
                    (ha₂.symm.trans hp_eq.symm)
                | some j =>
                  have hij : i ≠ j := fun h ↦ hne (congrArg some h)
                  have hfst_ne : tr.children[i.1].1 ≠ tr.children[j.1].1 := by
                    have hpw := List.pairwise_iff_getElem.mp hch_nodup
                    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
                    · have hne' := hpw i.1 j.1 (by simp) (by simp) hlt
                      simp only [List.getElem_map] at hne'
                      exact hne'
                    · have hne' := hpw j.1 i.1 (by simp) (by simp) hlt
                      simp only [List.getElem_map] at hne'
                      exact hne'.symm
                  have hc_ne : tr.children[i.1] ≠ tr.children[j.1] :=
                    fun h ↦ hfst_ne (congrArg Prod.fst h)
                  rcases List.append_eq_append_iff.mp ha₂.symm with ⟨u, hpf, _⟩ | ⟨u, hpf, _⟩
                  · exact hch_pf tr.children[i.1] (List.getElem_mem i.2)
                      tr.children[j.1] (List.getElem_mem j.2) hc_ne ⟨u, hpf.symm⟩
                  · exact hch_pf tr.children[j.1] (List.getElem_mem j.2)
                      tr.children[i.1] (List.getElem_mem i.2) hc_ne.symm ⟨u, hpf.symm⟩
            classical
            have hind_base := iIndepFun_infinitePi_comp_of_pairwiseDisjoint
              (fun _ : List ℕ ↦ μ) φ hφ_inj hφ_disj
            let F : κ → (List ℕ → ℕ) → ℝ≥0∞ := fun x ω ↦ match x with
              | none => A_tr.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω
              | some i => q ^ (gwExploreDepth a d m D [] tr.children[i.1].2
                  (ulamHarrisShift tr.children[i.1].1 ω)).numInternal
            let gmap : ∀ x : κ, (dom x → ℕ) → ℝ≥0∞ := fun x f ↦ match x with
              | none => if ∀ (p : List ℕ × ℕ) (hp : p ∈ tr.explored),
                  f ⟨p.1, List.mem_map_of_mem hp⟩ = p.2 then (1 : ℝ≥0∞) else 0
              | some i => q ^ (gwExploreDepth a d m D [] tr.children[i.1].2 f).numInternal
            have hF_eq : ∀ x : κ, F x = gmap x ∘ fun ω (u : dom x) ↦ ω (φ x u) := by
              intro x
              ext ω
              cases x with
              | none =>
                have hcyl := gwBfsTrace_eq_some_iff_of_realized ha0 hm0 h₀ ω
                simp only [F, gmap, A_tr, Set.indicator_apply, Function.comp_apply,
                  Set.mem_ofPred_eq]
                by_cases h1 : gwBfsTrace a d m k ω = some tr
                · have h2 : ∀ (p : List ℕ × ℕ) (hp : p ∈ tr.explored),
                      ω (φ none ⟨p.1, List.mem_map_of_mem hp⟩) = p.2 := fun p hp ↦
                    hcyl.mp h1 p hp
                  simp only [h1, ↓reduceIte]
                  exact (ite_eq_left_iff.mpr fun hno ↦ False.elim (hno h2)).symm
                · have h2 : ¬ ∀ (p : List ℕ × ℕ) (hp : p ∈ tr.explored),
                      ω (φ none ⟨p.1, List.mem_map_of_mem hp⟩) = p.2 := fun hyes ↦
                    h1 (hcyl.mpr hyes)
                  simp only [h1, ↓reduceIte]
                  exact (ite_eq_right_iff.mpr fun hyes ↦ False.elim (h2 hyes)).symm
              | some i => rfl
            have hgmap_meas : ∀ x : κ, Measurable (gmap x) := fun x ↦ match x with
              | none => measurable_of_countable _
              | some i => hpow_meas D [] tr.children[i.1].2
            have hind_F : iIndepFun F P := by
              have hcomp := hind_base.comp gmap hgmap_meas
              rw [← gwTreeMeasure_def] at hcomp
              exact hcomp.congr fun x ↦ EventuallyEq.of_eq (hF_eq x).symm
            have hF_meas : ∀ x : κ, Measurable (F x) := fun x ↦ match x with
              | none => (measurable_const).indicator (hmeas_tr tr)
              | some i => (hpow_meas D [] tr.children[i.1].2).comp
                  (measurable_ulamHarrisShift tr.children[i.1].1)
            have hval_on : ∀ ω, A_tr.indicator
                (fun ω ↦ q ^ (gwExploreDepth a d m (D + 1) [] k ω).numInternal) ω =
                q * ∏ x : κ, F x ω := by
              intro ω
              by_cases hω : ω ∈ A_tr
              · have hω' : gwBfsTrace a d m k (ulamHarrisShift [] ω) = some tr := by
                  rw [ulamHarrisShift_nil]
                  exact hω
                have hnum_eq : (gwExploreDepth a d m (D + 1) [] k ω).numInternal =
                    1 + ∑ i : Fin tr.children.length,
                      (gwExploreDepth a d m D [] tr.children[i.1].2
                        (ulamHarrisShift tr.children[i.1].1 ω)).numInternal := by
                  rw [gwExploreDepth_succ, hω', ExploreTree.numInternal_node, List.map_map]
                  congr 1
                  rw [← Fin.sum_univ_fun_getElem tr.children]
                  refine Finset.sum_congr rfl fun i _ ↦ ?_
                  simpa [List.nil_append] using
                    numInternal_gwExploreDepth_append a d m D tr.children[i.1].1 []
                      tr.children[i.1].2 ω
                rw [Set.indicator_of_mem hω, hnum_eq, pow_add, pow_one, Fintype.prod_option]
                simp only [F, Set.indicator_of_mem hω, one_mul]
                rw [Finset.prod_pow_eq_pow_sum]
              · rw [Set.indicator_of_notMem hω, Fintype.prod_option]
                have hnone : F none ω = 0 := by simp [F, Set.indicator_of_notMem hω]
                rw [hnone, zero_mul, mul_zero]
            have h_ind_eq : ∫⁻ ω, A_tr.indicator
                (fun ω ↦ q ^ (gwExploreDepth a d m (D + 1) [] k ω).numInternal) ω ∂P =
                q * ∫⁻ ω, ∏ x : κ, F x ω ∂P := by
              simp_rw [hval_on]
              exact lintegral_const_mul q (Finset.univ.measurable_prod fun x _ ↦ hF_meas x)
            rw [← lintegral_indicator (hmeas_tr tr), h_ind_eq,
              lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ F hind_F hF_meas,
              Fintype.prod_option]
            have hF_none : ∫⁻ ω, F none ω ∂P = P A_tr := by
              have hA_meas : MeasurableSet A_tr := hmeas_tr tr
              dsimp [F]
              rw [lintegral_indicator hA_meas, setLIntegral_const, one_mul]
            have hF_some : ∀ i : Fin tr.children.length,
                ∫⁻ ω, F (some i) ω ∂P ≤
                  ENNReal.ofReal (Real.exp (internalNodeTriggerBound d m tr.children[i.1].2)) := by
              intro i
              have hmp := measurePreserving_ulamHarrisShift_gwTreeMeasure μ tr.children[i.1].1
              have heq_map : ∫⁻ ω, F (some i) ω ∂P =
                  ∫⁻ ω', q ^ (gwExploreDepth a d m D [] tr.children[i.1].2 ω').numInternal ∂P := by
                change ∫⁻ ω, (fun ω' ↦
                    q ^ (gwExploreDepth a d m D [] tr.children[i.1].2 ω').numInternal)
                  (ulamHarrisShift tr.children[i.1].1 ω) ∂P = _
                rw [← lintegral_map (hpow_meas D [] tr.children[i.1].2)
                  (measurable_ulamHarrisShift _)]
                dsimp [P]
                rw [hmp.map_eq]
              rw [heq_map]
              refine (ih tr.children[i.1].2).2.trans (ENNReal.ofReal_le_ofReal ?_)
              linarith [Real.add_one_le_exp (internalNodeTriggerBound d m tr.children[i.1].2)]
            have hprod_le : ∏ i : Fin tr.children.length, ∫⁻ ω, F (some i) ω ∂P ≤
                ENNReal.ofReal (Real.exp (17 / 64)) := by
              calc ∏ i : Fin tr.children.length, ∫⁻ ω, F (some i) ω ∂P
                  ≤ ∏ i : Fin tr.children.length,
                      ENNReal.ofReal
                        (Real.exp (internalNodeTriggerBound d m tr.children[i.1].2)) :=
                    Finset.prod_le_prod fun i _ ↦ hF_some i
                _ = ENNReal.ofReal (∏ i : Fin tr.children.length,
                      Real.exp (internalNodeTriggerBound d m tr.children[i.1].2)) := by
                    rw [ENNReal.ofReal_prod_of_nonneg fun i _ ↦ (Real.exp_pos _).le]
                _ = ENNReal.ofReal (Real.exp (∑ i : Fin tr.children.length,
                      internalNodeTriggerBound d m tr.children[i.1].2)) := by
                    rw [Real.exp_sum]
                _ ≤ ENNReal.ofReal (Real.exp (17 / 64)) := by
                    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
                    rw [Fin.sum_univ_fun_getElem tr.children
                      (fun c ↦ internalNodeTriggerBound d m c.2)]
                    exact sum_internalNodeTriggerBound_children_le hd2 hm h₀ hbdd
            calc q * ((∫⁻ ω, F none ω ∂P) * ∏ i : Fin tr.children.length, ∫⁻ ω, F (some i) ω ∂P)
                ≤ q * (P A_tr * ENNReal.ofReal (Real.exp (17 / 64))) := by
                  rw [hF_none]
                  gcongr
              _ = P A_tr * (q * ENNReal.ofReal (Real.exp (17 / 64))) := by ring
              _ = P A_tr * ENNReal.ofReal (qReal * Real.exp (17 / 64)) := by
                  congr 1
                  rw [← ENNReal.ofReal_mul hq0]
              _ ≤ P A_tr * 2 := by
                  gcongr
                  exact (ENNReal.ofReal_le_ofReal hq2).trans_eq (by norm_num)
              _ = 2 * P A_tr := mul_comm _ _
          · have hzero : P A_tr = 0 :=
              gwTreeMeasure_real_explored_eq_zero_of_not_isBounded μ hμd ha0 hm0 hbdd
            rw [setLIntegral_measure_zero _ _ hzero, hzero, mul_zero]
        · have hempty : A_tr = ∅ := by
            ext ω
            simp only [A_tr, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
            exact fun h ↦ hreal ⟨ω, h⟩
          simp [hempty]
      calc ∑' tr : GWTriggerTrace, ∫⁻ ω in {ω | gwBfsTrace a d m k ω = some tr},
              q ^ (gwExploreDepth a d m (D + 1) [] k ω).numInternal ∂P
          ≤ ∑' tr : GWTriggerTrace, 2 * P {ω | gwBfsTrace a d m k ω = some tr} :=
            tsum_le_tsum hsum_le
        _ = 2 * ∑' tr : GWTriggerTrace, P {ω | gwBfsTrace a d m k ω = some tr} :=
            ENNReal.tsum_mul_left
        _ = 2 * P (⋃ tr : GWTriggerTrace, {ω | gwBfsTrace a d m k ω = some tr}) := by
            rw [measure_iUnion hdisj hmeas_tr]
        _ = 2 * P {ω | gwTriggers a d m k ω} := by rw [hpart]
    exact ⟨htrig_bd, step_total (D + 1) k htrig_bd⟩

/-- General MGF-rate form of the internal-node upper tail: for any `qReal ≥ 1` satisfying
`qReal * exp (17 / 64) ≤ 2` and any positive integer `r`, the probability that the exploration tree
contains at least `r` internal nodes is at most `(qReal ^ r)⁻¹`. -/
theorem gwTreeMeasure_real_exists_le_numInternal_le_of_rate (μ : Measure ℕ)
    [IsProbabilityMeasure μ] {d : ℕ} (hμd : μ (Ioi d) = 0) (hm : 1 < offspringMean μ)
    {qReal : ℝ} (hq1 : 1 ≤ qReal) (hq2 : qReal * Real.exp (17 / 64) ≤ 2)
    {r : ℕ} (hr : 1 ≤ r) :
    (gwTreeMeasure μ).real {ω | ∃ D : ℕ,
        r ≤ (gwExploreDepth (internalNodeTailParam (offspringMean μ)) d (offspringMean μ)
          D [] 0 ω).numInternal} ≤
      (qReal ^ r)⁻¹ := by
  set P := gwTreeMeasure μ
  set m := offspringMean μ
  set a := internalNodeTailParam m
  set q : ℝ≥0∞ := ENNReal.ofReal qReal
  have hq_pos : 0 < qReal := lt_of_lt_of_le zero_lt_one hq1
  have hd2 : 2 ≤ d := two_le_of_Ioi_eq_zero_of_one_lt_offspringMean μ hμd hm
  have hqr_eq : q ^ r = ENNReal.ofReal (qReal ^ r) := by
    dsimp [q]
    rw [← ENNReal.ofReal_pow hq_pos.le]
  have hqr_pos : 0 < q ^ r := by
    rw [hqr_eq, ENNReal.ofReal_pos]
    exact pow_pos hq_pos r
  have hqr_ne_top : q ^ r ≠ ⊤ := by rw [hqr_eq]; exact ENNReal.ofReal_ne_top
  have heq_set : {ω : List ℕ → ℕ | ∃ D : ℕ, r ≤ (gwExploreDepth a d m D [] 0 ω).numInternal} =
      {ω | r ≤ (gwExploreDepth a d m r [] 0 ω).numInternal} := by
    ext ω; exact (exists_le_numInternal_iff a d m r ω).symm
  rw [heq_set]
  set S_r := {ω : List ℕ → ℕ | r ≤ (gwExploreDepth a d m r [] 0 ω).numInternal}
  set E := {ω : List ℕ → ℕ | gwTriggers a d m 0 ω}
  have hS_sub : S_r ⊆ E := by
    intro ω hω
    by_contra hnot
    have hr_succ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    rcases hr_succ with ⟨r', rfl⟩
    have hnone : gwBfsTrace a d m 0 (ulamHarrisShift [] ω) = none := by
      rw [ulamHarrisShift_nil, gwBfsTrace_eq_none_iff]
      exact hnot
    rw [ulamHarrisShift_nil] at hnone
    simp [S_r, gwExploreDepth_succ, hnone] at hω
  have hmarkov : q ^ r * P S_r ≤
      ∫⁻ ω in E, q ^ (gwExploreDepth a d m r [] 0 ω).numInternal ∂P := by
    have h1 : q ^ r * P S_r = ∫⁻ _ in S_r, q ^ r ∂P := by simp
    rw [h1]
    calc ∫⁻ _ in S_r, q ^ r ∂P
        ≤ ∫⁻ ω in S_r, q ^ (gwExploreDepth a d m r [] 0 ω).numInternal ∂P := by
          refine setLIntegral_mono_ae ?_ (Eventually.of_forall fun ω hω ↦ ?_)
          · exact (measurable_from_top.comp ((measurable_of_countable _).comp
              (measurable_gwExploreDepth (by linarith [internalNodeTailParam_gt_eight hm])
                (by linarith) r [] 0))).aemeasurable
          · have hq1_enn : 1 ≤ q := by
              simpa [q, ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hq1
            exact pow_le_pow_right₀ hq1_enn hω
      _ ≤ ∫⁻ ω in E, q ^ (gwExploreDepth a d m r [] 0 ω).numInternal ∂P :=
          lintegral_mono_set hS_sub
  have hmgf := (lintegral_mgf_internal_of_rate μ hμd hm hq1 hq2 r 0).1
  have hprob_E : 2 * P E ≤ 1 := by
    have h_real : (2 : ℝ) * P.real E ≤ 1 := by
      calc (2 : ℝ) * P.real E ≤ 2 * internalNodeTriggerBound d m 0 := by
            gcongr; exact gwTreeMeasure_real_gwTriggers_le μ hμd hm 0
        _ ≤ 2 * (1 / 128 : ℝ) := by gcongr; exact internalNodeTriggerBound_zero_le hd2 hm
        _ ≤ 1 := by norm_num
    rw [Measure.real] at h_real
    rw [← ENNReal.ofReal_toReal (measure_ne_top P E),
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num)]
    exact (ENNReal.ofReal_le_ofReal h_real).trans_eq ENNReal.ofReal_one
  have hmul_le : q ^ r * P S_r ≤ 1 := hmarkov.trans (hmgf.trans hprob_E)
  have hP_le : P S_r ≤ (q ^ r)⁻¹ := by
    calc P S_r = (q ^ r)⁻¹ * (q ^ r * P S_r) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hqr_pos.ne' hqr_ne_top, one_mul]
      _ ≤ (q ^ r)⁻¹ * 1 := mul_le_mul_of_nonneg_left hmul_le bot_le
      _ = (q ^ r)⁻¹ := mul_one _
  have hinv_eq : (q ^ r)⁻¹ = ENNReal.ofReal ((qReal ^ r)⁻¹) := by
    rw [hqr_eq, ENNReal.ofReal_inv_of_pos (pow_pos hq_pos r)]
  rw [hinv_eq] at hP_le
  rw [Measure.real]
  exact ENNReal.toReal_le_of_le_ofReal (inv_nonneg.mpr (pow_nonneg hq_pos.le r)) hP_le

/-- Lemma 2.1: with `a = 8 * m / (m - 1)`, for any positive integer `r`,
the probability that the exploration tree contains at least `r` internal nodes (at depth `r` or
for any unbounded depth) is at most `exp (-(log 3 - 1) * r)`. -/
theorem gwTreeMeasure_real_exists_le_numInternal_le (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {d : ℕ} (hμd : μ (Ioi d) = 0) (hm : 1 < offspringMean μ) {r : ℕ} (hr : 1 ≤ r) :
    (gwTreeMeasure μ).real {ω | ∃ D : ℕ,
        r ≤ (gwExploreDepth (internalNodeTailParam (offspringMean μ)) d (offspringMean μ)
          D [] 0 ω).numInternal} ≤
      Real.exp (-((Real.log 3 - 1) * (r : ℝ))) := by
  have hlog_pos : 0 < Real.log 3 - 1 := sub_pos.mpr one_lt_log_three
  have hq1 : 1 ≤ Real.exp (Real.log 3 - 1) := Real.one_le_exp hlog_pos.le
  have hle := gwTreeMeasure_real_exists_le_numInternal_le_of_rate μ hμd hm hq1
    exp_log_three_sub_one_mul_exp_17_64_lt_two.le hr
  have hexp_eq : ((Real.exp (Real.log 3 - 1)) ^ r)⁻¹ =
      Real.exp (-((Real.log 3 - 1) * (r : ℝ))) := by
    rw [← Real.exp_nat_mul, ← Real.exp_neg]
    congr 1; ring
  exact hle.trans_eq hexp_eq

/-- Depth-`r` form of Lemma 2.1: for every `1 ≤ r`,
`(gwTreeMeasure μ).real {ω | r ≤ (gwExploreDepth ... r [] 0 ω).numInternal} ≤`
`exp (-(log 3 - 1) * r)`. -/
theorem gwTreeMeasure_real_numInternal_ge_le (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {d : ℕ} (hμd : μ (Ioi d) = 0) (hm : 1 < offspringMean μ) {r : ℕ} (hr : 1 ≤ r) :
    (gwTreeMeasure μ).real {ω |
        r ≤ (gwExploreDepth (internalNodeTailParam (offspringMean μ)) d (offspringMean μ)
          r [] 0 ω).numInternal} ≤
      Real.exp (-((Real.log 3 - 1) * (r : ℝ))) := by
  have heq : {ω : List ℕ → ℕ |
      r ≤ (gwExploreDepth (internalNodeTailParam (offspringMean μ)) d (offspringMean μ)
        r [] 0 ω).numInternal} =
      {ω : List ℕ → ℕ | ∃ D : ℕ,
        r ≤ (gwExploreDepth (internalNodeTailParam (offspringMean μ)) d (offspringMean μ)
          D [] 0 ω).numInternal} := by
    ext ω; exact exists_le_numInternal_iff _ d (offspringMean μ) r ω
  rw [heq]
  exact gwTreeMeasure_real_exists_le_numInternal_le μ hμd hm hr

end InternalNodeBound

end Papers.arxiv_2307_07241
