module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meng-Che Chang, Matthieu R. Bloch, "Covert
   Online Decision Making: From Sequential Hypothesis Testing to Stochastic Bandits",
   arXiv:2311.12176 (v1), https://arxiv.org/abs/2311.12176. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_12176.BanditConverse

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Probability.Independence.InfinitePi
import Papers.arxiv_2311_12176.LikelihoodRatioMartingale
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Process.StoppedValue

/-!
# Witness Bandit Control Policy, KL Bounds, and Exponential Tail Bounds

Constructs the stationary active-weight randomized GLR-threshold bandit policy `witnessPolicy`
with `α(δ) ~ c_α / |log δ|` and establishes its `IsBanditControlPolicy` regularity, uniform PAC
confidence bound `errProbP2 ≤ δ`, finite-horizon KL covertness bound, Freedman arm-pull
concentration bounds, and exponential stopping-time upper-tail bound.

## Main declarations

* `Papers.«arxiv-2311.12176».witnessUnifWeights`, `Papers.«arxiv-2311.12176».witnessAlpha`,
  `Papers.«arxiv-2311.12176».witnessArmDist`, `Papers.«arxiv-2311.12176».witnessPolicy`.
* `Papers.«arxiv-2311.12176».witnessPolicy_isBanditControlPolicy`: regularity `(411)–(433)`.
* `Papers.«arxiv-2311.12176».witnessPolicy_errProbP2_le`: PAC bound `errProbP2 ≤ δ`.
* `Papers.«arxiv-2311.12176».witnessPolicy_klDiv_zLaw_le`: `N`-step KL bound.
* `Papers.«arxiv-2311.12176».witnessPolicy_tail_bound`: exponential upper-tail decay beyond
  `(1 + s) * |log δ|² / (c_α * g_V)`.
-/

public section

open Filter Finset Function InformationTheory MeasurableSpace MeasureTheory Preorder
  ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2311_12176

section WitnessPolicy

/-- Uniform weights on the `K` active arms `{1, …, K}`, assigning `0` to the null arm. -/
noncomputable def witnessUnifWeights (K : ℕ) : Fin (K + 1) → ℝ≥0 :=
  fun x ↦ if x = 0 then 0 else (K : ℝ≥0)⁻¹

lemma witnessUnifWeights_isNonNullWeights {K : ℕ} (hK : 1 ≤ K) :
    IsNonNullWeights (witnessUnifWeights K) := by
  refine ⟨by simp [witnessUnifWeights], ?_⟩
  rw [Fin.sum_univ_succ]
  simp only [witnessUnifWeights, ↓reduceIte, Fin.succ_ne_zero, zero_add,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega))

lemma witnessUnifWeights_pos {K : ℕ} (hK : 1 ≤ K) {x : Fin (K + 1)} (hx : x ≠ 0) :
    0 < witnessUnifWeights K x := by
  simp only [witnessUnifWeights, hx, ↓reduceIte, inv_pos, Nat.cast_pos]; omega

lemma witnessUnifWeights_apply (K : ℕ) (x : Fin (K + 1)) :
    witnessUnifWeights K x = if x = 0 then 0 else (K : ℝ≥0)⁻¹ := by
  simp [witnessUnifWeights]

/-- Active-sampling rate `min (1 / 2) (max 0 c_α / max 1 |log δ|)` used by `witnessPolicy`. -/
noncomputable def witnessAlpha (c_α δ : ℝ) : ℝ≥0 :=
  ⟨min (1 / 2) (max 0 c_α / max 1 |Real.log δ|),
    le_min (by norm_num) (div_nonneg (le_max_left 0 c_α) (by positivity))⟩

lemma witnessAlpha_coe (c_α δ : ℝ) :
    (witnessAlpha c_α δ : ℝ) = min (1 / 2) (max 0 c_α / max 1 |Real.log δ|) := by rfl

lemma witnessAlpha_pos {c_α : ℝ} (hc : 0 < c_α) (δ : ℝ) :
    0 < (witnessAlpha c_α δ : ℝ) := by
  rw [witnessAlpha_coe]
  exact lt_min (by norm_num) (div_pos (lt_max_of_lt_right hc) (by positivity))

lemma witnessAlpha_le_half (c_α δ : ℝ) : (witnessAlpha c_α δ : ℝ) ≤ 1 / 2 :=
  (witnessAlpha_coe c_α δ).symm ▸ min_le_left _ _

lemma tendsto_abs_log_nhdsGT_zero'' :
    Tendsto (fun δ : ℝ ↦ |Real.log δ|) (𝓝[>] 0) atTop :=
  (Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).congr'
    (Eventually.mono (Ioo_mem_nhdsGT zero_lt_one)
      fun _ h ↦ (abs_of_neg (Real.log_neg h.1 h.2)).symm)

lemma witnessAlpha_eventually_eq {c_α : ℝ} (hc : 0 < c_α) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, (witnessAlpha c_α δ : ℝ) = c_α / |Real.log δ| := by
  filter_upwards [tendsto_abs_log_nhdsGT_zero''.eventually
    (eventually_ge_atTop (max 1 (2 * c_α)))] with δ hL_ge
  have hL1 : 1 ≤ |Real.log δ| := (le_max_left _ _).trans hL_ge
  have hL2c : 2 * c_α ≤ |Real.log δ| := (le_max_right _ _).trans hL_ge
  have hLpos : 0 < |Real.log δ| := by linarith
  rw [witnessAlpha_coe, max_eq_right hc.le, max_eq_right hL1,
    min_eq_right ((div_le_iff₀ hLpos).mpr (by linarith))]

/-- Stationary arm-selection distribution mixing null weight `1 - α` with uniform active arms. -/
noncomputable def witnessArmDist (K : ℕ) (c_α δ : ℝ) : Measure (Fin (K + 1)) :=
  let α := witnessAlpha c_α δ
  let w := witnessUnifWeights K
  (1 - α) • Measure.dirac 0 + ∑ x : Fin (K + 1), (α * w x) • Measure.dirac x

lemma witnessArmDist_real_singleton {K : ℕ} (hK : 1 ≤ K) (c_α δ : ℝ)
    (x : Fin (K + 1)) :
    (witnessArmDist K c_α δ).real {x} =
      if x = 0 then 1 - (witnessAlpha c_α δ : ℝ)
      else (witnessAlpha c_α δ : ℝ) * (witnessUnifWeights K x : ℝ) := by
  let α := witnessAlpha c_α δ
  let w := witnessUnifWeights K
  have hα1 : α ≤ 1 := NNReal.coe_le_coe.mp ((witnessAlpha_le_half c_α δ).trans (by norm_num))
  have hw0 : w 0 = 0 := (witnessUnifWeights_isNonNullWeights hK).1
  have hval : (witnessArmDist K c_α δ) {x} =
      ((1 - α : ℝ≥0) : ℝ≥0∞) * (if x = 0 then 1 else 0) + ((α * w x : ℝ≥0) : ℝ≥0∞) := by
    rw [witnessArmDist, add_apply, ← Measure.coe_nnreal_smul, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (measurableSet_singleton x), FunLike.coe_sum, Finset.sum_apply]
    congr 1
    · simp [Set.indicator_apply, Set.mem_singleton_iff, eq_comm]; rfl
    · rw [Finset.sum_eq_single x (fun y _ hyx ↦ by
          rw [← Measure.coe_nnreal_smul, smul_apply, smul_eq_mul,
            Measure.dirac_apply' _ (measurableSet_singleton x),
            Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hyx), mul_zero])
          fun hm ↦ absurd (Finset.mem_univ x) hm]
      rw [← Measure.coe_nnreal_smul, smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ (measurableSet_singleton x)]; simp; rfl
  rw [Measure.real_def, hval, ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top (by
    split_ifs <;> simp)) ENNReal.coe_ne_top, ENNReal.toReal_mul, ENNReal.coe_toReal,
    ENNReal.coe_toReal]
  rcases eq_or_ne x 0 with rfl | hx <;> [simp [hw0, NNReal.coe_sub hα1]; simp [hx]] <;> rfl

lemma isProbabilityMeasure_witnessArmDist {K : ℕ} (hK : 1 ≤ K) (c_α δ : ℝ) :
    IsProbabilityMeasure (witnessArmDist K c_α δ) := by
  refine ⟨?_⟩
  let α := witnessAlpha c_α δ
  let w := witnessUnifWeights K
  have hα1 : α ≤ 1 := NNReal.coe_le_coe.mp ((witnessAlpha_le_half c_α δ).trans (by norm_num))
  have hw1 : ∑ x : Fin (K + 1), w x = 1 := (witnessUnifWeights_isNonNullWeights hK).2
  rw [witnessArmDist, add_apply, ← Measure.coe_nnreal_smul, smul_apply, smul_eq_mul,
    Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one, FunLike.coe_sum, Finset.sum_apply]
  simp_rw [← Measure.coe_nnreal_smul, smul_apply, smul_eq_mul,
    Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
  norm_cast; rw [← Finset.mul_sum, hw1, mul_one, tsub_add_cancel_of_le hα1]

/-- Stationary uniform-active covert best-arm policy witnessing the joint hypotheses of
Theorem 4 (`thm_main_result4_nonvacuity`). -/
noncomputable def witnessPolicy {K : ℕ} (hK : 1 ≤ K) (c_α δ : ℝ) :
    Policy K ℝ (Fin (K + 1)) where
  initCtrl := witnessArmDist K c_α δ
  initCtrl_isProb := isProbabilityMeasure_witnessArmDist hK c_α δ
  ctrlStep r := Kernel.const _ (witnessArmDist K c_α δ)
  ctrlStep_isMarkov r := ⟨fun _ ↦ isProbabilityMeasure_witnessArmDist hK c_α δ⟩
  stopRule r h := decide
    (banditStopThreshold K δ (empActivePulls r h) <
      contAltValue (empBandit r h) (fun x ↦ (empPulls x r h : ℝ≥0)))
  stopRule_measurable r := by
    have h1 : Measurable fun h : Iic r → Fin (K + 1) × ℝ ↦
        banditStopThreshold K δ (empActivePulls r h) :=
      (measurable_of_countable (banditStopThreshold K δ)).comp (measurable_empActivePulls r)
    have h2 := measurable_contAltValue_empBandit (K := K) r
    refine measurable_to_countable' fun b ↦ ?_; cases b
    · rw [show (fun h : Iic r → Fin (K + 1) × ℝ ↦
          decide (banditStopThreshold K δ (empActivePulls r h) <
            contAltValue (empBandit r h) fun x ↦ (empPulls x r h : ℝ≥0))) ⁻¹' {false} =
          {h | contAltValue (empBandit r h) (fun x ↦ (empPulls x r h : ℝ≥0)) ≤
            banditStopThreshold K δ (empActivePulls r h)} from by ext h; simp]
      exact measurableSet_le h2 h1
    · rw [show (fun h : Iic r → Fin (K + 1) × ℝ ↦
          decide (banditStopThreshold K δ (empActivePulls r h) <
            contAltValue (empBandit r h) fun x ↦ (empPulls x r h : ℝ≥0))) ⁻¹' {true} =
          {h | banditStopThreshold K δ (empActivePulls r h) <
            contAltValue (empBandit r h) (fun x ↦ (empPulls x r h : ℝ≥0))} from by ext h; simp]
      exact measurableSet_lt h1 h2
  decision r h := empBestArm (empBandit r h)
  decision_measurable r := measurable_empBestArm_empBandit r

@[simp] lemma witnessPolicy_initCtrl {K : ℕ} (hK : 1 ≤ K) (c_α δ : ℝ) :
    (witnessPolicy hK c_α δ).initCtrl = witnessArmDist K c_α δ := by rfl

@[simp] lemma witnessPolicy_ctrlStep {K : ℕ} (hK : 1 ≤ K) (c_α δ : ℝ) (r : ℕ)
    (h : Iic r → Fin (K + 1) × ℝ) :
    (witnessPolicy hK c_α δ).ctrlStep r h = witnessArmDist K c_α δ := by rfl

@[simp] lemma witnessPolicy_stopRule {K : ℕ} (hK : 1 ≤ K) (c_α δ : ℝ) (r : ℕ)
    (h : Iic r → Fin (K + 1) × ℝ) :
    (witnessPolicy hK c_α δ).stopRule r h =
      decide (banditStopThreshold K δ (empActivePulls r h) <
        contAltValue (empBandit r h) (fun x ↦ (empPulls x r h : ℝ≥0))) := by rfl

@[simp] lemma witnessPolicy_decision {K : ℕ} (hK : 1 ≤ K) (c_α δ : ℝ) (r : ℕ)
    (h : Iic r → Fin (K + 1) × ℝ) :
    (witnessPolicy hK c_α δ).decision r h = empBestArm (empBandit r h) := by rfl

lemma witness_empMean_aliceHist_of_ne_zero {K : ℕ} {𝒵 : Type*}
    {x : Fin (K + 1)} (hx : x ≠ 0) (t : ℕ) (ω : ℕ → StepCoord K ℝ 𝒵) :
    empMean x t (aliceHist t ω) = trajEmpMean x (t + 1) ω := by
  have h1 := histEmpMean_aliceHist x t ω
  rw [histEmpMean_def, histPulls_aliceHist] at h1
  rw [empMean_def, ite_eq_right_iff.mpr fun h ↦ absurd h hx, empPulls_aliceHist, ← h1,
    aliceHist_def, alicePrefix_def]

lemma witnessPolicy_isBanditControlPolicy {K : ℕ} (hK : 1 ≤ K) {c_α : ℝ} (hc : 0 < c_α) :
    IsBanditControlPolicy (witnessPolicy hK c_α) (fun δ _ ↦ witnessArmDist K c_α δ) := by
  rw [IsBanditControlPolicy_def]
  refine ⟨fun _ _ _ ↦ rfl, Eventually.of_forall fun _ _ ↦ continuous_const,
    ⟨1, zero_lt_one, Eventually.of_forall fun δ V' V'' x x' hx hx' ↦ ⟨?_, ?_⟩⟩,
    ⟨1, 0, c_α / K, (max 1 c_α + 1) / K, zero_lt_one, le_rfl, by positivity, by positivity, ?_,
      ?_⟩⟩
  · have hpos : 0 < (witnessArmDist K c_α δ).real {x} := by
      rw [witnessArmDist_real_singleton hK, ite_eq_right_iff.mpr (absurd · hx)]
      exact mul_pos (witnessAlpha_pos hc δ) (NNReal.coe_pos.mpr (witnessUnifWeights_pos hK hx))
    rw [div_self hpos.ne', sub_self, abs_zero]
    refine mul_nonneg zero_le_one ?_
    rw [GaussianBandit.infDist_def]
    exact Finset.le_sup'_of_le _ (Finset.mem_univ (0 : Fin (K + 1))) (abs_nonneg _)
  · rw [witnessArmDist_real_singleton hK, ite_eq_right_iff.mpr (absurd · hx),
      witnessArmDist_real_singleton hK, ite_eq_right_iff.mpr (absurd · hx')]
    simp only [witnessUnifWeights, hx, ↓reduceIte, hx']
    have ha : (witnessAlpha c_α δ : ℝ) * (((K : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) ≠ 0 := by
      have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      exact mul_ne_zero (witnessAlpha_pos hc δ).ne' (by simp [hK0])
    rw [div_self ha, sub_self, abs_zero]; norm_num
  · filter_upwards [tendsto_abs_log_nhdsGT_zero''.eventually
      (eventually_ge_atTop (max 1 (2 * c_α)))] with δ hL_ge V' x hx
    have hL1 : 1 ≤ |Real.log δ| := (le_max_left _ _).trans hL_ge
    have hL2c : 2 * c_α ≤ |Real.log δ| := (le_max_right _ _).trans hL_ge
    have hLpos : 0 < |Real.log δ| := by linarith
    rw [Real.rpow_one, Real.rpow_zero, mul_one, witnessArmDist_real_singleton hK,
      ite_eq_right_iff.mpr (absurd · hx), witnessAlpha_coe, max_eq_right hc.le,
      max_eq_right hL1, min_eq_right ((div_le_iff₀ hLpos).mpr (by linarith))]
    simp only [witnessUnifWeights, hx, ↓reduceIte, NNReal.coe_inv, NNReal.coe_natCast]
    exact le_of_eq (by ring)
  · filter_upwards with δ V' x hx
    rw [Real.rpow_zero, Real.rpow_one, mul_one, witnessArmDist_real_singleton hK,
      ite_eq_right_iff.mpr (absurd · hx), witnessAlpha_coe, max_eq_right hc.le]
    simp only [witnessUnifWeights, hx, ↓reduceIte, NNReal.coe_inv, NNReal.coe_natCast]
    have hle : min (1 / 2) (c_α / max 1 |Real.log δ|) ≤
        (max 1 c_α + 1) / max 1 |Real.log δ| :=
      (min_le_right _ _).trans (div_le_div_of_nonneg_right
        ((le_max_right 1 c_α).trans (by linarith)) (by positivity))
    calc (min (1 / 2) (c_α / max 1 |Real.log δ|)) * (K : ℝ)⁻¹
        ≤ ((max 1 c_α + 1) / max 1 |Real.log δ|) * (K : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right hle (by positivity)
      _ = (max 1 c_α + 1) / (K : ℝ) / max 1 |Real.log δ| := by ring

lemma witnessPolicy_stopIdx_lt_top_ae {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (hK : 1 ≤ K) (V : GaussianBandit K) {x₁ : Fin (K + 1)} (hbest : UniqueBestArm V x₁)
    (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (q x)]
    {c_α : ℝ} (hc : 0 < c_α) (δ : ℝ) :
    (trajLaw (witnessPolicy hK c_α δ) V.armLaw q).real
      {ω | (witnessPolicy hK c_α δ).stopIdx ω = ⊤} = 0 := by
  let π := witnessPolicy hK c_α δ
  let μ := trajLaw π V.armLaw q
  let μ₀ := trajLaw π.dummyPolicy V.armLaw q
  let p_min : ℝ := (witnessAlpha c_α δ : ℝ) / (K : ℝ)
  have hp_min : 0 < p_min := div_pos (witnessAlpha_pos hc δ) (Nat.cast_pos.mpr hK)
  have hlo : ∀ r h (x : Fin (K + 1)), x ≠ 0 → p_min ≤ (π.ctrlStep r h).real {x} :=
    fun r h x hx ↦ by
      rw [witnessPolicy_ctrlStep, witnessArmDist_real_singleton hK,
        ite_eq_right_iff.mpr (absurd · hx)]
      simp only [witnessUnifWeights, hx, ↓reduceIte, NNReal.coe_inv, NNReal.coe_natCast,
        div_eq_mul_inv, p_min]
      exact le_rfl
  let c₁ : ℝ := (p_min / 2) ^ 2 / (2 * (1 + p_min / 3))
  have hc₁ : 0 < c₁ := by positivity
  let gap : ℝ := armGap hK V x₁
  have hgap : 0 < gap := armGap_pos hK hbest
  let ε : ℝ := min (gap / 4) 1
  have hε : 0 < ε := lt_min (by positivity) zero_lt_one
  have h2ε : 2 * ε < gap := by linarith [min_le_left (gap / 4) 1]
  let ones : Fin (K + 1) → ℝ≥0 := fun x ↦ if x = 0 then 0 else 1
  have hg₁ : 0 < gaussianAltValue V ones :=
    gaussianAltValue_pos hK hbest fun x hx ↦ by simp [ones, hx]
  have hne_alt : (altBandits V).Nonempty := by
    rcases eq_or_ne x₁ 0 with rfl | hx₁
    · let x₂ : Fin (K + 1) := ⟨1, by omega⟩
      have hx₂ : x₂ ≠ 0 := fun h ↦ absurd (congrArg Fin.val h) (by simp [x₂])
      exact ⟨⟨fun y ↦ if y = x₂ then 1 else V.mean y, by simp [hx₂.symm, V.mean_zero]⟩,
        (mem_altBandits_iff_of_uniqueBestArm hbest).mpr ⟨x₂, hx₂, by simp [hx₂.symm, V.mean_zero]⟩⟩
    · exact ⟨⟨fun y ↦ if y = x₁ then -1 else V.mean y, by simp [hx₁.symm, V.mean_zero]⟩,
        (mem_altBandits_iff_of_uniqueBestArm hbest).mpr
          ⟨0, hx₁.symm, by simp [hx₁.symm, V.mean_zero]⟩⟩
  obtain ⟨r_exp, hr_exp, T₀, hinf_exp⟩ :=
    dummy_infDist_exp_decay_of_lower_bound π V q hp_min hε hlo
  let c_slope : ℝ := (1 - 2 * ε / gap) ^ 2 * (p_min / 2) * gaussianAltValue V ones
  have h12ε : 0 < 1 - 2 * ε / gap := sub_pos.mpr ((div_lt_one hgap).mpr h2ε)
  have hc_slope : 0 < c_slope := by positivity
  let thr0 : ℝ := bandThresholdInv K δ
  have hlog_div : Tendsto (fun t : ℕ ↦ 4 * Real.sqrt ((t : ℝ) + 2) / (t : ℝ)) atTop (𝓝 0) := by
    have hin : Tendsto (fun t : ℝ ↦ 1 / t + 2 / t ^ 2) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendsto_id (α := ℝ))).add
        ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))
    have h2 : Tendsto (fun t : ℝ ↦ 4 * Real.sqrt (1 / t + 2 / t ^ 2)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (4 : ℝ))).mul
        (Real.continuous_sqrt.continuousAt.tendsto.comp hin)
    have h3 : Tendsto (fun t : ℝ ↦ 4 * Real.sqrt (t + 2) / t) atTop (𝓝 0) :=
      h2.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ by
        have hsq : Real.sqrt (1 / t + 2 / t ^ 2) = Real.sqrt (t + 2) / t := by
          rw [show 1 / t + 2 / t ^ 2 = (t + 2) / t ^ 2 by field_simp [ht.ne'],
            Real.sqrt_div (by positivity), Real.sqrt_sq ht.le]
        rw [hsq, ← mul_div_assoc])
    exact h3.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hev_thr : ∀ᶠ t : ℕ in atTop,
      1 ≤ t ∧ T₀ ≤ t ∧ (K : ℝ) * (4 * Real.sqrt ((t : ℝ) + 2)) + thr0 < c_slope * (t : ℝ) := by
    have htend : Tendsto (fun t : ℕ ↦
        ((K : ℝ) * (4 * Real.sqrt ((t : ℝ) + 2)) + thr0) / (t : ℝ)) atTop (𝓝 0) := by
      have hdiv : Tendsto (fun t : ℕ ↦ thr0 / (t : ℝ)) atTop (𝓝 0) :=
        ((tendsto_const_nhds (x := thr0)).div_atTop (tendsto_id (α := ℝ))).comp
          (tendsto_natCast_atTop_atTop (R := ℝ))
      simpa [add_div, mul_div_assoc] using
        ((tendsto_const_nhds (x := (K : ℝ))).mul hlog_div).add hdiv
    filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop T₀,
      htend.eventually (gt_mem_nhds hc_slope)] with t ht1 htT₀ hdiv
    exact ⟨ht1, htT₀, (div_lt_iff₀ (Nat.cast_pos.mpr (by omega))).mp hdiv⟩
  have hbd : ∀ᶠ t : ℕ in atTop,
      μ.real {ω | π.stopIdx ω = ⊤} ≤
        2 * (K : ℝ) * Real.exp (-r_exp * (t : ℝ)) + (K : ℝ) * Real.exp (-c₁ * (t : ℝ)) := by
    filter_upwards [hev_thr] with t ⟨ht1, htT₀, hlt_slope⟩
    let B : Set (Iic t → StepCoord K ℝ 𝒵) :=
      {h | π.notStoppedBefore t h ∧ π.stopRule t (alicePrefix t h) = false}
    have hB_meas : MeasurableSet B := (π.measurableSet_notStoppedBefore t).inter
      (((π.stopRule_measurable t).comp (measurable_alicePrefix t)) (measurableSet_singleton false))
    have hsub_top : {ω : ℕ → StepCoord K ℝ 𝒵 | π.stopIdx ω = ⊤} ⊆ frestrictLe t ⁻¹' B := by
      intro ω htop
      refine ⟨(π.notStoppedBefore_frestrictLe_iff t ω).mpr
        (by rw [Set.mem_ofPred_eq] at htop; simp [htop]), ?_⟩
      by_contra htf
      have hle : π.stopIdx ω ≤ (t : WithTop ℕ) :=
        (π.stopIdx_le_iff (n := t) (ω := ω)).mpr ⟨t, le_rfl, Bool.eq_true_of_not_eq_false htf⟩
      rw [Set.mem_ofPred_eq] at htop; rw [htop] at hle; simp at hle
    have heq_dummy : μ.real (frestrictLe t ⁻¹' B) = μ₀.real (frestrictLe t ⁻¹' B) := by
      rw [Measure.real_def, Measure.real_def]
      exact congrArg ENNReal.toReal (trajLaw_eq_dummyPolicy_of_le_stopIdx π V.armLaw q hB_meas
        fun _ h ↦ h.1)
    have hsub_bad : frestrictLe t ⁻¹' B ⊆
        {ω | ε < V.infDist (empBandit t (aliceHist t ω))} ∪
          ⋃ x ∈ Finset.univ.erase (0 : Fin (K + 1)),
            {ω | (armCount x (t + 1) ω : ℝ) < p_min * (t : ℝ) / 2} := by
      intro ω hω; by_contra hnot
      simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop, not_or, not_exists,
        not_and] at hnot
      have hinf : V.infDist (empBandit t (aliceHist t ω)) ≤ ε := not_lt.mp hnot.1
      have hcnt : ∀ x ≠ (0 : Fin (K + 1)), p_min * (t : ℝ) / 2 ≤ (armCount x (t + 1) ω : ℝ) :=
        fun x hx0 ↦ not_lt.mp (hnot.2 x (Finset.mem_erase.mpr ⟨hx0, Finset.mem_univ x⟩))
      have hbest_emp : UniqueBestArm (empBandit t (aliceHist t ω)) x₁ :=
        uniqueBestArm_of_infDist_lt hK (hinf.trans_lt (by change ε < gap / 2; linarith))
      let T : Fin (K + 1) → ℝ≥0 := fun x ↦ (armCount x (t + 1) ω : ℝ≥0)
      have h1 : (p_min * (t : ℝ) / 2) * gaussianAltValue V ones ≤ gaussianAltValue V T := by
        rw [gaussianAltValue_def (w := T)]; refine le_csInf (hne_alt.image _) ?_
        rintro _ ⟨V', hV', rfl⟩
        have hle : gaussianAltValue V ones ≤ ∑ x ∈ Finset.univ.erase 0,
            (ones x : ℝ) * (klDiv (V.armLaw x) (V'.armLaw x)).toReal := by
          rw [gaussianAltValue_def]
          exact csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; positivity⟩ ⟨V', hV', rfl⟩
        refine ((mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq (by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm)).trans
          (Finset.sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg)
        simpa [ones, (Finset.mem_erase.mp hx).1, T] using hcnt x (Finset.mem_erase.mp hx).1
      have h2 : (1 - 2 * ε / gap) ^ 2 * gaussianAltValue V T ≤
          gaussianAltValue (empBandit t (aliceHist t ω)) T :=
        mul_gaussianAltValue_le_of_infDist_le hK hbest hε.le h2ε hinf T
      have hcont_ge : c_slope * (t : ℝ) ≤ contAltValue (empBandit t (aliceHist t ω)) T := by
        rw [contAltValue_eq_gaussianAltValue_of_uniqueBestArm hbest_emp]
        calc c_slope * (t : ℝ) =
              (1 - 2 * ε / gap) ^ 2 * ((p_min * (t : ℝ) / 2) * gaussianAltValue V ones) := by
              dsimp [c_slope]; ring
          _ ≤ (1 - 2 * ε / gap) ^ 2 * gaussianAltValue V T :=
              mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
          _ ≤ gaussianAltValue (empBandit t (aliceHist t ω)) T := h2
      have hstop_f : π.stopRule t (aliceHist t ω) = false := hω.2
      dsimp only [π] at hstop_f
      rw [witnessPolicy_stopRule, decide_eq_false_iff_not, not_lt, empActivePulls_aliceHist,
        banditStopThreshold_def, ← banditLogTerm_def] at hstop_f
      simp only [empPulls_aliceHist] at hstop_f
      have hthr_le : (K : ℝ) * banditLogTerm (activePulls (t + 1) ω) + thr0 ≤
          (K : ℝ) * (4 * Real.sqrt ((t : ℝ) + 2)) + thr0 := by
        have hm2 : banditLogTerm (t + 1) ≤ 4 * Real.sqrt ((t : ℝ) + 2) := by
          rw [banditLogTerm_of_ne_zero (Nat.succ_ne_zero t)]; push_cast
          have htR : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr ht1
          have hlog1 : Real.log (((t : ℝ) + 1) * ((t : ℝ) + 2)) ≤ 2 * Real.log ((t : ℝ) + 2) :=
            (Real.log_le_log (by positivity) (by nlinarith :
              ((t : ℝ) + 1) * ((t : ℝ) + 2) ≤ ((t : ℝ) + 2) ^ (2 : ℕ))).trans_eq
              (by rw [Real.log_pow]; ring)
          have hrt_pos : 0 < Real.sqrt ((t : ℝ) + 2) := Real.sqrt_pos.mpr (by positivity)
          have hlog2 : Real.log ((t : ℝ) + 2) ≤ 2 * Real.sqrt ((t : ℝ) + 2) := by
            calc Real.log ((t : ℝ) + 2) = Real.log (Real.sqrt ((t : ℝ) + 2) ^ (2 : ℕ)) := by
                  rw [Real.sq_sqrt (by positivity)]
              _ = 2 * Real.log (Real.sqrt ((t : ℝ) + 2)) := by rw [Real.log_pow]; ring
              _ ≤ 2 * (Real.sqrt ((t : ℝ) + 2) - 1) :=
                  mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hrt_pos) (by norm_num)
              _ ≤ 2 * Real.sqrt ((t : ℝ) + 2) := by linarith
          rw [show ((t : ℝ) + 1) ^ 2 + ((t : ℝ) + 1) = ((t : ℝ) + 1) * ((t : ℝ) + 2) by ring]
          linarith
        have hact_le : activePulls (t + 1) ω ≤ t + 1 := by
          rw [activePulls_def]
          exact (Finset.sum_le_sum (g := fun _ ↦ 1) fun _ _ ↦ by
            split_ifs <;> omega).trans_eq (by simp)
        exact add_le_add (mul_le_mul_of_nonneg_left
          ((banditLogTerm_monotone hact_le).trans hm2) (Nat.cast_nonneg K)) le_rfl
      change contAltValue (empBandit t (aliceHist t ω)) T ≤ _ at hstop_f
      linarith
    have hsum_cnt : μ₀.real (⋃ x ∈ Finset.univ.erase (0 : Fin (K + 1)),
        {ω | (armCount x (t + 1) ω : ℝ) < p_min * (t : ℝ) / 2}) ≤
        (K : ℝ) * Real.exp (-c₁ * (t : ℝ)) :=
      (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum
        (g := fun _ ↦ Real.exp (-c₁ * (t : ℝ))) fun x hx ↦
          dummy_armCount_lt_exp_decay_of_lower_bound π V q hp_min hlo t
            (Finset.mem_erase.mp hx).1).trans_eq
        (by rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul]))
    refine (measureReal_mono hsub_top (measure_ne_top _ _)).trans ?_
    rw [heq_dummy]
    exact (measureReal_mono hsub_bad (measure_ne_top _ _)).trans
      ((measureReal_union_le _ _).trans (add_le_add (hinf_exp t htT₀) hsum_cnt))
  have htend_rhs : Tendsto (fun t : ℕ ↦
      2 * (K : ℝ) * Real.exp (-r_exp * (t : ℝ)) + (K : ℝ) * Real.exp (-c₁ * (t : ℝ)))
      atTop (𝓝 0) := by
    have h_exp (c : ℝ) (hc' : 0 < c) :
        Tendsto (fun t : ℕ ↦ Real.exp (-c * (t : ℝ))) atTop (𝓝 0) :=
      (Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg (neg_lt_zero.mpr hc')).mpr
        tendsto_id)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa using
      ((h_exp r_exp hr_exp).const_mul (2 * (K : ℝ))).add ((h_exp c₁ hc₁).const_mul (K : ℝ))
  exact le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds htend_rhs hbd) measureReal_nonneg

lemma witnessPolicy_errProbP2_le {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (hK : 1 ≤ K) (V : GaussianBandit K) {x₁ : Fin (K + 1)} (hbest : UniqueBestArm V x₁)
    (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (q x)]
    {c_α : ℝ} (hc : 0 < c_α) {δ : ℝ} (hδ0 : 0 < δ) :
    errProbP2 (witnessPolicy hK c_α δ) V q ≤ δ := by
  by_cases hδ1 : 1 ≤ δ
  · exact (errProbP2_le_one _ _ _).trans hδ1
  have hδ_le1 : δ ≤ 1 := (lt_of_not_ge hδ1).le
  let π := witnessPolicy hK c_α δ
  rw [errProbP2_def]
  have hsub_union : {ω : ℕ → StepCoord K ℝ 𝒵 | π.stopIdx ω = ⊤ ∨ π.terminalDecision ω ∉
        bestArmSet V} ⊆
      {ω | π.stopIdx ω = ⊤} ∪
        {ω | π.stopIdx ω ≠ ⊤ ∧ π.terminalDecision ω ∉ bestArmSet V} := by
    intro ω hω; rcases hω with h | h
    · exact Or.inl h
    · by_cases htop : π.stopIdx ω = ⊤ <;> [exact Or.inl htop; exact Or.inr ⟨htop, h⟩]
  have htop_zero := witnessPolicy_stopIdx_lt_top_ae hK V hbest q hc δ
  let E_kl : Set (ℕ → StepCoord K ℝ 𝒵) :=
    {ω | ∃ r : ℕ, (K : ℝ) * banditLogTerm (activePulls (r + 1) ω) + bandThresholdInv K δ ≤
      ∑ x ∈ Finset.univ.erase (0 : Fin (K + 1)),
        (armCount x (r + 1) ω : ℝ) * (trajEmpMean x (r + 1) ω - V.mean x) ^ 2 / 2}
  have hsub_kl : {ω : ℕ → StepCoord K ℝ 𝒵 |
      π.stopIdx ω ≠ ⊤ ∧ π.terminalDecision ω ∉ bestArmSet V} ⊆ E_kl := by
    rintro ω ⟨htop, hdec⟩
    lift π.stopIdx ω to ℕ using htop with r hr
    obtain ⟨k, hkr, hk⟩ := (π.stopIdx_le_iff (n := r) (ω := ω)).mp hr.symm.le
    have hrk : r ≤ k := WithTop.coe_le_coe.mp
      (hr ▸ (by rw [π.stopIdx_def]; exact sInf_le ⟨k, hk, rfl⟩))
    have hrule : π.stopRule r (aliceHist r ω) = true := (le_antisymm hkr hrk) ▸ hk
    let Vhat : GaussianBandit K := empBandit r (aliceHist r ω)
    let T : Fin (K + 1) → ℝ≥0 := fun x ↦ (armCount x (r + 1) ω : ℝ≥0)
    have hthr_lt : banditStopThreshold K δ (activePulls (r + 1) ω) < contAltValue Vhat T := by
      dsimp only [π] at hrule
      rw [witnessPolicy_stopRule, decide_eq_true_eq, empActivePulls_aliceHist] at hrule
      simpa [empPulls_aliceHist, Vhat, T] using hrule
    have hcont_pos : 0 < contAltValue Vhat T :=
      (lt_of_lt_of_le (lt_of_lt_of_le (Nat.cast_pos.mpr hK) (le_bandThresholdInv K hδ0))
        (bandThresholdInv_le_banditStopThreshold K δ _)).trans hthr_lt
    have hex_best : ∃ y : Fin (K + 1), UniqueBestArm Vhat y := by
      by_contra hnot
      rw [contAltValue_eq_zero_of_not_uniqueBestArm hnot] at hcont_pos; exact lt_irrefl 0 hcont_pos
    obtain ⟨y, hy⟩ := hex_best
    have hy_eq : π.terminalDecision ω = y := by
      rw [Policy.terminalDecision_def, stoppedValue_of_eq hr.symm]
      dsimp only [π]; rw [witnessPolicy_decision]; exact empBestArm_eq_of_uniqueBestArm hy
    have hValt : V ∈ altBandits Vhat := by
      rw [altBandits_def, Set.mem_ofPred_eq, bestArmSet_eq_singleton_of_uniqueBestArm hy,
        Set.disjoint_singleton_left]
      rwa [← hy_eq]
    have hbdd : BddBelow ((fun U : GaussianBandit K ↦
        ∑ x ∈ Finset.univ.erase 0, (T x : ℝ) * (klDiv (Vhat.armLaw x) (U.armLaw x)).toReal) ''
          altBandits Vhat) := ⟨0, by
      rintro _ ⟨U, _, rfl⟩
      exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (T x).coe_nonneg ENNReal.toReal_nonneg⟩
    have hkl_sum : contAltValue Vhat T ≤ ∑ x ∈ Finset.univ.erase (0 : Fin (K + 1)),
        (armCount x (r + 1) ω : ℝ) * (trajEmpMean x (r + 1) ω - V.mean x) ^ 2 / 2 := by
      rw [contAltValue_eq_gaussianAltValue_of_uniqueBestArm hy, gaussianAltValue_def]
      refine (csInf_le hbdd ⟨V, hValt, rfl⟩).trans_eq (Finset.sum_congr rfl fun x hx ↦ ?_)
      have hx0 := (Finset.mem_erase.mp hx).1
      rw [GaussianBandit.armLaw_def, GaussianBandit.armLaw_def,
        toReal_klDiv_gaussianReal_same_var _ _ one_ne_zero, NNReal.coe_one, mul_one,
        NNReal.coe_natCast, empBandit_mean, witness_empMean_aliceHist_of_ne_zero hx0, mul_div_assoc]
    have hstop_eq : banditStopThreshold K δ (activePulls (r + 1) ω) =
        (K : ℝ) * banditLogTerm (activePulls (r + 1) ω) + bandThresholdInv K δ := by
      rw [banditStopThreshold_def, ← banditLogTerm_def]
    exact ⟨r, (hstop_eq ▸ hthr_lt.le).trans hkl_sum⟩
  exact (measureReal_mono hsub_union (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans (by
      rw [htop_zero, zero_add]
      exact (measureReal_mono hsub_kl (measure_ne_top _ _)).trans
        (trajLaw_exists_round_gaussian_kl_sum_ge_le hK π V q hδ0 hδ_le1)))

end WitnessPolicy

section WitnessCovertness

private lemma witnessArmDist_mix_eq {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (hK : 1 ≤ K) (q : Fin (K + 1) → Measure 𝒵) (c_α δ : ℝ) :
    (∑ x : Fin (K + 1), (((witnessArmDist K c_α δ) {x}).toNNReal) • q x) =
      (1 - witnessAlpha c_α δ) • q 0 +
        witnessAlpha c_α δ • nonNullMix (witnessUnifWeights K) q := by
  let α := witnessAlpha c_α δ
  let w := witnessUnifWeights K
  let μ := witnessArmDist K c_α δ
  have hα1 : α ≤ 1 := NNReal.coe_le_coe.mp ((witnessAlpha_le_half c_α δ).trans (by norm_num))
  have hw0 : w 0 = 0 := (witnessUnifWeights_isNonNullWeights hK).1
  have hcoe (x : Fin (K + 1)) : (μ {x}).toNNReal = if x = 0 then 1 - α else α * w x := by
    apply NNReal.coe_injective
    have h1 : ((μ {x}).toNNReal : ℝ) = μ.real {x} := rfl
    rw [h1, witnessArmDist_real_singleton hK]
    by_cases hx : x = 0 <;> simp [hx, α, w, NNReal.coe_sub hα1]
  rw [Finset.sum_congr rfl fun x _ ↦ by rw [hcoe x], ← Finset.add_sum_erase Finset.univ
    (fun x : Fin (K + 1) ↦ (if x = 0 then 1 - α else α * w x) • q x) (Finset.mem_univ 0)]
  simp only [↓reduceIte, nonNullMix_def, Finset.smul_sum, smul_smul]; congr 1
  rw [← Finset.add_sum_erase Finset.univ (fun x : Fin (K + 1) ↦ (α * w x) • q x)
      (Finset.mem_univ 0), hw0, mul_zero, zero_smul, zero_add]
  exact Finset.sum_congr rfl fun x hx ↦ by simp only [Finset.mem_erase.mp hx |>.1, ↓reduceIte]

lemma witnessPolicy_klDiv_zLaw_le {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (hK : 1 ≤ K) (V : GaussianBandit K) (q : Fin (K + 1) → Measure 𝒵)
    [∀ x, IsProbabilityMeasure (q x)] (hχ : ∀ x ≠ 0, chiSqDiv (q x) (q 0) ≠ ∞)
    (c_α δ : ℝ) (N : ℕ) :
    let α := witnessAlpha c_α δ
    let C_step := (α : ℝ) ^ 2 / (2 * (1 - (α : ℝ))) *
      (chiSqDiv (nonNullMix (witnessUnifWeights K) q) (q 0)).toReal
    klDiv (zLaw (witnessPolicy hK c_α δ) V.armLaw q N) (nullProdZ (q 0) N) ≤
      ENNReal.ofReal ((N : ℝ) * C_step) := by
  let α := witnessAlpha c_α δ
  let w := witnessUnifWeights K
  let C_step : ℝ := (α : ℝ) ^ 2 / (2 * (1 - (α : ℝ))) *
    (chiSqDiv (nonNullMix w q) (q 0)).toReal
  have hα_lt1 : α < 1 := NNReal.coe_lt_coe.mp ((witnessAlpha_le_half c_α δ).trans_lt (by norm_num))
  have h1α : 0 < 1 - (α : ℝ) := sub_pos.mpr hα_lt1
  have hC_nn : 0 ≤ C_step :=
    mul_nonneg (div_nonneg (sq_nonneg _) (by positivity)) ENNReal.toReal_nonneg
  have : IsProbabilityMeasure (nonNullMix w q) :=
    (witnessUnifWeights_isNonNullWeights hK).isProbabilityMeasure q
  have hmix_le : klDiv ((1 - α) • q 0 + α • nonNullMix w q) (q 0) ≤ ENNReal.ofReal C_step :=
    klDiv_mix_le hα_lt1 (chiSqDiv_nonNullMix_ne_top hχ w)
  let π := witnessPolicy hK c_α δ
  let μ := trajLaw π V.armLaw q
  cases N with
  | zero =>
    have h0 : zLaw π V.armLaw q 0 = nullProdZ (q 0) 0 := by
      rw [nullProdZ_def]
      refine (Measure.pi_eq fun s _ ↦ ?_).symm
      have hu : ∀ (ν₀ : Measure (Fin 0 → 𝒵)), IsProbabilityMeasure ν₀ →
          ν₀ (Set.univ.pi s) = 1 := fun ν₀ _ ↦ by
        rw [show Set.univ.pi s = Set.univ from by ext z; simp, measure_univ]
      rw [hu (zLaw π V.armLaw q 0) inferInstance]; simp
    rw [h0, klDiv_self]; exact zero_le
  | succ m =>
    induction m with
    | zero =>
      let e : (Fin 1 → 𝒵) ≃ᵐ 𝒵 := MeasurableEquiv.funUnique (Fin 1) 𝒵
      have he_z : (zLaw π V.armLaw q 1).map e = (1 - α) • q 0 + α • nonNullMix w q := by
        change (zLaw π V.armLaw q 1).map (Function.eval 0) = _
        rw [zLaw_eval_eq_sum_action_prob π V.armLaw q (0 : Fin 1)]
        simp_rw [Fin.val_zero, trajLaw_action_prob_eq_init]
        rw [witnessPolicy_initCtrl]; exact witnessArmDist_mix_eq hK q c_α δ
      have he_null : (nullProdZ (q 0) 1).map e = q 0 := by
        change (nullProdZ (q 0) 1).map (Function.eval 0) = q 0
        exact (measurePreserving_eval (fun _ : Fin 1 ↦ q 0) 0).map_eq
      change klDiv (zLaw π V.armLaw q 1) (nullProdZ (q 0) 1) ≤ ENNReal.ofReal ((1 : ℕ) * C_step)
      rw [Nat.cast_one, one_mul, ← klDiv_map_equiv _ _ e, he_z, he_null]; exact hmix_le
    | succ r ih =>
      have hprob : IsProbabilityMeasure (μ.map (frestrictLe r)) :=
        (Measure.isProbabilityMeasure_map_iff (measurable_frestrictLe r).aemeasurable).mpr
          inferInstance
      have hB_bd (h : Iic r → StepCoord K ℝ 𝒵) :
          klDiv (∑ x : Fin (K + 1),
            (((π.effectiveCtrl r (alicePrefix r h)) {x}).toNNReal) • q x) (q 0) ≤
            ENNReal.ofReal C_step := by
        by_cases hs' : π.hasStopped r (alicePrefix r h) = true
        · rw [π.effectiveCtrl_apply_of_hasStopped hs']
          have hsum0 : (∑ x : Fin (K + 1),
              (((Measure.dirac (0 : Fin (K + 1))) {x}).toNNReal) • q x) = q 0 := by
            rw [Finset.sum_eq_single 0 (fun x _ hx ↦ by
                rw [Measure.dirac_apply' _ (measurableSet_singleton x),
                  Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hx.symm)]; simp)
              (fun hm ↦ absurd (Finset.mem_univ 0) hm)]; simp
          rw [hsum0, klDiv_self]; exact zero_le
        · have hsf : π.hasStopped r (alicePrefix r h) = false := Bool.eq_false_iff.mpr hs'
          rw [π.effectiveCtrl_apply_of_not_hasStopped hsf, witnessPolicy_ctrlStep,
            witnessArmDist_mix_eq hK q c_α δ]
          exact hmix_le
      have hstep := klDiv_zLaw_succ_le π V.armLaw q r (fun _ ↦ C_step) (fun _ ↦ hC_nn)
        (integrable_const C_step) hB_bd
      have hint : ∫ _ : Iic r → StepCoord K ℝ 𝒵, C_step ∂(μ.map (frestrictLe r)) = C_step := by
        rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
      rw [hint] at hstep
      refine (hstep.trans (add_le_add ih le_rfl)).trans_eq ?_
      rw [← ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) hC_nn) hC_nn]
      congr 1; push_cast; ring

end WitnessCovertness

section WitnessConcentration

lemma witness_armCount_lower_freedman {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (hK : 1 ≤ K) (V : GaussianBandit K) (q : Fin (K + 1) → Measure 𝒵)
    [∀ x, IsProbabilityMeasure (q x)] {c_α s' : ℝ} (hc : 0 < c_α) (hs' : 0 < s') (δ : ℝ)
    (t : ℕ) (ht : 1 ≤ t) (x : Fin (K + 1)) (hx : x ≠ 0) :
    let p_x := (witnessAlpha c_α δ : ℝ) * (witnessUnifWeights K x : ℝ)
    (trajLaw (witnessPolicy hK c_α δ).dummyPolicy V.armLaw q).real
        {ω | (armCount x (t + 1) ω : ℝ) < (1 - s') * p_x * (t : ℝ)} ≤
      Real.exp (-(s' ^ 2 / (2 * (1 + 2 * s' / 3))) * p_x * (t : ℝ)) := by
  intro p_x
  let π := witnessPolicy hK c_α δ
  have hp_x : 0 < p_x :=
    mul_pos (witnessAlpha_pos hc δ) (NNReal.coe_pos.mpr (witnessUnifWeights_pos hK hx))
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hv : 0 < p_x * (t : ℝ) := mul_pos hp_x ht_pos
  have hctrl (k : ℕ) (h : Iic k → Fin (K + 1) × ℝ) :
      (π.dummyPolicy.effectiveCtrl k h).real {x} = p_x := by
    rw [Policy.effectiveCtrl_dummyPolicy, witnessPolicy_ctrlStep,
      witnessArmDist_real_singleton hK, ite_eq_right_iff.mpr (absurd · hx)]
  let f : Fin (K + 1) × ℝ → ℝ := fun s ↦ if s.1 = x then 1 else 0
  have hf_meas : Measurable f :=
    Measurable.ite (measurable_fst (measurableSet_singleton x)) measurable_const measurable_const
  have hE a : (∫ y, f (a, y) ∂(V.armLaw a) = if a = x then 1 else 0) ∧
      (∫ y, f (a, y) ^ 2 ∂(V.armLaw a) = if a = x then 1 else 0) :=
    ⟨by dsimp [f]; split_ifs <;> simp, by dsimp [f]; split_ifs <;> simp⟩
  have hsum_ctrl (k : ℕ) (ω : ℕ → StepCoord K ℝ 𝒵) : ∑ a : Fin (K + 1),
      (π.dummyPolicy.effectiveCtrl k (aliceHist k ω)).real {a} * (if a = x then (1 : ℝ) else 0) =
      p_x := by
    rw [Finset.sum_eq_single x (fun a _ ha ↦ by simp [ha]) (by simp)]
    simp only [↓reduceIte, mul_one]; exact hctrl k (aliceHist k ω)
  refine (gatedStep_freedman_ge_le π.dummyPolicy V.armLaw q f hf_meas zero_le_one
    (fun _ ↦ ae_of_all _ fun _ ↦ by dsimp [f]; split_ifs <;> norm_num)
    (fun _ _ ↦ 1) (fun _ ↦ measurable_const) (fun _ _ ↦ ⟨zero_le_one, le_rfl⟩) t
    (S := {ω | (armCount x (t + 1) ω : ℝ) < (1 - s') * p_x * (t : ℝ)})
    (v := p_x * (t : ℝ)) (δ := s' * (p_x * (t : ℝ))) (by positivity) hv
    (fun ω ↦ by
      simp_rw [one_mul, fun a ↦ (hE a).2, hsum_ctrl]
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm])
    (ae_of_all _ fun ω hω ↦ by
      simp_rw [one_mul, fun a ↦ (hE a).1, hsum_ctrl, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm (t : ℝ) p_x]
      rw [Set.mem_ofPred_eq, armCount_def, Finset.sum_range_succ'] at hω
      push_cast at hω
      have h0_nn : (0 : ℝ) ≤ if (ω 0).1 = x then 1 else 0 := by split_ifs <;> norm_num
      change _ ≤ p_x * (t : ℝ) - ∑ k ∈ Finset.range t, if (ω (k + 1)).1 = x then (1 : ℝ) else 0
      linarith)).trans (Real.exp_le_exp.mpr ?_)
  have heq : -(s' * (p_x * (t : ℝ))) ^ 2 /
      (2 * (p_x * (t : ℝ) + 2 * 1 * (s' * (p_x * (t : ℝ))) / 3)) =
      -(s' ^ 2 / (2 * (1 + 2 * s' / 3))) * p_x * (t : ℝ) := by
    field_simp [hp_x.ne', ht_pos.ne']
  rw [heq]

lemma witness_armCount_upper_freedman {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (hK : 1 ≤ K) (V : GaussianBandit K) (q : Fin (K + 1) → Measure 𝒵)
    [∀ x, IsProbabilityMeasure (q x)] {c_α s' : ℝ} (hc : 0 < c_α) (hs' : 0 < s') (δ : ℝ)
    (T : ℕ) (hT : 1 ≤ T) (x : Fin (K + 1)) (hx : x ≠ 0) :
    let p_x := (witnessAlpha c_α δ : ℝ) * (witnessUnifWeights K x : ℝ)
    (trajLaw (witnessPolicy hK c_α δ) V.armLaw q).real
        {ω | 1 + (1 + s') * p_x * (T : ℝ) < (armCount x (T + 1) ω : ℝ)} ≤
      Real.exp (-(s' ^ 2 / (2 * (1 + 2 * s' / 3))) * p_x * (T : ℝ)) := by
  intro p_x
  let π := witnessPolicy hK c_α δ
  have hp_x : 0 < p_x :=
    mul_pos (witnessAlpha_pos hc δ) (NNReal.coe_pos.mpr (witnessUnifWeights_pos hK hx))
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hv : 0 < p_x * (T : ℝ) := mul_pos hp_x hT_pos
  have hctrl_le (k : ℕ) (h : Iic k → Fin (K + 1) × ℝ) :
      (π.effectiveCtrl k h).real {x} ≤ p_x := by
    by_cases hst : π.hasStopped k h = true
    · rw [π.effectiveCtrl_apply_of_hasStopped hst, Measure.real_def,
        Measure.dirac_apply' _ (measurableSet_singleton x),
        Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hx.symm)]
      simp [hp_x.le]
    · have hsf : π.hasStopped k h = false := Bool.eq_false_iff.mpr hst
      rw [π.effectiveCtrl_apply_of_not_hasStopped hsf, witnessPolicy_ctrlStep,
        witnessArmDist_real_singleton hK, ite_eq_right_iff.mpr (absurd · hx)]
  let f : Fin (K + 1) × ℝ → ℝ := fun s ↦ if s.1 = x then -1 else 0
  have hf_meas : Measurable f :=
    Measurable.ite (measurable_fst (measurableSet_singleton x)) measurable_const measurable_const
  have hE a : (∫ y, f (a, y) ∂(V.armLaw a) = if a = x then -1 else 0) ∧
      (∫ y, f (a, y) ^ 2 ∂(V.armLaw a) = if a = x then 1 else 0) :=
    ⟨by dsimp [f]; split_ifs <;> simp, by dsimp [f]; split_ifs <;> simp⟩
  have hsum_ctrl1 (k : ℕ) (ω : ℕ → StepCoord K ℝ 𝒵) : ∑ a : Fin (K + 1),
      (π.effectiveCtrl k (aliceHist k ω)).real {a} * (if a = x then (1 : ℝ) else 0) =
      (π.effectiveCtrl k (aliceHist k ω)).real {x} := by
    rw [Finset.sum_eq_single x (fun a _ ha ↦ by simp [ha]) (by simp)]; simp
  have hsum_ctrl_neg (k : ℕ) (ω : ℕ → StepCoord K ℝ 𝒵) : ∑ a : Fin (K + 1),
      (π.effectiveCtrl k (aliceHist k ω)).real {a} * (if a = x then (-1 : ℝ) else 0) =
      -(π.effectiveCtrl k (aliceHist k ω)).real {x} := by
    rw [Finset.sum_eq_single x (fun a _ ha ↦ by simp [ha]) (by simp)]; simp
  refine (gatedStep_freedman_ge_le π V.armLaw q f hf_meas zero_le_one
    (fun _ ↦ ae_of_all _ fun _ ↦ by dsimp [f]; split_ifs <;> norm_num)
    (fun _ _ ↦ 1) (fun _ ↦ measurable_const) (fun _ _ ↦ ⟨zero_le_one, le_rfl⟩) T
    (S := {ω | 1 + (1 + s') * p_x * (T : ℝ) < (armCount x (T + 1) ω : ℝ)})
    (v := p_x * (T : ℝ)) (δ := s' * (p_x * (T : ℝ))) (by positivity) hv
    (fun ω ↦ by
      simp_rw [one_mul, fun a ↦ (hE a).2, hsum_ctrl1]
      exact (Finset.sum_le_sum (g := fun _ ↦ p_x) fun k _ ↦
        hctrl_le k (aliceHist k ω)).trans_eq (by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]))
    (ae_of_all _ fun ω hω ↦ by
      simp_rw [one_mul, fun a ↦ (hE a).1, hsum_ctrl_neg, Finset.sum_sub_distrib]
      have h_le : ∑ k ∈ Finset.range T, (π.effectiveCtrl k (aliceHist k ω)).real {x} ≤
          p_x * (T : ℝ) :=
        (Finset.sum_le_sum (g := fun _ ↦ p_x) fun k _ ↦
          hctrl_le k (aliceHist k ω)).trans_eq (by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm])
      rw [Set.mem_ofPred_eq, armCount_def, Finset.sum_range_succ'] at hω
      push_cast at hω
      have h0_le : (if (ω 0).1 = x then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
      have hf_eq : ∀ k, f ((ω (k + 1)).1, (ω (k + 1)).2.1) =
          -(if (ω (k + 1)).1 = x then (1 : ℝ) else 0) := fun k ↦ by
        dsimp [f]; split_ifs <;> ring
      simp_rw [hf_eq, Finset.sum_neg_distrib]
      linarith)).trans (Real.exp_le_exp.mpr ?_)
  have heq : -(s' * (p_x * (T : ℝ))) ^ 2 /
      (2 * (p_x * (T : ℝ) + 2 * 1 * (s' * (p_x * (T : ℝ))) / 3)) =
      -(s' ^ 2 / (2 * (1 + 2 * s' / 3))) * p_x * (T : ℝ) := by
    field_simp [hp_x.ne', hT_pos.ne']
  rw [heq]

lemma witness_anytime_dev_le {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (V : GaussianBandit K) (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (q x)]
    (π : Policy K ℝ (Fin (K + 1))) (x : Fin (K + 1)) (M : ℕ) {δ' : ℝ} (hδ' : 0 < δ') :
    (trajLaw π V.armLaw q).real
        {ω | ∃ r < M, 1 ≤ armCount x (r + 1) ω ∧
          -Real.log δ' + Real.log ((M : ℝ) * ((M : ℝ) + 1)) ≤
            (armCount x (r + 1) ω : ℝ) / 2 * (trajEmpMean x (r + 1) ω - V.mean x) ^ 2} ≤ δ' := by
  let E : Set (ℕ → StepCoord K ℝ 𝒵) :=
    {ω | ∃ r < M, 1 ≤ armCount x (r + 1) ω ∧
      -Real.log δ' + Real.log ((M : ℝ) * ((M : ℝ) + 1)) ≤
        (armCount x (r + 1) ω : ℝ) / 2 * (trajEmpMean x (r + 1) ω - V.mean x) ^ 2}
  have hE_meas : MeasurableSet E := by
    rw [show E = ⋃ r ∈ Finset.range M,
        ({ω : ℕ → StepCoord K ℝ 𝒵 | 1 ≤ armCount x (r + 1) ω} ∩
          {ω | -Real.log δ' + Real.log ((M : ℝ) * ((M : ℝ) + 1)) ≤
            (armCount x (r + 1) ω : ℝ) / 2 * (trajEmpMean x (r + 1) ω - V.mean x) ^ 2}) from by
      ext ω
      simp only [E, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_range,
        exists_prop]]
    exact Finset.measurableSet_biUnion _ fun r _ ↦
      ((measurable_armCount x (r + 1)) (measurableSet_Ici)).inter
        (measurableSet_le measurable_const
          ((((measurable_from_top : Measurable (Nat.cast : ℕ → ℝ)).comp
            (measurable_armCount x (r + 1))).div_const 2).mul
              (((measurable_trajEmpMean x (r + 1)).sub measurable_const).pow_const 2)))
  change (trajLaw π V.armLaw q).real E ≤ δ'
  rw [← map_simTraj_rewardTableMeasure, map_measureReal_apply (measurable_simTraj π) hE_meas]
  let curX : RewardTable K ℝ 𝒵 → ℕ → ℝ := fun w k ↦ w.1 (x, k)
  have hcurX_meas : Measurable curX := (measurable_pi_apply x).comp
    ((MeasurableEquiv.curry (Fin (K + 1)) ℕ ℝ).measurable.comp measurable_fst)
  have hmap_curX : (rewardTableMeasure V.armLaw q).map curX =
      Measure.infinitePi (fun _ : ℕ ↦ V.armLaw x) := by
    rw [show curX = Function.eval x ∘ (MeasurableEquiv.curry (Fin (K + 1)) ℕ ℝ ∘ Prod.fst) from
        rfl, ← Measure.map_map (measurable_pi_apply x)
        ((MeasurableEquiv.curry _ _ _).measurable.comp measurable_fst),
      ← Measure.map_map (MeasurableEquiv.curry _ _ _).measurable measurable_fst,
      rewardTableMeasure_def, Measure.map_fst_prod, measure_univ, one_smul,
      Measure.infinitePi_map_curry (fun y _ ↦ V.armLaw y), Measure.infinitePi_map_eval _ x]
  let A_any : Set (ℕ → ℝ) := {seq | ∃ n : ℕ, 1 ≤ n ∧
    -Real.log δ' + Real.log ((n : ℝ) * ((n : ℝ) + 1)) ≤
      (n : ℝ) / 2 * ((∑ k ∈ Finset.range n, seq k) / (n : ℝ) - V.mean x) ^ 2}
  have hA_meas : MeasurableSet A_any := by
    rw [show A_any = ⋃ (n : ℕ), ⋃ (_ : 1 ≤ n), {seq : ℕ → ℝ | -Real.log δ' +
        Real.log ((n : ℝ) * ((n : ℝ) + 1)) ≤ (n : ℝ) / 2 *
          ((∑ k ∈ Finset.range n, seq k) / (n : ℝ) - V.mean x) ^ 2} by ext; simp [A_any]]
    exact MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦ measurableSet_le
      measurable_const (measurable_const.mul ((((Finset.measurable_sum (Finset.range n)
        fun k _ ↦ measurable_pi_apply k).div_const _).sub measurable_const).pow_const 2))
  have hsub : simTraj π ⁻¹' E ⊆ curX ⁻¹' A_any := by
    rintro w ⟨r, hrM, hm1, hdev⟩
    let m : ℕ := armCount x (r + 1) (simTraj π w)
    have hm_le : m ≤ M := by
      have hle_r : m ≤ r + 1 := by
        dsimp [m]; rw [armCount_def]
        exact (Finset.sum_le_sum (g := fun _ ↦ 1) fun _ _ ↦ by
          split_ifs <;> omega).trans_eq (by simp)
      omega
    have hmR : (m : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hm_le
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    have hmean_eq : trajEmpMean x (r + 1) (simTraj π w) =
        (∑ k ∈ Finset.range m, curX w k) / (m : ℝ) := by
      rw [trajEmpMean_def, ite_eq_right_iff.mpr (by change m = 0 → _; omega),
        sum_simTraj_obs_eq_sum_table]
    have hlog_m : Real.log ((m : ℝ) * ((m : ℝ) + 1)) ≤ Real.log ((M : ℝ) * ((M : ℝ) + 1)) :=
      Real.log_le_log (by positivity) (by nlinarith)
    exact ⟨m, hm1, by linarith [hmean_eq ▸ hdev]⟩
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ?_
  rw [← map_measureReal_apply hcurX_meas hA_meas, hmap_curX]
  exact gaussian_anytime_mean_bound (TauCeti.Probability.iIndepFun_eval_infinitePi _)
    (fun k ↦ (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ V.armLaw x) k).hasLaw) hδ'

private lemma witness_trajEmpMean_dev_at_t_le {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (V : GaussianBandit K) (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (q x)]
    (π : Policy K ℝ (Fin (K + 1))) (x : Fin (K + 1)) (t : ℕ) {m_min ε δ' : ℝ}
    (hm_min : 1 ≤ m_min) (hε : 0 < ε) (hδ' : 0 < δ')
    (hlog : -Real.log δ' + Real.log (((t : ℝ) + 1) * ((t : ℝ) + 2)) ≤ (m_min / 2) * ε ^ 2) :
    (trajLaw π V.armLaw q).real
        {ω | m_min ≤ (armCount x (t + 1) ω : ℝ) ∧ ε < |trajEmpMean x (t + 1) ω - V.mean x|} ≤
      δ' := by
  have hsub : {ω : ℕ → StepCoord K ℝ 𝒵 |
        m_min ≤ (armCount x (t + 1) ω : ℝ) ∧ ε < |trajEmpMean x (t + 1) ω - V.mean x|} ⊆
      {ω | ∃ r < t + 1, 1 ≤ armCount x (r + 1) ω ∧
        -Real.log δ' + Real.log (((t + 1 : ℕ) : ℝ) * (((t + 1 : ℕ) : ℝ) + 1)) ≤
          (armCount x (r + 1) ω : ℝ) / 2 * (trajEmpMean x (r + 1) ω - V.mean x) ^ 2} := by
    rintro ω ⟨hm_ge, hdev⟩
    refine ⟨t, Nat.lt_succ_self t,
      by exact_mod_cast (by linarith : (1 : ℝ) ≤ (armCount x (t + 1) ω : ℝ)), ?_⟩
    push_cast
    have hsq : ε ^ 2 ≤ (trajEmpMean x (t + 1) ω - V.mean x) ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_pos hε]; exact hdev.le)
    rw [show ((t : ℝ) + 1) * ((t : ℝ) + 1 + 1) = ((t : ℝ) + 1) * ((t : ℝ) + 2) by ring]
    exact hlog.trans ((mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hm_ge (by norm_num))
      (sq_nonneg ε)).trans (mul_le_mul_of_nonneg_left hsq (by positivity)))
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans
    (witness_anytime_dev_le V q π x (t + 1) hδ')

private lemma witness_tail_good_event_false {K : ℕ} {𝒵 : Type*}
    (hK : 1 ≤ K) (V : GaussianBandit K) {x₁ : Fin (K + 1)} (hbest : UniqueBestArm V x₁)
    {c_α s δ : ℝ} (hc : 0 < c_α) (hs0 : 0 < s) (hs1 : s < 1) (hL_pos : 0 < |Real.log δ|)
    (hα_eq : (witnessAlpha c_α δ : ℝ) = c_α / |Real.log δ|)
    (hthr : bandThresholdInv K δ ≤ (1 + s / 8) * |Real.log δ|)
    {t : ℕ} {t' : ℕ} (ht'_succ : t' + 1 = t) (ht_ge : (1 + s) * (|Real.log δ| ^ 2 /
      (c_α * gaussianAltValue V (witnessUnifWeights K))) ≤ (t : ℝ))
    (hband_log : (K : ℝ) * banditLogTerm t ≤ (s / 8) * ((1 - 2 *
      min (armGap hK V x₁ / 4) ((s / 16) * armGap hK V x₁ / 2) / armGap hK V x₁) ^ 2 *
        (1 - s / 16) * (witnessAlpha c_α δ : ℝ) *
          gaussianAltValue V (witnessUnifWeights K) * (t : ℝ)))
    (ω : ℕ → StepCoord K ℝ 𝒵)
    (hstopRule : (witnessPolicy hK c_α δ).stopRule t' (aliceHist t' ω) = false)
    (hcnt_ge : ∀ x ≠ (0 : Fin (K + 1)),
      (1 - s / 16) * ((witnessAlpha c_α δ : ℝ) / (K : ℝ)) * (t : ℝ) ≤ (armCount x t ω : ℝ))
    (hdev_le : ∀ x ≠ (0 : Fin (K + 1)), |trajEmpMean x t ω - V.mean x| ≤
      min (armGap hK V x₁ / 4) ((s / 16) * armGap hK V x₁ / 2)) : False := by
  let w := witnessUnifWeights K
  let g_V := gaussianAltValue V w
  have hg_V : 0 < g_V := gaussianAltValue_pos hK hbest
    fun x hx ↦ NNReal.coe_pos.mpr (witnessUnifWeights_pos hK hx)
  have hne_alt : (altBandits V).Nonempty := by
    rcases eq_or_ne x₁ 0 with rfl | hx₁
    · let x₂ : Fin (K + 1) := ⟨1, by omega⟩
      have hx₂ : x₂ ≠ 0 := fun h ↦ absurd (congrArg Fin.val h) (by simp [x₂])
      exact ⟨⟨fun y ↦ if y = x₂ then 1 else V.mean y, by simp [hx₂.symm, V.mean_zero]⟩,
        (mem_altBandits_iff_of_uniqueBestArm hbest).mpr ⟨x₂, hx₂, by simp [hx₂.symm, V.mean_zero]⟩⟩
    · exact ⟨⟨fun y ↦ if y = x₁ then -1 else V.mean y, by simp [hx₁.symm, V.mean_zero]⟩,
        (mem_altBandits_iff_of_uniqueBestArm hbest).mpr
          ⟨0, hx₁.symm, by simp [hx₁.symm, V.mean_zero]⟩⟩
  let gap : ℝ := armGap hK V x₁
  have hgap : 0 < gap := armGap_pos hK hbest
  let s' : ℝ := s / 16
  have hs'_nn : 0 ≤ 1 - s' := by dsimp [s']; linarith
  let ε₀ : ℝ := min (gap / 4) (s' * gap / 2)
  have hε₀ : 0 < ε₀ := lt_min (by positivity) (by positivity)
  have h2ε₀ : 2 * ε₀ < gap := by linarith [min_le_left (gap / 4) (s' * gap / 2)]
  have hfac_ge : 1 + s / 2 ≤ (1 - 2 * ε₀ / gap) ^ 2 * (1 - s') * (1 + s) := by
    have h1 : 1 - s' ≤ 1 - 2 * ε₀ / gap := by
      have : 2 * ε₀ ≤ s' * gap := by linarith [min_le_right (gap / 4) (s' * gap / 2)]
      linarith [(div_le_iff₀ hgap).mpr this]
    have h2 : 1 - 2 * s' ≤ (1 - 2 * ε₀ / gap) ^ 2 :=
      (by nlinarith [sq_nonneg s'] : 1 - 2 * s' ≤ (1 - s') ^ 2).trans
        (pow_le_pow_left₀ hs'_nn h1 2)
    have h3 : 1 + s / 2 ≤ (1 - 2 * s') * (1 - s') * (1 + s) := by
      dsimp [s']; nlinarith [sq_nonneg s]
    exact h3.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hs'_nn)
      (by linarith))
  have hinf_le : V.infDist (empBandit t' (aliceHist t' ω)) ≤ ε₀ := by
    rw [GaussianBandit.infDist_def, Finset.sup'_le_iff]; intro x _
    rcases eq_or_ne x 0 with rfl | hx0
    · simp [V.mean_zero, empBandit_mean, empMean_zero, hε₀.le]
    · rw [empBandit_mean, witness_empMean_aliceHist_of_ne_zero hx0, ht'_succ, abs_sub_comm]
      exact hdev_le x hx0
  have hbest_emp : UniqueBestArm (empBandit t' (aliceHist t' ω)) x₁ :=
    uniqueBestArm_of_infDist_lt hK (hinf_le.trans_lt (by change ε₀ < gap / 2; linarith))
  let T : Fin (K + 1) → ℝ≥0 := fun x ↦ (armCount x t ω : ℝ≥0)
  have hα_pos : 0 < (witnessAlpha c_α δ : ℝ) := witnessAlpha_pos hc δ
  have h1 : ((1 - s') * (witnessAlpha c_α δ : ℝ) * (t : ℝ)) * g_V ≤ gaussianAltValue V T := by
    rw [gaussianAltValue_def (w := T)]; refine le_csInf (hne_alt.image _) ?_
    rintro _ ⟨V', hV', rfl⟩
    have hle : g_V ≤ ∑ x ∈ Finset.univ.erase 0,
        (w x : ℝ) * (klDiv (V.armLaw x) (V'.armLaw x)).toReal := by
      dsimp [g_V, w]
      rw [gaussianAltValue_def]
      exact csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; positivity⟩ ⟨V', hV', rfl⟩
    have hcoeff_nn : 0 ≤ (1 - s') * (witnessAlpha c_α δ : ℝ) * (t : ℝ) :=
      mul_nonneg (mul_nonneg hs'_nn hα_pos.le) (Nat.cast_nonneg t)
    refine ((mul_le_mul_of_nonneg_left hle hcoeff_nn).trans_eq (by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm)).trans
      (Finset.sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg)
    have hx0 := (Finset.mem_erase.mp hx).1
    have hm_eq : (1 - s') * (witnessAlpha c_α δ : ℝ) * (t : ℝ) * (w x : ℝ) =
        (1 - s') * ((witnessAlpha c_α δ : ℝ) / (K : ℝ)) * (t : ℝ) := by
      dsimp [w]; simp [witnessUnifWeights, hx0]; ring
    exact hm_eq.le.trans (hcnt_ge x hx0)
  have h2 : (1 - 2 * ε₀ / gap) ^ 2 * gaussianAltValue V T ≤
      gaussianAltValue (empBandit t' (aliceHist t' ω)) T :=
    mul_gaussianAltValue_le_of_infDist_le hK hbest hε₀.le h2ε₀ hinf_le T
  have hcont_ge : (1 - 2 * ε₀ / gap) ^ 2 * (1 - s') * (witnessAlpha c_α δ : ℝ) * g_V *
      (t : ℝ) ≤ contAltValue (empBandit t' (aliceHist t' ω)) T := by
    rw [contAltValue_eq_gaussianAltValue_of_uniqueBestArm hbest_emp]
    calc (1 - 2 * ε₀ / gap) ^ 2 * (1 - s') * (witnessAlpha c_α δ : ℝ) * g_V * (t : ℝ)
        = (1 - 2 * ε₀ / gap) ^ 2 * (((1 - s') * (witnessAlpha c_α δ : ℝ) * (t : ℝ)) * g_V) := by
          ring
      _ ≤ (1 - 2 * ε₀ / gap) ^ 2 * gaussianAltValue V T :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ ≤ gaussianAltValue (empBandit t' (aliceHist t' ω)) T := h2
  rw [witnessPolicy_stopRule, decide_eq_false_iff_not, not_lt, empActivePulls_aliceHist,
    banditStopThreshold_def, ← banditLogTerm_def, ht'_succ] at hstopRule
  have hpull_eq : (fun x : Fin (K + 1) ↦ (empPulls x t' (aliceHist t' ω) : ℝ≥0)) = T := by
    ext x; simp [empPulls_aliceHist, ht'_succ, T]
  rw [hpull_eq] at hstopRule
  have hact_le : activePulls t ω ≤ t := by
    rw [activePulls_def]
    exact (Finset.sum_le_sum (g := fun _ ↦ 1) fun _ _ ↦ by split_ifs <;> omega).trans_eq (by simp)
  have hlog_m : (K : ℝ) * banditLogTerm (activePulls t ω) ≤
      (K : ℝ) * banditLogTerm t :=
    mul_le_mul_of_nonneg_left (banditLogTerm_monotone hact_le) (Nat.cast_nonneg K)
  have hαt_ge : |Real.log δ| / g_V * (1 + s) ≤ (witnessAlpha c_α δ : ℝ) * (t : ℝ) := by
    rw [hα_eq]
    calc |Real.log δ| / g_V * (1 + s) = (c_α / |Real.log δ|) * ((1 + s) *
            (|Real.log δ| ^ 2 / (c_α * g_V))) := by
          field_simp [hc.ne', hL_pos.ne', hg_V.ne']
      _ ≤ (c_α / |Real.log δ|) * (t : ℝ) :=
          mul_le_mul_of_nonneg_left ht_ge (by positivity)
  have hprod_pos : 0 ≤ (1 - 2 * ε₀ / gap) ^ 2 * (1 - s') * g_V :=
    mul_nonneg (mul_nonneg (sq_nonneg _) hs'_nn) hg_V.le
  have hmain_ge : (1 + s / 2) * |Real.log δ| ≤
      (1 - 2 * ε₀ / gap) ^ 2 * (1 - s') * (witnessAlpha c_α δ : ℝ) * g_V * (t : ℝ) := by
    have hstep1 : (1 + s / 2) * |Real.log δ| ≤
        ((1 - 2 * ε₀ / gap) ^ 2 * (1 - s') * g_V) * (|Real.log δ| / g_V * (1 + s)) := by
      calc (1 + s / 2) * |Real.log δ|
          ≤ ((1 - 2 * ε₀ / gap) ^ 2 * (1 - s') * (1 + s)) * |Real.log δ| :=
            mul_le_mul_of_nonneg_right hfac_ge hL_pos.le
        _ = ((1 - 2 * ε₀ / gap) ^ 2 * (1 - s') * g_V) * (|Real.log δ| / g_V * (1 + s)) := by
            field_simp [hg_V.ne']
    exact hstep1.trans
      ((mul_le_mul_of_nonneg_left hαt_ge hprod_pos).trans_eq (by ring))
  let P_tot : ℝ :=
    (1 - 2 * ε₀ / gap) ^ 2 * (1 - s') * (witnessAlpha c_α δ : ℝ) * g_V * (t : ℝ)
  have hband_log' : (K : ℝ) * banditLogTerm t ≤ (s / 8) * P_tot :=
    hband_log
  have hthr_diff : (s / 8) * P_tot + (1 - s / 8) * P_tot = P_tot := by ring
  have hlt_log : bandThresholdInv K δ < (1 - s / 8) * P_tot := by
    have hstrict : 1 + s / 8 < (1 - s / 8) * (1 + s / 2) := by
      have hs4 : 0 < s * (4 - s) := mul_pos hs0 (by linarith)
      nlinarith
    have h1s : (1 + s / 8) * |Real.log δ| < (1 - s / 8) * ((1 + s / 2) * |Real.log δ|) :=
      (mul_lt_mul_of_pos_right hstrict hL_pos).trans_eq (by ring)
    have h2s : (1 - s / 8) * ((1 + s / 2) * |Real.log δ|) ≤ (1 - s / 8) * P_tot :=
      mul_le_mul_of_nonneg_left hmain_ge (by linarith)
    exact hthr.trans_lt (h1s.trans_le h2s)
  have hsum_lt : (K : ℝ) * banditLogTerm (activePulls t ω) + bandThresholdInv K δ < P_tot :=
    (add_lt_add_of_le_of_lt (hlog_m.trans hband_log') hlt_log).trans_eq hthr_diff
  change contAltValue (empBandit t' (aliceHist t' ω)) T ≤
    (K : ℝ) * banditLogTerm (activePulls t ω) + bandThresholdInv K δ at hstopRule
  exact not_le_of_gt (hsum_lt.trans_le hcont_ge) hstopRule

lemma witnessPolicy_tail_bound {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (hK : 1 ≤ K) (V : GaussianBandit K) {x₁ : Fin (K + 1)} (hbest : UniqueBestArm V x₁)
    (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (q x)]
    {c_α s : ℝ} (hc : 0 < c_α) (hs0 : 0 < s) (hs1 : s < 1) :
    let g_V := gaussianAltValue V (witnessUnifWeights K)
    ∃ c_tail : ℝ, 0 < c_tail ∧ ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ t : ℕ,
      (1 + s) * (|Real.log δ| ^ 2 / (c_α * g_V)) ≤ (t : ℝ) →
      (trajLaw (witnessPolicy hK c_α δ) V.armLaw q).real {ω | (t : WithTop ℕ) <
        (witnessPolicy hK c_α δ).stopTime ω} ≤
        2 * (K : ℝ) * Real.exp (-c_tail * (witnessAlpha c_α δ : ℝ) * (t : ℝ)) := by
  intro g_V
  let w := witnessUnifWeights K
  have hg_V : 0 < g_V := gaussianAltValue_pos hK hbest
    fun x hx ↦ NNReal.coe_pos.mpr (witnessUnifWeights_pos hK hx)
  let gap : ℝ := armGap hK V x₁; have hgap : 0 < gap := armGap_pos hK hbest
  let s' : ℝ := s / 16
  let s'' : ℝ := s' / 2
  have hs'0 : 0 < s' := by positivity
  have hs''0 : 0 < s'' := by positivity
  have h1s' : 0 < 1 - s' := by dsimp [s']; linarith
  let ε₀ : ℝ := min (gap / 4) (s' * gap / 2)
  have hε₀ : 0 < ε₀ := lt_min (by positivity) (by positivity)
  have h2ε₀ : 2 * ε₀ < gap := by linarith [min_le_left (gap / 4) (s' * gap / 2)]
  have hfac_ge : 1 + s / 2 ≤ (1 - 2 * ε₀ / gap) ^ 2 * (1 - s') * (1 + s) := by
    have h1 : 1 - s' ≤ 1 - 2 * ε₀ / gap := by
      have : 2 * ε₀ ≤ s' * gap := by linarith [min_le_right (gap / 4) (s' * gap / 2)]
      linarith [(div_le_iff₀ hgap).mpr this]
    have h2 : 1 - 2 * s' ≤ (1 - 2 * ε₀ / gap) ^ 2 :=
      (by nlinarith [sq_nonneg s'] : 1 - 2 * s' ≤ (1 - s') ^ 2).trans
        (pow_le_pow_left₀ h1s'.le h1 2)
    have h3 : 1 + s / 2 ≤ (1 - 2 * s') * (1 - s') * (1 + s) := by
      dsimp [s']; nlinarith [sq_nonneg s]
    exact h3.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 h1s'.le)
      (by linarith))
  let c_arm : ℝ := (s'' ^ 2 / (2 * (1 + 2 * s'' / 3))) / (2 * (K : ℝ))
  let c_dev : ℝ := ((1 - s') / (K : ℝ)) * ε₀ ^ 2 / 4
  have hc_dev : 0 < c_dev := by positivity
  let c_tail : ℝ := min c_arm c_dev
  have hc_tail : 0 < c_tail := lt_min (by positivity) hc_dev
  refine ⟨c_tail, hc_tail, ?_⟩
  let c_cut : ℝ := (s / 16) * g_V
  have hc_cut : 0 < c_cut := by positivity
  have hthr_ev : ∀ᶠ δ : ℝ in 𝓝[>] 0, bandThresholdInv K δ ≤ (1 + s / 8) * |Real.log δ| := by
    filter_upwards [tendsto_abs_log_nhdsGT_zero''.eventually (eventually_gt_atTop (0 : ℝ)),
      (tendsto_bandThresholdInv_div_neg_log hK).eventually
        (Iio_mem_nhds (by linarith : (1 : ℝ) < 1 + s / 8)),
      Ioo_mem_nhdsGT zero_lt_one] with δ hL_pos hrat hδ01
    have habs : |Real.log δ| = -Real.log δ := abs_of_neg (Real.log_neg hδ01.1 hδ01.2)
    rw [habs] at hL_pos ⊢; exact ((div_lt_iff₀ hL_pos).mp hrat).le
  have hrpow_lim : Tendsto (fun L : ℝ ↦ 16 * (K : ℝ) * L / (c_α * ((1 + s) * L ^ 2 / (c_α * g_V)) ^
      (3 / 4 : ℝ))) atTop (𝓝 0) := by
    have hpow : Tendsto (fun L : ℝ ↦
        (16 * (K : ℝ) / (c_α * ((1 + s) / (c_α * g_V)) ^ (3 / 4 : ℝ))) * L ^ (-(1 / 2 : ℝ)))
        atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _
    refine hpow.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun L hL ↦ ?_)
    have hdiv : ((1 + s) * L ^ 2 / (c_α * g_V)) ^ (3 / 4 : ℝ) =
        ((1 + s) / (c_α * g_V)) ^ (3 / 4 : ℝ) * L ^ ((2 : ℕ) * (3 / 4 : ℝ)) := by
      rw [show (1 + s) * L ^ 2 / (c_α * g_V) = ((1 + s) / (c_α * g_V)) * L ^ 2 by ring,
        Real.mul_rpow (by positivity) (sq_nonneg L), ← Real.rpow_natCast L 2,
        ← Real.rpow_mul hL.le]
    have h12 : L / L ^ ((2 : ℕ) * (3 / 4 : ℝ)) = L ^ (-(1 / 2 : ℝ)) := by
      calc L / L ^ ((2 : ℕ) * (3 / 4 : ℝ))
          = L ^ (1 : ℝ) / L ^ ((2 : ℕ) * (3 / 4 : ℝ)) := by rw [Real.rpow_one]
        _ = L ^ ((1 : ℝ) - (2 : ℕ) * (3 / 4 : ℝ)) := (Real.rpow_sub hL _ _).symm
        _ = L ^ (-(1 / 2 : ℝ)) := by congr 1; norm_num
    dsimp only; rw [← h12, hdiv]; ring
  have hL_mmin : Tendsto (fun δ : ℝ ↦ ((1 - s') / (K : ℝ)) * (witnessAlpha c_α δ : ℝ) *
      ((1 + s) * |Real.log δ| ^ 2 / (c_α * g_V))) (𝓝[>] 0) atTop := by
    have hlin : Tendsto (fun L : ℝ ↦ (((1 - s') / (K : ℝ)) * (1 + s) / g_V) * L) atTop atTop :=
      tendsto_id.const_mul_atTop (by positivity)
    refine (hlin.comp tendsto_abs_log_nhdsGT_zero'').congr'
      ((witnessAlpha_eventually_eq hc).and (tendsto_abs_log_nhdsGT_zero''.eventually
        (eventually_gt_atTop (0 : ℝ))) |>.mono fun δ ⟨hα, hL⟩ ↦ ?_)
    simp only [Function.comp_apply, hα]; field_simp [hc.ne', hL.ne', hg_V.ne']
  let T_min : ℝ := max 2 (2 / s')
  have hT_min : 2 ≤ T_min := le_max_left 2 (2 / s')
  have hlog_ev : ∀ᶠ δ : ℝ in 𝓝[>] 0,
      T_min ≤ |Real.log δ| ^ 2 / (c_α * g_V) ∧
      1 ≤ ((1 - s') / (K : ℝ)) * (witnessAlpha c_α δ : ℝ) *
        ((1 + s) * |Real.log δ| ^ 2 / (c_α * g_V)) ∧
      16 * (K : ℝ) * |Real.log δ| / (c_α * ((1 + s) * |Real.log δ| ^ 2 / (c_α * g_V)) ^
        (3 / 4 : ℝ)) ≤ min c_cut c_dev := by
    filter_upwards [((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
        tendsto_abs_log_nhdsGT_zero'').eventually (eventually_ge_atTop (T_min * (c_α * g_V))),
      hL_mmin.eventually (eventually_ge_atTop (1 : ℝ)),
      (hrpow_lim.comp tendsto_abs_log_nhdsGT_zero'').eventually
        (Iic_mem_nhds (lt_min hc_cut hc_dev))] with δ hL2 hm1 hrp
    exact ⟨(le_div_iff₀ (by positivity)).mpr hL2, hm1, hrp⟩
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one, witnessAlpha_eventually_eq hc, hthr_ev, hlog_ev]
    with δ hδ01 hα_eq hthr ⟨hτ_min, hm_ge1, hlog_bd⟩ t ht_ge
  have hL_pos : 0 < |Real.log δ| := abs_pos.mpr (Real.log_neg hδ01.1 hδ01.2).ne
  have ht_Tmin : T_min ≤ (t : ℝ) :=
    hτ_min.trans ((le_mul_of_one_le_left (by positivity) (by linarith)).trans ht_ge)
  have ht2 : 2 ≤ t := by
    have : (2 : ℝ) ≤ (t : ℝ) := hT_min.trans ht_Tmin
    exact_mod_cast this
  have ht1 : 1 ≤ t := by omega
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht1
  let t' : ℕ := t - 1
  have ht'_succ : t' + 1 = t := Nat.sub_add_cancel ht1
  have ht'1 : 1 ≤ t' := by omega
  have ht'_pos : (0 : ℝ) < (t' : ℝ) := Nat.cast_pos.mpr ht'1
  have ht'_half : (t : ℝ) / 2 ≤ (t' : ℝ) := by
    have h1 : (t' : ℝ) + 1 = (t : ℝ) := by exact_mod_cast ht'_succ
    have h2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht2
    linarith
  have ht'_ratio : (1 - s' / 2) * (t : ℝ) ≤ (t' : ℝ) := by
    have h1 : (t' : ℝ) + 1 = (t : ℝ) := by exact_mod_cast ht'_succ
    have h2 : 2 / s' ≤ (t : ℝ) := (le_max_right 2 (2 / s')).trans ht_Tmin
    have h3 : 1 ≤ (s' / 2) * (t : ℝ) := by
      have := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ s' / 2)
      rwa [show s' / 2 * (2 / s') = 1 by field_simp [hs'0.ne']] at this
    linarith
  let π := witnessPolicy hK c_α δ
  let μ := trajLaw π V.armLaw q
  let μ₀ := trajLaw π.dummyPolicy V.armLaw q
  have hα_pos : 0 < (witnessAlpha c_α δ : ℝ) := witnessAlpha_pos hc δ
  have hlog_t_le : Real.log (((t : ℝ) + 1) * ((t : ℝ) + 2)) ≤ 16 * (t : ℝ) ^ (1 / 4 : ℝ) := by
    have hlog1 : Real.log (((t : ℝ) + 1) * ((t : ℝ) + 2)) ≤ 2 * Real.log ((t : ℝ) + 2) :=
      (Real.log_le_log (by positivity) (by nlinarith :
        ((t : ℝ) + 1) * ((t : ℝ) + 2) ≤ ((t : ℝ) + 2) ^ (2 : ℕ))).trans_eq
        (by rw [Real.log_pow]; ring)
    have hpow4 : (t : ℝ) + 2 = (((t : ℝ) + 2) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) := by
      rw [← Real.rpow_natCast (((t : ℝ) + 2) ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul (by positivity)]
      norm_num
    have hlog2 : Real.log ((t : ℝ) + 2) ≤ 4 * ((t : ℝ) + 2) ^ (1 / 4 : ℝ) := by
      nth_rw 1 [hpow4]
      rw [Real.log_pow]; push_cast
      linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (by positivity : 0 < (t : ℝ) + 2)
        (1 / 4 : ℝ))]
    have ht2_le : ((t : ℝ) + 2) ^ (1 / 4 : ℝ) ≤ 2 * (t : ℝ) ^ (1 / 4 : ℝ) := by
      have h16eq : (16 : ℝ) ^ (1 / 4 : ℝ) = 2 := by
        rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num,
          ← Real.rpow_natCast (2 : ℝ) 4, ← Real.rpow_mul (by norm_num)]
        norm_num
      calc ((t : ℝ) + 2) ^ (1 / 4 : ℝ) ≤ (16 * (t : ℝ)) ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
        _ = (16 : ℝ) ^ (1 / 4 : ℝ) * (t : ℝ) ^ (1 / 4 : ℝ) :=
            Real.mul_rpow (by norm_num) ht_pos.le
        _ = 2 * (t : ℝ) ^ (1 / 4 : ℝ) := by rw [h16eq]
    linarith
  have hlog_rpow : 16 * (K : ℝ) * (t : ℝ) ^ (1 / 4 : ℝ) ≤
      (min c_cut c_dev) * ((witnessAlpha c_α δ : ℝ) * (t : ℝ)) := by
    have ht_ge' : (1 + s) * |Real.log δ| ^ 2 / (c_α * g_V) ≤ (t : ℝ) := by
      simpa [mul_div_assoc] using ht_ge
    have h1 : ((1 + s) * |Real.log δ| ^ 2 / (c_α * g_V)) ^ (3 / 4 : ℝ) ≤ (t : ℝ) ^ (3 / 4 : ℝ) :=
      Real.rpow_le_rpow (by positivity) ht_ge' (by norm_num)
    have ht_split : (t : ℝ) = (t : ℝ) ^ (1 / 4 : ℝ) * (t : ℝ) ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_add ht_pos]; norm_num
    rw [hα_eq, ← div_le_iff₀ (mul_pos (div_pos hc hL_pos) ht_pos)]
    calc 16 * (K : ℝ) * (t : ℝ) ^ (1 / 4 : ℝ) / (c_α / |Real.log δ| * (t : ℝ))
        = 16 * (K : ℝ) * (t : ℝ) ^ (1 / 4 : ℝ) /
            (c_α / |Real.log δ| * ((t : ℝ) ^ (1 / 4 : ℝ) * (t : ℝ) ^ (3 / 4 : ℝ))) := by
            rw [← ht_split]
      _ = 16 * (K : ℝ) * |Real.log δ| / (c_α * (t : ℝ) ^ (3 / 4 : ℝ)) := by
            field_simp [hc.ne', hL_pos.ne',
              (Real.rpow_pos_of_pos ht_pos (1 / 4 : ℝ)).ne',
              (Real.rpow_pos_of_pos ht_pos (3 / 4 : ℝ)).ne']
      _ ≤ 16 * (K : ℝ) * |Real.log δ| /
            (c_α * ((1 + s) * |Real.log δ| ^ 2 / (c_α * g_V)) ^ (3 / 4 : ℝ)) := by
            gcongr
      _ ≤ min c_cut c_dev := hlog_bd
  have hband_log : (K : ℝ) * banditLogTerm t ≤
      (s / 8) * ((1 - 2 * ε₀ / gap) ^ 2 * (1 - s') * (witnessAlpha c_α δ : ℝ) * g_V * (t : ℝ)) := by
    have hb1 : banditLogTerm t ≤ 16 * (t : ℝ) ^ (1 / 4 : ℝ) := by
      rw [banditLogTerm_of_ne_zero (by omega : t ≠ 0)]
      have hle_lt : Real.log ((t : ℝ) ^ 2 + (t : ℝ)) ≤ Real.log (((t : ℝ) + 1) * ((t : ℝ) + 2)) :=
        Real.log_le_log (by positivity) (by nlinarith)
      exact hle_lt.trans hlog_t_le
    have hK_le : (K : ℝ) * banditLogTerm t ≤ c_cut * ((witnessAlpha c_α δ : ℝ) * (t : ℝ)) :=
      ((mul_le_mul_of_nonneg_left hb1 (Nat.cast_nonneg K)).trans_eq (by ring)).trans
        (hlog_rpow.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)))
    have hhalf_le : 1 / 2 ≤ (1 - 2 * ε₀ / gap) ^ 2 * (1 - s') := by
      have h1 : (1 / 2 : ℝ) * (1 + s) ≤ 1 + s / 2 := by linarith
      exact le_of_mul_le_mul_right (h1.trans hfac_ge) (by linarith : 0 < 1 + s)
    have hcut_le : c_cut ≤ (s / 8) * ((1 - 2 * ε₀ / gap) ^ 2 * (1 - s') * g_V) := by
      dsimp [c_cut]
      calc (s / 16) * g_V = (s / 8) * ((1 / 2) * g_V) := by ring
        _ ≤ (s / 8) * (((1 - 2 * ε₀ / gap) ^ 2 * (1 - s')) * g_V) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hhalf_le hg_V.le)
              (by positivity)
        _ = (s / 8) * ((1 - 2 * ε₀ / gap) ^ 2 * (1 - s') * g_V) := by ring
    exact hK_le.trans ((mul_le_mul_of_nonneg_right hcut_le (by positivity)).trans_eq (by ring))
  let m_min : ℝ := (1 - s') * ((witnessAlpha c_α δ : ℝ) / (K : ℝ)) * (t : ℝ)
  have hm_min_ge1 : 1 ≤ m_min := by
    have hm1' : 1 ≤ ((1 - s') / (K : ℝ)) * (witnessAlpha c_α δ : ℝ) *
        ((1 + s) * (|Real.log δ| ^ 2 / (c_α * g_V))) := by
      simpa [mul_div_assoc] using hm_ge1
    refine hm1'.trans ((mul_le_mul_of_nonneg_left ht_ge (by positivity)).trans_eq ?_)
    dsimp [m_min]; ring
  have hm_min_half : c_dev * (witnessAlpha c_α δ : ℝ) * (t : ℝ) = (m_min / 2) * ε₀ ^ 2 / 2 := by
    dsimp [m_min, c_dev]; ring
  have hlog_dev : -Real.log (Real.exp (-c_dev * (witnessAlpha c_α δ : ℝ) * (t : ℝ))) +
      Real.log (((t : ℝ) + 1) * ((t : ℝ) + 2)) ≤ (m_min / 2) * ε₀ ^ 2 := by
    rw [Real.log_exp]
    have hneg_eq : -(-c_dev * (witnessAlpha c_α δ : ℝ) * (t : ℝ)) = (m_min / 2) * ε₀ ^ 2 / 2 := by
      linarith [hm_min_half]
    have hlog_bd2 : Real.log (((t : ℝ) + 1) * ((t : ℝ) + 2)) ≤
        (m_min / 2) * ε₀ ^ 2 / 2 := by
      have hK1 : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr hK
      have h1 : Real.log (((t : ℝ) + 1) * ((t : ℝ) + 2)) ≤
          (K : ℝ) * (16 * (t : ℝ) ^ (1 / 4 : ℝ)) :=
        hlog_t_le.trans (le_mul_of_one_le_left (by positivity) hK1)
      have h2 : (K : ℝ) * (16 * (t : ℝ) ^ (1 / 4 : ℝ)) ≤
          c_dev * ((witnessAlpha c_α δ : ℝ) * (t : ℝ)) :=
        (by ring : (K : ℝ) * (16 * (t : ℝ) ^ (1 / 4 : ℝ)) =
          16 * (K : ℝ) * (t : ℝ) ^ (1 / 4 : ℝ)) ▸
          (hlog_rpow.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)))
      exact (h1.trans h2).trans_eq (by rw [← mul_assoc]; exact hm_min_half)
    linarith [hneg_eq, hlog_bd2]
  have hstop_eq : μ.real {ω | (t : WithTop ℕ) < π.stopTime ω} =
      μ₀.real {ω | (t : WithTop ℕ) ≤ π.stopIdx ω} := by
    have hpre : frestrictLe t ⁻¹' {h | π.notStoppedBefore t h} =
        {ω : ℕ → StepCoord K ℝ 𝒵 | (t : WithTop ℕ) ≤ π.stopIdx ω} := by
      ext ω; simp [π.notStoppedBefore_frestrictLe_iff]
    have hset : {ω : ℕ → StepCoord K ℝ 𝒵 | (t : WithTop ℕ) < π.stopTime ω} =
        {ω : ℕ → StepCoord K ℝ 𝒵 | (t : WithTop ℕ) ≤ π.stopIdx ω} := by
      ext ω; simp only [Set.mem_ofPred_eq, Policy.stopTime_gt_iff]
    rw [hset, ← hpre, Measure.real_def, Measure.real_def]
    exact congrArg ENNReal.toReal (trajLaw_eq_dummyPolicy_of_le_stopIdx π V.armLaw q
      (π.measurableSet_notStoppedBefore t) fun _ h ↦ h)
  let E_cnt : Set (ℕ → StepCoord K ℝ 𝒵) :=
    ⋃ x ∈ Finset.univ.erase (0 : Fin (K + 1)),
      {ω | (armCount x t ω : ℝ) < m_min}
  let E_dev : Set (ℕ → StepCoord K ℝ 𝒵) :=
    ⋃ x ∈ Finset.univ.erase (0 : Fin (K + 1)),
      {ω | m_min ≤ (armCount x t ω : ℝ) ∧ ε₀ < |trajEmpMean x t ω - V.mean x|}
  have hsub_bad : {ω : ℕ → StepCoord K ℝ 𝒵 | (t : WithTop ℕ) ≤ π.stopIdx ω} ⊆
      E_cnt ∪ E_dev := by
    intro ω hstop; by_contra hnot
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop, not_or, not_exists,
      not_and, E_cnt, E_dev] at hnot
    have hstop_f : π.stopRule t' (aliceHist t' ω) = false := by
      by_contra htf
      exact not_le_of_gt (WithTop.coe_lt_coe.mpr (by omega : t' < t))
        (le_trans hstop ((π.stopIdx_le_iff (n := t') (ω := ω)).mpr
          ⟨t', le_rfl, Bool.eq_true_of_not_eq_false htf⟩))
    have hcnt_ge : ∀ x ≠ (0 : Fin (K + 1)),
        (1 - s') * ((witnessAlpha c_α δ : ℝ) / (K : ℝ)) * (t : ℝ) ≤ (armCount x t ω : ℝ) :=
      fun x hx0 ↦ not_lt.mp (hnot.1 x (Finset.mem_erase.mpr ⟨hx0, Finset.mem_univ x⟩))
    have hdev_le : ∀ x ≠ (0 : Fin (K + 1)), |trajEmpMean x t ω - V.mean x| ≤ ε₀ :=
      fun x hx0 ↦ not_lt.mp (hnot.2 x (Finset.mem_erase.mpr ⟨hx0, Finset.mem_univ x⟩)
        (hcnt_ge x hx0))
    exact witness_tail_good_event_false hK V hbest hc hs0 hs1 hL_pos hα_eq hthr ht'_succ
      ht_ge hband_log ω hstop_f hcnt_ge hdev_le
  have h12_s : (1 - s') ≤ (1 - s'') * (1 - s' / 2) := by
    have hs'_sq : 0 ≤ s' ^ 2 / 4 := by positivity
    have heq : (1 - s'') * (1 - s' / 2) - (1 - s') = s' ^ 2 / 4 := by dsimp [s'']; ring
    linarith
  have hP_cnt : μ₀.real E_cnt ≤
      (K : ℝ) * Real.exp (-c_tail * (witnessAlpha c_α δ : ℝ) * (t : ℝ)) := by
    refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun x hx ↦ ?_).trans_eq
      (by rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul]))
    have hx0 := (Finset.mem_erase.mp hx).1
    have hw_x : (witnessUnifWeights K x : ℝ) = (K : ℝ)⁻¹ := by simp [witnessUnifWeights, hx0]
    have hm_t : m_min = (witnessAlpha c_α δ : ℝ) * (witnessUnifWeights K x : ℝ) *
        ((1 - s') * (t : ℝ)) := by
      dsimp [m_min]; rw [hw_x]; ring
    have h1 : (1 - s') * (t : ℝ) ≤ (1 - s'') * (t' : ℝ) := by
      have hs''_nn : 0 ≤ 1 - s'' := by dsimp [s'', s']; linarith
      exact (mul_le_mul_of_nonneg_right h12_s ht_pos.le).trans
        ((mul_assoc (1 - s'') (1 - s' / 2) (t : ℝ)).le.trans
          (mul_le_mul_of_nonneg_left ht'_ratio hs''_nn))
    have hmul_le : m_min ≤ (1 - s'') * ((witnessAlpha c_α δ : ℝ) * (witnessUnifWeights K x : ℝ)) *
        (t' : ℝ) := by
      have h2 := mul_le_mul_of_nonneg_left h1
        (mul_nonneg hα_pos.le (witnessUnifWeights K x).coe_nonneg)
      rw [← hm_t] at h2
      refine h2.trans_eq ?_; ring
    have hsub_cnt : {ω : ℕ → StepCoord K ℝ 𝒵 | (armCount x t ω : ℝ) < m_min} ⊆
        {ω | (armCount x (t' + 1) ω : ℝ) <
          (1 - s'') * ((witnessAlpha c_α δ : ℝ) * (witnessUnifWeights K x : ℝ)) * (t' : ℝ)} := by
      intro ω hω; rw [ht'_succ]; exact lt_of_lt_of_le hω hmul_le
    refine ((measureReal_mono hsub_cnt (measure_ne_top _ _)).trans
      (witness_armCount_lower_freedman hK V q hc hs''0 δ t' ht'1 x hx0)).trans
      (Real.exp_le_exp.mpr ?_)
    rw [hw_x]
    have hc_le : c_tail * (t : ℝ) ≤
        (s'' ^ 2 / (2 * (1 + 2 * s'' / 3))) * (K : ℝ)⁻¹ * (t' : ℝ) := by
      have h1' : c_tail * (t : ℝ) ≤ c_arm * (t : ℝ) :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) ht_pos.le
      have h2' : c_arm * (t : ℝ) =
          (s'' ^ 2 / (2 * (1 + 2 * s'' / 3))) * (K : ℝ)⁻¹ * ((t : ℝ) / 2) := by
        dsimp [c_arm]; ring
      exact (h1'.trans_eq h2').trans (mul_le_mul_of_nonneg_left ht'_half (by positivity))
    have h3' := neg_le_neg (mul_le_mul_of_nonneg_left hc_le hα_pos.le)
    exact (le_of_eq (by ring)).trans (h3'.trans_eq (by ring))
  have hlog_dev' : -Real.log (Real.exp (-c_dev * (witnessAlpha c_α δ : ℝ) * (t : ℝ))) +
      Real.log (((t' : ℝ) + 1) * ((t' : ℝ) + 2)) ≤ (m_min / 2) * ε₀ ^ 2 := by
    have ht'R : (t' : ℝ) + 1 = (t : ℝ) := by exact_mod_cast ht'_succ
    have hprod_le : ((t' : ℝ) + 1) * ((t' : ℝ) + 2) ≤ ((t : ℝ) + 1) * ((t : ℝ) + 2) := by
      have ht'2 : (t' : ℝ) + 2 = (t : ℝ) + 1 := by linarith
      rw [ht'R, ht'2]
      exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    have hlog_lt : Real.log (((t' : ℝ) + 1) * ((t' : ℝ) + 2)) ≤
        Real.log (((t : ℝ) + 1) * ((t : ℝ) + 2)) :=
      Real.log_le_log (by positivity) hprod_le
    exact (add_le_add le_rfl hlog_lt).trans hlog_dev
  have hP_dev : μ₀.real E_dev ≤
      (K : ℝ) * Real.exp (-c_tail * (witnessAlpha c_α δ : ℝ) * (t : ℝ)) := by
    refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun x hx ↦ ?_).trans_eq
      (by rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul]))
    have heq_dev : {ω : ℕ → StepCoord K ℝ 𝒵 |
        m_min ≤ (armCount x t ω : ℝ) ∧ ε₀ < |trajEmpMean x t ω - V.mean x|} =
        {ω | m_min ≤ (armCount x (t' + 1) ω : ℝ) ∧
          ε₀ < |trajEmpMean x (t' + 1) ω - V.mean x|} := by
      ext ω; simp [ht'_succ]
    rw [heq_dev]
    refine (witness_trajEmpMean_dev_at_t_le V q π.dummyPolicy x t' hm_min_ge1 hε₀ (Real.exp_pos _)
      hlog_dev').trans (Real.exp_le_exp.mpr ?_)
    have hle := neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right c_arm c_dev)
      (mul_nonneg hα_pos.le ht_pos.le))
    exact (le_of_eq (by ring)).trans (hle.trans_eq (by ring))
  rw [hstop_eq]
  exact (measureReal_mono hsub_bad (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans ((add_le_add hP_cnt hP_dev).trans_eq (by ring)))

end WitnessConcentration

end Papers.arxiv_2311_12176
