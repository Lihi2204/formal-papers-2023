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

public import Papers.arxiv_2311_12176.BanditStoppingAnalysis

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Probability.Independence.InfinitePi
import Papers.arxiv_2311_12176.LikelihoodRatioMartingale
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Process.StoppedValue

/-!
# Achievability of Problem (P2) and Theorem 3 for Covert Stochastic Bandits

Formalizes finite-time stopping, identification error probability `errProbP2 ≤ δ`, asymptotic
covertness `covertnessP2` (accounting for the regularization factor
`regAltNum ζ V w_V / gaussianAltValue V w_V`), and the optimal `(P2)` achievability bound
(Theorem 3 and Table 3 instantiation) of Chang–Bloch (`arXiv:2311.12176v1`), all under standard
Lean axioms.

## Main declarations

* `Papers.«arxiv-2311.12176».cTrackPolicy_stopIdx_lt_top_ae`: `stopIdx = ⊤` has trajectory
  measure `0`.
* `Papers.«arxiv-2311.12176».cTrackPolicy_errProbP2_le`,
  `Papers.«arxiv-2311.12176».cTrackPolicy_confidenceOk`: confidence bound `errProbP2 ≤ δ`.
* `Papers.«arxiv-2311.12176».cTrackPolicy_covertnessP2`: asymptotic covertness bound for
  `cTrackPolicy` with explicit regularization ratio.
* `Papers.«arxiv-2311.12176».p2OptValue_pos`,
  `Papers.«arxiv-2311.12176».isAchievableP2_of_lt`,
  `Papers.«arxiv-2311.12176».thm_main_result3`,
  `Papers.«arxiv-2311.12176».gaussianTable3_thm3`: Theorem 3 achievability and Table 3 instance.

## Source correspondence

* `\label{thm:main_result3}` (`(367)`): `p2OptValue_pos`, `isAchievableP2_of_lt`,
  `thm_main_result3`.
* Table 3 (`(394)–(404)`): `gaussianTable3_thm3`.
* Section 8.2 (`(1120)–(1250)`): `cTrackPolicy_stopIdx_lt_top_ae`, `cTrackPolicy_errProbP2_le`,
  `cTrackPolicy_covertnessP2`.
-/

public section

open Filter Finset Function InformationTheory MeasurableSpace MeasureTheory Preorder
  ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2311_12176

section EmpiricalAndConcentrationHelpers

private lemma empMean_aliceHist_of_ne_zero {K : ℕ} {𝒵 : Type*}
    {x : Fin (K + 1)} (hx : x ≠ 0) (t : ℕ) (ω : ℕ → StepCoord K ℝ 𝒵) :
    empMean x t (aliceHist t ω) = trajEmpMean x (t + 1) ω := by
  have h1 := histEmpMean_aliceHist x t ω
  rw [histEmpMean_def, histPulls_aliceHist] at h1
  rw [empMean_def, ite_eq_right_iff.mpr fun h ↦ absurd h hx, empPulls_aliceHist, ← h1,
    aliceHist_def, alicePrefix_def]

private lemma activePulls_le {K : ℕ} {𝒴 𝒵 : Type*} (n : ℕ) (ω : ℕ → StepCoord K 𝒴 𝒵) :
    activePulls n ω ≤ n := by
  rw [activePulls_def]
  exact (Finset.sum_le_sum (g := fun _ ↦ 1) fun _ _ ↦ by
    split_ifs <;> omega).trans_eq (by simp)

private lemma card_erase_zero_fin (K : ℕ) : (Finset.univ.erase (0 : Fin (K + 1))).card = K := by
  simp [Finset.card_erase_of_mem]

private lemma altBandits_nonempty_of_uniqueBestArm {K : ℕ} (hK : 1 ≤ K) {V : GaussianBandit K}
    {x₁ : Fin (K + 1)} (hbest : UniqueBestArm V x₁) : (altBandits V).Nonempty := by
  rcases eq_or_ne x₁ 0 with rfl | hx₁
  · let x₂ : Fin (K + 1) := ⟨1, by omega⟩
    have hx₂ : x₂ ≠ 0 := fun h ↦ absurd (congrArg Fin.val h) (by simp [x₂])
    exact ⟨⟨fun y ↦ if y = x₂ then 1 else V.mean y, by simp [hx₂.symm, V.mean_zero]⟩,
      (mem_altBandits_iff_of_uniqueBestArm hbest).mpr ⟨x₂, hx₂, by simp [hx₂.symm, V.mean_zero]⟩⟩
  · exact ⟨⟨fun y ↦ if y = x₁ then -1 else V.mean y, by simp [hx₁.symm, V.mean_zero]⟩,
      (mem_altBandits_iff_of_uniqueBestArm hbest).mpr
        ⟨0, hx₁.symm, by simp [hx₁.symm, V.mean_zero]⟩⟩

private lemma mul_gaussianAltValue_le_of_mul_le {K : ℕ} {V : GaussianBandit K}
    (hne : (altBandits V).Nonempty) {c : ℝ} (hc : 0 ≤ c) {w₁ w₂ : Fin (K + 1) → ℝ≥0}
    (hw : ∀ x ≠ 0, c * (w₁ x : ℝ) ≤ (w₂ x : ℝ)) :
    c * gaussianAltValue V w₁ ≤ gaussianAltValue V w₂ := by
  rw [gaussianAltValue_def (w := w₂)]
  refine le_csInf (hne.image _) ?_
  rintro _ ⟨V', hV', rfl⟩
  have hle : gaussianAltValue V w₁ ≤ ∑ x ∈ Finset.univ.erase (0 : Fin (K + 1)),
      (w₁ x : ℝ) * (klDiv (V.armLaw x) (V'.armLaw x)).toReal := by
    rw [gaussianAltValue_def]
    exact csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact Finset.sum_nonneg fun _ _ ↦ by positivity⟩
      ⟨V', hV', rfl⟩
  exact ((mul_le_mul_of_nonneg_left hle hc).trans_eq (by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm)).trans
    (Finset.sum_le_sum fun x hx ↦
      mul_le_mul_of_nonneg_right (hw x (Finset.mem_erase.mp hx).1) ENNReal.toReal_nonneg)

private lemma gated_armCount_freedman_ge_le {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (π : Policy K ℝ (Fin (K + 1))) (V : GaussianBandit K)
    (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (q x)]
    (x : Fin (K + 1)) (gate : (k : ℕ) → (Iic k → Fin (K + 1) × ℝ) → ℝ)
    (hg_meas : ∀ k, Measurable (gate k)) (hg_bdd : ∀ k h, 0 ≤ gate k h ∧ gate k h ≤ 1)
    (T : ℕ) {S : Set (ℕ → StepCoord K ℝ 𝒵)} {v δ_fr : ℝ} (hδ : 0 ≤ δ_fr) (hv : 0 < v)
    (hqv : ∀ ω : ℕ → StepCoord K ℝ 𝒵, (∑ k ∈ Finset.range T,
      gate k (aliceHist k ω) * (π.effectiveCtrl k (aliceHist k ω)).real {x}) ≤ v)
    (hS : ∀ ω ∈ S, δ_fr ≤ ∑ k ∈ Finset.range T, gate k (aliceHist k ω) *
      ((π.effectiveCtrl k (aliceHist k ω)).real {x} -
        if (ω (k + 1)).1 = x then (1 : ℝ) else 0)) :
    (trajLaw π V.armLaw q).real S ≤ Real.exp (-δ_fr ^ 2 / (2 * (v + 2 * δ_fr / 3))) := by
  let f : Fin (K + 1) × ℝ → ℝ := fun s ↦ if s.1 = x then 1 else 0
  have hE a : (∫ y, f (a, y) ∂(V.armLaw a) = if a = x then 1 else 0) ∧
      (∫ y, f (a, y) ^ 2 ∂(V.armLaw a) = if a = x then 1 else 0) :=
    ⟨by dsimp [f]; split_ifs <;> simp, by dsimp [f]; split_ifs <;> simp⟩
  have hctrl k (ω : ℕ → StepCoord K ℝ 𝒵) : ∑ a : Fin (K + 1),
      (π.effectiveCtrl k (aliceHist k ω)).real {a} * (if a = x then (1 : ℝ) else 0) =
      (π.effectiveCtrl k (aliceHist k ω)).real {x} := by
    rw [Finset.sum_eq_single x (fun a _ ha ↦ by simp [ha]) (by simp)]; simp
  exact (gatedStep_freedman_ge_le π V.armLaw q f (Measurable.ite
      (measurable_fst (measurableSet_singleton x)) measurable_const measurable_const) zero_le_one
    (fun a ↦ ae_of_all _ fun _ ↦ by dsimp [f]; split_ifs <;> norm_num) gate hg_meas hg_bdd T
    (S := S) (v := v) (δ := δ_fr) hδ hv
    (fun ω ↦ by simp_rw [fun a ↦ (hE a).2, hctrl]; exact hqv ω) (ae_of_all _ fun ω hω ↦ by
      simp_rw [fun a ↦ (hE a).1, hctrl]; exact hS ω hω)).trans_eq (by simp)

private lemma trajEmpMean_dev_of_armCount_ge_bound {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (V : GaussianBandit K) (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (q x)]
    (π : Policy K ℝ (Fin (K + 1))) {x : Fin (K + 1)} {t : ℕ} {m_min ε δ' : ℝ}
    (hm_min : 1 ≤ m_min) (hε : 0 < ε) (hδ' : 0 < δ')
    (hlog : -Real.log δ' + Real.log (((t : ℝ) + 1) * ((t : ℝ) + 2)) ≤ (m_min / 2) * ε ^ 2) :
    (trajLaw π V.armLaw q).real
        {ω | m_min ≤ (armCount x (t + 1) ω : ℝ) ∧ ε < |trajEmpMean x (t + 1) ω - V.mean x|} ≤
      δ' := by
  let E : Set (ℕ → StepCoord K ℝ 𝒵) :=
    {ω | m_min ≤ (armCount x (t + 1) ω : ℝ) ∧ ε < |trajEmpMean x (t + 1) ω - V.mean x|}
  have hE_meas : MeasurableSet E := (measurableSet_le measurable_const
    ((measurable_from_top : Measurable (Nat.cast : ℕ → ℝ)).comp <| (funext fun ω ↦
      (empPulls_aliceHist x t ω).symm) ▸ (measurable_empPulls x t).comp
      (measurable_aliceHist t))).inter (measurableSet_lt measurable_const
    (continuous_abs.measurable.comp ((measurable_trajEmpMean x (t + 1)).sub measurable_const)))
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
    rintro w ⟨hm_ge, hdev⟩
    let m : ℕ := armCount x (t + 1) (simTraj π w)
    have hmR : (m : ℝ) ≤ (t : ℝ) + 1 := by exact_mod_cast (by
      dsimp [m]; rw [armCount_def]; exact (Finset.sum_le_sum (g := fun _ ↦ 1) fun _ _ ↦ by
        split_ifs <;> omega).trans_eq (by simp) : m ≤ t + 1)
    have hm1 : 1 ≤ m := by exact_mod_cast hm_min.trans hm_ge
    have hmean_eq : trajEmpMean x (t + 1) (simTraj π w) =
        (∑ k ∈ Finset.range m, curX w k) / (m : ℝ) := by
      rw [trajEmpMean_def, ite_eq_right_iff.mpr (by change m = 0 → _; omega),
        sum_simTraj_obs_eq_sum_table]
    have hsq_ge : ε ^ 2 ≤ ((∑ k ∈ Finset.range m, curX w k) / (m : ℝ) - V.mean x) ^ 2 :=
      hmean_eq ▸ sq_le_sq.mpr (by rw [abs_of_pos hε]; exact hdev.le)
    have hlog_m := Real.log_le_log (by positivity)
      (by nlinarith : (m : ℝ) * ((m : ℝ) + 1) ≤ ((t : ℝ) + 1) * ((t : ℝ) + 2))
    exact ⟨m, hm1, (by linarith :
      -Real.log δ' + Real.log ((m : ℝ) * ((m : ℝ) + 1)) ≤ _).trans (hlog.trans
        ((mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hm_ge (by norm_num))
          (sq_nonneg ε)).trans (mul_le_mul_of_nonneg_left hsq_ge (by positivity))))⟩
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ?_
  rw [← map_measureReal_apply hcurX_meas hA_meas, hmap_curX]
  exact gaussian_anytime_mean_bound (TauCeti.Probability.iIndepFun_eval_infinitePi _)
    (fun k ↦ (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ V.armLaw x) k).hasLaw) hδ'

private lemma log_sq_add_le_four_sqrt {t : ℕ} (ht : 1 ≤ t) :
    Real.log (((t : ℝ) + 1) * ((t : ℝ) + 2)) ≤ 4 * Real.sqrt ((t : ℝ) + 2) := by
  have htR : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr ht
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
  linarith

private lemma cTrackPolicy_dummy_armCount_lt_exp_decay {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (hK : 1 ≤ K) (V : GaussianBandit K) (q : Fin (K + 1) → Measure 𝒵)
    [∀ x, IsProbabilityMeasure (q x)] (ζ : ℝ) (hζ : 0 < ζ) (hζK : (K : ℝ) * ζ ≤ 1 / 2)
    (hχ : ∀ x ≠ 0, chiSqDiv (q x) (q 0) ≠ ∞)
    (hno : ¬ ∃ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w ∧ nonNullMix w q = q 0)
    (η δ : ℝ) :
    let p_min := alphaLo δ * ζ
    let c₁ := (p_min / 2) ^ 2 / (2 * (1 + p_min / 3))
    0 < p_min ∧ 0 < c₁ ∧ ∀ (t : ℕ) {x : Fin (K + 1)}, x ≠ 0 →
      (trajLaw (cTrackPolicy q ζ hK hζ hζK hχ hno η δ).dummyPolicy V.armLaw q).real
        {ω | (armCount x (t + 1) ω : ℝ) < p_min * (t : ℝ) / 2} ≤ Real.exp (-c₁ * (t : ℝ)) := by
  let π := cTrackPolicy q ζ hK hζ hζK hχ hno η δ
  let p_min : ℝ := alphaLo δ * ζ
  have hp_min : 0 < p_min := mul_pos (alphaLo_pos δ) hζ
  let c₁ : ℝ := (p_min / 2) ^ 2 / (2 * (1 + p_min / 3))
  refine ⟨hp_min, by positivity, fun t x hx ↦ ?_⟩
  rcases eq_or_ne t 0 with rfl | ht0
  · simp only [Nat.cast_zero, mul_zero, zero_div, Real.exp_zero]; exact measureReal_le_one
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ht0)
  have hctrl_ge (k : ℕ) (h : Iic k → Fin (K + 1) × ℝ) :
      p_min ≤ (π.dummyPolicy.effectiveCtrl k h).real {x} := by
    rw [Policy.effectiveCtrl_dummyPolicy, cTrackPolicy_ctrlStep_apply,
      cTrackArmDist_real_singleton, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hx]
    have hw := (IsZetaWeights_def _ _).mp (cTrackWeights_isZetaWeights q ζ hK hζ hζK hχ hno
      (empBandit k h))
    exact mul_le_mul (alphaLo_le_cTrackAlpha _ _ _ _ _ _ _ _ _ _) (hw.2 x hx) hζ.le
      (cTrackAlpha _ _ _ _ _ _ _ _ _ _).coe_nonneg
  refine (gated_armCount_freedman_ge_le π.dummyPolicy V q x (fun _ _ ↦ 1)
    (fun _ ↦ measurable_const) (fun _ _ ↦ ⟨zero_le_one, le_rfl⟩) t
    (S := {ω | (armCount x (t + 1) ω : ℝ) < p_min * (t : ℝ) / 2})
    (v := (t : ℝ)) (δ_fr := p_min * (t : ℝ) / 2) (by positivity) ht_pos
    (fun ω ↦ by
      simp only [one_mul]
      exact (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun _ _ ↦ measureReal_le_one).trans_eq
        (by simp))
    (fun ω hω ↦ by
      simp only [one_mul, Finset.sum_sub_distrib]
      have h1 : (t : ℝ) * p_min ≤
          ∑ k ∈ Finset.range t, (π.dummyPolicy.effectiveCtrl k (aliceHist k ω)).real {x} :=
        (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] :
          (∑ _ ∈ Finset.range t, p_min) = (t : ℝ) * p_min) ▸
          (Finset.sum_le_sum fun k _ ↦ hctrl_ge k (aliceHist k ω))
      rw [Set.mem_ofPred_eq, armCount_def, Finset.sum_range_succ'] at hω
      push_cast at hω
      linarith [show (0 : ℝ) ≤ if (ω 0).1 = x then 1 else 0 by split_ifs <;> norm_num])).trans
    (Real.exp_le_exp.mpr ?_)
  rw [show -(p_min * (t : ℝ) / 2) ^ 2 / (2 * ((t : ℝ) + 2 * (p_min * (t : ℝ) / 2) / 3)) =
      -c₁ * (t : ℝ) by dsimp [c₁]; field_simp [ht_pos.ne']]

private lemma tendsto_sqrt_add_div_atTop :
    Tendsto (fun t : ℕ ↦ 4 * Real.sqrt ((t : ℝ) + 2) / (t : ℝ)) atTop (𝓝 0) := by
  have hin : Tendsto (fun t : ℝ ↦ 1 / t + 2 / t ^ 2) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendsto_id (α := ℝ))).add
      ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))
  have h2 : Tendsto (fun t : ℝ ↦ 4 * Real.sqrt (1 / t + 2 / t ^ 2)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (4 : ℝ))).mul
      (Real.continuous_sqrt.continuousAt.tendsto.comp hin)
  have h1 : Tendsto (fun t : ℝ ↦ 4 * Real.sqrt (t + 2) / t) atTop (𝓝 0) :=
    h2.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ by
      have hsq : Real.sqrt (1 / t + 2 / t ^ 2) = Real.sqrt (t + 2) / t := by
        rw [show 1 / t + 2 / t ^ 2 = (t + 2) / t ^ 2 by field_simp [ht.ne'],
          Real.sqrt_div (by positivity), Real.sqrt_sq ht.le]
      rw [hsq]; ring)
  exact h1.comp (tendsto_natCast_atTop_atTop (R := ℝ))

private lemma cTrackPolicy_dummy_infDist_exp_decay {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (hK : 1 ≤ K) (V : GaussianBandit K) (q : Fin (K + 1) → Measure 𝒵)
    [∀ x, IsProbabilityMeasure (q x)] (ζ : ℝ) (hζ : 0 < ζ) (hζK : (K : ℝ) * ζ ≤ 1 / 2)
    (hχ : ∀ x ≠ 0, chiSqDiv (q x) (q 0) ≠ ∞)
    (hno : ¬ ∃ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w ∧ nonNullMix w q = q 0)
    (η δ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∃ T₀ : ℕ, ∀ t ≥ T₀,
      (trajLaw (cTrackPolicy q ζ hK hζ hζK hχ hno η δ).dummyPolicy V.armLaw q).real
        {ω | ε < V.infDist (empBandit t (aliceHist t ω))} ≤
          2 * (K : ℝ) * Real.exp (-r * (t : ℝ)) := by
  obtain ⟨hp_min, hc₁, hcnt_exp⟩ :=
    cTrackPolicy_dummy_armCount_lt_exp_decay hK V q ζ hζ hζK hχ hno η δ
  let p_min : ℝ := alphaLo δ * ζ
  let c₁ : ℝ := (p_min / 2) ^ 2 / (2 * (1 + p_min / 3))
  let c₂ : ℝ := p_min * ε ^ 2 / 8
  have hc₂ : 0 < c₂ := by positivity
  let r : ℝ := min c₁ c₂
  have hr : 0 < r := lt_min hc₁ hc₂
  have hev : ∀ᶠ t : ℕ in atTop,
      1 ≤ t ∧ 1 ≤ p_min * (t : ℝ) / 2 ∧
        4 * Real.sqrt ((t : ℝ) + 2) ≤ c₂ * (t : ℝ) := by
    filter_upwards [eventually_ge_atTop 1,
      ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (half_pos hp_min)).eventually
        (eventually_ge_atTop 1),
      tendsto_sqrt_add_div_atTop.eventually (Iic_mem_nhds hc₂)] with t ht1 hpm hsq
    exact ⟨ht1, by linarith, (div_le_iff₀ (Nat.cast_pos.mpr (by omega))).mp hsq⟩
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hev
  refine ⟨r, hr, T₀, fun t ht ↦ ?_⟩
  obtain ⟨ht1, hm_min, hsq⟩ := hT₀ t ht
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  let π := cTrackPolicy q ζ hK hζ hζK hχ hno η δ
  let μ₀ := trajLaw π.dummyPolicy V.armLaw q
  have hsub : {ω : ℕ → StepCoord K ℝ 𝒵 | ε < V.infDist (empBandit t (aliceHist t ω))} ⊆
      ⋃ x ∈ Finset.univ.erase (0 : Fin (K + 1)),
        ({ω | (armCount x (t + 1) ω : ℝ) < p_min * (t : ℝ) / 2} ∪
          {ω | p_min * (t : ℝ) / 2 ≤ (armCount x (t + 1) ω : ℝ) ∧
            ε < |trajEmpMean x (t + 1) ω - V.mean x|}) := by
    intro ω hgt
    rw [Set.mem_ofPred_eq, GaussianBandit.infDist_def, Finset.lt_sup'_iff] at hgt
    obtain ⟨x, _, hlt⟩ := hgt
    have hx0 : x ≠ 0 := fun h ↦ by
      subst h; simp [V.mean_zero, empBandit_mean, empMean_zero] at hlt; linarith
    have hdev : ε < |trajEmpMean x (t + 1) ω - V.mean x| := by
      rwa [abs_sub_comm, empBandit_mean, empMean_aliceHist_of_ne_zero hx0] at hlt
    exact Set.mem_biUnion (Finset.mem_erase.mpr ⟨hx0, Finset.mem_univ x⟩) <|
      (lt_or_ge (armCount x (t + 1) ω : ℝ) (p_min * (t : ℝ) / 2)).elim Or.inl
        fun hge ↦ Or.inr ⟨hge, hdev⟩
  refine ((measureReal_mono hsub (measure_ne_top _ _)).trans
    (measureReal_biUnion_finset_le _ _)).trans ((Finset.sum_le_sum
    (g := fun _ ↦ 2 * Real.exp (-r * (t : ℝ))) fun x hx ↦ ?_).trans_eq
    (by rw [Finset.sum_const, card_erase_zero_fin, nsmul_eq_mul]; ring))
  have hx0 := (Finset.mem_erase.mp hx).1
  have hA : μ₀.real {ω | (armCount x (t + 1) ω : ℝ) < p_min * (t : ℝ) / 2} ≤
      Real.exp (-r * (t : ℝ)) :=
    (hcnt_exp t hx0).trans (Real.exp_le_exp.mpr
      (by linarith [mul_le_mul_of_nonneg_right (min_le_left c₁ c₂) ht_pos.le]))
  have hB : μ₀.real {ω | p_min * (t : ℝ) / 2 ≤ (armCount x (t + 1) ω : ℝ) ∧
      ε < |trajEmpMean x (t + 1) ω - V.mean x|} ≤ Real.exp (-r * (t : ℝ)) := by
    have hlog_bd : -Real.log (Real.exp (-c₂ * (t : ℝ))) +
        Real.log (((t : ℝ) + 1) * ((t : ℝ) + 2)) ≤ (p_min * (t : ℝ) / 2 / 2) * ε ^ 2 := by
      rw [Real.log_exp]
      have h1 := log_sq_add_le_four_sqrt ht1
      linarith [show (p_min * (t : ℝ) / 2 / 2) * ε ^ 2 = 2 * (c₂ * (t : ℝ)) by dsimp [c₂]; ring]
    exact (trajEmpMean_dev_of_armCount_ge_bound V q π.dummyPolicy hm_min hε (Real.exp_pos _)
      hlog_bd).trans (Real.exp_le_exp.mpr
        (by linarith [mul_le_mul_of_nonneg_right (min_le_right c₁ c₂) ht_pos.le]))
  exact (measureReal_union_le _ _).trans (by linarith)

private lemma measurable_infDist_empBandit {K : ℕ} (V : GaussianBandit K) (k : ℕ) :
    Measurable fun h : Iic k → Fin (K + 1) × ℝ ↦ V.infDist (empBandit k h) := by
  rw [show (fun h ↦ V.infDist (empBandit k h)) = fun h ↦ dist V (empBandit k h) from
    funext fun h ↦ (dist_gaussianBandit_eq_infDist V _).symm]
  exact ((continuous_const (y := V)).dist continuous_id).measurable.comp (measurable_empBandit k)

end EmpiricalAndConcentrationHelpers

section StoppingAndConfidence

/-- Under `cTrackPolicy`, the event `{stopIdx = ⊤}` has trajectory measure `0` for all `η, δ`. -/
theorem cTrackPolicy_stopIdx_lt_top_ae {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (hK : 1 ≤ K) (V : GaussianBandit K) {x₁ : Fin (K + 1)} (hbest : UniqueBestArm V x₁)
    (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (q x)] (ζ : ℝ) (hζ : 0 < ζ)
    (hζK : (K : ℝ) * ζ ≤ 1 / 2) (hχ : ∀ x ≠ 0, chiSqDiv (q x) (q 0) ≠ ∞)
    (hno : ¬ ∃ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w ∧ nonNullMix w q = q 0)
    (η δ : ℝ) :
    (trajLaw (cTrackPolicy q ζ hK hζ hζK hχ hno η δ) V.armLaw q).real
      {ω | (cTrackPolicy q ζ hK hζ hζK hχ hno η δ).stopIdx ω = ⊤} = 0 := by
  let π := cTrackPolicy q ζ hK hζ hζK hχ hno η δ
  let μ := trajLaw π V.armLaw q
  let μ₀ := trajLaw π.dummyPolicy V.armLaw q
  let gap : ℝ := armGap hK V x₁
  have hgap : 0 < gap := armGap_pos hK hbest
  let ε : ℝ := min (gap / 4) 1
  have hε : 0 < ε := lt_min (by positivity) zero_lt_one
  have h2ε : 2 * ε < gap := by linarith [min_le_left (gap / 4) 1]
  let ones : Fin (K + 1) → ℝ≥0 := fun x ↦ if x = 0 then 0 else 1
  have hg₁ : 0 < gaussianAltValue V ones :=
    gaussianAltValue_pos hK hbest fun x hx ↦ by simp [ones, hx]
  have hne_alt := altBandits_nonempty_of_uniqueBestArm hK hbest
  obtain ⟨hp_min, hc₁, hcnt_exp⟩ :=
    cTrackPolicy_dummy_armCount_lt_exp_decay hK V q ζ hζ hζK hχ hno η δ
  obtain ⟨r, hr, T₀, hinf_exp⟩ :=
    cTrackPolicy_dummy_infDist_exp_decay hK V q ζ hζ hζK hχ hno η δ hε
  let p_min : ℝ := alphaLo δ * ζ
  let c₁ : ℝ := (p_min / 2) ^ 2 / (2 * (1 + p_min / 3))
  let c_slope : ℝ := (1 - 2 * ε / gap) ^ 2 * (p_min / 2) * gaussianAltValue V ones
  have h12ε : 0 < 1 - 2 * ε / gap := sub_pos.mpr ((div_lt_one hgap).mpr h2ε)
  have hc_slope : 0 < c_slope := by positivity
  let thr0 : ℝ := bandThresholdInv K δ
  have hev_thr : ∀ᶠ t : ℕ in atTop,
      1 ≤ t ∧ T₀ ≤ t ∧ (K : ℝ) * (4 * Real.sqrt ((t : ℝ) + 2)) + thr0 < c_slope * (t : ℝ) := by
    have htend : Tendsto (fun t : ℕ ↦
        ((K : ℝ) * (4 * Real.sqrt ((t : ℝ) + 2)) + thr0) / (t : ℝ)) atTop (𝓝 0) := by
      have hdiv : Tendsto (fun t : ℕ ↦ thr0 / (t : ℝ)) atTop (𝓝 0) :=
        ((tendsto_const_nhds (x := thr0)).div_atTop (tendsto_id (α := ℝ))).comp
          (tendsto_natCast_atTop_atTop (R := ℝ))
      simpa [add_div, mul_div_assoc] using
        ((tendsto_const_nhds (x := (K : ℝ))).mul tendsto_sqrt_add_div_atTop).add hdiv
    filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop T₀,
      htend.eventually (gt_mem_nhds hc_slope)] with t ht1 htT₀ hdiv
    exact ⟨ht1, htT₀, (div_lt_iff₀ (Nat.cast_pos.mpr (by omega))).mp hdiv⟩
  have hbd : ∀ᶠ t : ℕ in atTop,
      μ.real {ω | π.stopIdx ω = ⊤} ≤
        2 * (K : ℝ) * Real.exp (-r * (t : ℝ)) + (K : ℝ) * Real.exp (-c₁ * (t : ℝ)) := by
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
      have h1 : (p_min * (t : ℝ) / 2) * gaussianAltValue V ones ≤ gaussianAltValue V T :=
        mul_gaussianAltValue_le_of_mul_le hne_alt (by positivity) fun x hx0 ↦ by
          simpa [ones, hx0, T] using hcnt x hx0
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
      rw [cTrackPolicy_stopRule, decide_eq_false_iff_not, not_lt, empActivePulls_aliceHist,
        banditStopThreshold_def, ← banditLogTerm_def] at hstop_f
      simp only [empPulls_aliceHist] at hstop_f
      have hthr_le : (K : ℝ) * banditLogTerm (activePulls (t + 1) ω) + thr0 ≤
          (K : ℝ) * (4 * Real.sqrt ((t : ℝ) + 2)) + thr0 := by
        have hm2 : banditLogTerm (t + 1) ≤ 4 * Real.sqrt ((t : ℝ) + 2) := by
          rw [banditLogTerm_of_ne_zero (Nat.succ_ne_zero t)]; push_cast
          exact (show ((t : ℝ) + 1) ^ 2 + ((t : ℝ) + 1) = ((t : ℝ) + 1) * ((t : ℝ) + 2)
            by ring) ▸ log_sq_add_le_four_sqrt ht1
        exact add_le_add (mul_le_mul_of_nonneg_left
          ((banditLogTerm_monotone (activePulls_le (t + 1) ω)).trans hm2) (Nat.cast_nonneg K))
          le_rfl
      change contAltValue (empBandit t (aliceHist t ω)) T ≤ _ at hstop_f
      linarith
    have hsum_cnt : μ₀.real (⋃ x ∈ Finset.univ.erase (0 : Fin (K + 1)),
        {ω | (armCount x (t + 1) ω : ℝ) < p_min * (t : ℝ) / 2}) ≤
        (K : ℝ) * Real.exp (-c₁ * (t : ℝ)) :=
      (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum
        (g := fun _ ↦ Real.exp (-c₁ * (t : ℝ))) fun x hx ↦
          hcnt_exp t (Finset.mem_erase.mp hx).1).trans_eq
        (by rw [Finset.sum_const, card_erase_zero_fin, nsmul_eq_mul]))
    refine (measureReal_mono hsub_top (measure_ne_top _ _)).trans ?_
    rw [heq_dummy]
    exact (measureReal_mono hsub_bad (measure_ne_top _ _)).trans
      ((measureReal_union_le _ _).trans (add_le_add (hinf_exp t htT₀) hsum_cnt))
  have htend_rhs : Tendsto (fun t : ℕ ↦
      2 * (K : ℝ) * Real.exp (-r * (t : ℝ)) + (K : ℝ) * Real.exp (-c₁ * (t : ℝ))) atTop (𝓝 0) := by
    have h_exp (c : ℝ) (hc : 0 < c) : Tendsto (fun t : ℕ ↦ Real.exp (-c * (t : ℝ))) atTop (𝓝 0) :=
      (Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg (neg_lt_zero.mpr hc)).mpr
        tendsto_id)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa using ((h_exp r hr).const_mul (2 * (K : ℝ))).add ((h_exp c₁ hc₁).const_mul (K : ℝ))
  exact le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds htend_rhs hbd) measureReal_nonneg

/-- Confidence bound `(208)` for regularized C-tracking: `errProbP2 (cTrackPolicy ...) V q ≤ δ`
for every `δ > 0`. -/
theorem cTrackPolicy_errProbP2_le {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (hK : 1 ≤ K) (V : GaussianBandit K) {x₁ : Fin (K + 1)} (hbest : UniqueBestArm V x₁)
    (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (q x)] (ζ : ℝ) (hζ : 0 < ζ)
    (hζK : (K : ℝ) * ζ ≤ 1 / 2) (hχ : ∀ x ≠ 0, chiSqDiv (q x) (q 0) ≠ ∞)
    (hno : ¬ ∃ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w ∧ nonNullMix w q = q 0)
    (η : ℝ) {δ : ℝ} (hδ0 : 0 < δ) :
    errProbP2 (cTrackPolicy q ζ hK hζ hζK hχ hno η δ) V q ≤ δ := by
  by_cases hδ1 : 1 ≤ δ
  · exact (errProbP2_le_one _ _ _).trans hδ1
  have hδ_le1 : δ ≤ 1 := (lt_of_not_ge hδ1).le
  let π := cTrackPolicy q ζ hK hζ hζK hχ hno η δ
  rw [errProbP2_def]
  have hsub_union : {ω : ℕ → StepCoord K ℝ 𝒵 | π.stopIdx ω = ⊤ ∨ π.terminalDecision ω ∉
        bestArmSet V} ⊆
      {ω | π.stopIdx ω = ⊤} ∪
        {ω | π.stopIdx ω ≠ ⊤ ∧ π.terminalDecision ω ∉ bestArmSet V} := by
    intro ω hω; rcases hω with h | h
    · exact Or.inl h
    · by_cases htop : π.stopIdx ω = ⊤ <;> [exact Or.inl htop; exact Or.inr ⟨htop, h⟩]
  have htop_zero := cTrackPolicy_stopIdx_lt_top_ae hK V hbest q ζ hζ hζK hχ hno η δ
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
      rw [cTrackPolicy_stopRule, decide_eq_true_eq, empActivePulls_aliceHist] at hrule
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
      dsimp only [π]; rw [cTrackPolicy_decision]; exact empBestArm_eq_of_uniqueBestArm hy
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
        NNReal.coe_natCast, empBandit_mean, empMean_aliceHist_of_ne_zero hx0, mul_div_assoc]
    have hstop_eq : banditStopThreshold K δ (activePulls (r + 1) ω) =
        (K : ℝ) * banditLogTerm (activePulls (r + 1) ω) + bandThresholdInv K δ := by
      rw [banditStopThreshold_def, ← banditLogTerm_def]
    exact ⟨r, (hstop_eq ▸ hthr_lt.le).trans hkl_sum⟩
  exact (measureReal_mono hsub_union (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans (by
      rw [htop_zero, zero_add]
      exact (measureReal_mono hsub_kl (measure_ne_top _ _)).trans
        (trajLaw_exists_round_gaussian_kl_sum_ge_le hK π V q hδ0 hδ_le1)))

/-- Regularized C-tracking satisfies the `(P2)` confidence constraint `confidenceOk`. -/
theorem cTrackPolicy_confidenceOk {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (hK : 1 ≤ K) (V : GaussianBandit K) {x₁ : Fin (K + 1)} (hbest : UniqueBestArm V x₁)
    (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (q x)] (ζ : ℝ) (hζ : 0 < ζ)
    (hζK : (K : ℝ) * ζ ≤ 1 / 2) (hχ : ∀ x ≠ 0, chiSqDiv (q x) (q 0) ≠ ∞)
    (hno : ¬ ∃ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w ∧ nonNullMix w q = q 0)
    (η : ℝ) :
    confidenceOk (cTrackPolicy q ζ hK hζ hζK hχ hno η) V q :=
  fun _ hδ0 ↦ cTrackPolicy_errProbP2_le hK V hbest q ζ hζ hζK hχ hno η hδ0

end StoppingAndConfidence

section CovertnessP2

private lemma cTrackArmDist_mix_eq {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (q x)] (ζ : ℝ)
    (hK : 1 ≤ K) (hζ : 0 < ζ) (hζK : (K : ℝ) * ζ ≤ 1 / 2)
    (hχ : ∀ x ≠ 0, chiSqDiv (q x) (q 0) ≠ ∞)
    (hno : ¬ ∃ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w ∧ nonNullMix w q = q 0)
    (η δ : ℝ) (V' : GaussianBandit K) :
    (∑ x : Fin (K + 1),
        (((cTrackArmDist q ζ hK hζ hζK hχ hno η δ V') {x}).toNNReal) • q x) =
      (1 - cTrackAlpha q ζ hK hζ hζK hχ hno η δ V') • q 0 +
        cTrackAlpha q ζ hK hζ hζK hχ hno η δ V' •
          nonNullMix (cTrackWeights q ζ hK hζ hζK hχ hno V') q := by
  let α := cTrackAlpha q ζ hK hζ hζK hχ hno η δ V'
  let w := cTrackWeights q ζ hK hζ hζK hχ hno V'
  let μ := cTrackArmDist q ζ hK hζ hζK hχ hno η δ V'
  have hα1 : α ≤ 1 := NNReal.coe_le_coe.mp
    ((cTrackAlpha_le_half q ζ hK hζ hζK hχ hno η δ V').trans (by norm_num))
  have hw0 : w 0 = 0 :=
    ((IsZetaWeights_def _ _).mp (cTrackWeights_isZetaWeights q ζ hK hζ hζK hχ hno V')).1.1
  have hcoe (x : Fin (K + 1)) : (μ {x}).toNNReal = if x = 0 then 1 - α else α * w x := by
    apply NNReal.coe_injective
    have h1 : ((μ {x}).toNNReal : ℝ) = μ.real {x} := rfl
    rw [h1, cTrackArmDist_real_singleton]
    by_cases hx : x = 0 <;> simp [hx, α, w, NNReal.coe_sub hα1]
  rw [Finset.sum_congr rfl fun x _ ↦ by rw [hcoe x], ← Finset.add_sum_erase Finset.univ
    (fun x : Fin (K + 1) ↦ (if x = 0 then 1 - α else α * w x) • q x) (Finset.mem_univ 0)]
  simp only [↓reduceIte, nonNullMix_def, Finset.smul_sum, smul_smul]; congr 1
  rw [← Finset.add_sum_erase Finset.univ (fun x : Fin (K + 1) ↦ (α * w x) • q x)
      (Finset.mem_univ 0), hw0, mul_zero, zero_smul, zero_add]
  exact Finset.sum_congr rfl fun x hx ↦ by simp only [Finset.mem_erase.mp hx |>.1, ↓reduceIte]

private lemma chiSqDiv_nonNullMix_le_const {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    {q : Fin (K + 1) → Measure 𝒵} [∀ x, IsProbabilityMeasure (q x)]
    (hχ : ∀ x ≠ 0, chiSqDiv (q x) (q 0) ≠ ∞) :
    ∃ χ_max : ℝ, 0 < χ_max ∧ ∀ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w →
      (chiSqDiv (nonNullMix w q) (q 0)).toReal ≤ χ_max := by
  let a : Fin (K + 1) → Fin (K + 1) → ℝ := fun x y ↦
    ∫ z, (((q x).rnDeriv (q 0) z).toReal - 1) * (((q y).rnDeriv (q 0) z).toReal - 1) ∂(q 0)
  refine ⟨1 + ∑ x : Fin (K + 1), ∑ y : Fin (K + 1), |a x y|, by positivity, fun w hw ↦ ?_⟩
  rw [toReal_chiSqDiv_nonNullMix_eq hχ hw.2]
  have hw_le (x : Fin (K + 1)) : (w x : ℝ) ≤ 1 := by
    have h1 : ∑ y : Fin (K + 1), (w y : ℝ) = 1 := by simpa using congrArg NNReal.toReal hw.2
    linarith [Finset.single_le_sum (fun y _ ↦ (w y).coe_nonneg) (Finset.mem_univ x)]
  refine (Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ ?_).trans
    (le_add_of_nonneg_left zero_le_one)
  refine (le_abs_self _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (w x).coe_nonneg, abs_of_nonneg (w y).coe_nonneg]
  exact mul_le_of_le_one_left (abs_nonneg _)
    ((mul_le_mul (hw_le x) (hw_le y) (w y).coe_nonneg zero_le_one).trans_eq (mul_one _))

private lemma tendsto_alphaHi_rpow {s : ℝ} (hs2 : s < 2) :
    Tendsto (fun δ : ℝ ↦ |Real.log δ| ^ s * alphaHi δ ^ 2) (𝓝[>] 0) (𝓝 0) := by
  let L : ℝ → ℝ := fun δ ↦ |Real.log δ|
  have hL : Tendsto L (𝓝[>] 0) atTop :=
    (Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).congr'
      (Eventually.mono (Ioo_mem_nhdsGT zero_lt_one)
        fun _ h ↦ (abs_of_neg (Real.log_neg h.1 h.2)).symm)
  let e : ℝ := (2 - s) / 4
  have he : 0 < e := by dsimp [e]; linarith
  have hlim_rhs : Tendsto (fun δ : ℝ ↦
      (1 + 1 / e) ^ 2 * ((L δ) ^ ((2 - s) / 2))⁻¹) (𝓝[>] 0) (𝓝 0) := by
    have hpow : Tendsto (fun y : ℝ ↦ (y ^ ((2 - s) / 2))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_rpow_atTop (by linarith))
    simpa using (tendsto_const_nhds (x := (1 + 1 / e) ^ 2)).mul (hpow.comp hL)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦
    mul_nonneg (Real.rpow_nonneg (abs_nonneg _) s) (sq_nonneg _)) ?_ hlim_rhs
  filter_upwards [hL.eventually (eventually_ge_atTop (1 : ℝ))] with δ hL1
  have hL_pos : 0 < L δ := by linarith
  have hmax : 1 + max 0 (Real.log (L δ)) ≤ (1 + 1 / e) * L δ ^ e := by
    rw [add_mul, one_mul, one_div_mul_eq_div]
    have hlog_le : Real.log (L δ) ≤ L δ ^ e / e := by
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hL_pos e)
      rw [Real.log_rpow hL_pos e] at h1; rw [le_div_iff₀ he]; linarith
    exact add_le_add (Real.one_le_rpow hL1 he.le) (max_le (by positivity) hlog_le)
  have ha_le : alphaHi δ ≤ (1 + 1 / e) * L δ ^ (e - 1) := by
    rw [alphaHi_def]; refine (min_le_right _ _).trans ?_; rw [max_eq_right hL1]
    refine (div_le_div_of_nonneg_right hmax hL_pos.le).trans_eq ?_
    rw [mul_div_assoc, Real.rpow_sub hL_pos, Real.rpow_one]
  have hsq : alphaHi δ ^ 2 ≤ (1 + 1 / e) ^ 2 * L δ ^ (2 * e - 2) := by
    refine (pow_le_pow_left₀ (by rw [alphaHi_def]; positivity) ha_le 2).trans_eq ?_
    rw [mul_pow, ← Real.rpow_natCast (L δ ^ (e - 1)), ← Real.rpow_mul hL_pos.le]
    congr 2; ring
  refine (mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg hL_pos.le s)).trans_eq ?_
  dsimp [L]; rw [mul_left_comm, ← Real.rpow_add hL_pos, ← Real.rpow_neg hL_pos.le]
  congr 2; dsimp [e]; ring

private lemma covertnessP2_step_params {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (hK : 1 ≤ K) (V : GaussianBandit K) {x₁ : Fin (K + 1)} (hbest : UniqueBestArm V x₁)
    (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (q x)] (ζ : ℝ) (hζ : 0 < ζ)
    (hζK : (K : ℝ) * ζ ≤ 1 / 2) (hχ : ∀ x ≠ 0, chiSqDiv (q x) (q 0) ≠ ∞)
    (hno : ¬ ∃ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w ∧ nonNullMix w q = q 0)
    {η₀ s : ℝ} (hη₀ : 0 < η₀) (hs : 0 < s) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ V' : GaussianBandit K, V.infDist V' ≤ ε₀ →
        (cTrackAlpha q ζ hK hζ hζK hχ hno η₀ δ V' : ℝ) ≤
          (1 + s) * (cTrackAlpha q ζ hK hζ hζK hχ hno η₀ δ V : ℝ) ∧
        (chiSqDiv (nonNullMix (cTrackWeights q ζ hK hζ hζK hχ hno V') q) (q 0)).toReal ≤
          (1 + s) *
            (chiSqDiv (nonNullMix (cTrackWeights q ζ hK hζ hζK hχ hno V) q) (q 0)).toReal ∧
        (1 - (cTrackAlpha q ζ hK hζ hζK hχ hno η₀ δ V' : ℝ))⁻¹ ≤ 1 + s := by
  let w_fn := cTrackWeights q ζ hK hζ hζK hχ hno
  let α_fn := cTrackAlpha q ζ hK hζ hζK hχ hno η₀
  let χ_fn : (Fin (K + 1) → ℝ≥0) → ℝ := fun w ↦ (chiSqDiv (nonNullMix w q) (q 0)).toReal
  obtain ⟨r₀, hr₀, hev_raw⟩ := cTrackAlpha_eq_rawAlpha_eventually q ζ hK hζ hζK hχ hno hη₀ V
  obtain ⟨c₀, hc₀_pos, hc₀_le⟩ := exists_pos_inf_chiSqDiv_of_no_null_mixture hK hχ hno
  have hw_cont := continuous_cTrackWeights q ζ hK hζ hζK hχ hno
  have hχ_cont : Continuous fun V' : GaussianBandit K ↦ χ_fn (w_fn V') :=
    (continuous_toReal_chiSqDiv_nonNullMix hχ).comp hw_cont
  have hχ_pos (V' : GaussianBandit K) : 0 < χ_fn (w_fn V') :=
    hc₀_pos.trans_le (hc₀_le _ ((IsZetaWeights_def _ _).mp
      (cTrackWeights_isZetaWeights q ζ hK hζ hζK hχ hno V')).1)
  have hreg_cont : Continuous fun V' : GaussianBandit K ↦ regAltNum ζ V' (w_fn V') :=
    ((continuous_contAltValue.comp (continuous_id.prodMk hw_cont)).add
      ((continuous_const (y := ζ)).mul (continuous_finsetSum (Finset.univ.erase (0 : Fin (K + 1)))
        fun x _ ↦ Real.continuous_sqrt.comp (continuous_cTrackWeights_coe q ζ hK hζ hζK hχ hno x)))
      ).congr fun V' ↦ by
      dsimp only [Function.comp_apply, id_eq, Pi.add_apply, Pi.mul_apply]
      rw [regAltNum_def, regAltNumReal_def, contAltValue_def]
  let G : GaussianBandit K → ℝ := fun V' ↦ (2 * η₀ / χ_fn (w_fn V')) * regAltNum ζ V' (w_fn V')
  have hG_cont : Continuous G :=
    (continuous_const.div hχ_cont fun V' ↦ (hχ_pos V').ne').mul hreg_cont
  have hw_V := (IsZetaWeights_def _ _).mp (cTrackWeights_isZetaWeights q ζ hK hζ hζK hχ hno V)
  have hreg_V : 0 < regAltNum ζ V (w_fn V) := by
    rw [regAltNum_def, regAltNumReal_def, ← contAltValue_def,
      contAltValue_eq_gaussianAltValue_of_uniqueBestArm hbest]
    exact add_pos_of_pos_of_nonneg
      (gaussianAltValue_pos hK hbest fun x hx ↦ NNReal.coe_pos.mp (hζ.trans_le (hw_V.2 x hx)))
      (mul_nonneg hζ.le (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _))
  obtain ⟨r₁, hr₁, hr₁_G⟩ := Metric.continuousAt_iff.mp hG_cont.continuousAt
    (s * G V) (mul_pos hs (mul_pos (div_pos (by positivity) (hχ_pos V)) hreg_V))
  obtain ⟨r₂, hr₂, hr₂_χ⟩ :=
    Metric.continuousAt_iff.mp hχ_cont.continuousAt (s * χ_fn (w_fn V)) (mul_pos hs (hχ_pos V))
  refine ⟨min r₀ (min (r₁ / 2) (r₂ / 2)), lt_min hr₀ (lt_min (half_pos hr₁) (half_pos hr₂)), ?_⟩
  have hev_hi : ∀ᶠ δ : ℝ in 𝓝[>] 0, alphaHi δ < s / (1 + s) := by
    have hlim_hi : Tendsto (fun δ : ℝ ↦ alphaHi δ ^ 2) (𝓝[>] 0) (𝓝 0) := by
      simpa using tendsto_alphaHi_rpow two_pos
    filter_upwards [hlim_hi.eventually
      (gt_mem_nhds (sq_pos_of_pos (div_pos hs (add_pos one_pos hs))))] with δ hsq
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one, hev_raw, hev_hi] with δ hδ01 hraw hhi_lt V' hdist
  have hL_pos : 0 < |Real.log δ| := abs_pos.mpr (Real.log_neg hδ01.1 hδ01.2).ne
  have hd_lt : dist V' V < min r₁ r₂ := by
    rw [dist_comm, dist_gaussianBandit_eq_infDist]
    exact hdist.trans_lt (lt_min ((min_le_right _ _).trans_lt (min_lt_of_left_lt
      (half_lt_self hr₁))) ((min_le_right _ _).trans_lt (min_lt_of_right_lt (half_lt_self hr₂))))
  have hG_b := abs_lt.mp (by simpa [Real.dist_eq] using hr₁_G (hd_lt.trans_le (min_le_left _ _)))
  have hχ_b := abs_lt.mp (by simpa [Real.dist_eq] using hr₂_χ (hd_lt.trans_le (min_le_right _ _)))
  have ha_eq : (α_fn δ V' : ℝ) = G V' / |Real.log δ| := by
    rw [hraw V' (hdist.trans (min_le_left _ _)), rawAlpha_def]; dsimp [G, χ_fn, w_fn]; ring
  have haV_eq : (α_fn δ V : ℝ) = G V / |Real.log δ| := by
    rw [hraw V (by rw [← dist_gaussianBandit_eq_infDist, dist_self]; exact hr₀.le), rawAlpha_def]
    dsimp [G, χ_fn, w_fn]; ring
  refine ⟨?_, by linarith [hχ_b.2], ?_⟩
  · rw [ha_eq, haV_eq, mul_div_assoc']
    exact div_le_div_of_nonneg_right (by linarith [hG_b.2]) hL_pos.le
  · have hα_hi : (α_fn δ V' : ℝ) ≤ alphaHi δ := cTrackAlpha_le_alphaHi _ _ _ _ _ _ _ _ _ _
    have h1s : 1 / (1 + s) ≤ 1 - (α_fn δ V' : ℝ) := by
      have h1 : 1 - s / (1 + s) = 1 / (1 + s) := by
        field_simp [show (1 + s) ≠ 0 by positivity]; ring
      linarith
    exact (inv_anti₀ (by positivity) h1s).trans_eq (by simp)

/-- Asymptotic covertness `(218)` for `cTrackPolicy` with explicit regularization gap factor
`regAltNum ζ V w_V / gaussianAltValue V w_V`. -/
theorem cTrackPolicy_covertnessP2 {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (hK : 1 ≤ K) (V : GaussianBandit K) {x₁ : Fin (K + 1)} (hbest : UniqueBestArm V x₁)
    (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (q x)] (ζ : ℝ) (hζ : 0 < ζ)
    (hζK : (K : ℝ) * ζ ≤ 1 / 2) (hχ : ∀ x ≠ 0, chiSqDiv (q x) (q 0) ≠ ∞)
    (hno : ¬ ∃ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w ∧ nonNullMix w q = q 0)
    {η₀ ε' κ : ℝ} (hη₀ : 0 < η₀) (hε' : 0 < ε') (hκ : 0 < κ) :
    covertnessP2 (cTrackPolicy q ζ hK hζ hζK hχ hno η₀) V q
      ((1 + ε') * η₀ *
        (regAltNum ζ V (cTrackWeights q ζ hK hζ hζK hχ hno V) /
          gaussianAltValue V (cTrackWeights q ζ hK hζ hζK hχ hno V)))
      κ := by
  let π := cTrackPolicy q ζ hK hζ hζK hχ hno η₀
  let w_fn := cTrackWeights q ζ hK hζ hζK hχ hno
  let w_V := w_fn V
  let α_fn := cTrackAlpha q ζ hK hζ hζK hχ hno η₀
  let χ_fn : (Fin (K + 1) → ℝ≥0) → ℝ := fun w ↦ (chiSqDiv (nonNullMix w q) (q 0)).toReal
  let χ_V : ℝ := χ_fn w_V
  let g_V : ℝ := gaussianAltValue V w_V
  let reg_V : ℝ := regAltNum ζ V w_V
  let T_lim : ℝ := (1 + ε') * η₀ * (reg_V / g_V)
  have hw_V := (IsZetaWeights_def _ _).mp (cTrackWeights_isZetaWeights q ζ hK hζ hζK hχ hno V)
  have hg_V : 0 < g_V :=
    gaussianAltValue_pos hK hbest fun x hx ↦ NNReal.coe_pos.mp (hζ.trans_le (hw_V.2 x hx))
  have hreg_V : 0 < reg_V := by
    dsimp [reg_V]; rw [regAltNum_def, regAltNumReal_def, ← contAltValue_def,
      contAltValue_eq_gaussianAltValue_of_uniqueBestArm hbest]
    exact add_pos_of_pos_of_nonneg hg_V
      (mul_nonneg hζ.le (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _))
  have hT_lim : 0 < T_lim := by positivity
  obtain ⟨χ_max, hχ_max_pos, hχ_max_le⟩ := chiSqDiv_nonNullMix_le_const hχ
  obtain ⟨c₀, hc₀_pos, hc₀_le⟩ := exists_pos_inf_chiSqDiv_of_no_null_mixture hK hχ hno
  have hχ_pos : 0 < χ_V := hc₀_pos.trans_le (hc₀_le _ hw_V.1)
  have hbound : ∀ ξ : ℝ, 0 < ξ →
      Filter.limsup (fun δ : ℝ ↦
        klDiv (zLaw (π δ) V.armLaw q (tauSup (π δ) V q κ))
          (nullProdZ (q 0) (tauSup (π δ) V q κ))) (𝓝[>] 0) ≤
        ENNReal.ofReal ((1 + ξ) * T_lim) := by
    intro ξ hξ
    let s : ℝ := min (1 / 4) (ξ / 32)
    have hs : 0 < s := lt_min (by norm_num) (by positivity)
    have hs4 : (1 + s) ^ 4 ≤ 1 + ξ / 2 := by
      have hs14 : s ≤ 1 / 4 := min_le_left _ _
      have hs32 : s ≤ ξ / 32 := min_le_right _ _
      have hs2 : s ^ 2 ≤ (1 / 4 : ℝ) * s := by nlinarith
      have hs3 : s ^ 3 ≤ (1 / 16 : ℝ) * s := by nlinarith [sq_nonneg s]
      have hs4' : s ^ 4 ≤ (1 / 64 : ℝ) * s := by nlinarith [sq_nonneg s]
      linarith [show (1 + s) ^ 4 = 1 + 4 * s + 6 * s ^ 2 + 4 * s ^ 3 + s ^ 4 by ring]
    obtain ⟨ε₀, hε₀, hev_ball⟩ :=
      covertnessP2_step_params hK V hbest q ζ hζ hζK hχ hno (η₀ := η₀) (s := s) hη₀ hs
    obtain ⟨r₀, hr₀, hev_raw⟩ := cTrackAlpha_eq_rawAlpha_eventually q ζ hK hζ hζK hχ hno hη₀ V
    obtain ⟨c_τ, hc_τ, hev_τ⟩ := tauStar_eventually_eq_const_mul_sq hK V hbest q ζ hζ hζK hχ hno hη₀
    have hL_tend : Tendsto (fun δ : ℝ ↦ |Real.log δ|) (𝓝[>] 0) atTop :=
      (Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).congr'
        (Eventually.mono (Ioo_mem_nhdsGT zero_lt_one)
          fun _ h ↦ (abs_of_neg (Real.log_neg h.1 h.2)).symm)
    have ht_N2 : ∀ᶠ δ : ℝ in 𝓝[>] 0, 2 ≤ (1 + ε') * tauStar q ζ hK hζ hζK hχ hno η₀ δ V := by
      filter_upwards [hev_τ, (((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop
        (by positivity : 0 < (1 + ε') * c_τ)).comp hL_tend).eventually
        (eventually_ge_atTop (2 : ℝ))] with δ hτ h2
      dsimp only [Function.comp_def] at h2; rw [hτ]; linarith
    have ht_err1 : ∀ᶠ δ : ℝ in 𝓝[>] 0, alphaHi δ ^ 2 * χ_max ≤ (ξ / 6) * T_lim := by
      have hlim := (tendsto_alphaHi_rpow two_pos).const_mul χ_max; rw [mul_zero] at hlim
      filter_upwards [hlim.eventually (Iic_mem_nhds (by positivity : 0 < (ξ / 6) * T_lim))]
        with δ hδ; simpa [mul_comm] using hδ
    have ht_err2 : ∀ᶠ δ : ℝ in 𝓝[>] 0,
        (Nat.ceil (|Real.log δ| ^ (5 / 4 : ℝ)) : ℝ) * (alphaHi δ ^ 2 * χ_max) ≤
          (ξ / 6) * T_lim := by
      have hlim :=
        (tendsto_alphaHi_rpow (by norm_num : (5 / 4 : ℝ) < 2)).const_mul (2 * χ_max)
      rw [mul_zero] at hlim
      filter_upwards [hL_tend.eventually (eventually_ge_atTop (1 : ℝ)),
        hlim.eventually (Iic_mem_nhds (by positivity : 0 < (ξ / 6) * T_lim))] with δ hL1 hbd
      have hR₀_le :
          (Nat.ceil (|Real.log δ| ^ (5 / 4 : ℝ)) : ℝ) ≤ 2 * |Real.log δ| ^ (5 / 4 : ℝ) := by
        linarith [Nat.ceil_lt_add_one (Real.rpow_nonneg (by linarith : 0 < |Real.log δ|).le
          (5 / 4 : ℝ)), Real.one_le_rpow hL1 (by norm_num : (0 : ℝ) ≤ 5 / 4)]
      exact (mul_le_mul_of_nonneg_right hR₀_le (by positivity)).trans
        ((by ring : 2 * |Real.log δ| ^ (5 / 4 : ℝ) * (alphaHi δ ^ 2 * χ_max) =
          (2 * χ_max) * (|Real.log δ| ^ (5 / 4 : ℝ) * alphaHi δ ^ 2)).trans_le hbd)
    have ht_err3 : ∀ᶠ δ : ℝ in 𝓝[>] 0,
        ((1 / 4 : ℝ) * χ_max) * ∑' j : ℕ,
          (trajLaw (π δ).dummyPolicy V.armLaw q).real
            {ω | ε₀ < V.infDist (empBandit (Nat.ceil (|Real.log δ| ^ (1 + (1 / 4 : ℝ))) + j)
              (aliceHist (Nat.ceil (|Real.log δ| ^ (1 + (1 / 4 : ℝ))) + j) ω))} ≤
          (ξ / 6) * T_lim := by
      have hlim := (cTrackPolicy_infDist_tsum_tail hK V q ζ hζ hζK hχ hno η₀ hε₀
        (by norm_num : (0 : ℝ) < 1 / 4) 0).const_mul ((1 / 4 : ℝ) * χ_max)
      rw [mul_zero] at hlim
      filter_upwards [hlim.eventually (Iic_mem_nhds (by positivity : 0 < (ξ / 6) * T_lim))]
        with δ hbd; simpa using hbd
    refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one, hev_ball, hev_raw,
      cTrackPolicy_stopTime_upper hK V hbest q ζ hζ hζK hχ hno hη₀ hε' hκ,
      ht_N2, ht_err1, ht_err2, ht_err3] with
      δ hδ01 hball hraw ⟨_, htau_le⟩ hN2 herr1 herr2 herr3
    let μ := trajLaw (π δ) V.armLaw q
    let μ₀ := trajLaw (π δ).dummyPolicy V.armLaw q
    let N : ℕ := Nat.ceil ((1 + ε') * tauStar q ζ hK hζ hζK hχ hno η₀ δ V)
    have hN_ge2 : 2 ≤ N := Nat.cast_le (α := ℝ).mp (by simpa using hN2.trans (Nat.le_ceil _))
    have h1N : 1 ≤ N := by omega
    have hτ_pos := tauStar_pos hK V hbest q ζ hζ hζK hχ hno η₀ hδ01.1 hδ01.2
    let C_far : ℝ := alphaHi δ ^ 2 * χ_max
    let C_near : ℝ := (1 + s) ^ 4 * (((α_fn δ V : ℝ) ^ 2 / 2) * χ_V)
    have hmix_bd (V' : GaussianBandit K) :
        klDiv ((1 - α_fn δ V') • q 0 + α_fn δ V' • nonNullMix (w_fn V') q) (q 0) ≤
          ENNReal.ofReal C_far := by
      have hw' := (IsZetaWeights_def _ _).mp (cTrackWeights_isZetaWeights q ζ hK hζ hζK hχ hno V')
      have : IsProbabilityMeasure (nonNullMix (w_fn V') q) := hw'.1.isProbabilityMeasure q
      have hα_lt1 : α_fn δ V' < 1 := NNReal.coe_lt_coe.mp
        ((cTrackAlpha_le_half _ _ _ _ _ _ _ _ _ _).trans_lt (by norm_num))
      refine (klDiv_mix_le hα_lt1 (chiSqDiv_nonNullMix_ne_top hχ (w_fn V'))).trans
        (ENNReal.ofReal_le_ofReal ?_)
      have h1α : 1 ≤ 2 * (1 - (α_fn δ V' : ℝ)) := by
        linarith [cTrackAlpha_le_half q ζ hK hζ hζK hχ hno η₀ δ V']
      exact mul_le_mul (div_le_self (sq_nonneg _) h1α |>.trans
        (pow_le_pow_left₀ (α_fn δ V').coe_nonneg (cTrackAlpha_le_alphaHi _ _ _ _ _ _ _ _ _ _) 2))
        (hχ_max_le (w_fn V') hw'.1) ENNReal.toReal_nonneg (by positivity)
    have hstep_near (V' : GaussianBandit K) (hV' : V.infDist V' ≤ ε₀) :
        klDiv ((1 - α_fn δ V') • q 0 + α_fn δ V' • nonNullMix (w_fn V') q) (q 0) ≤
          ENNReal.ofReal C_near := by
      obtain ⟨hα_le, hχ_le, hinv_le⟩ := hball V' hV'
      have hw' := (IsZetaWeights_def _ _).mp (cTrackWeights_isZetaWeights q ζ hK hζ hζK hχ hno V')
      have : IsProbabilityMeasure (nonNullMix (w_fn V') q) := hw'.1.isProbabilityMeasure q
      have hα_lt1 : α_fn δ V' < 1 := NNReal.coe_lt_coe.mp
        ((cTrackAlpha_le_half _ _ _ _ _ _ _ _ _ _).trans_lt (by norm_num))
      refine (klDiv_mix_le hα_lt1 (chiSqDiv_nonNullMix_ne_top hχ (w_fn V'))).trans
        (ENNReal.ofReal_le_ofReal ?_)
      have h1α : 0 < 1 - (α_fn δ V' : ℝ) := sub_pos.mpr hα_lt1
      have hα_sq : (α_fn δ V' : ℝ) ^ 2 ≤ (1 + s) ^ 2 * (α_fn δ V : ℝ) ^ 2 :=
        (pow_le_pow_left₀ (α_fn δ V').coe_nonneg hα_le 2).trans_eq (by ring)
      rw [show (α_fn δ V' : ℝ) ^ 2 / (2 * (1 - (α_fn δ V' : ℝ))) * χ_fn (w_fn V') =
          (1 - (α_fn δ V' : ℝ))⁻¹ * ((α_fn δ V' : ℝ) ^ 2 / 2) * χ_fn (w_fn V') by
        field_simp [h1α.ne']]
      exact (mul_le_mul (mul_le_mul hinv_le (div_le_div_of_nonneg_right hα_sq (by norm_num))
        (by positivity) (by positivity)) hχ_le ENNReal.toReal_nonneg (by positivity)).trans_eq
        (by dsimp [C_near, χ_V, χ_fn]; ring)
    have hz1 : klDiv (zLaw (π δ) V.armLaw q 1) (nullProdZ (q 0) 1) ≤ ENNReal.ofReal C_far := by
      let e : (Fin 1 → 𝒵) ≃ᵐ 𝒵 := MeasurableEquiv.funUnique (Fin 1) 𝒵
      have he_z : (zLaw (π δ) V.armLaw q 1).map e =
          (1 - α_fn δ ⟨0, rfl⟩) • q 0 + α_fn δ ⟨0, rfl⟩ • nonNullMix (w_fn ⟨0, rfl⟩) q := by
        change (zLaw (π δ) V.armLaw q 1).map (Function.eval 0) = _
        rw [zLaw_eval_eq_sum_action_prob (π δ) V.armLaw q (0 : Fin 1)]
        simp_rw [Fin.val_zero, trajLaw_action_prob_eq_init]
        dsimp only [π]; rw [cTrackPolicy_initCtrl]
        exact cTrackArmDist_mix_eq q ζ hK hζ hζK hχ hno η₀ δ ⟨0, rfl⟩
      have he_null : (nullProdZ (q 0) 1).map e = q 0 := by
        change (nullProdZ (q 0) 1).map (Function.eval 0) = q 0
        exact (measurePreserving_eval (fun _ : Fin 1 ↦ q 0) 0).map_eq
      rw [← klDiv_map_equiv _ _ e, he_z, he_null]; exact hmix_bd ⟨0, rfl⟩
    let B : (r : ℕ) → (Iic r → StepCoord K ℝ 𝒵) → ℝ := fun r h ↦
      if (π δ).hasStopped r (alicePrefix r h) = true then 0
      else if ε₀ < V.infDist (empBandit r (alicePrefix r h)) then C_far else C_near
    let E_far : (r : ℕ) → Set (Iic r → StepCoord K ℝ 𝒵) := fun r ↦
      {h | (π δ).hasStopped r (alicePrefix r h) = false ∧
        ε₀ < V.infDist (empBandit r (alicePrefix r h))}
    have hB_nn (r : ℕ) (h : Iic r → StepCoord K ℝ 𝒵) : 0 ≤ B r h := by
      dsimp [B]; split_ifs <;> positivity
    have hprob (r : ℕ) : IsProbabilityMeasure (μ.map (frestrictLe r)) :=
      (Measure.isProbabilityMeasure_map_iff
        (measurable_frestrictLe r).aemeasurable).mpr inferInstance
    have hE_far_m (r : ℕ) : MeasurableSet (E_far r) :=
      ((((π δ).measurable_hasStopped r).comp (measurable_alicePrefix r))
        (measurableSet_singleton false)).inter
        (((measurable_infDist_empBandit V r).comp (measurable_alicePrefix r)) measurableSet_Ioi)
    have hB_int (r : ℕ) : Integrable (B r) (μ.map (frestrictLe r)) := by
      have hstop_m : Measurable (fun h : Iic r → StepCoord K ℝ 𝒵 ↦
          (π δ).hasStopped r (alicePrefix r h)) :=
        ((π δ).measurable_hasStopped r).comp (measurable_alicePrefix r)
      have hinf_m : Measurable (fun h : Iic r → StepCoord K ℝ 𝒵 ↦
          V.infDist (empBandit r (alicePrefix r h))) :=
        (measurable_infDist_empBandit V r).comp (measurable_alicePrefix r)
      have hB_m : Measurable (B r) := Measurable.ite (hstop_m (measurableSet_singleton true))
        measurable_const
        (Measurable.ite (hinf_m measurableSet_Ioi) measurable_const measurable_const)
      exact Integrable.of_bound hB_m.aestronglyMeasurable (max C_far C_near) (ae_of_all _ fun h ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hB_nn r h)]
        dsimp [B]; split_ifs <;> [positivity; exact le_max_left _ _; exact le_max_right _ _])
    have hind_kl (m : ℕ) :
        klDiv (zLaw (π δ) V.armLaw q (m + 1)) (nullProdZ (q 0) (m + 1)) ≤
          ENNReal.ofReal (C_far + ∑ r ∈ Finset.range m, ∫ h, B r h ∂(μ.map (frestrictLe r))) := by
      induction m with
      | zero => simpa using hz1
      | succ r ih =>
        have hB_bd (h : Iic r → StepCoord K ℝ 𝒵) :
            klDiv (∑ x : Fin (K + 1),
              ((((π δ).effectiveCtrl r (alicePrefix r h)) {x}).toNNReal) • q x) (q 0) ≤
              ENNReal.ofReal (B r h) := by
          dsimp [B]
          by_cases hs' : (π δ).hasStopped r (alicePrefix r h) = true
          · simp only [hs', ↓reduceIte]; rw [(π δ).effectiveCtrl_apply_of_hasStopped hs']
            have hsum0 : (∑ x : Fin (K + 1),
                (((Measure.dirac (0 : Fin (K + 1))) {x}).toNNReal) • q x) = q 0 := by
              rw [Finset.sum_eq_single 0 (fun x _ hx ↦ by
                  rw [Measure.dirac_apply' _ (measurableSet_singleton x),
                    Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hx.symm)]; simp)
                (fun hm ↦ absurd (Finset.mem_univ 0) hm)]; simp
            rw [hsum0, klDiv_self, ENNReal.ofReal_zero]
          · have hsf : (π δ).hasStopped r (alicePrefix r h) = false := Bool.eq_false_iff.mpr hs'
            simp only [hsf, Bool.false_eq_true, ↓reduceIte]
            rw [(π δ).effectiveCtrl_apply_of_not_hasStopped hsf]
            dsimp only [π]; rw [cTrackPolicy_ctrlStep_apply, cTrackArmDist_mix_eq]
            split_ifs with hgt
            · exact hmix_bd (empBandit r (alicePrefix r h))
            · exact hstep_near (empBandit r (alicePrefix r h)) (not_lt.mp hgt)
        have hstep := klDiv_zLaw_succ_le (π δ) V.armLaw q r (B r) (hB_nn r) (hB_int r) hB_bd
        have hsum_nn : 0 ≤ C_far + ∑ j ∈ Finset.range r, ∫ h, B j h ∂(μ.map (frestrictLe j)) :=
          add_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ integral_nonneg (hB_nn j))
        refine (hstep.trans (add_le_add ih le_rfl)).trans_eq ?_
        rw [← ENNReal.ofReal_add hsum_nn (integral_nonneg (hB_nn r)),
          Finset.sum_range_succ, add_assoc]
    have hint_le (r : ℕ) :
        ∫ h, B r h ∂(μ.map (frestrictLe r)) ≤
          C_near + C_far * (μ.map (frestrictLe r)).real (E_far r) := by
      have hind_int : Integrable ((E_far r).indicator fun _ ↦ C_far) (μ.map (frestrictLe r)) :=
        (integrable_const C_far).indicator (hE_far_m r)
      have hpt (h : Iic r → StepCoord K ℝ 𝒵) :
          B r h ≤ C_near + (E_far r).indicator (fun _ ↦ C_far) h := by
        dsimp [B]
        by_cases hs' : (π δ).hasStopped r (alicePrefix r h) = true
        · simp only [hs', ↓reduceIte,
            Set.indicator_of_notMem (by simp [E_far, hs'] : h ∉ E_far r), add_zero]; positivity
        · have hsf : (π δ).hasStopped r (alicePrefix r h) = false := Bool.eq_false_iff.mpr hs'
          simp only [hsf, Bool.false_eq_true, ↓reduceIte]
          by_cases hgt : ε₀ < V.infDist (empBandit r (alicePrefix r h))
          · have hmem : h ∈ E_far r := by rw [Set.mem_ofPred_eq]; exact ⟨hsf, hgt⟩
            simp only [hgt, ↓reduceIte, Set.indicator_of_mem hmem]
            linarith [show 0 ≤ C_near by positivity]
          · simp only [hgt, ↓reduceIte,
              Set.indicator_of_notMem (by simp [E_far, hgt] : h ∉ E_far r), add_zero]; exact le_rfl
      refine (integral_mono (hB_int r) ((integrable_const C_near).add hind_int) hpt).trans_eq ?_
      change (∫ h, C_near + (E_far r).indicator (fun _ ↦ C_far) h ∂(μ.map (frestrictLe r))) = _
      rw [integral_add (integrable_const C_near) hind_int, integral_const, probReal_univ,
        smul_eq_mul, one_mul, integral_indicator (hE_far_m r), setIntegral_const, smul_eq_mul,
        mul_comm]
    have hfar_dummy (r : ℕ) :
        (μ.map (frestrictLe r)).real (E_far r) ≤
          μ₀.real {ω | ε₀ < V.infDist (empBandit r (aliceHist r ω))} := by
      have hsub_ns : E_far r ⊆ {h | (π δ).notStoppedBefore r h} := by
        intro h ⟨hsf, _⟩ k hk; by_contra htf
        have hst : (π δ).hasStopped r (alicePrefix r h) = true :=
          ((π δ).hasStopped_eq_true_iff r (alicePrefix r h)).mpr
            ⟨k, hk.le, Bool.eq_true_of_not_eq_false htf⟩
        simp [hsf] at hst
      rw [map_measureReal_apply (measurable_frestrictLe r) (hE_far_m r), Measure.real_def,
        trajLaw_eq_dummyPolicy_of_le_stopIdx (π δ) V.armLaw q (hE_far_m r) hsub_ns,
        ← Measure.real_def]
      exact measureReal_mono (fun ω hω ↦ hω.2) (measure_ne_top _ _)
    let R₀ : ℕ := Nat.ceil (|Real.log δ| ^ (5 / 4 : ℝ))
    have htsum_summable : Summable fun j : ℕ ↦
        μ₀.real {ω | ε₀ < V.infDist (empBandit (R₀ + j) (aliceHist (R₀ + j) ω))} := by
      obtain ⟨r_exp, hr_exp, T₀, hexp⟩ :=
        cTrackPolicy_dummy_infDist_exp_decay hK V q ζ hζ hζK hχ hno η₀ δ hε₀
      rw [← summable_nat_add_iff T₀]
      refine Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) (fun j ↦ ?_)
        ((summable_geometric_of_lt_one (Real.exp_nonneg _)
          (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hr_exp))).mul_left
            (2 * (K : ℝ) * Real.exp (-r_exp * ((R₀ + T₀ : ℕ) : ℝ))))
      refine (hexp (R₀ + (j + T₀)) (by omega)).trans_eq ?_
      rw [show -r_exp * ((R₀ + (j + T₀) : ℕ) : ℝ) =
          -r_exp * ((R₀ + T₀ : ℕ) : ℝ) + (j : ℝ) * (-r_exp) by push_cast; ring,
        Real.exp_add, Real.exp_nat_mul]; ring
    have hnear_bd : ((N - 1 : ℕ) : ℝ) * C_near ≤ (1 + ξ / 2) * T_lim := by
      have hN_sub_le : ((N - 1 : ℕ) : ℝ) ≤ (1 + ε') * tauStar q ζ hK hζ hζK hχ hno η₀ δ V := by
        rw [Nat.cast_sub h1N, Nat.cast_one]
        linarith [Nat.ceil_lt_add_one (mul_pos (by positivity : 0 < 1 + ε') hτ_pos).le]
      have hτα_eq : tauStar q ζ hK hζ hζK hχ hno η₀ δ V * (((α_fn δ V : ℝ) ^ 2 / 2) * χ_V) =
          η₀ * (reg_V / g_V) := by
        have hαV_eq : (α_fn δ V : ℝ) = (2 * η₀ / χ_V) * (reg_V / |Real.log δ|) := by
          rw [hraw V (by rw [← dist_gaussianBandit_eq_infDist, dist_self]; exact hr₀.le),
            rawAlpha_def]
        have hL_pos : 0 < |Real.log δ| := abs_pos.mpr (Real.log_neg hδ01.1 hδ01.2).ne
        rw [tauStar_def]
        change (|Real.log δ| / g_V) * (α_fn δ V : ℝ)⁻¹ * (((α_fn δ V : ℝ) ^ 2 / 2) * χ_V) =
          η₀ * (reg_V / g_V)
        have hα_pos : 0 < (α_fn δ V : ℝ) := cTrackAlpha_pos _ _ _ _ _ _ _ _ _ _
        rw [show (|Real.log δ| / g_V) * (α_fn δ V : ℝ)⁻¹ * (((α_fn δ V : ℝ) ^ 2 / 2) * χ_V) =
            (|Real.log δ| / g_V) * ((α_fn δ V : ℝ) / 2) * χ_V by
          field_simp [hα_pos.ne', hg_V.ne'], hαV_eq]
        field_simp [hg_V.ne', hχ_pos.ne', hL_pos.ne']
      calc ((N - 1 : ℕ) : ℝ) * C_near
          ≤ ((1 + ε') * tauStar q ζ hK hζ hζK hχ hno η₀ δ V) * C_near :=
            mul_le_mul_of_nonneg_right hN_sub_le (by positivity)
        _ = (1 + s) ^ 4 * T_lim := by
            dsimp [C_near, T_lim]; linear_combination (1 + ε') * (1 + s) ^ 4 * hτα_eq
        _ ≤ (1 + ξ / 2) * T_lim := mul_le_mul_of_nonneg_right hs4 hT_lim.le
    have hfar_bd : ∑ r ∈ Finset.range (N - 1), C_far * (μ.map (frestrictLe r)).real (E_far r) ≤
        (R₀ : ℝ) * C_far + ((1 / 4 : ℝ) * χ_max) * ∑' j : ℕ,
          μ₀.real {ω | ε₀ < V.infDist (empBandit (R₀ + j) (aliceHist (R₀ + j) ω))} := by
      let f : ℕ → ℝ := fun r ↦ C_far * (μ.map (frestrictLe r)).real (E_far r)
      have hpre_bd : ∑ r ∈ Finset.range R₀, f r ≤ (R₀ : ℝ) * C_far :=
        (Finset.sum_le_sum (g := fun _ ↦ C_far) fun r _ ↦
          mul_le_of_le_one_right (by positivity) measureReal_le_one).trans_eq (by simp)
      rcases le_or_gt (N - 1) R₀ with hle | hgt
      · exact ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hle)
          fun _ _ _ ↦ mul_nonneg (by positivity) measureReal_nonneg).trans hpre_bd).trans
          (le_add_of_nonneg_right
            (mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ measureReal_nonneg)))
      · rw [← Finset.sum_range_add_sum_Ico f hgt.le]
        refine add_le_add hpre_bd ?_
        have hico : ∑ r ∈ Finset.Ico R₀ (N - 1), f r ≤
            C_far * ∑ j ∈ Finset.range (N - 1 - R₀),
              μ₀.real {ω | ε₀ < V.infDist (empBandit (R₀ + j) (aliceHist (R₀ + j) ω))} := by
          rw [Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
          exact Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left (hfar_dummy _) (by positivity)
        have hC_far_le : C_far ≤ (1 / 4 : ℝ) * χ_max := by
          have h1 := alphaHi_le_half δ
          have h0 : 0 ≤ alphaHi δ := by rw [alphaHi_def]; positivity
          exact mul_le_mul_of_nonneg_right (by nlinarith) hχ_max_pos.le
        exact hico.trans (mul_le_mul hC_far_le
          (htsum_summable.sum_le_tsum (Finset.range (N - 1 - R₀)) fun _ _ ↦ measureReal_nonneg)
          (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg) (by positivity))
    have herr3' : ((1 / 4 : ℝ) * χ_max) * ∑' j : ℕ,
        μ₀.real {ω | ε₀ < V.infDist (empBandit (R₀ + j) (aliceHist (R₀ + j) ω))} ≤
        (ξ / 6) * T_lim := by
      dsimp only [R₀]; rwa [show (5 / 4 : ℝ) = 1 + (1 / 4 : ℝ) by norm_num]
    have h1 : ∑ r ∈ Finset.range (N - 1), ∫ h, B r h ∂(μ.map (frestrictLe r)) ≤
        ((N - 1 : ℕ) : ℝ) * C_near +
          ∑ r ∈ Finset.range (N - 1), C_far * (μ.map (frestrictLe r)).real (E_far r) :=
      (Finset.sum_le_sum fun r _ ↦ hint_le r).trans_eq (by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul])
    have hsum_range_bd : C_far + ∑ r ∈ Finset.range (N - 1), ∫ h, B r h ∂(μ.map (frestrictLe r)) ≤
        (1 + ξ) * T_lim := by
      change C_far ≤ (ξ / 6) * T_lim at herr1
      change (R₀ : ℝ) * C_far ≤ (ξ / 6) * T_lim at herr2
      linarith
    refine (klDiv_zLaw_le_of_le (π δ) V.armLaw q htau_le).trans ?_
    change klDiv (zLaw (π δ) V.armLaw q N) (nullProdZ (q 0) N) ≤ ENNReal.ofReal ((1 + ξ) * T_lim)
    rw [show N = (N - 1) + 1 by omega]
    exact (hind_kl (N - 1)).trans (ENNReal.ofReal_le_ofReal hsum_range_bd)
  have htend_rhs : Tendsto (fun ξ : ℝ ↦ ENNReal.ofReal ((1 + ξ) * T_lim)) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal T_lim)) := by
    have hcont : Continuous fun ξ : ℝ ↦ ENNReal.ofReal ((1 + ξ) * T_lim) :=
      ENNReal.continuous_ofReal.comp ((continuous_const.add continuous_id).mul continuous_const)
    simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  rw [covertnessP2_def]
  exact ge_of_tendsto htend_rhs (eventually_mem_nhdsWithin.mono fun ξ hξ ↦
    hbound ξ (Set.mem_Ioi.mp hξ))

end CovertnessP2

section Theorem3AndTable3

/-- Strict positivity of the optimal `(P2)` rate value `p2OptValue V q` whenever `1 ≤ K`, `V` has a
unique best arm, active `q x` have finite `χ²`, and no active mixture matches `q 0`. -/
theorem p2OptValue_pos {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (hK : 1 ≤ K) (V : GaussianBandit K) {x₁ : Fin (K + 1)} (hbest : UniqueBestArm V x₁)
    (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (q x)]
    (hχ : ∀ x ≠ 0, chiSqDiv (q x) (q 0) ≠ ∞)
    (hno : ¬ ∃ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w ∧ nonNullMix w q = q 0) :
    0 < p2OptValue V q := by
  let w : Fin (K + 1) → ℝ≥0 := fun x ↦ if x = 0 then 0 else (K : ℝ≥0)⁻¹
  have hw_valid : IsNonNullWeights w := ⟨by simp [w], by
    rw [Fin.sum_univ_succ]
    simp [w, Fin.succ_ne_zero, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega) : (K : ℝ≥0) ≠ 0)]⟩
  obtain ⟨c₀, hc₀_pos, hc₀_le⟩ := exists_pos_inf_chiSqDiv_of_no_null_mixture hK hχ hno
  have hr_pos : 0 < banditWeightRatio V q w := by
    rw [banditWeightRatio_of_ne_top V (chiSqDiv_nonNullMix_ne_top hχ w)]
    exact div_pos (gaussianAltValue_pos hK hbest fun x hx ↦ by
      simp only [w, hx, ↓reduceIte, inv_pos, Nat.cast_pos]; omega)
      (Real.sqrt_pos.mpr (hc₀_pos.trans_le (hc₀_le w hw_valid)))
  exact hr_pos.trans_le (banditWeightRatio_le_p2OptValue hK V hχ hno hw_valid)

/-- Achievability direction of Theorem 3 (`(367)`): every rate `r < √(2η) * p2OptValue V q` is
achievable in `(P2)` (`IsAchievableP2 V q η κ r`). -/
theorem isAchievableP2_of_lt {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (hK : 1 ≤ K) (V : GaussianBandit K) {x₁ : Fin (K + 1)} (hbest : UniqueBestArm V x₁)
    (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (q x)]
    (hχ : ∀ x ≠ 0, chiSqDiv (q x) (q 0) ≠ ∞)
    (hno : ¬ ∃ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w ∧ nonNullMix w q = q 0)
    {η κ r : ℝ} (hη : 0 < η) (hκ : 0 < κ)
    (hr : r < Real.sqrt (2 * η) * p2OptValue V q) :
    IsAchievableP2 V q η κ r := by
  have hp2 : 0 < p2OptValue V q := p2OptValue_pos hK V hbest q hχ hno
  have hR_pos : 0 < Real.sqrt (2 * η) * p2OptValue V q := by positivity
  let r' : ℝ := (max 0 r + Real.sqrt (2 * η) * p2OptValue V q) / 2
  have hmax_lt : max 0 r < Real.sqrt (2 * η) * p2OptValue V q := max_lt hR_pos hr
  have hr'_pos : 0 < r' := by have := le_max_left (0 : ℝ) r; dsimp [r']; linarith
  have hr_lt_r' : r < r' := by have := le_max_right (0 : ℝ) r; dsimp [r']; linarith
  have hr'_lt_R : r' < Real.sqrt (2 * η) * p2OptValue V q := by dsimp [r']; linarith
  have hcont_η : ContinuousAt (fun x : ℝ ↦ Real.sqrt (2 * x) * p2OptValue V q) η :=
    ((Real.continuous_sqrt.comp (continuous_const.mul continuous_id)).mul
      continuous_const).continuousAt
  obtain ⟨d, hd_pos, hd_ball⟩ := Metric.continuousAt_iff.mp hcont_η
    (Real.sqrt (2 * η) * p2OptValue V q - r') (sub_pos.mpr hr'_lt_R)
  let η₀ : ℝ := η - min (η / 2) (d / 2)
  have hη₀ : 0 < η₀ := by dsimp [η₀]; linarith [min_le_left (η / 2) (d / 2)]
  have hη₀_lt : η₀ < η := by dsimp [η₀]; linarith [lt_min (half_pos hη) (half_pos hd_pos)]
  have hr'_lt_η₀ : r' < Real.sqrt (2 * η₀) * p2OptValue V q := by
    have hdist : dist η₀ η < d := by
      rw [Real.dist_eq, show η₀ - η = -min (η / 2) (d / 2) by dsimp [η₀]; ring, abs_neg,
        abs_of_pos (lt_min (half_pos hη) (half_pos hd_pos))]
      exact (min_le_right _ _).trans_lt (half_lt_self hd_pos)
    have hb := abs_lt.mp (by rw [← Real.dist_eq]; exact hd_ball hdist)
    linarith [hb.1]
  let δ_opt : ℝ := (Real.sqrt (2 * η₀) * p2OptValue V q - r') / (2 * Real.sqrt (2 * η₀))
  have hδ_opt : 0 < δ_opt := by positivity
  obtain ⟨ζ₀, hζ₀_pos, hζ₀K, hζ_bd⟩ :=
    exists_zeta_banditWeightRatio_cTrackWeights_ge hK hbest hχ hno hδ_opt
  obtain ⟨c₀, hc₀_pos, hc₀_le⟩ := exists_pos_inf_chiSqDiv_of_no_null_mixture hK hχ hno
  let g_min : ℝ := (r' / Real.sqrt (2 * η₀)) * Real.sqrt c₀
  have hg_min : 0 < g_min := by positivity
  let ζ : ℝ := min ζ₀ (((η / η₀ - 1) * g_min) / (2 * (K : ℝ)))
  have h1_lt_div : 1 < η / η₀ := (one_lt_div hη₀).mpr hη₀_lt
  have hζ : 0 < ζ := lt_min hζ₀_pos (by positivity)
  have hζK : (K : ℝ) * ζ ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg K)).trans hζ₀K
  let w_V := cTrackWeights q ζ hK hζ hζK hχ hno V
  have hw_V := (IsZetaWeights_def _ _).mp (cTrackWeights_isZetaWeights q ζ hK hζ hζK hχ hno V)
  have hrat_gt : r' / Real.sqrt (2 * η₀) < banditWeightRatio V q w_V := by
    have h2 : r' / Real.sqrt (2 * η₀) < p2OptValue V q - δ_opt := by
      dsimp [δ_opt]; field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < 2 * η₀)).ne']; linarith
    exact h2.trans_le (hζ_bd ζ hζ hζK (min_le_left _ _))
  have hchi_pos : 0 < (chiSqDiv (nonNullMix w_V q) (q 0)).toReal :=
    hc₀_pos.trans_le (hc₀_le w_V hw_V.1)
  have hg_V_ge : g_min ≤ gaussianAltValue V w_V := by
    rw [banditWeightRatio_of_ne_top V (chiSqDiv_nonNullMix_ne_top hχ w_V)] at hrat_gt
    exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hc₀_le w_V hw_V.1)) (by positivity)).trans
      ((lt_div_iff₀ (Real.sqrt_pos.mpr hchi_pos)).mp hrat_gt).le
  have hg_V : 0 < gaussianAltValue V w_V := hg_min.trans_le hg_V_ge
  let reg_V : ℝ := regAltNum ζ V w_V
  have hg_le_reg : gaussianAltValue V w_V ≤ reg_V := by
    dsimp [reg_V]; rw [regAltNum_def, regAltNumReal_def, ← contAltValue_def,
      contAltValue_eq_gaussianAltValue_of_uniqueBestArm hbest]
    exact le_add_of_nonneg_right (mul_nonneg hζ.le (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _))
  have hreg_lt : η₀ * (reg_V / gaussianAltValue V w_V) < η := by
    have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
    have hζK_le : ζ * (K : ℝ) ≤ ((η / η₀ - 1) * g_min) / 2 :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hKpos.le).trans_eq (by field_simp [hKpos.ne'])
    have hrat_lt : reg_V / gaussianAltValue V w_V < η / η₀ := by
      rw [div_lt_iff₀ hg_V]
      have hgap_reg := regAltNum_sub_gaussianAltValue_le hbest hζ.le hw_V.1
      have h1 : ζ * (K : ℝ) ≤ ((η / η₀ - 1) * gaussianAltValue V w_V) / 2 :=
        hζK_le.trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hg_V_ge (by linarith)) (by norm_num))
      linarith [mul_pos (sub_pos.mpr h1_lt_div) hg_V]
    exact (mul_lt_mul_of_pos_left hrat_lt hη₀).trans_eq (mul_div_cancel₀ _ hη₀.ne')
  have hcov_pos : 0 < η₀ * (reg_V / gaussianAltValue V w_V) :=
    mul_pos hη₀ (div_pos (hg_V.trans_le hg_le_reg) hg_V)
  let ε' : ℝ := min (η / (η₀ * (reg_V / gaussianAltValue V w_V)) - 1)
    (if r ≤ 0 then 1 else ((r' / r) ^ 2 - 1) / 2)
  have hε'_pos : 0 < ε' := by
    refine lt_min (sub_pos.mpr ((one_lt_div hcov_pos).mpr hreg_lt)) ?_
    split_ifs with hr0
    · exact zero_lt_one
    · have h1 : 1 < r' / r := (one_lt_div (lt_of_not_ge hr0)).mpr hr_lt_r'; nlinarith
  have hcov_le : (1 + ε') * η₀ * (reg_V / gaussianAltValue V w_V) ≤ η := by
    have h1 : 1 + ε' ≤ η / (η₀ * (reg_V / gaussianAltValue V w_V)) := by
      linarith [min_le_left (η / (η₀ * (reg_V / gaussianAltValue V w_V)) - 1)
        (if r ≤ 0 then 1 else ((r' / r) ^ 2 - 1) / 2)]
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_right h1 hcov_pos.le).trans_eq (div_mul_cancel₀ _ hcov_pos.ne')
  have hr_lt_clim : r < r' / Real.sqrt (1 + ε') := by
    by_cases hr0 : r ≤ 0
    · exact hr0.trans_lt (div_pos hr'_pos (Real.sqrt_pos.mpr (by positivity)))
    · have hrp : 0 < r := lt_of_not_ge hr0
      have hε_r : ε' ≤ ((r' / r) ^ 2 - 1) / 2 :=
        (min_le_right _ _).trans_eq (ite_eq_right_iff.mpr fun h ↦ absurd h hr0)
      have h1 : 1 < r' / r := (one_lt_div hrp).mpr hr_lt_r'
      have hrt_lt : Real.sqrt (1 + ε') < r' / r := by
        refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
        rw [Real.sq_sqrt (by positivity)]; nlinarith
      exact (lt_div_iff₀ (Real.sqrt_pos.mpr (by positivity))).mpr
        ((mul_comm r _).trans_lt ((lt_div_iff₀ hrp).mp hrt_lt))
  let π := cTrackPolicy q ζ hK hζ hζK hχ hno η₀
  refine ⟨π, ⟨cTrackPolicy_confidenceOk hK V hbest q ζ hζ hζK hχ hno η₀,
    (cTrackPolicy_covertnessP2 hK V hbest q ζ hζ hζK hχ hno hη₀ hε'_pos hκ).trans
      (ENNReal.ofReal_le_ofReal hcov_le)⟩, ?_⟩
  refine lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hr_lt_clim) ?_
  rw [exponentP2_def]
  refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,
    cTrackPolicy_stopTime_upper hK V hbest q ζ hζ hζK hχ hno hη₀ hε'_pos hκ,
    tauStar_eventually_eq V q ζ hK hζ hζK hχ hno hη₀] with δ hδ01 ⟨htau_lt, _⟩ hτ_eq
  by_cases hzero : tauSup (π δ) V q κ = 0
  · simp only [hzero, ↓reduceIte, le_top]
  · simp only [hzero, ↓reduceIte, EReal.coe_le_coe_iff]
    have hm_pos : (0 : ℝ) < (tauSup (π δ) V q κ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hzero)
    have hL_pos : 0 < |Real.log δ| := abs_pos.mpr (Real.log_neg hδ01.1 hδ01.2).ne
    have htau_le : (tauSup (π δ) V q κ : ℝ) ≤
        (1 + ε') * ((chiSqDiv (nonNullMix w_V q) (q 0)).toReal / (2 * η₀)) *
          (|Real.log δ| ^ 2 / gaussianAltValue V w_V ^ 2) := by
      refine htau_lt.le.trans ?_; rw [hτ_eq]
      have hdiv : |Real.log δ| ^ 2 / (gaussianAltValue V w_V * reg_V) ≤
          |Real.log δ| ^ 2 / gaussianAltValue V w_V ^ 2 :=
        div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hg_V)
          (by rw [sq]; exact mul_le_mul_of_nonneg_left hg_le_reg hg_V.le)
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdiv (by positivity))
        (by positivity)).trans_eq (by ring)
    have hsqrt_le : Real.sqrt (tauSup (π δ) V q κ : ℝ) ≤ Real.sqrt (1 + ε') *
        (Real.sqrt (chiSqDiv (nonNullMix w_V q) (q 0)).toReal / Real.sqrt (2 * η₀)) *
        (|Real.log δ| / gaussianAltValue V w_V) := by
      refine (Real.sqrt_le_sqrt htau_le).trans_eq ?_
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_div hchi_pos.le, Real.sqrt_div (sq_nonneg _),
        Real.sqrt_sq (abs_nonneg _), Real.sqrt_sq hg_V.le]
    rw [(abs_of_neg (Real.log_neg hδ01.1 hδ01.2)).symm]
    have hband_gt : r' < Real.sqrt (2 * η₀) * banditWeightRatio V q w_V :=
      ((div_lt_iff₀ (Real.sqrt_pos.mpr (by positivity : 0 < 2 * η₀))).mp hrat_gt).trans_eq
        (mul_comm _ _)
    rw [banditWeightRatio_of_ne_top V (chiSqDiv_nonNullMix_ne_top hχ w_V)] at hband_gt
    calc r' / Real.sqrt (1 + ε')
        ≤ (Real.sqrt (2 * η₀) *
            (gaussianAltValue V w_V / Real.sqrt (chiSqDiv (nonNullMix w_V q) (q 0)).toReal)) /
            Real.sqrt (1 + ε') := div_le_div_of_nonneg_right hband_gt.le (by positivity)
      _ = |Real.log δ| / (Real.sqrt (1 + ε') *
            (Real.sqrt (chiSqDiv (nonNullMix w_V q) (q 0)).toReal / Real.sqrt (2 * η₀)) *
            (|Real.log δ| / gaussianAltValue V w_V)) := by
          field_simp [hL_pos.ne', hchi_pos.ne', hg_V.ne', hη₀.ne']
      _ ≤ |Real.log δ| / Real.sqrt (tauSup (π δ) V q κ : ℝ) :=
          div_le_div_of_nonneg_left hL_pos.le (Real.sqrt_pos.mpr hm_pos) hsqrt_le

/-- **Theorem 3** (`thm:main_result3`, `(367)`): for any unit-variance Gaussian bandit `V` with a
unique best arm and active-arm adversary laws `q` with finite `χ²`-divergences and no active-arm
mixture matching `q 0`, the optimal `(P2)` error exponent satisfies
`√(2η) * p2OptValue V q ≤ optExponentP2 V q η κ` for all `η > 0` and `κ > 0`. -/
theorem thm_main_result3 {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (hK : 1 ≤ K) (V : GaussianBandit K) {x₁ : Fin (K + 1)} (hbest : UniqueBestArm V x₁)
    (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (q x)]
    (hχ : ∀ x ≠ 0, chiSqDiv (q x) (q 0) ≠ ∞)
    (hno : ¬ ∃ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w ∧ nonNullMix w q = q 0)
    {η κ : ℝ} (hη : 0 < η) (hκ : 0 < κ) :
    ((Real.sqrt (2 * η) * p2OptValue V q : ℝ) : EReal) ≤ optExponentP2 V q η κ := by
  let R : ℝ := Real.sqrt (2 * η) * p2OptValue V q
  have hlt : ∀ r : ℝ, r < R → (r : EReal) < optExponentP2 V q η κ := fun r hr ↦ by
    obtain ⟨π, hAdm, hexp⟩ := isAchievableP2_of_lt hK V hbest q hχ hno hη hκ hr
    exact hexp.trans_le
      (by rw [optExponentP2_def]; exact le_iSup_of_le π (le_iSup_of_le hAdm le_rfl))
  cases hopt : optExponentP2 V q η κ using EReal.rec with
  | bot => exact absurd (hlt (R - 1) (by linarith)) (by rw [hopt]; exact not_lt_bot)
  | top => exact le_top
  | coe a =>
    by_contra! hlt_a
    have hlt_a' : a < R := EReal.coe_lt_coe_iff.mp hlt_a
    have hc := hlt ((a + R) / 2) (by linarith)
    rw [hopt, EReal.coe_lt_coe_iff] at hc; linarith

/-- **Table 3 instantiation (`(394)–(404)`)**: for the 3-arm Gaussian bandit `gaussianTable3` with
`q = gaussianTable3.armLaw`, `0 < p2OptValue` and Theorem 3's achievability bound holds for every
`η > 0` and `κ > 0`. -/
theorem gaussianTable3_thm3 {η κ : ℝ} (hη : 0 < η) (hκ : 0 < κ) :
    0 < p2OptValue gaussianTable3 gaussianTable3.armLaw ∧
      ((Real.sqrt (2 * η) * p2OptValue gaussianTable3 gaussianTable3.armLaw : ℝ) : EReal) ≤
        optExponentP2 gaussianTable3 gaussianTable3.armLaw η κ := by
  have hK : 1 ≤ (2 : ℕ) := by omega
  have hbest : UniqueBestArm gaussianTable3 (1 : Fin 3) := fun x hx ↦ by
    fin_cases x <;> [simp; exact absurd rfl hx; (simp; norm_num)]
  have hχ : ∀ x ≠ 0,
      chiSqDiv (gaussianTable3.armLaw x) (gaussianTable3.armLaw 0) ≠ ∞ := fun x _ ↦ by
    rw [GaussianBandit.armLaw_def, GaussianBandit.armLaw_def, gaussianTable3.mean_zero]
    exact chiSqDiv_gaussianReal_one_ne_top _
  have hno : ¬ ∃ w : Fin 3 → ℝ≥0, IsNonNullWeights w ∧
      nonNullMix w gaussianTable3.armLaw = gaussianTable3.armLaw 0 := by
    rintro ⟨w, hw, heq⟩
    apply gaussianTable3_no_mixture_eq
    refine ⟨![w 1, w 2], ?_, ?_⟩
    · rw [Fin.sum_univ_two]; have h1 := hw.2
      rw [Fin.sum_univ_three, hw.1, zero_add] at h1; simpa using h1
    · rw [nonNullMix_def, Fin.sum_univ_three, hw.1, zero_smul, zero_add] at heq; simpa using heq
  exact ⟨p2OptValue_pos hK gaussianTable3 hbest gaussianTable3.armLaw hχ hno,
    thm_main_result3 hK gaussianTable3 hbest gaussianTable3.armLaw hχ hno hη hκ⟩

end Theorem3AndTable3

end Papers.arxiv_2311_12176
