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

public import Papers.arxiv_2311_12176.BanditPolicy
public import Papers.arxiv_2311_12176.RewardTableCoupling

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Probability.Independence.InfinitePi
import Papers.arxiv_2311_12176.LikelihoodRatioMartingale
import TauCeti.Probability.Independence.InfinitePi

/-!
# Stopping-Time Concentration and Asymptotics for Regularized C-Tracking

Formalizes the empirical bandit estimation tail bounds (Lemma 4 / `lem:bandit_0` and
`(1720)-(1730)`), the quadratic stopping-time lower bound (Lemma 5 / `lem:bandit_1`), and the
asymptotic stopping-time upper bound `(1048)-(1135)` for the regularized C-tracking policy
of Chang-Bloch (`arXiv:2311.12176v1`), all under standard Lean axioms.

## Main declarations

* `lem_bandit_0_general`, `lem_bandit_0_general_of_eventually`, `lem_bandit_0_tsum_of_eventually`:
  general super-polynomial empirical bandit concentration bounds.
* `cTrackErrorEvent`, `cTrackPolicy_infDist_tail`, `lem_bandit_0_cTrackPolicy`:
  specialization of `lem:bandit_0` to `cTrackPolicy` (`(1014)`).
* `cTrackPolicy_stopTime_lower_sq`: quadratic stopping-time lower tail bound (`lem:bandit_1`).
* `tauStar`, `cTrackPolicy_stopTime_upper`: stopping-time upper bound and `tauSup` bound.

## Source correspondence

* `\label{lem:bandit_0}` (`(1014)`, Appendix D `(1603)-(1655)`): `lem_bandit_0_general`,
  `cTrackErrorEvent`, `lem_bandit_0_cTrackPolicy`.
* `\label{lem:bandit_1}` (`(1028)`): `cTrackPolicy_stopTime_lower_sq`.
* Section 8.2.1 (`(1034)-(1135)`): `tauStar`, `cTrackPolicy_stopTime_upper`.
* Appendix E (`(1720)-(1730)`): `lem_bandit_0_tsum_of_eventually`.
-/

public section

open Filter Finset Function InformationTheory MeasurableSpace MeasureTheory Preorder
  ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2311_12176

section AsymptoticAndEmpiricalHelpers

private lemma empMean_aliceHist_of_ne_zero {K : ℕ} {𝒵 : Type*}
    {x : Fin (K + 1)} (hx : x ≠ 0) (t : ℕ) (ω : ℕ → StepCoord K ℝ 𝒵) :
    empMean x t (aliceHist t ω) = trajEmpMean x (t + 1) ω := by
  have h1 := histEmpMean_aliceHist x t ω; rw [histEmpMean_def, histPulls_aliceHist] at h1
  rw [empMean_def, ite_eq_right_iff.mpr fun h ↦ absurd h hx, empPulls_aliceHist, ← h1,
    aliceHist_def, alicePrefix_def]

private lemma exists_arm_abs_sub_empMean_gt_of_infDist_gt {K : ℕ} {𝒵 : Type*}
    {V : GaussianBandit K} {ε : ℝ} (hε : 0 < ε) {t : ℕ} {ω : ℕ → StepCoord K ℝ 𝒵}
    (hgt : ε < V.infDist (empBandit t (aliceHist t ω))) :
    ∃ x ∈ Finset.univ.erase (0 : Fin (K + 1)), ε < |trajEmpMean x (t + 1) ω - V.mean x| := by
  rw [GaussianBandit.infDist_def, Finset.lt_sup'_iff] at hgt; obtain ⟨x, _, hlt⟩ := hgt
  have hx0 : x ≠ 0 := fun h ↦ by
    subst h; simp [V.mean_zero, empBandit_mean, empMean_zero] at hlt; linarith
  exact ⟨x, Finset.mem_erase.mpr ⟨hx0, Finset.mem_univ x⟩,
    by rwa [abs_sub_comm, empBandit_mean, empMean_aliceHist_of_ne_zero hx0] at hlt⟩

private lemma armCount_le_activePulls {K : ℕ} {𝒴 𝒵 : Type*} {x : Fin (K + 1)} (hx : x ≠ 0)
    (n : ℕ) (ω : ℕ → StepCoord K 𝒴 𝒵) : armCount x n ω ≤ activePulls n ω := by
  rw [armCount_def, activePulls_def]
  exact Finset.sum_le_sum fun i _ ↦ by by_cases hi : (ω i).1 = x <;> simp [hi, hx]

private lemma activePulls_le {K : ℕ} {𝒴 𝒵 : Type*} (n : ℕ) (ω : ℕ → StepCoord K 𝒴 𝒵) :
    activePulls n ω ≤ n := by
  rw [activePulls_def]; exact (Finset.sum_le_sum (g := fun _ ↦ 1) fun _ _ ↦ by
    split_ifs <;> omega).trans_eq (by simp)

private lemma card_erase_zero_fin (K : ℕ) : (Finset.univ.erase (0 : Fin (K + 1))).card = K := by
  simp [Finset.card_erase_of_mem]

private lemma one_fin_ne_zero {K : ℕ} (hK : 1 ≤ K) : (⟨1, by omega⟩ : Fin (K + 1)) ≠ 0 :=
  fun h ↦ absurd (congrArg Fin.val h) (by simp)

private lemma tendsto_abs_log_nhdsGT_zero :
    Tendsto (fun δ : ℝ ↦ |Real.log δ|) (𝓝[>] 0) atTop :=
  (Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).congr'
    (Eventually.mono (Ioo_mem_nhdsGT zero_lt_one)
      fun _ h ↦ (abs_of_neg (Real.log_neg h.1 h.2)).symm)

private lemma log_le_rpow_div {y θ : ℝ} (hy : 0 < y) (hθ : 0 < θ) : Real.log y ≤ y ^ θ / θ := by
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hy θ)
  rw [Real.log_rpow hy θ] at h1; rw [le_div_iff₀ hθ]; linarith

private lemma eventually_rpow_le_rpow_div_one_add_max_log {s p : ℝ} (hs : 0 < s) (hp : 0 ≤ p) :
    ∃ c : ℝ, 0 < c ∧
      ∀ᶠ L : ℝ in atTop, c * L ^ (s / 2) ≤ L ^ s / (1 + max 0 (Real.log L)) ^ p := by
  let s' : ℝ := s / (2 * (p + 1)); have hs' : 0 < s' := by positivity
  refine ⟨(1 + 1 / s') ^ (-p), by positivity, (eventually_ge_atTop (1 : ℝ)).mono fun L hL ↦ ?_⟩
  have hL0 : 0 < L := by linarith
  have hmax : 1 + max 0 (Real.log L) ≤ (1 + 1 / s') * L ^ s' := by
    rw [add_mul, one_mul, one_div_mul_eq_div]
    exact add_le_add (Real.one_le_rpow hL hs'.le)
      (max_le (by positivity) (log_le_rpow_div hL0 hs'))
  have hden : (1 + max 0 (Real.log L)) ^ p ≤ (1 + 1 / s') ^ p * L ^ (s / 2) :=
    ((Real.rpow_le_rpow (by positivity) hmax hp).trans_eq (by rw [Real.mul_rpow
      (by positivity) (by positivity), ← Real.rpow_mul hL0.le])).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hL (by dsimp [s']; rw [div_mul_eq_mul_div,
        div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith)) (by positivity))
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hden).trans_eq' ?_
  rw [Real.rpow_neg (by positivity), show L ^ s = L ^ (s / 2) * L ^ (s / 2) by
    rw [← Real.rpow_add hL0]; ring_nf]
  field_simp [(Real.rpow_pos_of_pos hL0 (s / 2)).ne']

private lemma eventually_const_le_rpow_div_one_add_max_log {c s p : ℝ} (hs : 0 < s) (hp : 0 ≤ p) :
    ∀ᶠ L : ℝ in atTop, c ≤ L ^ s / (1 + max 0 (Real.log L)) ^ p := by
  obtain ⟨c₀, hc₀, hev⟩ := eventually_rpow_le_rpow_div_one_add_max_log hs hp
  filter_upwards [hev, (tendsto_rpow_atTop (half_pos hs)).eventually
    (eventually_ge_atTop (c / c₀))] with L h1 h2
  exact ((div_le_iff₀ hc₀).mp h2 |>.trans_eq (mul_comm _ _)).trans h1

private lemma tendsto_rpow_mul_exp_neg_rpow_atTop {M c s : ℝ} (hc : 0 < c) (hs : 0 < s) :
    Tendsto (fun L : ℝ ↦ L ^ M * Real.exp (-c * L ^ s)) atTop (𝓝 0) :=
  ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (M / s) c hc).comp
    (tendsto_rpow_atTop hs)).congr' ((eventually_gt_atTop (0 : ℝ)).mono fun L hL ↦ by
      simp only [Function.comp_apply]; rw [← Real.rpow_mul hL.le, mul_div_cancel₀ _ hs.ne'])

private lemma tendsto_abs_log_rpow_mul_exp_neg_abs_log {c : ℝ} (hc : 0 < c) (β : ℝ) :
    Tendsto (fun δ : ℝ ↦ |Real.log δ| ^ β * Real.exp (-c * |Real.log δ|)) (𝓝[>] 0) (𝓝 0) :=
  ((tendsto_rpow_mul_exp_neg_rpow_atTop (M := β) hc zero_lt_one).comp
    tendsto_abs_log_nhdsGT_zero).congr' ((tendsto_abs_log_nhdsGT_zero.eventually
      (eventually_ge_atTop (1 : ℝ))).mono fun _ _ ↦ by simp [Real.rpow_one])

private lemma exp_neg_mul_nat_add (r : ℝ) (R₀ j : ℕ) :
    Real.exp (-r * ((R₀ + j : ℕ) : ℝ)) = Real.exp (-r * (R₀ : ℝ)) * (Real.exp (-r)) ^ j := by
  rw [show -r * ((R₀ + j : ℕ) : ℝ) = -r * (R₀ : ℝ) + (j : ℝ) * (-r) by push_cast; ring,
    Real.exp_add, Real.exp_nat_mul]

private lemma tsum_ennreal_ofReal_exp_le {C r : ℝ} (hC : 0 ≤ C) (hr : 0 < r) (R₀ : ℕ) :
    (∑' j : ℕ, ENNReal.ofReal (C * Real.exp (-r * ((R₀ + j : ℕ) : ℝ)))) ≤
      ENNReal.ofReal (C * Real.exp (-r * (R₀ : ℝ)) * (1 + 1 / r)) := by
  have hterm (j : ℕ) : ENNReal.ofReal (C * Real.exp (-r * ((R₀ + j : ℕ) : ℝ))) =
      ENNReal.ofReal (C * Real.exp (-r * (R₀ : ℝ))) * (ENNReal.ofReal (Real.exp (-r))) ^ j := by
    rw [exp_neg_mul_nat_add, ← mul_assoc, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow (Real.exp_nonneg _)]
  simp_rw [hterm, ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ (Real.exp_nonneg _), ← ENNReal.ofReal_inv_of_pos
      (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hr))),
    ← ENNReal.ofReal_mul (mul_nonneg hC (Real.exp_nonneg _))]
  have h1r : 0 < 1 + r := by positivity
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ((inv_anti₀ (div_pos hr h1r) (by
    rw [Real.exp_neg]; linarith [inv_anti₀ h1r (by linarith [Real.add_one_le_exp r] :
      1 + r ≤ Real.exp r), show 1 - (1 + r)⁻¹ = r / (1 + r) by field_simp [h1r.ne']; ring])
    ).trans_eq (by rw [inv_div, add_div, div_self hr.ne', one_div, add_comm])) (by positivity))

end AsymptoticAndEmpiricalHelpers

section GeneralEmpiricalConcentration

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
    rintro w ⟨hm_ge, hdev⟩; let m : ℕ := armCount x (t + 1) (simTraj π w)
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
  refine (measureReal_mono hsub).trans ?_
  rw [← map_measureReal_apply hcurX_meas hA_meas, hmap_curX]
  exact gaussian_anytime_mean_bound (TauCeti.Probability.iIndepFun_eval_infinitePi _)
    (fun k ↦ (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ V.armLaw x) k).hasLaw) hδ'

@[nolint unusedArguments]
private lemma lem_bandit_0_core_of_eventually {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (hK : 1 ≤ K) (V : GaussianBandit K) (q : Fin (K + 1) → Measure 𝒵)
    [∀ x, IsProbabilityMeasure (q x)] (P : ℝ → GaussianBandit K → Measure (Fin (K + 1)))
    [∀ δ V', IsProbabilityMeasure (P δ V')] (π : ℝ → Policy K ℝ (Fin (K + 1)))
    (hctrl : ∀ δ r h, (π δ).ctrlStep r h = P δ (empBandit r h))
    {α p c_lo c_hi : ℝ} (hα : 0 < α) (hp : 0 ≤ p) (hc_lo : 0 < c_lo) (hc_hi : 0 < c_hi)
    (hlo : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ V' (x : Fin (K + 1)), x ≠ 0 →
      c_lo / ((max 1 |Real.log δ|) ^ α * (1 + max 0 (Real.log (max 1 |Real.log δ|))) ^ p) ≤
        (P δ V').real {x})
    (hhi : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ V' (x : Fin (K + 1)), x ≠ 0 →
      (P δ V').real {x} ≤
        c_hi * (1 + max 0 (Real.log (max 1 |Real.log δ|))) ^ p / (max 1 |Real.log δ|) ^ α)
    {ε γ : ℝ} (hε : 0 < ε) (hγ : 0 < γ) :
    ∃ r : ℝ → ℝ, (∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < r δ ∧
      (∀ t : ℕ, Nat.ceil (|Real.log δ| ^ (α + γ)) ≤ t →
        (trajLaw (π δ).dummyPolicy V.armLaw q).real
          {ω | ε < V.infDist (empBandit t (aliceHist t ω))} ≤
            2 * (K : ℝ) * Real.exp (-r δ * (t : ℝ)))) ∧
    (∀ β : ℝ, Tendsto (fun δ : ℝ ↦ |Real.log δ| ^ β *
      (2 * (K : ℝ) * Real.exp (-r δ * (Nat.ceil (|Real.log δ| ^ (α + γ)) : ℝ)) *
        (1 + 1 / r δ))) (𝓝[>] 0) (𝓝 0)) := by
  let L : ℝ → ℝ := fun δ ↦ max 1 |Real.log δ|
  let ell : ℝ → ℝ := fun δ ↦ 1 + max 0 (Real.log (L δ))
  let q_lo : ℝ → ℝ := fun δ ↦ c_lo / ((L δ) ^ α * (ell δ) ^ p)
  let q_hi : ℝ → ℝ := fun δ ↦ c_hi * (ell δ) ^ p / (L δ) ^ α
  let r : ℝ → ℝ := fun δ ↦ min ((3 / 32) * (q_lo δ ^ 2 / q_hi δ)) (q_lo δ * ε ^ 2 / 8)
  let c_rate : ℝ := min ((3 / 32) * (c_lo ^ 2 / c_hi)) (c_lo * ε ^ 2 / 8)
  have hc_rate : 0 < c_rate := lt_min (by positivity) (by positivity)
  let θ : ℝ := γ / (2 * (α + γ)); have hθ_pos : 0 < θ := by positivity
  have h1mθ : 0 ≤ 1 - θ := sub_nonneg.mpr ((div_lt_one (by positivity)).mpr (by linarith)).le
  have hL_tend : Tendsto L (𝓝[>] 0) atTop := tendsto_abs_log_nhdsGT_zero.congr'
    ((tendsto_abs_log_nhdsGT_zero.eventually (eventually_ge_atTop (1 : ℝ))).mono
      fun _ hδ ↦ (max_eq_right hδ).symm)
  obtain ⟨c_ell3, hc_ell3, hev_ell3⟩ :=
    eventually_rpow_le_rpow_div_one_add_max_log hγ (by positivity : 0 ≤ 3 * p)
  let C2 : ℝ := 16 * 3 ^ θ / (θ * c_lo * ε ^ 2)
  have hev_log_main : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ t : ℕ, Nat.ceil (|Real.log δ| ^ (α + γ)) ≤ t →
      1 ≤ (t : ℝ) * q_lo δ / 2 ∧ 2 * Real.log ((t : ℝ) + 2) ≤ (t : ℝ) * (q_lo δ * ε ^ 2 / 8) := by
    filter_upwards [tendsto_abs_log_nhdsGT_zero.eventually (eventually_ge_atTop (2 : ℝ)),
      hL_tend.eventually (eventually_const_le_rpow_div_one_add_max_log (c := 2 / c_lo) hγ hp),
      hL_tend.eventually (eventually_const_le_rpow_div_one_add_max_log (c := C2)
        (half_pos hγ) hp)] with δ hL2 h1 h2 t ht
    have hL_eq : L δ = |Real.log δ| := max_eq_right (by linarith)
    have hL_pos : 0 < L δ := by linarith
    have hell_pos : 0 < ell δ := by dsimp [ell]; positivity
    have hq_pos : 0 ≤ q_lo δ := by dsimp [q_lo, ell]; positivity
    have hq_mul (s : ℝ) : (L δ) ^ (α + s) * q_lo δ = c_lo * ((L δ) ^ s / (ell δ) ^ p) := by
      dsimp [q_lo, ell]; rw [Real.rpow_add hL_pos]
      field_simp [(Real.rpow_pos_of_pos hL_pos α).ne', (Real.rpow_pos_of_pos hell_pos p).ne']
    have ht_ge : (L δ) ^ (α + γ) ≤ (t : ℝ) :=
      hL_eq.symm ▸ (Nat.le_ceil _).trans (Nat.cast_le.mpr ht)
    have ht_one : (1 : ℝ) ≤ (t : ℝ) :=
      (Real.one_le_rpow (by linarith) (by positivity)).trans ht_ge
    refine ⟨?_, ?_⟩
    · have hq1 := (mul_le_mul_of_nonneg_left h1 hc_lo.le).trans_eq (hq_mul γ).symm
      rw [mul_div_cancel₀ _ hc_lo.ne'] at hq1
      linarith [mul_le_mul_of_nonneg_right ht_ge hq_pos]
    · have hlog_t : 2 * Real.log ((t : ℝ) + 2) ≤ (2 * 3 ^ θ / θ) * (t : ℝ) ^ θ := by
        have h1' := (log_le_rpow_div (by positivity : 0 < (t : ℝ) + 2) hθ_pos).trans
          (div_le_div_of_nonneg_right ((Real.rpow_le_rpow (by positivity)
            (by linarith : (t : ℝ) + 2 ≤ 3 * (t : ℝ)) hθ_pos.le).trans_eq
            (Real.mul_rpow (by norm_num) (by positivity))) hθ_pos.le)
        linarith [show 2 * (3 ^ θ * (t : ℝ) ^ θ / θ) = (2 * 3 ^ θ / θ) * (t : ℝ) ^ θ by ring]
      have ht_pow : (L δ) ^ (α + γ / 2) ≤ (t : ℝ) ^ (1 - θ) := by
        have hstep := Real.rpow_le_rpow (Real.rpow_nonneg hL_pos.le _) ht_ge h1mθ
        rwa [← Real.rpow_mul hL_pos.le, show (α + γ) * (1 - θ) = α + γ / 2 by
          dsimp [θ]; field_simp [(by positivity : α + γ ≠ 0)]; ring] at hstep
      have hcoef : 2 * 3 ^ θ / θ ≤ (t : ℝ) ^ (1 - θ) * (q_lo δ * ε ^ 2 / 8) := by
        have hq2 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ c_lo * ε ^ 2 / 8)
        rw [show (c_lo * ε ^ 2 / 8) * C2 = 2 * 3 ^ θ / θ by
            dsimp [C2]; field_simp [hc_lo.ne', hε.ne', hθ_pos.ne']; norm_num,
          show (c_lo * ε ^ 2 / 8) * ((L δ) ^ (γ / 2) / (1 + max 0 (Real.log (L δ))) ^ p) =
            (L δ) ^ (α + γ / 2) * (q_lo δ * ε ^ 2 / 8) by
            dsimp [q_lo, ell]; rw [Real.rpow_add hL_pos]; field_simp
              [(Real.rpow_pos_of_pos hL_pos α).ne', (Real.rpow_pos_of_pos hell_pos p).ne']] at hq2
        exact hq2.trans (mul_le_mul_of_nonneg_right ht_pow (by positivity))
      exact (hlog_t.trans (mul_le_mul_of_nonneg_right hcoef (by positivity))).trans_eq (by
        rw [mul_right_comm, ← Real.rpow_add (zero_lt_one.trans_le ht_one), sub_add_cancel,
          Real.rpow_one])
  refine ⟨r, ?_, fun β ↦ ?_⟩
  · filter_upwards [hlo, hhi, hev_log_main,
      tendsto_abs_log_nhdsGT_zero.eventually (eventually_ge_atTop (1 : ℝ))] with
      δ hlo_δ hhi_δ hlog_δ hL1
    have hq_hi_pos : 0 < q_hi δ := by dsimp [q_hi, ell, L]; positivity
    refine ⟨lt_min (by dsimp [q_lo, q_hi, ell, L]; positivity)
      (by dsimp [q_lo, ell, L]; positivity), fun t ht ↦ ?_⟩
    have hq_le : q_lo δ ≤ q_hi δ :=
      (hlo_δ ⟨0, rfl⟩ _ (one_fin_ne_zero hK)).trans (hhi_δ ⟨0, rfl⟩ _ (one_fin_ne_zero hK))
    have ht_pos : (0 : ℝ) < (t : ℝ) := zero_lt_one.trans_le
      ((Real.one_le_rpow hL1 (by positivity)).trans ((Nat.le_ceil _).trans (Nat.cast_le.mpr ht)))
    obtain ⟨hm_min, hlog_t⟩ := hlog_δ t ht
    refine ((measureReal_mono (s₂ := ⋃ x ∈ Finset.univ.erase (0 : Fin (K + 1)),
        ({ω | (armCount x (t + 1) ω : ℝ) < (t : ℝ) * q_lo δ / 2} ∪
          {ω | (t : ℝ) * q_lo δ / 2 ≤ (armCount x (t + 1) ω : ℝ) ∧
            ε < |trajEmpMean x (t + 1) ω - V.mean x|})) (fun ω hω ↦ by
      obtain ⟨x, hx, hdev⟩ := exists_arm_abs_sub_empMean_gt_of_infDist_gt hε hω
      exact Set.mem_biUnion hx <| (lt_or_ge (armCount x (t + 1) ω : ℝ)
        ((t : ℝ) * q_lo δ / 2)).elim Or.inl fun hge ↦ Or.inr ⟨hge, hdev⟩)
      (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le _ _)).trans
      ((Finset.sum_le_sum (g := fun _ ↦ 2 * Real.exp (-r δ * (t : ℝ))) fun x hx ↦ ?_).trans_eq
        (by rw [Finset.sum_const, card_erase_zero_fin, nsmul_eq_mul]; ring))
    have hx0 := (Finset.mem_erase.mp hx).1
    have hA : (trajLaw (π δ).dummyPolicy V.armLaw q).real
        {ω | (armCount x (t + 1) ω : ℝ) < (t : ℝ) * q_lo δ / 2} ≤ Real.exp (-r δ * (t : ℝ)) := by
      refine (gated_armCount_freedman_ge_le (π δ).dummyPolicy V q x (fun _ _ ↦ 1)
        (fun _ ↦ measurable_const) (fun _ _ ↦ ⟨zero_le_one, le_rfl⟩) t
        (v := (t : ℝ) * q_hi δ) (δ_fr := (t : ℝ) * q_lo δ / 2)
        (by dsimp [q_lo, ell, L]; positivity) (by positivity) (fun ω ↦ by
          simp only [one_mul, Policy.effectiveCtrl_dummyPolicy, hctrl]
          exact (Finset.sum_le_sum fun _ _ ↦ hhi_δ _ x hx0).trans_eq
            (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]))
        (fun ω hω ↦ by
          simp only [one_mul, Policy.effectiveCtrl_dummyPolicy, hctrl, Finset.sum_sub_distrib]
          have h1 := (Finset.sum_le_sum (s := Finset.range t)
            fun k _ ↦ hlo_δ (empBandit k (aliceHist k ω)) x hx0).trans_eq'
            (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm])
          rw [Set.mem_ofPred_eq, armCount_def, Finset.sum_range_succ'] at hω; push_cast at hω
          linarith [show (0 : ℝ) ≤ if (ω 0).1 = x then 1 else 0 by split_ifs <;> norm_num])).trans
        (Real.exp_le_exp.mpr ?_)
      have hden : 2 * ((t : ℝ) * q_hi δ + 2 * ((t : ℝ) * q_lo δ / 2) / 3) ≤
          (8 / 3) * (t : ℝ) * q_hi δ := by nlinarith [mul_le_mul_of_nonneg_left hq_le ht_pos.le]
      rw [neg_div, neg_mul]
      exact neg_le_neg ((mul_le_mul_of_nonneg_right (min_le_left _ _) ht_pos.le).trans
        ((show (3 / 32) * (q_lo δ ^ 2 / q_hi δ) * (t : ℝ) = ((t : ℝ) * q_lo δ / 2) ^ 2 /
            ((8 / 3) * (t : ℝ) * q_hi δ) by field_simp [hq_hi_pos.ne', ht_pos.ne']; ring).trans_le
          (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)))
    have hB : (trajLaw (π δ).dummyPolicy V.armLaw q).real
        {ω | (t : ℝ) * q_lo δ / 2 ≤ (armCount x (t + 1) ω : ℝ) ∧
          ε < |trajEmpMean x (t + 1) ω - V.mean x|} ≤ Real.exp (-r δ * (t : ℝ)) := by
      have hlog_12 : Real.log (((t : ℝ) + 1) * ((t : ℝ) + 2)) ≤ 2 * Real.log ((t : ℝ) + 2) :=
        (Real.log_le_log (by positivity) (by nlinarith : ((t : ℝ) + 1) * ((t : ℝ) + 2) ≤
          ((t : ℝ) + 2) ^ (2 : ℕ))).trans_eq (by rw [Real.log_pow]; ring)
      exact (trajEmpMean_dev_of_armCount_ge_bound V q (π δ).dummyPolicy (x := x) (t := t)
        hm_min hε (Real.exp_pos (-(q_lo δ * ε ^ 2 / 8) * (t : ℝ)))
        (by rw [Real.log_exp]; linarith)).trans (Real.exp_le_exp.mpr (by
          linarith [mul_le_mul_of_nonneg_right
            (min_le_right _ _ : r δ ≤ q_lo δ * ε ^ 2 / 8) ht_pos.le]))
    exact (measureReal_union_le _ _).trans (by linarith)
  · have h0 := (((tendsto_rpow_mul_exp_neg_rpow_atTop (mul_pos hc_rate hc_ell3) (half_pos hγ)
      (M := β)).add ((tendsto_rpow_mul_exp_neg_rpow_atTop (mul_pos hc_rate hc_ell3)
      (half_pos hγ) (M := β + α + 3 * p + 1)).const_mul (1 / c_rate))).const_mul
      (2 * (K : ℝ))).comp tendsto_abs_log_nhdsGT_zero
    rw [mul_zero, add_zero, mul_zero] at h0
    refine squeeze_zero' (Eventually.of_forall fun δ ↦ by
        dsimp only [r, q_lo, q_hi, ell, L]; positivity) ?_ h0
    filter_upwards [tendsto_abs_log_nhdsGT_zero.eventually (eventually_ge_atTop (1 : ℝ)),
      hL_tend.eventually hev_ell3] with δ hL1 hell3
    have hL_eq : L δ = |Real.log δ| := max_eq_right hL1; have hL_pos : 0 < L δ := (by linarith)
    have hell_pos : 0 < ell δ := by dsimp [ell]; positivity
    have hr_ge : c_rate / ((L δ) ^ α * (ell δ) ^ (3 * p)) ≤ r δ := by
      refine le_min ?_ ?_
      · refine (div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)).trans_eq ?_
        have he3 : ((ell δ) ^ p) ^ 2 * (ell δ) ^ p = (ell δ) ^ (3 * p) := by
          rw [sq, ← Real.rpow_add hell_pos, ← Real.rpow_add hell_pos]; congr 1; ring
        dsimp [q_lo, q_hi]; rw [div_pow, mul_pow, div_div_div_eq, ← he3, sq]
        field_simp [(Real.rpow_pos_of_pos hL_pos α).ne',
          (Real.rpow_pos_of_pos hell_pos p).ne', hc_hi.ne']
      · have hp3 : (ell δ) ^ p ≤ (ell δ) ^ (3 * p) := Real.rpow_le_rpow_of_exponent_le
          (le_add_of_nonneg_right (le_max_left _ _)) (by linarith)
        exact (div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)).trans
          ((div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left hp3 (by positivity))).trans_eq (by dsimp [q_lo]; ring))
    have hr_pos : 0 < r δ := lt_of_lt_of_le (by positivity) hr_ge
    have hell_le : ell δ ≤ L δ := by
      dsimp [ell]
      linarith [max_le (by linarith : (0 : ℝ) ≤ L δ - 1) (Real.log_le_sub_one_of_pos hL_pos)]
    have hpoly : (L δ) ^ α * (ell δ) ^ (3 * p) ≤ (L δ) ^ (α + 3 * p + 1) :=
      ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hell_le (by positivity))
        (Real.rpow_nonneg hL_pos.le α)).trans_eq
        (Real.rpow_add hL_pos α (3 * p)).symm).trans
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
    have h1_div_r : 1 + 1 / r δ ≤ 1 + (1 / c_rate) * |Real.log δ| ^ (α + 3 * p + 1) := by
      rw [← hL_eq, one_div c_rate]
      exact add_le_add le_rfl (((one_div_le_one_div_of_le (by positivity) hr_ge).trans_eq
        (one_div_div _ _)).trans ((div_le_div_of_nonneg_right hpoly hc_rate.le).trans_eq
          (div_eq_inv_mul _ _)))
    have hexp_le : Real.exp (-r δ * (Nat.ceil (|Real.log δ| ^ (α + γ)) : ℝ)) ≤
        Real.exp (-(c_rate * c_ell3) * |Real.log δ| ^ (γ / 2)) := by
      refine Real.exp_le_exp.mpr ?_; rw [neg_mul, neg_mul, neg_le_neg_iff, ← hL_eq]
      exact ((mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left hell3 hc_rate.le)).trans
        ((show (c_rate / ((L δ) ^ α * (ell δ) ^ (3 * p))) * (L δ) ^ (α + γ) =
            c_rate * ((L δ) ^ γ / (ell δ) ^ (3 * p)) by rw [Real.rpow_add hL_pos α γ]; field_simp
              [(Real.rpow_pos_of_pos hL_pos α).ne', (Real.rpow_pos_of_pos hell_pos (3 * p)).ne']
          ).symm.trans_le (mul_le_mul hr_ge (Nat.le_ceil _) (by positivity) hr_pos.le))
    have hrp : |Real.log δ| ^ β * |Real.log δ| ^ (α + 3 * p + 1) =
        |Real.log δ| ^ (β + α + 3 * p + 1) := by
      rw [← Real.rpow_add (by linarith : 0 < |Real.log δ|)]; congr 1; ring
    refine (mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hexp_le
      (by positivity)) h1_div_r (by positivity) (by positivity))
      (Real.rpow_nonneg (abs_nonneg _) _)).trans_eq ?_
    simp only [Function.comp_apply]; rw [← mul_assoc, mul_right_comm (|Real.log δ| ^ β),
      mul_add, mul_one, mul_left_comm (|Real.log δ| ^ β), hrp]; ring

/-- Series concentration bound for empirical bandit estimation under eventually valid
polylogarithmic arm-sampling rates. -/
theorem lem_bandit_0_tsum_of_eventually {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (hK : 1 ≤ K) (V : GaussianBandit K) (q : Fin (K + 1) → Measure 𝒵)
    [∀ x, IsProbabilityMeasure (q x)] (P : ℝ → GaussianBandit K → Measure (Fin (K + 1)))
    [∀ δ V', IsProbabilityMeasure (P δ V')] (π : ℝ → Policy K ℝ (Fin (K + 1)))
    (hctrl : ∀ δ r h, (π δ).ctrlStep r h = P δ (empBandit r h))
    {α p c_lo c_hi : ℝ} (hα : 0 < α) (hp : 0 ≤ p) (hc_lo : 0 < c_lo) (hc_hi : 0 < c_hi)
    (hlo : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ V' (x : Fin (K + 1)), x ≠ 0 →
      c_lo / ((max 1 |Real.log δ|) ^ α * (1 + max 0 (Real.log (max 1 |Real.log δ|))) ^ p) ≤
        (P δ V').real {x})
    (hhi : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ V' (x : Fin (K + 1)), x ≠ 0 →
      (P δ V').real {x} ≤
        c_hi * (1 + max 0 (Real.log (max 1 |Real.log δ|))) ^ p / (max 1 |Real.log δ|) ^ α)
    {ε γ : ℝ} (hε : 0 < ε) (hγ : 0 < γ) (β : ℝ) :
    Tendsto (fun δ : ℝ ↦ |Real.log δ| ^ β *
      ∑' j : ℕ, (trajLaw (π δ).dummyPolicy V.armLaw q).real
        {ω | ε < V.infDist (empBandit (Nat.ceil (|Real.log δ| ^ (α + γ)) + j)
          (aliceHist (Nat.ceil (|Real.log δ| ^ (α + γ)) + j) ω))}) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨r, hmain, hub⟩ :=
    lem_bandit_0_core_of_eventually hK V q P π hctrl hα hp hc_lo hc_hi hlo hhi hε hγ
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ mul_nonneg
    (Real.rpow_nonneg (abs_nonneg _) _) (tsum_nonneg fun _ ↦ measureReal_nonneg)) ?_ (hub β)
  filter_upwards [hmain] with δ ⟨hr_pos, hbd⟩
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (abs_nonneg _) _)
  let R₀ := Nat.ceil (|Real.log δ| ^ (α + γ))
  have hsum_maj : Summable fun j : ℕ ↦ 2 * (K : ℝ) * Real.exp (-r δ * ((R₀ + j : ℕ) : ℝ)) := by
    simp_rw [exp_neg_mul_nat_add, ← mul_assoc]
    exact (summable_geometric_of_lt_one (Real.exp_nonneg _)
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hr_pos))).mul_left _
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ENNReal.ofReal_tsum_of_nonneg (fun _ ↦
    measureReal_nonneg) (hsum_maj.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) fun j ↦
      hbd (R₀ + j) (Nat.le_add_right _ _))]
  exact (tsum_le_tsum fun j ↦
    ENNReal.ofReal_le_ofReal (hbd (R₀ + j) (Nat.le_add_right _ _))).trans
    (tsum_ennreal_ofReal_exp_le (C := 2 * (K : ℝ)) (by positivity) hr_pos R₀)

/-- General empirical bandit uniform-concentration tail bound under eventually valid
polylogarithmic arm-sampling rates. -/
theorem lem_bandit_0_general_of_eventually {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (hK : 1 ≤ K) (V : GaussianBandit K) (q : Fin (K + 1) → Measure 𝒵)
    [∀ x, IsProbabilityMeasure (q x)] (P : ℝ → GaussianBandit K → Measure (Fin (K + 1)))
    [∀ δ V', IsProbabilityMeasure (P δ V')] (π : ℝ → Policy K ℝ (Fin (K + 1)))
    (hctrl : ∀ δ r h, (π δ).ctrlStep r h = P δ (empBandit r h))
    {α p c_lo c_hi : ℝ} (hα : 0 < α) (hp : 0 ≤ p) (hc_lo : 0 < c_lo) (hc_hi : 0 < c_hi)
    (hlo : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ V' (x : Fin (K + 1)), x ≠ 0 →
      c_lo / ((max 1 |Real.log δ|) ^ α * (1 + max 0 (Real.log (max 1 |Real.log δ|))) ^ p) ≤
        (P δ V').real {x})
    (hhi : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ V' (x : Fin (K + 1)), x ≠ 0 →
      (P δ V').real {x} ≤
        c_hi * (1 + max 0 (Real.log (max 1 |Real.log δ|))) ^ p / (max 1 |Real.log δ|) ^ α)
    {ε γ : ℝ} (hε : 0 < ε) (hγ : 0 < γ) (β : ℝ) :
    Tendsto (fun δ : ℝ ↦ |Real.log δ| ^ β *
      (trajLaw (π δ).dummyPolicy V.armLaw q).real
        {ω | ∃ t : ℕ, |Real.log δ| ^ (α + γ) ≤ (t : ℝ) ∧
          ε < V.infDist (empBandit t (aliceHist t ω))}) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨r, hmain, hub⟩ :=
    lem_bandit_0_core_of_eventually hK V q P π hctrl hα hp hc_lo hc_hi hlo hhi hε hγ
  refine squeeze_zero' (Eventually.of_forall fun _ ↦
      mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) measureReal_nonneg) ?_ (hub β)
  filter_upwards [hmain] with δ ⟨hr_pos, hbd⟩
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (abs_nonneg _) _)
  let R₀ := Nat.ceil (|Real.log δ| ^ (α + γ))
  have hsub_u : {ω : ℕ → StepCoord K ℝ 𝒵 | ∃ t : ℕ, |Real.log δ| ^ (α + γ) ≤ (t : ℝ) ∧
        ε < V.infDist (empBandit t (aliceHist t ω))} ⊆
      ⋃ j : ℕ, {ω | ε < V.infDist (empBandit (R₀ + j) (aliceHist (R₀ + j) ω))} := by
    rintro ω ⟨t, ht, hd⟩; obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (Nat.ceil_le.mpr ht)
    exact Set.mem_iUnion.mpr ⟨j, hj ▸ hd⟩
  have henn := (measure_mono hsub_u).trans ((measure_iUnion_le _).trans ((tsum_le_tsum fun j ↦
    (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm.trans_le
      (ENNReal.ofReal_le_ofReal (hbd (R₀ + j) (Nat.le_add_right _ _)))).trans
    (tsum_ennreal_ofReal_exp_le (C := 2 * (K : ℝ)) (by positivity) hr_pos R₀)))
  rw [Measure.real_def]; exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    henn).trans_eq (ENNReal.toReal_ofReal (by positivity))

/-- General empirical bandit uniform-concentration tail bound under polylogarithmic
arm-sampling rates on `(0, 1)`. -/
theorem lem_bandit_0_general {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (hK : 1 ≤ K) (V : GaussianBandit K) (q : Fin (K + 1) → Measure 𝒵)
    [∀ x, IsProbabilityMeasure (q x)] (P : ℝ → GaussianBandit K → Measure (Fin (K + 1)))
    [∀ δ V', IsProbabilityMeasure (P δ V')] (π : ℝ → Policy K ℝ (Fin (K + 1)))
    (hctrl : ∀ δ r h, (π δ).ctrlStep r h = P δ (empBandit r h))
    {α p c_lo c_hi : ℝ} (hα : 0 < α) (hp : 0 ≤ p) (hc_lo : 0 < c_lo) (hc_hi : 0 < c_hi)
    (hlo : ∀ δ ∈ Set.Ioo 0 1, ∀ V' (x : Fin (K + 1)), x ≠ 0 →
      c_lo / ((max 1 |Real.log δ|) ^ α * (1 + max 0 (Real.log (max 1 |Real.log δ|))) ^ p) ≤
        (P δ V').real {x})
    (hhi : ∀ δ ∈ Set.Ioo 0 1, ∀ V' (x : Fin (K + 1)), x ≠ 0 →
      (P δ V').real {x} ≤
        c_hi * (1 + max 0 (Real.log (max 1 |Real.log δ|))) ^ p / (max 1 |Real.log δ|) ^ α)
    {ε γ : ℝ} (hε : 0 < ε) (hγ : 0 < γ) (β : ℝ) :
    Tendsto (fun δ : ℝ ↦ |Real.log δ| ^ β *
      (trajLaw (π δ).dummyPolicy V.armLaw q).real
        {ω | ∃ t : ℕ, |Real.log δ| ^ (α + γ) ≤ (t : ℝ) ∧
          ε < V.infDist (empBandit t (aliceHist t ω))}) (𝓝[>] 0) (𝓝 0) :=
  lem_bandit_0_general_of_eventually hK V q P π hctrl hα hp hc_lo hc_hi
    (Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) hlo)
    (Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) hhi) hε hγ β

end GeneralEmpiricalConcentration

section CTrackEmpiricalConcentration

private lemma cTrackArmDist_real_bounds {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (q x)] (ζ : ℝ)
    (hK : 1 ≤ K) (hζ : 0 < ζ) (hζK : (K : ℝ) * ζ ≤ 1 / 2)
    (hχ : ∀ x ≠ 0, chiSqDiv (q x) (q 0) ≠ ∞)
    (hno : ¬ ∃ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w ∧ nonNullMix w q = q 0)
    (η δ : ℝ) (V' : GaussianBandit K) {x : Fin (K + 1)} (hx : x ≠ 0) :
    (ζ / 4) / ((max 1 |Real.log δ|) ^ (1 : ℝ) *
        (1 + max 0 (Real.log (max 1 |Real.log δ|))) ^ (1 : ℝ)) ≤
      (cTrackArmDist q ζ hK hζ hζK hχ hno η δ V').real {x} ∧
    (cTrackArmDist q ζ hK hζ hζK hχ hno η δ V').real {x} ≤
      (1 : ℝ) * (1 + max 0 (Real.log (max 1 |Real.log δ|))) ^ (1 : ℝ) /
        (max 1 |Real.log δ|) ^ (1 : ℝ) := by
  simp only [Real.rpow_one, one_mul]
  let L := max 1 |Real.log δ|; let ell := 1 + max 0 (Real.log L)
  let w_V' := cTrackWeights q ζ hK hζ hζK hχ hno V'
  rw [cTrackArmDist_real_singleton, ite_eq_right_iff.mpr fun h ↦ absurd h hx]
  have hw := (IsZetaWeights_def _ _).mp (cTrackWeights_isZetaWeights q ζ hK hζ hζK hχ hno V')
  have hw_hi : (w_V' x : ℝ) ≤ 1 := by
    linarith [Finset.single_le_sum (fun y _ ↦ (w_V' y).coe_nonneg) (Finset.mem_univ x),
      show ∑ y : Fin (K + 1), (w_V' y : ℝ) = 1 from by simpa using congrArg NNReal.toReal hw.1.2]
  have hα_lo : (1 / 4) / (L * ell) ≤ (cTrackAlpha q ζ hK hζ hζK hχ hno η δ V' : ℝ) := by
    refine le_trans ?_ (alphaLo_le_cTrackAlpha q ζ hK hζ hζK hχ hno η δ V')
    rw [alphaLo_def]
    exact le_min (div_le_self (by norm_num) (one_le_mul_of_one_le_of_one_le (le_max_left _ _)
      (le_add_of_nonneg_right (le_max_left _ _))))
      (div_le_div_of_nonneg_right (by norm_num) (by positivity))
  exact ⟨(show (ζ / 4) / (L * ell) = ((1 / 4) / (L * ell)) * ζ by ring).trans_le
    (mul_le_mul hα_lo (hw.2 x hx) hζ.le (cTrackAlpha _ _ _ _ _ _ _ _ _ _).coe_nonneg),
    (mul_le_mul ((cTrackAlpha_le_alphaHi _ _ _ _ _ _ _ _ _ _).trans (by
      rw [alphaHi_def]; exact min_le_right _ _)) hw_hi (w_V' x).coe_nonneg
      (by positivity)).trans_eq (mul_one _)⟩

/-- Uniform empirical bandit `infDist` tail bound for `cTrackPolicy.dummyPolicy`. -/
theorem cTrackPolicy_infDist_tail {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (hK : 1 ≤ K) (V : GaussianBandit K) (q : Fin (K + 1) → Measure 𝒵)
    [∀ x, IsProbabilityMeasure (q x)] (ζ : ℝ) (hζ : 0 < ζ) (hζK : (K : ℝ) * ζ ≤ 1 / 2)
    (hχ : ∀ x ≠ 0, chiSqDiv (q x) (q 0) ≠ ∞)
    (hno : ¬ ∃ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w ∧ nonNullMix w q = q 0)
    (η : ℝ) {ε γ : ℝ} (hε : 0 < ε) (hγ : 0 < γ) (β : ℝ) :
    Tendsto (fun δ : ℝ ↦ |Real.log δ| ^ β *
      (trajLaw (cTrackPolicy q ζ hK hζ hζK hχ hno η δ).dummyPolicy V.armLaw q).real
        {ω | ∃ t : ℕ, |Real.log δ| ^ (1 + γ) ≤ (t : ℝ) ∧
          ε < V.infDist (empBandit t (aliceHist t ω))}) (𝓝[>] 0) (𝓝 0) :=
  lem_bandit_0_general hK V q (cTrackArmDist q ζ hK hζ hζK hχ hno η)
    (cTrackPolicy q ζ hK hζ hζK hχ hno η) (cTrackPolicy_ctrlStep_apply q ζ hK hζ hζK hχ hno η)
    zero_lt_one zero_le_one (by positivity) zero_lt_one
    (fun δ _ V' x hx ↦ (cTrackArmDist_real_bounds q ζ hK hζ hζK hχ hno η δ V' hx).1)
    (fun δ _ V' x hx ↦ (cTrackArmDist_real_bounds q ζ hK hζ hζK hχ hno η δ V' hx).2) hε hγ β

/-- Series `infDist` tail bound for `cTrackPolicy.dummyPolicy`. -/
theorem cTrackPolicy_infDist_tsum_tail {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (hK : 1 ≤ K) (V : GaussianBandit K) (q : Fin (K + 1) → Measure 𝒵)
    [∀ x, IsProbabilityMeasure (q x)] (ζ : ℝ) (hζ : 0 < ζ) (hζK : (K : ℝ) * ζ ≤ 1 / 2)
    (hχ : ∀ x ≠ 0, chiSqDiv (q x) (q 0) ≠ ∞)
    (hno : ¬ ∃ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w ∧ nonNullMix w q = q 0)
    (η : ℝ) {ε γ : ℝ} (hε : 0 < ε) (hγ : 0 < γ) (β : ℝ) :
    Tendsto (fun δ : ℝ ↦ |Real.log δ| ^ β *
      ∑' j : ℕ, (trajLaw (cTrackPolicy q ζ hK hζ hζK hχ hno η δ).dummyPolicy V.armLaw q).real
        {ω | ε < V.infDist (empBandit (Nat.ceil (|Real.log δ| ^ (1 + γ)) + j)
          (aliceHist (Nat.ceil (|Real.log δ| ^ (1 + γ)) + j) ω))}) (𝓝[>] 0) (𝓝 0) :=
  lem_bandit_0_tsum_of_eventually hK V q (cTrackArmDist q ζ hK hζ hζK hχ hno η)
    (cTrackPolicy q ζ hK hζ hζK hχ hno η) (cTrackPolicy_ctrlStep_apply q ζ hK hζ hζK hχ hno η)
    zero_lt_one zero_le_one (by positivity) zero_lt_one
    (Eventually.of_forall fun δ V' x hx ↦
      (cTrackArmDist_real_bounds q ζ hK hζ hζK hχ hno η δ V' hx).1)
    (Eventually.of_forall fun δ V' x hx ↦
      (cTrackArmDist_real_bounds q ζ hK hζ hζK hχ hno η δ V' hx).2) hε hγ β

/-- Round-`t` error event for regularized C-tracking: either the empirical bandit, its optimal
weights, or its relative mixing weight deviates by more than `ε` from those at `V`. -/
def cTrackErrorEvent {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (q x)] (ζ : ℝ)
    (hK : 1 ≤ K) (hζ : 0 < ζ) (hζK : (K : ℝ) * ζ ≤ 1 / 2)
    (hχ : ∀ x ≠ 0, chiSqDiv (q x) (q 0) ≠ ∞)
    (hno : ¬ ∃ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w ∧ nonNullMix w q = q 0)
    (η δ : ℝ) (V : GaussianBandit K) (ε : ℝ) (t : ℕ) (ω : ℕ → StepCoord K ℝ 𝒵) : Prop :=
  ε < V.infDist (empBandit t (aliceHist t ω)) ∨
    ε < dist (cTrackWeights q ζ hK hζ hζK hχ hno (empBandit t (aliceHist t ω)))
      (cTrackWeights q ζ hK hζ hζK hχ hno V) ∨
    ε < |(cTrackAlpha q ζ hK hζ hζK hχ hno η δ (empBandit t (aliceHist t ω)) : ℝ) /
      (cTrackAlpha q ζ hK hζ hζK hχ hno η δ V : ℝ) - 1|

lemma cTrackErrorEvent_def {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (q x)] (ζ : ℝ)
    (hK : 1 ≤ K) (hζ : 0 < ζ) (hζK : (K : ℝ) * ζ ≤ 1 / 2)
    (hχ : ∀ x ≠ 0, chiSqDiv (q x) (q 0) ≠ ∞)
    (hno : ¬ ∃ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w ∧ nonNullMix w q = q 0)
    (η δ : ℝ) (V : GaussianBandit K) (ε : ℝ) (t : ℕ) (ω : ℕ → StepCoord K ℝ 𝒵) :
    cTrackErrorEvent q ζ hK hζ hζK hχ hno η δ V ε t ω ↔
      ε < V.infDist (empBandit t (aliceHist t ω)) ∨
        ε < dist (cTrackWeights q ζ hK hζ hζK hχ hno (empBandit t (aliceHist t ω)))
          (cTrackWeights q ζ hK hζ hζK hχ hno V) ∨
        ε < |(cTrackAlpha q ζ hK hζ hζK hχ hno η δ (empBandit t (aliceHist t ω)) : ℝ) /
          (cTrackAlpha q ζ hK hζ hζK hχ hno η δ V : ℝ) - 1| := Iff.rfl

private lemma regAltNum_cTrackWeights_pos {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (q x)] (ζ : ℝ)
    (hK : 1 ≤ K) (hζ : 0 < ζ) (hζK : (K : ℝ) * ζ ≤ 1 / 2)
    (hχ : ∀ x ≠ 0, chiSqDiv (q x) (q 0) ≠ ∞)
    (hno : ¬ ∃ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w ∧ nonNullMix w q = q 0)
    (V' : GaussianBandit K) :
    0 < regAltNum ζ V' (cTrackWeights q ζ hK hζ hζK hχ hno V') := by
  have hw := (IsZetaWeights_def _ _).mp (cTrackWeights_isZetaWeights q ζ hK hζ hζK hχ hno V')
  rw [regAltNum_def, regAltNumReal_def, ← contAltValue_def]
  exact add_pos_of_nonneg_of_pos (contAltValue_nonneg _ _) (mul_pos hζ
    (lt_of_lt_of_le (Real.sqrt_pos.mpr (hζ.trans_le (hw.2 _ (one_fin_ne_zero hK))))
      (Finset.single_le_sum (f := fun x ↦ Real.sqrt (cTrackWeights q ζ hK hζ hζK hχ hno V' x : ℝ))
        (fun _ _ ↦ Real.sqrt_nonneg _)
        (Finset.mem_erase.mpr ⟨one_fin_ne_zero hK, Finset.mem_univ _⟩))))

private lemma exists_infDist_ball_cTrackErrorEvent_false {K : ℕ} {𝒵 : Type*}
    [MeasurableSpace 𝒵] (hK : 1 ≤ K) (q : Fin (K + 1) → Measure 𝒵)
    [∀ x, IsProbabilityMeasure (q x)] (ζ : ℝ) (hζ : 0 < ζ) (hζK : (K : ℝ) * ζ ≤ 1 / 2)
    (hχ : ∀ x ≠ 0, chiSqDiv (q x) (q 0) ≠ ∞)
    (hno : ¬ ∃ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w ∧ nonNullMix w q = q 0)
    {η : ℝ} (hη : 0 < η) (V : GaussianBandit K) {ε : ℝ} (hε : 0 < ε) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ ε ∧ ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ V' : GaussianBandit K,
      V.infDist V' ≤ ε₀ →
        dist (cTrackWeights q ζ hK hζ hζK hχ hno V') (cTrackWeights q ζ hK hζ hζK hχ hno V) ≤ ε ∧
          |(cTrackAlpha q ζ hK hζ hζK hχ hno η δ V' : ℝ) /
            (cTrackAlpha q ζ hK hζ hζK hχ hno η δ V : ℝ) - 1| ≤ ε := by
  obtain ⟨r₀, hr₀, hev_raw⟩ := cTrackAlpha_eq_rawAlpha_eventually q ζ hK hζ hζK hχ hno hη V
  let w_fn := cTrackWeights q ζ hK hζ hζK hχ hno
  have hw := continuous_cTrackWeights q ζ hK hζ hζK hχ hno
  obtain ⟨r₁, hr₁, hr₁_w⟩ := Metric.continuousAt_iff.mp hw.continuousAt ε hε
  obtain ⟨c₀, hc₀_pos, hc₀_le⟩ := exists_pos_inf_chiSqDiv_of_no_null_mixture hK hχ hno
  have hchi_pos V' : 0 < (chiSqDiv (nonNullMix (w_fn V') q) (q 0)).toReal :=
    hc₀_pos.trans_le (hc₀_le _ ((IsZetaWeights_def _ _).mp
      (cTrackWeights_isZetaWeights q ζ hK hζ hζK hχ hno V')).1)
  have hreg : Continuous fun V' ↦ regAltNum ζ V' (w_fn V') :=
    ((continuous_contAltValue.comp (continuous_id.prodMk hw)).add ((continuous_finsetSum
      (Finset.univ.erase (0 : Fin (K + 1))) fun x _ ↦ Real.continuous_sqrt.comp
        (continuous_cTrackWeights_coe q ζ hK hζ hζK hχ hno x)).const_mul ζ)).congr fun V' ↦ by
      rw [regAltNum_def, regAltNumReal_def, ← contAltValue_def]; rfl
  let G := rawAlpha q ζ hK hζ hζK hχ hno η (Real.exp (-1))
  have hG_eq : G = fun V' ↦
      (2 * η / (chiSqDiv (nonNullMix (w_fn V') q) (q 0)).toReal) * regAltNum ζ V' (w_fn V') :=
    funext fun V' ↦ by dsimp only [G, w_fn]; rw [rawAlpha_def]; simp
  have hG_cont : Continuous G := by
    rw [hG_eq]; exact (continuous_const.div ((continuous_toReal_chiSqDiv_nonNullMix hχ).comp hw)
      fun V' ↦ (hchi_pos V').ne').mul hreg
  have hG_pos : 0 < G V := by
    rw [hG_eq]; exact mul_pos (div_pos (by positivity) (hchi_pos V))
      (regAltNum_cTrackWeights_pos q ζ hK hζ hζK hχ hno V)
  obtain ⟨r₂, hr₂, hr₂_a⟩ := Metric.continuousAt_iff.mp (continuous_abs.continuousAt.comp
    ((hG_cont.continuousAt.div_const (G V)).sub
      (continuousAt_const : ContinuousAt (fun _ : GaussianBandit K ↦ (1 : ℝ)) V))) ε hε
  refine ⟨min ε (min r₀ (min (r₁ / 2) (r₂ / 2))),
    lt_min hε (lt_min hr₀ (lt_min (half_pos hr₁) (half_pos hr₂))), min_le_left _ _, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one, hev_raw] with δ hδ01 hraw V' hdist
  have ha_eq : (cTrackAlpha q ζ hK hζ hζK hχ hno η δ V' : ℝ) /
      (cTrackAlpha q ζ hK hζ hζK hχ hno η δ V : ℝ) = G V' / G V := by
    rw [hraw V' (hdist.trans ((min_le_right _ _).trans (min_le_left _ _))),
      hraw V (by rw [← dist_gaussianBandit_eq_infDist, dist_self]; exact hr₀.le)]
    simp only [G, rawAlpha_def]; field_simp [(abs_pos.mpr (Real.log_neg hδ01.1 hδ01.2).ne).ne']
  have hd2 : dist V' V < min r₁ r₂ :=
    (by rw [dist_comm, dist_gaussianBandit_eq_infDist] : dist V' V = V.infDist V') ▸
      hdist.trans_lt ((min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt
        (lt_min (min_lt_of_left_lt (half_lt_self hr₁)) (min_lt_of_right_lt (half_lt_self hr₂)))))
  have h2 := hr₂_a (hd2.trans_le (min_le_right _ _))
  dsimp only [Function.comp_apply, Pi.sub_apply] at h2
  rw [Real.dist_eq, div_self hG_pos.ne', sub_self, abs_zero, sub_zero, abs_abs] at h2
  exact ⟨(hr₁_w (hd2.trans_le (min_le_left _ _))).le, ha_eq ▸ h2.le⟩

/-- Empirical convergence of regularized C-tracking parameters under
`cTrackPolicy.dummyPolicy`. -/
theorem lem_bandit_0_cTrackPolicy {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (hK : 1 ≤ K) (V : GaussianBandit K) (q : Fin (K + 1) → Measure 𝒵)
    [∀ x, IsProbabilityMeasure (q x)] (ζ : ℝ) (hζ : 0 < ζ) (hζK : (K : ℝ) * ζ ≤ 1 / 2)
    (hχ : ∀ x ≠ 0, chiSqDiv (q x) (q 0) ≠ ∞)
    (hno : ¬ ∃ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w ∧ nonNullMix w q = q 0)
    {η : ℝ} (hη : 0 < η) {ε γ : ℝ} (hε : 0 < ε) (hγ : 0 < γ) (β : ℝ) :
    Tendsto (fun δ : ℝ ↦ |Real.log δ| ^ β *
      (trajLaw (cTrackPolicy q ζ hK hζ hζK hχ hno η δ).dummyPolicy V.armLaw q).real
        {ω | ∃ t : ℕ, |Real.log δ| ^ (1 + γ) ≤ (t : ℝ) ∧
          cTrackErrorEvent q ζ hK hζ hζK hχ hno η δ V ε t ω}) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨ε₀, hε₀, hε₀_le, hev⟩ :=
    exists_infDist_ball_cTrackErrorEvent_false hK q ζ hζ hζK hχ hno hη V hε
  refine squeeze_zero' (Eventually.of_forall fun _ ↦
      mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) measureReal_nonneg) ?_
    (cTrackPolicy_infDist_tail hK V q ζ hζ hζK hχ hno η hε₀ hγ β)
  filter_upwards [hev] with δ hball
  refine mul_le_mul_of_nonneg_left (measureReal_mono (fun ω ⟨t, ht, herr⟩ ↦ ⟨t, ht, ?_⟩)
    (measure_ne_top _ _)) (Real.rpow_nonneg (abs_nonneg _) _)
  by_contra! hle; obtain ⟨hw, ha⟩ := hball (empBandit t (aliceHist t ω)) hle
  rcases herr with h1 | h2 | h3
  exacts [not_lt_of_ge (hle.trans hε₀_le) h1, not_lt_of_ge hw h2, not_lt_of_ge ha h3]

end CTrackEmpiricalConcentration

section QuadraticStoppingLowerBound

private lemma eventually_mul_banditLogTerm_le {A B ε : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hε : 0 < ε) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ m : ℕ, (m : ℝ) ≤ B * |Real.log δ| ^ 2 →
      A * banditLogTerm m ≤ ε * |Real.log δ| := by
  filter_upwards [tendsto_abs_log_nhdsGT_zero.eventually (eventually_ge_atTop (1 : ℝ)),
    tendsto_abs_log_nhdsGT_zero.eventually ((tendsto_id.const_mul_atTop (half_pos hε)).eventually
      (eventually_ge_atTop (A * (2 * Real.log (B + 1))))),
    tendsto_abs_log_nhdsGT_zero.eventually (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)
      ).const_mul_atTop (half_pos hε)).eventually (eventually_ge_atTop (8 * A)))] with
    δ hL1 hL_c hL_r m hm
  rcases eq_or_ne m 0 with rfl | hm0
  · rw [banditLogTerm_zero, mul_zero]; positivity
  have hL_pos : 0 < |Real.log δ| := by linarith
  have hpoly : (m : ℝ) ^ 2 + (m : ℝ) ≤ (B + 1) ^ 2 * |Real.log δ| ^ 4 := by
    nlinarith [pow_le_pow_left₀ (Nat.cast_nonneg m) hm 2, sq_nonneg |Real.log δ|, hm.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 (by norm_num : 2 ≤ 4)) hB)]
  have hlm : Real.log ((m : ℝ) ^ 2 + (m : ℝ)) ≤
      2 * Real.log (B + 1) + 4 * Real.log |Real.log δ| :=
    (Real.log_le_log (by positivity) hpoly).trans_eq (by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]; norm_num)
  have h2' : 8 * A * |Real.log δ| ^ (1 / 2 : ℝ) ≤ (ε / 2) * |Real.log δ| :=
    (mul_le_mul_of_nonneg_right hL_r (by positivity)).trans_eq
      (by rw [mul_assoc, ← Real.rpow_add hL_pos]; norm_num)
  have hlog_bd : Real.log ((m : ℝ) ^ 2 + (m : ℝ)) ≤
      2 * Real.log (B + 1) + 8 * |Real.log δ| ^ (1 / 2 : ℝ) := by
    linarith [log_le_rpow_div hL_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  rw [banditLogTerm_of_ne_zero hm0]; dsimp only [id] at hL_c
  linarith [mul_le_mul_of_nonneg_left hlog_bd hA]

private lemma eventually_bandThresholdInv_le {K : ℕ} (hK : 1 ≤ K) {c : ℝ} (hc : 1 < c) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, bandThresholdInv K δ ≤ c * |Real.log δ| := by
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,
    (tendsto_bandThresholdInv_div_neg_log hK).eventually (Iic_mem_nhds hc)] with δ hδ01 hdiv
  rw [← abs_of_neg (Real.log_neg hδ01.1 hδ01.2)] at hdiv
  exact (div_le_iff₀ (abs_pos.mpr (Real.log_neg hδ01.1 hδ01.2).ne)).mp hdiv

private lemma one_sub_cTrackPolicy_effectiveCtrl_zero {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (q x)] (ζ : ℝ)
    (hK : 1 ≤ K) (hζ : 0 < ζ) (hζK : (K : ℝ) * ζ ≤ 1 / 2)
    (hχ : ∀ x ≠ 0, chiSqDiv (q x) (q 0) ≠ ∞)
    (hno : ¬ ∃ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w ∧ nonNullMix w q = q 0)
    (η δ : ℝ) (k : ℕ) (h : Iic k → Fin (K + 1) × ℝ) :
    1 - ((cTrackPolicy q ζ hK hζ hζK hχ hno η δ).effectiveCtrl k h).real {0} =
      if (cTrackPolicy q ζ hK hζ hζK hχ hno η δ).hasStopped k h = true then 0
      else (cTrackAlpha q ζ hK hζ hζK hχ hno η δ (empBandit k h) : ℝ) := by
  let π := cTrackPolicy q ζ hK hζ hζK hχ hno η δ
  by_cases hs : π.hasStopped k h = true
  · simp [π, hs, π.effectiveCtrl_apply_of_hasStopped hs, Measure.real_def]
  · simp [π, hs, π.effectiveCtrl_apply_of_not_hasStopped (Bool.eq_false_iff.mpr hs),
      cTrackPolicy_ctrlStep_apply, cTrackArmDist_real_singleton]

private lemma active_gatedStep_freedman_ge_le {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (π : Policy K ℝ (Fin (K + 1))) (V : GaussianBandit K)
    (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (q x)]
    (gate : (k : ℕ) → (Iic k → Fin (K + 1) × ℝ) → ℝ)
    (hg_meas : ∀ k, Measurable (gate k)) (hg_bdd : ∀ k h, 0 ≤ gate k h ∧ gate k h ≤ 1)
    (T : ℕ) {S : Set (ℕ → StepCoord K ℝ 𝒵)} {v δ_fr : ℝ} (hδ : 0 ≤ δ_fr) (hv : 0 < v)
    (hqv : ∀ ω : ℕ → StepCoord K ℝ 𝒵, (∑ k ∈ Finset.range T,
      gate k (aliceHist k ω) * (1 - (π.effectiveCtrl k (aliceHist k ω)).real {0})) ≤ v)
    (hS : ∀ ω ∈ S, δ_fr + v ≤ ∑ k ∈ Finset.range T,
      gate k (aliceHist k ω) * (if (ω (k + 1)).1 ≠ 0 then (1 : ℝ) else 0)) :
    (trajLaw π V.armLaw q).real S ≤ Real.exp (-δ_fr ^ 2 / (2 * (v + 2 * δ_fr / 3))) := by
  let f : Fin (K + 1) × ℝ → ℝ := fun s ↦ if s.1 ≠ 0 then -1 else 0
  have hsum_act k h : ∑ a : Fin (K + 1), (π.effectiveCtrl k h).real {a} *
      (if a ≠ 0 then (1 : ℝ) else 0) = 1 - (π.effectiveCtrl k h).real {0} := by
    have h1 := sum_measureReal_singleton (μ := π.effectiveCtrl k h) Finset.univ
    simp only [Finset.coe_univ, probReal_univ] at h1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (K + 1)))] at h1 ⊢
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, mul_zero, zero_add]
    rw [Finset.sum_congr rfl (g := fun a ↦ (π.effectiveCtrl k h).real {a})
      fun a ha ↦ by simp [(Finset.mem_erase.mp ha).1]]; linarith
  have hE a : (∫ y, f (a, y) ∂(V.armLaw a) = if a ≠ 0 then -1 else 0) ∧
      (∫ y, f (a, y) ^ 2 ∂(V.armLaw a) = if a ≠ 0 then 1 else 0) :=
    ⟨by dsimp [f]; split_ifs <;> simp, by dsimp [f]; split_ifs <;> simp⟩
  have hsum_neg k h : ∑ a : Fin (K + 1), (π.effectiveCtrl k h).real {a} *
      (if a ≠ 0 then (-1 : ℝ) else 0) = -(1 - (π.effectiveCtrl k h).real {0}) := by
    rw [← hsum_act k h, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> ring
  exact (gatedStep_freedman_ge_le π V.armLaw q f (Measurable.ite
      (measurable_fst (measurableSet_singleton 0).compl) measurable_const measurable_const)
      zero_le_one (fun a ↦ ae_of_all _ fun _ ↦ by dsimp [f]; split_ifs <;> norm_num) gate hg_meas
      hg_bdd T (S := S) (v := v) (δ := δ_fr) hδ hv
    (fun ω ↦ by simp_rw [fun a ↦ (hE a).2, hsum_act]; exact hqv ω)
    (ae_of_all _ fun ω hω ↦ by
      simp_rw [fun a ↦ (hE a).1, hsum_neg,
        show ∀ k, gate k (aliceHist k ω) * (-(1 - (π.effectiveCtrl k (aliceHist k ω)).real {0}) -
          f ((ω (k + 1)).1, (ω (k + 1)).2.1)) = gate k (aliceHist k ω) *
          (if (ω (k + 1)).1 ≠ 0 then (1 : ℝ) else 0) - gate k (aliceHist k ω) *
          (1 - (π.effectiveCtrl k (aliceHist k ω)).real {0}) from fun k ↦ by
            dsimp [f]; split_ifs <;> ring, Finset.sum_sub_distrib]
      linarith [hS ω hω, hqv ω])).trans_eq (by simp)

private lemma measurable_infDist_empBandit {K : ℕ} (V : GaussianBandit K) (k : ℕ) :
    Measurable fun h : Iic k → Fin (K + 1) × ℝ ↦ V.infDist (empBandit k h) := by
  rw [show (fun h ↦ V.infDist (empBandit k h)) = fun h ↦ dist V (empBandit k h) from
    funext fun h ↦ (dist_gaussianBandit_eq_infDist V _).symm]
  exact ((continuous_const (y := V)).dist continuous_id).measurable.comp (measurable_empBandit k)

private lemma trajLaw_real_le_stopIdx_inter {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (π : Policy K ℝ (Fin (K + 1))) (V : GaussianBandit K) (q : Fin (K + 1) → Measure 𝒵)
    [∀ x, IsProbabilityMeasure (q x)] (k : ℕ) (S : Set (Iic k → Fin (K + 1) × ℝ))
    (hS : MeasurableSet S) :
    (trajLaw π V.armLaw q).real
        {ω : ℕ → StepCoord K ℝ 𝒵 | (k : WithTop ℕ) ≤ π.stopIdx ω ∧ aliceHist k ω ∈ S} =
      (trajLaw π.dummyPolicy V.armLaw q).real
        {ω : ℕ → StepCoord K ℝ 𝒵 | (k : WithTop ℕ) ≤ π.stopIdx ω ∧ aliceHist k ω ∈ S} := by
  have hpre : frestrictLe k ⁻¹' {h | π.notStoppedBefore k h ∧ alicePrefix k h ∈ S} =
      {ω : ℕ → StepCoord K ℝ 𝒵 | (k : WithTop ℕ) ≤ π.stopIdx ω ∧ aliceHist k ω ∈ S} := by
    ext ω; simp [π.notStoppedBefore_frestrictLe_iff, aliceHist_def]
  rw [← hpre, Measure.real_def, Measure.real_def]
  exact congrArg ENNReal.toReal (trajLaw_eq_dummyPolicy_of_le_stopIdx π V.armLaw q
    ((π.measurableSet_notStoppedBefore k).inter (measurable_alicePrefix k hS)) fun _ h ↦ h.1)

/-- Quadratic stopping-index lower tail bound for `cTrackPolicy`. -/
theorem cTrackPolicy_stopIdx_lt_sq {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (hK : 1 ≤ K) (V : GaussianBandit K) (q : Fin (K + 1) → Measure 𝒵)
    [∀ x, IsProbabilityMeasure (q x)] (ζ : ℝ) (hζ : 0 < ζ) (hζK : (K : ℝ) * ζ ≤ 1 / 2)
    (hχ : ∀ x ≠ 0, chiSqDiv (q x) (q 0) ≠ ∞)
    (hno : ¬ ∃ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w ∧ nonNullMix w q = q 0)
    (η : ℝ) :
    ∃ b : ℝ, 0 < b ∧ ∀ β : ℝ,
      Tendsto (fun δ : ℝ ↦ |Real.log δ| ^ β *
        (trajLaw (cTrackPolicy q ζ hK hζ hζK hχ hno η δ) V.armLaw q).real
          {ω | (cTrackPolicy q ζ hK hζ hζK hχ hno η δ).stopIdx ω <
            (Nat.floor (b * |Real.log δ| ^ 2) : WithTop ℕ)}) (𝓝[>] 0) (𝓝 0) := by
  let M_V : ℝ := (∑ x ∈ Finset.univ.erase (0 : Fin (K + 1)), (V.mean x) ^ 2) + 1
  have hMV_pos : 0 < M_V :=
    lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  obtain ⟨C_α, hC_α, hα_bd⟩ :=
    exists_cTrackAlpha_le_div_abs_log_of_infDist_le q ζ hK hζ hζK hχ hno η V
  let b : ℝ := 1 / (32 * M_V * C_α); have hb : 0 < b := by positivity
  refine ⟨b, hb, fun β ↦ ?_⟩
  let π := cTrackPolicy q ζ hK hζ hζK hχ hno η; let L : ℝ → ℝ := fun δ ↦ |Real.log δ|
  let m : ℝ → ℕ := fun δ ↦ Nat.floor (b * L δ ^ 2)
  let t₀ : ℝ → ℕ := fun δ ↦ Nat.ceil (L δ ^ (5 / 4 : ℝ))
  have hthr_lo : ∀ᶠ δ : ℝ in 𝓝[>] 0, (7 / 8 : ℝ) ≤ bandThresholdInv K δ / L δ := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one, (tendsto_bandThresholdInv_div_neg_log
      hK).eventually (Ici_mem_nhds (by norm_num : (7 / 8 : ℝ) < 1))] with δ hδ01 hdiv
    simpa [L, abs_of_neg (Real.log_neg hδ01.1 hδ01.2)] using hdiv
  have hthr_d8 : ∀ᶠ δ : ℝ in 𝓝[>] 0,
      bandThresholdInv K (δ ^ (1 / 8 : ℝ)) ≤ (1 / 4 : ℝ) * L δ := by
    have ht_d8 : Tendsto (fun δ : ℝ ↦ δ ^ (1 / 8 : ℝ)) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 8)
        ).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).trans_eq (by norm_num),
        eventually_mem_nhdsWithin.mono fun _ hδ ↦ Real.rpow_pos_of_pos hδ _⟩
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one,
      ht_d8.eventually (eventually_bandThresholdInv_le hK one_lt_two)] with δ hδ01 hle
    rw [Real.log_rpow hδ01.1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)] at hle
    dsimp [L]; linarith
  let c₁ : ℝ := 3 / (448 * M_V); let c₂ : ℝ := 3 / (64 * M_V)
  let tailEv : ℝ → Set (ℕ → StepCoord K ℝ 𝒵) := fun δ ↦ {ω | ∃ t : ℕ,
    L δ ^ (1 + (1 / 4 : ℝ)) ≤ (t : ℝ) ∧ (1 : ℝ) < V.infDist (empBandit t (aliceHist t ω))}
  let maj : ℝ → ℝ := fun δ ↦ Real.exp (-(1 / 8 : ℝ) * L δ) + Real.exp (-c₁ * L δ) +
    Real.exp (-c₂ * L δ) + b * L δ ^ 2 * (trajLaw (π δ).dummyPolicy V.armLaw q).real (tailEv δ)
  have hmaj_lim : Tendsto (fun δ : ℝ ↦ L δ ^ β * maj δ) (𝓝[>] 0) (𝓝 0) := by
    have h0 := ((((tendsto_abs_log_rpow_mul_exp_neg_abs_log (by norm_num : (0 : ℝ) < 1 / 8)
      β).add (tendsto_abs_log_rpow_mul_exp_neg_abs_log (by positivity : 0 < c₁) β)).add
      (tendsto_abs_log_rpow_mul_exp_neg_abs_log (by positivity : 0 < c₂) β)).add
      ((cTrackPolicy_infDist_tail hK V q ζ hζ hζK hχ hno η (by norm_num : (0 : ℝ) < 1)
        (by norm_num : (0 : ℝ) < 1 / 4) (β + 2)).const_mul b))
    simp only [add_zero, mul_zero] at h0
    refine h0.congr' ((tendsto_abs_log_nhdsGT_zero.eventually
      (eventually_ge_atTop (1 : ℝ))).mono fun δ hL1 ↦ ?_)
    dsimp [maj, tailEv, L]
    rw [← show |Real.log δ| ^ β * |Real.log δ| ^ 2 = |Real.log δ| ^ (β + 2) by
      rw [← Real.rpow_natCast |Real.log δ| 2, ← Real.rpow_add (by linarith)]; norm_num]; ring
  refine squeeze_zero' (Eventually.of_forall fun _ ↦
      mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) measureReal_nonneg) ?_ hmaj_lim
  let L_min : ℝ := max 1 (max (32 * M_V) ((320 * M_V) ^ 2))
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,
    tendsto_abs_log_nhdsGT_zero.eventually (eventually_ge_atTop L_min), hthr_lo, hthr_d8,
    eventually_mul_banditLogTerm_le (by positivity : 0 ≤ 2 * (K : ℝ)) hb.le
      (by norm_num : (0 : ℝ) < 1 / 8)] with δ hδ01 hL_min h78 hd8 hlog_m
  let μ := trajLaw (π δ) V.armLaw q; let μ₀ := trajLaw (π δ).dummyPolicy V.armLaw q
  have hL1 : 1 ≤ L δ := (le_max_left _ _).trans hL_min; have hL_pos : 0 < L δ := (by linarith)
  have hδ_exp : δ ≤ Real.exp (-1) :=
    (Real.log_le_iff_le_exp hδ01.1).mp (by linarith [abs_of_neg (Real.log_neg hδ01.1 hδ01.2)])
  have hm_le : (m δ : ℝ) ≤ b * L δ ^ 2 := Nat.floor_le (by positivity)
  let qM : ℝ := L δ / M_V
  have hqM_32 : 1 ≤ qM / 32 := by
    dsimp [qM]; rw [le_div_iff₀ (by norm_num), le_div_iff₀ hMV_pos]
    linarith [((le_max_left _ _).trans (le_max_right _ _)).trans hL_min]
  let E_est : Set (ℕ → StepCoord K ℝ 𝒵) :=
    {ω | ∃ r : ℕ, (K : ℝ) * banditLogTerm (activePulls (r + 1) ω) +
      bandThresholdInv K (δ ^ (1 / 8 : ℝ)) ≤ ∑ x ∈ Finset.univ.erase (0 : Fin (K + 1)),
        (armCount x (r + 1) ω : ℝ) * (trajEmpMean x (r + 1) ω - V.mean x) ^ 2 / 2}
  have hP_est : μ.real E_est ≤ Real.exp (-(1 / 8 : ℝ) * L δ) :=
    (trajLaw_exists_round_gaussian_kl_sum_ge_le hK (π δ) V q (Real.rpow_pos_of_pos hδ01.1 _)
      (Real.rpow_le_one hδ01.1.le hδ01.2.le (by norm_num))).trans_eq (by
        dsimp [L]; rw [Real.rpow_def_of_pos hδ01.1, abs_of_neg (Real.log_neg hδ01.1 hδ01.2)]
        ring_nf)
  let E_early : Set (ℕ → StepCoord K ℝ 𝒵) :=
    {ω | qM / 16 ≤ ∑ k ∈ Finset.range (t₀ δ), if (ω (k + 1)).1 ≠ 0 then (1 : ℝ) else 0}
  have hP_early : μ.real E_early ≤ Real.exp (-c₁ * L δ) := by
    let v₁ : ℝ := max 1 ((t₀ δ : ℝ) * alphaHi δ); have hv₁_pos : 0 < v₁ := (by positivity)
    have hv₁_le : v₁ ≤ qM / 32 := max_le hqM_32 <| by
      have h_hi : alphaHi δ ≤ 5 * L δ ^ (1 / 4 : ℝ) / L δ := by
        rw [alphaHi_def, max_eq_right hL1, max_eq_right (Real.log_nonneg hL1)]
        exact (min_le_right _ _).trans (div_le_div_of_nonneg_right (by
          linarith [log_le_rpow_div hL_pos (by norm_num : (0 : ℝ) < 1 / 4),
            Real.one_le_rpow hL1 (by norm_num : (0 : ℝ) ≤ 1 / 4)]) hL_pos.le)
      have h_t0 : (t₀ δ : ℝ) ≤ 2 * L δ ^ (5 / 4 : ℝ) := by
        linarith [Nat.ceil_lt_add_one (Real.rpow_nonneg hL_pos.le (5 / 4 : ℝ)),
          Real.one_le_rpow hL1 (by norm_num : (0 : ℝ) ≤ 5 / 4)]
      refine (mul_le_mul h_t0 h_hi (by rw [alphaHi_def]; positivity) (by positivity)).trans ?_
      rw [show 2 * L δ ^ (5 / 4 : ℝ) * (5 * L δ ^ (1 / 4 : ℝ) / L δ) = 10 * L δ ^ (1 / 2 : ℝ) by
        rw [mul_div_assoc', mul_mul_mul_comm, ← Real.rpow_add hL_pos,
          show (5 / 4 : ℝ) + 1 / 4 = 1 / 2 + 1 by norm_num, Real.rpow_add hL_pos,
          Real.rpow_one, mul_div_assoc, mul_div_cancel_right₀ _ hL_pos.ne']; ring]
      have hLL : L δ ^ (1 / 2 : ℝ) * L δ ^ (1 / 2 : ℝ) = L δ := by
        rw [← Real.rpow_add hL_pos]; norm_num
      have hs : 320 * M_V ≤ L δ ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow (L δ) ▸
        Real.le_sqrt_of_sq_le (((le_max_right _ _).trans (le_max_right _ _)).trans hL_min)
      dsimp [qM]; rw [le_div_iff₀ (by norm_num), le_div_iff₀ hMV_pos]
      nlinarith [Real.rpow_nonneg hL_pos.le (1 / 2 : ℝ)]
    let δ_fr₁ : ℝ := qM / 16 - v₁; have hδ_fr₁ : qM / 32 ≤ δ_fr₁ := (by dsimp [δ_fr₁]; linarith)
    refine (active_gatedStep_freedman_ge_le (π δ) V q (fun _ _ ↦ 1) (fun _ ↦ measurable_const)
      (fun _ _ ↦ ⟨zero_le_one, le_rfl⟩) (t₀ δ) (S := E_early) (v := v₁) (δ_fr := δ_fr₁)
      (by linarith [hqM_32, hδ_fr₁]) hv₁_pos (fun ω ↦ by
        dsimp only [π]; simp_rw [one_mul, one_sub_cTrackPolicy_effectiveCtrl_zero]
        exact ((Finset.sum_le_sum (g := fun _ ↦ alphaHi δ) fun k _ ↦ by
          split_ifs; exacts [by rw [alphaHi_def]; positivity,
            cTrackAlpha_le_alphaHi _ _ _ _ _ _ _ _ _ _]).trans_eq (by simp)).trans
          (le_max_right _ _)) (fun ω hω ↦ by simp only [one_mul]; dsimp [δ_fr₁]; linarith [
            show qM / 16 ≤ _ from hω])).trans (Real.exp_le_exp.mpr (by
        rw [neg_div, neg_mul]
        exact (neg_le_neg ((div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hδ_fr₁ 2)
          (by positivity)).trans (div_le_div_of_nonneg_left (sq_nonneg _)
            (by linarith [hv₁_pos, hqM_32, hδ_fr₁]) (by dsimp [δ_fr₁]; linarith :
              2 * (v₁ + 2 * δ_fr₁ / 3) ≤ (7 / 48 : ℝ) * qM)))).trans_eq
          (by dsimp [c₁, qM]; field_simp [hMV_pos.ne']; ring)))
  let E_bad_inf : Set (ℕ → StepCoord K ℝ 𝒵) := ⋃ k ∈ Finset.Ico (t₀ δ) (m δ),
    {ω | (k : WithTop ℕ) ≤ (π δ).stopIdx ω ∧ 1 < V.infDist (empBandit k (aliceHist k ω))}
  have hP_bad_inf : μ.real E_bad_inf ≤ b * L δ ^ 2 * μ₀.real (tailEv δ) :=
    (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum
      (g := fun _ ↦ μ₀.real (tailEv δ)) fun k hk ↦ (trajLaw_real_le_stopIdx_inter (π δ) V q k
        {h | 1 < V.infDist (empBandit k h)}
        (measurableSet_lt measurable_const (measurable_infDist_empBandit V k))).trans_le
        (measureReal_mono (fun ω hω ↦ ⟨k, ((show L δ ^ (1 + (1 / 4 : ℝ)) = L δ ^ (5 / 4 : ℝ) by
          norm_num).trans_le (Nat.le_ceil _)).trans (Nat.cast_le.mpr (Finset.mem_Ico.mp hk).1),
          hω.2⟩) (measure_ne_top _ _))).trans (by
      rw [Finset.sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right
        ((Nat.cast_le.mpr (by rw [Nat.card_Ico]; omega)).trans hm_le) measureReal_nonneg))
  let gate : (k : ℕ) → (Iic k → Fin (K + 1) × ℝ) → ℝ := fun k h ↦
    if t₀ δ ≤ k ∧ (π δ).hasStopped k h = false ∧ V.infDist (empBandit k h) ≤ 1 then 1 else 0
  have hgate_m : ∀ k, Measurable (gate k) := fun k ↦ Measurable.ite ((MeasurableSet.const
    (t₀ δ ≤ k)).inter ((((π δ).measurable_hasStopped k) (measurableSet_singleton false)).inter
      (measurableSet_le (measurable_infDist_empBandit V k) measurable_const)))
    measurable_const measurable_const
  let v₂ : ℝ := qM / 32; let δ_fr₂ : ℝ := (3 / 32 : ℝ) * qM
  let E_late : Set (ℕ → StepCoord K ℝ 𝒵) := {ω | δ_fr₂ + v₂ ≤ ∑ k ∈ Finset.range (m δ),
    gate k (aliceHist k ω) * (if (ω (k + 1)).1 ≠ 0 then (1 : ℝ) else 0)}
  have hP_late : μ.real E_late ≤ Real.exp (-c₂ * L δ) :=
    (active_gatedStep_freedman_ge_le (π δ) V q gate hgate_m
      (fun k h ↦ by dsimp [gate]; split_ifs <;> norm_num) (m δ) (S := E_late) (v := v₂)
      (δ_fr := δ_fr₂) (by positivity) (by positivity) (fun ω ↦ by
        dsimp only [π]; simp_rw [one_sub_cTrackPolicy_effectiveCtrl_zero]
        exact ((Finset.sum_le_sum (g := fun _ ↦ C_α / L δ) fun k _ ↦ by
          dsimp [gate, π, L]; split_ifs with hg hs
          · simp [hg.2.1] at hs
          · exact (one_mul _).trans_le (hα_bd hδ01.1 hδ_exp _ hg.2.2)
          all_goals exact (zero_mul _).trans_le (by positivity)).trans_eq
          (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])).trans
          ((mul_le_mul_of_nonneg_right hm_le (by positivity)).trans_eq
            (by dsimp [v₂, qM, b, L]; field_simp [hMV_pos.ne', hC_α.ne', hL_pos.ne'])))
      fun _ hω ↦ hω).trans (Real.exp_le_exp.mpr (by
        rw [show -δ_fr₂ ^ 2 / (2 * (v₂ + 2 * δ_fr₂ / 3)) = -c₂ * L δ by
          dsimp [c₂, v₂, δ_fr₂, qM]; field_simp [hMV_pos.ne']; ring]))
  have hsub : {ω : ℕ → StepCoord K ℝ 𝒵 |
      (π δ).stopIdx ω < (m δ : WithTop ℕ)} ⊆ E_est ∪ E_early ∪ E_bad_inf ∪ E_late := by
    intro ω hstop; by_contra hnot; simp only [Set.mem_union, not_or] at hnot
    obtain ⟨⟨⟨hnot_est, hnot_early⟩, hnot_inf⟩, hnot_late⟩ := hnot
    obtain ⟨r, hrm, hidx_eq, hrule⟩ : ∃ r : ℕ, r < m δ ∧ (π δ).stopIdx ω = (r : WithTop ℕ) ∧
        (π δ).stopRule r (aliceHist r ω) = true := by
      cases hidx : (π δ).stopIdx ω using WithTop.recTopCoe with
      | top => simp [hidx] at hstop
      | coe r =>
        obtain ⟨k, hkr, hk⟩ := ((π δ).stopIdx_le_iff (n := r) (ω := ω)).mp hidx.le
        exact ⟨r, WithTop.coe_lt_coe.mp (by rw [← hidx]; exact hstop), rfl,
          (le_antisymm hkr (WithTop.coe_le_coe.mp <|
            hidx ▸ (by rw [(π δ).stopIdx_def]; exact sInf_le ⟨k, hk, rfl⟩))) ▸ hk⟩
    have hthr_lt : (7 / 8 : ℝ) * L δ < contAltValue (empBandit r (aliceHist r ω))
        (fun x ↦ (armCount x (r + 1) ω : ℝ≥0)) := by
      rw [cTrackPolicy_stopRule, decide_eq_true_eq, empActivePulls_aliceHist] at hrule
      exact ((le_div_iff₀ hL_pos).mp h78).trans_lt ((bandThresholdInv_le_banditStopThreshold K δ
        _).trans_lt (by simpa [empPulls_aliceHist] using hrule))
    have hcont_bd : contAltValue (empBandit r (aliceHist r ω))
          (fun x ↦ (armCount x (r + 1) ω : ℝ≥0)) ≤ 2 * (∑ x ∈ Finset.univ.erase (0 : Fin (K + 1)),
        (armCount x (r + 1) ω : ℝ) * (trajEmpMean x (r + 1) ω - V.mean x) ^ 2 / 2) +
        (activePulls (r + 1) ω : ℝ) * M_V :=
      (contAltValue_le_sum_sq_div_two _ _).trans ((Finset.sum_le_sum (g := fun x ↦ 2 *
        ((armCount x (r + 1) ω : ℝ) * (trajEmpMean x (r + 1) ω - V.mean x) ^ 2 / 2) +
          (activePulls (r + 1) ω : ℝ) * (V.mean x) ^ 2) fun x hx ↦ by
        have hx0 := (Finset.mem_erase.mp hx).1
        rw [NNReal.coe_natCast, empBandit_mean, empMean_aliceHist_of_ne_zero hx0]
        nlinarith [sq_nonneg (trajEmpMean x (r + 1) ω - 2 * V.mean x),
          Nat.cast_nonneg (α := ℝ) (armCount x (r + 1) ω), sq_nonneg (V.mean x),
          (Nat.cast_le (α := ℝ)).mpr (armCount_le_activePulls hx0 (r + 1) ω)]).trans (by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by simp only [M_V]; linarith)
          (Nat.cast_nonneg _))))
    have hest_lt := not_le.mp fun hge ↦ hnot_est ⟨r, hge⟩
    have hlog_bd : 2 * (K : ℝ) * banditLogTerm (activePulls (r + 1) ω) ≤ L δ / 8 :=
      (mul_le_mul_of_nonneg_left (banditLogTerm_monotone ((activePulls_le (r + 1) ω).trans
        (Nat.succ_le_of_lt hrm))) (by positivity)).trans
        (by simpa [div_eq_mul_inv, mul_comm, mul_assoc] using hlog_m (m δ) hm_le)
    have hact_ge : qM / 4 ≤ (activePulls (r + 1) ω : ℝ) := by
      dsimp [qM]; rw [div_div, div_le_iff₀ (by positivity)]; linarith [hd8]
    have hsum_r : (activePulls (r + 1) ω : ℝ) ≤ 1 + ∑ k ∈ Finset.range r,
        if (ω (k + 1)).1 ≠ 0 then (1 : ℝ) else 0 := by
      rw [activePulls_def, Finset.sum_range_succ']; push_cast
      linarith [show (if (ω 0).1 ≠ 0 then (1 : ℝ) else 0) ≤ 1 by split_ifs <;> norm_num]
    have hearly_lt : ∑ k ∈ Finset.range (t₀ δ),
        (if (ω (k + 1)).1 ≠ 0 then (1 : ℝ) else 0) < qM / 16 := not_le.mp hnot_early
    have htr_lt : t₀ δ < r := by
      by_contra! hle
      linarith [Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hle)
        (f := fun k ↦ if (ω (k + 1)).1 ≠ 0 then (1 : ℝ) else 0) fun _ _ _ ↦ by positivity]
    have hgate_on : ∀ k ∈ Finset.Ico (t₀ δ) r, gate k (aliceHist k ω) = 1 := fun k hk ↦ by
      obtain ⟨htk, hkr⟩ := Finset.mem_Ico.mp hk
      have hns : (π δ).hasStopped k (aliceHist k ω) = false := Bool.eq_false_iff.mpr fun ht ↦
        not_le_of_gt (WithTop.coe_lt_coe.mpr hkr)
          (by simpa [hidx_eq] using (π δ).stopIdx_le_iff_hasStopped.mpr ht)
      have hinf : V.infDist (empBandit k (aliceHist k ω)) ≤ 1 := not_lt.mp fun hgt ↦
        hnot_inf (Set.mem_biUnion (Finset.mem_Ico.mpr ⟨htk, hkr.trans hrm⟩)
          ⟨hidx_eq ▸ WithTop.coe_le_coe.mpr hkr.le, hgt⟩)
      simp [gate, htk, hns, hinf]
    have hsum_le := (Finset.sum_congr rfl fun k hk ↦ by rw [hgate_on k hk, one_mul]).trans_le
      (Finset.sum_le_sum_of_subset_of_nonneg (f := fun k ↦ gate k (aliceHist k ω) *
        if (ω (k + 1)).1 ≠ 0 then (1 : ℝ) else 0) (fun k hk ↦ Finset.mem_range.mpr
        ((Finset.mem_Ico.mp hk).2.trans hrm)) fun k _ _ ↦ mul_nonneg (by
          dsimp [gate]; split_ifs <;> positivity) (by split_ifs <;> norm_num))
    exact hnot_late (by
      change δ_fr₂ + v₂ ≤ _; dsimp [δ_fr₂, v₂]
      linarith [(Finset.sum_range_add_sum_Ico
        (fun k ↦ if (ω (k + 1)).1 ≠ 0 then (1 : ℝ) else 0) htr_lt.le).symm])
  dsimp only [L, maj]
  refine mul_le_mul_of_nonneg_left ((measureReal_mono hsub (measure_ne_top _ _)).trans ?_)
    (Real.rpow_nonneg (abs_nonneg _) _)
  linarith [measureReal_union_le (μ := μ) (E_est ∪ E_early ∪ E_bad_inf) E_late,
    measureReal_union_le (μ := μ) (E_est ∪ E_early) E_bad_inf,
    measureReal_union_le (μ := μ) E_est E_early]

/-- Quadratic stopping-time lower tail bound for `cTrackPolicy`. -/
theorem cTrackPolicy_stopTime_lower_sq {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (hK : 1 ≤ K) (V : GaussianBandit K) (q : Fin (K + 1) → Measure 𝒵)
    [∀ x, IsProbabilityMeasure (q x)] (ζ : ℝ) (hζ : 0 < ζ) (hζK : (K : ℝ) * ζ ≤ 1 / 2)
    (hχ : ∀ x ≠ 0, chiSqDiv (q x) (q 0) ≠ ∞)
    (hno : ¬ ∃ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w ∧ nonNullMix w q = q 0)
    (η : ℝ) :
    ∃ b : ℝ, 0 < b ∧ ∀ β : ℝ,
      Tendsto (fun δ : ℝ ↦ |Real.log δ| ^ β *
        (trajLaw (cTrackPolicy q ζ hK hζ hζK hχ hno η δ) V.armLaw q).real
          {ω | (cTrackPolicy q ζ hK hζ hζK hχ hno η δ).stopTime ω ≤
            (Nat.floor (b * |Real.log δ| ^ 2) : WithTop ℕ)}) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨b, hb, hlim⟩ := cTrackPolicy_stopIdx_lt_sq hK V q ζ hζ hζK hχ hno η
  refine ⟨b, hb, fun β ↦ (hlim β).congr fun δ ↦ ?_⟩
  congr 2; ext ω; simp only [Set.mem_ofPred_eq]; rw [← not_le, ← Policy.stopTime_gt_iff, not_lt]

/-- Real-bound formulation of the quadratic stopping-time lower tail bound. -/
theorem cTrackPolicy_stopTime_le_rpow_lower_sq {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (hK : 1 ≤ K) (V : GaussianBandit K) (q : Fin (K + 1) → Measure 𝒵)
    [∀ x, IsProbabilityMeasure (q x)] (ζ : ℝ) (hζ : 0 < ζ) (hζK : (K : ℝ) * ζ ≤ 1 / 2)
    (hχ : ∀ x ≠ 0, chiSqDiv (q x) (q 0) ≠ ∞)
    (hno : ¬ ∃ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w ∧ nonNullMix w q = q 0)
    (η : ℝ) :
    ∃ b : ℝ, 0 < b ∧ ∀ β : ℝ,
      Tendsto (fun δ : ℝ ↦ |Real.log δ| ^ β *
        (trajLaw (cTrackPolicy q ζ hK hζ hζK hχ hno η δ) V.armLaw q).real
          {ω | ∃ n : ℕ, (cTrackPolicy q ζ hK hζ hζK hχ hno η δ).stopTime ω = (n : WithTop ℕ) ∧
            (n : ℝ) ≤ b * |Real.log δ| ^ 2}) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨b, hb, hlim⟩ := cTrackPolicy_stopTime_lower_sq hK V q ζ hζ hζK hχ hno η
  refine ⟨b, hb, fun β ↦ (hlim β).congr fun δ ↦ ?_⟩
  congr 2; ext ω; simp only [Set.mem_ofPred_eq]; exact ⟨fun hle ↦ by
    lift (cTrackPolicy q ζ hK hζ hζK hχ hno η δ).stopTime ω to ℕ using
      (fun htop ↦ by rw [htop] at hle; simp at hle) with n hst
    exact ⟨n, rfl, (Nat.le_floor_iff (by positivity)).mp (Nat.cast_le.mp hle)⟩,
    fun ⟨n, hst, hn⟩ ↦ by rw [hst, Nat.cast_le]; exact Nat.le_floor hn⟩

end QuadraticStoppingLowerBound

section StoppingTimeUpperBound

/-- Asymptotic optimal sample-complexity coefficient `τ*(𝒱, δ)` for regularized C-tracking. -/
noncomputable def tauStar {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (q x)] (ζ : ℝ)
    (hK : 1 ≤ K) (hζ : 0 < ζ) (hζK : (K : ℝ) * ζ ≤ 1 / 2)
    (hχ : ∀ x ≠ 0, chiSqDiv (q x) (q 0) ≠ ∞)
    (hno : ¬ ∃ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w ∧ nonNullMix w q = q 0)
    (η δ : ℝ) (V : GaussianBandit K) : ℝ :=
  (|Real.log δ| / gaussianAltValue V (cTrackWeights q ζ hK hζ hζK hχ hno V)) *
    ((cTrackAlpha q ζ hK hζ hζK hχ hno η δ V : ℝ)⁻¹)

lemma tauStar_def {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (q x)] (ζ : ℝ)
    (hK : 1 ≤ K) (hζ : 0 < ζ) (hζK : (K : ℝ) * ζ ≤ 1 / 2)
    (hχ : ∀ x ≠ 0, chiSqDiv (q x) (q 0) ≠ ∞)
    (hno : ¬ ∃ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w ∧ nonNullMix w q = q 0)
    (η δ : ℝ) (V : GaussianBandit K) :
    tauStar q ζ hK hζ hζK hχ hno η δ V =
      (|Real.log δ| / gaussianAltValue V (cTrackWeights q ζ hK hζ hζK hχ hno V)) *
        ((cTrackAlpha q ζ hK hζ hζK hχ hno η δ V : ℝ)⁻¹) := by rfl

lemma tauStar_pos {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (hK : 1 ≤ K) (V : GaussianBandit K) {x₁ : Fin (K + 1)} (hbest : UniqueBestArm V x₁)
    (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (q x)] (ζ : ℝ) (hζ : 0 < ζ)
    (hζK : (K : ℝ) * ζ ≤ 1 / 2) (hχ : ∀ x ≠ 0, chiSqDiv (q x) (q 0) ≠ ∞)
    (hno : ¬ ∃ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w ∧ nonNullMix w q = q 0)
    (η : ℝ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    0 < tauStar q ζ hK hζ hζK hχ hno η δ V := by
  have hw := (IsZetaWeights_def _ _).mp (cTrackWeights_isZetaWeights q ζ hK hζ hζK hχ hno V)
  exact mul_pos (div_pos (abs_pos.mpr (Real.log_neg hδ0 hδ1).ne) (gaussianAltValue_pos hK
    hbest fun x hx ↦ NNReal.coe_pos.mp (hζ.trans_le (hw.2 x hx))))
    (inv_pos.mpr (cTrackAlpha_pos q ζ hK hζ hζK hχ hno η δ V))

lemma tauStar_eventually_eq {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (V : GaussianBandit K) (q : Fin (K + 1) → Measure 𝒵)
    [∀ x, IsProbabilityMeasure (q x)] (ζ : ℝ) (hK : 1 ≤ K) (hζ : 0 < ζ)
    (hζK : (K : ℝ) * ζ ≤ 1 / 2) (hχ : ∀ x ≠ 0, chiSqDiv (q x) (q 0) ≠ ∞)
    (hno : ¬ ∃ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w ∧ nonNullMix w q = q 0)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, tauStar q ζ hK hζ hζK hχ hno η δ V =
      ((chiSqDiv (nonNullMix (cTrackWeights q ζ hK hζ hζK hχ hno V) q) (q 0)).toReal / (2 * η)) *
        (|Real.log δ| ^ 2 /
          (gaussianAltValue V (cTrackWeights q ζ hK hζ hζK hχ hno V) *
            regAltNum ζ V (cTrackWeights q ζ hK hζ hζK hχ hno V))) := by
  obtain ⟨r₀, hr₀, hev⟩ := cTrackAlpha_eq_rawAlpha_eventually q ζ hK hζ hζK hχ hno hη V
  filter_upwards [hev] with δ hraw
  rw [tauStar_def, hraw V (by rw [← dist_gaussianBandit_eq_infDist, dist_self]; exact hr₀.le),
    rawAlpha_def]; simp only [div_eq_mul_inv, mul_inv, inv_inv]; ring

lemma tauStar_eventually_eq_const_mul_sq {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (hK : 1 ≤ K) (V : GaussianBandit K) {x₁ : Fin (K + 1)} (hbest : UniqueBestArm V x₁)
    (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (q x)] (ζ : ℝ) (hζ : 0 < ζ)
    (hζK : (K : ℝ) * ζ ≤ 1 / 2) (hχ : ∀ x ≠ 0, chiSqDiv (q x) (q 0) ≠ ∞)
    (hno : ¬ ∃ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w ∧ nonNullMix w q = q 0)
    {η : ℝ} (hη : 0 < η) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ δ : ℝ in 𝓝[>] 0,
      tauStar q ζ hK hζ hζK hχ hno η δ V = c * |Real.log δ| ^ 2 := by
  let w_V := cTrackWeights q ζ hK hζ hζK hχ hno V
  have hw := (IsZetaWeights_def _ _).mp (cTrackWeights_isZetaWeights q ζ hK hζ hζK hχ hno V)
  obtain ⟨c₀, hc₀_pos, hc₀_le⟩ := exists_pos_inf_chiSqDiv_of_no_null_mixture hK hχ hno
  have hchi_pos : 0 < (chiSqDiv (nonNullMix w_V q) (q 0)).toReal :=
    hc₀_pos.trans_le (hc₀_le _ hw.1)
  have hg_pos :=
    gaussianAltValue_pos hK hbest fun x hx ↦ NNReal.coe_pos.mp (hζ.trans_le (hw.2 x hx))
  have hreg_pos := regAltNum_cTrackWeights_pos q ζ hK hζ hζK hχ hno V
  refine ⟨(chiSqDiv (nonNullMix w_V q) (q 0)).toReal /
      (2 * η * gaussianAltValue V w_V * regAltNum ζ V w_V), by positivity, ?_⟩
  filter_upwards [tauStar_eventually_eq V q ζ hK hζ hζK hχ hno hη] with δ hδ; rw [hδ]; ring

private lemma altBandits_nonempty_of_uniqueBestArm {K : ℕ} (hK : 1 ≤ K) {V : GaussianBandit K}
    {x₁ : Fin (K + 1)} (hbest : UniqueBestArm V x₁) : (altBandits V).Nonempty := by
  rcases eq_or_ne x₁ 0 with rfl | hx₁
  · let x₂ : Fin (K + 1) := ⟨1, by omega⟩; have hx₂ : x₂ ≠ 0 := one_fin_ne_zero hK
    exact ⟨⟨fun y ↦ if y = x₂ then 1 else V.mean y, by simp [hx₂.symm, V.mean_zero]⟩,
      (mem_altBandits_iff_of_uniqueBestArm hbest).mpr ⟨x₂, hx₂, by simp [hx₂.symm, V.mean_zero]⟩⟩
  · exact ⟨⟨fun y ↦ if y = x₁ then -1 else V.mean y, by simp [hx₁.symm, V.mean_zero]⟩,
      (mem_altBandits_iff_of_uniqueBestArm hbest).mpr
        ⟨0, hx₁.symm, by simp [hx₁.symm, V.mean_zero]⟩⟩

private lemma mul_gaussianAltValue_le_of_mul_le {K : ℕ} {V : GaussianBandit K}
    (hne : (altBandits V).Nonempty) {c : ℝ} (hc : 0 ≤ c) {w₁ w₂ : Fin (K + 1) → ℝ≥0}
    (hw : ∀ x ≠ 0, c * (w₁ x : ℝ) ≤ (w₂ x : ℝ)) :
    c * gaussianAltValue V w₁ ≤ gaussianAltValue V w₂ := by
  rw [gaussianAltValue_def (w := w₂)]; refine le_csInf (hne.image _) ?_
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

private lemma cTrack_infDist_ball_step_bounds {s α_V w_x α' w' : ℝ}
    (hs_16 : s ≤ 1 / 16) (hα_V : 0 < α_V) (hw_x : 0 ≤ w_x)
    (hw_d : |w' - w_x| ≤ s * w_x) (hα_d : |α' / α_V - 1| ≤ s) :
    (1 - 2 * s) * α_V * w_x ≤ α' * w' ∧ α' * w' ≤ (1 + s) ^ 2 * α_V * w_x := by
  have hw_b := abs_le.mp hw_d; have hα_b := abs_le.mp hα_d
  have hα_lo : (1 - s) * α_V ≤ α' := (le_div_iff₀ hα_V).mp (by linarith [hα_b.1])
  have hα_hi : α' ≤ (1 + s) * α_V := (div_le_iff₀ hα_V).mp (by linarith [hα_b.2])
  have h1ms : 0 ≤ 1 - s := by linarith [(abs_nonneg _).trans hα_d]
  exact ⟨((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg s] :
      1 - 2 * s ≤ (1 - s) ^ 2) hα_V.le) hw_x).trans_eq (by ring)).trans (mul_le_mul hα_lo
      (by linarith [hw_b.1]) (mul_nonneg h1ms hw_x) ((mul_nonneg h1ms hα_V.le).trans hα_lo)),
    (mul_le_mul hα_hi (by linarith [hw_b.2] : w' ≤ (1 + s) * w_x)
      ((mul_nonneg h1ms hw_x).trans (by linarith [hw_b.1]))
      (mul_nonneg (by linarith [(abs_nonneg _).trans hα_d]) hα_V.le)).trans_eq (by ring)⟩

/-- Polynomial-weighted upper-tail decay beyond `(1 + ε') * tauStar` for `cTrackPolicy`. -/
theorem cTrackPolicy_stopTime_upper_rpow_tail {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (hK : 1 ≤ K) (V : GaussianBandit K) {x₁ : Fin (K + 1)} (hbest : UniqueBestArm V x₁)
    (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (q x)] (ζ : ℝ) (hζ : 0 < ζ)
    (hζK : (K : ℝ) * ζ ≤ 1 / 2) (hχ : ∀ x ≠ 0, chiSqDiv (q x) (q 0) ≠ ∞)
    (hno : ¬ ∃ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w ∧ nonNullMix w q = q 0)
    {η ε' : ℝ} (hη : 0 < η) (hε' : 0 < ε') (β : ℝ) :
    Tendsto (fun δ : ℝ ↦ |Real.log δ| ^ β *
      (trajLaw (cTrackPolicy q ζ hK hζ hζK hχ hno η δ) V.armLaw q).real
        {ω | (Nat.floor ((1 + ε') * tauStar q ζ hK hζ hζK hχ hno η δ V) : WithTop ℕ) <
          (cTrackPolicy q ζ hK hζ hζK hχ hno η δ).stopTime ω}) (𝓝[>] 0) (𝓝 0) := by
  let π := cTrackPolicy q ζ hK hζ hζK hχ hno η; let w_V := cTrackWeights q ζ hK hζ hζK hχ hno V
  let g_V : ℝ := gaussianAltValue V w_V; let gap : ℝ := armGap hK V x₁
  have hw := (IsZetaWeights_def _ _).mp (cTrackWeights_isZetaWeights q ζ hK hζ hζK hχ hno V)
  have hg_V : 0 < g_V :=
    gaussianAltValue_pos hK hbest fun x hx ↦ NNReal.coe_pos.mp (hζ.trans_le (hw.2 x hx))
  have hgap : 0 < gap := armGap_pos hK hbest
  have hne_alt := altBandits_nonempty_of_uniqueBestArm hK hbest
  let s : ℝ := min (1 / 16 : ℝ) (ε' / (16 * (1 + ε')))
  have hs_pos : 0 < s := lt_min (by norm_num) (by positivity)
  have hs_16 : s ≤ 1 / 16 := min_le_left _ _
  obtain ⟨ε₀, hε₀, hε₀_le, hev_ball⟩ := exists_infDist_ball_cTrackErrorEvent_false hK q ζ hζ hζK
    hχ hno hη V (mul_pos hs_pos (lt_min zero_lt_one (lt_min (half_pos hgap) hζ)))
  have hε₀_gap : 2 * ε₀ ≤ s * gap := by
    linarith [hε₀_le.trans (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _))
      hs_pos.le)]
  let L : ℝ → ℝ := fun δ ↦ |Real.log δ|
  let N : ℝ → ℕ := fun δ ↦ Nat.floor ((1 + ε') * tauStar q ζ hK hζ hζK hχ hno η δ V)
  let t₀ : ℝ → ℕ := fun δ ↦ Nat.ceil (L δ ^ (5 / 4 : ℝ))
  obtain ⟨c_τ, hc_τ, hev_τ⟩ := tauStar_eventually_eq_const_mul_sq hK V hbest q ζ hζ hζK hχ hno hη
  let c_pull : ℝ := (s ^ 2 / (2 * ((1 + s) ^ 2 + 2 * s / 3))) * ((1 + ε') * ζ / g_V)
  have hc_pull : 0 < c_pull := by positivity
  let maj : ℝ → ℝ := fun δ ↦ (trajLaw (π δ).dummyPolicy V.armLaw q).real {ω | ∃ t : ℕ,
    L δ ^ (1 + (1 / 4 : ℝ)) ≤ (t : ℝ) ∧ ε₀ < V.infDist (empBandit t (aliceHist t ω))} +
      (K : ℝ) * Real.exp (-c_pull * L δ)
  have hmaj_lim : Tendsto (fun δ : ℝ ↦ L δ ^ β * maj δ) (𝓝[>] 0) (𝓝 0) := by
    have hsum := (cTrackPolicy_infDist_tail hK V q ζ hζ hζK hχ hno η hε₀
      (by norm_num : (0 : ℝ) < 1 / 4) β).add
      ((tendsto_abs_log_rpow_mul_exp_neg_abs_log hc_pull β).const_mul (K : ℝ))
    simp only [mul_zero, add_zero] at hsum; exact hsum.congr fun δ ↦ by dsimp [maj, L]; ring
  refine squeeze_zero' (Eventually.of_forall fun _ ↦
      mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) measureReal_nonneg) ?_ hmaj_lim
  let c_gap : ℝ := s * (1 + ε') * c_τ / 2; have hc_gap : 0 < c_gap := by positivity
  have hev_t0N : ∀ᶠ δ : ℝ in 𝓝[>] 0, (1 - s) * ((1 + ε') * tauStar q ζ hK hζ hζK hχ hno η δ V) ≤
      ((N δ - 1 - t₀ δ : ℕ) : ℝ) ∧ 1 ≤ N δ ∧ t₀ δ + 1 ≤ N δ := by
    filter_upwards [tendsto_abs_log_nhdsGT_zero.eventually (eventually_ge_atTop (1 : ℝ)),
      tendsto_abs_log_nhdsGT_zero.eventually (((tendsto_pow_atTop
        (by norm_num : 2 ≠ 0)).const_mul_atTop hc_gap).eventually (eventually_ge_atTop 3)),
      tendsto_abs_log_nhdsGT_zero.eventually (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4)
        ).const_mul_atTop hc_gap).eventually (eventually_ge_atTop 1)), hev_τ] with δ hL1 h3 h34 hτ
    have hL_pos : 0 < L δ := by linarith
    have hL_54 : L δ ^ (5 / 4 : ℝ) ≤ c_gap * L δ ^ 2 :=
      ((one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right h34 (by positivity))).trans_eq (by
        dsimp [L]; rw [mul_assoc, ← Real.rpow_add hL_pos,
          show (3 / 4 : ℝ) + 5 / 4 = (2 : ℕ) by norm_num, Real.rpow_natCast])
    have hdiff : (1 - s) * ((1 + ε') * tauStar q ζ hK hζ hζK hχ hno η δ V) ≤
        (N δ : ℝ) - 1 - (t₀ δ : ℝ) := by
      have hN_gt := Nat.sub_one_lt_floor ((1 + ε') * tauStar q ζ hK hζ hζK hχ hno η δ V)
      have ht₀_lt := Nat.ceil_lt_add_one (Real.rpow_nonneg hL_pos.le (5 / 4 : ℝ))
      dsimp [L, N, t₀] at *; rw [hτ] at hN_gt ⊢; rw [sub_mul, one_mul]
      linarith [show 2 * (c_gap * L δ ^ 2) = s * ((1 + ε') * (c_τ * L δ ^ 2)) by
        dsimp [c_gap]; ring]
    have hpos_prod : 0 < (1 - s) * ((1 + ε') * tauStar q ζ hK hζ hζK hχ hno η δ V) :=
      mul_pos (by linarith [hs_16]) (by rw [hτ]; positivity)
    have hsub_le : t₀ δ + 1 ≤ N δ := ((Nat.cast_lt (α := ℝ)).mp (by push_cast; linarith)).le
    exact ⟨hdiff.trans_eq (by rw [Nat.cast_sub (Nat.le_sub_of_add_le hsub_le),
      Nat.cast_sub (by omega : 1 ≤ N δ), Nat.cast_one]), by omega, hsub_le⟩
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one, hev_ball, hev_τ, hev_t0N,
    eventually_bandThresholdInv_le hK (by linarith : (1 : ℝ) < 1 + ε' / 4),
    eventually_mul_banditLogTerm_le (by positivity : 0 ≤ (K : ℝ))
      (by positivity : 0 ≤ (1 + ε') * c_τ) (by positivity : 0 < ε' / 4)] with
    δ hδ01 hball hτ ⟨htN_le, hN1, htN_add⟩ hthr hlog_bd
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (abs_nonneg _) _)
  have hL_pos : 0 < L δ := abs_pos.mpr (Real.log_neg hδ01.1 hδ01.2).ne
  have hN_le : (N δ : ℝ) ≤ (1 + ε') * tauStar q ζ hK hζ hζK hχ hno η δ V :=
    Nat.floor_le (by rw [hτ]; positivity)
  let μ₀ := trajLaw (π δ).dummyPolicy V.armLaw q
  rw [show (trajLaw (π δ) V.armLaw q).real {ω | (N δ : WithTop ℕ) < (π δ).stopTime ω} =
      μ₀.real {ω | (N δ : WithTop ℕ) ≤ (π δ).stopIdx ω} from by
    simp_rw [Policy.stopTime_gt_iff]
    simpa [μ₀] using trajLaw_real_le_stopIdx_inter (π δ) V q (N δ) Set.univ MeasurableSet.univ]
  let w_fn := cTrackWeights q ζ hK hζ hζK hχ hno; let α_fn := cTrackAlpha q ζ hK hζ hζK hχ hno η δ
  let α_V : ℝ := (α_fn V : ℝ); have hα_V : 0 < α_V := cTrackAlpha_pos q ζ hK hζ hζK hχ hno η δ V
  let E_bad1 : Set (ℕ → StepCoord K ℝ 𝒵) := {ω | ∃ t : ℕ,
    L δ ^ (1 + (1 / 4 : ℝ)) ≤ (t : ℝ) ∧ ε₀ < V.infDist (empBandit t (aliceHist t ω))}
  let E_pull : Fin (K + 1) → Set (ℕ → StepCoord K ℝ 𝒵) := fun x ↦
    {ω | (armCount x (N δ) ω : ℝ) < (1 - 4 * s) * (1 + ε') * (L δ / g_V) * (w_V x : ℝ) ∧
      ∀ k ∈ Finset.Ico (t₀ δ) (N δ - 1), V.infDist (empBandit k (aliceHist k ω)) ≤ ε₀}
  let gate : (k : ℕ) → (Iic k → Fin (K + 1) × ℝ) → ℝ :=
    fun k h ↦ if t₀ δ ≤ k ∧ V.infDist (empBandit k h) ≤ ε₀ then 1 else 0
  have hgate_m : ∀ k, Measurable (gate k) := fun k ↦ Measurable.ite ((MeasurableSet.const
    (t₀ δ ≤ k)).inter (measurableSet_le (measurable_infDist_empBandit V k) measurable_const))
    measurable_const measurable_const
  have hP_pull : ∀ x ∈ Finset.univ.erase (0 : Fin (K + 1)),
      μ₀.real (E_pull x) ≤ Real.exp (-c_pull * L δ) := by
    intro x hx; have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
    have hwx_pos : 0 < (w_V x : ℝ) := lt_of_lt_of_le hζ (hw.2 x hx0)
    let u : ℝ := (1 + ε') * (L δ / g_V) * (w_V x : ℝ); have hu_pos : 0 < u := by positivity
    have hτα_eq : tauStar q ζ hK hζ hζK hχ hno η δ V * α_V = L δ / g_V := by
      rw [tauStar_def]; change (L δ / g_V) * α_V⁻¹ * α_V = L δ / g_V; field_simp [hα_V.ne']
    have hctrl_x k h : ((π δ).dummyPolicy.effectiveCtrl k h).real {x} =
        (α_fn (empBandit k h) : ℝ) * (w_fn (empBandit k h) x : ℝ) := by
      simp [π, α_fn, w_fn, cTrackArmDist_real_singleton, hx0]
    have hstep_bd V' (hV' : V.infDist V' ≤ ε₀) : (1 - 2 * s) * α_V * (w_V x : ℝ) ≤
        (α_fn V' : ℝ) * (w_fn V' x : ℝ) ∧ (α_fn V' : ℝ) * (w_fn V' x : ℝ) ≤
        (1 + s) ^ 2 * α_V * (w_V x : ℝ) :=
      cTrack_infDist_ball_step_bounds hs_16 hα_V hwx_pos.le (((NNReal.dist_eq _ _).symm.trans_le
        ((dist_le_pi_dist _ _ x).trans (hball V' hV').1)).trans (mul_le_mul_of_nonneg_left
          (((min_le_right 1 _).trans (min_le_right (gap / 2) ζ)).trans (hw.2 x hx0)) hs_pos.le))
        ((hball V' hV').2.trans (mul_le_of_le_one_right hs_pos.le (min_le_left _ _)))
    refine (gated_armCount_freedman_ge_le (π δ).dummyPolicy V q x gate hgate_m
      (fun k h ↦ by dsimp [gate]; split_ifs <;> norm_num) (N δ - 1) (S := E_pull x)
      (v := (1 + s) ^ 2 * u) (δ_fr := s * u) (by positivity) (by positivity) (fun ω ↦ by
        simp_rw [hctrl_x]
        exact (((Finset.sum_le_sum (g := fun _ ↦ (1 + s) ^ 2 * α_V * (w_V x : ℝ))
          fun k _ ↦ by
            dsimp [gate]; split_ifs with hg
            · exact (one_mul _).trans_le (hstep_bd _ hg.2).2
            · exact (zero_mul _).trans_le (by positivity)).trans_eq
          (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])).trans
          ((mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (Nat.sub_le (N δ) 1)).trans hN_le)
            (mul_nonneg (mul_nonneg (sq_nonneg _) hα_V.le) hwx_pos.le)).trans_eq
            (by dsimp [u]; rw [← hτα_eq]; ring))))
      (fun ω hω ↦ by
        simp_rw [hctrl_x]
        have hIco : (1 - 3 * s) * u ≤ ∑ k ∈ Finset.Ico (t₀ δ) (N δ - 1),
            gate k (aliceHist k ω) * ((α_fn (empBandit k (aliceHist k ω)) : ℝ) *
              (w_fn (empBandit k (aliceHist k ω)) x : ℝ)) :=
          ((((mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg s] :
                1 - 3 * s ≤ (1 - s) * (1 - 2 * s)) hu_pos.le).trans_eq
              (by dsimp [u]; rw [← hτα_eq]; ring)).trans
            ((mul_le_mul_of_nonneg_right htN_le (mul_nonneg (mul_nonneg
                (by linarith [hs_16] : 0 ≤ 1 - 2 * s) hα_V.le) hwx_pos.le)).trans_eq
              (by rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico]))).trans
            (Finset.sum_le_sum fun k hk ↦ by
              rw [show gate k (aliceHist k ω) = 1 by
                simp [gate, (Finset.mem_Ico.mp hk).1, hω.2 k hk], one_mul]
              exact (hstep_bd _ (hω.2 k hk)).1))
        have hgate_sum := hIco.trans (Finset.sum_le_sum_of_subset_of_nonneg
          (fun k hk ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2) fun k _ _ ↦ mul_nonneg
            (by dsimp [gate]; split_ifs <;> positivity) (by positivity))
        have hcnt_le : (∑ k ∈ Finset.range (N δ - 1), gate k (aliceHist k ω) *
            (if (ω (k + 1)).1 = x then (1 : ℝ) else 0)) ≤ (armCount x (N δ) ω : ℝ) := by
          refine (Finset.sum_le_sum fun k _ ↦ mul_le_of_le_one_left (by split_ifs <;> norm_num)
            (by dsimp [gate]; split_ifs <;> norm_num)).trans ?_
          rw [← Nat.sub_add_cancel hN1, armCount_def, Finset.sum_range_succ']; push_cast
          exact le_add_of_nonneg_right (by split_ifs <;> norm_num)
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        linarith [show (armCount x (N δ) ω : ℝ) < (1 - 4 * s) * u by
          simpa [u, mul_assoc] using hω.1])).trans (Real.exp_le_exp.mpr ((show -(s * u) ^ 2 /
        (2 * ((1 + s) ^ 2 * u + 2 * (s * u) / 3)) = -((s ^ 2 / (2 * ((1 + s) ^ 2 + 2 * s / 3))) *
        u) by field_simp [hu_pos.ne']).trans_le ((neg_le_neg (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hw.2 x hx0) (by positivity)) (by positivity))).trans_eq
        (by dsimp [c_pull]; ring))))
  have hsub : {ω : ℕ → StepCoord K ℝ 𝒵 | (N δ : WithTop ℕ) ≤ (π δ).stopIdx ω} ⊆
      E_bad1 ∪ ⋃ x ∈ Finset.univ.erase (0 : Fin (K + 1)), E_pull x := by
    intro ω hstop; by_contra hnot
    have hinf_ge_t0 k (hk : t₀ δ ≤ k) : V.infDist (empBandit k (aliceHist k ω)) ≤ ε₀ :=
      not_lt.mp fun hgt ↦ hnot (Or.inl ⟨k, ((show L δ ^ (1 + (1 / 4 : ℝ)) = L δ ^ (5 / 4 : ℝ) by
        norm_num).trans_le (Nat.le_ceil _)).trans (Nat.cast_le.mpr hk), hgt⟩)
    have hinf_N1 := hinf_ge_t0 (N δ - 1) (by omega)
    have hcnt_ge x (hx0 : x ≠ (0 : Fin (K + 1))) :
        (1 - 4 * s) * (1 + ε') * (L δ / g_V) * (w_V x : ℝ) ≤ (armCount x (N δ) ω : ℝ) :=
      not_lt.mp fun hlt ↦ hnot (Or.inr (Set.mem_biUnion (Finset.mem_erase.mpr
        ⟨hx0, Finset.mem_univ x⟩) ⟨hlt, fun k hk ↦ hinf_ge_t0 k (Finset.mem_Ico.mp hk).1⟩))
    have hbest_emp : UniqueBestArm (empBandit (N δ - 1) (aliceHist (N δ - 1) ω)) x₁ :=
      uniqueBestArm_of_infDist_lt hK (hinf_N1.trans_lt (by
        change ε₀ < gap / 2; linarith [hε₀_gap, mul_le_mul_of_nonneg_right hs_16 hgap.le, hgap]))
    let empW : Fin (K + 1) → ℝ≥0 := fun x ↦ (armCount x (N δ) ω : ℝ≥0)
    have halt_mul : (1 - 4 * s) * (1 + ε') * L δ ≤ gaussianAltValue V empW :=
      (show (1 - 4 * s) * (1 + ε') * L δ = ((1 - 4 * s) * (1 + ε') * (L δ / g_V)) * g_V by
        field_simp [hg_V.ne']).trans_le (mul_gaussianAltValue_le_of_mul_le hne_alt
          (mul_nonneg (mul_nonneg (by linarith [hs_16]) (by positivity)) (by positivity))
          (w₁ := w_V) (w₂ := empW) fun x hx0 ↦ by simpa [empW, mul_assoc] using hcnt_ge x hx0)
    have hcont_ge : (1 + 5 * ε' / 8) * L δ ≤
        contAltValue (empBandit (N δ - 1) (aliceHist (N δ - 1) ω)) empW := by
      rw [contAltValue_eq_gaussianAltValue_of_uniqueBestArm hbest_emp]
      have h12s : 1 - 2 * s ≤ (1 - 2 * ε₀ / gap) ^ 2 :=
        (by nlinarith [sq_nonneg s] : 1 - 2 * s ≤ (1 - s) ^ 2).trans
          (pow_le_pow_left₀ (by linarith) (by linarith [(div_le_iff₀ hgap).mpr hε₀_gap]) 2)
      have hemp := mul_gaussianAltValue_le_of_infDist_le hK hbest hε₀.le (by
        change 2 * ε₀ < gap; linarith [hε₀_gap, mul_le_mul_of_nonneg_right hs_16 hgap.le, hgap])
        hinf_N1 empW
      exact ((mul_le_mul_of_nonneg_right (by
        have hs_eps : s ≤ ε' / (16 * (1 + ε')) := min_le_right _ _
        nlinarith [sq_nonneg s, (le_div_iff₀ (by positivity : 0 < 16 * (1 + ε'))).mp hs_eps] :
        1 + 5 * ε' / 8 ≤ (1 - 2 * s) * ((1 - 4 * s) * (1 + ε'))) hL_pos.le).trans_eq
        (by ring)).trans ((mul_le_mul h12s halt_mul (mul_nonneg (mul_nonneg (by linarith)
          (by positivity)) hL_pos.le) (by linarith)).trans hemp)
    have hcont_le : contAltValue (empBandit (N δ - 1) (aliceHist (N δ - 1) ω)) empW ≤
        (1 + ε' / 2) * L δ := by
      have hrf : (π δ).stopRule (N δ - 1) (aliceHist (N δ - 1) ω) = false := by
        by_contra htf; exact not_le_of_gt (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr
          (Nat.sub_lt hN1 zero_lt_one)) hstop) (((π δ).stopIdx_le_iff (n := N δ - 1)
          (ω := ω)).mpr ⟨N δ - 1, le_rfl, Bool.eq_true_of_not_eq_false htf⟩)
      dsimp only [π] at hrf
      rw [cTrackPolicy_stopRule, decide_eq_false_iff_not, not_lt, empActivePulls_aliceHist,
        Nat.sub_add_cancel hN1, banditStopThreshold_def, ← banditLogTerm_def] at hrf
      simp only [empPulls_aliceHist, Nat.sub_add_cancel hN1] at hrf
      have hact := hlog_bd (activePulls (N δ) ω)
        ((Nat.cast_le.mpr (activePulls_le _ _)).trans (hN_le.trans_eq (by rw [hτ]; ring)))
      change contAltValue _ empW ≤ _ at hrf; dsimp only [L]; linarith
    exact absurd (hcont_ge.trans hcont_le)
      (not_le_of_gt (mul_lt_mul_of_pos_right (by linarith) hL_pos))
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans
    (add_le_add le_rfl ((measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum hP_pull
      ).trans_eq (by rw [Finset.sum_const, card_erase_zero_fin, nsmul_eq_mul])))))

/-- Unweighted upper-tail decay beyond `(1 + ε') * tauStar` for `cTrackPolicy`. -/
theorem cTrackPolicy_stopTime_upper_tail {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (hK : 1 ≤ K) (V : GaussianBandit K) {x₁ : Fin (K + 1)} (hbest : UniqueBestArm V x₁)
    (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (q x)] (ζ : ℝ) (hζ : 0 < ζ)
    (hζK : (K : ℝ) * ζ ≤ 1 / 2) (hχ : ∀ x ≠ 0, chiSqDiv (q x) (q 0) ≠ ∞)
    (hno : ¬ ∃ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w ∧ nonNullMix w q = q 0)
    {η ε' : ℝ} (hη : 0 < η) (hε' : 0 < ε') :
    Tendsto (fun δ : ℝ ↦
      (trajLaw (cTrackPolicy q ζ hK hζ hζK hχ hno η δ) V.armLaw q).real
        {ω | (Nat.floor ((1 + ε') * tauStar q ζ hK hζ hζK hχ hno η δ V) : WithTop ℕ) <
          (cTrackPolicy q ζ hK hζ hζK hχ hno η δ).stopTime ω}) (𝓝[>] 0) (𝓝 0) := by
  simpa using cTrackPolicy_stopTime_upper_rpow_tail hK V hbest q ζ hζ hζK hχ hno hη hε' 0

/-- Asymptotic stopping-time quantile upper bound for `cTrackPolicy`. -/
theorem cTrackPolicy_stopTime_upper {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (hK : 1 ≤ K) (V : GaussianBandit K) {x₁ : Fin (K + 1)} (hbest : UniqueBestArm V x₁)
    (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (q x)] (ζ : ℝ) (hζ : 0 < ζ)
    (hζK : (K : ℝ) * ζ ≤ 1 / 2) (hχ : ∀ x ≠ 0, chiSqDiv (q x) (q 0) ≠ ∞)
    (hno : ¬ ∃ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w ∧ nonNullMix w q = q 0)
    {η ε' κ : ℝ} (hη : 0 < η) (hε' : 0 < ε') (hκ : 0 < κ) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0,
      (tauSup (cTrackPolicy q ζ hK hζ hζK hχ hno η δ) V q κ : ℝ) <
        (1 + ε') * tauStar q ζ hK hζ hζK hχ hno η δ V ∧
      tauSup (cTrackPolicy q ζ hK hζ hζK hχ hno η δ) V q κ ≤
        Nat.ceil ((1 + ε') * tauStar q ζ hK hζ hζK hχ hno η δ V) := by
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,
    (cTrackPolicy_stopTime_upper_tail hK V hbest q ζ hζ hζK hχ hno hη (half_pos hε')).eventually
      (Iio_mem_nhds hκ)] with δ hδ01 hprob
  have hτ_pos := tauStar_pos hK V hbest q ζ hζ hζK hχ hno η hδ01.1 hδ01.2
  have hlt : (tauSup (cTrackPolicy q ζ hK hζ hζK hχ hno η δ) V q κ : ℝ) <
      (1 + ε') * tauStar q ζ hK hζ hζK hχ hno η δ V :=
    ((Nat.cast_le.mpr (by rw [tauSup_def]; exact Nat.sInf_le hprob)).trans
      (Nat.floor_le (by positivity))).trans_lt (by nlinarith)
  exact ⟨hlt, Nat.cast_le.mp (hlt.le.trans (Nat.le_ceil _))⟩

end StoppingTimeUpperBound

end Papers.arxiv_2311_12176
