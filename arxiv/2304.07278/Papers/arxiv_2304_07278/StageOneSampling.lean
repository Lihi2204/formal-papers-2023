module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gen Li, Yuling Yan, Yuxin Chen, Jianqing
   Fan, "Minimax-Optimal Reward-Agnostic Exploration in Reinforcement Learning",
   arXiv:2304.07278v2, https://arxiv.org/abs/2304.07278v2, DOI:
   https://doi.org/10.1287/moor.2024.0538. Original paper copyright (c) 2023–2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_07278.OccupancyLemma
public import Papers.arxiv_2304_07278.OfflineConcentration
public import Papers.arxiv_2304_07278.AugmentedMDP

import Papers.arxiv_2304_07278.CategoricalConcentration
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Stage 1.2 Behavior-Policy Sampling, Joint Tape Coupling, and Subsampled Empirical Kernel

Formalization of Stage 1.2 behavior-policy sampling (`stageOneTwoBehaviorPolicy`,
`stageOneTwoMeanOcc`, `stageOneTwoSampleBound`), visit-count lower-tail concentration
(`stageOneTwoVisitCount`, `measureReal_stageOneTwoVisitCount_lt_le`), the order-preserving
subsampled empirical transition kernel (`visitRank`, `stageTwoSubsampledKernel`), exact
slot-machine coupling between rollouts (`runEpisodes`) and the transition-tape space
(`stageOneTwoJointPMF`), and transferred offline RL concentration bounds
(`SingleRewardOfflineGood`, `RewardFreeOfflineGood`,
`measureReal_stageTwoSubsampled_singleReward_le`, `measureReal_stageTwoSubsampled_rewardFree_le`)
from `arXiv:2304.07278v2` under standard Lean axioms.

## Source correspondence

- `algorithm.tex`: Stage 1.2 behavior objective (Section 3.1, ll. 176–181; Algorithm 1).
- `offline-algorithm.tex`: Subsampled empirical kernel
  (Appendix A, ll. 32–36; Algorithm 4).
- `analysis.tex`: Visit-count lower tail (ll. 179–212) and
  transition-tape coupling transfer.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2304_07278

/-! ### 1. Stage 1.2 behavior policy, mean empirical occupancy, and sample thresholds -/

section StageOneTwoPolicy

/-- Behavior policy mixture `μ̂_b` from `algSubroutineBehaviorDP` on `stageOneOneEmpOcc`. -/
def stageOneTwoBehaviorPolicy {H N : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] [Nonempty A] (K : ℕ) (ξ : ℝ)
    (data1 : StageOneOneData H N S A) : PMF (Fin H → S → A) :=
  algSubroutineBehaviorDP K (initEmpStateDist data1.1) (stageOneOnePKernel ξ data1)
    (stageOneOnePKernel_nonneg ξ data1) (sum_stageOneOnePKernel_le_one_all ξ data1)

/-- Definitional unfolding of `Papers.arxiv_2304_07278.stageOneTwoBehaviorPolicy`. -/
theorem stageOneTwoBehaviorPolicy_def {H N : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] [Nonempty A] (K : ℕ) (ξ : ℝ)
    (data1 : StageOneOneData H N S A) :
    stageOneTwoBehaviorPolicy K ξ data1 =
      algSubroutineBehaviorDP K (initEmpStateDist data1.1) (stageOneOnePKernel ξ data1)
        (stageOneOnePKernel_nonneg ξ data1) (sum_stageOneOnePKernel_le_one_all ξ data1) := by rfl

/-- Expected Stage 1.1 empirical occupancy `d̂_h^{μ̂_b}(s, a)` under
`stageOneTwoBehaviorPolicy`. -/
def stageOneTwoMeanOcc {H N : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] [Nonempty A] (K : ℕ) (ξ : ℝ)
    (data1 : StageOneOneData H N S A) (h : Fin H) (s : S) (a : A) : ℝ :=
  ∑ π : Fin H → S → A,
    (stageOneTwoBehaviorPolicy K ξ data1 π).toReal * stageOneOneEmpOcc ξ data1 π h s a

/-- Definitional unfolding of `Papers.arxiv_2304_07278.stageOneTwoMeanOcc`. -/
theorem stageOneTwoMeanOcc_def {H N : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] [Nonempty A] (K : ℕ) (ξ : ℝ)
    (data1 : StageOneOneData H N S A) :
    stageOneTwoMeanOcc K ξ data1 = fun h s a ↦ ∑ π : Fin H → S → A,
      (stageOneTwoBehaviorPolicy K ξ data1 π).toReal *
        stageOneOneEmpOcc ξ data1 π h s a := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2304_07278.stageOneTwoMeanOcc`. -/
@[simp, grind =]
theorem stageOneTwoMeanOcc_apply {H N : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] [Nonempty A] (K : ℕ) (ξ : ℝ)
    (data1 : StageOneOneData H N S A) (h : Fin H) (s : S) (a : A) :
    stageOneTwoMeanOcc K ξ data1 h s a = ∑ π : Fin H → S → A,
      (stageOneTwoBehaviorPolicy K ξ data1 π).toReal *
        stageOneOneEmpOcc ξ data1 π h s a := by rfl

/-- Nonnegativity of `stageOneTwoMeanOcc`. -/
theorem stageOneTwoMeanOcc_nonneg {H N : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] [Nonempty A] (K : ℕ) (ξ : ℝ)
    (data1 : StageOneOneData H N S A) (h : Fin H) (s : S) (a : A) :
    0 ≤ stageOneTwoMeanOcc K ξ data1 h s a :=
  Finset.sum_nonneg fun π _ ↦
    mul_nonneg ENNReal.toReal_nonneg (stageOneOneEmpOcc_nonneg ξ data1 π h s a)

/-- Total expected Stage 1.1 empirical occupancy at step `h` is at most `1`. -/
theorem sum_stageOneTwoMeanOcc_le_one {H N : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] [Nonempty A] (K : ℕ) (hN : 1 ≤ N) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (data1 : StageOneOneData H N S A) (h : Fin H) :
    ∑ s : S, ∑ a : A, stageOneTwoMeanOcc K ξ data1 h s a ≤ 1 := by
  simp_rw [stageOneTwoMeanOcc_apply, Finset.sum_comm (s := (Finset.univ : Finset A))]
  rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]
  exact (Finset.sum_le_sum fun π _ ↦ mul_le_mul_of_nonneg_left
    (sum_stageOneOneEmpOcc_le_one hN hξ data1 π h) ENNReal.toReal_nonneg).trans_eq
    (by simp [PMF.sum_toReal_eq_one])

/-- Stage 1.2 near-optimality (`eq:near-optimality-condition`): both the unshifted and log-design
occupancy ratios against `stageOneTwoMeanOcc` are at most `2 * H * |S| * |A|`. -/
theorem stageOneTwoBehaviorPolicy_near_optimal {H K N : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] [Nonempty S] [Nonempty A]
    (hK : 1 ≤ K) (hH : 1 ≤ H) (hN : 1 ≤ N) {ξ : ℝ} (_hξ : 0 ≤ ξ)
    (data1 : StageOneOneData H N S A) (π : Fin H → S → A) :
    (∑ h : Fin H, ∑ s : S, ∑ a : A, stageOneOneEmpOcc ξ data1 π h s a /
        (1 / ((K : ℝ) * (H : ℝ)) + stageOneTwoMeanOcc K ξ data1 h s a)) ≤
        2 * (H : ℝ) * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) ∧
      (∑ h : Fin H, ∑ s : S, ∑ a : A,
        (1 / ((K : ℝ) * (H : ℝ)) + stageOneOneEmpOcc ξ data1 π h s a) /
          (1 / ((K : ℝ) * (H : ℝ)) + stageOneTwoMeanOcc K ξ data1 h s a)) ≤
        2 * (H : ℝ) * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) := by
  have hraw := algSubroutineBehaviorDP_empOcc_ratio_le hK hH
    (initEmpStateDist_nonneg data1.1) (sum_initEmpStateDist_eq_one hN data1.1).le
    (stageOneOnePKernel_nonneg ξ data1) (sum_stageOneOnePKernel_le_one_all ξ data1) π
  simpa only [← stageOneOneEmpOcc_def, ← stageOneTwoBehaviorPolicy_def,
    ← stageOneTwoMeanOcc_apply] using hraw

/-- Subsampling target count `N̂_h(s, a)` for Stage 1.2 / Stage 2 (`eq:lower-samples`). -/
def stageOneTwoSampleBound {H : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] [Nonempty A] (K N : ℕ) (ξ δ : ℝ)
    (data1 : StageOneOneData H N S A) (h : Fin H) (s : S) (a : A) : ℕ :=
  lowerSampleBoundNat K N ξ δ H (Fintype.card S) (Fintype.card A)
    (stageOneTwoMeanOcc K ξ data1 h s a)

/-- Definitional unfolding of `Papers.arxiv_2304_07278.stageOneTwoSampleBound`. -/
theorem stageOneTwoSampleBound_def {H : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] [Nonempty A] (K N : ℕ) (ξ δ : ℝ)
    (data1 : StageOneOneData H N S A) :
    stageOneTwoSampleBound K N ξ δ data1 = fun h s a ↦ lowerSampleBoundNat K N ξ δ H
      (Fintype.card S) (Fintype.card A) (stageOneTwoMeanOcc K ξ data1 h s a) := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2304_07278.stageOneTwoSampleBound`. -/
@[simp, grind =]
theorem stageOneTwoSampleBound_apply {H : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] [Nonempty A] (K N : ℕ) (ξ δ : ℝ)
    (data1 : StageOneOneData H N S A) (h : Fin H) (s : S) (a : A) :
    stageOneTwoSampleBound K N ξ δ data1 h s a = lowerSampleBoundNat K N ξ δ H
      (Fintype.card S) (Fintype.card A) (stageOneTwoMeanOcc K ξ data1 h s a) := by rfl

/-- Schedule bounds for `stageOneTwoSampleBound`: `≤ K`, active count `≤ K * H / 4`, and
`12 ≤ K * H`, `9 ≤ K * H` when `2 ≤ |S|` and `1 ≤ Nhat`. -/
theorem stageOneTwoSampleBound_schedule_spec {H N : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] [Nonempty A] (hH : 1 ≤ H) (hN : 1 ≤ N)
    {ξ δ : ℝ} (hξ : 0 ≤ ξ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (K : ℕ)
    (data1 : StageOneOneData H N S A) :
    let Nhat := stageOneTwoSampleBound K N ξ δ data1
    (∀ h s a, Nhat h s a ≤ K) ∧
      (Finset.univ.filter (fun x : Fin H × S × A ↦ 1 ≤ Nhat x.1 x.2.1 x.2.2)).card ≤ K * H / 4 ∧
      (2 ≤ Fintype.card S → ∀ h s a, 1 ≤ Nhat h s a → 12 ≤ K * H) ∧
      (2 ≤ Fintype.card S → ∀ h s a, 1 ≤ Nhat h s a → 9 ≤ K * H) :=
  lowerSampleBoundNat_schedule_spec hH hξ hδ0 hδ1
    (stageOneTwoMeanOcc_nonneg K ξ data1) (sum_stageOneTwoMeanOcc_le_one K hN hξ data1)

end StageOneTwoPolicy

/-! ### 2. Stage 1.2 visit-count lower-tail bound -/

section VisitCountConcentration

/-- Total visit count `N_h^b(s, a)` of `(s, a)` at step `h` across `K` rollout trajectories. -/
def stageOneTwoVisitCount {H K : ℕ} {S A : Type*} [DecidableEq S] [DecidableEq A]
    (trajs : Fin K → (Fin (H + 1) → S) × (Fin H → A)) (h : Fin H) (s : S) (a : A) : ℕ :=
  (Finset.univ.filter fun k : Fin K ↦ (trajs k).1 h.castSucc = s ∧ (trajs k).2 h = a).card

/-- Definitional unfolding of `Papers.arxiv_2304_07278.stageOneTwoVisitCount`. -/
theorem stageOneTwoVisitCount_def {H K : ℕ} {S A : Type*} [DecidableEq S] [DecidableEq A]
    (trajs : Fin K → (Fin (H + 1) → S) × (Fin H → A)) :
    stageOneTwoVisitCount trajs = fun h s a ↦ (Finset.univ.filter fun k : Fin K ↦
      (trajs k).1 h.castSucc = s ∧ (trajs k).2 h = a).card := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2304_07278.stageOneTwoVisitCount`. -/
@[simp, grind =]
theorem stageOneTwoVisitCount_apply {H K : ℕ} {S A : Type*} [DecidableEq S] [DecidableEq A]
    (trajs : Fin K → (Fin (H + 1) → S) × (Fin H → A)) (h : Fin H) (s : S) (a : A) :
    stageOneTwoVisitCount trajs h s a = (Finset.univ.filter fun k : Fin K ↦
      (trajs k).1 h.castSucc = s ∧ (trajs k).2 h = a).card := by rfl

/-- Indicator-sum representation of `stageOneTwoVisitCount`. -/
theorem stageOneTwoVisitCount_eq_sum_ite {H K : ℕ} {S A : Type*} [DecidableEq S] [DecidableEq A]
    (trajs : Fin K → (Fin (H + 1) → S) × (Fin H → A)) (h : Fin H) (s : S) (a : A) :
    (stageOneTwoVisitCount trajs h s a : ℝ) =
      ∑ k : Fin K, if (trajs k).1 h.castSucc = s ∧ (trajs k).2 h = a then (1 : ℝ) else 0 := by
  rw [stageOneTwoVisitCount_apply, Finset.card_filter, Nat.cast_sum]
  simp_rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

/-- Pointwise upper bound `stageOneTwoVisitCount trajs h s a ≤ K`. -/
theorem stageOneTwoVisitCount_le {H K : ℕ} {S A : Type*} [DecidableEq S] [DecidableEq A]
    (trajs : Fin K → (Fin (H + 1) → S) × (Fin H → A)) (h : Fin H) (s : S) (a : A) :
    stageOneTwoVisitCount trajs h s a ≤ K := by
  simpa [stageOneTwoVisitCount_apply] using Finset.card_filter_le (Finset.univ : Finset (Fin K)) _

/-- **Stage 1.2 visit-count lower tail (`analysis.tex` ll. 180–212)**: under `(1 / 2) *
stageOneOneEmpOcc - ξ / (4 * N) ≤ detOcc`, every `(h, s, a)` visits at least
`stageOneTwoSampleBound` times across `K` i.i.d. episodes outside probability `≤ δ`. -/
theorem measureReal_stageOneTwoVisitCount_lt_le {H K N : ℕ} {S A : Type*}
    [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (hHSA : 2 ≤ H * Fintype.card S * Fintype.card A)
    {ξ δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (P : Fin H → S → A → PMF S) (ρ : PMF S) {data1 : StageOneOneData H N S A}
    (hOcc : ∀ (h : Fin H) (π : Fin H → S → A) (s : S) (a : A),
      (1 / 2 : ℝ) * stageOneOneEmpOcc ξ data1 π h s a - ξ / (4 * (N : ℝ)) ≤
        detOcc P ρ π h s a) :
    ((pmfPi fun _ : Fin K ↦
        mixEpisodePMF P ρ (stageOneTwoBehaviorPolicy K ξ data1)).toMeasure).real
      {trajs | ¬ (∀ h s a,
        stageOneTwoSampleBound K N ξ δ data1 h s a ≤ stageOneTwoVisitCount trajs h s a)} ≤
      δ := by
  let μb := stageOneTwoBehaviorPolicy K ξ data1
  let μK := pmfPi fun _ : Fin K ↦ mixEpisodePMF P ρ μb
  have hHSA1 : (1 : ℝ) ≤ (H * Fintype.card S * Fintype.card A : ℝ) := by exact_mod_cast (by omega)
  let t : ℝ := Real.log ((H * Fintype.card S * Fintype.card A : ℝ) / δ)
  have ht_nn : 0 ≤ t := Real.log_nonneg ((one_le_div hδ0).mpr (hδ1.le.trans hHSA1))
  have hexp_t : Real.exp (-t) = δ / (H * Fintype.card S * Fintype.card A : ℝ) := by
    dsimp only [t]; rw [Real.exp_neg, Real.exp_log (div_pos (by linarith) hδ0), inv_div]
  let Bad (x : Fin H × S × A) : Set (Fin K → (Fin (H + 1) → S) × (Fin H → A)) :=
    {trajs | ¬ (stageOneTwoSampleBound K N ξ δ data1 x.1 x.2.1 x.2.2 ≤
      stageOneTwoVisitCount trajs x.1 x.2.1 x.2.2)}
  have hcover : {trajs | ¬ (∀ h s a, stageOneTwoSampleBound K N ξ δ data1 h s a ≤
      stageOneTwoVisitCount trajs h s a)} ⊆ ⋃ x ∈ Finset.univ, Bad x := fun _ ht ↦ by
    obtain ⟨h, hs⟩ := not_forall.mp ht; obtain ⟨s, ha⟩ := not_forall.mp hs
    obtain ⟨a, hf⟩ := not_forall.mp ha; exact Set.mem_biUnion (Finset.mem_univ (h, s, a)) hf
  have hslice : ∀ x : Fin H × S × A, (μK.toMeasure).real (Bad x) ≤ Real.exp (-t) := by
    rintro ⟨h, s, a⟩
    let q : ℝ := (mixStepStateActionPMF P ρ μb h (s, a)).toReal
    let f : (Fin (H + 1) → S) × (Fin H → A) → ℝ := fun τ ↦
      if τ.1 h.castSucc = s ∧ τ.2 h = a then 1 else 0
    let Z : Fin K → (Fin K → (Fin (H + 1) → S) × (Fin H → A)) → ℝ := fun k trajs ↦ f (trajs k)
    have hmF : Measurable f := fun _ _ ↦ (Set.toFinite _).measurableSet
    have hpi : μK.toMeasure = Measure.pi fun _ : Fin K ↦ (mixEpisodePMF P ρ μb).toMeasure :=
      pmfPi_toMeasure_eq _
    have hindep : iIndepFun Z μK.toMeasure := by
      rw [hpi]; exact iIndepFun_pi (X := fun _ ↦ f) fun _ ↦ hmF.aemeasurable
    have hZ_meas : ∀ k : Fin K, AEMeasurable (Z k) μK.toMeasure := fun k ↦
      (hmF.comp (measurable_pi_apply k)).aemeasurable
    have hmem : ∀ k : Fin K, ∀ᵐ trajs ∂μK.toMeasure, 0 ≤ Z k trajs ∧ Z k trajs ≤ 1 := fun _ ↦
      Filter.Eventually.of_forall fun _ ↦ by dsimp [Z, f]; split_ifs <;> norm_num
    have hq (k : Fin K) : μK.toMeasure[Z k] = q := by
      let proj : (Fin (H + 1) → S) × (Fin H → A) → S × A := fun τ ↦ (τ.1 h.castSucc, τ.2 h)
      let Y := fun trajs : Fin K → (Fin (H + 1) → S) × (Fin H → A) ↦ proj (trajs k)
      have hmP : Measurable proj := fun _ _ ↦ (Set.toFinite _).measurableSet
      have hmY : Measurable Y := fun _ _ ↦ (Set.toFinite _).measurableSet
      have hY_map : μK.toMeasure.map Y = (mixStepStateActionPMF P ρ μb h).toMeasure := by
        rw [show Y = proj ∘ (fun trajs ↦ trajs k) from rfl,
          ← Measure.map_map hmP (measurable_pi_apply k), hpi,
          (measurePreserving_eval _ k).map_eq, PMF.toMeasure_map _ _ hmP,
          mixStepStateActionPMF_def]
      rw [show (fun trajs ↦ Z k trajs) = fun trajs ↦ if Y trajs = (s, a) then 1 else 0 from
          funext fun _ ↦ by simp [Z, f, Y, proj, Prod.ext_iff],
        prob_weightMean_eq_integral hmY (measureReal_eq_pmf_toReal_of_map_eq hmY hY_map)
          (fun p ↦ if p = (s, a) then 1 else 0)]
      simp [weightMean_def, q]
    have hq_lb : (1 / 2 : ℝ) * stageOneTwoMeanOcc K ξ data1 h s a - ξ / (4 * (N : ℝ)) ≤ q := by
      dsimp only [q]; rw [mixStepStateActionPMF_apply_toReal, stageOneTwoMeanOcc_apply]
      calc (1 / 2 : ℝ) * (∑ π, (μb π).toReal * stageOneOneEmpOcc ξ data1 π h s a) -
              ξ / (4 * (N : ℝ))
          = ∑ π, (μb π).toReal * ((1 / 2 : ℝ) * stageOneOneEmpOcc ξ data1 π h s a -
              ξ / (4 * (N : ℝ))) := by
            simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, PMF.sum_toReal_eq_one,
              one_mul, Finset.mul_sum, mul_left_comm]
        _ ≤ _ := Finset.sum_le_sum fun π _ ↦
            mul_le_mul_of_nonneg_left (hOcc h π s a) ENNReal.toReal_nonneg
    have hsub : Bad (h, s, a) ⊆
        {trajs | (∑ k : Fin K, Z k trajs) < max ((1 / 2) * (K : ℝ) * q - 2 * t) 0} := by
      intro trajs ht; simp only [Bad, Set.mem_ofPred_eq, not_le] at ht ⊢
      rw [show ∑ k : Fin K, Z k trajs = (stageOneTwoVisitCount trajs h s a : ℝ) from
        (stageOneTwoVisitCount_eq_sum_ite trajs h s a).symm]
      refine (Nat.cast_lt.mpr ht).trans_le ?_
      rw [stageOneTwoSampleBound_apply, lowerSampleBoundNat_def]
      refine (Nat.floor_le (lowerSampleBoundReal_nonneg _ _ _ _ _ _ _ _)).trans ?_
      rw [lowerSampleBoundReal_def]; refine max_le_max_right 0 ?_
      have hmul := mul_le_mul_of_nonneg_left hq_lb (by positivity : 0 ≤ (1 / 2 : ℝ) * (K : ℝ))
      have hlin : (K : ℝ) / 4 * stageOneTwoMeanOcc K ξ data1 h s a -
          (K : ℝ) * ξ / (8 * (N : ℝ)) = (1 / 2 : ℝ) * (K : ℝ) *
          ((1 / 2 : ℝ) * stageOneTwoMeanOcc K ξ data1 h s a - ξ / (4 * (N : ℝ))) := by ring
      change (K : ℝ) / 4 * stageOneTwoMeanOcc K ξ data1 h s a - (K : ℝ) * ξ / (8 * (N : ℝ)) -
        3 * t ≤ (1 / 2) * (K : ℝ) * q - 2 * t
      linarith
    exact (measureReal_mono hsub (measure_ne_top _ _)).trans
      (iIndepFun.measureReal_sum_lt_half_mean_sub_le hindep hZ_meas hmem hq ht_nn)
  calc (μK.toMeasure).real {trajs | ¬ (∀ h s a,
          stageOneTwoSampleBound K N ξ δ data1 h s a ≤ stageOneTwoVisitCount trajs h s a)}
      ≤ ∑ x ∈ (Finset.univ : Finset (Fin H × S × A)), (μK.toMeasure).real (Bad x) :=
        (measureReal_mono hcover (measure_ne_top _ _)).trans
          (measureReal_biUnion_finset_le Finset.univ Bad)
    _ ≤ ∑ _x ∈ (Finset.univ : Finset (Fin H × S × A)), Real.exp (-t) :=
        Finset.sum_le_sum fun x _ ↦ hslice x
    _ = δ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_prod,
          Fintype.card_fin, nsmul_eq_mul, hexp_t]; push_cast
        rw [← mul_assoc, mul_div_cancel₀ _ (by linarith)]

end VisitCountConcentration

/-! ### 3. Subsampled empirical kernel and deterministic slot-machine rollouts -/

section SubsampledKernelAndRollouts

/-- Strict prior visit rank of episode `k` among earlier episodes `k'.val < k.val` visiting the
same `(s_h, a_h)` at step `h`. -/
def visitRank {H K : ℕ} {S A : Type*} [DecidableEq S] [DecidableEq A]
    (trajs : Fin K → (Fin (H + 1) → S) × (Fin H → A)) (h : Fin H) (k : Fin K) : ℕ :=
  (Finset.univ.filter fun k' : Fin K ↦
    k'.val < k.val ∧ (trajs k').1 h.castSucc = (trajs k).1 h.castSucc ∧
      (trajs k').2 h = (trajs k).2 h).card

/-- Definitional unfolding of `Papers.arxiv_2304_07278.visitRank`. -/
theorem visitRank_def {H K : ℕ} {S A : Type*} [DecidableEq S] [DecidableEq A]
    (trajs : Fin K → (Fin (H + 1) → S) × (Fin H → A)) (h : Fin H) :
    visitRank trajs h = fun k : Fin K ↦ (Finset.univ.filter fun k' : Fin K ↦
      k'.val < k.val ∧ (trajs k').1 h.castSucc = (trajs k).1 h.castSucc ∧
        (trajs k').2 h = (trajs k).2 h).card := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2304_07278.visitRank`. -/
@[simp, grind =]
theorem visitRank_apply {H K : ℕ} {S A : Type*} [DecidableEq S] [DecidableEq A]
    (trajs : Fin K → (Fin (H + 1) → S) × (Fin H → A)) (h : Fin H) (k : Fin K) :
    visitRank trajs h k = (Finset.univ.filter fun k' : Fin K ↦
      k'.val < k.val ∧ (trajs k').1 h.castSucc = (trajs k).1 h.castSucc ∧
        (trajs k').2 h = (trajs k).2 h).card := by rfl

/-- Subsampled Stage 2 empirical transition kernel `P̂_h^{sub}(s' | s, a)` constructed from the
first `min (m h s a) (stageOneTwoVisitCount trajs h s a)` visits (`eq:empirical-P-finite`,
`alg:offline_RL`). -/
def stageTwoSubsampledKernel {H K : ℕ} {S A : Type*} [DecidableEq S] [DecidableEq A]
    (m : Fin H → S → A → ℕ) (trajs : Fin K → (Fin (H + 1) → S) × (Fin H → A))
    (h : Fin H) (s : S) (a : A) (s' : S) : ℝ :=
  let nTrim := min (m h s a) (stageOneTwoVisitCount trajs h s a)
  if nTrim = 0 then 0 else (∑ k : Fin K, if (trajs k).1 h.castSucc = s ∧ (trajs k).2 h = a ∧
    visitRank trajs h k < nTrim ∧ (trajs k).1 h.succ = s' then (1 : ℝ) else 0) / (nTrim : ℝ)

/-- Definitional unfolding of `Papers.arxiv_2304_07278.stageTwoSubsampledKernel`. -/
theorem stageTwoSubsampledKernel_def {H K : ℕ} {S A : Type*} [DecidableEq S] [DecidableEq A]
    (m : Fin H → S → A → ℕ) (trajs : Fin K → (Fin (H + 1) → S) × (Fin H → A)) :
    stageTwoSubsampledKernel m trajs = fun h s a s' ↦
      let nTrim := min (m h s a) (stageOneTwoVisitCount trajs h s a)
      if nTrim = 0 then 0 else (∑ k : Fin K, if (trajs k).1 h.castSucc = s ∧ (trajs k).2 h = a ∧
        visitRank trajs h k < nTrim ∧ (trajs k).1 h.succ = s' then (1 : ℝ) else 0) /
          (nTrim : ℝ) := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2304_07278.stageTwoSubsampledKernel`. -/
theorem stageTwoSubsampledKernel_apply {H K : ℕ} {S A : Type*} [DecidableEq S] [DecidableEq A]
    (m : Fin H → S → A → ℕ) (trajs : Fin K → (Fin (H + 1) → S) × (Fin H → A))
    (h : Fin H) (s : S) (a : A) (s' : S) :
    stageTwoSubsampledKernel m trajs h s a s' =
      let nTrim := min (m h s a) (stageOneTwoVisitCount trajs h s a)
      if nTrim = 0 then 0 else (∑ k : Fin K, if (trajs k).1 h.castSucc = s ∧ (trajs k).2 h = a ∧
        visitRank trajs h k < nTrim ∧ (trajs k).1 h.succ = s' then (1 : ℝ) else 0) /
          (nTrim : ℝ) := by rfl

/-- Nonnegativity of `stageTwoSubsampledKernel`. -/
theorem stageTwoSubsampledKernel_nonneg {H K : ℕ} {S A : Type*} [DecidableEq S] [DecidableEq A]
    (m : Fin H → S → A → ℕ) (trajs : Fin K → (Fin (H + 1) → S) × (Fin H → A))
    (h : Fin H) (s : S) (a : A) (s' : S) :
    0 ≤ stageTwoSubsampledKernel m trajs h s a s' := by
  rw [stageTwoSubsampledKernel_apply]; dsimp only; split_ifs
  · exact le_rfl
  · exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num) (Nat.cast_nonneg _)

/-- Vanishing of `stageTwoSubsampledKernel` when `m h s a = 0`. -/
theorem stageTwoSubsampledKernel_eq_zero_of_eq_zero {H K : ℕ} {S A : Type*}
    [DecidableEq S] [DecidableEq A] {m : Fin H → S → A → ℕ}
    (trajs : Fin K → (Fin (H + 1) → S) × (Fin H → A)) {h : Fin H} {s : S} {a : A}
    (hm0 : m h s a = 0) (s' : S) : stageTwoSubsampledKernel m trajs h s a s' = 0 := by
  rw [stageTwoSubsampledKernel_apply]; simp [hm0]

private lemma visitRank_lt {H K : ℕ} {S A : Type*} [DecidableEq S] [DecidableEq A]
    (trajs : Fin K → (Fin (H + 1) → S) × (Fin H → A)) (h : Fin H) (k : Fin K) :
    visitRank trajs h k < K := by
  rw [visitRank_apply]
  exact (Finset.card_le_card fun k' hk' ↦ Finset.mem_Iio.mpr <| Fin.lt_def.mpr
    (Finset.mem_filter.mp hk').2.1).trans_lt (by rw [Fin.card_Iio]; exact k.isLt)

private lemma visitRank_orderEmbOfFin {H K : ℕ} {S A : Type*} [DecidableEq S] [DecidableEq A]
    (trajs : Fin K → (Fin (H + 1) → S) × (Fin H → A)) (h : Fin H) (s : S) (a : A)
    (i : Fin (Finset.univ.filter fun k : Fin K ↦
      (trajs k).1 h.castSucc = s ∧ (trajs k).2 h = a).card) :
    visitRank trajs h ((Finset.univ.filter fun k : Fin K ↦
      (trajs k).1 h.castSucc = s ∧ (trajs k).2 h = a).orderEmbOfFin rfl i) = i.val := by
  let V := Finset.univ.filter fun k : Fin K ↦ (trajs k).1 h.castSucc = s ∧ (trajs k).2 h = a
  let e := V.orderEmbOfFin rfl
  change visitRank trajs h (e i) = i.val
  have hsa := (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem V rfl i)).2
  have hfilter : (Finset.univ.filter fun k' : Fin K ↦
      k'.val < (e i).val ∧ (trajs k').1 h.castSucc = (trajs (e i)).1 h.castSucc ∧
        (trajs k').2 h = (trajs (e i)).2 h) = (Finset.Iio i).map e.toEmbedding := by
    ext k'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Finset.mem_Iio, RelEmbedding.coe_toEmbedding]
    refine ⟨fun ⟨hk'_lt, hk'_s, hk'_a⟩ ↦ ?_, fun ⟨j, hj_lt, hj⟩ ↦ ?_⟩
    · have hk'_V : k' ∈ (V : Set (Fin K)) := Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_univ k', hk'_s.trans hsa.1, hk'_a.trans hsa.2⟩)
      rw [← Finset.range_orderEmbOfFin V rfl] at hk'_V; obtain ⟨j, hj⟩ := hk'_V
      exact ⟨j, e.lt_iff_lt.mp (hj ▸ Fin.lt_def.mpr hk'_lt), hj⟩
    · have hej := (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem V rfl j)).2
      rw [← hj]
      exact ⟨Fin.lt_def.mp (e.lt_iff_lt.mpr hj_lt),
        hej.1.trans hsa.1.symm, hej.2.trans hsa.2.symm⟩
  rw [visitRank_apply, hfilter, Finset.card_map, Fin.card_Iio]

private lemma sum_filter_visit_orderEmb {H K : ℕ} {S A : Type*} [DecidableEq S] [DecidableEq A]
    (trajs : Fin K → (Fin (H + 1) → S) × (Fin H → A)) (h : Fin H) (s : S) (a : A)
    {n : ℕ} (hle : n ≤ (Finset.univ.filter fun k : Fin K ↦
      (trajs k).1 h.castSucc = s ∧ (trajs k).2 h = a).card) (f : Fin K → ℝ) :
    let V := Finset.univ.filter fun k : Fin K ↦ (trajs k).1 h.castSucc = s ∧ (trajs k).2 h = a
    let e := V.orderEmbOfFin rfl
    (∑ k : Fin K,
      if (trajs k).1 h.castSucc = s ∧ (trajs k).2 h = a ∧ visitRank trajs h k < n then f k
      else 0) = ∑ j : Fin n, f (e (Fin.castLE hle j)) := by
  intro V e
  have hmap : Finset.univ.map e.toEmbedding = V := by
    ext k; simp only [Finset.mem_map, Finset.mem_univ, true_and, RelEmbedding.coe_toEmbedding]
    refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ Finset.orderEmbOfFin_mem V rfl i, fun hk ↦ ?_⟩
    have hk' : k ∈ (V : Set (Fin K)) := hk; rwa [← Finset.range_orderEmbOfFin V rfl] at hk'
  have hbij : Finset.univ.filter (fun i : Fin V.card ↦ i.val < n) =
      Finset.univ.map ⟨Fin.castLE hle, Fin.castLE_injective hle⟩ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    exact ⟨fun hi ↦ ⟨⟨i.val, hi⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
  have hsplit (k : Fin K) : (if (trajs k).1 h.castSucc = s ∧ (trajs k).2 h = a ∧
      visitRank trajs h k < n then f k else 0) = if (trajs k).1 h.castSucc = s ∧
        (trajs k).2 h = a then (if visitRank trajs h k < n then f k else 0) else 0 := by
    by_cases h1 : (trajs k).1 h.castSucc = s <;> by_cases h2 : (trajs k).2 h = a <;> simp [h1, h2]
  simp_rw [hsplit]; rw [← Finset.sum_filter]
  change (∑ k ∈ V, if visitRank trajs h k < n then f k else 0) = _
  conv_lhs => rw [← hmap, Finset.sum_map]
  simp only [RelEmbedding.coe_toEmbedding]
  simp_rw [show ∀ a, visitRank trajs h (e a) = a.val from
    visitRank_orderEmbOfFin trajs h s a]
  rw [← Finset.sum_filter, hbij, Finset.sum_map]; rfl

/-- Stochasticity of `stageTwoSubsampledKernel` whenever `1 ≤ m h s a` and
`1 ≤ stageOneTwoVisitCount trajs h s a`. -/
theorem sum_stageTwoSubsampledKernel_eq_one {H K : ℕ} {S A : Type*} [Fintype S]
    [DecidableEq S] [DecidableEq A] {m : Fin H → S → A → ℕ}
    (trajs : Fin K → (Fin (H + 1) → S) × (Fin H → A)) {h : Fin H} {s : S} {a : A}
    (hm1 : 1 ≤ m h s a) (hc1 : 1 ≤ stageOneTwoVisitCount trajs h s a) :
    ∑ s' : S, stageTwoSubsampledKernel m trajs h s a s' = 1 := by
  let nTrim := min (m h s a) (stageOneTwoVisitCount trajs h s a)
  have hn_ne : nTrim ≠ 0 := by omega
  simp_rw [stageTwoSubsampledKernel_apply,
    show min (m h s a) (stageOneTwoVisitCount trajs h s a) = nTrim from rfl,
    ite_eq_right_iff.mpr fun hc ↦ absurd hc hn_ne]
  rw [← Finset.sum_div, Finset.sum_comm]
  have hinner (k : Fin K) :
      (∑ s' : S, if (trajs k).1 h.castSucc = s ∧ (trajs k).2 h = a ∧
          visitRank trajs h k < nTrim ∧ (trajs k).1 h.succ = s' then (1 : ℝ) else 0) =
        if (trajs k).1 h.castSucc = s ∧ (trajs k).2 h = a ∧ visitRank trajs h k < nTrim
        then 1 else 0 := by
    by_cases hk : (trajs k).1 h.castSucc = s ∧ (trajs k).2 h = a ∧ visitRank trajs h k < nTrim
    · simp only [hk, true_and, ↓reduceIte]
      rw [Finset.sum_ite_eq Finset.univ ((trajs k).1 h.succ) (fun _ ↦ (1 : ℝ))]; simp
    · simp only [hk, ↓reduceIte]; exact Finset.sum_eq_zero fun _ _ ↦
        ite_eq_right_iff.mpr fun hf ↦ False.elim (hk ⟨hf.1, hf.2.1, hf.2.2.1⟩)
  have hle : nTrim ≤ (Finset.univ.filter fun k : Fin K ↦
      (trajs k).1 h.castSucc = s ∧ (trajs k).2 h = a).card :=
    (stageOneTwoVisitCount_apply trajs h s a).symm ▸ min_le_right _ _
  simp_rw [hinner]
  rw [sum_filter_visit_orderEmb trajs h s a hle (fun _ ↦ 1), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, div_self (Nat.cast_ne_zero.mpr hn_ne)]

/-- Validity bundle for `stageTwoSubsampledKernel m trajs` matching `offlineValue`. -/
theorem stageTwoSubsampledKernel_valid {H K : ℕ} {S A : Type*} [Fintype S]
    [DecidableEq S] [DecidableEq A] {m : Fin H → S → A → ℕ}
    {trajs : Fin K → (Fin (H + 1) → S) × (Fin H → A)}
    (hvisit : ∀ h s a, m h s a ≤ stageOneTwoVisitCount trajs h s a)
    (h : Fin H) (s : S) (a : A) :
    (m h s a = 0 → ∀ s', stageTwoSubsampledKernel m trajs h s a s' = 0) ∧
      (1 ≤ m h s a → (∀ s', 0 ≤ stageTwoSubsampledKernel m trajs h s a s') ∧
        ∑ s', stageTwoSubsampledKernel m trajs h s a s' = 1) :=
  ⟨fun hm0 s' ↦ stageTwoSubsampledKernel_eq_zero_of_eq_zero trajs hm0 s',
    fun hm1 ↦ ⟨fun s' ↦ stageTwoSubsampledKernel_nonneg m trajs h s a s',
      sum_stageTwoSubsampledKernel_eq_one trajs hm1 (hm1.trans (hvisit h s a))⟩⟩

/-- Deterministic `m`-step trajectory prefix from `s₀`, policy `π`, and table `z₀`. -/
def runOneEpisodePrefix {H : ℕ} {S A : Type*} (s₀ : S) (π : Fin H → S → A)
    (z₀ : Fin H → S → A → S) : ∀ m : ℕ, m ≤ H → (Fin (m + 1) → S) × (Fin m → A)
  | 0, _ => (fun _ ↦ s₀, Fin.elim0)
  | m + 1, hm =>
    let τ := runOneEpisodePrefix s₀ π z₀ m (Nat.le_of_succ_le hm)
    let aCurr := π ⟨m, hm⟩ (τ.1 (Fin.last m))
    (Fin.snoc τ.1 (z₀ ⟨m, hm⟩ (τ.1 (Fin.last m)) aCurr), Fin.snoc τ.2 aCurr)

/-- Base case of `runOneEpisodePrefix` at `m = 0`. -/
@[simp]
theorem runOneEpisodePrefix_zero {H : ℕ} {S A : Type*} (s₀ : S) (π : Fin H → S → A)
    (z₀ : Fin H → S → A → S) (h0 : 0 ≤ H) :
    runOneEpisodePrefix s₀ π z₀ 0 h0 = (fun _ ↦ s₀, Fin.elim0) := by rfl

/-- Step case of `runOneEpisodePrefix` at `m + 1`. -/
@[simp]
theorem runOneEpisodePrefix_succ {H : ℕ} {S A : Type*} (s₀ : S) (π : Fin H → S → A)
    (z₀ : Fin H → S → A → S) {m : ℕ} (hm : m + 1 ≤ H) :
    runOneEpisodePrefix s₀ π z₀ (m + 1) hm =
      let τ := runOneEpisodePrefix s₀ π z₀ m (Nat.le_of_succ_le hm)
      let aCurr := π ⟨m, hm⟩ (τ.1 (Fin.last m))
      (Fin.snoc τ.1 (z₀ ⟨m, hm⟩ (τ.1 (Fin.last m)) aCurr), Fin.snoc τ.2 aCurr) := by rfl

/-- Full-horizon deterministic episode rollout `runOneEpisode` from `s₀`, `π`, and `z₀`. -/
def runOneEpisode {H : ℕ} {S A : Type*} (s₀ : S) (π : Fin H → S → A)
    (z₀ : Fin H → S → A → S) : (Fin (H + 1) → S) × (Fin H → A) :=
  runOneEpisodePrefix s₀ π z₀ H le_rfl

/-- Definitional unfolding of `Papers.arxiv_2304_07278.runOneEpisode`. -/
theorem runOneEpisode_def {H : ℕ} {S A : Type*} (s₀ : S) (π : Fin H → S → A)
    (z₀ : Fin H → S → A → S) :
    runOneEpisode s₀ π z₀ = runOneEpisodePrefix s₀ π z₀ H le_rfl := by rfl

private lemma runOneEpisodePrefix_zero_state {H : ℕ} {S A : Type*} (s₀ : S) (π : Fin H → S → A)
    (z₀ : Fin H → S → A → S) : ∀ (m : ℕ) (hm : m ≤ H),
    (runOneEpisodePrefix s₀ π z₀ m hm).1 0 = s₀
  | 0, _ => rfl
  | m + 1, hm => by
    rw [runOneEpisodePrefix_succ]; dsimp only
    rw [← Fin.castSucc_zero, Fin.snoc_castSucc]
    exact runOneEpisodePrefix_zero_state s₀ π z₀ m (Nat.le_of_succ_le hm)

private lemma runOneEpisode_zero {H : ℕ} {S A : Type*} (s₀ : S) (π : Fin H → S → A)
    (z₀ : Fin H → S → A → S) : (runOneEpisode s₀ π z₀).1 0 = s₀ :=
  runOneEpisodePrefix_zero_state s₀ π z₀ H le_rfl

private lemma runOneEpisodePrefix_proj {H : ℕ} {S A : Type*} (s₀ : S) (π : Fin H → S → A)
    (z₀ : Fin H → S → A → S) {k m : ℕ} (hk : k ≤ H) (hkm : k ≤ m) (hm : m ≤ H) :
    (fun i ↦ (runOneEpisodePrefix s₀ π z₀ m hm).1 (Fin.castLE (Nat.succ_le_succ hkm) i),
      fun i ↦ (runOneEpisodePrefix s₀ π z₀ m hm).2 (Fin.castLE hkm i)) =
      runOneEpisodePrefix s₀ π z₀ k hk := by
  induction m with
  | zero => obtain rfl : k = 0 := Nat.le_zero.mp hkm; ext i <;> simp
  | succ m ih =>
    rcases eq_or_lt_of_le hkm with rfl | hlt
    · rfl
    · have hkm' : k ≤ m := Nat.lt_succ_iff.mp hlt
      rw [runOneEpisodePrefix_succ]; have hih := ih hkm' (Nat.le_of_succ_le hm)
      refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;> dsimp only
      · rw [show Fin.castLE (Nat.succ_le_succ hkm) i =
            (Fin.castLE (Nat.succ_le_succ hkm') i).castSucc from Fin.ext rfl, Fin.snoc_castSucc]
        exact congrFun (congrArg Prod.fst hih) i
      · rw [show Fin.castLE hkm i =
            (Fin.castLE hkm' i).castSucc from Fin.ext rfl, Fin.snoc_castSucc]
        exact congrFun (congrArg Prod.snd hih) i

private lemma runOneEpisode_proj_succ {H : ℕ} {S A : Type*} (s₀ : S) (π : Fin H → S → A)
    (z₀ : Fin H → S → A → S) (h : Fin H) :
    (runOneEpisode s₀ π z₀).1 h.castSucc =
      (runOneEpisodePrefix s₀ π z₀ h.val (Nat.le_of_succ_le h.isLt)).1 (Fin.last h.val) ∧
    (runOneEpisode s₀ π z₀).2 h =
      (runOneEpisodePrefix s₀ π z₀ (h.val + 1) h.isLt).2 (Fin.last h.val) ∧
    (runOneEpisode s₀ π z₀).1 h.succ =
      (runOneEpisodePrefix s₀ π z₀ (h.val + 1) h.isLt).1 (Fin.last (h.val + 1)) := by
  have hk1 : h.val + 1 ≤ H := h.isLt; have hk0 : h.val ≤ H := Nat.le_of_succ_le hk1
  rw [runOneEpisode_def]
  exact ⟨by rw [← runOneEpisodePrefix_proj s₀ π z₀ hk0 hk0 le_rfl]; rfl,
    by rw [← runOneEpisodePrefix_proj s₀ π z₀ hk1 hk1 le_rfl]; rfl,
    by rw [← runOneEpisodePrefix_proj s₀ π z₀ hk1 hk1 le_rfl]; rfl⟩

private lemma runOneEpisode_act {H : ℕ} {S A : Type*} (s₀ : S) (π : Fin H → S → A)
    (z₀ : Fin H → S → A → S) (h : Fin H) :
    (runOneEpisode s₀ π z₀).2 h = π h ((runOneEpisode s₀ π z₀).1 h.castSucc) := by
  obtain ⟨h1, h2, _⟩ := runOneEpisode_proj_succ s₀ π z₀ h
  rw [h2, h1, runOneEpisodePrefix_succ]; simp [Fin.snoc_last]

/-- Next state `(runOneEpisode s₀ π z₀).1 h.succ` equals `z₀ h s_h a_h`. -/
theorem runOneEpisode_succ {H : ℕ} {S A : Type*} (s₀ : S) (π : Fin H → S → A)
    (z₀ : Fin H → S → A → S) (h : Fin H) :
    (runOneEpisode s₀ π z₀).1 h.succ =
      z₀ h ((runOneEpisode s₀ π z₀).1 h.castSucc) ((runOneEpisode s₀ π z₀).2 h) := by
  obtain ⟨h2, h3, h1⟩ := runOneEpisode_proj_succ s₀ π z₀ h
  rw [h1, h2, h3, runOneEpisodePrefix_succ]; simp

/-- Prefix visit count of `(s, a)` at step `h` across `k` rollout trajectories. -/
def episodeVisitCount {H k : ℕ} {S A : Type*} [DecidableEq S] [DecidableEq A]
    (pref : Fin k → (Fin (H + 1) → S) × (Fin H → A)) (h : Fin H) (s : S) (a : A) : ℕ :=
  (Finset.univ.filter fun j : Fin k ↦ (pref j).1 h.castSucc = s ∧ (pref j).2 h = a).card

/-- Definitional unfolding of `Papers.arxiv_2304_07278.episodeVisitCount`. -/
theorem episodeVisitCount_def {H k : ℕ} {S A : Type*} [DecidableEq S] [DecidableEq A]
    (pref : Fin k → (Fin (H + 1) → S) × (Fin H → A)) :
    episodeVisitCount pref = fun h s a ↦ (Finset.univ.filter fun j : Fin k ↦
      (pref j).1 h.castSucc = s ∧ (pref j).2 h = a).card := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2304_07278.episodeVisitCount`. -/
@[simp, grind =]
theorem episodeVisitCount_apply {H k : ℕ} {S A : Type*} [DecidableEq S] [DecidableEq A]
    (pref : Fin k → (Fin (H + 1) → S) × (Fin H → A)) (h : Fin H) (s : S) (a : A) :
    episodeVisitCount pref h s a = (Finset.univ.filter fun j : Fin k ↦
      (pref j).1 h.castSucc = s ∧ (pref j).2 h = a).card := by rfl

/-- Upper bound `episodeVisitCount pref h s a ≤ k`. -/
theorem episodeVisitCount_le {H k : ℕ} {S A : Type*} [DecidableEq S] [DecidableEq A]
    (pref : Fin k → (Fin (H + 1) → S) × (Fin H → A)) (h : Fin H) (s : S) (a : A) :
    episodeVisitCount pref h s a ≤ k := by
  simpa [episodeVisitCount_apply] using Finset.card_filter_le (Finset.univ : Finset (Fin k)) _

/-- `episodeVisitCount` after appending one trajectory via `Fin.snoc`. -/
theorem episodeVisitCount_snoc {H k : ℕ} {S A : Type*} [DecidableEq S] [DecidableEq A]
    (pref : Fin k → (Fin (H + 1) → S) × (Fin H → A))
    (τ : (Fin (H + 1) → S) × (Fin H → A)) (h : Fin H) (s : S) (a : A) :
    episodeVisitCount (Fin.snoc pref τ) h s a =
      episodeVisitCount pref h s a + if τ.1 h.castSucc = s ∧ τ.2 h = a then 1 else 0 := by
  simp only [episodeVisitCount_apply, Finset.card_filter, Fin.sum_univ_castSucc,
    Fin.snoc_castSucc, Fin.snoc_last]

/-- Sequential `k`-episode rollout prefix (`k ≤ K`) consuming `Z` via `episodeVisitCount`. -/
def runPrefixEpisodes {H K : ℕ} {S A : Type*} [DecidableEq S] [DecidableEq A]
    (s0Vec : Fin K → S) (piVec : Fin K → Fin H → S → A) (Z : Fin H → S → A → Fin K → S) :
    ∀ k : ℕ, k ≤ K → Fin k → (Fin (H + 1) → S) × (Fin H → A)
  | 0, _ => Fin.elim0
  | k + 1, hk =>
    let prev := runPrefixEpisodes s0Vec piVec Z k (Nat.le_of_succ_le hk)
    let z₀ : Fin H → S → A → S := fun h s a ↦ Z h s a ⟨episodeVisitCount prev h s a,
      Nat.lt_of_le_of_lt (episodeVisitCount_le prev h s a) hk⟩
    Fin.snoc prev (runOneEpisode (s0Vec ⟨k, hk⟩) (piVec ⟨k, hk⟩) z₀)

/-- Base case of `runPrefixEpisodes` at `k = 0`. -/
@[simp]
theorem runPrefixEpisodes_zero {H K : ℕ} {S A : Type*} [DecidableEq S] [DecidableEq A]
    (s0Vec : Fin K → S) (piVec : Fin K → Fin H → S → A) (Z : Fin H → S → A → Fin K → S)
    (h0 : 0 ≤ K) : runPrefixEpisodes s0Vec piVec Z 0 h0 = Fin.elim0 := by rfl

/-- Step case of `runPrefixEpisodes` at `k + 1`. -/
@[simp]
theorem runPrefixEpisodes_succ {H K : ℕ} {S A : Type*} [DecidableEq S] [DecidableEq A]
    (s0Vec : Fin K → S) (piVec : Fin K → Fin H → S → A) (Z : Fin H → S → A → Fin K → S)
    {k : ℕ} (hk : k + 1 ≤ K) :
    runPrefixEpisodes s0Vec piVec Z (k + 1) hk =
      let prev := runPrefixEpisodes s0Vec piVec Z k (Nat.le_of_succ_le hk)
      let z₀ : Fin H → S → A → S := fun h s a ↦ Z h s a ⟨episodeVisitCount prev h s a,
        Nat.lt_of_le_of_lt (episodeVisitCount_le prev h s a) hk⟩
      Fin.snoc prev (runOneEpisode (s0Vec ⟨k, hk⟩) (piVec ⟨k, hk⟩) z₀) := by rfl

/-- Full `K`-episode slot-machine rollout map `runEpisodes`. -/
def runEpisodes {H K : ℕ} {S A : Type*} [DecidableEq S] [DecidableEq A]
    (s0Vec : Fin K → S) (piVec : Fin K → Fin H → S → A) (Z : Fin H → S → A → Fin K → S) :
    Fin K → (Fin (H + 1) → S) × (Fin H → A) :=
  runPrefixEpisodes s0Vec piVec Z K le_rfl

/-- Definitional unfolding of `Papers.arxiv_2304_07278.runEpisodes`. -/
theorem runEpisodes_def {H K : ℕ} {S A : Type*} [DecidableEq S] [DecidableEq A]
    (s0Vec : Fin K → S) (piVec : Fin K → Fin H → S → A) (Z : Fin H → S → A → Fin K → S) :
    runEpisodes s0Vec piVec Z = runPrefixEpisodes s0Vec piVec Z K le_rfl := by rfl

private lemma runPrefixEpisodes_proj {H K : ℕ} {S A : Type*} [DecidableEq S] [DecidableEq A]
    (s0Vec : Fin K → S) (piVec : Fin K → Fin H → S → A) (Z : Fin H → S → A → Fin K → S)
    {k m : ℕ} (hk : k ≤ K) (hkm : k ≤ m) (hm : m ≤ K) (j : Fin k) :
    runPrefixEpisodes s0Vec piVec Z m hm (Fin.castLE hkm j) =
      runPrefixEpisodes s0Vec piVec Z k hk j := by
  induction m with
  | zero => obtain rfl : k = 0 := Nat.le_zero.mp hkm; exact Fin.elim0 j
  | succ m ih =>
    rcases eq_or_lt_of_le hkm with rfl | hlt
    · rfl
    · have hkm' : k ≤ m := Nat.lt_succ_iff.mp hlt
      rw [runPrefixEpisodes_succ, show Fin.castLE hkm j =
        (Fin.castLE hkm' j).castSucc from Fin.ext rfl, Fin.snoc_castSucc]
      exact ih hkm' (Nat.le_of_succ_le hm)

private lemma visitRank_snoc_last {H k : ℕ} {S A : Type*} [DecidableEq S] [DecidableEq A]
    (pref : Fin k → (Fin (H + 1) → S) × (Fin H → A))
    (τ : (Fin (H + 1) → S) × (Fin H → A)) (h : Fin H) :
    visitRank (Fin.snoc pref τ) h (Fin.last k) =
      episodeVisitCount pref h (τ.1 h.castSucc) (τ.2 h) := by
  rw [visitRank_apply, episodeVisitCount_apply, Finset.card_filter, Finset.card_filter,
    Fin.sum_univ_castSucc]; simp [Fin.snoc_castSucc, Fin.snoc_last]

private lemma visitRank_snoc_castSucc {H k : ℕ} {S A : Type*} [DecidableEq S] [DecidableEq A]
    (pref : Fin k → (Fin (H + 1) → S) × (Fin H → A))
    (τ : (Fin (H + 1) → S) × (Fin H → A)) (h : Fin H) (j : Fin k) :
    visitRank (Fin.snoc pref τ) h j.castSucc = visitRank pref h j := by
  rw [visitRank_apply, visitRank_apply, Finset.card_filter, Finset.card_filter,
    Fin.sum_univ_castSucc]; simp [Fin.snoc_castSucc, Nat.not_lt_of_gt j.isLt]

private lemma runPrefixEpisodes_spec {H K : ℕ} {S A : Type*} [DecidableEq S] [DecidableEq A]
    (s0Vec : Fin K → S) (piVec : Fin K → Fin H → S → A) (Z : Fin H → S → A → Fin K → S)
    {k : ℕ} (hk : k ≤ K) (j : Fin k) (h : Fin H) :
    let pref := runPrefixEpisodes s0Vec piVec Z k hk
    visitRank pref h j < K ∧ (pref j).1 h.succ = Z h ((pref j).1 h.castSucc) ((pref j).2 h)
      ⟨visitRank pref h j, (visitRank_lt pref h j).trans_le hk⟩ := by
  induction k with
  | zero => exact Fin.elim0 j
  | succ k ih =>
    have hk0 : k ≤ K := Nat.le_of_succ_le hk
    set prev := runPrefixEpisodes s0Vec piVec Z k hk0
    set z₀ : Fin H → S → A → S := fun h' s a ↦ Z h' s a ⟨episodeVisitCount prev h' s a,
      Nat.lt_of_le_of_lt (episodeVisitCount_le prev h' s a) hk⟩
    set τ := runOneEpisode (s0Vec ⟨k, hk⟩) (piVec ⟨k, hk⟩) z₀
    refine ⟨(visitRank_lt _ h j).trans_le hk, ?_⟩
    rw [runPrefixEpisodes_succ]; refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
    · simp only [Fin.snoc_last]; rw [runOneEpisode_succ]
      exact congrArg _ (Fin.ext (visitRank_snoc_last prev τ h).symm)
    · simp only [Fin.snoc_castSucc]; rw [(ih hk0 j₀).2]
      exact congrArg _ (Fin.ext (visitRank_snoc_castSucc prev τ h j₀).symm)

/-- **Subsampled-kernel / transition-tape equality**: when every `(h, s, a)` has `≥ m h s a`
visits in `runEpisodes s0Vec piVec Z`, `stageTwoSubsampledKernel` equals `tapeEmpiricalKernel`. -/
theorem stageTwoSubsampledKernel_runEpisodes_eq {H K : ℕ} {S A : Type*}
    [DecidableEq S] [DecidableEq A] {m : Fin H → S → A → ℕ} (hm : ∀ h s a, m h s a ≤ K)
    (s0Vec : Fin K → S) (piVec : Fin K → Fin H → S → A) (Z : Fin H → S → A → Fin K → S)
    (hvisit : ∀ h s a, m h s a ≤ stageOneTwoVisitCount (runEpisodes s0Vec piVec Z) h s a) :
    stageTwoSubsampledKernel m (runEpisodes s0Vec piVec Z) = tapeEmpiricalKernel m hm Z := by
  ext h s a s'; set trajs := runEpisodes s0Vec piVec Z
  rw [stageTwoSubsampledKernel_apply, tapeEmpiricalKernel_def, empiricalCatWeight_def,
    Nat.min_eq_left (hvisit h s a)]
  by_cases hm0 : m h s a = 0
  · simp [hm0]
  · simp only [hm0, ↓reduceIte]
    have hsplit (k : Fin K) : (if (trajs k).1 h.castSucc = s ∧ (trajs k).2 h = a ∧
        visitRank trajs h k < m h s a ∧ (trajs k).1 h.succ = s' then (1 : ℝ) else 0) =
        if (trajs k).1 h.castSucc = s ∧ (trajs k).2 h = a ∧ visitRank trajs h k < m h s a then
          (if (trajs k).1 h.succ = s' then (1 : ℝ) else 0) else 0 := by
      by_cases h1 : (trajs k).1 h.castSucc = s <;> by_cases h2 : (trajs k).2 h = a <;>
        by_cases h3 : visitRank trajs h k < m h s a <;>
          simp only [h1, h2, h3, true_and, false_and, ↓reduceIte]
    let V := Finset.univ.filter fun k : Fin K ↦ (trajs k).1 h.castSucc = s ∧ (trajs k).2 h = a
    let e := V.orderEmbOfFin rfl
    have hm_V : m h s a ≤ V.card := (stageOneTwoVisitCount_apply trajs h s a).symm ▸ hvisit h s a
    simp_rw [hsplit, sum_filter_visit_orderEmb trajs h s a hm_V]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hej := (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem V rfl (Fin.castLE hm_V j))).2
    rw [show (trajs (e (Fin.castLE hm_V j))).1 h.succ = Z h s a (Fin.castLE (hm h s a) j) from by
      change (runPrefixEpisodes s0Vec piVec Z K le_rfl (e (Fin.castLE hm_V j))).1 h.succ = _
      rw [(runPrefixEpisodes_spec s0Vec piVec Z le_rfl (e (Fin.castLE hm_V j)) h).2]
      exact congr (congr (congrArg (Z h) hej.1) hej.2)
        (Fin.ext (visitRank_orderEmbOfFin trajs h s a (Fin.castLE hm_V j)))]

end SubsampledKernelAndRollouts

/-! ### 4. Joint slot-machine `PMF` coupling -/

section JointSlotMachineCoupling

/-- Joint slot-machine `PMF` sampling `s0Vec`, `piVec`, and i.i.d. transition tape `Z`. -/
def stageOneTwoJointPMF {H K : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A]
    (P : Fin H → S → A → PMF S) (ρ : PMF S) (μ : PMF (Fin H → S → A)) :
    PMF ((Fin K → S) × (Fin K → Fin H → S → A) × (Fin H → S → A → Fin K → S)) :=
  (pmfPi fun _ : Fin K ↦ ρ).bind fun s0Vec ↦
    (pmfPi fun _ : Fin K ↦ μ).bind fun piVec ↦
      (pmfPi fun h ↦ pmfPi fun s ↦ pmfPi fun a ↦ pmfPi fun _ : Fin K ↦ P h s a).map
        fun Z ↦ (s0Vec, piVec, Z)

/-- Definitional unfolding of `Papers.arxiv_2304_07278.stageOneTwoJointPMF`. -/
theorem stageOneTwoJointPMF_def {H K : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A]
    (P : Fin H → S → A → PMF S) (ρ : PMF S) (μ : PMF (Fin H → S → A)) :
    stageOneTwoJointPMF (K := K) P ρ μ =
      (pmfPi fun _ : Fin K ↦ ρ).bind fun s0Vec ↦
        (pmfPi fun _ : Fin K ↦ μ).bind fun piVec ↦
          (pmfPi fun h ↦ pmfPi fun s ↦ pmfPi fun a ↦ pmfPi fun _ : Fin K ↦ P h s a).map
            fun Z ↦ (s0Vec, piVec, Z) := by rfl

/-- Transition-tape marginal of `stageOneTwoJointPMF` equals the `(h, s, a, k)` product `PMF`. -/
theorem stageOneTwoJointPMF_map_tape {H K : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A]
    (P : Fin H → S → A → PMF S) (ρ : PMF S) (μ : PMF (Fin H → S → A)) :
    (stageOneTwoJointPMF (K := K) P ρ μ).map (fun ω ↦ ω.2.2) =
      pmfPi fun h ↦ pmfPi fun s ↦ pmfPi fun a ↦ pmfPi fun _ : Fin K ↦ P h s a := by
  rw [stageOneTwoJointPMF_def]
  simp [PMF.map_bind, PMF.map_comp, Function.comp_def,
    show (fun Z : Fin H → S → A → Fin K → S ↦ Z) = id from rfl, PMF.map_id]

/-- Transition-tape marginal measure of `stageOneTwoJointPMF` equals `transitionTapeMeasure P`. -/
theorem stageOneTwoJointPMF_map_tape_toMeasure {H K : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] [MeasurableSpace S] [MeasurableSpace A]
    (P : Fin H → S → A → PMF S) (ρ : PMF S) (μ : PMF (Fin H → S → A)) :
    ((stageOneTwoJointPMF (K := K) P ρ μ).toMeasure).map (fun ω ↦ ω.2.2) =
      transitionTapeMeasure (K := K) P := by
  rw [PMF.toMeasure_map (fun ω : (Fin K → S) × (Fin K → Fin H → S → A) ×
      (Fin H → S → A → Fin K → S) ↦ ω.2.2) _ (measurable_snd.comp measurable_snd),
    stageOneTwoJointPMF_map_tape, transitionTapeMeasure_def]
  simp_rw [pmfPi_toMeasure_eq]

private def tapeFlatEquiv (H K : ℕ) (S A : Type*) :
    (Fin H → S → A → Fin K → S) ≃ (Fin H × S × A × Fin K → S) :=
  ⟨fun Z x ↦ Z x.1 x.2.1 x.2.2.1 x.2.2.2, fun W h s a k ↦ W (h, s, a, k),
    fun _ ↦ rfl, fun _ ↦ rfl⟩

private def slotOf {H K : ℕ} {S A : Type*} [DecidableEq S] [DecidableEq A]
    (trajs : Fin K → (Fin (H + 1) → S) × (Fin H → A)) (p : Fin H × Fin K) :
    Fin H × S × A × Fin K :=
  (p.1, (trajs p.2).1 p.1.castSucc, (trajs p.2).2 p.1,
    ⟨visitRank trajs p.1 p.2, visitRank_lt trajs p.1 p.2⟩)

private lemma slotOf_injective {H K : ℕ} {S A : Type*} [DecidableEq S] [DecidableEq A]
    (trajs : Fin K → (Fin (H + 1) → S) × (Fin H → A)) : Function.Injective (slotOf trajs) := by
  rintro ⟨h₁, k₁⟩ ⟨h₂, k₂⟩ heq
  simp only [slotOf, Prod.mk.injEq] at heq; rcases heq with ⟨rfl, hs, ha, hrank⟩
  have hlt {a b : Fin K} (hab : a.val < b.val)
      (hbs : (trajs a).1 h₁.castSucc = (trajs b).1 h₁.castSucc)
      (hba : (trajs a).2 h₁ = (trajs b).2 h₁) : visitRank trajs h₁ a < visitRank trajs h₁ b := by
    rw [visitRank_apply, visitRank_apply]
    refine Finset.card_lt_card ⟨fun k' hk' ↦ ?_, fun hsub ↦ Nat.lt_irrefl _ (Finset.mem_filter.mp
      (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hab, hbs, hba⟩))).2.1⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk' ⊢
    exact ⟨hk'.1.trans hab, hk'.2.1.trans hbs, hk'.2.2.trans hba⟩
  rcases Nat.lt_trichotomy k₁.val k₂.val with h | h | h
  · exact absurd (congrArg Fin.val hrank) (hlt h hs ha).ne
  · exact congrArg (h₁, ·) (Fin.ext h)
  · exact absurd (congrArg Fin.val hrank).symm (hlt h hs.symm ha.symm).ne

private lemma runEpisodes_eq_iff {H K : ℕ} {S A : Type*} [DecidableEq S] [DecidableEq A]
    (trajs : Fin K → (Fin (H + 1) → S) × (Fin H → A))
    (s0Vec : Fin K → S) (piVec : Fin K → Fin H → S → A) (Z : Fin H → S → A → Fin K → S) :
    trajs = runEpisodes s0Vec piVec Z ↔
      (s0Vec = fun k ↦ (trajs k).1 0) ∧
      (∀ k h, piVec k h ((trajs k).1 h.castSucc) = (trajs k).2 h) ∧
      (∀ p : Fin H × Fin K,
        Z p.1 ((trajs p.2).1 p.1.castSucc) ((trajs p.2).2 p.1)
          ⟨visitRank trajs p.1 p.2, visitRank_lt trajs p.1 p.2⟩ = (trajs p.2).1 p.1.succ) := by
  constructor
  · intro htrajs; subst htrajs
    have hrun (k : Fin K) : ∃ z₀,
        runEpisodes s0Vec piVec Z k = runOneEpisode (s0Vec k) (piVec k) z₀ := by
      rw [runEpisodes_def, show k = Fin.castLE k.isLt (Fin.last k.val) from Fin.ext rfl,
        runPrefixEpisodes_proj s0Vec piVec Z k.isLt k.isLt le_rfl (Fin.last k.val),
        runPrefixEpisodes_succ, Fin.snoc_last]; exact ⟨_, rfl⟩
    refine ⟨funext fun k ↦ ?_, fun k h ↦ ?_, fun ⟨h, k⟩ ↦
      (runPrefixEpisodes_spec s0Vec piVec Z le_rfl k h).2.symm⟩
    · obtain ⟨_, hz⟩ := hrun k; rw [hz, runOneEpisode_zero]
    · obtain ⟨_, hz⟩ := hrun k; rw [hz, runOneEpisode_act]
  · rintro ⟨hs0, hpi, hZ⟩
    have hpref : ∀ (k : ℕ) (hk : k ≤ K),
        runPrefixEpisodes s0Vec piVec Z k hk = fun j : Fin k ↦ trajs (Fin.castLE hk j) := by
      intro k; induction k with
      | zero => intro _; exact funext fun j ↦ Fin.elim0 j
      | succ k ih =>
        intro hk; have hk0 : k ≤ K := Nat.le_of_succ_le hk
        set prev := runPrefixEpisodes s0Vec piVec Z k hk0
        let k0 : Fin K := ⟨k, hk⟩
        let z₀ : Fin H → S → A → S := fun h s a ↦ Z h s a ⟨episodeVisitCount prev h s a,
          Nat.lt_of_le_of_lt (episodeVisitCount_le prev h s a) hk⟩
        let τ := runOneEpisode (s0Vec k0) (piVec k0) z₀
        have hstate : ∀ i : Fin (H + 1), τ.1 i = (trajs k0).1 i :=
          Fin.induction (by dsimp only [τ]; rw [runOneEpisode_zero, hs0]) fun h ih_s ↦ by
            have ha : τ.2 h = (trajs k0).2 h := by
              dsimp only [τ]; rw [runOneEpisode_act, ih_s, hpi k0 h]
            have hcnt : episodeVisitCount prev h ((trajs k0).1 h.castSucc) ((trajs k0).2 h) =
                visitRank trajs h k0 := by
              dsimp only [prev]; rw [ih hk0, episodeVisitCount_apply, visitRank_apply]
              exact Finset.card_bij (fun j _ ↦ Fin.castLE hk0 j)
                (fun j hj ↦ Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, j.isLt, (Finset.mem_filter.mp hj).2⟩)
                (fun _ _ _ _ h ↦ Fin.castLE_injective hk0 h) fun k' hk' ↦
                ⟨⟨k'.val, (Finset.mem_filter.mp hk').2.1⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk').2.2⟩,
                  Fin.ext rfl⟩
            dsimp only [τ]; rw [runOneEpisode_succ, ih_s, ha]; dsimp only [z₀]
            rw [← hZ (h, k0)]; exact congrArg _ (Fin.ext hcnt)
        have hk0_eq : τ = trajs k0 := Prod.ext (funext hstate)
          (funext fun h ↦ by dsimp only [τ]; rw [runOneEpisode_act, hstate, hpi k0 h])
        rw [runPrefixEpisodes_succ]; refine funext <| Fin.lastCases ?_ fun _ ↦ ?_
        · simp only [Fin.snoc_last]; change τ = _
          rw [hk0_eq]; exact congrArg trajs (Fin.ext rfl)
        · simp [Fin.snoc_castSucc, ih hk0]
    rw [runEpisodes_def, hpref K le_rfl]; exact funext fun _ ↦ congrArg trajs (Fin.ext rfl)

private lemma pmfPi_sum_filter_eq {ι κ α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [Fintype α] [DecidableEq α]
    (q : ι → PMF α) (f : κ → ι) (hf : Function.Injective f) (tgt : κ → α) :
    (∑ W : ι → α, if ∀ p : κ, W (f p) = tgt p then ∏ x : ι, q x (W x) else 0) =
      ∏ p : κ, q (f p) (tgt p) := by
  classical
  let g : ι → α → ℝ≥0∞ := fun x w ↦
    if h : ∃ p : κ, f p = x then (if w = tgt h.choose then q x w else 0) else q x w
  have hind (W : ι → α) :
      (if ∀ p : κ, W (f p) = tgt p then ∏ x : ι, q x (W x) else 0) = ∏ x : ι, g x (W x) := by
    split_ifs with hW
    · refine Finset.prod_congr rfl fun x _ ↦ ?_; dsimp only [g]
      split_ifs with hx hwt; · rfl
      · exact absurd ((congrArg W hx.choose_spec).symm.trans (hW hx.choose)) hwt
      · rfl
    · push Not at hW; obtain ⟨p₀, hp₀⟩ := hW; symm
      refine Finset.prod_eq_zero (Finset.mem_univ (f p₀)) ?_
      have hx : ∃ p : κ, f p = f p₀ := ⟨p₀, rfl⟩
      dsimp only [g]; simp only [hx, ↓reduceDIte, hf hx.choose_spec, hp₀, ↓reduceIte]
  simp_rw [hind]; rw [← Fintype.prod_sum]
  have hfac (x : ι) :
      (∑ w : α, g x w) = if h : ∃ p : κ, f p = x then q x (tgt h.choose) else 1 := by
    dsimp only [g]; split_ifs with hx
    · rw [Finset.sum_eq_single (tgt hx.choose)]
      exacts [by simp, fun _ _ hw ↦ by simp [hw], by simp]
    · exact (tsum_fintype _).symm.trans (q x).tsum_coe
  simp_rw [hfac]; let T : Finset ι := Finset.univ.map ⟨f, hf⟩
  have hprod_sub : (∏ x : ι, if h : ∃ p : κ, f p = x then q x (tgt h.choose) else 1) =
      ∏ x ∈ T, if h : ∃ p : κ, f p = x then q x (tgt h.choose) else 1 := by
    symm; refine Finset.prod_subset (Finset.subset_univ T) fun x _ hxT ↦ ?_
    simp [show ¬ ∃ p : κ, f p = x from fun ⟨p, hp⟩ ↦ hxT (Finset.mem_map.mpr ⟨p, by simp, hp⟩)]
  rw [hprod_sub, Finset.prod_map]; refine Finset.prod_congr rfl fun p _ ↦ ?_
  dsimp only [Function.Embedding.coeFn_mk]
  split_ifs with hx; exacts [by rw [hf hx.choose_spec], absurd ⟨p, rfl⟩ hx]

private lemma episodePrefixPMF_detToMarkovPolicy_apply {H : ℕ} {S A : Type*}
    [Finite S] [Finite A] [DecidableEq A]
    (P : Fin H → S → A → PMF S) (ρ : PMF S) (π : Fin H → S → A) :
    ∀ (m : ℕ) (hm : m ≤ H) (τ : (Fin (m + 1) → S) × (Fin m → A)),
      episodePrefixPMF P ρ (detToMarkovPolicy π) m hm τ =
        ρ (τ.1 0) *
          (if ∀ h : Fin m,
              π ⟨h.val, Nat.lt_of_lt_of_le h.isLt hm⟩ (τ.1 h.castSucc) = τ.2 h
            then 1 else 0) *
          ∏ h : Fin m,
            P ⟨h.val, Nat.lt_of_lt_of_le h.isLt hm⟩ (τ.1 h.castSucc) (τ.2 h) (τ.1 h.succ)
  | 0, _, τ => by
    classical
    let := Fintype.ofFinite S
    rw [episodePrefixPMF_zero, PMF.map_apply, tsum_fintype, Finset.sum_eq_single (τ.1 0)]
    · have hτ : τ = (fun _ ↦ τ.1 0, Fin.elim0) :=
        Prod.ext (funext fun i ↦ by rw [Fin.eq_zero i]) (funext fun i ↦ Fin.elim0 i)
      rw [Fintype.prod_empty, mul_one]; trans ρ (τ.1 0)
      · split_ifs with h
        · rfl
        · exact absurd hτ h
      · symm; split_ifs with h
        · exact mul_one _
        · exact absurd (fun i ↦ Fin.elim0 i) h
    · exact fun _ _ hs₀ ↦ by
        split_ifs with heq
        · exact absurd (congrFun (congrArg Prod.fst heq) 0).symm hs₀
        · rfl
    · simp
  | m + 1, hm, τ => by
    classical
    let := Fintype.ofFinite S
    let := Fintype.ofFinite A
    have hm0 : m ≤ H := Nat.le_of_succ_le hm
    rw [episodePrefixPMF_succ]; simp_rw [detToMarkovPolicy_apply, PMF.pure_bind]
    rw [PMF.bind_apply, tsum_fintype]
    let τ₀ : (Fin (m + 1) → S) × (Fin m → A) := (Fin.init τ.1, Fin.init τ.2)
    rw [Finset.sum_eq_single τ₀]
    · have hinner : ((P ⟨m, hm⟩ (τ₀.1 (Fin.last m)) (π ⟨m, hm⟩ (τ₀.1 (Fin.last m)))).map
            fun sNext ↦ (Fin.snoc τ₀.1 sNext, Fin.snoc τ₀.2 (π ⟨m, hm⟩ (τ₀.1 (Fin.last m))))) τ =
          if π ⟨m, hm⟩ (τ.1 (Fin.last m).castSucc) = τ.2 (Fin.last m) then
            P ⟨m, hm⟩ (τ.1 (Fin.last m).castSucc) (τ.2 (Fin.last m)) (τ.1 (Fin.last (m + 1)))
          else 0 := by
        rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (τ.1 (Fin.last (m + 1)))]
        · have ha_iff : Fin.snoc (α := fun _ ↦ A) τ₀.2 (π ⟨m, hm⟩ (τ₀.1 (Fin.last m))) = τ.2 ↔
              π ⟨m, hm⟩ (τ.1 (Fin.last m).castSucc) = τ.2 (Fin.last m) :=
            ⟨fun h ↦ by simpa [τ₀, Fin.init_def, Fin.snoc_last] using congrFun h (Fin.last m),
             fun h ↦ funext <| Fin.lastCases (by simpa [τ₀, Fin.init_def, Fin.snoc_last] using h)
               (fun _ ↦ by simp [τ₀, Fin.init_def, Fin.snoc_castSucc])⟩
          split_ifs with h1 h2 h3
          · simpa [τ₀, Fin.init_def] using
              congrArg (P ⟨m, hm⟩ (τ.1 (Fin.last m).castSucc) · (τ.1 (Fin.last (m + 1)))) h2
          · exact absurd (ha_iff.mp (congrArg Prod.snd h1).symm) h2
          · have heq : τ = (Fin.snoc τ₀.1 (τ.1 (Fin.last (m + 1))),
                Fin.snoc τ₀.2 (π ⟨m, hm⟩ (τ₀.1 (Fin.last m)))) :=
              Prod.ext (Fin.snoc_init_self τ.1).symm (ha_iff.mpr h3).symm
            exact absurd heq h1
          · rfl
        · exact fun _ _ hsNext ↦ by
            split_ifs with heq
            · exact absurd (by simpa [Fin.snoc_last] using
                (congrFun (congrArg Prod.fst heq) (Fin.last (m + 1))).symm) hsNext
            · rfl
        · simp
      rw [hinner, episodePrefixPMF_detToMarkovPolicy_apply P ρ π m hm0 τ₀]
      have h0_eq : τ₀.1 0 = τ.1 0 := by simp [τ₀, Fin.init_def, Fin.castSucc_zero]
      have hprod_eq : (∏ h : Fin m, P ⟨h.val, Nat.lt_of_lt_of_le h.isLt hm0⟩
            (τ₀.1 h.castSucc) (τ₀.2 h) (τ₀.1 h.succ)) * P ⟨m, hm⟩
            (τ.1 (Fin.last m).castSucc) (τ.2 (Fin.last m)) (τ.1 (Fin.last (m + 1))) =
          ∏ h : Fin (m + 1), P ⟨h.val, Nat.lt_of_lt_of_le h.isLt hm⟩
            (τ.1 h.castSucc) (τ.2 h) (τ.1 h.succ) := by rw [Fin.prod_univ_castSucc]; congr 1
      have hall_iff : (∀ h : Fin m, π ⟨h.val, Nat.lt_of_lt_of_le h.isLt hm0⟩
            (τ₀.1 h.castSucc) = τ₀.2 h) ∧
          π ⟨m, hm⟩ (τ.1 (Fin.last m).castSucc) = τ.2 (Fin.last m) ↔ ∀ h : Fin (m + 1),
          π ⟨h.val, Nat.lt_of_lt_of_le h.isLt hm⟩ (τ.1 h.castSucc) = τ.2 h :=
        ⟨fun ⟨h0, hm'⟩ ↦ Fin.lastCases (by simpa using hm') (fun h₀ ↦ by
            simpa [τ₀, Fin.init_def] using h0 h₀), fun h ↦ ⟨fun h₀ ↦ by
            simpa [τ₀, Fin.init_def] using h h₀.castSucc, by simpa using h (Fin.last m)⟩⟩
      by_cases hall : ∀ h : Fin (m + 1),
          π ⟨h.val, Nat.lt_of_lt_of_le h.isLt hm⟩ (τ.1 h.castSucc) = τ.2 h
      · obtain ⟨h0, hm'⟩ := hall_iff.mpr hall
        rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h0 hn), ite_eq_left_iff.mpr
          (fun hn ↦ absurd hm' hn), ite_eq_left_iff.mpr (fun hn ↦ absurd hall hn),
          h0_eq, mul_one, mul_assoc, hprod_eq]
      · rw [ite_eq_right_iff.mpr (fun hn ↦ absurd hn hall), mul_zero, zero_mul]
        rcases not_and_or.mp (mt hall_iff.mp hall) with h0 | hm'
        · rw [ite_eq_right_iff.mpr (fun hn ↦ absurd hn h0)]; simp
        · rw [ite_eq_right_iff.mpr (fun hn ↦ absurd hn hm'), mul_zero]
    · intro τ' _ hτ'; refine mul_eq_zero_of_right _ ?_
      rw [PMF.map_apply, tsum_fintype]
      refine Finset.sum_eq_zero fun _ _ ↦ by
        split_ifs with h
        · exact absurd (Prod.ext
            (funext fun i ↦ by simpa [τ₀, Fin.init_def, Fin.snoc_castSucc] using
              (congrFun (congrArg Prod.fst h) i.castSucc).symm)
            (funext fun i ↦ by simpa [τ₀, Fin.init_def, Fin.snoc_castSucc] using
              (congrFun (congrArg Prod.snd h) i.castSucc).symm)) hτ'
        · rfl
    · simp

/-- **Exact joint slot-machine coupling equivalence**: pushing `stageOneTwoJointPMF P ρ μ`
forward through `runEpisodes` produces `K` i.i.d. episodes distributed as
`pmfPi fun _ : Fin K ↦ mixEpisodePMF P ρ μ`. -/
theorem stageOneTwoJointPMF_map_runEpisodes {H K : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A]
    (P : Fin H → S → A → PMF S) (ρ : PMF S) (μ : PMF (Fin H → S → A)) :
    (stageOneTwoJointPMF (K := K) P ρ μ).map (fun ω ↦ runEpisodes ω.1 ω.2.1 ω.2.2) =
      pmfPi fun _ : Fin K ↦ mixEpisodePMF P ρ μ := by
  classical
  ext1 trajs
  let pR : ℝ≥0∞ := ∏ k : Fin K, ρ ((trajs k).1 0)
  let pM : ℝ≥0∞ := ∑ piVec : Fin K → Fin H → S → A,
    if ∀ k h, piVec k h ((trajs k).1 h.castSucc) = (trajs k).2 h then ∏ k : Fin K, μ (piVec k)
    else 0
  let pP : ℝ≥0∞ := ∏ k : Fin K, ∏ h : Fin H,
    P h ((trajs k).1 h.castSucc) ((trajs k).2 h) ((trajs k).1 h.succ)
  have hRHS : (pmfPi fun _ : Fin K ↦ mixEpisodePMF P ρ μ) trajs = pR * pM * pP := by
    rw [pmfPi_apply]
    have hfac (k : Fin K) : mixEpisodePMF P ρ μ (trajs k) = ρ ((trajs k).1 0) *
        (∑ π, if ∀ h : Fin H, π h ((trajs k).1 h.castSucc) = (trajs k).2 h then μ π else 0) *
        ∏ h : Fin H, P h ((trajs k).1 h.castSucc) ((trajs k).2 h) ((trajs k).1 h.succ) := by
      rw [mixEpisodePMF_def, PMF.bind_apply, tsum_fintype]
      have hterm (π : Fin H → S → A) : μ π * episodePMF P ρ (detToMarkovPolicy π) (trajs k) =
          ρ ((trajs k).1 0) *
            (if ∀ h : Fin H, π h ((trajs k).1 h.castSucc) = (trajs k).2 h then μ π else 0) *
            ∏ h : Fin H, P h ((trajs k).1 h.castSucc) ((trajs k).2 h) ((trajs k).1 h.succ) := by
        rw [episodePMF_def, episodePrefixPMF_detToMarkovPolicy_apply]
        by_cases hπ : ∀ h : Fin H, π h ((trajs k).1 h.castSucc) = (trajs k).2 h <;>
          simp [hπ, mul_assoc, mul_left_comm, mul_comm]
      simp_rw [hterm, ← Finset.sum_mul, ← Finset.mul_sum]
    simp_rw [hfac, Finset.prod_mul_distrib]; congr 2; rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun piVec _ ↦ ?_; split_ifs with hpi
    · exact Finset.prod_congr rfl fun k _ ↦ ite_eq_left_iff.mpr fun hk ↦ absurd (hpi k) hk
    · push Not at hpi; obtain ⟨k₀, h₀, hk₀⟩ := hpi; exact Finset.prod_eq_zero
        (Finset.mem_univ k₀) (ite_eq_right_iff.mpr fun hk ↦ False.elim (hk₀ (hk h₀)))
  have hLHS : ((stageOneTwoJointPMF (K := K) P ρ μ).map
      (fun ω ↦ runEpisodes ω.1 ω.2.1 ω.2.2)) trajs = pR * pM * pP := by
    rw [stageOneTwoJointPMF_def]
    set μZ' := pmfPi fun h ↦ pmfPi fun s ↦ pmfPi fun a ↦ pmfPi fun _ : Fin K ↦ P h s a
    simp_rw [PMF.map_bind]
    rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single (fun k ↦ (trajs k).1 0)]
    · rw [PMF.bind_apply, tsum_fintype]; simp only [pmfPi_apply]
      rw [show (∑ piVec : Fin K → Fin H → S → A, (∏ k : Fin K, μ (piVec k)) *
            ((μZ'.map fun Z ↦ ((fun k ↦ (trajs k).1 0), piVec, Z)).map
              (fun ω ↦ runEpisodes ω.1 ω.2.1 ω.2.2) trajs)) = pM * pP from ?_, ← mul_assoc]
      dsimp only [pM]; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun piVec _ ↦ ?_
      rw [PMF.map_comp, Function.comp_def]; dsimp only
      have hZ_sum (hpi : ∀ k h, piVec k h ((trajs k).1 h.castSucc) = (trajs k).2 h) :
          (μZ'.map fun Z ↦ runEpisodes (fun k ↦ (trajs k).1 0) piVec Z) trajs = pP := by
        rw [PMF.map_apply, tsum_fintype]
        trans (∑ Z : Fin H → S → A → Fin K → S,
          if ∀ p : Fin H × Fin K,
              tapeFlatEquiv H K S A Z (slotOf trajs p) = (trajs p.2).1 p.1.succ
          then ∏ x : Fin H × S × A × Fin K,
              P x.1 x.2.1 x.2.2.1 (tapeFlatEquiv H K S A Z x) else 0)
        · refine Finset.sum_congr rfl fun Z _ ↦ ?_
          have hprodZ : μZ' Z = ∏ x : Fin H × S × A × Fin K,
              P x.1 x.2.1 x.2.2.1 (tapeFlatEquiv H K S A Z x) := by
            symm; simp only [μZ', pmfPi_apply, Fintype.prod_prod_type]; rfl
          have heq_iff : (trajs = runEpisodes (fun k ↦ (trajs k).1 0) piVec Z) ↔
              (∀ p : Fin H × Fin K,
                tapeFlatEquiv H K S A Z (slotOf trajs p) = (trajs p.2).1 p.1.succ) := by
            rw [runEpisodes_eq_iff]; exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨rfl, hpi, h⟩⟩
          by_cases hflat : ∀ p : Fin H × Fin K,
              tapeFlatEquiv H K S A Z (slotOf trajs p) = (trajs p.2).1 p.1.succ
          · trans μZ' Z
            · split_ifs with h
              · rfl
              · exact absurd (heq_iff.mpr hflat) h
            · symm; split_ifs; exact hprodZ.symm
          · trans (0 : ℝ≥0∞)
            · split_ifs with h
              · exact absurd (heq_iff.mp h) hflat
              · rfl
            · symm; split_ifs; rfl
        · rw [Equiv.sum_comp (tapeFlatEquiv H K S A) (fun W ↦
            if ∀ p : Fin H × Fin K, W (slotOf trajs p) = (trajs p.2).1 p.1.succ then
              ∏ x : Fin H × S × A × Fin K, P x.1 x.2.1 x.2.2.1 (W x) else 0),
            pmfPi_sum_filter_eq (fun x : Fin H × S × A × Fin K ↦ P x.1 x.2.1 x.2.2.1)
              (slotOf trajs) (slotOf_injective trajs) (fun p ↦ (trajs p.2).1 p.1.succ)]
          dsimp only [pP, slotOf]; rw [Fintype.prod_prod_type, Finset.prod_comm]
      split_ifs with hpi
      · rw [hZ_sum hpi]
      · rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_zero, mul_zero, zero_mul]; intro Z _
        split_ifs with heq
        · exact absurd ((runEpisodes_eq_iff trajs _ piVec Z).mp heq).2.1 hpi
        · rfl
    · intro s0Vec _ hs0_eq; refine mul_eq_zero_of_right _ ?_
      rw [PMF.bind_apply, tsum_fintype]
      refine Finset.sum_eq_zero fun piVec _ ↦ mul_eq_zero_of_right _ ?_
      rw [PMF.map_comp, Function.comp_def]; dsimp only; rw [PMF.map_apply, tsum_fintype]
      refine Finset.sum_eq_zero fun Z _ ↦ ?_
      split_ifs with heq
      · exact absurd ((runEpisodes_eq_iff trajs s0Vec piVec Z).mp heq).1 hs0_eq
      · rfl
    · simp
  exact hLHS.trans hRHS.symm

end JointSlotMachineCoupling

/-! ### 5. Rollout concentration transfer predicates and theorems -/

section RolloutConcentrationTransfer

/-- Good single-reward offline VI-LCB concentration event on an empirical transition kernel `Phat`
matching the conclusion of `measureReal_singleReward_pessimism_and_variance_le`. -/
def SingleRewardOfflineGood {H : ℕ} {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (Phat : Fin H → S → A → S → ℝ) (Nhat : Fin H → S → A → ℕ)
    (r : Fin H → S → A → ℝ) (P : Fin H → S → A → PMF S) (cb L : ℝ) : Prop :=
  let αVar : ℝ := cb * L; let αLin : ℝ := cb * (H : ℝ) * L
  let Vhat := offlineValue Phat Nhat r αVar αLin
  let πhat := offlinePolicy Phat Nhat r αVar αLin
  (∀ (h : Fin H) (s : S) (a : A), offlineQValue Phat Nhat r αVar αLin h s a ≤
      r h s a + weightMean (fun s' ↦ (P h s a s').toReal) (Vhat h.succ) ∧
    Vhat h.castSucc s ≤ r h s (πhat h s) +
      weightMean (fun s' ↦ (P h s (πhat h s) s').toReal) (Vhat h.succ) ∧
    r h s a + weightMean (fun s' ↦ (P h s a s').toReal) (Vhat h.succ) -
      offlineQValue Phat Nhat r αVar αLin h s a ≤
      2 * offlinePenalty Phat Nhat r αVar αLin h s a) ∧
  (∀ (h : Fin H) (s : S) (a : A), 1 ≤ Nhat h s a → weightVariance (Phat h s a) (Vhat h.succ) ≤
    2 * weightVariance (fun s' ↦ (P h s a s').toReal) (Vhat h.succ) +
      5 * (H : ℝ) ^ 2 * L / (Nhat h s a : ℝ))

/-- Definitional unfolding of `Papers.arxiv_2304_07278.SingleRewardOfflineGood`. -/
theorem SingleRewardOfflineGood_def {H : ℕ} {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (Phat : Fin H → S → A → S → ℝ) (Nhat : Fin H → S → A → ℕ)
    (r : Fin H → S → A → ℝ) (P : Fin H → S → A → PMF S) (cb L : ℝ) :
    SingleRewardOfflineGood Phat Nhat r P cb L =
      (let αVar : ℝ := cb * L; let αLin : ℝ := cb * (H : ℝ) * L
      let Vhat := offlineValue Phat Nhat r αVar αLin
      let πhat := offlinePolicy Phat Nhat r αVar αLin
      (∀ (h : Fin H) (s : S) (a : A), offlineQValue Phat Nhat r αVar αLin h s a ≤
          r h s a + weightMean (fun s' ↦ (P h s a s').toReal) (Vhat h.succ) ∧
        Vhat h.castSucc s ≤ r h s (πhat h s) +
          weightMean (fun s' ↦ (P h s (πhat h s) s').toReal) (Vhat h.succ) ∧
        r h s a + weightMean (fun s' ↦ (P h s a s').toReal) (Vhat h.succ) -
          offlineQValue Phat Nhat r αVar αLin h s a ≤
          2 * offlinePenalty Phat Nhat r αVar αLin h s a) ∧
      (∀ (h : Fin H) (s : S) (a : A), 1 ≤ Nhat h s a →
        weightVariance (Phat h s a) (Vhat h.succ) ≤
          2 * weightVariance (fun s' ↦ (P h s a s').toReal) (Vhat h.succ) +
            5 * (H : ℝ) ^ 2 * L / (Nhat h s a : ℝ))) := by rfl

/-- Characterization of `Papers.arxiv_2304_07278.SingleRewardOfflineGood`. -/
theorem SingleRewardOfflineGood_iff {H : ℕ} {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (Phat : Fin H → S → A → S → ℝ) (Nhat : Fin H → S → A → ℕ)
    (r : Fin H → S → A → ℝ) (P : Fin H → S → A → PMF S) (cb L : ℝ) :
    SingleRewardOfflineGood Phat Nhat r P cb L ↔
      (let αVar : ℝ := cb * L; let αLin : ℝ := cb * (H : ℝ) * L
      let Vhat := offlineValue Phat Nhat r αVar αLin
      let πhat := offlinePolicy Phat Nhat r αVar αLin
      (∀ (h : Fin H) (s : S) (a : A), offlineQValue Phat Nhat r αVar αLin h s a ≤
          r h s a + weightMean (fun s' ↦ (P h s a s').toReal) (Vhat h.succ) ∧
        Vhat h.castSucc s ≤ r h s (πhat h s) +
          weightMean (fun s' ↦ (P h s (πhat h s) s').toReal) (Vhat h.succ) ∧
        r h s a + weightMean (fun s' ↦ (P h s a s').toReal) (Vhat h.succ) -
          offlineQValue Phat Nhat r αVar αLin h s a ≤
          2 * offlinePenalty Phat Nhat r αVar αLin h s a) ∧
      (∀ (h : Fin H) (s : S) (a : A), 1 ≤ Nhat h s a →
        weightVariance (Phat h s a) (Vhat h.succ) ≤
          2 * weightVariance (fun s' ↦ (P h s a s').toReal) (Vhat h.succ) +
            5 * (H : ℝ) ^ 2 * L / (Nhat h s a : ℝ))) := by rfl

/-- Good simultaneous all-reward offline VI-LCB concentration event on an empirical transition
kernel `Phat` matching the conclusion of `measureReal_rewardFree_all_rewards_pessimism_le`. -/
def RewardFreeOfflineGood {H : ℕ} {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (Phat : Fin H → S → A → S → ℝ) (Nhat : Fin H → S → A → ℕ)
    (P : Fin H → S → A → PMF S) (cb L : ℝ) : Prop :=
  ∀ r : Fin H → S → A → ℝ, (∀ h s a, 0 ≤ r h s a ∧ r h s a ≤ 1) →
    let αVar : ℝ := cb * (Fintype.card S : ℝ) * L
    let αLin : ℝ := cb * (Fintype.card S : ℝ) * (H : ℝ) * L
    let Vhat := offlineValue Phat Nhat r αVar αLin
    let πhat := offlinePolicy Phat Nhat r αVar αLin
    (∀ (h : Fin H) (s : S) (a : A), offlineQValue Phat Nhat r αVar αLin h s a ≤
        r h s a + weightMean (fun s' ↦ (P h s a s').toReal) (Vhat h.succ) ∧
      Vhat h.castSucc s ≤ r h s (πhat h s) +
        weightMean (fun s' ↦ (P h s (πhat h s) s').toReal) (Vhat h.succ) ∧
      r h s a + weightMean (fun s' ↦ (P h s a s').toReal) (Vhat h.succ) -
        offlineQValue Phat Nhat r αVar αLin h s a ≤
        2 * offlinePenalty Phat Nhat r αVar αLin h s a) ∧
    (∀ (h : Fin H) (s : S) (a : A), 1 ≤ Nhat h s a → weightVariance (Phat h s a) (Vhat h.succ) ≤
      8 * weightVariance (fun s' ↦ (P h s a s').toReal) (Vhat h.succ) +
        10 * (H : ℝ) ^ 2 * (Fintype.card S : ℝ) / (Nhat h s a : ℝ) * L)

/-- Definitional unfolding of `Papers.arxiv_2304_07278.RewardFreeOfflineGood`. -/
theorem RewardFreeOfflineGood_def {H : ℕ} {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (Phat : Fin H → S → A → S → ℝ) (Nhat : Fin H → S → A → ℕ)
    (P : Fin H → S → A → PMF S) (cb L : ℝ) :
    RewardFreeOfflineGood Phat Nhat P cb L =
      (∀ r : Fin H → S → A → ℝ, (∀ h s a, 0 ≤ r h s a ∧ r h s a ≤ 1) →
        let αVar : ℝ := cb * (Fintype.card S : ℝ) * L
        let αLin : ℝ := cb * (Fintype.card S : ℝ) * (H : ℝ) * L
        let Vhat := offlineValue Phat Nhat r αVar αLin
        let πhat := offlinePolicy Phat Nhat r αVar αLin
        (∀ (h : Fin H) (s : S) (a : A), offlineQValue Phat Nhat r αVar αLin h s a ≤
            r h s a + weightMean (fun s' ↦ (P h s a s').toReal) (Vhat h.succ) ∧
          Vhat h.castSucc s ≤ r h s (πhat h s) +
            weightMean (fun s' ↦ (P h s (πhat h s) s').toReal) (Vhat h.succ) ∧
          r h s a + weightMean (fun s' ↦ (P h s a s').toReal) (Vhat h.succ) -
            offlineQValue Phat Nhat r αVar αLin h s a ≤
            2 * offlinePenalty Phat Nhat r αVar αLin h s a) ∧
        (∀ (h : Fin H) (s : S) (a : A), 1 ≤ Nhat h s a →
          weightVariance (Phat h s a) (Vhat h.succ) ≤ 8 * weightVariance
            (fun s' ↦ (P h s a s').toReal) (Vhat h.succ) +
            10 * (H : ℝ) ^ 2 * (Fintype.card S : ℝ) / (Nhat h s a : ℝ) * L)) := by rfl

/-- Characterization of `Papers.arxiv_2304_07278.RewardFreeOfflineGood`. -/
theorem RewardFreeOfflineGood_iff {H : ℕ} {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (Phat : Fin H → S → A → S → ℝ) (Nhat : Fin H → S → A → ℕ)
    (P : Fin H → S → A → PMF S) (cb L : ℝ) :
    RewardFreeOfflineGood Phat Nhat P cb L ↔
      (∀ r : Fin H → S → A → ℝ, (∀ h s a, 0 ≤ r h s a ∧ r h s a ≤ 1) →
        let αVar : ℝ := cb * (Fintype.card S : ℝ) * L
        let αLin : ℝ := cb * (Fintype.card S : ℝ) * (H : ℝ) * L
        let Vhat := offlineValue Phat Nhat r αVar αLin
        let πhat := offlinePolicy Phat Nhat r αVar αLin
        (∀ (h : Fin H) (s : S) (a : A), offlineQValue Phat Nhat r αVar αLin h s a ≤
            r h s a + weightMean (fun s' ↦ (P h s a s').toReal) (Vhat h.succ) ∧
          Vhat h.castSucc s ≤ r h s (πhat h s) +
            weightMean (fun s' ↦ (P h s (πhat h s) s').toReal) (Vhat h.succ) ∧
          r h s a + weightMean (fun s' ↦ (P h s a s').toReal) (Vhat h.succ) -
            offlineQValue Phat Nhat r αVar αLin h s a ≤
            2 * offlinePenalty Phat Nhat r αVar αLin h s a) ∧
        (∀ (h : Fin H) (s : S) (a : A), 1 ≤ Nhat h s a →
          weightVariance (Phat h s a) (Vhat h.succ) ≤ 8 * weightVariance
            (fun s' ↦ (P h s a s').toReal) (Vhat h.succ) +
            10 * (H : ℝ) ^ 2 * (Fintype.card S : ℝ) / (Nhat h s a : ℝ) * L)) := by rfl

/-- **General slot-machine rollout transfer bound**: for any `GoodKernel`, policy mixture `μ`,
and count schedule `m ≤ K`, the rollout probability that some `(h, s, a)` gets `< m h s a`
visits or `GoodKernel (stageTwoSubsampledKernel m trajs)` fails is at most `δ₁ + δ₂`. -/
theorem measureReal_stageTwoSubsampled_bad_le {H K : ℕ} {S A : Type*}
    [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (P : Fin H → S → A → PMF S) (ρ : PMF S) (μ : PMF (Fin H → S → A))
    {m : Fin H → S → A → ℕ} (hm : ∀ h s a, m h s a ≤ K)
    (GoodKernel : (Fin H → S → A → S → ℝ) → Prop) {δ₁ δ₂ : ℝ}
    (hvisit_le : ((pmfPi fun _ : Fin K ↦ mixEpisodePMF P ρ μ).toMeasure).real
      {trajs | ¬ (∀ h s a, m h s a ≤ stageOneTwoVisitCount trajs h s a)} ≤ δ₁)
    (htape_le : (transitionTapeMeasure (K := K) P).real
      {Z | ¬ GoodKernel (tapeEmpiricalKernel m hm Z)} ≤ δ₂) :
    ((pmfPi fun _ : Fin K ↦ mixEpisodePMF P ρ μ).toMeasure).real
      {trajs | ¬ ((∀ h s a, m h s a ≤ stageOneTwoVisitCount trajs h s a) ∧
        GoodKernel (stageTwoSubsampledKernel m trajs))} ≤ δ₁ + δ₂ := by
  let ν := stageOneTwoJointPMF (K := K) P ρ μ
  let μK := pmfPi fun _ : Fin K ↦ mixEpisodePMF P ρ μ
  let f (ω : (Fin K → S) × (Fin K → Fin H → S → A) × (Fin H → S → A → Fin K → S)) :=
    runEpisodes ω.1 ω.2.1 ω.2.2
  let f_tape (ω : (Fin K → S) × (Fin K → Fin H → S → A) × (Fin H → S → A → Fin K → S)) := ω.2.2
  have hf : Measurable f := fun _ _ ↦ (Set.toFinite _).measurableSet
  have hf_tape : Measurable f_tape := measurable_snd.comp measurable_snd
  have hrun : (ν.toMeasure).map f = μK.toMeasure := by
    rw [PMF.toMeasure_map f ν hf, stageOneTwoJointPMF_map_runEpisodes]
  have htape : (ν.toMeasure).map f_tape = transitionTapeMeasure (K := K) P :=
    stageOneTwoJointPMF_map_tape_toMeasure (K := K) P ρ μ
  let E₁ : Set (Fin K → (Fin (H + 1) → S) × (Fin H → A)) :=
    {trajs | ¬ (∀ h s a, m h s a ≤ stageOneTwoVisitCount trajs h s a)}
  let E₂ : Set (Fin H → S → A → Fin K → S) := {Z | ¬ GoodKernel (tapeEmpiricalKernel m hm Z)}
  let E : Set (Fin K → (Fin (H + 1) → S) × (Fin H → A)) :=
    {trajs | ¬ ((∀ h s a, m h s a ≤ stageOneTwoVisitCount trajs h s a) ∧
      GoodKernel (stageTwoSubsampledKernel m trajs))}
  have hsub : f ⁻¹' E ⊆ (f ⁻¹' E₁) ∪ (f_tape ⁻¹' E₂) := fun ω hω ↦ by
    by_contra hnot
    simp only [Set.mem_union, Set.mem_preimage, not_or, not_not, E₁, E₂,
      Set.mem_ofPred_eq] at hnot
    exact hω ⟨hnot.1, stageTwoSubsampledKernel_runEpisodes_eq hm ω.1 ω.2.1 ω.2.2 hnot.1 ▸ hnot.2⟩
  calc (μK.toMeasure).real E = (ν.toMeasure).real (f ⁻¹' E) := by
          rw [← hrun, measureReal_def, Measure.map_apply hf (Set.toFinite _).measurableSet,
            ← measureReal_def]
    _ ≤ (ν.toMeasure).real (f ⁻¹' E₁) + (ν.toMeasure).real (f_tape ⁻¹' E₂) :=
        (measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_union_le _ _)
    _ = (μK.toMeasure).real E₁ + (transitionTapeMeasure (K := K) P).real E₂ := by
        simp only [← hrun, ← htape, measureReal_def,
          Measure.map_apply hf (Set.toFinite _).measurableSet,
          Measure.map_apply hf_tape (Set.toFinite _).measurableSet]
    _ ≤ δ₁ + δ₂ := add_le_add hvisit_le htape_le

/-- **Single-reward rollout concentration transfer (arbitrary `μ`)**: combines visit failure
`≤ δ₁` with `measureReal_singleReward_pessimism_and_variance_le` for total failure `≤ δ₁ + δ`. -/
theorem measureReal_stageTwoSubsampled_singleReward_le {H K : ℕ} {S A : Type*}
    [Fintype S] [Fintype A] [Nonempty A] [DecidableEq S] [DecidableEq A]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (hH : 1 ≤ H) (hK : 1 ≤ K) {δ₁ δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {m : Fin H → S → A → ℕ} (hm : ∀ h s a, m h s a ≤ K)
    (hAct : (Finset.univ.filter (fun x : Fin H × S × A ↦ 1 ≤ m x.1 x.2.1 x.2.2)).card ≤
      K * H / 4)
    (hKH12 : 2 ≤ Fintype.card S → ∀ h s a, 1 ≤ m h s a → 12 ≤ K * H)
    {cb : ℝ} (hcb : 10 ≤ cb) {r : Fin H → S → A → ℝ} (hr : ∀ h s a, 0 ≤ r h s a ∧ r h s a ≤ 1)
    (P : Fin H → S → A → PMF S) (ρ : PMF S) (μ : PMF (Fin H → S → A))
    (hvisit_le : ((pmfPi fun _ : Fin K ↦ mixEpisodePMF P ρ μ).toMeasure).real
      {trajs | ¬ (∀ h s a, m h s a ≤ stageOneTwoVisitCount trajs h s a)} ≤ δ₁) :
    let L : ℝ := Real.log ((K * H : ℝ) / δ)
    ((pmfPi fun _ : Fin K ↦ mixEpisodePMF P ρ μ).toMeasure).real
      {trajs | ¬ ((∀ h s a, m h s a ≤ stageOneTwoVisitCount trajs h s a) ∧
        SingleRewardOfflineGood (stageTwoSubsampledKernel m trajs) m r P cb L)} ≤ δ₁ + δ :=
  measureReal_stageTwoSubsampled_bad_le P ρ μ hm
    (fun Phat ↦ SingleRewardOfflineGood Phat m r P cb (Real.log ((K * H : ℝ) / δ)))
    hvisit_le (measureReal_singleReward_pessimism_and_variance_le hH hK hδ0 hδ1 hm hAct hKH12 hcb
      hr P)

/-- **Single-reward Stage 1.2 rollout concentration transfer**: given `hOcc`, Stage 1.2 rollouts
achieve `stageOneTwoSampleBound` and `SingleRewardOfflineGood` outside probability `≤ 2 * δ`. -/
theorem measureReal_stageTwoSubsampled_singleReward_of_stageOneOne_le {H K N : ℕ} {S A : Type*}
    [Fintype S] [Fintype A] [Nonempty A] [DecidableEq S] [DecidableEq A]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (hH : 1 ≤ H) (hK : 1 ≤ K) (hN : 1 ≤ N) (hHSA : 2 ≤ H * Fintype.card S * Fintype.card A)
    {ξ δ : ℝ} (hξ : 0 ≤ ξ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {cb : ℝ} (hcb : 10 ≤ cb) {r : Fin H → S → A → ℝ} (hr : ∀ h s a, 0 ≤ r h s a ∧ r h s a ≤ 1)
    (P : Fin H → S → A → PMF S) (ρ : PMF S) {data1 : StageOneOneData H N S A}
    (hOcc : ∀ (h : Fin H) (π : Fin H → S → A) (s : S) (a : A),
      (1 / 2 : ℝ) * stageOneOneEmpOcc ξ data1 π h s a - ξ / (4 * (N : ℝ)) ≤
        detOcc P ρ π h s a) :
    let Nhat := stageOneTwoSampleBound K N ξ δ data1
    let L : ℝ := Real.log ((K * H : ℝ) / δ)
    ((pmfPi fun _ : Fin K ↦
        mixEpisodePMF P ρ (stageOneTwoBehaviorPolicy K ξ data1)).toMeasure).real
      {trajs | ¬ ((∀ h s a, Nhat h s a ≤ stageOneTwoVisitCount trajs h s a) ∧
        SingleRewardOfflineGood (stageTwoSubsampledKernel Nhat trajs) Nhat r P cb L)} ≤
      2 * δ := by
  obtain ⟨hm, hAct, hKH12, _⟩ := stageOneTwoSampleBound_schedule_spec hH hN hξ hδ0 hδ1 K data1
  exact (measureReal_stageTwoSubsampled_singleReward_le hH hK hδ0 hδ1 hm hAct hKH12 hcb hr P ρ
    (stageOneTwoBehaviorPolicy K ξ data1)
    (measureReal_stageOneTwoVisitCount_lt_le (K := K) hHSA hδ0 hδ1 P ρ hOcc)).trans_eq
    (two_mul δ).symm

/-- **Reward-free rollout concentration transfer (arbitrary `μ`)**: combines visit failure `≤ δ₁`
with `measureReal_rewardFree_all_rewards_pessimism_le` for total failure `≤ δ₁ + δ`. -/
theorem measureReal_stageTwoSubsampled_rewardFree_le {H K : ℕ} {S A : Type*}
    [Fintype S] [Fintype A] [Nonempty A] [DecidableEq S] [DecidableEq A]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (hH : 1 ≤ H) (hK : 1 ≤ K) {δ₁ δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {m : Fin H → S → A → ℕ} (hm : ∀ h s a, m h s a ≤ K)
    (hAct : (Finset.univ.filter (fun x : Fin H × S × A ↦ 1 ≤ m x.1 x.2.1 x.2.2)).card ≤
      K * H / 4)
    (hKH9 : 2 ≤ Fintype.card S → ∀ h s a, 1 ≤ m h s a → 9 ≤ K * H)
    {cb : ℝ} (hcb : 64 ≤ cb) (P : Fin H → S → A → PMF S) (ρ : PMF S)
    (μ : PMF (Fin H → S → A))
    (hvisit_le : ((pmfPi fun _ : Fin K ↦ mixEpisodePMF P ρ μ).toMeasure).real
      {trajs | ¬ (∀ h s a, m h s a ≤ stageOneTwoVisitCount trajs h s a)} ≤ δ₁) :
    let L : ℝ := Real.log ((K * H : ℝ) / δ)
    ((pmfPi fun _ : Fin K ↦ mixEpisodePMF P ρ μ).toMeasure).real
      {trajs | ¬ ((∀ h s a, m h s a ≤ stageOneTwoVisitCount trajs h s a) ∧
        RewardFreeOfflineGood (stageTwoSubsampledKernel m trajs) m P cb L)} ≤ δ₁ + δ :=
  measureReal_stageTwoSubsampled_bad_le P ρ μ hm
    (fun Phat ↦ RewardFreeOfflineGood Phat m P cb (Real.log ((K * H : ℝ) / δ)))
    hvisit_le (measureReal_rewardFree_all_rewards_pessimism_le hH hK hδ0 hδ1 hm hAct hKH9 hcb P)

/-- **Reward-free Stage 1.2 rollout concentration transfer**: given `hOcc`, Stage 1.2 rollouts
achieve `stageOneTwoSampleBound` and `RewardFreeOfflineGood` outside probability `≤ 2 * δ`. -/
theorem measureReal_stageTwoSubsampled_rewardFree_of_stageOneOne_le {H K N : ℕ} {S A : Type*}
    [Fintype S] [Fintype A] [Nonempty A] [DecidableEq S] [DecidableEq A]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (hH : 1 ≤ H) (hK : 1 ≤ K) (hN : 1 ≤ N) (hHSA : 2 ≤ H * Fintype.card S * Fintype.card A)
    {ξ δ : ℝ} (hξ : 0 ≤ ξ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {cb : ℝ} (hcb : 64 ≤ cb) (P : Fin H → S → A → PMF S) (ρ : PMF S)
    {data1 : StageOneOneData H N S A}
    (hOcc : ∀ (h : Fin H) (π : Fin H → S → A) (s : S) (a : A),
      (1 / 2 : ℝ) * stageOneOneEmpOcc ξ data1 π h s a - ξ / (4 * (N : ℝ)) ≤
        detOcc P ρ π h s a) :
    let Nhat := stageOneTwoSampleBound K N ξ δ data1
    let L : ℝ := Real.log ((K * H : ℝ) / δ)
    ((pmfPi fun _ : Fin K ↦
        mixEpisodePMF P ρ (stageOneTwoBehaviorPolicy K ξ data1)).toMeasure).real
      {trajs | ¬ ((∀ h s a, Nhat h s a ≤ stageOneTwoVisitCount trajs h s a) ∧
        RewardFreeOfflineGood (stageTwoSubsampledKernel Nhat trajs) Nhat P cb L)} ≤
      2 * δ := by
  obtain ⟨hm, hAct, _, hKH9⟩ := stageOneTwoSampleBound_schedule_spec hH hN hξ hδ0 hδ1 K data1
  exact (measureReal_stageTwoSubsampled_rewardFree_le hH hK hδ0 hδ1 hm hAct hKH9 hcb P ρ
    (stageOneTwoBehaviorPolicy K ξ data1)
    (measureReal_stageOneTwoVisitCount_lt_le (K := K) hHSA hδ0 hδ1 P ρ hOcc)).trans_eq
    (two_mul δ).symm

end RolloutConcentrationTransfer

/-! ### 6. Non-vacuity `[Nontrivial]` witness -/

section Witness

/-- Non-vacuity `[Nontrivial]` witness (`S = Fin 2`, `A = Fin 2`, `H = 1`, `K = 200`, `N = 1`,
`δ = 1 / 4`) satisfying all Stage 1.2 concentration bounds with both active (`1 ≤ Nhat`) and
inactive (`Nhat = 0`) cells. -/
theorem exists_nontrivial_stageOneSampling_witness :
    ∃ (S A : Type) (_ : Fintype S) (_ : Fintype A) (_ : Nontrivial S) (_ : Nontrivial A)
      (_ : Nonempty A) (_ : DecidableEq S) (_ : DecidableEq A)
      (_ : MeasurableSpace S) (_ : MeasurableSingletonClass S)
      (_ : MeasurableSpace A) (_ : MeasurableSingletonClass A)
      (H K N : ℕ) (P : Fin H → S → A → PMF S) (ρ : PMF S) (r : Fin H → S → A → ℝ)
      (data1 : StageOneOneData H N S A) (ξ δ : ℝ)
      (_ : 1 ≤ H) (_ : 1 ≤ K) (_ : 1 ≤ N) (_ : 2 ≤ H * Fintype.card S * Fintype.card A)
      (_ : 0 ≤ ξ) (_ : 0 < δ) (_ : δ < 1),
      let μb := stageOneTwoBehaviorPolicy K ξ data1
      let Nhat := stageOneTwoSampleBound K N ξ δ data1
      let L : ℝ := Real.log ((K * H : ℝ) / δ)
      ((pmfPi fun _ : Fin K ↦ mixEpisodePMF P ρ μb).toMeasure).real
        {trajs | ¬ (∀ h s a, Nhat h s a ≤ stageOneTwoVisitCount trajs h s a)} ≤ δ ∧
      ((pmfPi fun _ : Fin K ↦ mixEpisodePMF P ρ μb).toMeasure).real
        {trajs | ¬ ((∀ h s a, Nhat h s a ≤ stageOneTwoVisitCount trajs h s a) ∧
          SingleRewardOfflineGood (stageTwoSubsampledKernel Nhat trajs) Nhat r P 10 L)} ≤
        2 * δ ∧
      ((pmfPi fun _ : Fin K ↦ mixEpisodePMF P ρ μb).toMeasure).real
        {trajs | ¬ ((∀ h s a, Nhat h s a ≤ stageOneTwoVisitCount trajs h s a) ∧
          RewardFreeOfflineGood (stageTwoSubsampledKernel Nhat trajs) Nhat P 64 L)} ≤
        2 * δ ∧
      ∃ (h0 : Fin H) (s0 s1 : S) (a0 : A),
        s0 ≠ s1 ∧ 1 ≤ Nhat h0 s0 a0 ∧ Nhat h0 s1 a0 = 0 := by
  let P : Fin 1 → Fin 2 → Fin 2 → PMF (Fin 2) := fun _ _ _ ↦ PMF.pure 0
  let ρ : PMF (Fin 2) := PMF.pure 0
  let r : Fin 1 → Fin 2 → Fin 2 → ℝ := fun _ _ a ↦ if a = 0 then 1 else 0
  let data1 : StageOneOneData 1 1 (Fin 2) (Fin 2) := (fun _ ↦ 0, Fin.elim0)
  have hr : ∀ h s a, 0 ≤ r h s a ∧ r h s a ≤ 1 := fun _ _ a ↦ by dsimp [r]; split_ifs <;> norm_num
  have hd_eq : ∀ (π : Fin 1 → Fin 2 → Fin 2) (h : Fin 1) (s a : Fin 2),
      stageOneOneEmpOcc 0 data1 π h s a = detOcc P ρ π h s a := fun π h s a ↦ by
    obtain rfl : h = 0 := Subsingleton.elim h 0
    have hinit : initEmpStateDist data1.1 s = (ρ s).toReal := by
      rw [initEmpStateDist_apply]; fin_cases s <;> simp [data1, ρ, PMF.pure_apply]
    simp only [stageOneOneEmpOcc_apply, empOcc_apply, detOcc_apply, empStateOcc_zero,
      Fin.castSucc_zero, detStateOcc_zero, hinit, eq_comm]
  have hOcc h π s a : (1 / 2 : ℝ) * stageOneOneEmpOcc 0 data1 π h s a -
      0 / (4 * ((1 : ℕ) : ℝ)) ≤ detOcc P ρ π h s a := by
    rw [hd_eq, detOcc_def]; linarith [occ_nonneg P ρ (detToMarkovPolicy π) h s a]
  have hsum0 : ∑ a : Fin 2, stageOneTwoMeanOcc 200 0 data1 0 0 a = 1 := by
    simp_rw [stageOneTwoMeanOcc_apply, hd_eq]; rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]
    simp [detOcc_apply, Fin.castSucc_zero, detStateOcc_zero, ρ, PMF.pure_apply,
      PMF.sum_toReal_eq_one]
  obtain ⟨a0, ha0_ge⟩ : ∃ a0 : Fin 2, 1 / 2 ≤ stageOneTwoMeanOcc 200 0 data1 0 0 a0 := by
    rw [Fin.sum_univ_two] at hsum0; by_contra! hlt; linarith [hlt 0, hlt 1]
  have hlog16 : Real.log 16 < 3 := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]
    norm_num; linarith [Real.log_two_lt_d9]
  have hNhat1 : 1 ≤ stageOneTwoSampleBound 200 1 0 (1 / 4) data1 0 0 a0 := by
    rw [stageOneTwoSampleBound_apply, lowerSampleBoundNat_def,
      Nat.le_floor_iff (lowerSampleBoundReal_nonneg _ _ _ _ _ _ _ _),
      lowerSampleBoundReal_def, le_max_iff]
    left; have hmul : ((200 : ℕ) : ℝ) / 4 * (1 / 2) ≤ ((200 : ℕ) : ℝ) / 4 *
      stageOneTwoMeanOcc 200 0 data1 0 0 a0 := by gcongr
    simp only [Nat.cast_one, mul_zero, zero_div, sub_zero] at hmul ⊢; norm_num at hmul ⊢; linarith
  have hNhat0 : stageOneTwoSampleBound 200 1 0 (1 / 4) data1 0 1 a0 = 0 := by
    have hmean1 : stageOneTwoMeanOcc 200 0 data1 0 1 a0 = 0 := by
      rw [stageOneTwoMeanOcc_apply]; refine Finset.sum_eq_zero fun π _ ↦ ?_
      rw [hd_eq, detOcc_apply, Fin.castSucc_zero, detStateOcc_zero]; simp [ρ, PMF.pure_apply]
    rw [stageOneTwoSampleBound_apply, hmean1, lowerSampleBoundNat_def, Nat.floor_eq_zero,
      lowerSampleBoundReal_def]
    have hlog_nn : 0 ≤ Real.log (((1 : ℕ) * Fintype.card (Fin 2) *
        Fintype.card (Fin 2) : ℝ) / (1 / 4 : ℝ)) := Real.log_nonneg (by norm_num)
    simp only [Nat.cast_one, Nat.cast_ofNat, mul_zero, zero_div, sub_zero]
    rw [max_eq_right (by linarith)]; exact zero_lt_one
  refine ⟨Fin 2, Fin 2, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, 1, 200, 1, P, ρ, r, data1, 0, 1 / 4, le_rfl, by decide, le_rfl, by decide,
    le_rfl, by norm_num, by norm_num,
    measureReal_stageOneTwoVisitCount_lt_le (by decide) (by norm_num) (by norm_num) P ρ hOcc,
    measureReal_stageTwoSubsampled_singleReward_of_stageOneOne_le le_rfl (by decide) le_rfl
      (by decide) le_rfl (by norm_num) (by norm_num) le_rfl hr P ρ hOcc,
    measureReal_stageTwoSubsampled_rewardFree_of_stageOneOne_le le_rfl (by decide) le_rfl
      (by decide) le_rfl (by norm_num) (by norm_num) le_rfl P ρ hOcc,
    0, 0, 1, a0, by decide, hNhat1, hNhat0⟩

end Witness

end Papers.arxiv_2304_07278
