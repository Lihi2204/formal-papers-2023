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

public import Papers.arxiv_2304_07278.StageOneSampling

import Papers.arxiv_2304_07278.OccupancyConcentration
import Papers.arxiv_2304_07278.StageTwoOffline
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Main Algorithm and End-to-End Sample-Complexity Guarantees

Formalization of Algorithm 1 (`alg:main`) and the main finite-sample and sample-complexity
theorems from `arXiv:2304.07278` under standard Lean axioms:

1. **Algorithm 1 (`alg:main`)**:
   `algMainStageOnePMF` (Stage 1.1 sequential empirical occupancy estimation coupled with `K`
   i.i.d. Stage 1.2 behavior-policy episodes), `algMainPolicy` (Stage 2 subsampled offline
   VI-LCB policy), and `algMainTotalEpisodes` (`N_tot = K + N * H`).
2. **Main regret guarantees**:
   `thm_main_single` (`thm:main-single`, single reward, `cb = 10, κ = 1`),
   `thm_main` (`thm:main`, `m_reward = poly(H, |S|, |A|)` fixed rewards, `cb = 10, κ = 1`), and
   `thm_main_RFE` (`thm:main-RFE`, uniform over all unit rewards, `cb = 64, κ = |S|`).
3. **Sample-complexity implications and joint `[Nontrivial]` witness**:
   `sampleComplexity_rewardAgnostic_le` (`eq:sample-complexity-implication`),
   `sampleComplexity_rewardFree_le` (`eq:sample-complexity-implication-reward-free`), and
   `exists_nontrivial_mainResults_witness` on `S = Fin 2`, `A = Fin 2`, `H = 2`.

## Source correspondence

- `algorithm.tex`: Algorithm 1 (ll. 227–274),
  episode count `N_tot = K + N H` (l. 43).
- `main-results.tex`: Theorem 1, reward-agnostic sample complexity
  (ll. 36–40), and reward-free sample complexity (ll. 81–85).
- `analysis.tex`: Theorem 3 (ll. 9–33).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2304_07278

/-! ### 1. Algorithm 1 (`alg:main`) -/

section AlgorithmOne

/-- Combined Stage 1 sampling distribution of Algorithm 1 (`alg:main`): draws Stage 1.1 data
`data1` from `stageOneOnePMF P ρ K N ξ`, then draws `K` i.i.d. episodes `trajs` using the
Stage 1.2 behavior policy `stageOneTwoBehaviorPolicy K ξ data1`. -/
def algMainStageOnePMF {H : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] [Nonempty A]
    (P : Fin H → S → A → PMF S) (ρ : PMF S) (K N : ℕ) (ξ : ℝ) :
    PMF (StageOneOneData H N S A × (Fin K → (Fin (H + 1) → S) × (Fin H → A))) :=
  (stageOneOnePMF P ρ K N ξ).bind fun data1 ↦
    (pmfPi fun _ : Fin K ↦
      mixEpisodePMF P ρ (stageOneTwoBehaviorPolicy K ξ data1)).map fun trajs ↦ (data1, trajs)

/-- Definitional unfolding of `Papers.arxiv_2304_07278.algMainStageOnePMF`. -/
theorem algMainStageOnePMF_def {H : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] [Nonempty A]
    (P : Fin H → S → A → PMF S) (ρ : PMF S) (K N : ℕ) (ξ : ℝ) :
    algMainStageOnePMF P ρ K N ξ =
      (stageOneOnePMF P ρ K N ξ).bind fun data1 ↦
        (pmfPi fun _ : Fin K ↦
          mixEpisodePMF P ρ (stageOneTwoBehaviorPolicy K ξ data1)).map
            fun trajs ↦ (data1, trajs) := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2304_07278.algMainStageOnePMF`. -/
@[simp, grind =]
theorem algMainStageOnePMF_apply {H K N : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] [Nonempty A]
    (P : Fin H → S → A → PMF S) (ρ : PMF S) (ξ : ℝ)
    (x : StageOneOneData H N S A × (Fin K → (Fin (H + 1) → S) × (Fin H → A))) :
    algMainStageOnePMF P ρ K N ξ x =
      stageOneOnePMF P ρ K N ξ x.1 *
        ∏ k : Fin K, mixEpisodePMF P ρ (stageOneTwoBehaviorPolicy K ξ x.1) (x.2 k) := by
  classical
  rw [algMainStageOnePMF_def, PMF.bind_apply, tsum_fintype, Finset.sum_eq_single x.1]
  · congr 1
    rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single x.2]
    · simp [pmfPi_apply]
    · intro trajs _ hne
      split_ifs with h
      · exact absurd (congrArg Prod.snd h).symm hne
      · rfl
    · simp
  · intro d _ hd
    refine mul_eq_zero_of_right _ ?_
    rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_zero]
    intro trajs _
    split_ifs with h
    · exact absurd (congrArg Prod.fst h).symm hd
    · rfl
  · simp

/-- Stage 2 policy output `π̂` of Algorithm 1 (`alg:main`) for reward function `r`, running
offline VI-LCB on the subsampled empirical kernel `stageTwoSubsampledKernel` with schedule
`stageOneTwoSampleBound K N ξ δ₀ data1` and penalty scaling `(cb, κ, δ₀)`. -/
def algMainPolicy {H K N : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] [Nonempty A]
    (ξ δ₀ cb κ : ℝ) (data1 : StageOneOneData H N S A)
    (trajs : Fin K → (Fin (H + 1) → S) × (Fin H → A)) (r : Fin H → S → A → ℝ) :
    Fin H → S → A :=
  let Nhat := stageOneTwoSampleBound K N ξ δ₀ data1
  let Phat := stageTwoSubsampledKernel Nhat trajs
  let L := Real.log ((K * H : ℝ) / δ₀)
  offlinePolicy Phat Nhat r (cb * κ * L) (cb * κ * (H : ℝ) * L)

/-- Definitional unfolding of `Papers.arxiv_2304_07278.algMainPolicy`. -/
theorem algMainPolicy_def {H K N : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] [Nonempty A]
    (ξ δ₀ cb κ : ℝ) (data1 : StageOneOneData H N S A)
    (trajs : Fin K → (Fin (H + 1) → S) × (Fin H → A)) (r : Fin H → S → A → ℝ) :
    algMainPolicy ξ δ₀ cb κ data1 trajs r =
      offlinePolicy (stageTwoSubsampledKernel (stageOneTwoSampleBound K N ξ δ₀ data1) trajs)
        (stageOneTwoSampleBound K N ξ δ₀ data1) r
        (cb * κ * Real.log ((K * H : ℝ) / δ₀))
        (cb * κ * (H : ℝ) * Real.log ((K * H : ℝ) / δ₀)) := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2304_07278.algMainPolicy`. -/
@[simp, grind =]
theorem algMainPolicy_apply {H K N : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] [Nonempty A]
    (ξ δ₀ cb κ : ℝ) (data1 : StageOneOneData H N S A)
    (trajs : Fin K → (Fin (H + 1) → S) × (Fin H → A)) (r : Fin H → S → A → ℝ)
    (h : Fin H) (s : S) :
    algMainPolicy ξ δ₀ cb κ data1 trajs r h s =
      offlinePolicy (stageTwoSubsampledKernel (stageOneTwoSampleBound K N ξ δ₀ data1) trajs)
        (stageOneTwoSampleBound K N ξ δ₀ data1) r
        (cb * κ * Real.log ((K * H : ℝ) / δ₀))
        (cb * κ * (H : ℝ) * Real.log ((K * H : ℝ) / δ₀)) h s := by rfl

/-- Total number of episodes `N_tot = K + N * H` collected by Algorithm 1 (`alg:main`). -/
def algMainTotalEpisodes (K N H : ℕ) : ℕ := K + N * H

/-- Definitional unfolding of `Papers.arxiv_2304_07278.algMainTotalEpisodes`. -/
theorem algMainTotalEpisodes_def :
    algMainTotalEpisodes = fun K N H ↦ K + N * H := by rfl

/-- Evaluation formula for `Papers.arxiv_2304_07278.algMainTotalEpisodes`. -/
@[simp, grind =]
theorem algMainTotalEpisodes_apply (K N H : ℕ) :
    algMainTotalEpisodes K N H = K + N * H := by rfl

end AlgorithmOne

/-! ### 2. Logarithmic absorption, Stage 1.1 predicate, and sample-threshold helpers -/

section Helpers

private def StageOneOneGood {H K N : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A]
    (P : Fin H → S → A → PMF S) (ρ : PMF S) (ξ : ℝ) (data1 : StageOneOneData H N S A) : Prop :=
  (∀ (h : Fin H) (π : Fin H → S → A) (s : S) (a : A),
    (1 / 2 : ℝ) * stageOneOneEmpOcc ξ data1 π h s a - ξ / (4 * (N : ℝ)) ≤
      detOcc P ρ π h s a ∧
    detOcc P ρ π h s a ≤
      2 * stageOneOneEmpOcc ξ data1 π h s a +
        2 * stageOneOneLowVisitErr P ξ data1 π h s a + ξ / (4 * (N : ℝ))) ∧
  (∀ (h : Fin H) (π : Fin H → S → A),
    ∑ s : S, ∑ a : A, stageOneOneLowVisitErr P ξ data1 π h s a ≤
      2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) / (K : ℝ) +
        13 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (H : ℝ) * ξ / (N : ℝ))

private lemma log_div_three_le {X δ : ℝ} (hX : 2 ≤ X) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Real.log (X / (δ / 3)) ≤ 3 * Real.log (X / δ) := by
  have h2_lt : 2 < X / δ := by rw [lt_div_iff₀ hδ0]; nlinarith
  have hlog2 : Real.log 2 < Real.log (X / δ) := Real.log_lt_log zero_lt_two h2_lt
  have hlog3 : Real.log 3 ≤ 2 * Real.log (X / δ) := by
    have h1 := Real.log_le_log (by norm_num) (show (3 : ℝ) ≤ 2 ^ (2 : ℕ) by norm_num)
    rw [Real.log_pow] at h1; norm_num at h1; linarith
  have heq : X / (δ / 3) = 3 * (X / δ) := by rw [div_div_eq_mul_div]; ring
  rw [heq, Real.log_mul (by norm_num) (div_pos (by linarith) hδ0).ne']
  linarith

private lemma log_div_three_mul_le {X δ c_m : ℝ} {HSA_val m_reward p : ℕ}
    (hc_m : 0 < c_m) (hHSA : 2 ≤ HSA_val) (hHSA_X : (HSA_val : ℝ) ≤ X)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hm1 : 1 ≤ m_reward)
    (hm_ub : (m_reward : ℝ) ≤ c_m * (HSA_val : ℝ) ^ p) :
    Real.log (X / (δ / (3 * (m_reward : ℝ)))) ≤
      (2 * max (3 * c_m) 2 + (p : ℝ) + 1) * Real.log (X / δ) := by
  let A_m := max (3 * c_m) 2
  have hm_pos : (0 : ℝ) < m_reward := Nat.cast_pos.mpr hm1
  have hX2 : 2 ≤ X := (by exact_mod_cast hHSA : (2 : ℝ) ≤ HSA_val).trans hHSA_X
  have hX_pos : 0 < X := by linarith
  have hXd_gt2 : 2 < X / δ := by rw [lt_div_iff₀ hδ0]; nlinarith
  have hXd_pos : 0 < X / δ := by linarith
  have hL2 : (0.69 : ℝ) < Real.log (X / δ) :=
    (by linarith [Real.log_two_gt_d9] : (0.69 : ℝ) < Real.log 2).trans
      (Real.log_lt_log zero_lt_two hXd_gt2)
  have hHSA_le_Xd : (HSA_val : ℝ) ≤ X / δ := hHSA_X.trans (le_div_self hX_pos.le hδ0 hδ1.le)
  have hAm2 : 2 ≤ A_m := le_max_right _ _
  have hAm_pos : 0 < A_m := by linarith
  have h3cm : 3 * c_m ≤ A_m := le_max_left _ _
  have hpow : (HSA_val : ℝ) ^ p ≤ (X / δ) ^ p := pow_le_pow_left₀ (by positivity) hHSA_le_Xd p
  have harg : X / (δ / (3 * (m_reward : ℝ))) ≤ A_m * (X / δ) ^ (p + 1) := by
    calc X / (δ / (3 * (m_reward : ℝ))) = 3 * (m_reward : ℝ) * (X / δ) := by
          rw [div_div_eq_mul_div]; ring
      _ ≤ 3 * (c_m * (HSA_val : ℝ) ^ p) * (X / δ) := by gcongr
      _ = (3 * c_m) * ((HSA_val : ℝ) ^ p * (X / δ)) := by ring
      _ ≤ A_m * ((X / δ) ^ p * (X / δ)) := by gcongr
      _ = A_m * (X / δ) ^ (p + 1) := by rw [pow_succ]
  have hlog_le := Real.log_le_log (div_pos hX_pos (div_pos hδ0 (by positivity))) harg
  rw [Real.log_mul hAm_pos.ne' (pow_pos hXd_pos _).ne', Real.log_pow] at hlog_le
  have hlog_Am : Real.log A_m ≤ 2 * A_m * Real.log (X / δ) := by
    have h1 : Real.log A_m ≤ A_m := by linarith [Real.log_le_sub_one_of_pos hAm_pos]
    have : (1 : ℝ) ≤ 2 * Real.log (X / δ) := by linarith
    exact h1.trans (by nlinarith)
  push_cast at hlog_le; linarith

private lemma KH_ge_of_N_thresh {H SCard ACard K N : ℕ} {δ c_N : ℝ}
    (hH : 1 ≤ H) (hK : 1 ≤ K) (hNKH : N ≤ K * H) (hHSA : 2 ≤ H * SCard * ACard)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hcN : 2 ≤ c_N)
    (hN_thresh : c_N * √((H : ℝ) ^ 9 * (SCard : ℝ) ^ 7 * (ACard : ℝ) ^ 7 * (K : ℝ)) *
      Real.log ((H * SCard * ACard : ℝ) / δ) ≤ (N : ℝ)) :
    2 ≤ K * H ∧ H * SCard * ACard ≤ K * H ∧
      0 < Real.log ((H * SCard * ACard : ℝ) / δ) ∧ 0 < Real.log ((K * H : ℝ) / δ) := by
  have hH_pos : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hHSA_r : (2 : ℝ) ≤ (H * SCard * ACard : ℝ) := by exact_mod_cast hHSA
  have hL0 : (0.69 : ℝ) < Real.log ((H * SCard * ACard : ℝ) / δ) :=
    (by linarith [Real.log_two_gt_d9] : (0.69 : ℝ) < Real.log 2).trans
      (Real.log_lt_log zero_lt_two (by rw [lt_div_iff₀ hδ0]; nlinarith))
  have hsplit : √((H : ℝ) ^ 9 * (SCard : ℝ) ^ 7 * (ACard : ℝ) ^ 7 * (K : ℝ)) =
      (H : ℝ) * √((H : ℝ) ^ 7 * (SCard : ℝ) ^ 7 * (ACard : ℝ) ^ 7) * √(K : ℝ) := by
    rw [show (H : ℝ) ^ 9 * (SCard : ℝ) ^ 7 * (ACard : ℝ) ^ 7 * (K : ℝ) =
        (H : ℝ) ^ 2 * (((H : ℝ) ^ 7 * (SCard : ℝ) ^ 7 * (ACard : ℝ) ^ 7) * (K : ℝ)) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hH_pos.le, Real.sqrt_mul (by positivity)]
    ring
  have hNKHr : (N : ℝ) ≤ (K : ℝ) * (H : ℝ) := by exact_mod_cast hNKH
  have hcN_rad : (H : ℝ) * √((H : ℝ) ^ 7 * (SCard : ℝ) ^ 7 * (ACard : ℝ) ^ 7) * √(K : ℝ) ≤
      (K : ℝ) * (H : ℝ) := by
    have h138 : (1 : ℝ) ≤ c_N * Real.log ((H * SCard * ACard : ℝ) / δ) := by nlinarith
    have hmul : (H : ℝ) * √((H : ℝ) ^ 7 * (SCard : ℝ) ^ 7 * (ACard : ℝ) ^ 7) * √(K : ℝ) ≤
        c_N * √((H : ℝ) ^ 9 * (SCard : ℝ) ^ 7 * (ACard : ℝ) ^ 7 * (K : ℝ)) *
          Real.log ((H * SCard * ACard : ℝ) / δ) := by
      rw [hsplit]
      calc (H : ℝ) * √((H : ℝ) ^ 7 * (SCard : ℝ) ^ 7 * (ACard : ℝ) ^ 7) * √(K : ℝ)
          = (H : ℝ) * √((H : ℝ) ^ 7 * (SCard : ℝ) ^ 7 * (ACard : ℝ) ^ 7) * √(K : ℝ) * 1 :=
            (mul_one _).symm
        _ ≤ (H : ℝ) * √((H : ℝ) ^ 7 * (SCard : ℝ) ^ 7 * (ACard : ℝ) ^ 7) * √(K : ℝ) *
              (c_N * Real.log ((H * SCard * ACard : ℝ) / δ)) := by gcongr
        _ = c_N * ((H : ℝ) * √((H : ℝ) ^ 7 * (SCard : ℝ) ^ 7 * (ACard : ℝ) ^ 7) * √(K : ℝ)) *
              Real.log ((H * SCard * ACard : ℝ) / δ) := by ring
    exact hmul.trans (hN_thresh.trans hNKHr)
  have hsqrt_le : √((H : ℝ) ^ 7 * (SCard : ℝ) ^ 7 * (ACard : ℝ) ^ 7) ≤ √(K : ℝ) := by
    have h1 : √((H : ℝ) ^ 7 * (SCard : ℝ) ^ 7 * (ACard : ℝ) ^ 7) * √(K : ℝ) ≤
        √(K : ℝ) * √(K : ℝ) := by
      rw [Real.mul_self_sqrt hK_pos.le]; exact le_of_mul_le_mul_left (by linarith) hH_pos
    exact le_of_mul_le_mul_right h1 (Real.sqrt_pos.mpr hK_pos)
  have hpow7_le_K : (H * SCard * ACard : ℝ) ^ 7 ≤ (K : ℝ) := by
    have hp := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt hK_pos.le] at hp
    exact hp.trans_eq' (by ring)
  have hHSA_le_K : (H * SCard * ACard : ℝ) ≤ (K : ℝ) :=
    (le_self_pow₀ (by linarith) (by norm_num : 7 ≠ 0)).trans hpow7_le_K
  have hHSA_le_KH : H * SCard * ACard ≤ K * H := by
    exact_mod_cast hHSA_le_K.trans (le_mul_of_one_le_right hK_pos.le (Nat.one_le_cast.mpr hH))
  have hKH2 : 2 ≤ K * H := hHSA.trans hHSA_le_KH
  have hKH_r : (2 : ℝ) ≤ (K * H : ℝ) := by exact_mod_cast hKH2
  exact ⟨hKH2, hHSA_le_KH, by linarith, Real.log_pos ((one_lt_div hδ0).mpr (by linarith))⟩

private lemma scale_K_thresh_of_log {K H : ℕ} {δ δ₀ ε CK0 C_log : ℝ} (cap : ℝ)
    (hCK0 : 0 ≤ CK0) (hcap : 0 ≤ cap) (hε : 0 < ε)
    (hlog : Real.log ((K * H : ℝ) / δ₀) ≤ C_log * Real.log ((K * H : ℝ) / δ))
    (hK : C_log * CK0 * cap * Real.log ((K * H : ℝ) / δ) / ε ^ 2 ≤ (K : ℝ)) :
    CK0 * cap * Real.log ((K * H : ℝ) / δ₀) / ε ^ 2 ≤ (K : ℝ) := by
  calc CK0 * cap * Real.log ((K * H : ℝ) / δ₀) / ε ^ 2
      ≤ CK0 * cap * (C_log * Real.log ((K * H : ℝ) / δ)) / ε ^ 2 := by gcongr
    _ = (C_log * CK0) * cap * Real.log ((K * H : ℝ) / δ) / ε ^ 2 := by ring
    _ ≤ (K : ℝ) := hK

private lemma scale_N_thresh_of_log {H SCard ACard N : ℕ} {δ δ₀ CN0 C_log c_N rad : ℝ}
    (hCN0 : 0 ≤ CN0) (hrad : 0 ≤ rad) (hcN : C_log * CN0 ≤ c_N)
    (hlogL : 0 ≤ Real.log ((H * SCard * ACard : ℝ) / δ))
    (hlog : Real.log ((H * SCard * ACard : ℝ) / δ₀) ≤
      C_log * Real.log ((H * SCard * ACard : ℝ) / δ))
    (hN : c_N * rad * Real.log ((H * SCard * ACard : ℝ) / δ) ≤ (N : ℝ)) :
    CN0 * rad * Real.log ((H * SCard * ACard : ℝ) / δ₀) ≤ (N : ℝ) := by
  calc CN0 * rad * Real.log ((H * SCard * ACard : ℝ) / δ₀)
      ≤ CN0 * rad * (C_log * Real.log ((H * SCard * ACard : ℝ) / δ)) := by gcongr
    _ = (C_log * CN0) * rad * Real.log ((H * SCard * ACard : ℝ) / δ) := by ring
    _ ≤ c_N * rad * Real.log ((H * SCard * ACard : ℝ) / δ) := by gcongr
    _ ≤ (N : ℝ) := hN

private lemma log_KN_bounds_aux {H SCard ACard : ℕ} (hH : 1 ≤ H) (hS : 1 ≤ SCard)
    (hA : 1 ≤ ACard) (hHSA : 2 ≤ H * SCard * ACard) {δ ε c_K κ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hκ1 : 1 ≤ κ) (hκ_le : κ ≤ (SCard : ℝ)) :
    let ck' := max c_K 2
    let B := ck' * (H : ℝ) ^ 3 * κ * (SCard : ℝ) * (ACard : ℝ) / ε ^ 2
    let C_logK := 8 * ck' + 5
    let C_tot := 16 * ck' * C_logK
    let L_tot := Real.log ((H * SCard * ACard : ℝ) / (δ * ε))
    (0.69 : ℝ) < L_tot ∧ 2 ≤ B ∧
      2 * B * Real.log (2 * (H : ℝ) / δ) ≤
        (C_tot / 4) * (H : ℝ) ^ 3 * κ * (SCard : ℝ) * (ACard : ℝ) * L_tot / ε ^ 2 ∧
      4 * B * Real.log (4 * B) ≤
        (C_tot / 4) * (H : ℝ) ^ 3 * κ * (SCard : ℝ) * (ACard : ℝ) * L_tot / ε ^ 2 := by
  intro ck' B C_logK C_tot L_tot
  have hH1 : (1 : ℝ) ≤ H := Nat.one_le_cast.mpr hH
  have hS1 : (1 : ℝ) ≤ SCard := Nat.one_le_cast.mpr hS
  have hA1 : (1 : ℝ) ≤ ACard := Nat.one_le_cast.mpr hA
  have hHSA_r : (2 : ℝ) ≤ (H * SCard * ACard : ℝ) := by exact_mod_cast hHSA
  have hck'2 : 2 ≤ ck' := le_max_right _ _
  have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε0
  have hε2_le1 : ε ^ 2 ≤ 1 := by nlinarith
  have hB2 : 2 ≤ B := by
    have hH3 : (1 : ℝ) ≤ (H : ℝ) ^ 3 := one_le_pow₀ hH1
    have h1 : (2 : ℝ) ≤ ck' * (H : ℝ) ^ 3 * κ * (SCard : ℝ) * (ACard : ℝ) := by
      calc (2 : ℝ) = 2 * 1 * 1 * 1 * 1 := by norm_num
        _ ≤ ck' * (H : ℝ) ^ 3 * κ * (SCard : ℝ) * (ACard : ℝ) := by gcongr
    exact h1.trans (le_div_self (by linarith) hε2_pos hε2_le1)
  have hδε_pos : 0 < δ * ε := mul_pos hδ0 hε0
  have hδε_lt1 : δ * ε < 1 := by nlinarith
  have harg_gt2 : 2 < (H * SCard * ACard : ℝ) / (δ * ε) := by
    rw [lt_div_iff₀ hδε_pos]; nlinarith
  have hLtot_069 : (0.69 : ℝ) < L_tot :=
    (by linarith [Real.log_two_gt_d9] : (0.69 : ℝ) < Real.log 2).trans
      (Real.log_lt_log zero_lt_two harg_gt2)
  have hLtot_pos : 0 < L_tot := by linarith
  have h2B_ub : 2 * B * Real.log (2 * (H : ℝ) / δ) ≤
      (C_tot / 4) * (H : ℝ) ^ 3 * κ * (SCard : ℝ) * (ACard : ℝ) * L_tot / ε ^ 2 := by
    have hSA1 : 1 ≤ (SCard : ℝ) * (ACard : ℝ) := one_le_mul_of_one_le_of_one_le hS1 hA1
    have hH_le : (H : ℝ) ≤ (H : ℝ) * (SCard : ℝ) * (ACard : ℝ) / ε := by
      rw [le_div_iff₀ hε0]
      exact (mul_le_mul_of_nonneg_left hε1.le (by positivity)).trans (by nlinarith)
    have harg_2H : 2 * (H : ℝ) / δ ≤ 2 * ((H * SCard * ACard : ℝ) / (δ * ε)) := by
      rw [show (2 : ℝ) * (H : ℝ) / δ = 2 * ((H : ℝ) / δ) by ring,
        show 2 * ((H * SCard * ACard : ℝ) / (δ * ε)) =
          2 * (((H : ℝ) * (SCard : ℝ) * (ACard : ℝ) / ε) / δ) by ring]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hH_le hδ0.le) (by norm_num)
    have hlog_2H : Real.log (2 * (H : ℝ) / δ) ≤ 2 * L_tot := by
      have h1 := Real.log_le_log (div_pos (by positivity) hδ0) harg_2H
      rw [Real.log_mul two_pos.ne' (by positivity)] at h1
      have h2 : Real.log 2 ≤ L_tot := (Real.log_lt_log zero_lt_two harg_gt2).le
      linarith
    have hcoeff : 4 * ck' ≤ C_tot / 4 := by dsimp only [C_tot, C_logK]; nlinarith
    calc 2 * B * Real.log (2 * (H : ℝ) / δ) ≤ 2 * B * (2 * L_tot) := by gcongr
      _ = (4 * ck') * ((H : ℝ) ^ 3 * κ * (SCard : ℝ) * (ACard : ℝ) * L_tot / ε ^ 2) := by
          dsimp only [B]; ring
      _ ≤ (C_tot / 4) * ((H : ℝ) ^ 3 * κ * (SCard : ℝ) * (ACard : ℝ) * L_tot / ε ^ 2) := by gcongr
      _ = (C_tot / 4) * (H : ℝ) ^ 3 * κ * (SCard : ℝ) * (ACard : ℝ) * L_tot / ε ^ 2 := by ring
  have h4B_ub : 4 * B * Real.log (4 * B) ≤
      (C_tot / 4) * (H : ℝ) ^ 3 * κ * (SCard : ℝ) * (ACard : ℝ) * L_tot / ε ^ 2 := by
    let U : ℝ := (H * SCard * ACard : ℝ) / (δ * ε)
    have hU2 : 2 < U := harg_gt2
    have hU_ge_eps : 1 / ε ≤ U := by
      dsimp only [U]; rw [div_le_div_iff₀ hε0 hδε_pos]
      have : 1 ≤ (H * SCard * ACard : ℝ) := by linarith
      nlinarith
    have hHSA_U : (H : ℝ) * (SCard : ℝ) * (ACard : ℝ) ≤ U := by
      dsimp only [U]; exact le_div_self (by positivity) hδε_pos hδε_lt1.le
    have hpow_le5 : (H : ℝ) ^ 3 * κ * (SCard : ℝ) * (ACard : ℝ) / ε ^ 2 ≤ U ^ 5 := by
      have hS3 : (SCard : ℝ) ^ 2 ≤ (SCard : ℝ) ^ 3 := pow_le_pow_right₀ hS1 (by norm_num)
      have hA3 : (ACard : ℝ) ≤ (ACard : ℝ) ^ 3 := by
        simpa only [pow_one] using pow_le_pow_right₀ hA1 (show 1 ≤ 3 by norm_num)
      have hκS : κ * (SCard : ℝ) ≤ (SCard : ℝ) ^ 2 := by nlinarith
      have hS2 : (H : ℝ) ^ 3 * κ * (SCard : ℝ) * (ACard : ℝ) ≤
          ((H : ℝ) * (SCard : ℝ) * (ACard : ℝ)) ^ 3 := by
        calc (H : ℝ) ^ 3 * κ * (SCard : ℝ) * (ACard : ℝ)
            = (H : ℝ) ^ 3 * (κ * (SCard : ℝ)) * (ACard : ℝ) := by ring
          _ ≤ (H : ℝ) ^ 3 * (SCard : ℝ) ^ 3 * (ACard : ℝ) ^ 3 := by gcongr; exact hκS.trans hS3
          _ = ((H : ℝ) * (SCard : ℝ) * (ACard : ℝ)) ^ 3 := by ring
      rw [div_eq_mul_one_div, show (1 : ℝ) / ε ^ 2 = (1 / ε) ^ 2 by ring]
      calc (H : ℝ) ^ 3 * κ * (SCard : ℝ) * (ACard : ℝ) * (1 / ε) ^ 2
          ≤ ((H : ℝ) * (SCard : ℝ) * (ACard : ℝ)) ^ 3 * (1 / ε) ^ 2 := by gcongr
        _ ≤ U ^ 3 * U ^ 2 := by gcongr
        _ = U ^ 5 := by ring
    have h4B_le_U5 : 4 * B ≤ (4 * ck') * U ^ 5 := by
      rw [show 4 * B = (4 * ck') * ((H : ℝ) ^ 3 * κ * (SCard : ℝ) * (ACard : ℝ) / ε ^ 2) by
        dsimp only [B]; ring]
      gcongr
    have hlog_4B : Real.log (4 * B) ≤ C_logK * L_tot := by
      have h1 := Real.log_le_log (by positivity) h4B_le_U5
      rw [Real.log_mul (by positivity) (pow_pos (by linarith) _).ne', Real.log_pow] at h1
      have hlog_cK : Real.log (4 * ck') ≤ 8 * ck' * L_tot := by
        have hle : Real.log (4 * ck') ≤ 4 * ck' := by
          linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 4 * ck')]
        have : (1 : ℝ) ≤ 2 * L_tot := by linarith
        exact hle.trans (by nlinarith)
      dsimp only [C_logK]; push_cast at h1; linarith
    calc 4 * B * Real.log (4 * B) ≤ 4 * B * (C_logK * L_tot) := by gcongr
      _ = (4 * ck' * C_logK) * (H : ℝ) ^ 3 * κ * (SCard : ℝ) * (ACard : ℝ) * L_tot / ε ^ 2 := by
          dsimp only [B]; ring
      _ = (C_tot / 4) * (H : ℝ) ^ 3 * κ * (SCard : ℝ) * (ACard : ℝ) * L_tot / ε ^ 2 := by
          dsimp only [C_tot]; ring
  exact ⟨hLtot_069, hB2, h2B_ub, h4B_ub⟩

private lemma exists_KN_of_thresholds {H SCard ACard : ℕ}
    (hH : 1 ≤ H) (hS : 1 ≤ SCard) (hA : 1 ≤ ACard) (hHSA : 2 ≤ H * SCard * ACard)
    {δ c_K c_N κ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hcK : 0 < c_K) (hcN : 0 < c_N) (hκ1 : 1 ≤ κ) (hκ_le : κ ≤ (SCard : ℝ)) :
    let L0 := Real.log ((H * SCard * ACard : ℝ) / δ)
    let R_N := c_N * √((H : ℝ) ^ 9 * (SCard : ℝ) ^ 7 * (ACard : ℝ) ^ 7) * L0
    let M := max (2 * (H : ℝ)) ((2 * R_N * (H : ℝ)) ^ 2)
    let C_logK := 8 * max c_K 2 + 5
    let C_tot := 16 * max c_K 2 * C_logK
    let K_thresh := max 1 (4 * M / 0.69)
    0 < K_thresh ∧ 0 < C_tot ∧
      ∀ {ε : ℝ}, 0 < ε → ε < 1 →
        ∃ K N : ℕ, 1 ≤ K ∧ 1 ≤ N ∧ N ≤ K * H ∧
          algMainTotalEpisodes K N H ≤ 2 * K ∧
          c_K * (H : ℝ) ^ 3 * κ * (SCard : ℝ) * (ACard : ℝ) *
            Real.log ((K * H : ℝ) / δ) / ε ^ 2 ≤ (K : ℝ) ∧
          c_N * √((H : ℝ) ^ 9 * (SCard : ℝ) ^ 7 * (ACard : ℝ) ^ 7 * (K : ℝ)) *
            Real.log ((H * SCard * ACard : ℝ) / δ) ≤ (N : ℝ) ∧
          (algMainTotalEpisodes K N H : ℝ) ≤
            max K_thresh (C_tot * (H : ℝ) ^ 3 * κ * (SCard : ℝ) * (ACard : ℝ) *
              Real.log ((H * SCard * ACard : ℝ) / (δ * ε)) / ε ^ 2) ∧
          (ε ^ 2 * K_thresh ≤ 1 →
            (algMainTotalEpisodes K N H : ℝ) ≤
              C_tot * (H : ℝ) ^ 3 * κ * (SCard : ℝ) * (ACard : ℝ) *
                Real.log ((H * SCard * ACard : ℝ) / (δ * ε)) / ε ^ 2) := by
  intro L0 R_N M C_logK C_tot K_thresh
  have hH1 : (1 : ℝ) ≤ H := Nat.one_le_cast.mpr hH
  have hS1 : (1 : ℝ) ≤ SCard := Nat.one_le_cast.mpr hS
  have hA1 : (1 : ℝ) ≤ ACard := Nat.one_le_cast.mpr hA
  have hHSA_r : (2 : ℝ) ≤ (H * SCard * ACard : ℝ) := by exact_mod_cast hHSA
  have hL0_pos : 0 < L0 := Real.log_pos ((one_lt_div hδ0).mpr (by linarith))
  have hRN_pos : 0 < R_N := by dsimp only [R_N]; positivity
  have hM2 : 2 ≤ M := (by linarith : (2 : ℝ) ≤ 2 * (H : ℝ)).trans (le_max_left _ _)
  have hcK'_ge2 : 2 ≤ max c_K 2 := le_max_right _ _
  have hCtot_pos : 0 < C_tot := by dsimp only [C_tot, C_logK]; positivity
  have hCtot_ge1 : 1 ≤ C_tot := by
    calc (1 : ℝ) ≤ 16 * 2 * (8 * 2 + 5) := by norm_num
      _ ≤ 16 * max c_K 2 * (8 * max c_K 2 + 5) := by gcongr
  have hKthr_pos : 0 < K_thresh := by dsimp only [K_thresh]; positivity
  refine ⟨hKthr_pos, hCtot_pos, fun {ε} hε0 hε1 ↦ ?_⟩
  obtain ⟨hLtot_069, hB2, h2B_ub, h4B_ub⟩ :=
    log_KN_bounds_aux hH hS hA hHSA hδ0 hδ1 hε0 hε1 hκ1 hκ_le
  set B : ℝ := max c_K 2 * (H : ℝ) ^ 3 * κ * (SCard : ℝ) * (ACard : ℝ) / ε ^ 2
  set W : ℝ := max M (max (4 * B * Real.log (4 * B)) (2 * B * Real.log (2 * (H : ℝ) / δ)))
  set K : ℕ := ⌈W⌉₊
  set N : ℕ := ⌈R_N * √(K : ℝ)⌉₊
  have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε0
  have hB_pos : 0 < B := by linarith only [hB2]
  have hlog4B_gt2 : 2 < Real.log (4 * B) := by
    have hlog8 : 2 < Real.log 8 := by
      rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]
      norm_num; linarith only [Real.log_two_gt_d9]
    exact hlog8.trans_le (Real.log_le_log (by norm_num) (by linarith only [hB2]))
  have hW_ge_M : M ≤ W := le_max_left _ _
  have hW_ge_4B : 4 * B * Real.log (4 * B) ≤ W := (le_max_left _ _).trans (le_max_right _ _)
  have hW_ge_2B : 2 * B * Real.log (2 * (H : ℝ) / δ) ≤ W :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hW2 : 2 ≤ W := hM2.trans hW_ge_M
  have hWK : W ≤ (K : ℝ) := Nat.le_ceil W
  have hK_lt_2W : (K : ℝ) < 2 * W :=
    (Nat.ceil_lt_add_one (by linarith only [hW2])).trans_le (by linarith only [hW2])
  have hK1 : 1 ≤ K := Nat.ceil_pos.mpr (by linarith only [hW2])
  have hN1 : 1 ≤ N :=
    Nat.ceil_pos.mpr (mul_pos hRN_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hK1)))
  have hN_lb : c_N * √((H : ℝ) ^ 9 * (SCard : ℝ) ^ 7 * (ACard : ℝ) ^ 7 * (K : ℝ)) * L0 ≤
      (N : ℝ) := by
    rw [Real.sqrt_mul (by positivity) _,
      show c_N * (√((H : ℝ) ^ 9 * (SCard : ℝ) ^ 7 * (ACard : ℝ) ^ 7) * √(K : ℝ)) * L0 =
        R_N * √(K : ℝ) by dsimp only [R_N]; ring]
    exact Nat.le_ceil _
  have hNH_lt_K : (N * H : ℝ) < (K : ℝ) := by
    have hN_lt : (N : ℝ) < R_N * √(K : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2H : 2 * (H : ℝ) ≤ (K : ℝ) := (le_max_left _ _).trans (hW_ge_M.trans hWK)
    have h2RN : 2 * R_N * (H : ℝ) ≤ √(K : ℝ) :=
      Real.le_sqrt_of_sq_le ((le_max_right _ _).trans (hW_ge_M.trans hWK))
    have hmul_sqrt : R_N * (H : ℝ) * √(K : ℝ) ≤ (K : ℝ) / 2 := by
      have h1 := mul_le_mul_of_nonneg_right h2RN (Real.sqrt_nonneg (K : ℝ))
      rw [Real.mul_self_sqrt (Nat.cast_nonneg K)] at h1; linarith only [h1]
    have hNH_r : (N : ℝ) * (H : ℝ) < R_N * (H : ℝ) * √(K : ℝ) + (H : ℝ) := by
      calc (N : ℝ) * (H : ℝ) < (R_N * √(K : ℝ) + 1) * (H : ℝ) :=
            mul_lt_mul_of_pos_right hN_lt (by linarith only [hH1])
        _ = R_N * (H : ℝ) * √(K : ℝ) + (H : ℝ) := by ring
    linarith only [hNH_r, hmul_sqrt, h2H]
  have hNH_le_K : N * H ≤ K := (by exact_mod_cast hNH_lt_K : N * H < K).le
  have hNKH : N ≤ K * H :=
    (Nat.le_mul_of_pos_right N hH).trans (hNH_le_K.trans (Nat.le_mul_of_pos_right K hH))
  have htot_le : algMainTotalEpisodes K N H ≤ 2 * K := by
    rw [algMainTotalEpisodes_apply]; omega
  have hK_lb : c_K * (H : ℝ) ^ 3 * κ * (SCard : ℝ) * (ACard : ℝ) *
      Real.log ((K * H : ℝ) / δ) / ε ^ 2 ≤ (K : ℝ) := by
    have hK_ge_B : B * Real.log ((K * H : ℝ) / δ) ≤ (K : ℝ) := by
      have harg_lt : (K * H : ℝ) / δ < W * (2 * (H : ℝ) / δ) := by
        rw [show W * (2 * (H : ℝ) / δ) = (2 * W * (H : ℝ)) / δ by ring]
        exact div_lt_div_of_pos_right
          (mul_lt_mul_of_pos_right hK_lt_2W (by linarith only [hH1])) hδ0
      have hlog_split : Real.log ((K * H : ℝ) / δ) ≤ Real.log W + Real.log (2 * (H : ℝ) / δ) := by
        refine (Real.log_le_log (div_pos (by positivity) hδ0) harg_lt.le).trans_eq ?_
        exact Real.log_mul (by linarith only [hW2]) (div_pos (by linarith only [hH1]) hδ0).ne'
      set t : ℝ := W / (4 * B)
      have ht_gt2 : 2 < t := by
        dsimp only [t]; rw [lt_div_iff₀ (by positivity)]
        have h8B : 2 * (4 * B) < 4 * B * Real.log (4 * B) := by
          calc 2 * (4 * B) = (4 * B) * 2 := by ring
            _ < (4 * B) * Real.log (4 * B) := mul_lt_mul_of_pos_left hlog4B_gt2 (by positivity)
        exact h8B.trans_le hW_ge_4B
      have hlog_4B_t : Real.log (4 * B) ≤ t := by
        dsimp only [t]; rw [le_div_iff₀ (by positivity)]; linarith only [hW_ge_4B]
      have hlog_t : Real.log t ≤ t := by
        linarith only [Real.log_le_sub_one_of_pos (by linarith only [ht_gt2] : 0 < t)]
      have hlogW : Real.log W ≤ W / (2 * B) := by
        have hW_eq : W = (4 * B) * t := by dsimp only [t]; field_simp [hB_pos.ne']
        conv_lhs => rw [hW_eq, Real.log_mul (by positivity) (by linarith only [ht_gt2])]
        have ht2 : 2 * t = W / (2 * B) := by dsimp only [t]; ring
        linarith only [hlog_4B_t, hlog_t, ht2]
      have hB_W1 : B * Real.log W ≤ W / 2 :=
        (mul_le_mul_of_nonneg_left hlogW hB_pos.le).trans_eq (by field_simp [hB_pos.ne'])
      have hB_W2 : B * Real.log (2 * (H : ℝ) / δ) ≤ W / 2 := by linarith only [hW_ge_2B]
      have hB_log : B * Real.log ((K * H : ℝ) / δ) ≤
          B * Real.log W + B * Real.log (2 * (H : ℝ) / δ) :=
        (mul_le_mul_of_nonneg_left hlog_split hB_pos.le).trans_eq (by ring)
      linarith only [hB_log, hB_W1, hB_W2, hWK]
    have hlogKH_nn : 0 ≤ Real.log ((K * H : ℝ) / δ) := Real.log_nonneg (by
      rw [one_le_div hδ0]
      have : (1 : ℝ) ≤ (K : ℝ) * (H : ℝ) := by exact_mod_cast Nat.mul_pos hK1 hH
      linarith only [this, hδ1])
    have hcmp : c_K * (H : ℝ) ^ 3 * κ * (SCard : ℝ) * (ACard : ℝ) *
        Real.log ((K * H : ℝ) / δ) / ε ^ 2 ≤ B * Real.log ((K * H : ℝ) / δ) := by
      rw [show B * Real.log ((K * H : ℝ) / δ) =
          max c_K 2 * (H : ℝ) ^ 3 * κ * (SCard : ℝ) * (ACard : ℝ) *
            Real.log ((K * H : ℝ) / δ) / ε ^ 2 by dsimp only [B]; ring]
      gcongr; exact le_max_left _ _
    exact hcmp.trans hK_ge_B
  let L_tot : ℝ := Real.log ((H * SCard * ACard : ℝ) / (δ * ε))
  let T_rhs : ℝ := C_tot * (H : ℝ) ^ 3 * κ * (SCard : ℝ) * (ACard : ℝ) * L_tot / ε ^ 2
  have h1_4 : 4 * B * Real.log (4 * B) ≤ T_rhs / 4 :=
    h4B_ub.trans_eq (by dsimp only [T_rhs, C_tot, C_logK, L_tot]; ring)
  have h2_4 : 2 * B * Real.log (2 * (H : ℝ) / δ) ≤ T_rhs / 4 :=
    h2B_ub.trans_eq (by dsimp only [T_rhs, C_tot, C_logK, L_tot]; ring)
  have hW_max4 : W ≤ max M (T_rhs / 4) := max_le (le_max_left _ _)
    (max_le (h1_4.trans (le_max_right _ _)) (h2_4.trans (le_max_right _ _)))
  have hmax4 : 4 * max M (T_rhs / 4) ≤ max (4 * M) T_rhs := by
    by_cases h : M ≤ T_rhs / 4
    · rw [max_eq_right h]; exact le_max_of_le_right (by ring_nf; exact le_rfl)
    · rw [max_eq_left (le_of_not_ge h)]; exact le_max_left _ _
  have hW_ub : 4 * W ≤ max (4 * M) T_rhs :=
    (mul_le_mul_of_nonneg_left hW_max4 (by norm_num)).trans hmax4
  have htot_4W : (algMainTotalEpisodes K N H : ℝ) ≤ 4 * W := by
    have h2K : (algMainTotalEpisodes K N H : ℝ) ≤ 2 * (K : ℝ) := by exact_mod_cast htot_le
    linarith only [h2K, hK_lt_2W]
  have h4M_div : 4 * M ≤ 4 * M / 0.69 := by
    have hM_nn : 0 ≤ 4 * M := by linarith only [hM2]
    calc 4 * M = (4 * M) * 1 := (mul_one _).symm
      _ ≤ (4 * M) * (1 / 0.69) := mul_le_mul_of_nonneg_left (by norm_num) hM_nn
      _ = 4 * M / 0.69 := by ring
  have htot_max : (algMainTotalEpisodes K N H : ℝ) ≤ max K_thresh T_rhs :=
    htot_4W.trans (hW_ub.trans (max_le_max_right _ (h4M_div.trans (le_max_right _ _))))
  refine ⟨K, N, hK1, hN1, hNKH, htot_le, hK_lb, hN_lb, htot_max, fun hsmall ↦ ?_⟩
  have hM1 : 4 * M / 0.69 * ε ^ 2 ≤ K_thresh * ε ^ 2 :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) hε2_pos.le
  have hM2' : 4 * M / 0.69 ≤ 1 / ε ^ 2 :=
    (le_div_iff₀ hε2_pos).mpr (hM1.trans (by rw [mul_comm]; exact hsmall))
  have h4M_069 : 4 * M ≤ 0.69 / ε ^ 2 := by
    have := mul_le_mul_of_nonneg_right hM2' (by norm_num : (0 : ℝ) ≤ 0.69)
    calc 4 * M = (4 * M / 0.69) * 0.69 := by ring
      _ ≤ (1 / ε ^ 2) * 0.69 := this
      _ = 0.69 / ε ^ 2 := by ring
  have hH3 : (1 : ℝ) ≤ (H : ℝ) ^ 3 := one_le_pow₀ hH1
  have h1_prod : 1 ≤ C_tot * (H : ℝ) ^ 3 * κ * (SCard : ℝ) * (ACard : ℝ) := by
    calc (1 : ℝ) = 1 * 1 * 1 * 1 * 1 := by norm_num
      _ ≤ C_tot * (H : ℝ) ^ 3 * κ * (SCard : ℝ) * (ACard : ℝ) := by gcongr
  have h069_T : 0.69 / ε ^ 2 ≤ T_rhs := by
    calc 0.69 / ε ^ 2 = 1 * 0.69 / ε ^ 2 := by ring
      _ ≤ (C_tot * (H : ℝ) ^ 3 * κ * (SCard : ℝ) * (ACard : ℝ)) * L_tot / ε ^ 2 := by gcongr
      _ = T_rhs := rfl
  exact htot_4W.trans (hW_ub.trans (max_le (h4M_069.trans h069_T) le_rfl))

end Helpers

/-! ### 3. Main regret theorems (`thm:main`, `thm:main-single`, `thm:main-RFE`) -/

section MainTheorems

/-- **Polynomial reward-agnostic end-to-end regret guarantee (`thm:main`)**: for any fixed
polynomial family of `m_reward ≤ c_m * (H |S| |A|)^p` unit rewards `r i ∈ [0, 1]`, under
`K ≥ c_K H^3 |S| |A| log(KH/δ) / ε^2` and `KH ≥ N ≥ c_N √(H^9 |S|^7 |A|^7 K) log(HSA/δ)`,
Algorithm 1 (`alg:main`) with `δ₀ = δ / (3 * m_reward)` and `cb = 10, κ = 1` achieves
`V^⋆(ρ) - V^{π̂}(ρ) ≤ ε` simultaneously for all `i : Fin m_reward` with probability `≥ 1 - δ`. -/
theorem thm_main {c_m : ℝ} (p : ℕ) (hc_m : 0 < c_m) :
    ∃ c_xi c_K c_N : ℝ, 16 ≤ c_xi ∧ 0 < c_K ∧ 0 < c_N ∧
      ∀ {H K N m_reward : ℕ} {S A : Type*} [Fintype S] [Fintype A]
        [DecidableEq S] [DecidableEq A] [Nonempty S] [Nonempty A]
        [MeasurableSpace S] [MeasurableSingletonClass S]
        [MeasurableSpace A] [MeasurableSingletonClass A]
        (P : Fin H → S → A → PMF S) (ρ : PMF S) (r : Fin m_reward → Fin H → S → A → ℝ)
        {δ ε : ℝ},
        1 ≤ H → 1 ≤ K → 1 ≤ N → N ≤ K * H →
        0 < δ → δ < 1 → 0 < ε → ε < 1 →
        1 ≤ m_reward →
        (m_reward : ℝ) ≤ c_m * ((H * Fintype.card S * Fintype.card A : ℕ) : ℝ) ^ p →
        (∀ i h s a, 0 ≤ r i h s a ∧ r i h s a ≤ 1) →
        c_K * (H : ℝ) ^ 3 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) *
          Real.log ((K * H : ℝ) / δ) / ε ^ 2 ≤ (K : ℝ) →
        c_N * √((H : ℝ) ^ 9 * (Fintype.card S : ℝ) ^ 7 * (Fintype.card A : ℝ) ^ 7 * (K : ℝ)) *
          Real.log ((H * Fintype.card S * Fintype.card A : ℝ) / δ) ≤ (N : ℝ) →
        let δ₀ := δ / (3 * (m_reward : ℝ))
        let ξ := c_xi * (H : ℝ) ^ 3 * (Fintype.card S : ℝ) ^ 3 * (Fintype.card A : ℝ) ^ 3 *
          Real.log ((H * Fintype.card S * Fintype.card A : ℝ) / δ₀)
        ((algMainStageOnePMF P ρ K N ξ).toMeasure).real {ω | ¬ ∀ i : Fin m_reward,
          policyVInitial P (r i) (detToMarkovPolicy (optDetPolicy P (r i))) ρ -
            detPolicyVInitial P (r i) (algMainPolicy ξ δ₀ 10 1 ω.1 ω.2 (r i)) ρ ≤ ε} ≤
          δ := by
  obtain ⟨CK0, CN0, hCK0, hCN0, hreg⟩ :=
    stageTwo_singleReward_regret_of_good (cb := 10) (c_xi := 200000) (by norm_num) (by norm_num)
  let C_log : ℝ := 2 * max (3 * c_m) 2 + (p : ℝ) + 1
  have hC_log_pos : 0 < C_log := by
    have : 2 ≤ max (3 * c_m) 2 := le_max_right _ _
    dsimp only [C_log]; positivity
  refine ⟨200000, C_log * CK0, max 2 (C_log * CN0), by norm_num, by positivity, by positivity, ?_⟩
  intro H K N m_reward S A _ _ _ _ _ _ _ _ _ _ P ρ r δ ε hH hK hN hNKH hδ0 hδ1 hε0 hε1
    hm1 hm_ub hr hK_thr hN_thr δ₀ ξ
  by_cases hHSA : 2 ≤ H * Fintype.card S * Fintype.card A
  · have hm_pos : (0 : ℝ) < m_reward := Nat.cast_pos.mpr hm1
    have hm1_r : (1 : ℝ) ≤ m_reward := Nat.one_le_cast.mpr hm1
    have hδ₀0 : 0 < δ₀ := by dsimp only [δ₀]; positivity
    have hδ₀1 : δ₀ < 1 := by dsimp only [δ₀]; rw [div_lt_one (by positivity)]; linarith
    obtain ⟨hKH2, hHSA_KH, hlogHSA_pos, _⟩ :=
      KH_ge_of_N_thresh hH hK hNKH hHSA hδ0 hδ1 (le_max_left _ _) hN_thr
    have hK_thr0 : CK0 * (H : ℝ) ^ 3 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) *
        Real.log ((K * H : ℝ) / δ₀) / ε ^ 2 ≤ (K : ℝ) := by
      have hlog := log_div_three_mul_le hc_m hHSA
        (by exact_mod_cast hHSA_KH : ((H * Fintype.card S * Fintype.card A : ℕ) : ℝ) ≤ (K * H : ℝ))
        hδ0 hδ1 hm1 (by simpa only [Nat.cast_mul] using hm_ub)
      have hK_ub : C_log * CK0 * ((H : ℝ) ^ 3 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ)) *
          Real.log ((K * H : ℝ) / δ) / ε ^ 2 ≤ (K : ℝ) := by
        calc C_log * CK0 * ((H : ℝ) ^ 3 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ)) *
              Real.log ((K * H : ℝ) / δ) / ε ^ 2
            = (C_log * CK0) * (H : ℝ) ^ 3 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) *
              Real.log ((K * H : ℝ) / δ) / ε ^ 2 := by ring
          _ ≤ (K : ℝ) := hK_thr
      calc CK0 * (H : ℝ) ^ 3 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) *
            Real.log ((K * H : ℝ) / δ₀) / ε ^ 2
          = CK0 * ((H : ℝ) ^ 3 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ)) *
            Real.log ((K * H : ℝ) / δ₀) / ε ^ 2 := by ring
        _ ≤ (K : ℝ) := scale_K_thresh_of_log (δ₀ := δ₀)
            ((H : ℝ) ^ 3 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ))
            hCK0.le (by positivity) hε0 hlog hK_ub
    have hN_thr0 : CN0 * √((H : ℝ) ^ 9 * (Fintype.card S : ℝ) ^ 7 *
          (Fintype.card A : ℝ) ^ 7 * (K : ℝ)) *
        Real.log ((H * Fintype.card S * Fintype.card A : ℝ) / δ₀) ≤ (N : ℝ) := by
      have hlog := log_div_three_mul_le hc_m hHSA (by push_cast; exact le_rfl) hδ0 hδ1 hm1 hm_ub
      exact scale_N_thresh_of_log hCN0.le (Real.sqrt_nonneg _) (le_max_right _ _)
        hlogHSA_pos.le hlog hN_thr
    have hξ_nn : 0 ≤ ξ := xi_nonneg_of_params hHSA hδ₀0 hδ₀1 (by norm_num) rfl
    let Good₁ : StageOneOneData H N S A → Prop := StageOneOneGood (K := K) P ρ ξ
    let Good₂ : StageOneOneData H N S A →
        (Fin K → (Fin (H + 1) → S) × (Fin H → A)) → Prop := fun data1 trajs ↦
      let Nhat := stageOneTwoSampleBound K N ξ δ₀ data1
      (∀ h s a, Nhat h s a ≤ stageOneTwoVisitCount trajs h s a) ∧
      ∀ i : Fin m_reward, SingleRewardOfflineGood (stageTwoSubsampledKernel Nhat trajs)
        Nhat (r i) P 10 (Real.log ((K * H : ℝ) / δ₀))
    have hA : ((stageOneOnePMF P ρ K N ξ).toMeasure).real {data1 | ¬ Good₁ data1} ≤ δ₀ :=
      lemma_occupancy_explicit P ρ (le_refl 200000) hH hK hN hNKH hδ₀0 hδ₀1 rfl
    have hB : ∀ data1, Good₁ data1 →
        ((pmfPi fun _ : Fin K ↦
            mixEpisodePMF P ρ (stageOneTwoBehaviorPolicy K ξ data1)).toMeasure).real
          {trajs | ¬ Good₂ data1 trajs} ≤ δ₀ + (m_reward : ℝ) * δ₀ := fun data1 h1 ↦ by
      obtain ⟨hm, hAct, hKH12, _⟩ :=
        stageOneTwoSampleBound_schedule_spec hH hN hξ_nn hδ₀0 hδ₀1 K data1
      let Nhat := stageOneTwoSampleBound K N ξ δ₀ data1
      have hvisit_le := measureReal_stageOneTwoVisitCount_lt_le (K := K) hHSA hδ₀0 hδ₀1 P ρ
        (fun h π s a ↦ (h1.1 h π s a).1)
      let BadI : Fin m_reward → Set (Fin H → S → A → Fin K → S) := fun i ↦
        {Z | ¬ SingleRewardOfflineGood (tapeEmpiricalKernel Nhat hm Z) Nhat (r i) P 10
          (Real.log ((K * H : ℝ) / δ₀))}
      have hcov : {Z | ¬ ∀ i : Fin m_reward, SingleRewardOfflineGood
            (tapeEmpiricalKernel Nhat hm Z) Nhat (r i) P 10 (Real.log ((K * H : ℝ) / δ₀))} ⊆
          ⋃ i ∈ (Finset.univ : Finset (Fin m_reward)), BadI i := fun Z hZ ↦ by
        simp only [Set.mem_ofPred_eq, not_forall] at hZ
        obtain ⟨i, hi⟩ := hZ
        exact Set.mem_biUnion (Finset.mem_univ i) hi
      have htape_le : (transitionTapeMeasure (K := K) P).real
          {Z | ¬ ∀ i : Fin m_reward, SingleRewardOfflineGood (tapeEmpiricalKernel Nhat hm Z)
            Nhat (r i) P 10 (Real.log ((K * H : ℝ) / δ₀))} ≤ (m_reward : ℝ) * δ₀ := by
        calc (transitionTapeMeasure (K := K) P).real _
            ≤ (transitionTapeMeasure (K := K) P).real (⋃ i ∈ Finset.univ, BadI i) :=
              measureReal_mono hcov (measure_ne_top _ _)
          _ ≤ ∑ i ∈ (Finset.univ : Finset (Fin m_reward)),
                (transitionTapeMeasure (K := K) P).real (BadI i) :=
              measureReal_biUnion_finset_le _ _
          _ ≤ ∑ _i ∈ (Finset.univ : Finset (Fin m_reward)), δ₀ := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              have hi := measureReal_singleReward_pessimism_and_variance_le
                hH hK hδ₀0 hδ₀1 hm hAct hKH12 le_rfl (hr i) P
              refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) hi
              intro Z hZ hconcZ
              exact (Set.mem_ofPred_eq.mp hZ) ((SingleRewardOfflineGood_iff _ _ _ _ _ _).mpr hconcZ)
          _ = (m_reward : ℝ) * δ₀ := by simp [Finset.sum_const, nsmul_eq_mul]
      exact measureReal_stageTwoSubsampled_bad_le P ρ (stageOneTwoBehaviorPolicy K ξ data1) hm
        (fun Phat ↦ ∀ i : Fin m_reward, SingleRewardOfflineGood Phat Nhat (r i) P 10
          (Real.log ((K * H : ℝ) / δ₀))) hvisit_le htape_le
    have hpair := pmf_bind_pair_bad_le (stageOneOnePMF P ρ K N ξ)
      (fun data1 ↦ pmfPi fun _ : Fin K ↦
        mixEpisodePMF P ρ (stageOneTwoBehaviorPolicy K ξ data1))
      (GoodA := Good₁) (GoodB := Good₂) (by positivity) hA hB
    rw [← algMainStageOnePMF_def] at hpair
    have hsum_δ : δ₀ + (δ₀ + (m_reward : ℝ) * δ₀) ≤ δ := by
      have hmul : (2 + (m_reward : ℝ)) * δ₀ ≤ (3 * (m_reward : ℝ)) * δ₀ :=
        mul_le_mul_of_nonneg_right (by linarith) hδ₀0.le
      have heq2 : (3 * (m_reward : ℝ)) * δ₀ = δ := by dsimp only [δ₀]; field_simp [hm_pos.ne']
      linarith
    refine (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _)).trans (hpair.trans hsum_δ)
    rintro ⟨h1, hvisit, hgood⟩
    apply hω; intro i
    have hPhat := stageTwoSubsampledKernel_valid hvisit
    have hnear := (stageOneTwoBehaviorPolicy_near_optimal hK hH hN hξ_nn ω.1
      (optDetPolicy P (r i))).2
    obtain ⟨hpess, hvar⟩ := (SingleRewardOfflineGood_iff _ _ _ _ _ _).mp (hgood i)
    rw [stageOneTwoSampleBound_def] at hPhat hpess hvar
    have hreg_ω := hreg hH hK hN hNKH hHSA hδ₀0 hδ₀1 hε0 hε1 rfl hK_thr0 hN_thr0 (hr i)
      (stageOneTwoMeanOcc_nonneg K ξ ω.1) hnear
      (fun h s a ↦ (h1.1 h (optDetPolicy P (r i)) s a).1)
      (fun h s a ↦ (h1.1 h (optDetPolicy P (r i)) s a).2)
      (fun h ↦ h1.2 h (optDetPolicy P (r i))) hPhat hpess hvar
    simpa only [algMainPolicy_def, stageOneTwoSampleBound_def, mul_one] using hreg_ω
  · have hS : 1 ≤ Fintype.card S := Fintype.card_pos
    have hA : 1 ≤ Fintype.card A := Fintype.card_pos
    have hprod1 : H * Fintype.card S * Fintype.card A = 1 := by
      have hpos : 1 ≤ H * Fintype.card S * Fintype.card A :=
        Nat.mul_pos (Nat.mul_pos hH hS) hA
      omega
    have hA1 : Fintype.card A = 1 := Nat.eq_one_of_mul_eq_one_left hprod1
    let _ : Subsingleton A := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have hempty : {ω : StageOneOneData H N S A × (Fin K → (Fin (H + 1) → S) × (Fin H → A)) |
        ¬ ∀ i : Fin m_reward,
          policyVInitial P (r i) (detToMarkovPolicy (optDetPolicy P (r i))) ρ -
            detPolicyVInitial P (r i) (algMainPolicy ξ δ₀ 10 1 ω.1 ω.2 (r i)) ρ ≤ ε} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
      intro i
      rw [Subsingleton.elim (algMainPolicy ξ δ₀ 10 1 ω.1 ω.2 (r i)) (optDetPolicy P (r i)),
        detPolicyVInitial_def, sub_self]
      exact hε0.le
    rw [hempty, measureReal_empty]
    exact hδ0.le

/-- **Single-reward end-to-end regret guarantee (`thm:main-single`)**: for any single fixed
reward `r ∈ [0, 1]`, under sample thresholds `K ≥ c_K H^3 |S| |A| log(KH/δ) / ε^2` and
`KH ≥ N ≥ c_N √(H^9 |S|^7 |A|^7 K) log(HSA/δ)`, Algorithm 1 (`alg:main`) with `δ₀ = δ / 3`
and `cb = 10, κ = 1` achieves `V^⋆(ρ) - V^{π̂}(ρ) ≤ ε` with probability at least `1 - δ`. -/
theorem thm_main_single :
    ∃ c_xi c_K c_N : ℝ, 16 ≤ c_xi ∧ 0 < c_K ∧ 0 < c_N ∧
      ∀ {H K N : ℕ} {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
        [Nonempty S] [Nonempty A] [MeasurableSpace S] [MeasurableSingletonClass S]
        [MeasurableSpace A] [MeasurableSingletonClass A]
        (P : Fin H → S → A → PMF S) (ρ : PMF S) (r : Fin H → S → A → ℝ) {δ ε : ℝ},
        1 ≤ H → 1 ≤ K → 1 ≤ N → N ≤ K * H →
        0 < δ → δ < 1 → 0 < ε → ε < 1 →
        (∀ h s a, 0 ≤ r h s a ∧ r h s a ≤ 1) →
        c_K * (H : ℝ) ^ 3 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) *
          Real.log ((K * H : ℝ) / δ) / ε ^ 2 ≤ (K : ℝ) →
        c_N * √((H : ℝ) ^ 9 * (Fintype.card S : ℝ) ^ 7 * (Fintype.card A : ℝ) ^ 7 * (K : ℝ)) *
          Real.log ((H * Fintype.card S * Fintype.card A : ℝ) / δ) ≤ (N : ℝ) →
        let δ₀ := δ / 3
        let ξ := c_xi * (H : ℝ) ^ 3 * (Fintype.card S : ℝ) ^ 3 * (Fintype.card A : ℝ) ^ 3 *
          Real.log ((H * Fintype.card S * Fintype.card A : ℝ) / δ₀)
        ((algMainStageOnePMF P ρ K N ξ).toMeasure).real {ω | ¬ (
          policyVInitial P r (detToMarkovPolicy (optDetPolicy P r)) ρ -
            detPolicyVInitial P r (algMainPolicy ξ δ₀ 10 1 ω.1 ω.2 r) ρ ≤ ε)} ≤ δ := by
  obtain ⟨c_xi, c_K, c_N, hc_xi, hc_K, hc_N, hmain⟩ := thm_main (c_m := 1) 0 (by norm_num)
  refine ⟨c_xi, c_K, c_N, hc_xi, hc_K, hc_N, ?_⟩
  intro H K N S A _ _ _ _ _ _ _ _ _ _ P ρ r δ ε hH hK hN hNKH hδ0 hδ1 hε0 hε1 hr
    hK_thr hN_thr δ₀ ξ
  have hm := hmain P ρ (fun _ : Fin 1 ↦ r) hH hK hN hNKH hδ0 hδ1 hε0 hε1 le_rfl
    (by simp) (fun _ ↦ hr) hK_thr hN_thr
  have hδ_eq : δ / (3 * ((1 : ℕ) : ℝ)) = δ₀ := by dsimp [δ₀]; simp
  simpa only [hδ_eq, forall_const] using hm

/-- **Reward-free end-to-end regret guarantee (`thm:main-RFE`)**: under sample thresholds
`K ≥ c_K H^3 |S|^2 |A| log(KH/δ) / ε^2` and `KH ≥ N ≥ c_N √(H^9 |S|^7 |A|^7 K) log(HSA/δ)`,
Algorithm 1 (`alg:main`) with `δ₀ = δ / 3` and `cb = 64, κ = |S|` achieves
`V^⋆(ρ) - V^{π̂}(ρ) ≤ ε` simultaneously for ALL unit reward functions `r ∈ [0, 1]` with
probability at least `1 - δ`. -/
theorem thm_main_RFE :
    ∃ c_xi c_K c_N : ℝ, 16 ≤ c_xi ∧ 0 < c_K ∧ 0 < c_N ∧
      ∀ {H K N : ℕ} {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
        [Nonempty S] [Nonempty A] [MeasurableSpace S] [MeasurableSingletonClass S]
        [MeasurableSpace A] [MeasurableSingletonClass A]
        (P : Fin H → S → A → PMF S) (ρ : PMF S) {δ ε : ℝ},
        1 ≤ H → 1 ≤ K → 1 ≤ N → N ≤ K * H →
        0 < δ → δ < 1 → 0 < ε → ε < 1 →
        c_K * (H : ℝ) ^ 3 * (Fintype.card S : ℝ) ^ 2 * (Fintype.card A : ℝ) *
          Real.log ((K * H : ℝ) / δ) / ε ^ 2 ≤ (K : ℝ) →
        c_N * √((H : ℝ) ^ 9 * (Fintype.card S : ℝ) ^ 7 * (Fintype.card A : ℝ) ^ 7 * (K : ℝ)) *
          Real.log ((H * Fintype.card S * Fintype.card A : ℝ) / δ) ≤ (N : ℝ) →
        let δ₀ := δ / 3
        let ξ := c_xi * (H : ℝ) ^ 3 * (Fintype.card S : ℝ) ^ 3 * (Fintype.card A : ℝ) ^ 3 *
          Real.log ((H * Fintype.card S * Fintype.card A : ℝ) / δ₀)
        ((algMainStageOnePMF P ρ K N ξ).toMeasure).real {ω | ¬ ∀ r : Fin H → S → A → ℝ,
          (∀ h s a, 0 ≤ r h s a ∧ r h s a ≤ 1) →
          policyVInitial P r (detToMarkovPolicy (optDetPolicy P r)) ρ -
            detPolicyVInitial P r (algMainPolicy ξ δ₀ 64 (Fintype.card S : ℝ) ω.1 ω.2 r) ρ ≤
              ε} ≤ δ := by
  obtain ⟨CK0, CN0, hCK0, hCN0, hreg⟩ :=
    stageTwo_rewardFree_regret_of_good (cb := 64) (c_xi := 200000) (by norm_num) (by norm_num)
  refine ⟨200000, 3 * CK0, max 2 (3 * CN0), by norm_num, by positivity, by positivity, ?_⟩
  intro H K N S A _ _ _ _ _ _ _ _ _ _ P ρ δ ε hH hK hN hNKH hδ0 hδ1 hε0 hε1
    hK_thr hN_thr δ₀ ξ
  by_cases hHSA : 2 ≤ H * Fintype.card S * Fintype.card A
  · have hδ₀0 : 0 < δ₀ := by dsimp only [δ₀]; positivity
    have hδ₀1 : δ₀ < 1 := by dsimp only [δ₀]; linarith
    obtain ⟨hKH2, _, hlogHSA_pos, _⟩ :=
      KH_ge_of_N_thresh hH hK hNKH hHSA hδ0 hδ1 (le_max_left _ _) hN_thr
    have hK_thr0 : CK0 * (H : ℝ) ^ 3 * (Fintype.card S : ℝ) ^ 2 * (Fintype.card A : ℝ) *
        Real.log ((K * H : ℝ) / δ₀) / ε ^ 2 ≤ (K : ℝ) := by
      have hK_ub : (3 : ℝ) * CK0 *
          ((H : ℝ) ^ 3 * (Fintype.card S : ℝ) ^ 2 * (Fintype.card A : ℝ)) *
          Real.log ((K * H : ℝ) / δ) / ε ^ 2 ≤ (K : ℝ) := by
        calc (3 : ℝ) * CK0 * ((H : ℝ) ^ 3 * (Fintype.card S : ℝ) ^ 2 * (Fintype.card A : ℝ)) *
              Real.log ((K * H : ℝ) / δ) / ε ^ 2
            = (3 * CK0) * (H : ℝ) ^ 3 * (Fintype.card S : ℝ) ^ 2 * (Fintype.card A : ℝ) *
              Real.log ((K * H : ℝ) / δ) / ε ^ 2 := by ring
          _ ≤ (K : ℝ) := hK_thr
      calc CK0 * (H : ℝ) ^ 3 * (Fintype.card S : ℝ) ^ 2 * (Fintype.card A : ℝ) *
            Real.log ((K * H : ℝ) / δ₀) / ε ^ 2
          = CK0 * ((H : ℝ) ^ 3 * (Fintype.card S : ℝ) ^ 2 * (Fintype.card A : ℝ)) *
            Real.log ((K * H : ℝ) / δ₀) / ε ^ 2 := by ring
        _ ≤ (K : ℝ) := scale_K_thresh_of_log (δ₀ := δ₀)
            ((H : ℝ) ^ 3 * (Fintype.card S : ℝ) ^ 2 * (Fintype.card A : ℝ))
            hCK0.le (by positivity) hε0
            (log_div_three_le (by exact_mod_cast hKH2 : (2 : ℝ) ≤ (K * H : ℝ)) hδ0 hδ1) hK_ub
    have hN_thr0 : CN0 * √((H : ℝ) ^ 9 * (Fintype.card S : ℝ) ^ 7 *
          (Fintype.card A : ℝ) ^ 7 * (K : ℝ)) *
        Real.log ((H * Fintype.card S * Fintype.card A : ℝ) / δ₀) ≤ (N : ℝ) :=
      scale_N_thresh_of_log hCN0.le (Real.sqrt_nonneg _) (le_max_right _ _) hlogHSA_pos.le
        (log_div_three_le (by exact_mod_cast hHSA :
          (2 : ℝ) ≤ (H * Fintype.card S * Fintype.card A : ℝ)) hδ0 hδ1) hN_thr
    have hξ_nn : 0 ≤ ξ := xi_nonneg_of_params hHSA hδ₀0 hδ₀1 (by norm_num) rfl
    let Good₁ : StageOneOneData H N S A → Prop := StageOneOneGood (K := K) P ρ ξ
    let Good₂ : StageOneOneData H N S A →
        (Fin K → (Fin (H + 1) → S) × (Fin H → A)) → Prop := fun data1 trajs ↦
      let Nhat := stageOneTwoSampleBound K N ξ δ₀ data1
      (∀ h s a, Nhat h s a ≤ stageOneTwoVisitCount trajs h s a) ∧
      RewardFreeOfflineGood (stageTwoSubsampledKernel Nhat trajs) Nhat P 64
        (Real.log ((K * H : ℝ) / δ₀))
    have hA : ((stageOneOnePMF P ρ K N ξ).toMeasure).real {data1 | ¬ Good₁ data1} ≤ δ₀ :=
      lemma_occupancy_explicit P ρ (le_refl 200000) hH hK hN hNKH hδ₀0 hδ₀1 rfl
    have hB : ∀ data1, Good₁ data1 →
        ((pmfPi fun _ : Fin K ↦
            mixEpisodePMF P ρ (stageOneTwoBehaviorPolicy K ξ data1)).toMeasure).real
          {trajs | ¬ Good₂ data1 trajs} ≤ 2 * δ₀ := fun data1 h1 ↦
      measureReal_stageTwoSubsampled_rewardFree_of_stageOneOne_le hH hK hN hHSA hξ_nn hδ₀0 hδ₀1
        le_rfl P ρ (fun h π s a ↦ (h1.1 h π s a).1)
    have hpair := pmf_bind_pair_bad_le (stageOneOnePMF P ρ K N ξ)
      (fun data1 ↦ pmfPi fun _ : Fin K ↦
        mixEpisodePMF P ρ (stageOneTwoBehaviorPolicy K ξ data1))
      (GoodA := Good₁) (GoodB := Good₂) (by positivity) hA hB
    rw [← algMainStageOnePMF_def] at hpair
    refine (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _)).trans
      (hpair.trans_eq (by dsimp only [δ₀]; ring))
    rintro ⟨h1, hvisit, hgood⟩
    apply hω
    have hPhat := stageTwoSubsampledKernel_valid hvisit
    have hnear : ∀ π : Fin H → S → A,
        (∑ h : Fin H, ∑ s : S, ∑ a : A,
          (1 / ((K : ℝ) * (H : ℝ)) + stageOneOneEmpOcc ξ ω.1 π h s a) /
            (1 / ((K : ℝ) * (H : ℝ)) + stageOneTwoMeanOcc K ξ ω.1 h s a)) ≤
          2 * (H : ℝ) * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) := fun π ↦
      (stageOneTwoBehaviorPolicy_near_optimal hK hH hN hξ_nn ω.1 π).2
    have hgood' := (RewardFreeOfflineGood_iff _ _ _ _ _).mp hgood
    rw [stageOneTwoSampleBound_def] at hPhat hgood'
    have hreg_ω := hreg hH hK hN hNKH hHSA hδ₀0 hδ₀1 hε0 hε1 rfl hK_thr0 hN_thr0
      (stageOneTwoMeanOcc_nonneg K ξ ω.1) hnear (fun π h s a ↦ (h1.1 h π s a).1)
      (fun π h s a ↦ (h1.1 h π s a).2) (fun π h ↦ h1.2 h π) hPhat hgood'
    simpa only [algMainPolicy_def, stageOneTwoSampleBound_def] using hreg_ω
  · have hS : 1 ≤ Fintype.card S := Fintype.card_pos
    have hA : 1 ≤ Fintype.card A := Fintype.card_pos
    have hprod1 : H * Fintype.card S * Fintype.card A = 1 := by
      have hpos : 1 ≤ H * Fintype.card S * Fintype.card A :=
        Nat.mul_pos (Nat.mul_pos hH hS) hA
      omega
    have hA1 : Fintype.card A = 1 := Nat.eq_one_of_mul_eq_one_left hprod1
    let _ : Subsingleton A := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have hempty : {ω : StageOneOneData H N S A × (Fin K → (Fin (H + 1) → S) × (Fin H → A)) |
        ¬ ∀ r : Fin H → S → A → ℝ, (∀ h s a, 0 ≤ r h s a ∧ r h s a ≤ 1) →
          policyVInitial P r (detToMarkovPolicy (optDetPolicy P r)) ρ -
            detPolicyVInitial P r (algMainPolicy ξ δ₀ 64 (Fintype.card S : ℝ) ω.1 ω.2 r) ρ ≤
              ε} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
      intro r _
      rw [Subsingleton.elim (algMainPolicy ξ δ₀ 64 (Fintype.card S : ℝ) ω.1 ω.2 r)
          (optDetPolicy P r), detPolicyVInitial_def, sub_self]
      exact hε0.le
    rw [hempty, measureReal_empty]
    exact hδ0.le

end MainTheorems

/-! ### 4. Sample-complexity corollaries and `[Nontrivial]` witness -/

section SampleComplexityAndWitness

/-- **Reward-agnostic sample complexity (`eq:sample-complexity-implication`)**: for any
polynomial family of `m_reward` rewards, choosing `K` sufficiently large and
`N = ⌈c_N √(H^9 |S|^7 |A|^7 K) log(HSA/δ)⌉₊` yields total episode count
`N_tot = K + N * H ≤ 2 * K ≤ C_tot H^3 |S| |A| log(HSA/(δε)) / ε^2` (for small `ε`, and
bounded by `max K_thresh (...)` for all `0 < ε < 1`) with regret `≤ ε` at probability `≥ 1 - δ`.
-/
theorem sampleComplexity_rewardAgnostic_le {c_m : ℝ} (p : ℕ) (hc_m : 0 < c_m) :
    ∃ c_xi C_tot : ℝ, 16 ≤ c_xi ∧ 0 < C_tot ∧
      ∀ {H m_reward : ℕ} {S A : Type*} [Fintype S] [Fintype A]
        [DecidableEq S] [DecidableEq A] [Nonempty S] [Nonempty A]
        [MeasurableSpace S] [MeasurableSingletonClass S]
        [MeasurableSpace A] [MeasurableSingletonClass A]
        (P : Fin H → S → A → PMF S) (ρ : PMF S) (r : Fin m_reward → Fin H → S → A → ℝ)
        {δ : ℝ},
        1 ≤ H → 0 < δ → δ < 1 →
        1 ≤ m_reward →
        (m_reward : ℝ) ≤ c_m * ((H * Fintype.card S * Fintype.card A : ℕ) : ℝ) ^ p →
        (∀ i h s a, 0 ≤ r i h s a ∧ r i h s a ≤ 1) →
        ∃ K_thresh : ℝ, 0 < K_thresh ∧
          ∀ {ε : ℝ}, 0 < ε → ε < 1 →
            ∃ K N : ℕ, 1 ≤ K ∧ 1 ≤ N ∧ N ≤ K * H ∧
              algMainTotalEpisodes K N H ≤ 2 * K ∧
              (algMainTotalEpisodes K N H : ℝ) ≤
                max K_thresh (C_tot * (H : ℝ) ^ 3 * (Fintype.card S : ℝ) *
                  (Fintype.card A : ℝ) *
                  Real.log ((H * Fintype.card S * Fintype.card A : ℝ) / (δ * ε)) / ε ^ 2) ∧
              (ε ^ 2 * K_thresh ≤ 1 →
                (algMainTotalEpisodes K N H : ℝ) ≤
                  C_tot * (H : ℝ) ^ 3 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) *
                    Real.log ((H * Fintype.card S * Fintype.card A : ℝ) / (δ * ε)) / ε ^ 2) ∧
              let δ₀ := δ / (3 * (m_reward : ℝ))
              let ξ := c_xi * (H : ℝ) ^ 3 * (Fintype.card S : ℝ) ^ 3 *
                (Fintype.card A : ℝ) ^ 3 *
                Real.log ((H * Fintype.card S * Fintype.card A : ℝ) / δ₀)
              ((algMainStageOnePMF P ρ K N ξ).toMeasure).real {ω | ¬ ∀ i : Fin m_reward,
                policyVInitial P (r i) (detToMarkovPolicy (optDetPolicy P (r i))) ρ -
                  detPolicyVInitial P (r i) (algMainPolicy ξ δ₀ 10 1 ω.1 ω.2 (r i)) ρ ≤
                    ε} ≤ δ := by
  obtain ⟨c_xi, c_K, c_N, hc_xi, hc_K, hc_N, hmain⟩ := thm_main p hc_m
  let C_tot : ℝ := 16 * max c_K 2 * (8 * max c_K 2 + 5)
  have hC_tot_pos : 0 < C_tot := by dsimp only [C_tot]; positivity
  refine ⟨c_xi, C_tot, hc_xi, hC_tot_pos, ?_⟩
  intro H m_reward S A _ _ _ _ _ _ _ _ _ _ P ρ r δ hH hδ0 hδ1 hm1 hm_ub hr
  have hS : 1 ≤ Fintype.card S := Fintype.card_pos
  have hA : 1 ≤ Fintype.card A := Fintype.card_pos
  by_cases hHSA : 2 ≤ H * Fintype.card S * Fintype.card A
  · obtain ⟨hK_thr_pos, _, hKN⟩ := exists_KN_of_thresholds hH hS hA hHSA hδ0 hδ1
      hc_K hc_N le_rfl (Nat.one_le_cast.mpr hS)
    refine ⟨_, hK_thr_pos, ?_⟩
    intro ε hε0 hε1
    obtain ⟨K, N, hK1, hN1, hNKH, htot, hK_lb, hN_lb, hmax, hsmall⟩ := hKN hε0 hε1
    have hprob := hmain P ρ r hH hK1 hN1 hNKH hδ0 hδ1 hε0 hε1 hm1 hm_ub hr
      (by simpa only [mul_one] using hK_lb) hN_lb
    exact ⟨K, N, hK1, hN1, hNKH, htot, by simpa only [mul_one] using hmax,
      fun h ↦ by simpa only [mul_one] using hsmall h, hprob⟩
  · have hprod1 : H * Fintype.card S * Fintype.card A = 1 := by
      have hpos : 1 ≤ H * Fintype.card S * Fintype.card A :=
        Nat.mul_pos (Nat.mul_pos hH hS) hA
      omega
    have hHS1 : H * Fintype.card S = 1 := Nat.eq_one_of_mul_eq_one_right hprod1
    have hH1 : H = 1 := Nat.eq_one_of_mul_eq_one_right hHS1
    have hS1 : Fintype.card S = 1 := Nat.eq_one_of_mul_eq_one_left hHS1
    have hA1 : Fintype.card A = 1 := Nat.eq_one_of_mul_eq_one_left hprod1
    let _ : Subsingleton A := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have hC_ge : (672 : ℝ) ≤ C_tot := by
      have : 2 ≤ max c_K 2 := le_max_right _ _
      dsimp only [C_tot]; nlinarith
    refine ⟨100, by norm_num, ?_⟩
    intro ε hε0 hε1
    refine ⟨1, 1, le_rfl, le_rfl, by omega, by rw [algMainTotalEpisodes_apply, hH1], ?_, ?_, ?_⟩
    · rw [algMainTotalEpisodes_apply, hH1]
      exact le_trans (by norm_num) (le_max_left _ _)
    · intro hsmall
      rw [algMainTotalEpisodes_apply, hH1, hS1, hA1]
      have hε_le : ε ≤ 1 / 10 := by
        have hsq : ε ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := by linarith
        nlinarith
      have hδε_le : δ * ε ≤ 1 / 10 := by
        calc δ * ε ≤ 1 * (1 / 10) := mul_le_mul hδ1.le hε_le hε0.le zero_le_one
          _ = 1 / 10 := one_mul _
      have hlog_ge : (0.69 : ℝ) ≤ Real.log ((1 : ℝ) / (δ * ε)) := by
        have h2_le : (2 : ℝ) ≤ (1 : ℝ) / (δ * ε) :=
          (le_div_iff₀ (mul_pos hδ0 hε0)).mpr (by linarith)
        linarith [Real.log_two_gt_d9, Real.log_le_log zero_lt_two h2_le]
      have hinv_ge : (100 : ℝ) ≤ 1 / ε ^ 2 :=
        (le_div_iff₀ (sq_pos_of_pos hε0)).mpr (by linarith)
      simp only [Nat.cast_one, one_pow, mul_one]
      rw [mul_div_assoc]
      calc ((1 + 1 * 1 : ℕ) : ℝ) = 2 := by norm_num
        _ ≤ C_tot * ((0.69 : ℝ) * 100) := by linarith only [hC_ge]
        _ ≤ C_tot * (Real.log (1 / (δ * ε)) * (1 / ε ^ 2)) := by gcongr
        _ = C_tot * (Real.log (1 / (δ * ε)) / ε ^ 2) := by ring
    · dsimp only
      let δ₀ := δ / (3 * (m_reward : ℝ))
      let ξ := c_xi * (H : ℝ) ^ 3 * (Fintype.card S : ℝ) ^ 3 * (Fintype.card A : ℝ) ^ 3 *
        Real.log ((H * Fintype.card S * Fintype.card A : ℝ) / δ₀)
      refine le_trans (le_of_eq ((congrArg _ ?_).trans measureReal_empty)) hδ0.le
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
      intro i
      rw [Subsingleton.elim (algMainPolicy ξ δ₀ 10 1 ω.1 ω.2 (r i)) (optDetPolicy P (r i)),
        detPolicyVInitial_def, sub_self]
      exact hε0.le

/-- **Reward-free sample complexity (`eq:sample-complexity-implication-reward-free`)**: choosing
`K` sufficiently large and `N = ⌈c_N √(H^9 |S|^7 |A|^7 K) log(HSA/δ)⌉₊` yields total episode
count `N_tot = K + N * H ≤ 2 * K ≤ C_tot H^3 |S|^2 |A| log(HSA/(δε)) / ε^2` (for small `ε`,
and bounded by `max K_thresh (...)` for all `0 < ε < 1`) with uniform regret `≤ ε` across ALL
`r ∈ [0, 1]` at probability `≥ 1 - δ`. -/
theorem sampleComplexity_rewardFree_le :
    ∃ c_xi C_tot : ℝ, 16 ≤ c_xi ∧ 0 < C_tot ∧
      ∀ {H : ℕ} {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
        [Nonempty S] [Nonempty A] [MeasurableSpace S] [MeasurableSingletonClass S]
        [MeasurableSpace A] [MeasurableSingletonClass A]
        (P : Fin H → S → A → PMF S) (ρ : PMF S) {δ : ℝ},
        1 ≤ H → 0 < δ → δ < 1 →
        ∃ K_thresh : ℝ, 0 < K_thresh ∧
          ∀ {ε : ℝ}, 0 < ε → ε < 1 →
            ∃ K N : ℕ, 1 ≤ K ∧ 1 ≤ N ∧ N ≤ K * H ∧
              algMainTotalEpisodes K N H ≤ 2 * K ∧
              (algMainTotalEpisodes K N H : ℝ) ≤
                max K_thresh (C_tot * (H : ℝ) ^ 3 * (Fintype.card S : ℝ) ^ 2 *
                  (Fintype.card A : ℝ) *
                  Real.log ((H * Fintype.card S * Fintype.card A : ℝ) / (δ * ε)) / ε ^ 2) ∧
              (ε ^ 2 * K_thresh ≤ 1 →
                (algMainTotalEpisodes K N H : ℝ) ≤
                  C_tot * (H : ℝ) ^ 3 * (Fintype.card S : ℝ) ^ 2 * (Fintype.card A : ℝ) *
                    Real.log ((H * Fintype.card S * Fintype.card A : ℝ) / (δ * ε)) / ε ^ 2) ∧
              let δ₀ := δ / 3
              let ξ := c_xi * (H : ℝ) ^ 3 * (Fintype.card S : ℝ) ^ 3 *
                (Fintype.card A : ℝ) ^ 3 *
                Real.log ((H * Fintype.card S * Fintype.card A : ℝ) / δ₀)
              ((algMainStageOnePMF P ρ K N ξ).toMeasure).real {ω | ¬ ∀ r : Fin H → S → A → ℝ,
                (∀ h s a, 0 ≤ r h s a ∧ r h s a ≤ 1) →
                policyVInitial P r (detToMarkovPolicy (optDetPolicy P r)) ρ -
                  detPolicyVInitial P r
                    (algMainPolicy ξ δ₀ 64 (Fintype.card S : ℝ) ω.1 ω.2 r) ρ ≤ ε} ≤ δ := by
  obtain ⟨c_xi, c_K, c_N, hc_xi, hc_K, hc_N, hmain⟩ := thm_main_RFE
  let C_tot : ℝ := 16 * max c_K 2 * (8 * max c_K 2 + 5)
  have hC_tot_pos : 0 < C_tot := by dsimp only [C_tot]; positivity
  refine ⟨c_xi, C_tot, hc_xi, hC_tot_pos, ?_⟩
  intro H S A _ _ _ _ _ _ _ _ _ _ P ρ δ hH hδ0 hδ1
  have hS : 1 ≤ Fintype.card S := Fintype.card_pos
  have hA : 1 ≤ Fintype.card A := Fintype.card_pos
  by_cases hHSA : 2 ≤ H * Fintype.card S * Fintype.card A
  · obtain ⟨hK_thr_pos, _, hKN⟩ := exists_KN_of_thresholds hH hS hA hHSA hδ0 hδ1
      hc_K hc_N (Nat.one_le_cast.mpr hS) le_rfl
    refine ⟨_, hK_thr_pos, ?_⟩
    intro ε hε0 hε1
    obtain ⟨K, N, hK1, hN1, hNKH, htot, hK_lb, hN_lb, hmax, hsmall⟩ := hKN hε0 hε1
    have hprob := hmain P ρ hH hK1 hN1 hNKH hδ0 hδ1 hε0 hε1
      (by convert hK_lb using 1; ring) hN_lb
    exact ⟨K, N, hK1, hN1, hNKH, htot, by convert hmax using 2; ring,
      fun h ↦ by convert hsmall h using 1; ring, hprob⟩
  · have hprod1 : H * Fintype.card S * Fintype.card A = 1 := by
      have hpos : 1 ≤ H * Fintype.card S * Fintype.card A :=
        Nat.mul_pos (Nat.mul_pos hH hS) hA
      omega
    have hHS1 : H * Fintype.card S = 1 := Nat.eq_one_of_mul_eq_one_right hprod1
    have hH1 : H = 1 := Nat.eq_one_of_mul_eq_one_right hHS1
    have hS1 : Fintype.card S = 1 := Nat.eq_one_of_mul_eq_one_left hHS1
    have hA1 : Fintype.card A = 1 := Nat.eq_one_of_mul_eq_one_left hprod1
    let _ : Subsingleton A := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have hC_ge : (672 : ℝ) ≤ C_tot := by
      have : 2 ≤ max c_K 2 := le_max_right _ _
      dsimp only [C_tot]; nlinarith
    refine ⟨100, by norm_num, ?_⟩
    intro ε hε0 hε1
    refine ⟨1, 1, le_rfl, le_rfl, by omega, by rw [algMainTotalEpisodes_apply, hH1], ?_, ?_, ?_⟩
    · rw [algMainTotalEpisodes_apply, hH1]
      exact le_trans (by norm_num) (le_max_left _ _)
    · intro hsmall
      rw [algMainTotalEpisodes_apply, hH1, hS1, hA1]
      have hε_le : ε ≤ 1 / 10 := by
        have hsq : ε ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := by linarith
        nlinarith
      have hδε_le : δ * ε ≤ 1 / 10 := by
        calc δ * ε ≤ 1 * (1 / 10) := mul_le_mul hδ1.le hε_le hε0.le zero_le_one
          _ = 1 / 10 := one_mul _
      have hlog_ge : (0.69 : ℝ) ≤ Real.log ((1 : ℝ) / (δ * ε)) := by
        have h2_le : (2 : ℝ) ≤ (1 : ℝ) / (δ * ε) :=
          (le_div_iff₀ (mul_pos hδ0 hε0)).mpr (by linarith)
        linarith [Real.log_two_gt_d9, Real.log_le_log zero_lt_two h2_le]
      have hinv_ge : (100 : ℝ) ≤ 1 / ε ^ 2 :=
        (le_div_iff₀ (sq_pos_of_pos hε0)).mpr (by linarith)
      simp only [Nat.cast_one, one_pow, mul_one]
      rw [mul_div_assoc]
      calc ((1 + 1 * 1 : ℕ) : ℝ) = 2 := by norm_num
        _ ≤ C_tot * ((0.69 : ℝ) * 100) := by linarith only [hC_ge]
        _ ≤ C_tot * (Real.log (1 / (δ * ε)) * (1 / ε ^ 2)) := by gcongr
        _ = C_tot * (Real.log (1 / (δ * ε)) / ε ^ 2) := by ring
    · dsimp only
      let δ₀ := δ / 3
      let ξ := c_xi * (H : ℝ) ^ 3 * (Fintype.card S : ℝ) ^ 3 * (Fintype.card A : ℝ) ^ 3 *
        Real.log ((H * Fintype.card S * Fintype.card A : ℝ) / δ₀)
      refine le_trans (le_of_eq ((congrArg _ ?_).trans measureReal_empty)) hδ0.le
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
      intro r _
      rw [Subsingleton.elim (algMainPolicy ξ δ₀ 64 (Fintype.card S : ℝ) ω.1 ω.2 r)
          (optDetPolicy P r), detPolicyVInitial_def, sub_self]
      exact hε0.le

/-- Joint `[Nontrivial]` non-vacuity witness on `S = Fin 2`, `A = Fin 2`, `H = 2`, non-degenerate
`ρ`, `P`, `r`, `δ = 1 / 2`, `ε = 1 / 2` simultaneously satisfying all hypotheses of
`thm_main_single` and `thm_main_RFE` with `algMainTotalEpisodes K N 2 ≤ 2 * K` and regret failure
probabilities `≤ 1 / 2`. -/
theorem exists_nontrivial_mainResults_witness :
    ∃ (S A : Type) (_ : Fintype S) (_ : Fintype A) (_ : Nontrivial S) (_ : Nontrivial A)
      (_ : DecidableEq S) (_ : DecidableEq A) (_ : Nonempty S) (_ : Nonempty A)
      (_ : MeasurableSpace S) (_ : MeasurableSingletonClass S)
      (_ : MeasurableSpace A) (_ : MeasurableSingletonClass A)
      (P : Fin 2 → S → A → PMF S) (ρ : PMF S) (r : Fin 2 → S → A → ℝ) (K N : ℕ)
      (c_xi1 c_K1 c_N1 c_xi2 c_K2 c_N2 : ℝ),
      1 ≤ K ∧ 1 ≤ N ∧ N ≤ K * 2 ∧ algMainTotalEpisodes K N 2 ≤ 2 * K ∧
      (∀ h s a, 0 ≤ r h s a ∧ r h s a ≤ 1) ∧
      16 ≤ c_xi1 ∧ 0 < c_K1 ∧ 0 < c_N1 ∧
      c_K1 * ((2 : ℕ) : ℝ) ^ 3 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) *
        Real.log ((K * (2 : ℕ) : ℝ) / (1 / 2 : ℝ)) / (1 / 2 : ℝ) ^ 2 ≤ (K : ℝ) ∧
      c_N1 * √(((2 : ℕ) : ℝ) ^ 9 * (Fintype.card S : ℝ) ^ 7 *
        (Fintype.card A : ℝ) ^ 7 * (K : ℝ)) *
        Real.log (((2 : ℕ) * Fintype.card S * Fintype.card A : ℝ) / (1 / 2 : ℝ)) ≤ (N : ℝ) ∧
      ((algMainStageOnePMF P ρ K N
          (c_xi1 * ((2 : ℕ) : ℝ) ^ 3 * (Fintype.card S : ℝ) ^ 3 * (Fintype.card A : ℝ) ^ 3 *
            Real.log (((2 : ℕ) * Fintype.card S * Fintype.card A : ℝ) /
              ((1 / 2 : ℝ) / 3)))).toMeasure).real
        {ω | ¬ (policyVInitial P r (detToMarkovPolicy (optDetPolicy P r)) ρ -
          detPolicyVInitial P r
            (algMainPolicy (c_xi1 * ((2 : ℕ) : ℝ) ^ 3 * (Fintype.card S : ℝ) ^ 3 *
                (Fintype.card A : ℝ) ^ 3 *
                Real.log (((2 : ℕ) * Fintype.card S * Fintype.card A : ℝ) / ((1 / 2 : ℝ) / 3)))
              ((1 / 2 : ℝ) / 3) 10 1 ω.1 ω.2 r) ρ ≤ (1 / 2 : ℝ))} ≤ (1 / 2 : ℝ) ∧
      16 ≤ c_xi2 ∧ 0 < c_K2 ∧ 0 < c_N2 ∧
      c_K2 * ((2 : ℕ) : ℝ) ^ 3 * (Fintype.card S : ℝ) ^ 2 * (Fintype.card A : ℝ) *
        Real.log ((K * (2 : ℕ) : ℝ) / (1 / 2 : ℝ)) / (1 / 2 : ℝ) ^ 2 ≤ (K : ℝ) ∧
      c_N2 * √(((2 : ℕ) : ℝ) ^ 9 * (Fintype.card S : ℝ) ^ 7 *
        (Fintype.card A : ℝ) ^ 7 * (K : ℝ)) *
        Real.log (((2 : ℕ) * Fintype.card S * Fintype.card A : ℝ) / (1 / 2 : ℝ)) ≤ (N : ℝ) ∧
      ((algMainStageOnePMF P ρ K N
          (c_xi2 * ((2 : ℕ) : ℝ) ^ 3 * (Fintype.card S : ℝ) ^ 3 * (Fintype.card A : ℝ) ^ 3 *
            Real.log (((2 : ℕ) * Fintype.card S * Fintype.card A : ℝ) /
              ((1 / 2 : ℝ) / 3)))).toMeasure).real
        {ω | ¬ ∀ r' : Fin 2 → S → A → ℝ, (∀ h s a, 0 ≤ r' h s a ∧ r' h s a ≤ 1) →
          policyVInitial P r' (detToMarkovPolicy (optDetPolicy P r')) ρ -
            detPolicyVInitial P r'
              (algMainPolicy (c_xi2 * ((2 : ℕ) : ℝ) ^ 3 * (Fintype.card S : ℝ) ^ 3 *
                  (Fintype.card A : ℝ) ^ 3 *
                  Real.log (((2 : ℕ) * Fintype.card S * Fintype.card A : ℝ) / ((1 / 2 : ℝ) / 3)))
                ((1 / 2 : ℝ) / 3) 64 (Fintype.card S : ℝ) ω.1 ω.2 r') ρ ≤ (1 / 2 : ℝ)} ≤
        (1 / 2 : ℝ) := by
  let ρ : PMF (Fin 2) := PMF.ofFintype (fun _ ↦ (1 / 2 : ℝ≥0∞)) (by
    simp only [Fin.sum_univ_two, one_div]; norm_num [ENNReal.inv_two_add_inv_two])
  let P : Fin 2 → Fin 2 → Fin 2 → PMF (Fin 2) := fun _ _ a ↦
    PMF.ofFintype (fun s' ↦ ENNReal.ofReal (if s' = a then 3 / 4 else 1 / 4)) (by
      fin_cases a <;> simp only [Fin.sum_univ_two] <;>
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)] <;> norm_num)
  let r : Fin 2 → Fin 2 → Fin 2 → ℝ := fun _ s a ↦ if s = a then 1 else 0
  have hr : ∀ h s a, 0 ≤ r h s a ∧ r h s a ≤ 1 := fun _ s a ↦ by
    dsimp [r]; split_ifs <;> constructor <;> norm_num
  obtain ⟨c_xi1, c_K1, c_N1, hc_xi1, hc_K1, hc_N1, hsingle⟩ := thm_main_single
  obtain ⟨c_xi2, c_K2, c_N2, hc_xi2, hc_K2, hc_N2, hrfe⟩ := thm_main_RFE
  obtain ⟨_, _, hKN⟩ := exists_KN_of_thresholds (H := 2) (SCard := Fintype.card (Fin 2))
    (ACard := Fintype.card (Fin 2)) (by decide) (by decide) (by decide) (by decide)
    (δ := 1 / 2) (c_K := max c_K1 c_K2) (c_N := max c_N1 c_N2)
    (κ := (Fintype.card (Fin 2) : ℝ)) (by norm_num) (by norm_num) (by positivity) (by positivity)
    (by norm_num) le_rfl
  obtain ⟨K, N, hK1, hN1, hNKH, htot, hK_lb, hN_lb, _, _⟩ :=
    hKN (ε := 1 / 2) (by norm_num) (by norm_num)
  have hlogKH_nn : 0 ≤ Real.log ((K * (2 : ℕ) : ℝ) / (1 / 2 : ℝ)) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ K := Nat.one_le_cast.mpr hK1
    norm_num; linarith)
  have hlogHSA_nn : 0 ≤ Real.log (((2 : ℕ) * Fintype.card (Fin 2) *
      Fintype.card (Fin 2) : ℝ) / (1 / 2 : ℝ)) := Real.log_nonneg (by norm_num)
  have hK_thr1 : c_K1 * ((2 : ℕ) : ℝ) ^ 3 * (Fintype.card (Fin 2) : ℝ) *
      (Fintype.card (Fin 2) : ℝ) * Real.log ((K * (2 : ℕ) : ℝ) / (1 / 2 : ℝ)) /
        (1 / 2 : ℝ) ^ 2 ≤ (K : ℝ) := by
    have hpref : c_K1 * ((2 : ℕ) : ℝ) ^ 3 * (Fintype.card (Fin 2) : ℝ) *
        (Fintype.card (Fin 2) : ℝ) ≤
        max c_K1 c_K2 * ((2 : ℕ) : ℝ) ^ 3 * (Fintype.card (Fin 2) : ℝ) *
          (Fintype.card (Fin 2) : ℝ) * (Fintype.card (Fin 2) : ℝ) := by
      have hc : c_K1 ≤ max c_K1 c_K2 := le_max_left _ _
      norm_num; linarith
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hpref hlogKH_nn)
      (by norm_num)).trans hK_lb
  have hK_thr2 : c_K2 * ((2 : ℕ) : ℝ) ^ 3 * (Fintype.card (Fin 2) : ℝ) ^ 2 *
      (Fintype.card (Fin 2) : ℝ) * Real.log ((K * (2 : ℕ) : ℝ) / (1 / 2 : ℝ)) /
        (1 / 2 : ℝ) ^ 2 ≤ (K : ℝ) := by
    have hpref : c_K2 * ((2 : ℕ) : ℝ) ^ 3 * (Fintype.card (Fin 2) : ℝ) ^ 2 *
        (Fintype.card (Fin 2) : ℝ) ≤
        max c_K1 c_K2 * ((2 : ℕ) : ℝ) ^ 3 * (Fintype.card (Fin 2) : ℝ) *
          (Fintype.card (Fin 2) : ℝ) * (Fintype.card (Fin 2) : ℝ) := by
      have hc : c_K2 ≤ max c_K1 c_K2 := le_max_right _ _
      norm_num; linarith
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hpref hlogKH_nn)
      (by norm_num)).trans hK_lb
  have hN_thr1 : c_N1 * √(((2 : ℕ) : ℝ) ^ 9 * (Fintype.card (Fin 2) : ℝ) ^ 7 *
      (Fintype.card (Fin 2) : ℝ) ^ 7 * (K : ℝ)) *
      Real.log (((2 : ℕ) * Fintype.card (Fin 2) * Fintype.card (Fin 2) : ℝ) / (1 / 2 : ℝ)) ≤
      (N : ℝ) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.sqrt_nonneg _)) hlogHSA_nn).trans hN_lb
  have hN_thr2 : c_N2 * √(((2 : ℕ) : ℝ) ^ 9 * (Fintype.card (Fin 2) : ℝ) ^ 7 *
      (Fintype.card (Fin 2) : ℝ) ^ 7 * (K : ℝ)) *
      Real.log (((2 : ℕ) * Fintype.card (Fin 2) * Fintype.card (Fin 2) : ℝ) / (1 / 2 : ℝ)) ≤
      (N : ℝ) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.sqrt_nonneg _)) hlogHSA_nn).trans hN_lb
  have hprob1 := hsingle P ρ r (by decide) hK1 hN1 hNKH (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hr hK_thr1 hN_thr1
  have hprob2 := hrfe P ρ (by decide) hK1 hN1 hNKH (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hK_thr2 hN_thr2
  exact ⟨Fin 2, Fin 2, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, P, ρ, r, K, N, c_xi1, c_K1, c_N1, c_xi2, c_K2, c_N2,
    hK1, hN1, hNKH, htot, hr, hc_xi1, hc_K1, hc_N1, hK_thr1, hN_thr1, hprob1,
    hc_xi2, hc_K2, hc_N2, hK_thr2, hN_thr2, hprob2⟩

end SampleComplexityAndWitness

end Papers.arxiv_2304_07278
