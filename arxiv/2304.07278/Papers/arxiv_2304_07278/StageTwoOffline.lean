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

public import Papers.arxiv_2304_07278.OfflineConcentration
public import Papers.arxiv_2304_07278.OccupancyLemma

import Papers.arxiv_2304_07278.MasterRegret
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Stage 2 Offline Sample-Complexity Transfers and Transition-Tape Regret Guarantees

This module bridges the deterministic thresholded regret theorem
(`Papers.arxiv_2304_07278.final_deterministic_regret_of_thresholds`) to Stage 2
`ε`-suboptimality bounds and transition-tape high-probability guarantees under standard Lean
axioms:

1. **Deterministic unified Stage 2 `ε`-regret helper**:
   `Papers.arxiv_2304_07278.deterministic_regret_le_eps_of_sample_thresholds`, converting sample
   thresholds `K ≥ C_K * H^3 * κ * |S| * |A| * log(KH / δ) / ε^2` and
   `N ≥ C_N * √(H^9 * |S|^7 * |A|^7 * K) * log(HSA / δ)` into `V^⋆(ρ) - V^{π̂}(ρ) ≤ ε` for any
   `1 ≤ κ ≤ |S|`.
2. **Stage 1.2 behavior policy and empirical-kernel transfers**:
   `Papers.arxiv_2304_07278.stageOneBehaviorPolicy`,
   `Papers.arxiv_2304_07278.stageOneBehaviorMeanOcc`,
   `Papers.arxiv_2304_07278.stageTwo_singleReward_regret_of_good` (`κ = 1, 10 ≤ cb`), and
   `Papers.arxiv_2304_07278.stageTwo_rewardFree_regret_of_good` (`κ = |S|, 64 ≤ cb`).
3. **Transition-tape probability corollaries and `[Nontrivial]` witness**:
   `Papers.arxiv_2304_07278.stageTwo_singleReward_tape_regret_le`,
   `Papers.arxiv_2304_07278.stageTwo_rewardFree_tape_regret_le`,
   `Papers.arxiv_2304_07278.stageTwo_singleReward_behavior_tape_regret_le`,
   `Papers.arxiv_2304_07278.stageTwo_rewardFree_behavior_tape_regret_le`, and
   `Papers.arxiv_2304_07278.exists_nontrivial_stageTwo_witness`.

## Source correspondence

- `main-results.tex`: Theorem 1, Theorem 2.
- `analysis.tex`: Theorem 3 and Steps 2–4.
- `analysis_free.tex`: Section 7 (Analysis for reward-free exploration).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace Papers.arxiv_2304_07278

/-! ### 1. Elementary sample-threshold and `StageOneOneData` helpers -/

private lemma card_pos_of_mul_ge_two {H SCard ACard : ℕ} (hHSA : 2 ≤ H * SCard * ACard) :
    1 ≤ SCard ∧ 1 ≤ ACard :=
  ⟨Nat.pos_of_ne_zero fun h ↦ by simp [h] at hHSA,
   Nat.pos_of_ne_zero fun h ↦ by simp [h] at hHSA⟩

private lemma sixty_lt_K_of_N_thresh {H SCard ACard K N : ℕ} {δ C_N : ℝ}
    (hH : 1 ≤ H) (hK : 1 ≤ K) (hNKH : N ≤ K * H) (hHSA : 2 ≤ H * SCard * ACard)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hCN1 : 1 ≤ C_N)
    (hN_thresh : C_N * √((H : ℝ) ^ 9 * (SCard : ℝ) ^ 7 * (ACard : ℝ) ^ 7 * (K : ℝ)) *
      Real.log ((H * SCard * ACard : ℝ) / δ) ≤ (N : ℝ)) :
    (60 : ℝ) < (K : ℝ) ∧ 2 ≤ K ∧ 2 ≤ K * H ∧ (0.69 : ℝ) < Real.log ((K * H : ℝ) / δ) := by
  have hH_pos : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hHSA_r : (2 : ℝ) ≤ (H : ℝ) * (SCard : ℝ) * (ACard : ℝ) := by
    exact_mod_cast hHSA
  have hL0 : (0.69 : ℝ) < Real.log ((H * SCard * ACard : ℝ) / δ) :=
    (by linarith [Real.log_two_gt_d9] : (0.69 : ℝ) < Real.log 2).trans
      (Real.log_lt_log zero_lt_two (by rw [lt_div_iff₀ hδ0]; nlinarith))
  have hNKHr : (N : ℝ) ≤ (K : ℝ) * (H : ℝ) := by exact_mod_cast hNKH
  have hpow7 : (128 : ℝ) ≤ (H : ℝ) ^ 7 * (SCard : ℝ) ^ 7 * (ACard : ℝ) ^ 7 := by
    have hpow := pow_le_pow_left₀ (by norm_num) hHSA_r 7
    have h7 : ((H : ℝ) * SCard * ACard) ^ 7 = (H : ℝ) ^ 7 * SCard ^ 7 * ACard ^ 7 := by ring
    norm_num at hpow; linarith only [hpow, h7]
  have hrad_ge : (H : ℝ) * √(128 * (K : ℝ)) ≤
      √((H : ℝ) ^ 9 * (SCard : ℝ) ^ 7 * (ACard : ℝ) ^ 7 * (K : ℝ)) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have := mul_le_mul_of_nonneg_right hpow7 (Nat.cast_nonneg (α := ℝ) K)
    nlinarith only [this, sq_nonneg (H : ℝ)]
  have hCN_rad : (H : ℝ) * √(128 * (K : ℝ)) * (0.69 : ℝ) ≤ (K : ℝ) * (H : ℝ) := by
    have h1 : (H : ℝ) * √(128 * (K : ℝ)) * (0.69 : ℝ) ≤
        √((H : ℝ) ^ 9 * (SCard : ℝ) ^ 7 * (ACard : ℝ) ^ 7 * (K : ℝ)) *
          Real.log ((H * SCard * ACard : ℝ) / δ) :=
      mul_le_mul hrad_ge hL0.le (by norm_num) (by positivity)
    have h2 : √((H : ℝ) ^ 9 * (SCard : ℝ) ^ 7 * (ACard : ℝ) ^ 7 * (K : ℝ)) *
          Real.log ((H * SCard * ACard : ℝ) / δ) ≤ (N : ℝ) := by
      refine le_trans ?_ hN_thresh
      have hlog_nn : 0 ≤ Real.log ((H * SCard * ACard : ℝ) / δ) := by linarith only [hL0]
      exact (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (Real.sqrt_nonneg _) hCN1)
        hlog_nn).trans_eq (by ring)
    exact h1.trans (h2.trans hNKHr)
  have hsqrtK : (0.69 : ℝ) * √(128 * (K : ℝ)) ≤ (K : ℝ) :=
    le_of_mul_le_mul_right (by linarith only [hCN_rad]) hH_pos
  have hsq : (0.69 : ℝ) ^ 2 * (128 * (K : ℝ)) ≤ (K : ℝ) ^ 2 := by
    have hp := pow_le_pow_left₀ (by positivity) hsqrtK 2
    rwa [mul_pow, Real.sq_sqrt (by positivity)] at hp
  have h60 : (60 : ℝ) < (K : ℝ) := by
    have hK_ge : (0.69 : ℝ) ^ 2 * 128 ≤ (K : ℝ) :=
      le_of_mul_le_mul_right (by nlinarith only [hsq]) hK_pos
    linarith only [hK_ge]
  have hK2 : 2 ≤ K := by
    by_contra! hlt
    have : (K : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp (by omega)
    linarith only [h60, this]
  have hKH2 : 2 ≤ K * H := by nlinarith only [hK2, hH]
  have hKH_r : (2 : ℝ) ≤ (K * H : ℝ) := by exact_mod_cast hKH2
  have hL_KH : (0.69 : ℝ) < Real.log ((K * H : ℝ) / δ) :=
    (by linarith [Real.log_two_gt_d9] : (0.69 : ℝ) < Real.log 2).trans
      (Real.log_lt_log zero_lt_two (by rw [lt_div_iff₀ hδ0]; nlinarith only [hKH_r, hδ0, hδ1]))
  exact ⟨h60, hK2, hKH2, hL_KH⟩

/-- Nonnegativity of `ξ` from its definition `c_xi * H^3 * |S|^3 * |A|^3 * log(HSA / δ)`. -/
theorem xi_nonneg_of_params {H SCard ACard : ℕ} {δ c_xi ξ : ℝ}
    (hHSA : 2 ≤ H * SCard * ACard) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hc_xi : 0 ≤ c_xi)
    (hξ : ξ = c_xi * (H : ℝ) ^ 3 * (SCard : ℝ) ^ 3 * (ACard : ℝ) ^ 3 *
      Real.log ((H * SCard * ACard : ℝ) / δ)) :
    0 ≤ ξ := by
  have hHSA_r : (2 : ℝ) ≤ (H * SCard * ACard : ℝ) := by exact_mod_cast hHSA
  have hL0 : 0 ≤ Real.log ((H * SCard * ACard : ℝ) / δ) :=
    Real.log_nonneg ((one_le_div hδ0).mpr (by linarith only [hHSA_r, hδ1]))
  rw [hξ]; positivity

/-- Any valid step-wise occupancy mixture and `ξ` definition satisfy `lowerSampleBoundNat ≤ K`. -/
theorem lowerSampleBoundNat_le_of_params {K N H : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    (hH : 1 ≤ H) (hHSA : 2 ≤ H * Fintype.card S * Fintype.card A) {δ c_xi ξ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hc_xi : 16 ≤ c_xi)
    (hξ : ξ = c_xi * (H : ℝ) ^ 3 * (Fintype.card S : ℝ) ^ 3 * (Fintype.card A : ℝ) ^ 3 *
      Real.log ((H * Fintype.card S * Fintype.card A : ℝ) / δ))
    {meanDHat : Fin H → S → A → ℝ} (hnn : ∀ h s a, 0 ≤ meanDHat h s a)
    (hsum : ∀ h : Fin H, (∑ s : S, ∑ a : A, meanDHat h s a) ≤ 1)
    (h : Fin H) (s : S) (a : A) :
    lowerSampleBoundNat K N ξ δ H (Fintype.card S) (Fintype.card A) (meanDHat h s a) ≤ K :=
  (lowerSampleBoundNat_schedule_spec hH
    (xi_nonneg_of_params hHSA hδ0 hδ1 (by linarith) hξ) hδ0 hδ1 hnn hsum).1 h s a

/-! ### 2. Unified deterministic Stage 2 `ε`-regret theorem -/

private lemma regret_four_terms_le_eps {cb cV1 cV2 c_xi Hr Sr Ar Kr Nr L0 L_KH κ ξ E_bound ε :
    ℝ} (hcb : 1 ≤ cb) (hcV1 : 0 ≤ cV1) (hc_xi : 16 ≤ c_xi)
    (hH1 : 1 ≤ Hr) (hS1 : 1 ≤ Sr) (hA1 : 1 ≤ Ar) (hK_pos : 0 < Kr) (hN_pos : 0 < Nr)
    (hL0_pos : 0 < L0) (hL_KH : 0.69 < L_KH) (hκ : 1 ≤ κ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hxi_nn : 0 ≤ ξ) (hξ : ξ = c_xi * Hr ^ 3 * Sr ^ 3 * Ar ^ 3 * L0)
    (h32_le_K : 32 * Hr ^ 2 * Sr * Ar ≤ Kr) (hH3SA_le_K : Hr ^ 3 * Sr * Ar ≤ Kr)
    (hE_bound : E_bound ≤ 2 * Sr * Ar / Kr + 13 * Sr * Ar * Hr * ξ / Nr)
    (hK_thresh : max 48 (max ((4 * (68 * √(8 * cb * cV1 + 1))) ^ 2)
        (4 * (64 * (√(cb * cV2) + cb)))) * Hr ^ 3 * κ * Sr * Ar * L_KH / ε ^ 2 ≤ Kr)
    {C_N : ℝ} (hCN1 : 1 ≤ C_N)
    (hCN_208 : 208 * c_xi ≤ C_N)
    (hCN_C4 : 8 * (8 * √(8 * cb * cV1 + 1) + 41) * c_xi ≤ C_N)
    (hCN_D4 : 4 * (52 + (40 * √(8 * cb * cV1 + 1) + 41)) * c_xi ≤ C_N)
    (hN_thresh : C_N * √(Hr ^ 9 * Sr ^ 7 * Ar ^ 7 * Kr) * L0 ≤ Nr) :
    (E_bound ≤ 1 / (8 * Hr ^ 2) ∧
      Hr ^ 2 * Sr * Ar * ξ / Nr ≤ 1 / (8 * (8 * √(8 * cb * cV1 + 1) + 41))) ∧
    68 * √(8 * cb * cV1 + 1) * √(Hr ^ 3 * κ * Sr * Ar * L_KH / Kr) +
      64 * (√(cb * cV2) + cb) * Hr ^ 2 * κ * Sr * Ar * L_KH / Kr +
      4 * Hr ^ 2 * E_bound +
      (40 * √(8 * cb * cV1 + 1) + 41) * Hr ^ 2 * Sr * Ar * ξ / Nr ≤ ε := by
  set C2 : ℝ := 64 * (√(cb * cV2) + cb)
  set C4 : ℝ := 8 * √(8 * cb * cV1 + 1) + 41
  set D1 : ℝ := 68 * √(8 * cb * cV1 + 1)
  set D4 : ℝ := 40 * √(8 * cb * cV1 + 1) + 41
  set C_K : ℝ := max 48 (max ((4 * D1) ^ 2) (4 * C2))
  change C_K * Hr ^ 3 * κ * Sr * Ar * L_KH / ε ^ 2 ≤ Kr at hK_thresh
  have hC2_pos : 0 < C2 := by dsimp [C2]; positivity
  have hC4_pos : 0 < C4 := by dsimp [C4]; positivity
  have hD1_pos : 0 < D1 := by dsimp [D1]; positivity
  have hD4_nn : 0 ≤ D4 := by dsimp [D4]; positivity
  have hCK_48 : 48 ≤ C_K := le_max_left _ _
  have hCK_D1 : (4 * D1) ^ 2 ≤ C_K := (le_max_left _ _).trans (le_max_right _ _)
  have hCK_C2 : 4 * C2 ≤ C_K := (le_max_right _ _).trans (le_max_right _ _)
  have hCN_pos : 0 < C_N := by linarith only [hCN1]
  have hH23 : Hr ^ 2 ≤ Hr ^ 3 := by gcongr; norm_num
  have h64_le_N : C_N * (Hr ^ 6 * Sr ^ 4 * Ar ^ 4) * L0 ≤ Nr := by
    have hsq : (Hr ^ 6 * Sr ^ 4 * Ar ^ 4) ^ 2 ≤ Hr ^ 9 * Sr ^ 7 * Ar ^ 7 * Kr := by
      calc (Hr ^ 6 * Sr ^ 4 * Ar ^ 4) ^ 2 = Hr ^ 9 * Sr ^ 7 * Ar ^ 7 * (Hr ^ 3 * Sr * Ar) := by
            ring
        _ ≤ Hr ^ 9 * Sr ^ 7 * Ar ^ 7 * Kr := by gcongr
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le hsq) hCN_pos.le) hL0_pos.le).trans
        hN_thresh
  have hH3_xi_N : Hr ^ 3 * Sr * Ar * ξ / Nr ≤ c_xi / C_N := by
    rw [div_le_div_iff₀ hN_pos hCN_pos]
    have heq : Hr ^ 3 * Sr * Ar * ξ * C_N = c_xi * (C_N * (Hr ^ 6 * Sr ^ 4 * Ar ^ 4) * L0) := by
      rw [hξ]; ring
    rw [heq]; exact mul_le_mul_of_nonneg_left h64_le_N (by positivity)
  have hH2_xi_N : Hr ^ 2 * Sr * Ar * ξ / Nr ≤ c_xi / C_N := by
    have hle : Hr ^ 2 * Sr * Ar * ξ ≤ Hr ^ 3 * Sr * Ar * ξ := by gcongr
    exact (div_le_div_of_nonneg_right hle hN_pos.le).trans hH3_xi_N
  have hE_crude : E_bound ≤ 1 / (8 * Hr ^ 2) := by
    have h1 : 2 * Sr * Ar / Kr ≤ 1 / (16 * Hr ^ 2) := by
      rw [div_le_div_iff₀ hK_pos (by positivity)]
      linarith only [h32_le_K, show 2 * Sr * Ar * (16 * Hr ^ 2) = 32 * Hr ^ 2 * Sr * Ar by ring]
    have h2 : 13 * Sr * Ar * Hr * ξ / Nr ≤ 1 / (16 * Hr ^ 2) := by
      have hc : 13 * (c_xi / C_N) ≤ 1 / 16 := by
        rw [mul_div_assoc', div_le_div_iff₀ hCN_pos (by norm_num)]; linarith only [hCN_208]
      have hbd : 13 * (Hr ^ 3 * Sr * Ar * ξ / Nr) ≤ 1 / 16 :=
        (mul_le_mul_of_nonneg_left hH3_xi_N (by norm_num)).trans hc
      rw [le_div_iff₀ (by positivity)]
      linarith only [hbd, show 13 * Sr * Ar * Hr * ξ / Nr * (16 * Hr ^ 2) =
        16 * (13 * (Hr ^ 3 * Sr * Ar * ξ / Nr)) by ring]
    linarith only [hE_bound, h1, h2,
      show 1 / (16 * Hr ^ 2) + 1 / (16 * Hr ^ 2) = 1 / (8 * Hr ^ 2) by ring]
  have hN_crude : Hr ^ 2 * Sr * Ar * ξ / Nr ≤ 1 / (8 * C4) := by
    have hc : c_xi / C_N ≤ 1 / (8 * C4) := by
      rw [div_le_div_iff₀ hCN_pos (by positivity)]; linarith only [hCN_C4]
    exact hH2_xi_N.trans hc
  have hK_eps : Hr ^ 3 * κ * Sr * Ar * L_KH / Kr ≤ ε ^ 2 / C_K := by
    rw [div_le_div_iff₀ hK_pos (by positivity)]
    have hCK_pos : 0 < C_K := by positivity
    have h0 := (div_le_iff₀ (by positivity : 0 < ε ^ 2)).mp hK_thresh
    linarith only [h0, show Hr ^ 3 * κ * Sr * Ar * L_KH * C_K =
      C_K * Hr ^ 3 * κ * Sr * Ar * L_KH by ring]
  have hT1 : D1 * √(Hr ^ 3 * κ * Sr * Ar * L_KH / Kr) ≤ ε / 4 := by
    have hrad : √(Hr ^ 3 * κ * Sr * Ar * L_KH / Kr) ≤ ε / (4 * D1) := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, hK_eps.trans ?_⟩
      rw [div_pow]
      exact div_le_div_of_nonneg_left (sq_nonneg ε) (by positivity) hCK_D1
    exact (mul_le_mul_of_nonneg_left hrad hD1_pos.le).trans_eq (by field_simp [hD1_pos.ne'])
  have hT2 : C2 * Hr ^ 2 * κ * Sr * Ar * L_KH / Kr ≤ ε / 4 := by
    have h1 : Hr ^ 2 * κ * Sr * Ar * L_KH / Kr ≤ Hr ^ 3 * κ * Sr * Ar * L_KH / Kr := by gcongr
    have h2 : ε ^ 2 / C_K ≤ ε / (4 * C2) :=
      (div_le_div_of_nonneg_right (by nlinarith only [hε0, hε1]) (by positivity)).trans
        (div_le_div_of_nonneg_left hε0.le (by positivity) hCK_C2)
    have h3 := mul_le_mul_of_nonneg_left (h1.trans (hK_eps.trans h2)) hC2_pos.le
    exact (by linarith only [h3, show C2 * (Hr ^ 2 * κ * Sr * Ar * L_KH / Kr) =
      C2 * Hr ^ 2 * κ * Sr * Ar * L_KH / Kr by ring,
      show C2 * (ε / (4 * C2)) = ε / 4 by field_simp [hC2_pos.ne']])
  have h069 : (0.69 : ℝ) * C_K * Hr ^ 3 * Sr * Ar / ε ^ 2 ≤ Kr := by
    have h069' : (0.69 : ℝ) ≤ κ * L_KH := by nlinarith only [hκ, hL_KH]
    have hm := mul_le_mul_of_nonneg_right h069'
      (by positivity : 0 ≤ C_K * Hr ^ 3 * Sr * Ar / ε ^ 2)
    linarith only [hm, hK_thresh, show (0.69 : ℝ) * (C_K * Hr ^ 3 * Sr * Ar / ε ^ 2) =
      0.69 * C_K * Hr ^ 3 * Sr * Ar / ε ^ 2 by ring,
      show (κ * L_KH) * (C_K * Hr ^ 3 * Sr * Ar / ε ^ 2) =
      C_K * Hr ^ 3 * κ * Sr * Ar * L_KH / ε ^ 2 by ring]
  have hT3a : 8 * Hr ^ 2 * Sr * Ar / Kr ≤ ε / 4 := by
    have h1 : (0.69 : ℝ) * C_K * Hr ^ 2 * Sr * Ar ≤ ε * Kr := by
      have hA : 0.69 * C_K * Hr ^ 2 * Sr * Ar / ε ^ 2 ≤
          0.69 * C_K * Hr ^ 3 * Sr * Ar / ε ^ 2 := by gcongr
      have hB := (div_le_iff₀ (by positivity : 0 < ε ^ 2)).mp (hA.trans h069)
      have hε2 : Kr * ε ^ 2 ≤ Kr * ε :=
        mul_le_mul_of_nonneg_left (by nlinarith only [hε0, hε1]) hK_pos.le
      linarith only [hB, hε2, show Kr * ε = ε * Kr by ring]
    have h2 : 32 * Hr ^ 2 * Sr * Ar ≤ 0.69 * C_K * Hr ^ 2 * Sr * Ar := by
      have hm := mul_le_mul_of_nonneg_right (by linarith only [hCK_48] : (32 : ℝ) ≤ 0.69 * C_K)
        (by positivity : 0 ≤ Hr ^ 2 * Sr * Ar)
      linarith only [hm]
    rw [div_le_div_iff₀ hK_pos (by norm_num)]; linarith only [h1, h2]
  have hT3b4 : (52 + D4) * Hr ^ 3 * Sr * Ar * ξ / Nr ≤ ε / 4 := by
    have hK_lb : Hr ^ 3 * Sr * Ar / ε ^ 2 ≤ Kr := by
      have hm := mul_le_mul_of_nonneg_right (by linarith only [hCK_48] : (1 : ℝ) ≤ 0.69 * C_K)
        (by positivity : 0 ≤ Hr ^ 3 * Sr * Ar / ε ^ 2)
      linarith only [hm, h069, show (0.69 : ℝ) * C_K * (Hr ^ 3 * Sr * Ar / ε ^ 2) =
        0.69 * C_K * Hr ^ 3 * Sr * Ar / ε ^ 2 by ring]
    have hsq_rad : (Hr ^ 6 * Sr ^ 4 * Ar ^ 4 / ε) ^ 2 ≤ Hr ^ 9 * Sr ^ 7 * Ar ^ 7 * Kr := by
      calc (Hr ^ 6 * Sr ^ 4 * Ar ^ 4 / ε) ^ 2 =
            Hr ^ 9 * Sr ^ 7 * Ar ^ 7 * (Hr ^ 3 * Sr * Ar / ε ^ 2) := by ring
        _ ≤ Hr ^ 9 * Sr ^ 7 * Ar ^ 7 * Kr := by gcongr
    have hCN_eps : C_N * (Hr ^ 6 * Sr ^ 4 * Ar ^ 4 / ε) * L0 ≤ Nr :=
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le hsq_rad) hCN_pos.le)
        hL0_pos.le).trans hN_thresh
    have hxi_eps : Hr ^ 3 * Sr * Ar * ξ / Nr ≤ c_xi / C_N * ε := by
      rw [div_le_iff₀ hN_pos]
      have heq : Hr ^ 3 * Sr * Ar * ξ =
          (c_xi / C_N * ε) * (C_N * (Hr ^ 6 * Sr ^ 4 * Ar ^ 4 / ε) * L0) := by
        rw [hξ]; field_simp [hε0.ne', hCN_pos.ne']
      rw [heq]; exact mul_le_mul_of_nonneg_left hCN_eps (by positivity)
    have hcoeff : (52 + D4) * (c_xi / C_N) ≤ 1 / 4 := by
      rw [mul_div_assoc', div_le_div_iff₀ hCN_pos (by norm_num)]; linarith only [hCN_D4]
    calc (52 + D4) * Hr ^ 3 * Sr * Ar * ξ / Nr = (52 + D4) * (Hr ^ 3 * Sr * Ar * ξ / Nr) := by
          ring
      _ ≤ (52 + D4) * (c_xi / C_N * ε) := mul_le_mul_of_nonneg_left hxi_eps (by positivity)
      _ = (52 + D4) * (c_xi / C_N) * ε := by ring
      _ ≤ (1 / 4) * ε := mul_le_mul_of_nonneg_right hcoeff hε0.le
      _ = ε / 4 := by ring
  have hE4 : 4 * Hr ^ 2 * E_bound ≤
      8 * Hr ^ 2 * Sr * Ar / Kr + 52 * Hr ^ 3 * Sr * Ar * ξ / Nr := by
    have hm := mul_le_mul_of_nonneg_left hE_bound (by positivity : 0 ≤ 4 * Hr ^ 2)
    linarith only [hm, show 4 * Hr ^ 2 * (2 * Sr * Ar / Kr + 13 * Sr * Ar * Hr * ξ / Nr) =
      8 * Hr ^ 2 * Sr * Ar / Kr + 52 * Hr ^ 3 * Sr * Ar * ξ / Nr by ring]
  have hD4H : D4 * Hr ^ 2 * Sr * Ar * ξ / Nr ≤ D4 * Hr ^ 3 * Sr * Ar * ξ / Nr := by gcongr
  refine ⟨⟨hE_crude, hN_crude⟩, ?_⟩
  linarith only [hT1, hT2, hT3a, hT3b4, hE4, hD4H, show (52 + D4) * Hr ^ 3 * Sr * Ar * ξ / Nr =
    52 * Hr ^ 3 * Sr * Ar * ξ / Nr + D4 * Hr ^ 3 * Sr * Ar * ξ / Nr by ring]

/-- **Unified deterministic Stage 2 `ε`-regret theorem**: given universal constants
`C_K, C_N > 0` depending only on `(cb, cV1, cV2, c_xi)`, whenever `K` and `N` exceed the sample
thresholds for any `κ ∈ [1, |S|]` and the Stage 1 occupancy and Stage 2 empirical pessimism,
Bellman error, value boundedness, and variance conditions hold, the offline VI-LCB policy achieves
`V^⋆(ρ) - V^{π̂}(ρ) ≤ ε`. -/
theorem deterministic_regret_le_eps_of_sample_thresholds {cb cV1 cV2 c_xi : ℝ}
    (hcb : 1 ≤ cb) (hcV1 : 0 ≤ cV1) (hcV2 : 0 ≤ cV2) (hc_xi : 16 ≤ c_xi) :
    ∃ C_K C_N : ℝ, 0 < C_K ∧ 0 < C_N ∧
      ∀ {H K N : ℕ} {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
        {P : Fin H → S → A → PMF S} {ρ : PMF S} {r : Fin H → S → A → ℝ}
        {Phat : Fin H → S → A → S → ℝ} {Nhat : Fin H → S → A → ℕ}
        {meanDHat dHatStar e : Fin H → S → A → ℝ}
        {δ ξ L_KH κ αVar αLin E_bound ε : ℝ},
        1 ≤ H → 1 ≤ K → 1 ≤ N → N ≤ K * H → 2 ≤ H * Fintype.card S * Fintype.card A →
        0 < δ → δ < 1 → 0 < ε → ε < 1 →
        ξ = c_xi * (H : ℝ) ^ 3 * (Fintype.card S : ℝ) ^ 3 * (Fintype.card A : ℝ) ^ 3 *
          Real.log ((H * Fintype.card S * Fintype.card A : ℝ) / δ) →
        L_KH = Real.log ((K * H : ℝ) / δ) →
        1 ≤ κ → κ ≤ (Fintype.card S : ℝ) →
        C_K * (H : ℝ) ^ 3 * κ * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * L_KH /
          ε ^ 2 ≤ (K : ℝ) →
        C_N * √((H : ℝ) ^ 9 * (Fintype.card S : ℝ) ^ 7 * (Fintype.card A : ℝ) ^ 7 * (K : ℝ)) *
          Real.log ((H * Fintype.card S * Fintype.card A : ℝ) / δ) ≤ (N : ℝ) →
        (∀ h s a, Nhat h s a = lowerSampleBoundNat K N ξ δ H
          (Fintype.card S) (Fintype.card A) (meanDHat h s a)) →
        αVar = cb * κ * L_KH →
        αLin = cb * κ * (H : ℝ) * L_KH →
        (∀ h s a, 0 ≤ meanDHat h s a) →
        (∀ (h : Fin H) (s : S) (a : A), 1 ≤ Nhat h s a →
          weightVariance (Phat h s a) (offlineValue Phat Nhat r αVar αLin h.succ) ≤
            cV1 * weightVariance (fun s' ↦ (P h s a s').toReal)
              (offlineValue Phat Nhat r αVar αLin h.succ) +
            cV2 * (H : ℝ) ^ 2 * κ * L_KH / (Nhat h s a : ℝ)) →
        (∀ h s a, 0 ≤ dHatStar h s a) →
        (∀ h s a, detOcc P ρ (optDetPolicy P r) h s a ≤
          2 * dHatStar h s a + 2 * e h s a + ξ / (4 * (N : ℝ))) →
        (∀ h s a, 0 ≤ e h s a) →
        (∀ h, ∑ s : S, ∑ a : A, e h s a ≤ E_bound) →
        E_bound ≤ 2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) / (K : ℝ) +
          13 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (H : ℝ) * ξ / (N : ℝ) →
        ((∑ h : Fin H, ∑ s : S, ∑ a : A, (1 / ((K : ℝ) * (H : ℝ)) + dHatStar h s a) /
            (1 / ((K : ℝ) * (H : ℝ)) + meanDHat h s a)) ≤
          2 * (H : ℝ) * (Fintype.card S : ℝ) * (Fintype.card A : ℝ)) →
        (∀ (h : Fin H) (s : S), r h s (optDetPolicy P r h s) +
            weightMean (fun s' ↦ (P h s (optDetPolicy P r h s) s').toReal)
              (offlineValue Phat Nhat r αVar αLin h.succ) -
            offlineValue Phat Nhat r αVar αLin h.castSucc s ≤
          2 * offlinePenalty Phat Nhat r αVar αLin h s (optDetPolicy P r h s)) →
        (∀ h : Fin H, ∑ s : S, ∑ a : A, dHatStar h s a ≤ 1) →
        (∀ (j : Fin (H + 1)) (s : S),
          0 ≤ offlineValue Phat Nhat r αVar αLin j s ∧
            offlineValue Phat Nhat r αVar αLin j s ≤ (H : ℝ)) →
        (∀ h s a, 0 ≤ r h s a ∧ r h s a ≤ 1) →
        (∀ h s a, (1 / 2 : ℝ) * dHatStar h s a - ξ / (4 * (N : ℝ)) ≤
          detOcc P ρ (optDetPolicy P r) h s a) →
        (∀ (h : Fin H) (s : S), offlineValue Phat Nhat r αVar αLin h.castSucc s ≤
          r h s (offlinePolicy Phat Nhat r αVar αLin h s) +
            weightMean (fun s' ↦ (P h s (offlinePolicy Phat Nhat r αVar αLin h s) s').toReal)
              (offlineValue Phat Nhat r αVar αLin h.succ)) →
        policyVInitial P r (detToMarkovPolicy (optDetPolicy P r)) ρ -
          detPolicyVInitial P r (offlinePolicy Phat Nhat r αVar αLin) ρ ≤ ε := by
  let C1 : ℝ := 16 * √(8 * cb * cV1 + 1)
  let C2 : ℝ := 64 * (√(cb * cV2) + cb)
  let C4 : ℝ := 8 * √(8 * cb * cV1 + 1) + 41
  let D1 : ℝ := 68 * √(8 * cb * cV1 + 1)
  let D4 : ℝ := 40 * √(8 * cb * cV1 + 1) + 41
  let M : ℝ := max 64 ((4 * C1) ^ 2 + 8 * C2)
  obtain ⟨c_N_K, _, hcNK⟩ := exists_cN_of_target_K_H4S2A (M := M) (by positivity)
  let C_K : ℝ := max 48 (max ((4 * D1) ^ 2) (4 * C2))
  let C_N : ℝ := max 1 (max c_N_K (max (208 * c_xi) (max (8 * C4 * c_xi) (4 * (52 + D4) * c_xi))))
  refine ⟨C_K, C_N, by positivity, by positivity, ?_⟩
  intro H K N S A _ _ _ P ρ r Phat Nhat meanDHat dHatStar e δ ξ L_KH κ αVar αLin E_bound ε
    hH hK hN hNKH hHSA hδ0 hδ1 hε0 hε1 hξ hL_KH hκ hκ_le hK_thresh hN_thresh hNhat hαVar hαLin
    hmean_nn hvar hdHat_nn hocc_le he_nn he_sum hE_bound hnear hbell hdHat_sum hV_mem hr
    hocc_ge hpess
  obtain ⟨hS1_nat, hA1_nat⟩ := card_pos_of_mul_ge_two hHSA
  have hH1 : (1 : ℝ) ≤ (H : ℝ) := Nat.one_le_cast.mpr hH
  have hS1 : (1 : ℝ) ≤ (Fintype.card S : ℝ) := Nat.one_le_cast.mpr hS1_nat
  have hA1 : (1 : ℝ) ≤ (Fintype.card A : ℝ) := Nat.one_le_cast.mpr hA1_nat
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hHSA_r : (2 : ℝ) ≤ (H * Fintype.card S * Fintype.card A : ℝ) := by exact_mod_cast hHSA
  have hL0_pos : 0 < Real.log ((H * Fintype.card S * Fintype.card A : ℝ) / δ) :=
    Real.log_pos ((one_lt_div hδ0).mpr (by linarith only [hHSA_r, hδ1]))
  have hCN1 : 1 ≤ C_N := le_max_left _ _
  obtain ⟨_, _, _, hL_KH_gt⟩ := sixty_lt_K_of_N_thresh hH hK hNKH hHSA hδ0 hδ1 hCN1 hN_thresh
  have hL_KH_d : (0.69 : ℝ) < L_KH := hL_KH ▸ hL_KH_gt
  have hcNK_le : c_N_K ≤ C_N := (le_max_left _ _).trans (le_max_right _ _)
  have hcN_le_N : c_N_K * √((H : ℝ) ^ 9 * (Fintype.card S : ℝ) ^ 7 *
      (Fintype.card A : ℝ) ^ 7 * (K : ℝ)) *
      Real.log ((H * Fintype.card S * Fintype.card A : ℝ) / δ) ≤ (N : ℝ) :=
    le_trans (by gcongr) hN_thresh
  have hK_M : M * (H : ℝ) ^ 4 * (Fintype.card S : ℝ) ^ 2 * (Fintype.card A : ℝ) * L_KH ≤
      (K : ℝ) := by
    rw [hL_KH]; exact hcNK hH hS1_nat hA1_nat hHSA hK hδ0 hδ1 hNKH hcN_le_N
  have hK_crude : ((4 * C1) ^ 2 + 8 * C2) * (H : ℝ) ^ 4 * κ * (Fintype.card S : ℝ) *
      (Fintype.card A : ℝ) * L_KH ≤ (K : ℝ) := by
    have hM_ge : (4 * C1) ^ 2 + 8 * C2 ≤ M := le_max_right _ _
    have hpow : κ * (Fintype.card S : ℝ) ≤ (Fintype.card S : ℝ) ^ 2 := by
      nlinarith only [hκ_le, hS1]
    have hmul : ((4 * C1) ^ 2 + 8 * C2) * (H : ℝ) ^ 4 * (κ * (Fintype.card S : ℝ)) *
        (Fintype.card A : ℝ) * L_KH ≤
        M * (H : ℝ) ^ 4 * (Fintype.card S : ℝ) ^ 2 * (Fintype.card A : ℝ) * L_KH := by gcongr
    linarith only [hmul, hK_M, show ((4 * C1) ^ 2 + 8 * C2) * (H : ℝ) ^ 4 * κ *
      (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * L_KH = ((4 * C1) ^ 2 + 8 * C2) *
      (H : ℝ) ^ 4 * (κ * (Fintype.card S : ℝ)) * (Fintype.card A : ℝ) * L_KH by ring]
  have hK_44 :
      44.16 * (H : ℝ) ^ 4 * (Fintype.card S : ℝ) ^ 2 * (Fintype.card A : ℝ) ≤ (K : ℝ) := by
    have h64 : (64 : ℝ) ≤ M := le_max_left _ _
    have h1 : 64 * (H : ℝ) ^ 4 * (Fintype.card S : ℝ) ^ 2 * (Fintype.card A : ℝ) * (0.69 : ℝ) ≤
        M * (H : ℝ) ^ 4 * (Fintype.card S : ℝ) ^ 2 * (Fintype.card A : ℝ) * L_KH := by gcongr
    linarith only [h1, hK_M]
  have h32_le_K : 32 * (H : ℝ) ^ 2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) ≤ (K : ℝ) := by
    have hH24 : (H : ℝ) ^ 2 ≤ (H : ℝ) ^ 4 := by gcongr; norm_num
    have hS12 : (Fintype.card S : ℝ) ≤ (Fintype.card S : ℝ) ^ 2 := by nlinarith only [hS1]
    have h1 : 32 * (H : ℝ) ^ 2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) ≤
        44.16 * (H : ℝ) ^ 2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by norm_num) (by positivity)) (by positivity)) (by positivity)
    have h2 : 44.16 * (H : ℝ) ^ 2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) ≤
        44.16 * (H : ℝ) ^ 4 * (Fintype.card S : ℝ) ^ 2 * (Fintype.card A : ℝ) := by gcongr
    exact h1.trans (h2.trans hK_44)
  have hH3SA_le_K : (H : ℝ) ^ 3 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) ≤ (K : ℝ) := by
    have hH34 : (H : ℝ) ^ 3 ≤ (H : ℝ) ^ 4 := by gcongr; norm_num
    have hS12 : (Fintype.card S : ℝ) ≤ (Fintype.card S : ℝ) ^ 2 := by nlinarith only [hS1]
    have h1 : (H : ℝ) ^ 3 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) ≤
        44.16 * (H : ℝ) ^ 3 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) := by
      have hm := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 44.16)
        (by positivity : 0 ≤ (H : ℝ) ^ 3 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ))
      linarith only [hm]
    have h2 : 44.16 * (H : ℝ) ^ 3 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) ≤
        44.16 * (H : ℝ) ^ 4 * (Fintype.card S : ℝ) ^ 2 * (Fintype.card A : ℝ) := by gcongr
    exact h1.trans (h2.trans hK_44)
  have hxi_nn : 0 ≤ ξ := xi_nonneg_of_params hHSA hδ0 hδ1 (by linarith only [hc_xi]) hξ
  obtain ⟨⟨hE_crude, hN_crude⟩, hsum_eps⟩ := regret_four_terms_le_eps hcb hcV1 hc_xi hH1 hS1
    hA1 hK_pos hN_pos hL0_pos hL_KH_d hκ hε0 hε1 hxi_nn hξ h32_le_K hH3SA_le_K hE_bound
    hK_thresh hCN1
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      (le_max_right _ _))))
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      (le_max_right _ _))))
    hN_thresh
  have hreg := final_deterministic_regret_of_thresholds hH hK hN hNKH hHSA hδ0 hδ1 hc_xi hξ hL_KH
    hκ hcV1 hcV2 hcb hNhat hαVar hαLin hmean_nn hvar hdHat_nn hocc_le he_nn he_sum hnear hbell
    hdHat_sum hV_mem hr hocc_ge hpess hK_crude hE_crude hN_crude
  exact hreg.trans hsum_eps

/-! ### 3. Stage 1.2 behavior policy and empirical-kernel transfers -/

/-- Stage 1.2 behavior policy `μ̂_b : PMF (Fin H → S → A)` computed by Algorithm `alg:sub2`
(`algSubroutineBehaviorDP`) from the Stage 1.1 empirical occupancies `stageOneOneEmpOcc`. -/
def stageOneBehaviorPolicy {H N : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] [Nonempty A] (K : ℕ) (ξ : ℝ)
    (data : StageOneOneData H N S A) : PMF (Fin H → S → A) :=
  algSubroutineBehaviorDP K (initEmpStateDist data.1) (stageOneOnePKernel ξ data)
    (stageOneOnePKernel_nonneg ξ data) (sum_stageOneOnePKernel_le_one_all ξ data)

/-- Definitional unfolding of `Papers.arxiv_2304_07278.stageOneBehaviorPolicy`. -/
theorem stageOneBehaviorPolicy_def {H N : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] [Nonempty A] (K : ℕ) (ξ : ℝ)
    (data : StageOneOneData H N S A) :
    stageOneBehaviorPolicy K ξ data =
      algSubroutineBehaviorDP K (initEmpStateDist data.1) (stageOneOnePKernel ξ data)
        (stageOneOnePKernel_nonneg ξ data) (sum_stageOneOnePKernel_le_one_all ξ data) := by rfl

/-- Expected empirical occupancy `E_{π' ~ μ̂_b}[d̂_h^{π'}(s, a)]` induced by the Stage 1.2
behavior policy `stageOneBehaviorPolicy`. -/
def stageOneBehaviorMeanOcc {H N : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] [Nonempty A] (K : ℕ) (ξ : ℝ)
    (data : StageOneOneData H N S A) (h : Fin H) (s : S) (a : A) : ℝ :=
  ∑ π' : Fin H → S → A,
    (stageOneBehaviorPolicy K ξ data π').toReal * stageOneOneEmpOcc ξ data π' h s a

/-- Definitional unfolding of `Papers.arxiv_2304_07278.stageOneBehaviorMeanOcc`. -/
theorem stageOneBehaviorMeanOcc_def {H N : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] [Nonempty A] (K : ℕ) (ξ : ℝ)
    (data : StageOneOneData H N S A) :
    stageOneBehaviorMeanOcc K ξ data = fun h s a ↦
      ∑ π' : Fin H → S → A,
        (stageOneBehaviorPolicy K ξ data π').toReal * stageOneOneEmpOcc ξ data π' h s a := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2304_07278.stageOneBehaviorMeanOcc`. -/
@[simp, grind =]
theorem stageOneBehaviorMeanOcc_apply {H N : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] [Nonempty A] (K : ℕ) (ξ : ℝ)
    (data : StageOneOneData H N S A) (h : Fin H) (s : S) (a : A) :
    stageOneBehaviorMeanOcc K ξ data h s a =
      ∑ π' : Fin H → S → A,
        (stageOneBehaviorPolicy K ξ data π').toReal * stageOneOneEmpOcc ξ data π' h s a := by rfl

/-- Nonnegativity of `stageOneBehaviorMeanOcc`. -/
theorem stageOneBehaviorMeanOcc_nonneg {H N : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] [Nonempty A] (K : ℕ) (ξ : ℝ)
    (data : StageOneOneData H N S A) (h : Fin H) (s : S) (a : A) :
    0 ≤ stageOneBehaviorMeanOcc K ξ data h s a := by
  rw [stageOneBehaviorMeanOcc_apply]
  exact Finset.sum_nonneg fun π' _ ↦
    mul_nonneg ENNReal.toReal_nonneg (stageOneOneEmpOcc_nonneg ξ data π' h s a)

/-- Total expected Stage 1.2 empirical occupancy at any step `h : Fin H` is at most `1`. -/
theorem sum_stageOneBehaviorMeanOcc_le_one {H N : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] [Nonempty A] (K : ℕ) (hN : 1 ≤ N) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (data : StageOneOneData H N S A) (h : Fin H) :
    ∑ s : S, ∑ a : A, stageOneBehaviorMeanOcc K ξ data h s a ≤ 1 := by
  simp_rw [stageOneBehaviorMeanOcc_apply]
  calc ∑ s : S, ∑ a : A, ∑ π' : Fin H → S → A,
          (stageOneBehaviorPolicy K ξ data π').toReal * stageOneOneEmpOcc ξ data π' h s a
      = ∑ π' : Fin H → S → A, (stageOneBehaviorPolicy K ξ data π').toReal *
          ∑ s : S, ∑ a : A, stageOneOneEmpOcc ξ data π' h s a := by
        rw [Finset.sum_comm]
        simp_rw [Finset.sum_comm (s := (Finset.univ : Finset A)), Finset.mul_sum]
        exact Finset.sum_comm
    _ ≤ ∑ π' : Fin H → S → A, (stageOneBehaviorPolicy K ξ data π').toReal * 1 :=
        Finset.sum_le_sum fun π' _ ↦ mul_le_mul_of_nonneg_left
          (sum_stageOneOneEmpOcc_le_one hN hξ data π' h) ENNReal.toReal_nonneg
    _ = 1 := by simp [PMF.sum_toReal_eq_one]

/-- Stage 1.2 Frank–Wolfe near-optimality bound `≤ 2 * H * |S| * |A|` for every deterministic
policy `π` against `stageOneBehaviorMeanOcc`. -/
theorem stageOneBehaviorMeanOcc_ratio_le {H K N : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    [Nonempty S] [Nonempty A] [DecidableEq S] [DecidableEq A] (hK : 1 ≤ K) (hH : 1 ≤ H)
    (hN : 1 ≤ N) {ξ : ℝ} (_hξ : 0 ≤ ξ) (data : StageOneOneData H N S A)
    (π : Fin H → S → A) :
    (∑ h : Fin H, ∑ s : S, ∑ a : A,
      (1 / ((K : ℝ) * (H : ℝ)) + stageOneOneEmpOcc ξ data π h s a) /
        (1 / ((K : ℝ) * (H : ℝ)) + stageOneBehaviorMeanOcc K ξ data h s a)) ≤
      2 * (H : ℝ) * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) := by
  simp_rw [stageOneBehaviorMeanOcc_apply, stageOneBehaviorPolicy_def, stageOneOneEmpOcc_apply]
  exact (algSubroutineBehaviorDP_empOcc_ratio_le hK hH (initEmpStateDist_nonneg data.1)
    (sum_initEmpStateDist_eq_one hN data.1).le (stageOneOnePKernel_nonneg ξ data)
    (sum_stageOneOnePKernel_le_one_all ξ data) π).2

/-- **Deterministic single-reward Stage 2 empirical-kernel transfer (`κ = 1`, `cV1 = 2`,
`cV2 = 5`, `10 ≤ cb`)**: given good Stage 1.1 occupancy guarantees on `data`, near-optimality of
`meanDHat`, validity of `Phat`, and the pointwise pessimism, Bellman error, and empirical variance
bounds of `measureReal_singleReward_pessimism_and_variance_le`, the offline VI-LCB policy achieves
`V^⋆(ρ) - V^{π̂}(ρ) ≤ ε`. -/
theorem stageTwo_singleReward_regret_of_good {cb c_xi : ℝ} (hcb : 10 ≤ cb) (hc_xi : 16 ≤ c_xi) :
    ∃ C_K C_N : ℝ, 0 < C_K ∧ 0 < C_N ∧
      ∀ {H K N : ℕ} {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
        [DecidableEq S] [DecidableEq A]
        {P : Fin H → S → A → PMF S} {ρ : PMF S} {r : Fin H → S → A → ℝ}
        {Phat : Fin H → S → A → S → ℝ} {meanDHat : Fin H → S → A → ℝ}
        {data : StageOneOneData H N S A} {δ ξ ε : ℝ},
        let Nhat : Fin H → S → A → ℕ := fun h s a ↦
          lowerSampleBoundNat K N ξ δ H (Fintype.card S) (Fintype.card A) (meanDHat h s a)
        let L : ℝ := Real.log ((K * H : ℝ) / δ)
        let αVar : ℝ := cb * L
        let αLin : ℝ := cb * (H : ℝ) * L
        let Vhat := offlineValue Phat Nhat r αVar αLin
        let πhat := offlinePolicy Phat Nhat r αVar αLin
        1 ≤ H → 1 ≤ K → 1 ≤ N → N ≤ K * H → 2 ≤ H * Fintype.card S * Fintype.card A →
        0 < δ → δ < 1 → 0 < ε → ε < 1 →
        ξ = c_xi * (H : ℝ) ^ 3 * (Fintype.card S : ℝ) ^ 3 * (Fintype.card A : ℝ) ^ 3 *
          Real.log ((H * Fintype.card S * Fintype.card A : ℝ) / δ) →
        C_K * (H : ℝ) ^ 3 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * L / ε ^ 2 ≤ (K : ℝ) →
        C_N * √((H : ℝ) ^ 9 * (Fintype.card S : ℝ) ^ 7 * (Fintype.card A : ℝ) ^ 7 * (K : ℝ)) *
          Real.log ((H * Fintype.card S * Fintype.card A : ℝ) / δ) ≤ (N : ℝ) →
        (∀ h s a, 0 ≤ r h s a ∧ r h s a ≤ 1) →
        (∀ h s a, 0 ≤ meanDHat h s a) →
        ((∑ h : Fin H, ∑ s : S, ∑ a : A,
            (1 / ((K : ℝ) * (H : ℝ)) + stageOneOneEmpOcc ξ data (optDetPolicy P r) h s a) /
              (1 / ((K : ℝ) * (H : ℝ)) + meanDHat h s a)) ≤
          2 * (H : ℝ) * (Fintype.card S : ℝ) * (Fintype.card A : ℝ)) →
        (∀ h s a, (1 / 2 : ℝ) * stageOneOneEmpOcc ξ data (optDetPolicy P r) h s a -
            ξ / (4 * (N : ℝ)) ≤
          detOcc P ρ (optDetPolicy P r) h s a) →
        (∀ h s a, detOcc P ρ (optDetPolicy P r) h s a ≤
          2 * stageOneOneEmpOcc ξ data (optDetPolicy P r) h s a +
            2 * stageOneOneLowVisitErr P ξ data (optDetPolicy P r) h s a + ξ / (4 * (N : ℝ))) →
        (∀ h : Fin H, ∑ s : S, ∑ a : A, stageOneOneLowVisitErr P ξ data (optDetPolicy P r) h s a ≤
          2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) / (K : ℝ) +
            13 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (H : ℝ) * ξ / (N : ℝ)) →
        (∀ h s a, (Nhat h s a = 0 → ∀ s', Phat h s a s' = 0) ∧
          (1 ≤ Nhat h s a → (∀ s', 0 ≤ Phat h s a s') ∧ ∑ s', Phat h s a s' = 1)) →
        (∀ (h : Fin H) (s : S) (a : A),
          offlineQValue Phat Nhat r αVar αLin h s a ≤
            r h s a + weightMean (fun s' ↦ (P h s a s').toReal) (Vhat h.succ) ∧
          Vhat h.castSucc s ≤
            r h s (πhat h s) +
              weightMean (fun s' ↦ (P h s (πhat h s) s').toReal) (Vhat h.succ) ∧
          r h s a + weightMean (fun s' ↦ (P h s a s').toReal) (Vhat h.succ) -
              offlineQValue Phat Nhat r αVar αLin h s a ≤
            2 * offlinePenalty Phat Nhat r αVar αLin h s a) →
        (∀ (h : Fin H) (s : S) (a : A), 1 ≤ Nhat h s a →
          weightVariance (Phat h s a) (Vhat h.succ) ≤
            2 * weightVariance (fun s' ↦ (P h s a s').toReal) (Vhat h.succ) +
              5 * (H : ℝ) ^ 2 * L / (Nhat h s a : ℝ)) →
        policyVInitial P r (detToMarkovPolicy (optDetPolicy P r)) ρ -
          detPolicyVInitial P r πhat ρ ≤ ε := by
  obtain ⟨C_K, C_N, hCK, hCN, hdet⟩ :=
    deterministic_regret_le_eps_of_sample_thresholds (cb := cb) (cV1 := 2) (cV2 := 5)
      (by linarith) (by norm_num) (by norm_num) hc_xi
  refine ⟨C_K, C_N, hCK, hCN, ?_⟩
  intro H K N S A _ _ _ _ _ P ρ r Phat meanDHat data δ ξ ε Nhat L αVar αLin Vhat πhat
    hH hK hN hNKH hHSA hδ0 hδ1 hε0 hε1 hξ hK_thresh hN_thresh hr hmean_nn hnear hocc_ge
    hocc_le he_sum hPhat_valid hpess_bell hvar
  obtain ⟨hS1, _⟩ := card_pos_of_mul_ge_two hHSA
  have hξ_nn : 0 ≤ ξ := xi_nonneg_of_params hHSA hδ0 hδ1 (by linarith) hξ
  have hL_nn : 0 ≤ L := Real.log_nonneg ((one_le_div hδ0).mpr
    (hδ1.le.trans (by exact_mod_cast Nat.mul_pos hK hH)))
  have hLin_nn : 0 ≤ αLin := by dsimp [αLin]; positivity
  have hbell : ∀ (h : Fin H) (s : S), r h s (optDetPolicy P r h s) +
      weightMean (fun s' ↦ (P h s (optDetPolicy P r h s) s').toReal) (Vhat h.succ) -
        Vhat h.castSucc s ≤
      2 * offlinePenalty Phat Nhat r αVar αLin h s (optDetPolicy P r h s) := fun h s ↦ by
    have hq := (hpess_bell h s (optDetPolicy P r h s)).2.2
    have hle := offlineQValue_le_offlineValue Phat Nhat r αVar αLin h s (optDetPolicy P r h s)
    linarith
  have hV_mem : ∀ (j : Fin (H + 1)) (s : S), 0 ≤ Vhat j s ∧ Vhat j s ≤ (H : ℝ) := fun j s ↦
    ⟨offlineValue_nonneg _ _ _ _ _ j s, offlineValue_le_horizon hr hLin_nn hPhat_valid j s⟩
  exact hdet hH hK hN hNKH hHSA hδ0 hδ1 hε0 hε1 hξ rfl le_rfl (Nat.one_le_cast.mpr hS1)
    (by simpa only [mul_one] using hK_thresh) hN_thresh (fun _ _ _ ↦ rfl) (by dsimp [αVar]; ring)
    (by dsimp [αLin]; ring) hmean_nn (fun h s a hm1 ↦ by
      simpa only [mul_one] using hvar h s a hm1)
    (fun h s a ↦ stageOneOneEmpOcc_nonneg ξ data (optDetPolicy P r) h s a)
    hocc_le (fun h s a ↦ stageOneOneLowVisitErr_nonneg P ξ data (optDetPolicy P r) h s a)
    he_sum le_rfl hnear hbell
    (fun h ↦ sum_stageOneOneEmpOcc_le_one hN hξ_nn data (optDetPolicy P r) h)
    hV_mem hr hocc_ge (fun h s ↦ (hpess_bell h s (πhat h s)).2.1)

/-- **Deterministic reward-free Stage 2 empirical-kernel transfer (`κ = |S|`, `cV1 = 8`,
`cV2 = 10`, `64 ≤ cb`)**: given uniform Stage 1.1 occupancy guarantees across all deterministic
policies on `data`, near-optimality of `meanDHat`, validity of `Phat`, and uniform pessimism,
Bellman error, and variance bounds across all unit rewards `r ∈ [0, 1]`, the offline VI-LCB policy
achieves `V^⋆(ρ) - V^{π̂}(ρ) ≤ ε` simultaneously for every `r ∈ [0, 1]`. -/
theorem stageTwo_rewardFree_regret_of_good {cb c_xi : ℝ} (hcb : 64 ≤ cb) (hc_xi : 16 ≤ c_xi) :
    ∃ C_K C_N : ℝ, 0 < C_K ∧ 0 < C_N ∧
      ∀ {H K N : ℕ} {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
        [DecidableEq S] [DecidableEq A]
        {P : Fin H → S → A → PMF S} {ρ : PMF S}
        {Phat : Fin H → S → A → S → ℝ} {meanDHat : Fin H → S → A → ℝ}
        {data : StageOneOneData H N S A} {δ ξ ε : ℝ},
        let Nhat : Fin H → S → A → ℕ := fun h s a ↦
          lowerSampleBoundNat K N ξ δ H (Fintype.card S) (Fintype.card A) (meanDHat h s a)
        let L : ℝ := Real.log ((K * H : ℝ) / δ)
        let αVar : ℝ := cb * (Fintype.card S : ℝ) * L
        let αLin : ℝ := cb * (Fintype.card S : ℝ) * (H : ℝ) * L
        1 ≤ H → 1 ≤ K → 1 ≤ N → N ≤ K * H → 2 ≤ H * Fintype.card S * Fintype.card A →
        0 < δ → δ < 1 → 0 < ε → ε < 1 →
        ξ = c_xi * (H : ℝ) ^ 3 * (Fintype.card S : ℝ) ^ 3 * (Fintype.card A : ℝ) ^ 3 *
          Real.log ((H * Fintype.card S * Fintype.card A : ℝ) / δ) →
        C_K * (H : ℝ) ^ 3 * (Fintype.card S : ℝ) ^ 2 * (Fintype.card A : ℝ) * L /
          ε ^ 2 ≤ (K : ℝ) →
        C_N * √((H : ℝ) ^ 9 * (Fintype.card S : ℝ) ^ 7 * (Fintype.card A : ℝ) ^ 7 * (K : ℝ)) *
          Real.log ((H * Fintype.card S * Fintype.card A : ℝ) / δ) ≤ (N : ℝ) →
        (∀ h s a, 0 ≤ meanDHat h s a) →
        (∀ π : Fin H → S → A, (∑ h : Fin H, ∑ s : S, ∑ a : A,
            (1 / ((K : ℝ) * (H : ℝ)) + stageOneOneEmpOcc ξ data π h s a) /
              (1 / ((K : ℝ) * (H : ℝ)) + meanDHat h s a)) ≤
          2 * (H : ℝ) * (Fintype.card S : ℝ) * (Fintype.card A : ℝ)) →
        (∀ (π : Fin H → S → A) h s a,
          (1 / 2 : ℝ) * stageOneOneEmpOcc ξ data π h s a - ξ / (4 * (N : ℝ)) ≤
            detOcc P ρ π h s a) →
        (∀ (π : Fin H → S → A) h s a, detOcc P ρ π h s a ≤
          2 * stageOneOneEmpOcc ξ data π h s a +
            2 * stageOneOneLowVisitErr P ξ data π h s a + ξ / (4 * (N : ℝ))) →
        (∀ (π : Fin H → S → A) (h : Fin H),
          ∑ s : S, ∑ a : A, stageOneOneLowVisitErr P ξ data π h s a ≤
            2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) / (K : ℝ) +
              13 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (H : ℝ) * ξ / (N : ℝ)) →
        (∀ h s a, (Nhat h s a = 0 → ∀ s', Phat h s a s' = 0) ∧
          (1 ≤ Nhat h s a → (∀ s', 0 ≤ Phat h s a s') ∧ ∑ s', Phat h s a s' = 1)) →
        (∀ r : Fin H → S → A → ℝ, (∀ h s a, 0 ≤ r h s a ∧ r h s a ≤ 1) →
          let Vhat := offlineValue Phat Nhat r αVar αLin
          let πhat := offlinePolicy Phat Nhat r αVar αLin
          (∀ (h : Fin H) (s : S) (a : A),
            offlineQValue Phat Nhat r αVar αLin h s a ≤
              r h s a + weightMean (fun s' ↦ (P h s a s').toReal) (Vhat h.succ) ∧
            Vhat h.castSucc s ≤
              r h s (πhat h s) +
                weightMean (fun s' ↦ (P h s (πhat h s) s').toReal) (Vhat h.succ) ∧
            r h s a + weightMean (fun s' ↦ (P h s a s').toReal) (Vhat h.succ) -
                offlineQValue Phat Nhat r αVar αLin h s a ≤
              2 * offlinePenalty Phat Nhat r αVar αLin h s a) ∧
          (∀ (h : Fin H) (s : S) (a : A), 1 ≤ Nhat h s a →
            weightVariance (Phat h s a) (Vhat h.succ) ≤
              8 * weightVariance (fun s' ↦ (P h s a s').toReal) (Vhat h.succ) +
                10 * (H : ℝ) ^ 2 * (Fintype.card S : ℝ) / (Nhat h s a : ℝ) * L)) →
        ∀ r : Fin H → S → A → ℝ, (∀ h s a, 0 ≤ r h s a ∧ r h s a ≤ 1) →
          policyVInitial P r (detToMarkovPolicy (optDetPolicy P r)) ρ -
            detPolicyVInitial P r (offlinePolicy Phat Nhat r αVar αLin) ρ ≤ ε := by
  obtain ⟨C_K, C_N, hCK, hCN, hdet⟩ :=
    deterministic_regret_le_eps_of_sample_thresholds (cb := cb) (cV1 := 8) (cV2 := 10)
      (by linarith) (by norm_num) (by norm_num) hc_xi
  refine ⟨C_K, C_N, hCK, hCN, ?_⟩
  intro H K N S A _ _ _ _ _ P ρ Phat meanDHat data δ ξ ε Nhat L αVar αLin
    hH hK hN hNKH hHSA hδ0 hδ1 hε0 hε1 hξ hK_thresh hN_thresh hmean_nn hnear hocc_ge hocc_le
    he_sum hPhat_valid hpess_all r hr
  obtain ⟨hS1, _⟩ := card_pos_of_mul_ge_two hHSA
  have hξ_nn : 0 ≤ ξ := xi_nonneg_of_params hHSA hδ0 hδ1 (by linarith) hξ
  have hL_nn : 0 ≤ L := Real.log_nonneg ((one_le_div hδ0).mpr
    (hδ1.le.trans (by exact_mod_cast Nat.mul_pos hK hH)))
  have hLin_nn : 0 ≤ αLin := by dsimp [αLin]; positivity
  obtain ⟨hpess_bell, hvar⟩ := hpess_all r hr
  let Vhat := offlineValue Phat Nhat r αVar αLin
  let πhat := offlinePolicy Phat Nhat r αVar αLin
  have hbell : ∀ (h : Fin H) (s : S), r h s (optDetPolicy P r h s) +
      weightMean (fun s' ↦ (P h s (optDetPolicy P r h s) s').toReal) (Vhat h.succ) -
        Vhat h.castSucc s ≤
      2 * offlinePenalty Phat Nhat r αVar αLin h s (optDetPolicy P r h s) := fun h s ↦ by
    have hq := (hpess_bell h s (optDetPolicy P r h s)).2.2
    have hle := offlineQValue_le_offlineValue Phat Nhat r αVar αLin h s (optDetPolicy P r h s)
    linarith
  have hV_mem : ∀ (j : Fin (H + 1)) (s : S), 0 ≤ Vhat j s ∧ Vhat j s ≤ (H : ℝ) := fun j s ↦
    ⟨offlineValue_nonneg _ _ _ _ _ j s, offlineValue_le_horizon hr hLin_nn hPhat_valid j s⟩
  exact hdet hH hK hN hNKH hHSA hδ0 hδ1 hε0 hε1 hξ rfl (Nat.one_le_cast.mpr hS1) le_rfl
    (by convert hK_thresh using 1; ring) hN_thresh (fun _ _ _ ↦ rfl) rfl rfl hmean_nn
    (fun h s a hm1 ↦ (hvar h s a hm1).trans_eq (by ring))
    (fun h s a ↦ stageOneOneEmpOcc_nonneg ξ data (optDetPolicy P r) h s a)
    (hocc_le (optDetPolicy P r))
    (fun h s a ↦ stageOneOneLowVisitErr_nonneg P ξ data (optDetPolicy P r) h s a)
    (he_sum (optDetPolicy P r)) le_rfl (hnear (optDetPolicy P r)) hbell
    (fun h ↦ sum_stageOneOneEmpOcc_le_one hN hξ_nn data (optDetPolicy P r) h)
    hV_mem hr (hocc_ge (optDetPolicy P r)) (fun h s ↦ (hpess_bell h s (πhat h s)).2.1)

/-! ### 4. Transition-tape Stage 2 probability corollaries -/

/-- **Single-reward transition-tape Stage 2 regret bound (`10 ≤ cb`)**: conditioned on good Stage
1.1 occupancy guarantees on `data` and near-optimality of `meanDHat`, with `transitionTapeMeasure`
probability at least `1 - δ`, the VI-LCB policy computed on `tapeEmpiricalKernel` achieves
`V^⋆(ρ) - V^{π̂}(ρ) ≤ ε`. -/
theorem stageTwo_singleReward_tape_regret_le {cb c_xi : ℝ} (hcb : 10 ≤ cb) (hc_xi : 16 ≤ c_xi) :
    ∃ C_K C_N : ℝ, 0 < C_K ∧ 0 < C_N ∧
      ∀ {H K N : ℕ} {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
        [DecidableEq S] [DecidableEq A] [MeasurableSpace S] [MeasurableSingletonClass S]
        {P : Fin H → S → A → PMF S} {ρ : PMF S} {r : Fin H → S → A → ℝ}
        {meanDHat : Fin H → S → A → ℝ} {data : StageOneOneData H N S A} {δ ξ ε : ℝ}
        (hH : 1 ≤ H) (_ : 1 ≤ K) (_ : 1 ≤ N) (_ : N ≤ K * H)
        (hHSA : 2 ≤ H * Fintype.card S * Fintype.card A)
        (hδ0 : 0 < δ) (hδ1 : δ < 1) (_ : 0 < ε) (_ : ε < 1)
        (hξ : ξ = c_xi * (H : ℝ) ^ 3 * (Fintype.card S : ℝ) ^ 3 * (Fintype.card A : ℝ) ^ 3 *
          Real.log ((H * Fintype.card S * Fintype.card A : ℝ) / δ)),
        C_K * (H : ℝ) ^ 3 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) *
          Real.log ((K * H : ℝ) / δ) / ε ^ 2 ≤ (K : ℝ) →
        C_N * √((H : ℝ) ^ 9 * (Fintype.card S : ℝ) ^ 7 * (Fintype.card A : ℝ) ^ 7 * (K : ℝ)) *
          Real.log ((H * Fintype.card S * Fintype.card A : ℝ) / δ) ≤ (N : ℝ) →
        (∀ h s a, 0 ≤ r h s a ∧ r h s a ≤ 1) →
        ∀ (hmean_nn : ∀ h s a, 0 ≤ meanDHat h s a)
          (hmean_sum : ∀ h : Fin H, (∑ s : S, ∑ a : A, meanDHat h s a) ≤ 1),
        ((∑ h : Fin H, ∑ s : S, ∑ a : A,
            (1 / ((K : ℝ) * (H : ℝ)) + stageOneOneEmpOcc ξ data (optDetPolicy P r) h s a) /
              (1 / ((K : ℝ) * (H : ℝ)) + meanDHat h s a)) ≤
          2 * (H : ℝ) * (Fintype.card S : ℝ) * (Fintype.card A : ℝ)) →
        (∀ h s a, (1 / 2 : ℝ) * stageOneOneEmpOcc ξ data (optDetPolicy P r) h s a -
            ξ / (4 * (N : ℝ)) ≤
          detOcc P ρ (optDetPolicy P r) h s a) →
        (∀ h s a, detOcc P ρ (optDetPolicy P r) h s a ≤
          2 * stageOneOneEmpOcc ξ data (optDetPolicy P r) h s a +
            2 * stageOneOneLowVisitErr P ξ data (optDetPolicy P r) h s a + ξ / (4 * (N : ℝ))) →
        (∀ h : Fin H, ∑ s : S, ∑ a : A, stageOneOneLowVisitErr P ξ data (optDetPolicy P r) h s a ≤
          2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) / (K : ℝ) +
            13 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (H : ℝ) * ξ / (N : ℝ)) →
        let Nhat : Fin H → S → A → ℕ := fun h s a ↦
          lowerSampleBoundNat K N ξ δ H (Fintype.card S) (Fintype.card A) (meanDHat h s a)
        let hNhat_le := lowerSampleBoundNat_le_of_params (K := K) (N := N) hH hHSA hδ0 hδ1 hc_xi
          hξ hmean_nn hmean_sum
        let L : ℝ := Real.log ((K * H : ℝ) / δ)
        let αVar : ℝ := cb * L
        let αLin : ℝ := cb * (H : ℝ) * L
        let Phat := tapeEmpiricalKernel Nhat hNhat_le
        (transitionTapeMeasure (K := K) P).real {Z | ¬ (
          policyVInitial P r (detToMarkovPolicy (optDetPolicy P r)) ρ -
            detPolicyVInitial P r (offlinePolicy (Phat Z) Nhat r αVar αLin) ρ ≤ ε)} ≤ δ := by
  obtain ⟨C_K, C_N, hCK, hCN, hgood⟩ := stageTwo_singleReward_regret_of_good hcb hc_xi
  refine ⟨C_K, C_N, hCK, hCN, ?_⟩
  intro H K N S A _ _ _ _ _ _ _ P ρ r meanDHat data δ ξ ε
    hH hK hN hNKH hHSA hδ0 hδ1 hε0 hε1 hξ hK_thresh hN_thresh hr hmean_nn hmean_sum
    hnear hocc_ge hocc_le he_sum Nhat hNhat_le L αVar αLin Phat
  have hξ_nn : 0 ≤ ξ := xi_nonneg_of_params hHSA hδ0 hδ1 (by linarith) hξ
  obtain ⟨_, hAct, hKH12, _⟩ :=
    lowerSampleBoundNat_schedule_spec (K := K) (N := N) hH hξ_nn hδ0 hδ1 hmean_nn hmean_sum
  have hconc := measureReal_singleReward_pessimism_and_variance_le hH hK hδ0 hδ1 hNhat_le hAct
    hKH12 hcb hr P
  refine (measureReal_mono (fun Z hZ ↦ ?_) (measure_ne_top _ _)).trans hconc
  intro hconcZ
  simp only [Set.mem_ofPred_eq] at hZ hconcZ
  exact hZ (hgood hH hK hN hNKH hHSA hδ0 hδ1 hε0 hε1 hξ hK_thresh hN_thresh hr hmean_nn hnear
    hocc_ge hocc_le he_sum (tapeEmpiricalKernel_valid Nhat hNhat_le Z) hconcZ.1 hconcZ.2)

/-- **Reward-free transition-tape Stage 2 regret bound (`64 ≤ cb`)**: conditioned on uniform Stage
1.1 occupancy guarantees on `data` and near-optimality of `meanDHat`, with `transitionTapeMeasure`
probability at least `1 - δ`, the VI-LCB policy computed on `tapeEmpiricalKernel` achieves
`V^⋆(ρ) - V^{π̂}(ρ) ≤ ε` simultaneously for EVERY unit reward function `r ∈ [0, 1]`. -/
theorem stageTwo_rewardFree_tape_regret_le {cb c_xi : ℝ} (hcb : 64 ≤ cb) (hc_xi : 16 ≤ c_xi) :
    ∃ C_K C_N : ℝ, 0 < C_K ∧ 0 < C_N ∧
      ∀ {H K N : ℕ} {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
        [DecidableEq S] [DecidableEq A] [MeasurableSpace S] [MeasurableSingletonClass S]
        {P : Fin H → S → A → PMF S} {ρ : PMF S}
        {meanDHat : Fin H → S → A → ℝ} {data : StageOneOneData H N S A} {δ ξ ε : ℝ}
        (hH : 1 ≤ H) (_ : 1 ≤ K) (_ : 1 ≤ N) (_ : N ≤ K * H)
        (hHSA : 2 ≤ H * Fintype.card S * Fintype.card A)
        (hδ0 : 0 < δ) (hδ1 : δ < 1) (_ : 0 < ε) (_ : ε < 1)
        (hξ : ξ = c_xi * (H : ℝ) ^ 3 * (Fintype.card S : ℝ) ^ 3 * (Fintype.card A : ℝ) ^ 3 *
          Real.log ((H * Fintype.card S * Fintype.card A : ℝ) / δ)),
        C_K * (H : ℝ) ^ 3 * (Fintype.card S : ℝ) ^ 2 * (Fintype.card A : ℝ) *
          Real.log ((K * H : ℝ) / δ) / ε ^ 2 ≤ (K : ℝ) →
        C_N * √((H : ℝ) ^ 9 * (Fintype.card S : ℝ) ^ 7 * (Fintype.card A : ℝ) ^ 7 * (K : ℝ)) *
          Real.log ((H * Fintype.card S * Fintype.card A : ℝ) / δ) ≤ (N : ℝ) →
        ∀ (hmean_nn : ∀ h s a, 0 ≤ meanDHat h s a)
          (hmean_sum : ∀ h : Fin H, (∑ s : S, ∑ a : A, meanDHat h s a) ≤ 1),
        (∀ π : Fin H → S → A, (∑ h : Fin H, ∑ s : S, ∑ a : A,
            (1 / ((K : ℝ) * (H : ℝ)) + stageOneOneEmpOcc ξ data π h s a) /
              (1 / ((K : ℝ) * (H : ℝ)) + meanDHat h s a)) ≤
          2 * (H : ℝ) * (Fintype.card S : ℝ) * (Fintype.card A : ℝ)) →
        (∀ (π : Fin H → S → A) h s a,
          (1 / 2 : ℝ) * stageOneOneEmpOcc ξ data π h s a - ξ / (4 * (N : ℝ)) ≤
            detOcc P ρ π h s a) →
        (∀ (π : Fin H → S → A) h s a, detOcc P ρ π h s a ≤
          2 * stageOneOneEmpOcc ξ data π h s a +
            2 * stageOneOneLowVisitErr P ξ data π h s a + ξ / (4 * (N : ℝ))) →
        (∀ (π : Fin H → S → A) (h : Fin H),
          ∑ s : S, ∑ a : A, stageOneOneLowVisitErr P ξ data π h s a ≤
            2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) / (K : ℝ) +
              13 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (H : ℝ) * ξ / (N : ℝ)) →
        let Nhat : Fin H → S → A → ℕ := fun h s a ↦
          lowerSampleBoundNat K N ξ δ H (Fintype.card S) (Fintype.card A) (meanDHat h s a)
        let hNhat_le := lowerSampleBoundNat_le_of_params (K := K) (N := N) hH hHSA hδ0 hδ1 hc_xi
          hξ hmean_nn hmean_sum
        let L : ℝ := Real.log ((K * H : ℝ) / δ)
        let αVar : ℝ := cb * (Fintype.card S : ℝ) * L
        let αLin : ℝ := cb * (Fintype.card S : ℝ) * (H : ℝ) * L
        let Phat := tapeEmpiricalKernel Nhat hNhat_le
        (transitionTapeMeasure (K := K) P).real {Z | ¬ (∀ r : Fin H → S → A → ℝ,
          (∀ h s a, 0 ≤ r h s a ∧ r h s a ≤ 1) →
          policyVInitial P r (detToMarkovPolicy (optDetPolicy P r)) ρ -
            detPolicyVInitial P r (offlinePolicy (Phat Z) Nhat r αVar αLin) ρ ≤ ε)} ≤ δ := by
  obtain ⟨C_K, C_N, hCK, hCN, hgood⟩ := stageTwo_rewardFree_regret_of_good hcb hc_xi
  refine ⟨C_K, C_N, hCK, hCN, ?_⟩
  intro H K N S A _ _ _ _ _ _ _ P ρ meanDHat data δ ξ ε
    hH hK hN hNKH hHSA hδ0 hδ1 hε0 hε1 hξ hK_thresh hN_thresh hmean_nn hmean_sum
    hnear hocc_ge hocc_le he_sum Nhat hNhat_le L αVar αLin Phat
  have hξ_nn : 0 ≤ ξ := xi_nonneg_of_params hHSA hδ0 hδ1 (by linarith) hξ
  obtain ⟨_, hAct, _, hKH9⟩ :=
    lowerSampleBoundNat_schedule_spec (K := K) (N := N) hH hξ_nn hδ0 hδ1 hmean_nn hmean_sum
  have hconc := measureReal_rewardFree_all_rewards_pessimism_le hH hK hδ0 hδ1 hNhat_le hAct
    hKH9 hcb P
  refine (measureReal_mono (fun Z hZ ↦ ?_) (measure_ne_top _ _)).trans hconc
  intro hconcZ
  simp only [Set.mem_ofPred_eq] at hZ hconcZ
  exact hZ (hgood hH hK hN hNKH hHSA hδ0 hδ1 hε0 hε1 hξ hK_thresh hN_thresh hmean_nn hnear
    hocc_ge hocc_le he_sum (tapeEmpiricalKernel_valid Nhat hNhat_le Z) hconcZ)

/-- **Single-reward transition-tape Stage 2 regret specialized to `stageOneBehaviorMeanOcc`**:
discharges `meanDHat` nonnegativity, sum `≤ 1`, and Frank–Wolfe near-optimality automatically. -/
theorem stageTwo_singleReward_behavior_tape_regret_le {cb c_xi : ℝ}
    (hcb : 10 ≤ cb) (hc_xi : 16 ≤ c_xi) :
    ∃ C_K C_N : ℝ, 0 < C_K ∧ 0 < C_N ∧
      ∀ {H K N : ℕ} {S A : Type*} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
        [DecidableEq S] [DecidableEq A] [MeasurableSpace S] [MeasurableSingletonClass S]
        {P : Fin H → S → A → PMF S} {ρ : PMF S} {r : Fin H → S → A → ℝ}
        (data : StageOneOneData H N S A) {δ ξ ε : ℝ}
        (hH : 1 ≤ H) (hK : 1 ≤ K) (hN : 1 ≤ N) (_ : N ≤ K * H)
        (hHSA : 2 ≤ H * Fintype.card S * Fintype.card A)
        (hδ0 : 0 < δ) (hδ1 : δ < 1) (_ : 0 < ε) (_ : ε < 1)
        (hξ : ξ = c_xi * (H : ℝ) ^ 3 * (Fintype.card S : ℝ) ^ 3 * (Fintype.card A : ℝ) ^ 3 *
          Real.log ((H * Fintype.card S * Fintype.card A : ℝ) / δ)),
        C_K * (H : ℝ) ^ 3 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) *
          Real.log ((K * H : ℝ) / δ) / ε ^ 2 ≤ (K : ℝ) →
        C_N * √((H : ℝ) ^ 9 * (Fintype.card S : ℝ) ^ 7 * (Fintype.card A : ℝ) ^ 7 * (K : ℝ)) *
          Real.log ((H * Fintype.card S * Fintype.card A : ℝ) / δ) ≤ (N : ℝ) →
        (∀ h s a, 0 ≤ r h s a ∧ r h s a ≤ 1) →
        (∀ h s a, (1 / 2 : ℝ) * stageOneOneEmpOcc ξ data (optDetPolicy P r) h s a -
            ξ / (4 * (N : ℝ)) ≤
          detOcc P ρ (optDetPolicy P r) h s a) →
        (∀ h s a, detOcc P ρ (optDetPolicy P r) h s a ≤
          2 * stageOneOneEmpOcc ξ data (optDetPolicy P r) h s a +
            2 * stageOneOneLowVisitErr P ξ data (optDetPolicy P r) h s a + ξ / (4 * (N : ℝ))) →
        (∀ h : Fin H, ∑ s : S, ∑ a : A, stageOneOneLowVisitErr P ξ data (optDetPolicy P r) h s a ≤
          2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) / (K : ℝ) +
            13 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (H : ℝ) * ξ / (N : ℝ)) →
        let meanDHat := stageOneBehaviorMeanOcc K ξ data
        let Nhat : Fin H → S → A → ℕ := fun h s a ↦
          lowerSampleBoundNat K N ξ δ H (Fintype.card S) (Fintype.card A) (meanDHat h s a)
        let hNhat_le := lowerSampleBoundNat_le_of_params (K := K) (N := N) hH hHSA hδ0 hδ1 hc_xi
          hξ (stageOneBehaviorMeanOcc_nonneg K ξ data)
          (sum_stageOneBehaviorMeanOcc_le_one K hN
            (xi_nonneg_of_params hHSA hδ0 hδ1 (by linarith) hξ) data)
        let L : ℝ := Real.log ((K * H : ℝ) / δ)
        let αVar : ℝ := cb * L
        let αLin : ℝ := cb * (H : ℝ) * L
        let Phat := tapeEmpiricalKernel Nhat hNhat_le
        (transitionTapeMeasure (K := K) P).real {Z | ¬ (
          policyVInitial P r (detToMarkovPolicy (optDetPolicy P r)) ρ -
            detPolicyVInitial P r (offlinePolicy (Phat Z) Nhat r αVar αLin) ρ ≤ ε)} ≤ δ := by
  obtain ⟨C_K, C_N, hCK, hCN, hmain⟩ := stageTwo_singleReward_tape_regret_le hcb hc_xi
  refine ⟨C_K, C_N, hCK, hCN, ?_⟩
  intro H K N S A _ _ _ _ _ _ _ _ P ρ r data δ ξ ε hH hK hN hNKH hHSA hδ0 hδ1 hε0 hε1 hξ
    hK_thresh hN_thresh hr hocc_ge hocc_le he_sum
  have hξ_nn : 0 ≤ ξ := xi_nonneg_of_params hHSA hδ0 hδ1 (by linarith) hξ
  exact hmain hH hK hN hNKH hHSA hδ0 hδ1 hε0 hε1 hξ hK_thresh hN_thresh hr
    (stageOneBehaviorMeanOcc_nonneg K ξ data)
    (sum_stageOneBehaviorMeanOcc_le_one K hN hξ_nn data)
    (stageOneBehaviorMeanOcc_ratio_le hK hH hN hξ_nn data (optDetPolicy P r))
    hocc_ge hocc_le he_sum

/-- **Reward-free transition-tape Stage 2 regret specialized to `stageOneBehaviorMeanOcc`**:
discharges `meanDHat` nonnegativity, sum `≤ 1`, and Frank–Wolfe near-optimality automatically. -/
theorem stageTwo_rewardFree_behavior_tape_regret_le {cb c_xi : ℝ}
    (hcb : 64 ≤ cb) (hc_xi : 16 ≤ c_xi) :
    ∃ C_K C_N : ℝ, 0 < C_K ∧ 0 < C_N ∧
      ∀ {H K N : ℕ} {S A : Type*} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
        [DecidableEq S] [DecidableEq A] [MeasurableSpace S] [MeasurableSingletonClass S]
        {P : Fin H → S → A → PMF S} {ρ : PMF S} (data : StageOneOneData H N S A) {δ ξ ε : ℝ}
        (hH : 1 ≤ H) (hK : 1 ≤ K) (hN : 1 ≤ N) (_ : N ≤ K * H)
        (hHSA : 2 ≤ H * Fintype.card S * Fintype.card A)
        (hδ0 : 0 < δ) (hδ1 : δ < 1) (_ : 0 < ε) (_ : ε < 1)
        (hξ : ξ = c_xi * (H : ℝ) ^ 3 * (Fintype.card S : ℝ) ^ 3 * (Fintype.card A : ℝ) ^ 3 *
          Real.log ((H * Fintype.card S * Fintype.card A : ℝ) / δ)),
        C_K * (H : ℝ) ^ 3 * (Fintype.card S : ℝ) ^ 2 * (Fintype.card A : ℝ) *
          Real.log ((K * H : ℝ) / δ) / ε ^ 2 ≤ (K : ℝ) →
        C_N * √((H : ℝ) ^ 9 * (Fintype.card S : ℝ) ^ 7 * (Fintype.card A : ℝ) ^ 7 * (K : ℝ)) *
          Real.log ((H * Fintype.card S * Fintype.card A : ℝ) / δ) ≤ (N : ℝ) →
        (∀ (π : Fin H → S → A) h s a,
          (1 / 2 : ℝ) * stageOneOneEmpOcc ξ data π h s a - ξ / (4 * (N : ℝ)) ≤
            detOcc P ρ π h s a) →
        (∀ (π : Fin H → S → A) h s a, detOcc P ρ π h s a ≤
          2 * stageOneOneEmpOcc ξ data π h s a +
            2 * stageOneOneLowVisitErr P ξ data π h s a + ξ / (4 * (N : ℝ))) →
        (∀ (π : Fin H → S → A) (h : Fin H),
          ∑ s : S, ∑ a : A, stageOneOneLowVisitErr P ξ data π h s a ≤
            2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) / (K : ℝ) +
              13 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (H : ℝ) * ξ / (N : ℝ)) →
        let meanDHat := stageOneBehaviorMeanOcc K ξ data
        let Nhat : Fin H → S → A → ℕ := fun h s a ↦
          lowerSampleBoundNat K N ξ δ H (Fintype.card S) (Fintype.card A) (meanDHat h s a)
        let hNhat_le := lowerSampleBoundNat_le_of_params (K := K) (N := N) hH hHSA hδ0 hδ1 hc_xi
          hξ (stageOneBehaviorMeanOcc_nonneg K ξ data)
          (sum_stageOneBehaviorMeanOcc_le_one K hN
            (xi_nonneg_of_params hHSA hδ0 hδ1 (by linarith) hξ) data)
        let L : ℝ := Real.log ((K * H : ℝ) / δ)
        let αVar : ℝ := cb * (Fintype.card S : ℝ) * L
        let αLin : ℝ := cb * (Fintype.card S : ℝ) * (H : ℝ) * L
        let Phat := tapeEmpiricalKernel Nhat hNhat_le
        (transitionTapeMeasure (K := K) P).real {Z | ¬ (∀ r : Fin H → S → A → ℝ,
          (∀ h s a, 0 ≤ r h s a ∧ r h s a ≤ 1) →
          policyVInitial P r (detToMarkovPolicy (optDetPolicy P r)) ρ -
            detPolicyVInitial P r (offlinePolicy (Phat Z) Nhat r αVar αLin) ρ ≤ ε)} ≤ δ := by
  obtain ⟨C_K, C_N, hCK, hCN, hmain⟩ := stageTwo_rewardFree_tape_regret_le hcb hc_xi
  refine ⟨C_K, C_N, hCK, hCN, ?_⟩
  intro H K N S A _ _ _ _ _ _ _ _ P ρ data δ ξ ε hH hK hN hNKH hHSA hδ0 hδ1 hε0 hε1 hξ
    hK_thresh hN_thresh hocc_ge hocc_le he_sum
  have hξ_nn : 0 ≤ ξ := xi_nonneg_of_params hHSA hδ0 hδ1 (by linarith) hξ
  exact hmain hH hK hN hNKH hHSA hδ0 hδ1 hε0 hε1 hξ hK_thresh hN_thresh
    (stageOneBehaviorMeanOcc_nonneg K ξ data)
    (sum_stageOneBehaviorMeanOcc_le_one K hN hξ_nn data)
    (fun π ↦ stageOneBehaviorMeanOcc_ratio_le hK hH hN hξ_nn data π)
    hocc_ge hocc_le he_sum

/-! ### 5. Joint `[Nontrivial]` non-vacuity witness on `Fin 2` -/

section Witness

private lemma log_two_mul_nat_le_four_sqrt {K : ℕ} (hK : 1 ≤ K) :
    Real.log (2 * (K : ℝ)) ≤ 4 * √(K : ℝ) := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have ht_pos : 0 < √(2 * (K : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  have hlog_t : Real.log √(2 * (K : ℝ)) ≤ √(2 * (K : ℝ)) := by
    linarith [Real.log_le_sub_one_of_pos ht_pos]
  have hlog2 : Real.log (2 * (K : ℝ)) = 2 * Real.log √(2 * (K : ℝ)) := by
    conv_lhs => rw [← Real.sq_sqrt (show (0 : ℝ) ≤ 2 * (K : ℝ) by positivity)]
    rw [Real.log_pow]; norm_num
  have hsqrt2 : √(2 : ℝ) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have h2t : 2 * √(2 * (K : ℝ)) ≤ 4 * √(K : ℝ) := by
    rw [Real.sqrt_mul (by norm_num)]
    nlinarith only [hsqrt2, Real.sqrt_nonneg (K : ℝ)]
  linarith only [hlog2, hlog_t, h2t]

private lemma witness_K_thresh {K : ℕ} {C CK : ℝ} (hK : 1 ≤ K) (hC_pos : 0 < C)
    (hC_le : C ≤ CK) (hK_CK : (128 * CK) ^ 2 ≤ (K : ℝ)) {p : ℕ} (hp : p = 1 ∨ p = 2) :
    C * ((1 : ℕ) : ℝ) ^ 3 * (Fintype.card (Fin 2) : ℝ) ^ p * (Fintype.card (Fin 2) : ℝ) *
        Real.log (((K : ℝ) * (1 : ℕ) : ℝ) / (1 / 2)) / (1 / 2 : ℝ) ^ 2 ≤ (K : ℝ) := by
  have h1 : Real.log (((K : ℝ) * (1 : ℕ) : ℝ) / (1 / 2)) = Real.log (2 * (K : ℝ)) := by
    congr 1; ring
  have hlog_nn : 0 ≤ Real.log (2 * (K : ℝ)) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ K := Nat.one_le_cast.mpr hK; linarith)
  have h2 := log_two_mul_nat_le_four_sqrt hK
  have hsq : 128 * CK * √(K : ℝ) ≤ (K : ℝ) := by
    have hrt := Real.sqrt_le_sqrt hK_CK
    rw [Real.sqrt_sq (by linarith only [hC_pos, hC_le])] at hrt
    nlinarith only [hrt, Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) K),
      Real.sqrt_nonneg (K : ℝ)]
  have hpow : (2 : ℝ) ^ p ≤ 4 := by rcases hp with rfl | rfl <;> norm_num
  rw [h1]
  simp only [Fintype.card_fin, Nat.cast_one, Nat.cast_ofNat]
  have hCK_nn : 0 ≤ CK := by linarith only [hC_pos, hC_le]
  have hle1 : C * 1 ^ 3 * 2 ^ p * 2 * Real.log (2 * (K : ℝ)) / (1 / 2 : ℝ) ^ 2 ≤
      CK * 1 ^ 3 * 4 * 2 * (4 * √(K : ℝ)) / (1 / 2 : ℝ) ^ 2 := by gcongr
  linarith only [hle1, hsq, show CK * 1 ^ 3 * 4 * 2 * (4 * √(K : ℝ)) / (1 / 2 : ℝ) ^ 2 =
    128 * CK * √(K : ℝ) by ring]

/-- Joint `[Nontrivial]` non-vacuity witness on `S = Fin 2`, `A = Fin 2`, `H = 1` simultaneously
satisfying all hypotheses of `stageTwo_singleReward_tape_regret_le` (`cb = 10`) and
`stageTwo_rewardFree_tape_regret_le` (`cb = 64`), with both active (`1 ≤ Nhat 0 0 0`) and
inactive (`Nhat 0 1 1 = 0`) sample-count cells and small `transitionTapeMeasure` failure
probability `≤ 1 / 2`. -/
theorem exists_nontrivial_stageTwo_witness :
    ∃ (S A : Type) (_ : Fintype S) (_ : Fintype A) (_ : Nontrivial S) (_ : Nontrivial A)
      (_ : Nonempty A) (_ : DecidableEq S) (_ : DecidableEq A)
      (_ : MeasurableSpace S) (_ : MeasurableSingletonClass S)
      (H K N : ℕ) (P : Fin H → S → A → PMF S) (ρ : PMF S) (r : Fin H → S → A → ℝ)
      (meanDHat : Fin H → S → A → ℝ) (δ ξ ε : ℝ)
      (hH : 1 ≤ H) (_ : 1 ≤ K) (_ : 1 ≤ N) (_ : N ≤ K * H)
      (hHSA : 2 ≤ H * Fintype.card S * Fintype.card A)
      (hδ0 : 0 < δ) (hδ1 : δ < 1) (_ : 0 < ε) (_ : ε < 1)
      (hξ : ξ = 16 * (H : ℝ) ^ 3 * (Fintype.card S : ℝ) ^ 3 * (Fintype.card A : ℝ) ^ 3 *
        Real.log ((H * Fintype.card S * Fintype.card A : ℝ) / δ))
      (hmean_nn : ∀ h s a, 0 ≤ meanDHat h s a)
      (hmean_sum : ∀ h : Fin H, (∑ s : S, ∑ a : A, meanDHat h s a) ≤ 1),
      let Nhat : Fin H → S → A → ℕ := fun h s a ↦
        lowerSampleBoundNat K N ξ δ H (Fintype.card S) (Fintype.card A) (meanDHat h s a)
      let hNhat_le := lowerSampleBoundNat_le_of_params (K := K) (N := N) hH hHSA hδ0 hδ1 le_rfl
        hξ hmean_nn hmean_sum
      let L : ℝ := Real.log ((K * H : ℝ) / δ)
      let Phat := tapeEmpiricalKernel Nhat hNhat_le
      (transitionTapeMeasure (K := K) P).real {Z | ¬ (
        policyVInitial P r (detToMarkovPolicy (optDetPolicy P r)) ρ -
          detPolicyVInitial P r (offlinePolicy (Phat Z) Nhat r (10 * L) (10 * (H : ℝ) * L)) ρ ≤
            ε)} ≤ δ ∧
      (transitionTapeMeasure (K := K) P).real {Z | ¬ (∀ r' : Fin H → S → A → ℝ,
        (∀ h s a, 0 ≤ r' h s a ∧ r' h s a ≤ 1) →
        policyVInitial P r' (detToMarkovPolicy (optDetPolicy P r')) ρ -
          detPolicyVInitial P r' (offlinePolicy (Phat Z) Nhat r'
            (64 * (Fintype.card S : ℝ) * L) (64 * (Fintype.card S : ℝ) * (H : ℝ) * L)) ρ ≤
            ε)} ≤ δ ∧
      ∃ (h0 : Fin H) (s₀ s₁ : S) (a₀ a₁ : A),
        s₀ ≠ s₁ ∧ a₀ ≠ a₁ ∧ 1 ≤ Nhat h0 s₀ a₀ ∧ Nhat h0 s₁ a₁ = 0 := by
  obtain ⟨CK1, CN1, hCK1, hCN1, hsr⟩ := stageTwo_singleReward_tape_regret_le (cb := 10)
    (c_xi := 16) le_rfl le_rfl
  obtain ⟨CK2, CN2, hCK2, hCN2, hrf⟩ := stageTwo_rewardFree_tape_regret_le (cb := 64)
    (c_xi := 16) le_rfl le_rfl
  set CK := max CK1 CK2; set CN := max CN1 CN2
  let K : ℕ := max (10 ^ 14) (max ⌈(128 * CK) ^ 2⌉₊ ⌈(384 * CN) ^ 2⌉₊)
  have hK14 : 10 ^ 14 ≤ K := le_max_left _ _
  have hK1 : 1 ≤ K := (by decide : 1 ≤ 10 ^ 14).trans hK14
  have hK_r : (10 ^ 14 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK14
  have hK_CK : (128 * CK) ^ 2 ≤ (K : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_left _ _).trans (le_max_right _ _))
  have hK_CN : (384 * CN) ^ 2 ≤ (K : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans (le_max_right _ _))
  let P : Fin 1 → Fin 2 → Fin 2 → PMF (Fin 2) := fun _ _ _ ↦ PMF.pure 0
  let ρ : PMF (Fin 2) := PMF.pure 0
  let r : Fin 1 → Fin 2 → Fin 2 → ℝ := fun _ _ a ↦ if a = 0 then 1 else 0
  let meanDHat : Fin 1 → Fin 2 → Fin 2 → ℝ := fun _ s _ ↦ if s = 0 then 1 / 2 else 0
  let data : StageOneOneData 1 K (Fin 2) (Fin 2) := (fun _ ↦ 0, Fin.elim0)
  let ξ : ℝ := 16 * (1 : ℝ) ^ 3 * 2 ^ 3 * 2 ^ 3 * Real.log ((1 * 2 * 2 : ℝ) / (1 / 2))
  have hξ_eq : ξ = 16 * ((1 : ℕ) : ℝ) ^ 3 * (Fintype.card (Fin 2) : ℝ) ^ 3 *
      (Fintype.card (Fin 2) : ℝ) ^ 3 *
      Real.log (((1 : ℕ) * Fintype.card (Fin 2) * Fintype.card (Fin 2) : ℝ) / (1 / 2)) := by
    simp [ξ]
  have hmean_nn : ∀ h s a, 0 ≤ meanDHat h s a := fun _ s _ ↦ by
    dsimp [meanDHat]; split_ifs <;> norm_num
  have hmean_sum : ∀ h : Fin 1, ∑ s : Fin 2, ∑ a : Fin 2, meanDHat h s a ≤ 1 := fun _ ↦ by
    simp only [meanDHat, Fin.sum_univ_two]; norm_num
  have hlog8 : Real.log ((1 * 2 * 2 : ℝ) / (1 / 2)) < 3 := by
    rw [show (1 * 2 * 2 : ℝ) / (1 / 2) = 2 ^ 3 by norm_num, Real.log_pow]
    norm_num; linarith [Real.log_two_lt_d9]
  have hξ_lt : ξ < 3100 := by dsimp [ξ]; nlinarith only [hlog8]
  have hξ_nn : 0 ≤ ξ := xi_nonneg_of_params (by decide) (by norm_num) (by norm_num) (by norm_num)
    hξ_eq
  have hd_eq : ∀ (π : Fin 1 → Fin 2 → Fin 2) (h : Fin 1) (s : Fin 2) (a : Fin 2),
      stageOneOneEmpOcc ξ data π h s a = detOcc P ρ π h s a := by
    intro π h s a
    obtain rfl : h = 0 := Subsingleton.elim h 0
    have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hinit : initEmpStateDist data.1 s = (ρ s).toReal := by
      rw [initEmpStateDist_apply]; fin_cases s <;> simp [data, ρ, PMF.pure_apply, hK0]
    rw [stageOneOneEmpOcc_apply, empOcc_apply, detOcc_apply, Fin.castSucc_zero,
      empStateOcc_zero, detStateOcc_zero, hinit]
    simp only [eq_comm]
  have hnear : ∀ π : Fin 1 → Fin 2 → Fin 2,
      (∑ h : Fin 1, ∑ s : Fin 2, ∑ a : Fin 2,
        (1 / ((K : ℝ) * ((1 : ℕ) : ℝ)) + stageOneOneEmpOcc ξ data π h s a) /
          (1 / ((K : ℝ) * ((1 : ℕ) : ℝ)) + meanDHat h s a)) ≤
        2 * ((1 : ℕ) : ℝ) * (Fintype.card (Fin 2) : ℝ) * (Fintype.card (Fin 2) : ℝ) := by
    intro π
    simp only [Fin.sum_univ_one, Fin.sum_univ_two, Fintype.card_fin, Nat.cast_one,
      Nat.cast_ofNat]
    have hle1 : ∀ s a : Fin 2, stageOneOneEmpOcc ξ data π 0 s a ≤ 1 := fun s a ↦ by
      rw [hd_eq, detOcc_apply]; split_ifs
      · rw [Fin.castSucc_zero, detStateOcc_zero]
        exact (Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg)
          (Finset.mem_univ s)).trans_eq (PMF.sum_toReal_eq_one ρ)
      · norm_num
    have h0a (a : Fin 2) : (1 / ((K : ℝ) * 1) + stageOneOneEmpOcc ξ data π 0 0 a) /
        (1 / ((K : ℝ) * 1) + meanDHat 0 0 a) ≤ 2 := by
      rw [show meanDHat 0 0 a = 1 / 2 from rfl, div_le_iff₀ (by positivity)]
      have hKnn : (0 : ℝ) ≤ 1 / ((K : ℝ) * 1) := by positivity
      linarith only [hle1 0 a, hKnn]
    have h1a (a : Fin 2) : (1 / ((K : ℝ) * 1) + stageOneOneEmpOcc ξ data π 0 1 a) /
        (1 / ((K : ℝ) * 1) + meanDHat 0 1 a) = 1 := by
      have hd1 : stageOneOneEmpOcc ξ data π 0 1 a = 0 := by
        rw [hd_eq, detOcc_apply, Fin.castSucc_zero, detStateOcc_zero]; simp [ρ, PMF.pure_apply]
      rw [hd1, show meanDHat 0 1 a = 0 from rfl, add_zero, div_self (by positivity)]
    linarith only [h0a 0, h0a 1, h1a 0, h1a 1]
  have herr0 : ∀ (π : Fin 1 → Fin 2 → Fin 2) (h : Fin 1) s a,
      stageOneOneLowVisitErr P ξ data π h s a = 0 := fun π h s a ↦ by
    obtain rfl : h = 0 := Subsingleton.elim h 0
    rw [stageOneOneLowVisitErr_def]; simp
  have hK_thresh1 : CK1 * ((1 : ℕ) : ℝ) ^ 3 * (Fintype.card (Fin 2) : ℝ) *
      (Fintype.card (Fin 2) : ℝ) * Real.log (((K : ℝ) * (1 : ℕ) : ℝ) / (1 / 2)) /
        (1 / 2 : ℝ) ^ 2 ≤ (K : ℝ) := by
    simpa only [pow_one] using witness_K_thresh hK1 hCK1 (le_max_left _ _) hK_CK (Or.inl rfl)
  have hK_thresh2 := witness_K_thresh hK1 hCK2 (le_max_right _ _) hK_CK (Or.inr rfl)
  have hN_thresh (C : ℝ) (hC_pos : 0 < C) (hC_le : C ≤ CN) :
      C * √(((1 : ℕ) : ℝ) ^ 9 * (Fintype.card (Fin 2) : ℝ) ^ 7 *
          (Fintype.card (Fin 2) : ℝ) ^ 7 * (K : ℝ)) *
        Real.log (((1 : ℕ) * Fintype.card (Fin 2) * Fintype.card (Fin 2) : ℝ) / (1 / 2)) ≤
          (K : ℝ) := by
    have hsq : 384 * CN * √(K : ℝ) ≤ (K : ℝ) := by
      have hrt := Real.sqrt_le_sqrt hK_CN
      rw [Real.sqrt_sq (by linarith only [hC_pos, hC_le])] at hrt
      nlinarith only [hrt, Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) K),
        Real.sqrt_nonneg (K : ℝ)]
    have hrad : √(((1 : ℕ) : ℝ) ^ 9 * (Fintype.card (Fin 2) : ℝ) ^ 7 *
        (Fintype.card (Fin 2) : ℝ) ^ 7 * (K : ℝ)) = 128 * √(K : ℝ) := by
      simp only [Fintype.card_fin, Nat.cast_one, Nat.cast_ofNat]
      rw [show (1 : ℝ) ^ 9 * 2 ^ 7 * 2 ^ 7 * (K : ℝ) = 128 ^ 2 * (K : ℝ) by ring,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    have hlog_eq : Real.log (((1 : ℕ) * Fintype.card (Fin 2) * Fintype.card (Fin 2) : ℝ) /
        (1 / 2)) = Real.log ((1 * 2 * 2 : ℝ) / (1 / 2)) := by simp
    have hlog_nn : 0 ≤ Real.log ((1 * 2 * 2 : ℝ) / (1 / 2)) := Real.log_nonneg (by norm_num)
    rw [hrad, hlog_eq]
    have h1 : C * (128 * √(K : ℝ)) * Real.log ((1 * 2 * 2 : ℝ) / (1 / 2)) ≤
        CN * (128 * √(K : ℝ)) * 3 := by gcongr
    linarith only [h1, hsq]
  have hr_bd : ∀ h s a, 0 ≤ r h s a ∧ r h s a ≤ 1 := fun _ _ a ↦ by
    dsimp [r]; split_ifs <;> constructor <;> norm_num
  have hocc_ge_all : ∀ (π : Fin 1 → Fin 2 → Fin 2) h s a,
      (1 / 2 : ℝ) * stageOneOneEmpOcc ξ data π h s a - ξ / (4 * (K : ℝ)) ≤ detOcc P ρ π h s a :=
    fun π h s a ↦ by
      rw [hd_eq]
      have hd_nn : 0 ≤ detOcc P ρ π h s a := by rw [detOcc_def]; exact occ_nonneg _ _ _ _ _ _
      linarith only [hd_nn, div_nonneg hξ_nn (by positivity : (0 : ℝ) ≤ 4 * K)]
  have hocc_le_all : ∀ (π : Fin 1 → Fin 2 → Fin 2) h s a, detOcc P ρ π h s a ≤
      2 * stageOneOneEmpOcc ξ data π h s a + 2 * stageOneOneLowVisitErr P ξ data π h s a +
        ξ / (4 * (K : ℝ)) := fun π h s a ↦ by
    rw [hd_eq, herr0]
    have hd_nn : 0 ≤ detOcc P ρ π h s a := by rw [detOcc_def]; exact occ_nonneg _ _ _ _ _ _
    linarith only [hd_nn, div_nonneg hξ_nn (by positivity : (0 : ℝ) ≤ 4 * K)]
  have he_sum_all : ∀ (π : Fin 1 → Fin 2 → Fin 2) h,
      ∑ s : Fin 2, ∑ a : Fin 2, stageOneOneLowVisitErr P ξ data π h s a ≤
        2 * (Fintype.card (Fin 2) : ℝ) * (Fintype.card (Fin 2) : ℝ) / (K : ℝ) +
          13 * (Fintype.card (Fin 2) : ℝ) * (Fintype.card (Fin 2) : ℝ) * ((1 : ℕ) : ℝ) * ξ /
            (K : ℝ) := fun π h ↦ by
    simp_rw [herr0]; simp only [Finset.sum_const_zero]; positivity
  have hNKH : K ≤ K * 1 := (mul_one K).ge
  have hprob1 := hsr (H := 1) (K := K) (N := K) (P := P) (ρ := ρ) (r := r) (meanDHat := meanDHat)
    (data := data) (δ := 1 / 2) (ξ := ξ) (ε := 1 / 2) le_rfl hK1 hK1 hNKH (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hξ_eq hK_thresh1
    (hN_thresh CN1 hCN1 (le_max_left _ _)) hr_bd hmean_nn hmean_sum
    (hnear (optDetPolicy P r)) (hocc_ge_all _) (hocc_le_all _) (he_sum_all _)
  have hprob2 := hrf (H := 1) (K := K) (N := K) (P := P) (ρ := ρ) (meanDHat := meanDHat)
    (data := data) (δ := 1 / 2) (ξ := ξ) (ε := 1 / 2) le_rfl hK1 hK1 hNKH (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hξ_eq hK_thresh2
    (hN_thresh CN2 hCN2 (le_max_right _ _)) hmean_nn hmean_sum hnear hocc_ge_all hocc_le_all
    he_sum_all
  refine ⟨Fin 2, Fin 2, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, 1, K, K, P, ρ, r, meanDHat,
    1 / 2, ξ, 1 / 2, le_rfl, hK1, hK1, hNKH, by decide, by norm_num, by norm_num, by norm_num,
    by norm_num, hξ_eq, hmean_nn, hmean_sum, ?_, ?_,
    ⟨0, 0, 1, 0, 1, by decide, by decide, ?_, ?_⟩⟩
  · simpa only [Nat.cast_one] using hprob1
  · simpa only [Nat.cast_one] using hprob2
  · dsimp only
    rw [lowerSampleBoundNat_def, Nat.le_floor_iff (lowerSampleBoundReal_nonneg _ _ _ _ _ _ _ _),
      lowerSampleBoundReal_def, le_max_iff]
    left
    have hK_ne : (K : ℝ) ≠ 0 := by linarith only [hK_r]
    have hdiv : (K : ℝ) * ξ / (8 * (K : ℝ)) = ξ / 8 := by field_simp [hK_ne]
    simp only [Fintype.card_fin, show meanDHat 0 0 0 = 1 / 2 from rfl, Nat.cast_one,
      Nat.cast_ofNat]
    rw [hdiv]; linarith only [hK_r, hξ_lt, hlog8]
  · dsimp only
    rw [lowerSampleBoundNat_def, Nat.floor_eq_zero, lowerSampleBoundReal_def]
    have hK_ne : (K : ℝ) ≠ 0 := by linarith only [hK_r]
    have hdiv : (K : ℝ) * ξ / (8 * (K : ℝ)) = ξ / 8 := by field_simp [hK_ne]
    have hlog_nn : 0 ≤ Real.log (((1 : ℕ) * 2 * 2 : ℝ) / (1 / 2)) :=
      Real.log_nonneg (by norm_num)
    simp only [Fintype.card_fin, show meanDHat 0 1 1 = 0 from rfl, Nat.cast_one, Nat.cast_ofNat]
    rw [hdiv, max_eq_right (by linarith only [hξ_nn, hlog_nn])]; exact zero_lt_one

end Witness

end Papers.arxiv_2304_07278
