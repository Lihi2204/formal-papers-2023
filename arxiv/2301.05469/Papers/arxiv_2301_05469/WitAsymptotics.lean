module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Min Fu, Weidong Mei, Rui Zhang,
   "Multi-Active/Passive-IRS Enabled Wireless Information and Power Transfer: Active IRS
   Deployment and Performance Analysis", arXiv:2301.05469 (v1),
   https://arxiv.org/abs/2301.05469v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2301_05469.WitOptimization

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# WIT Optimal Index Properties and Large-`Np` Asymptotics

This module formalizes the qualitative properties of the WIT optimal AIRS deployment index `l₁⋆`
(half-array localization and monotonicity/anti-monotonicity in `Np` across Cases I and III) and
the large-`Np` asymptotic scaling and monotonicity of the received SNR `γ(l)` for
`arXiv:2301.05469v1` under standard Lean axioms.

## Main declarations

* **Optimal WIT deployment index properties**: `case1_iff_airsElements_lt`,
  `witContinuousOptIndex_gt_mid`, `witOptimalIndex_ge_mid`, `witOptimalIndex_ge_mid_nat`,
  `witContinuousOptIndex_lt_mid`, `witOptimalIndex_le_mid`,
  `witContinuousOptIndex_strictMono_Np`, `witOptimalIndex_mono_Np`,
  `witContinuousOptIndex_strictAnti_Np`, `witOptimalIndex_anti_Np`,
  `witContinuousOptIndex_strictMono_prod`, `witOptimalIndex_mono_prod`,
  `witContinuousOptIndex_strictAnti_prod`, `witOptimalIndex_anti_prod`.
* **Large-`Np` SNR scaling and monotonicity**: `gammaOpt_strictMono_Np`, `gammaOpt_mono_Np`,
  `tendsto_gammaOpt_ratio_left`, `tendsto_gammaOpt_ratio_right`, `tendsto_gammaOpt_ratio_mid`,
  `gammaOpt_asymptotic_mid_paperEq_counterexample`, `gammaOpt_le_asymptotic_left`,
  `gammaOpt_le_asymptotic_right`, `gammaOpt_isBigO_left`, `gammaOpt_isBigO_right`.

## Source correspondence

Corresponds to Sections III.A (asymptotic scaling) and III.C (optimal deployment properties) of
`Deployment_CL_final.tex` (`arXiv:2301.05469v1`):
* Equation (13): `gammaOpt_strictMono_Np`, `gammaOpt_mono_Np`,
  `tendsto_gammaOpt_ratio_left`, `tendsto_gammaOpt_ratio_right`, `tendsto_gammaOpt_ratio_mid`,
  `gammaOpt_asymptotic_mid_paperEq_counterexample`, `gammaOpt_le_asymptotic_left`,
  `gammaOpt_le_asymptotic_right`, `gammaOpt_isBigO_left`, `gammaOpt_isBigO_right`.
* Section III.C (`\label{Proposition: WIT}` remarks): `case1_iff_airsElements_lt`,
  `witContinuousOptIndex_gt_mid`, `witOptimalIndex_ge_mid`, `witOptimalIndex_ge_mid_nat`,
  `witContinuousOptIndex_lt_mid`, `witOptimalIndex_le_mid`,
  `witContinuousOptIndex_strictMono_Np`, `witOptimalIndex_mono_Np`,
  `witContinuousOptIndex_strictAnti_Np`, `witOptimalIndex_anti_Np`,
  `witContinuousOptIndex_strictMono_prod`, `witOptimalIndex_mono_prod`,
  `witContinuousOptIndex_strictAnti_prod`, `witOptimalIndex_anti_prod`.

## Formalization Notes

* Equation (13) (`\label{Eq:SNR-Np}`, line 229 of `Deployment_CL_final.tex`,
  `arXiv:2301.05469v1`): the second branch writes $\gamma(l) \to C_a N_a (N_p \kappa_I)^{2(J-l)} /
  \sigma^2$ for all $l \ge (J + 1)/2$. While the $\mathcal{O}(N_p^{2(J-l)})$ order holds for all
  $l \ge (J + 1)/2$ (`gammaOpt_le_asymptotic_right`, `gammaOpt_isBigO_right`) and the ratio limit
  $1$ holds for strict inequality $l > (J + 1)/2$ (`tendsto_gammaOpt_ratio_right`), at the exact
  midpoint $l = (J + 1)/2$ (for odd $J > 1$) both denominator terms
  $C_a (N_p \kappa_I)^{2(J-l)}$ and $C_t (N_p \kappa_I)^{2(l-1)}$ have equal order
  $(N_p \kappa_I)^{J-1}$, so the true asymptotic limit is
  $(C_a C_t / (C_a + C_t)) N_a (N_p \kappa_I)^{2(J-l)} / \sigma^2$ (`tendsto_gammaOpt_ratio_mid`),
  giving ratio $C_t / (C_a + C_t) \neq 1$. Verified at
  $C_a = C_t = \sigma^2 = \kappa_I = N_a = 1$, $J = 3$, $l = 2$ by
  `gammaOpt_asymptotic_mid_paperEq_counterexample`.
-/

public section

namespace Papers.arxiv_2301_05469

open Asymptotics Filter Topology
open scoped BigOperators

/-! ### Private Algebraic, Order, and Limit Helpers -/

section PrivateHelpers

private lemma prod_Np_kappaI_pos {κI : ℝ} {Np : ℕ} (hκI : 0 < κI) (hNp : 1 ≤ Np) :
    0 < (Np : ℝ) * κI :=
  mul_pos (Nat.cast_pos.mpr hNp) hκI

private lemma log_prod_Np_kappaI_neg {κI : ℝ} {Np : ℕ} (hκI : 0 < κI) (hNp : 1 ≤ Np)
    (hlt : (Np : ℝ) * κI < 1) :
    Real.log ((Np : ℝ) * κI) < 0 :=
  Real.log_neg (prod_Np_kappaI_pos hκI hNp) hlt

private lemma tendsto_natCast_mul_pow_neg_atTop {κI : ℝ} (hκI : 0 < κI) {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun Np : ℕ ↦ (((Np : ℝ) * κI) ^ k)⁻¹) atTop (𝓝 0) := by
  have h1 : Tendsto (fun Np : ℕ ↦ (Np : ℝ) * κI) atTop atTop :=
    Tendsto.atTop_mul_const hκI tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun Np : ℕ ↦ ((Np : ℝ) * κI) ^ k) atTop atTop :=
    (tendsto_pow_atTop (Nat.pos_iff_ne_zero.mp hk)).comp h1
  exact tendsto_inv_atTop_zero.comp h2

private lemma case1_threshold_iff_le_lTilde {Ca Ct κI : ℝ}
    (hCa : 0 < Ca) (hCt : 0 < Ct) (hκI : 0 < κI) {Np J : ℕ} (hNp : 1 ≤ Np) (hJ : 2 ≤ J)
    (hlt : (Np : ℝ) * κI < 1) :
    (Ca / Ct) ^ ((1 : ℝ) / (2 * ((J : ℝ) - 1))) * κI⁻¹ ≤ (Np : ℝ) ↔
      (J : ℝ) ≤ witContinuousOptIndex Ca Ct κI Np J := by
  have hb : 0 < (Np : ℝ) * κI := prod_Np_kappaI_pos hκI hNp
  have hlog_neg : Real.log ((Np : ℝ) * κI) < 0 := log_prod_Np_kappaI_neg hκI hNp hlt
  have hJ1 : (0 : ℝ) < (J : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
    linarith
  have h2J1 : 0 < 2 * ((J : ℝ) - 1) := by positivity
  have hratio_pos : 0 < Ca / Ct := div_pos hCa hCt
  have hrpow_pos : 0 < (Ca / Ct) ^ ((1 : ℝ) / (2 * ((J : ℝ) - 1))) :=
    Real.rpow_pos_of_pos hratio_pos _
  rw [← div_eq_mul_inv, div_le_iff₀ hκI,
    ← Real.log_le_log_iff hrpow_pos hb, Real.log_rpow hratio_pos,
    witContinuousOptIndex_eq_four_log hκI hNp]
  have h4log : 4 * Real.log ((Np : ℝ) * κI) < 0 := by linarith
  have hmul : (1 / (2 * ((J : ℝ) - 1))) * Real.log (Ca / Ct) ≤ Real.log ((Np : ℝ) * κI) ↔
      Real.log (Ca / Ct) ≤ 2 * ((J : ℝ) - 1) * Real.log ((Np : ℝ) * κI) := by
    rw [one_div, inv_mul_eq_div, div_le_iff₀ h2J1]
    constructor <;> intro h <;> linarith
  rw [hmul]
  conv_rhs => rw [← sub_nonneg]
  have hrew : ((J : ℝ) + 1) / 2 + Real.log (Ca / Ct) / (4 * Real.log ((Np : ℝ) * κI)) - (J : ℝ) =
      (Real.log (Ca / Ct) - 2 * ((J : ℝ) - 1) * Real.log ((Np : ℝ) * κI)) /
        (4 * Real.log ((Np : ℝ) * κI)) := by
    field_simp [hlog_neg.ne]; ring
  rw [hrew, div_nonneg_iff]
  constructor
  · intro h
    exact Or.inr ⟨sub_nonpos.mpr h, h4log.le⟩
  · intro h
    rcases h with ⟨_, hpos⟩ | ⟨hnum_le, _⟩
    · linarith
    · linarith

private lemma case3_threshold_iff_lTilde_le {Ca Ct κI : ℝ}
    (hCa : 0 < Ca) (hCt : 0 < Ct) (hκI : 0 < κI) {Np J : ℕ} (hNp : 1 ≤ Np) (hJ : 2 ≤ J)
    (hlt : (Np : ℝ) * κI < 1) :
    (Ct / Ca) ^ ((1 : ℝ) / (2 * ((J : ℝ) - 1))) * κI⁻¹ ≤ (Np : ℝ) ↔
      witContinuousOptIndex Ca Ct κI Np J ≤ 1 := by
  have hb : 0 < (Np : ℝ) * κI := prod_Np_kappaI_pos hκI hNp
  have hlog_neg : Real.log ((Np : ℝ) * κI) < 0 := log_prod_Np_kappaI_neg hκI hNp hlt
  have hJ1 : (0 : ℝ) < (J : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
    linarith
  have h2J1 : 0 < 2 * ((J : ℝ) - 1) := by positivity
  have hratio_pos : 0 < Ct / Ca := div_pos hCt hCa
  have hrpow_pos : 0 < (Ct / Ca) ^ ((1 : ℝ) / (2 * ((J : ℝ) - 1))) :=
    Real.rpow_pos_of_pos hratio_pos _
  rw [← div_eq_mul_inv, div_le_iff₀ hκI,
    ← Real.log_le_log_iff hrpow_pos hb, Real.log_rpow hratio_pos,
    witContinuousOptIndex_eq_four_log hκI hNp]
  have h4log : 4 * Real.log ((Np : ℝ) * κI) < 0 := by linarith
  have hlog_inv : Real.log (Ct / Ca) = -Real.log (Ca / Ct) := by
    rw [← inv_div Ca Ct, Real.log_inv]
  rw [hlog_inv]
  have hmul : (1 / (2 * ((J : ℝ) - 1))) * (-Real.log (Ca / Ct)) ≤ Real.log ((Np : ℝ) * κI) ↔
      -Real.log (Ca / Ct) ≤ 2 * ((J : ℝ) - 1) * Real.log ((Np : ℝ) * κI) := by
    rw [one_div, inv_mul_eq_div, div_le_iff₀ h2J1]
    constructor <;> intro h <;> linarith
  rw [hmul]
  conv_rhs => rw [← sub_nonneg]
  have hrew : (1 : ℝ) - (((J : ℝ) + 1) / 2 + Real.log (Ca / Ct) / (4 * Real.log ((Np : ℝ) * κI))) =
      ((-2 * ((J : ℝ) - 1)) * Real.log ((Np : ℝ) * κI) - Real.log (Ca / Ct)) /
        (4 * Real.log ((Np : ℝ) * κI)) := by
    field_simp [hlog_neg.ne]; ring
  rw [hrew, div_nonneg_iff]
  constructor
  · intro h
    exact Or.inr ⟨by linarith, h4log.le⟩
  · intro h
    rcases h with ⟨_, hpos⟩ | ⟨hnum_le, _⟩
    · linarith
    · linarith

private lemma witContinuousOptIndex_bounds_of_interior {Ca Ct κI : ℝ}
    (hCa : 0 < Ca) (hCt : 0 < Ct) (hκI : 0 < κI) {Np J : ℕ} (hNp : 1 ≤ Np) (hJ : 2 ≤ J)
    (hlt : (Np : ℝ) * κI < 1)
    (hnot1 : ¬(Ca < Ct ∧ (Ca / Ct) ^ ((1 : ℝ) / (2 * ((J : ℝ) - 1))) * κI⁻¹ ≤ (Np : ℝ)))
    (hnot3 : ¬(Ct < Ca ∧ (Ct / Ca) ^ ((1 : ℝ) / (2 * ((J : ℝ) - 1))) * κI⁻¹ ≤ (Np : ℝ))) :
    (1 : ℝ) < witContinuousOptIndex Ca Ct κI Np J ∧
      witContinuousOptIndex Ca Ct κI Np J < (J : ℝ) := by
  have hlog_neg : Real.log ((Np : ℝ) * κI) < 0 := log_prod_Np_kappaI_neg hκI hNp hlt
  have h4log : 4 * Real.log ((Np : ℝ) * κI) < 0 := by linarith
  have hJ_real : (2 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
  have hlT_eq := witContinuousOptIndex_eq_four_log (Ca := Ca) (Ct := Ct) hκI hNp J
  rcases lt_trichotomy Ca Ct with hlt_ab | heq_ab | hgt_ab
  · have hltJ : witContinuousOptIndex Ca Ct κI Np J < (J : ℝ) := by
      by_contra hge
      push Not at hge
      exact hnot1 ⟨hlt_ab, (case1_threshold_iff_le_lTilde hCa hCt hκI hNp hJ hlt).mpr hge⟩
    have hlog_ab : Real.log (Ca / Ct) < 0 :=
      Real.log_neg (div_pos hCa hCt) ((div_lt_one hCt).mpr hlt_ab)
    have hterm : 0 < Real.log (Ca / Ct) / (4 * Real.log ((Np : ℝ) * κI)) :=
      div_pos_of_neg_of_neg hlog_ab h4log
    refine ⟨?_, hltJ⟩
    linarith
  · rw [heq_ab, witContinuousOptIndex_def, div_self hCt.ne', Real.log_one, zero_div, add_zero]
    constructor <;> linarith
  · have hgt1 : (1 : ℝ) < witContinuousOptIndex Ca Ct κI Np J := by
      by_contra hle
      push Not at hle
      exact hnot3 ⟨hgt_ab, (case3_threshold_iff_lTilde_le hCa hCt hκI hNp hJ hlt).mpr hle⟩
    have hlog_ab : 0 < Real.log (Ca / Ct) :=
      Real.log_pos ((one_lt_div hCt).mpr hgt_ab)
    have hterm : Real.log (Ca / Ct) / (4 * Real.log ((Np : ℝ) * κI)) < 0 :=
      div_neg_of_pos_of_neg hlog_ab h4log
    refine ⟨hgt1, ?_⟩
    linarith

private lemma le_witArgMaxPair {Ca Ct σSq κI : ℝ} {Na Np J l0 l1 : ℕ} (hl01 : l0 ≤ l1) :
    l0 ≤ witArgMaxPair Ca Ct σSq κI Na Np J l0 l1 := by
  rw [witArgMaxPair_def]; split_ifs <;> omega

private lemma witArgMaxPair_le {Ca Ct σSq κI : ℝ} {Na Np J l0 l1 : ℕ} (hl01 : l0 ≤ l1) :
    witArgMaxPair Ca Ct σSq κI Na Np J l0 l1 ≤ l1 := by
  rw [witArgMaxPair_def]; split_ifs <;> omega

private lemma witArgMaxPair_eq_right_of_lt {Ca Ct σSq κI : ℝ} {Na Np J l0 l1 : ℕ}
    (hlt : gammaOpt Ca Ct σSq κI Na Np J l0 < gammaOpt Ca Ct σSq κI Na Np J l1) :
    witArgMaxPair Ca Ct σSq κI Na Np J l0 l1 = l1 := by
  rw [witArgMaxPair_def]; split_ifs <;> [linarith; rfl]

private lemma witArgMaxPair_eq_left_of_ge {Ca Ct σSq κI : ℝ} {Na Np J l0 l1 : ℕ}
    (hle : gammaOpt Ca Ct σSq κI Na Np J l1 ≤ gammaOpt Ca Ct σSq κI Na Np J l0) :
    witArgMaxPair Ca Ct σSq κI Na Np J l0 l1 = l0 := by
  rw [witArgMaxPair_def]
  split_ifs
  rfl

private lemma witDenomG_sub_succ {Ca Ct κI : ℝ} (hκI : 0 < κI) {Np J m : ℕ}
    (hNp : 1 ≤ Np) (hm : 1 ≤ m) (hmJ : m + 1 ≤ J) :
    let x := (Np : ℝ) * κI
    witDenomG Ca Ct 1 κI Np J m - witDenomG Ca Ct 1 κI Np J (m + 1) =
      (1 - x ^ 2) * (Ct * x ^ (2 * (m - 1)) - Ca * x ^ (2 * (J - m - 1))) := by
  dsimp only
  have hx : (Np : ℝ) * κI ≠ 0 := (prod_Np_kappaI_pos hκI hNp).ne'
  have h1 : ((Np : ℝ) * κI) ^ (2 * (J - 1)) =
      ((Np : ℝ) * κI) ^ (2 * (m - 1)) * ((Np : ℝ) * κI) ^ (2 * (J - m - 1)) *
        ((Np : ℝ) * κI) ^ 2 := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  have h3 : 2 * (m + 1 - 1) = 2 * (m - 1) + 2 := by omega
  rw [witDenomG_def, witDenomG_def, effectiveGainF_def, effectiveGainF_def, h3, pow_add, h1]
  field_simp [hx]
  ring

private lemma witDenomG_lt_iff_gammaOpt_lt {Ca Ct σSq κI : ℝ}
    (hCa : 0 < Ca) (hCt : 0 < Ct) (hσ : 0 < σSq) (hκI : 0 < κI)
    {Na Np J l₁ l₂ : ℕ} (hNa : 1 ≤ Na) (hNp : 1 ≤ Np)
    (hl₁ : 1 ≤ l₁) (hl₁J : l₁ ≤ J) (hl₂ : 1 ≤ l₂) (hl₂J : l₂ ≤ J) :
    gammaOpt Ca Ct σSq κI Na Np J l₁ < gammaOpt Ca Ct σSq κI Na Np J l₂ ↔
      witDenomG Ca Ct 1 κI Np J l₂ < witDenomG Ca Ct 1 κI Np J l₁ := by
  rw [← not_le, gammaOpt_le_gammaOpt_iff_witDenomG_le hCa hCt hσ (one_ne_zero (α := ℝ)) hκI
    hNa hNp hl₂ hl₂J hl₁ hl₁J, not_le]

private lemma gammaOpt_lt_succ_of_two_mul_eq {Ca Ct σSq κI : ℝ}
    (hCa : 0 < Ca) (hlt_ab : Ca < Ct) (hσ : 0 < σSq) (hκI : 0 < κI)
    {Na Np J m : ℕ} (hNa : 1 ≤ Na) (hNp : 1 ≤ Np) (hlt : (Np : ℝ) * κI < 1)
    (hm : 1 ≤ m) (hJ : J = 2 * m) :
    gammaOpt Ca Ct σSq κI Na Np J m < gammaOpt Ca Ct σSq κI Na Np J (m + 1) := by
  have hCt : 0 < Ct := hCa.trans hlt_ab
  have hmJ : m + 1 ≤ J := by omega
  have hm_le_J : m ≤ J := by omega
  have hlt_iff := witDenomG_lt_iff_gammaOpt_lt
    hCa hCt hσ hκI hNa hNp hm hm_le_J (by omega) hmJ
  rw [hlt_iff, ← sub_pos]
  have hx_pos : 0 < (Np : ℝ) * κI := prod_Np_kappaI_pos hκI hNp
  have hx2_lt : ((Np : ℝ) * κI) ^ 2 < 1 :=
    pow_lt_one₀ hx_pos.le hlt (by decide)
  have hsub := witDenomG_sub_succ (Ca := Ca) (Ct := Ct) hκI hNp hm hmJ
  dsimp only at hsub
  rw [show J - m - 1 = m - 1 by omega] at hsub
  rw [hsub]
  exact mul_pos (sub_pos.mpr hx2_lt)
    (sub_pos.mpr (mul_lt_mul_of_pos_right hlt_ab (pow_pos hx_pos _)))

private lemma gammaOpt_succ_lt_of_two_mul_eq {Ca Ct σSq κI : ℝ}
    (hCt : 0 < Ct) (hlt_ba : Ct < Ca) (hσ : 0 < σSq) (hκI : 0 < κI)
    {Na Np J m : ℕ} (hNa : 1 ≤ Na) (hNp : 1 ≤ Np) (hlt : (Np : ℝ) * κI < 1)
    (hm : 1 ≤ m) (hJ : J = 2 * m) :
    gammaOpt Ca Ct σSq κI Na Np J (m + 1) < gammaOpt Ca Ct σSq κI Na Np J m := by
  have hCa : 0 < Ca := hCt.trans hlt_ba
  have hmJ : m + 1 ≤ J := by omega
  have hm_le_J : m ≤ J := by omega
  have hlt_iff := witDenomG_lt_iff_gammaOpt_lt
    hCa hCt hσ hκI hNa hNp (by omega) hmJ hm hm_le_J
  rw [hlt_iff, ← sub_neg]
  have hx_pos : 0 < (Np : ℝ) * κI := prod_Np_kappaI_pos hκI hNp
  have hx2_lt : ((Np : ℝ) * κI) ^ 2 < 1 :=
    pow_lt_one₀ hx_pos.le hlt (by decide)
  have hsub := witDenomG_sub_succ (Ca := Ca) (Ct := Ct) hκI hNp hm hmJ
  dsimp only at hsub
  rw [show J - m - 1 = m - 1 by omega] at hsub
  rw [hsub]
  exact mul_neg_of_pos_of_neg (sub_pos.mpr hx2_lt)
    (sub_neg.mpr (mul_lt_mul_of_pos_right hlt_ba (pow_pos hx_pos _)))

private lemma gammaOpt_lt_succ_mono_Np {Ca Ct σSq κI : ℝ}
    (hCa : 0 < Ca) (hCt : 0 < Ct) (hσ : 0 < σSq) (hκI : 0 < κI)
    {Na Np₁ Np₂ J m : ℕ} (hNa : 1 ≤ Na) (hNp₁ : 1 ≤ Np₁) (h12 : Np₁ < Np₂)
    (hlt₂ : (Np₂ : ℝ) * κI < 1) (hm : 1 ≤ m) (hmJ : m + 1 ≤ J) (hmid : J ≤ 2 * m)
    (hgamma : gammaOpt Ca Ct σSq κI Na Np₁ J m < gammaOpt Ca Ct σSq κI Na Np₁ J (m + 1)) :
    gammaOpt Ca Ct σSq κI Na Np₂ J m < gammaOpt Ca Ct σSq κI Na Np₂ J (m + 1) := by
  have hNp₂ : 1 ≤ Np₂ := hNp₁.trans h12.le
  have hm_le_J : m ≤ J := by omega
  have hx₁ : 0 < (Np₁ : ℝ) * κI := prod_Np_kappaI_pos hκI hNp₁
  have hx₂ : 0 < (Np₂ : ℝ) * κI := prod_Np_kappaI_pos hκI hNp₂
  have hx12 : (Np₁ : ℝ) * κI < (Np₂ : ℝ) * κI :=
    mul_lt_mul_of_pos_right (Nat.cast_lt.mpr h12) hκI
  have hx₁2_lt : ((Np₁ : ℝ) * κI) ^ 2 < 1 :=
    pow_lt_one₀ hx₁.le (hx12.trans hlt₂) (by decide)
  have hx₂2_lt : ((Np₂ : ℝ) * κI) ^ 2 < 1 :=
    pow_lt_one₀ hx₂.le hlt₂ (by decide)
  have hiff₁ := witDenomG_lt_iff_gammaOpt_lt
    hCa hCt hσ hκI hNa hNp₁ hm hm_le_J (by omega) hmJ
  have hiff₂ := witDenomG_lt_iff_gammaOpt_lt
    hCa hCt hσ hκI hNa hNp₂ hm hm_le_J (by omega) hmJ
  rw [hiff₁, ← sub_pos] at hgamma
  rw [hiff₂, ← sub_pos]
  have hexp : 2 * (m - 1) = 2 * (J - m - 1) + 2 * (2 * m - J) := by omega
  have hsub₁ := witDenomG_sub_succ (Ca := Ca) (Ct := Ct) hκI hNp₁ hm hmJ
  have hsub₂ := witDenomG_sub_succ (Ca := Ca) (Ct := Ct) hκI hNp₂ hm hmJ
  dsimp only at hsub₁ hsub₂
  have hfac₁ : 0 < (1 - ((Np₁ : ℝ) * κI) ^ 2) * ((Np₁ : ℝ) * κI) ^ (2 * (J - m - 1)) :=
    mul_pos (sub_pos.mpr hx₁2_lt) (pow_pos hx₁ _)
  have hrew₁ : witDenomG Ca Ct 1 κI Np₁ J m - witDenomG Ca Ct 1 κI Np₁ J (m + 1) =
      ((1 - ((Np₁ : ℝ) * κI) ^ 2) * ((Np₁ : ℝ) * κI) ^ (2 * (J - m - 1))) *
        (Ct * ((Np₁ : ℝ) * κI) ^ (2 * (2 * m - J)) - Ca) := by
    rw [hsub₁, hexp, pow_add]; ring
  have hterm₁ : 0 < Ct * ((Np₁ : ℝ) * κI) ^ (2 * (2 * m - J)) - Ca :=
    pos_of_mul_pos_right (hrew₁ ▸ hgamma) hfac₁.le
  have hpow_le : ((Np₁ : ℝ) * κI) ^ (2 * (2 * m - J)) ≤
      ((Np₂ : ℝ) * κI) ^ (2 * (2 * m - J)) := pow_le_pow_left₀ hx₁.le hx12.le _
  have hfac₂ : 0 < (1 - ((Np₂ : ℝ) * κI) ^ 2) * ((Np₂ : ℝ) * κI) ^ (2 * (J - m - 1)) :=
    mul_pos (sub_pos.mpr hx₂2_lt) (pow_pos hx₂ _)
  have hrew₂ : witDenomG Ca Ct 1 κI Np₂ J m - witDenomG Ca Ct 1 κI Np₂ J (m + 1) =
      ((1 - ((Np₂ : ℝ) * κI) ^ 2) * ((Np₂ : ℝ) * κI) ^ (2 * (J - m - 1))) *
        (Ct * ((Np₂ : ℝ) * κI) ^ (2 * (2 * m - J)) - Ca) := by
    rw [hsub₂, hexp, pow_add]; ring
  rw [hrew₂]
  exact mul_pos hfac₂ (by nlinarith)

private lemma gammaOpt_succ_le_anti_Np {Ca Ct σSq κI : ℝ}
    (hCa : 0 < Ca) (hCt : 0 < Ct) (hσ : 0 < σSq) (hκI : 0 < κI)
    {Na Np₁ Np₂ J m : ℕ} (hNa : 1 ≤ Na) (hNp₁ : 1 ≤ Np₁) (h12 : Np₁ < Np₂)
    (hlt₂ : (Np₂ : ℝ) * κI < 1) (hm : 1 ≤ m) (hmJ : m + 1 ≤ J) (hmid : 2 * m ≤ J)
    (hgamma : gammaOpt Ca Ct σSq κI Na Np₁ J (m + 1) ≤ gammaOpt Ca Ct σSq κI Na Np₁ J m) :
    gammaOpt Ca Ct σSq κI Na Np₂ J (m + 1) ≤ gammaOpt Ca Ct σSq κI Na Np₂ J m := by
  have hNp₂ : 1 ≤ Np₂ := hNp₁.trans h12.le
  have hm_le_J : m ≤ J := by omega
  have hx₁ : 0 < (Np₁ : ℝ) * κI := prod_Np_kappaI_pos hκI hNp₁
  have hx₂ : 0 < (Np₂ : ℝ) * κI := prod_Np_kappaI_pos hκI hNp₂
  have hx12 : (Np₁ : ℝ) * κI < (Np₂ : ℝ) * κI :=
    mul_lt_mul_of_pos_right (Nat.cast_lt.mpr h12) hκI
  have hx₁2_lt : ((Np₁ : ℝ) * κI) ^ 2 < 1 :=
    pow_lt_one₀ hx₁.le (hx12.trans hlt₂) (by decide)
  have hx₂2_lt : ((Np₂ : ℝ) * κI) ^ 2 < 1 :=
    pow_lt_one₀ hx₂.le hlt₂ (by decide)
  have hiff₁ := gammaOpt_le_gammaOpt_iff_witDenomG_le
    hCa hCt hσ (one_ne_zero (α := ℝ)) hκI hNa hNp₁ (by omega) hmJ hm hm_le_J
  have hiff₂ := gammaOpt_le_gammaOpt_iff_witDenomG_le
    hCa hCt hσ (one_ne_zero (α := ℝ)) hκI hNa hNp₂ (by omega) hmJ hm hm_le_J
  rw [hiff₁, ← sub_nonpos] at hgamma
  rw [hiff₂, ← sub_nonpos]
  have hexp : 2 * (J - m - 1) = 2 * (m - 1) + 2 * (J - 2 * m) := by omega
  have hsub₁ := witDenomG_sub_succ (Ca := Ca) (Ct := Ct) hκI hNp₁ hm hmJ
  have hsub₂ := witDenomG_sub_succ (Ca := Ca) (Ct := Ct) hκI hNp₂ hm hmJ
  dsimp only at hsub₁ hsub₂
  have hfac₁ : 0 < (1 - ((Np₁ : ℝ) * κI) ^ 2) * ((Np₁ : ℝ) * κI) ^ (2 * (m - 1)) :=
    mul_pos (sub_pos.mpr hx₁2_lt) (pow_pos hx₁ _)
  have hrew₁ : witDenomG Ca Ct 1 κI Np₁ J m - witDenomG Ca Ct 1 κI Np₁ J (m + 1) =
      ((1 - ((Np₁ : ℝ) * κI) ^ 2) * ((Np₁ : ℝ) * κI) ^ (2 * (m - 1))) *
        (Ct - Ca * ((Np₁ : ℝ) * κI) ^ (2 * (J - 2 * m))) := by
    rw [hsub₁, hexp, pow_add]; ring
  have hterm₁ : Ct - Ca * ((Np₁ : ℝ) * κI) ^ (2 * (J - 2 * m)) ≤ 0 :=
    nonpos_of_mul_nonpos_right (hrew₁ ▸ hgamma) hfac₁
  have hpow_le : ((Np₁ : ℝ) * κI) ^ (2 * (J - 2 * m)) ≤
      ((Np₂ : ℝ) * κI) ^ (2 * (J - 2 * m)) := pow_le_pow_left₀ hx₁.le hx12.le _
  have hfac₂ : 0 < (1 - ((Np₂ : ℝ) * κI) ^ 2) * ((Np₂ : ℝ) * κI) ^ (2 * (m - 1)) :=
    mul_pos (sub_pos.mpr hx₂2_lt) (pow_pos hx₂ _)
  have hrew₂ : witDenomG Ca Ct 1 κI Np₂ J m - witDenomG Ca Ct 1 κI Np₂ J (m + 1) =
      ((1 - ((Np₂ : ℝ) * κI) ^ 2) * ((Np₂ : ℝ) * κI) ^ (2 * (m - 1))) *
        (Ct - Ca * ((Np₂ : ℝ) * κI) ^ (2 * (J - 2 * m))) := by
    rw [hsub₂, hexp, pow_add]; ring
  rw [hrew₂]
  exact mul_nonpos_of_nonneg_of_nonpos hfac₂.le (by nlinarith)

private lemma floor_ceil_overlap {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hov : Nat.floor b < Nat.ceil a) :
    Nat.floor b = Nat.floor a ∧ Nat.ceil a = Nat.floor a + 1 ∧ Nat.ceil b = Nat.floor a + 1 := by
  have hfl : Nat.floor a ≤ Nat.floor b := Nat.floor_mono hab.le
  have hce1 : Nat.ceil a ≤ Nat.floor a + 1 := by
    refine Nat.ceil_le.mpr ?_
    push_cast
    exact (Nat.lt_floor_add_one a).le
  have h1 : Nat.floor b = Nat.floor a := by omega
  have h2 : Nat.ceil a = Nat.floor a + 1 := by omega
  have h3 : Nat.floor a + 1 ≤ Nat.ceil b :=
    Nat.succ_le_of_lt (Nat.lt_ceil.mpr (lt_of_le_of_lt (Nat.floor_le ha) hab))
  have h4 : Nat.ceil b ≤ Nat.floor a + 1 := by
    rw [← h1]
    refine Nat.ceil_le.mpr ?_
    push_cast
    exact (Nat.lt_floor_add_one b).le
  exact ⟨h1, h2, by omega⟩

private lemma witOptimalIndex_eq_of_prod_eq {Ca Ct σSq κI₁ κI₂ : ℝ}
    (hκI₁ : 0 < κI₁) (hκI₂ : 0 < κI₂) {Na Np₁ Np₂ J : ℕ}
    (heq : (Np₁ : ℝ) * κI₁ = (Np₂ : ℝ) * κI₂) :
    witOptimalIndex Ca Ct σSq κI₁ Na Np₁ J = witOptimalIndex Ca Ct σSq κI₂ Na Np₂ J := by
  have hthr (r : ℝ) : r * κI₁⁻¹ ≤ (Np₁ : ℝ) ↔ r * κI₂⁻¹ ≤ (Np₂ : ℝ) := by
    rw [← div_eq_mul_inv, div_le_iff₀ hκI₁, ← div_eq_mul_inv, div_le_iff₀ hκI₂, heq]
  simp only [witOptimalIndex_def, witContinuousOptIndex_def, witArgMaxPair_def, gammaOpt_def,
    hthr, heq]

private lemma gammaOpt_lt_succ_mono_prod {Ca Ct σSq κI₁ κI₂ : ℝ}
    (hCa : 0 < Ca) (hCt : 0 < Ct) (hσ : 0 < σSq) (hκI₁ : 0 < κI₁) (hκI₂ : 0 < κI₂)
    {Na Np₁ Np₂ J m : ℕ} (hNa : 1 ≤ Na) (hNp₁ : 1 ≤ Np₁) (hNp₂ : 1 ≤ Np₂)
    (h12 : (Np₁ : ℝ) * κI₁ < (Np₂ : ℝ) * κI₂) (hlt₂ : (Np₂ : ℝ) * κI₂ < 1)
    (hm : 1 ≤ m) (hmJ : m + 1 ≤ J) (hmid : J ≤ 2 * m)
    (hgamma : gammaOpt Ca Ct σSq κI₁ Na Np₁ J m < gammaOpt Ca Ct σSq κI₁ Na Np₁ J (m + 1)) :
    gammaOpt Ca Ct σSq κI₂ Na Np₂ J m < gammaOpt Ca Ct σSq κI₂ Na Np₂ J (m + 1) := by
  have hm_le_J : m ≤ J := by omega
  have hx₁ : 0 < (Np₁ : ℝ) * κI₁ := prod_Np_kappaI_pos hκI₁ hNp₁
  have hx₂ : 0 < (Np₂ : ℝ) * κI₂ := prod_Np_kappaI_pos hκI₂ hNp₂
  have hx₁2_lt : ((Np₁ : ℝ) * κI₁) ^ 2 < 1 :=
    pow_lt_one₀ hx₁.le (h12.trans hlt₂) (by decide)
  have hx₂2_lt : ((Np₂ : ℝ) * κI₂) ^ 2 < 1 :=
    pow_lt_one₀ hx₂.le hlt₂ (by decide)
  have hiff₁ := witDenomG_lt_iff_gammaOpt_lt
    hCa hCt hσ hκI₁ hNa hNp₁ hm hm_le_J (by omega) hmJ
  have hiff₂ := witDenomG_lt_iff_gammaOpt_lt
    hCa hCt hσ hκI₂ hNa hNp₂ hm hm_le_J (by omega) hmJ
  rw [hiff₁, ← sub_pos] at hgamma
  rw [hiff₂, ← sub_pos]
  have hexp : 2 * (m - 1) = 2 * (J - m - 1) + 2 * (2 * m - J) := by omega
  have hsub₁ := witDenomG_sub_succ (Ca := Ca) (Ct := Ct) hκI₁ hNp₁ hm hmJ
  have hsub₂ := witDenomG_sub_succ (Ca := Ca) (Ct := Ct) hκI₂ hNp₂ hm hmJ
  dsimp only at hsub₁ hsub₂
  have hfac₁ : 0 < (1 - ((Np₁ : ℝ) * κI₁) ^ 2) * ((Np₁ : ℝ) * κI₁) ^ (2 * (J - m - 1)) :=
    mul_pos (sub_pos.mpr hx₁2_lt) (pow_pos hx₁ _)
  have hrew₁ : witDenomG Ca Ct 1 κI₁ Np₁ J m - witDenomG Ca Ct 1 κI₁ Np₁ J (m + 1) =
      ((1 - ((Np₁ : ℝ) * κI₁) ^ 2) * ((Np₁ : ℝ) * κI₁) ^ (2 * (J - m - 1))) *
        (Ct * ((Np₁ : ℝ) * κI₁) ^ (2 * (2 * m - J)) - Ca) := by
    rw [hsub₁, hexp, pow_add]; ring
  have hterm₁ : 0 < Ct * ((Np₁ : ℝ) * κI₁) ^ (2 * (2 * m - J)) - Ca :=
    pos_of_mul_pos_right (hrew₁ ▸ hgamma) hfac₁.le
  have hpow_le : ((Np₁ : ℝ) * κI₁) ^ (2 * (2 * m - J)) ≤
      ((Np₂ : ℝ) * κI₂) ^ (2 * (2 * m - J)) := pow_le_pow_left₀ hx₁.le h12.le _
  have hfac₂ : 0 < (1 - ((Np₂ : ℝ) * κI₂) ^ 2) * ((Np₂ : ℝ) * κI₂) ^ (2 * (J - m - 1)) :=
    mul_pos (sub_pos.mpr hx₂2_lt) (pow_pos hx₂ _)
  have hrew₂ : witDenomG Ca Ct 1 κI₂ Np₂ J m - witDenomG Ca Ct 1 κI₂ Np₂ J (m + 1) =
      ((1 - ((Np₂ : ℝ) * κI₂) ^ 2) * ((Np₂ : ℝ) * κI₂) ^ (2 * (J - m - 1))) *
        (Ct * ((Np₂ : ℝ) * κI₂) ^ (2 * (2 * m - J)) - Ca) := by
    rw [hsub₂, hexp, pow_add]; ring
  rw [hrew₂]
  exact mul_pos hfac₂ (by nlinarith)

private lemma gammaOpt_succ_le_anti_prod {Ca Ct σSq κI₁ κI₂ : ℝ}
    (hCa : 0 < Ca) (hCt : 0 < Ct) (hσ : 0 < σSq) (hκI₁ : 0 < κI₁) (hκI₂ : 0 < κI₂)
    {Na Np₁ Np₂ J m : ℕ} (hNa : 1 ≤ Na) (hNp₁ : 1 ≤ Np₁) (hNp₂ : 1 ≤ Np₂)
    (h12 : (Np₁ : ℝ) * κI₁ < (Np₂ : ℝ) * κI₂) (hlt₂ : (Np₂ : ℝ) * κI₂ < 1)
    (hm : 1 ≤ m) (hmJ : m + 1 ≤ J) (hmid : 2 * m ≤ J)
    (hgamma : gammaOpt Ca Ct σSq κI₁ Na Np₁ J (m + 1) ≤ gammaOpt Ca Ct σSq κI₁ Na Np₁ J m) :
    gammaOpt Ca Ct σSq κI₂ Na Np₂ J (m + 1) ≤ gammaOpt Ca Ct σSq κI₂ Na Np₂ J m := by
  have hm_le_J : m ≤ J := by omega
  have hx₁ : 0 < (Np₁ : ℝ) * κI₁ := prod_Np_kappaI_pos hκI₁ hNp₁
  have hx₂ : 0 < (Np₂ : ℝ) * κI₂ := prod_Np_kappaI_pos hκI₂ hNp₂
  have hx₁2_lt : ((Np₁ : ℝ) * κI₁) ^ 2 < 1 :=
    pow_lt_one₀ hx₁.le (h12.trans hlt₂) (by decide)
  have hx₂2_lt : ((Np₂ : ℝ) * κI₂) ^ 2 < 1 :=
    pow_lt_one₀ hx₂.le hlt₂ (by decide)
  have hiff₁ := gammaOpt_le_gammaOpt_iff_witDenomG_le
    hCa hCt hσ (one_ne_zero (α := ℝ)) hκI₁ hNa hNp₁ (by omega) hmJ hm hm_le_J
  have hiff₂ := gammaOpt_le_gammaOpt_iff_witDenomG_le
    hCa hCt hσ (one_ne_zero (α := ℝ)) hκI₂ hNa hNp₂ (by omega) hmJ hm hm_le_J
  rw [hiff₁, ← sub_nonpos] at hgamma
  rw [hiff₂, ← sub_nonpos]
  have hexp : 2 * (J - m - 1) = 2 * (m - 1) + 2 * (J - 2 * m) := by omega
  have hsub₁ := witDenomG_sub_succ (Ca := Ca) (Ct := Ct) hκI₁ hNp₁ hm hmJ
  have hsub₂ := witDenomG_sub_succ (Ca := Ca) (Ct := Ct) hκI₂ hNp₂ hm hmJ
  dsimp only at hsub₁ hsub₂
  have hfac₁ : 0 < (1 - ((Np₁ : ℝ) * κI₁) ^ 2) * ((Np₁ : ℝ) * κI₁) ^ (2 * (m - 1)) :=
    mul_pos (sub_pos.mpr hx₁2_lt) (pow_pos hx₁ _)
  have hrew₁ : witDenomG Ca Ct 1 κI₁ Np₁ J m - witDenomG Ca Ct 1 κI₁ Np₁ J (m + 1) =
      ((1 - ((Np₁ : ℝ) * κI₁) ^ 2) * ((Np₁ : ℝ) * κI₁) ^ (2 * (m - 1))) *
        (Ct - Ca * ((Np₁ : ℝ) * κI₁) ^ (2 * (J - 2 * m))) := by
    rw [hsub₁, hexp, pow_add]; ring
  have hterm₁ : Ct - Ca * ((Np₁ : ℝ) * κI₁) ^ (2 * (J - 2 * m)) ≤ 0 :=
    nonpos_of_mul_nonpos_right (hrew₁ ▸ hgamma) hfac₁
  have hpow_le : ((Np₁ : ℝ) * κI₁) ^ (2 * (J - 2 * m)) ≤
      ((Np₂ : ℝ) * κI₂) ^ (2 * (J - 2 * m)) := pow_le_pow_left₀ hx₁.le h12.le _
  have hfac₂ : 0 < (1 - ((Np₂ : ℝ) * κI₂) ^ 2) * ((Np₂ : ℝ) * κI₂) ^ (2 * (m - 1)) :=
    mul_pos (sub_pos.mpr hx₂2_lt) (pow_pos hx₂ _)
  have hrew₂ : witDenomG Ca Ct 1 κI₂ Np₂ J m - witDenomG Ca Ct 1 κI₂ Np₂ J (m + 1) =
      ((1 - ((Np₂ : ℝ) * κI₂) ^ 2) * ((Np₂ : ℝ) * κI₂) ^ (2 * (m - 1))) *
        (Ct - Ca * ((Np₂ : ℝ) * κI₂) ^ (2 * (J - 2 * m))) := by
    rw [hsub₂, hexp, pow_add]; ring
  rw [hrew₂]
  exact mul_nonpos_of_nonneg_of_nonpos hfac₂.le (by nlinarith)

end PrivateHelpers

/-! ### 1. Qualitative Properties of Optimal WIT Index `l₁⋆` (Section III.C) -/

section WitOptimalIndexRemarks

/-- Case I (`Ca < Ct`) holds if and only if the number of AIRS elements `Na` satisfies
`Na < Pt * M * κB ^ 2 / (Pa * κU ^ 2)` (Section III.C). -/
theorem case1_iff_airsElements_lt {Pa Pt κB κU : ℝ} (hPa : 0 < Pa) (hκU : κU ≠ 0)
    {Na M : ℕ} :
    channelConstCa Pa Na κU < channelConstCt Pt M κB ↔
      (Na : ℝ) < (Pt * (M : ℝ) * κB ^ 2) / (Pa * κU ^ 2) := by
  rw [channelConstCa_def, channelConstCt_def,
    lt_div_iff₀ (mul_pos hPa (sq_pos_of_ne_zero hκU))]
  constructor <;> intro h <;> linarith

/-- In Case I (`0 < Ca < Ct`), when `0 < Np * κI < 1`, the continuous relaxation stationary point
`witContinuousOptIndex` lies strictly above `(J + 1) / 2` (Section III.C). -/
theorem witContinuousOptIndex_gt_mid {Ca Ct κI : ℝ}
    (hCa : 0 < Ca) (hlt_ab : Ca < Ct) (hκI : 0 < κI)
    {Np : ℕ} (hNp : 1 ≤ Np) (hlt : (Np : ℝ) * κI < 1) (J : ℕ) :
    ((J : ℝ) + 1) / 2 < witContinuousOptIndex Ca Ct κI Np J := by
  have hCt : 0 < Ct := hCa.trans hlt_ab
  have hlog_ab : Real.log (Ca / Ct) < 0 :=
    Real.log_neg (div_pos hCa hCt) ((div_lt_one hCt).mpr hlt_ab)
  have hlog_x : Real.log ((Np : ℝ) * κI) < 0 := log_prod_Np_kappaI_neg hκI hNp hlt
  have hterm : 0 < Real.log (Ca / Ct) / (4 * Real.log ((Np : ℝ) * κI)) :=
    div_pos_of_neg_of_neg hlog_ab (by linarith)
  rw [witContinuousOptIndex_eq_four_log hκI hNp J]
  linarith

/-- In Case I (`0 < Ca < Ct`), when `0 < Np * κI < 1` and `1 ≤ Na, 1 ≤ J`, the optimal WIT AIRS
index lies in the second half of the IRSs: `(J + 1) / 2 ≤ (witOptimalIndex ... : ℝ)`
(Section III.C). -/
theorem witOptimalIndex_ge_mid {Ca Ct σSq κI : ℝ}
    (hCa : 0 < Ca) (hlt_ab : Ca < Ct) (hσ : 0 < σSq) (hκI : 0 < κI)
    {Na Np J : ℕ} (hNa : 1 ≤ Na) (hNp : 1 ≤ Np) (hJ : 1 ≤ J) (hlt : (Np : ℝ) * κI < 1) :
    ((J : ℝ) + 1) / 2 ≤ (witOptimalIndex Ca Ct σSq κI Na Np J : ℝ) := by
  rw [witOptimalIndex_def]
  by_cases hJ1 : J ≤ 1
  · have hJ_eq : J = 1 := by omega
    subst hJ_eq
    rw [ite_eq_left hJ1]
    norm_num
  · have hJ2 : 2 ≤ J := by omega
    rw [ite_eq_right hJ1, ite_eq_left hlt_ab]
    by_cases hthr : (Ca / Ct) ^ ((1 : ℝ) / (2 * ((J : ℝ) - 1))) * κI⁻¹ ≤ (Np : ℝ)
    · rw [ite_eq_left hthr]
      have hJ_real : (2 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ2
      linarith
    · rw [ite_eq_right hthr]
      set lTilde := witContinuousOptIndex Ca Ct κI Np J
      set l0 := Nat.floor lTilde
      set l1 := Nat.ceil lTilde
      have hmid_lt : ((J : ℝ) + 1) / 2 < lTilde :=
        witContinuousOptIndex_gt_mid hCa hlt_ab hκI hNp hlt J
      rcases le_or_gt (((J : ℝ) + 1) / 2) (l0 : ℝ) with hle0 | hgt0
      · exact hle0.trans (by exact_mod_cast le_witArgMaxPair (Nat.floor_le_ceil lTilde))
      · have hlT_lt : lTilde < (l0 : ℝ) + 1 := Nat.lt_floor_add_one lTilde
        have h2l0_eq : J = 2 * l0 := by
          have h1 : 2 * l0 < J + 1 := by exact_mod_cast (by linarith : 2 * (l0 : ℝ) < (J : ℝ) + 1)
          have h2 : J < 2 * l0 + 1 := by exact_mod_cast (by linarith : (J : ℝ) < 2 * (l0 : ℝ) + 1)
          omega
        have hl1_eq : l1 = l0 + 1 := by
          have hle : l1 ≤ l0 + 1 := by
            refine Nat.ceil_le.mpr ?_
            push_cast
            exact hlT_lt.le
          have hge : l0 + 1 ≤ l1 := Nat.succ_le_of_lt (Nat.lt_ceil.mpr (by linarith))
          omega
        rw [hl1_eq, witArgMaxPair_eq_right_of_lt
          (gammaOpt_lt_succ_of_two_mul_eq hCa hlt_ab hσ hκI hNa hNp hlt (by omega) h2l0_eq)]
        push_cast [h2l0_eq]
        linarith

/-- Natural-number form of `witOptimalIndex_ge_mid`: `(J + 1) / 2 ≤ witOptimalIndex ...`. -/
theorem witOptimalIndex_ge_mid_nat {Ca Ct σSq κI : ℝ}
    (hCa : 0 < Ca) (hlt_ab : Ca < Ct) (hσ : 0 < σSq) (hκI : 0 < κI)
    {Na Np J : ℕ} (hNa : 1 ≤ Na) (hNp : 1 ≤ Np) (hJ : 1 ≤ J) (hlt : (Np : ℝ) * κI < 1) :
    (J + 1) / 2 ≤ witOptimalIndex Ca Ct σSq κI Na Np J := by
  have h := witOptimalIndex_ge_mid hCa hlt_ab hσ hκI hNa hNp hJ hlt
  have hnat : J + 1 ≤ 2 * witOptimalIndex Ca Ct σSq κI Na Np J := by
    exact_mod_cast (by linarith : (J : ℝ) + 1 ≤ 2 * (witOptimalIndex Ca Ct σSq κI Na Np J : ℝ))
  omega

/-- In Case III (`0 < Ct < Ca`), when `0 < Np * κI < 1`, the continuous relaxation stationary point
`witContinuousOptIndex` lies strictly below `(J + 1) / 2` (Section III.C). -/
theorem witContinuousOptIndex_lt_mid {Ca Ct κI : ℝ}
    (hCt : 0 < Ct) (hlt_ba : Ct < Ca) (hκI : 0 < κI)
    {Np : ℕ} (hNp : 1 ≤ Np) (hlt : (Np : ℝ) * κI < 1) (J : ℕ) :
    witContinuousOptIndex Ca Ct κI Np J < ((J : ℝ) + 1) / 2 := by
  have hlog_ab : 0 < Real.log (Ca / Ct) := Real.log_pos ((one_lt_div hCt).mpr hlt_ba)
  have hlog_x : Real.log ((Np : ℝ) * κI) < 0 := log_prod_Np_kappaI_neg hκI hNp hlt
  have hterm : Real.log (Ca / Ct) / (4 * Real.log ((Np : ℝ) * κI)) < 0 :=
    div_neg_of_pos_of_neg hlog_ab (by linarith)
  rw [witContinuousOptIndex_eq_four_log hκI hNp J]
  linarith

/-- In Case III (`0 < Ct < Ca`), when `0 < Np * κI < 1` and `1 ≤ J`, the optimal WIT AIRS index
lies in the first half of the IRSs: `(witOptimalIndex ... : ℝ) ≤ (J + 1) / 2` (Section III.C). -/
theorem witOptimalIndex_le_mid {Ca Ct σSq κI : ℝ}
    (hCt : 0 < Ct) (hlt_ba : Ct < Ca) (hσ : 0 < σSq) (hκI : 0 < κI)
    {Na Np J : ℕ} (hNp : 1 ≤ Np) (hJ : 1 ≤ J) (hlt : (Np : ℝ) * κI < 1) :
    (witOptimalIndex Ca Ct σSq κI Na Np J : ℝ) ≤ ((J : ℝ) + 1) / 2 := by
  have hCa : 0 < Ca := hCt.trans hlt_ba
  rw [witOptimalIndex_def]
  by_cases hJ1 : J ≤ 1
  · have hJ_eq : J = 1 := by omega
    subst hJ_eq
    rw [ite_eq_left hJ1]
    norm_num
  · have hJ2 : 2 ≤ J := by omega
    rw [ite_eq_right hJ1, ite_eq_right hlt_ba.not_gt, ite_eq_right hlt_ba.ne']
    by_cases hthr : (Ct / Ca) ^ ((1 : ℝ) / (2 * ((J : ℝ) - 1))) * κI⁻¹ ≤ (Np : ℝ)
    · rw [ite_eq_left hthr]
      have hJ_real : (2 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ2
      linarith
    · rw [ite_eq_right hthr]
      set lTilde := witContinuousOptIndex Ca Ct κI Np J
      set l0 := Nat.floor lTilde
      set l1 := Nat.ceil lTilde
      have hlt_mid : lTilde < ((J : ℝ) + 1) / 2 :=
        witContinuousOptIndex_lt_mid hCt hlt_ba hκI hNp hlt J
      have ⟨hgt1, _⟩ := witContinuousOptIndex_bounds_of_interior hCa hCt hκI hNp hJ2 hlt
        (fun h ↦ hlt_ba.not_gt h.1) (fun h ↦ hthr h.2)
      have hfl_le : (l0 : ℝ) ≤ lTilde := Nat.floor_le (by linarith)
      rcases Nat.eq_zero_or_pos Na with rfl | hNa
      · have hpair : witArgMaxPair Ca Ct σSq κI 0 Np J l0 l1 = l0 := by
          rw [witArgMaxPair_def]; simp [gammaOpt_def]
        rw [hpair]
        exact hfl_le.trans hlt_mid.le
      · rcases le_or_gt (l1 : ℝ) (((J : ℝ) + 1) / 2) with hle1 | hgt1_mid
        · have hle_nat : witArgMaxPair Ca Ct σSq κI Na Np J l0 l1 ≤ l1 :=
            witArgMaxPair_le (Nat.floor_le_ceil lTilde)
          exact (by exact_mod_cast hle_nat :
            (witArgMaxPair Ca Ct σSq κI Na Np J l0 l1 : ℝ) ≤ (l1 : ℝ)).trans hle1
        · have hlT_lt : lTilde < (l0 : ℝ) + 1 := Nat.lt_floor_add_one lTilde
          have hl1_eq : l1 = l0 + 1 := by
            have hle : l1 ≤ l0 + 1 := by
              refine Nat.ceil_le.mpr ?_
              push_cast
              exact hlT_lt.le
            have hlt1 : (l0 : ℝ) < lTilde := by
              by_contra hle_l0
              have heq : (l0 : ℝ) = lTilde := le_antisymm hfl_le (not_lt.mp hle_l0)
              have hce_eq : l1 = l0 := by
                have hle_ce : l1 ≤ l0 := Nat.ceil_le.mpr heq.symm.le
                have hge_ce : l0 ≤ l1 := Nat.floor_le_ceil lTilde
                omega
              rw [hce_eq] at hgt1_mid
              linarith
            have hge : l0 + 1 ≤ l1 := Nat.succ_le_of_lt (Nat.lt_ceil.mpr hlt1)
            omega
          have h2l0_eq : J = 2 * l0 := by
            have h1 : 2 * l0 < J + 1 := by exact_mod_cast (by linarith : 2 * (l0 : ℝ) < (J : ℝ) + 1)
            have h2 : J < 2 * l0 + 1 := by
              rw [hl1_eq] at hgt1_mid; push_cast at hgt1_mid
              exact_mod_cast (by linarith : (J : ℝ) < 2 * (l0 : ℝ) + 1)
            omega
          have hl0_pos : 1 ≤ l0 := Nat.le_floor (by exact_mod_cast hgt1.le)
          rw [hl1_eq, witArgMaxPair_eq_left_of_ge
            (gammaOpt_succ_lt_of_two_mul_eq hCt hlt_ba hσ hκI hNa hNp hlt hl0_pos h2l0_eq).le]
          exact hfl_le.trans hlt_mid.le

/-- In Case I (`0 < Ca < Ct`), `witContinuousOptIndex` is strictly increasing in `Np` when
`1 ≤ Np₁ < Np₂` and `Np₂ * κI < 1` (Section III.C). -/
theorem witContinuousOptIndex_strictMono_Np {Ca Ct κI : ℝ}
    (hCa : 0 < Ca) (hlt_ab : Ca < Ct) (hκI : 0 < κI)
    {Np₁ Np₂ : ℕ} (hNp₁ : 1 ≤ Np₁) (h12 : Np₁ < Np₂) (hlt₂ : (Np₂ : ℝ) * κI < 1) (J : ℕ) :
    witContinuousOptIndex Ca Ct κI Np₁ J < witContinuousOptIndex Ca Ct κI Np₂ J := by
  have hCt : 0 < Ct := hCa.trans hlt_ab
  have hNp₂ : 1 ≤ Np₂ := hNp₁.trans h12.le
  have hx₁ : 0 < (Np₁ : ℝ) * κI := prod_Np_kappaI_pos hκI hNp₁
  have hx12 : (Np₁ : ℝ) * κI < (Np₂ : ℝ) * κI :=
    mul_lt_mul_of_pos_right (Nat.cast_lt.mpr h12) hκI
  have hlog_x12 : Real.log ((Np₁ : ℝ) * κI) < Real.log ((Np₂ : ℝ) * κI) :=
    Real.log_lt_log hx₁ hx12
  have hlog_x2 : Real.log ((Np₂ : ℝ) * κI) < 0 := log_prod_Np_kappaI_neg hκI hNp₂ hlt₂
  have hlog_ab : Real.log (Ca / Ct) < 0 :=
    Real.log_neg (div_pos hCa hCt) ((div_lt_one hCt).mpr hlt_ab)
  have hinv : (- (4 * Real.log ((Np₁ : ℝ) * κI)))⁻¹ < (- (4 * Real.log ((Np₂ : ℝ) * κI)))⁻¹ :=
    inv_strictAnti₀ (by linarith) (by linarith)
  have hmul := mul_lt_mul_of_pos_left hinv (neg_pos.mpr hlog_ab)
  rw [witContinuousOptIndex_eq_four_log hκI hNp₁ J, witContinuousOptIndex_eq_four_log hκI hNp₂ J]
  have heq1 : -Real.log (Ca / Ct) * (- (4 * Real.log ((Np₁ : ℝ) * κI)))⁻¹ =
      Real.log (Ca / Ct) / (4 * Real.log ((Np₁ : ℝ) * κI)) := by ring
  have heq2 : -Real.log (Ca / Ct) * (- (4 * Real.log ((Np₂ : ℝ) * κI)))⁻¹ =
      Real.log (Ca / Ct) / (4 * Real.log ((Np₂ : ℝ) * κI)) := by ring
  linarith

/-- In Case I (`0 < Ca < Ct`), `witOptimalIndex` is monotone non-decreasing in `Np` when
`1 ≤ Np₁ ≤ Np₂` and `Np₂ * κI < 1` (Section III.C). -/
theorem witOptimalIndex_mono_Np {Ca Ct σSq κI : ℝ}
    (hCa : 0 < Ca) (hlt_ab : Ca < Ct) (hσ : 0 < σSq) (hκI : 0 < κI)
    {Na Np₁ Np₂ J : ℕ} (hJ : 1 ≤ J) (hNp₁ : 1 ≤ Np₁) (h12 : Np₁ ≤ Np₂)
    (hlt₂ : (Np₂ : ℝ) * κI < 1) :
    witOptimalIndex Ca Ct σSq κI Na Np₁ J ≤ witOptimalIndex Ca Ct σSq κI Na Np₂ J := by
  have hCt : 0 < Ct := hCa.trans hlt_ab
  rcases eq_or_lt_of_le h12 with rfl | hlt12
  · exact le_rfl
  · have hNp₂ : 1 ≤ Np₂ := hNp₁.trans hlt12.le
    have hlt₁ : (Np₁ : ℝ) * κI < 1 :=
      lt_of_lt_of_le (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hlt12) hκI) hlt₂.le
    by_cases hJ1 : J ≤ 1
    · rw [witOptimalIndex_def, ite_eq_left hJ1, witOptimalIndex_def, ite_eq_left hJ1]
    · have hJ2 : 2 ≤ J := by omega
      by_cases hthr₂ : (Ca / Ct) ^ ((1 : ℝ) / (2 * ((J : ℝ) - 1))) * κI⁻¹ ≤ (Np₂ : ℝ)
      · rw [witOptimalIndex_def (Np := Np₂), ite_eq_right hJ1, ite_eq_left hlt_ab,
          ite_eq_left hthr₂]
        exact (witOptimalIndex_mem_Icc hCa hCt hκI hJ hNp₁ hlt₁).2
      · have hthr₁ : ¬((Ca / Ct) ^ ((1 : ℝ) / (2 * ((J : ℝ) - 1))) * κI⁻¹ ≤ (Np₁ : ℝ)) :=
          fun h ↦ hthr₂ (h.trans (by exact_mod_cast hlt12.le))
        rw [witOptimalIndex_def (Np := Np₁), ite_eq_right hJ1, ite_eq_left hlt_ab,
          ite_eq_right hthr₁, witOptimalIndex_def (Np := Np₂), ite_eq_right hJ1,
          ite_eq_left hlt_ab, ite_eq_right hthr₂]
        set lT₁ := witContinuousOptIndex Ca Ct κI Np₁ J
        set lT₂ := witContinuousOptIndex Ca Ct κI Np₂ J
        have hlT12 : lT₁ < lT₂ :=
          witContinuousOptIndex_strictMono_Np hCa hlt_ab hκI hNp₁ hlt12 hlt₂ J
        have ⟨hgt1₁, _⟩ := witContinuousOptIndex_bounds_of_interior hCa hCt hκI hNp₁ hJ2 hlt₁
          (fun h ↦ hthr₁ h.2) (fun h ↦ by linarith [h.1])
        have ⟨_, hltJ₂⟩ := witContinuousOptIndex_bounds_of_interior hCa hCt hκI hNp₂ hJ2 hlt₂
          (fun h ↦ hthr₂ h.2) (fun h ↦ by linarith [h.1])
        rcases Nat.eq_zero_or_pos Na with rfl | hNa
        · have hp1 : witArgMaxPair Ca Ct σSq κI 0 Np₁ J (Nat.floor lT₁) (Nat.ceil lT₁) =
              Nat.floor lT₁ := by rw [witArgMaxPair_def]; simp [gammaOpt_def]
          have hp2 : witArgMaxPair Ca Ct σSq κI 0 Np₂ J (Nat.floor lT₂) (Nat.ceil lT₂) =
              Nat.floor lT₂ := by rw [witArgMaxPair_def]; simp [gammaOpt_def]
          rw [hp1, hp2]; exact Nat.floor_mono hlT12.le
        · rcases le_or_gt (Nat.ceil lT₁) (Nat.floor lT₂) with hsep | hov
          · exact (witArgMaxPair_le (Nat.floor_le_ceil lT₁)).trans
              (hsep.trans (le_witArgMaxPair (Nat.floor_le_ceil lT₂)))
          · obtain ⟨hfl_eq, hce₁_eq, hce₂_eq⟩ := floor_ceil_overlap (by linarith) hlT12 hov
            rw [hfl_eq, hce₁_eq, hce₂_eq]
            set m := Nat.floor lT₁
            rw [witArgMaxPair_def (Np := Np₁)]
            split_ifs with hcmp
            · exact le_witArgMaxPair (by omega : m ≤ m + 1)
            · push Not at hcmp
              have hm_pos : 1 ≤ m := Nat.le_floor (by exact_mod_cast hgt1₁.le)
              have hmJ : m + 1 ≤ J := by rw [← hce₂_eq]; exact Nat.ceil_le.mpr hltJ₂.le
              have hmid : J ≤ 2 * m := by
                have hgt_mid := witContinuousOptIndex_gt_mid hCa hlt_ab hκI hNp₁ hlt₁ J
                have hlt_fl : lT₁ < (m : ℝ) + 1 := Nat.lt_floor_add_one lT₁
                have hnat : J < 2 * m + 1 := by
                  exact_mod_cast (by linarith : (J : ℝ) < 2 * (m : ℝ) + 1)
                omega
              rw [witArgMaxPair_eq_right_of_lt
                (gammaOpt_lt_succ_mono_Np hCa hCt hσ hκI hNa hNp₁ hlt12 hlt₂ hm_pos hmJ hmid hcmp)]

/-- In Case III (`0 < Ct < Ca`), `witContinuousOptIndex` is strictly decreasing in `Np` when
`1 ≤ Np₁ < Np₂` and `Np₂ * κI < 1` (Section III.C). -/
theorem witContinuousOptIndex_strictAnti_Np {Ca Ct κI : ℝ}
    (hCt : 0 < Ct) (hlt_ba : Ct < Ca) (hκI : 0 < κI)
    {Np₁ Np₂ : ℕ} (hNp₁ : 1 ≤ Np₁) (h12 : Np₁ < Np₂) (hlt₂ : (Np₂ : ℝ) * κI < 1) (J : ℕ) :
    witContinuousOptIndex Ca Ct κI Np₂ J < witContinuousOptIndex Ca Ct κI Np₁ J := by
  have hNp₂ : 1 ≤ Np₂ := hNp₁.trans h12.le
  have hx₁ : 0 < (Np₁ : ℝ) * κI := prod_Np_kappaI_pos hκI hNp₁
  have hx12 : (Np₁ : ℝ) * κI < (Np₂ : ℝ) * κI :=
    mul_lt_mul_of_pos_right (Nat.cast_lt.mpr h12) hκI
  have hlog_x12 : Real.log ((Np₁ : ℝ) * κI) < Real.log ((Np₂ : ℝ) * κI) :=
    Real.log_lt_log hx₁ hx12
  have hlog_x2 : Real.log ((Np₂ : ℝ) * κI) < 0 := log_prod_Np_kappaI_neg hκI hNp₂ hlt₂
  have hlog_ab : 0 < Real.log (Ca / Ct) := Real.log_pos ((one_lt_div hCt).mpr hlt_ba)
  have hinv : (- (4 * Real.log ((Np₁ : ℝ) * κI)))⁻¹ < (- (4 * Real.log ((Np₂ : ℝ) * κI)))⁻¹ :=
    inv_strictAnti₀ (by linarith) (by linarith)
  have hmul := mul_lt_mul_of_pos_left hinv hlog_ab
  rw [witContinuousOptIndex_eq_four_log hκI hNp₁ J, witContinuousOptIndex_eq_four_log hκI hNp₂ J]
  have heq1 : Real.log (Ca / Ct) * (- (4 * Real.log ((Np₁ : ℝ) * κI)))⁻¹ =
      -(Real.log (Ca / Ct) / (4 * Real.log ((Np₁ : ℝ) * κI))) := by ring
  have heq2 : Real.log (Ca / Ct) * (- (4 * Real.log ((Np₂ : ℝ) * κI)))⁻¹ =
      -(Real.log (Ca / Ct) / (4 * Real.log ((Np₂ : ℝ) * κI))) := by ring
  linarith

/-- In Case III (`0 < Ct < Ca`), `witOptimalIndex` is anti-monotone (non-increasing) in `Np` when
`1 ≤ Np₁ ≤ Np₂` and `Np₂ * κI < 1` (Section III.C). -/
theorem witOptimalIndex_anti_Np {Ca Ct σSq κI : ℝ}
    (hCt : 0 < Ct) (hlt_ba : Ct < Ca) (hσ : 0 < σSq) (hκI : 0 < κI)
    {Na Np₁ Np₂ J : ℕ} (hJ : 1 ≤ J) (hNp₁ : 1 ≤ Np₁) (h12 : Np₁ ≤ Np₂)
    (hlt₂ : (Np₂ : ℝ) * κI < 1) :
    witOptimalIndex Ca Ct σSq κI Na Np₂ J ≤ witOptimalIndex Ca Ct σSq κI Na Np₁ J := by
  have hCa : 0 < Ca := hCt.trans hlt_ba
  rcases eq_or_lt_of_le h12 with rfl | hlt12
  · exact le_rfl
  · have hNp₂ : 1 ≤ Np₂ := hNp₁.trans hlt12.le
    have hlt₁ : (Np₁ : ℝ) * κI < 1 :=
      lt_of_lt_of_le (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hlt12) hκI) hlt₂.le
    by_cases hJ1 : J ≤ 1
    · rw [witOptimalIndex_def, ite_eq_left hJ1, witOptimalIndex_def, ite_eq_left hJ1]
    · have hJ2 : 2 ≤ J := by omega
      by_cases hthr₂ : (Ct / Ca) ^ ((1 : ℝ) / (2 * ((J : ℝ) - 1))) * κI⁻¹ ≤ (Np₂ : ℝ)
      · rw [witOptimalIndex_def (Np := Np₂), ite_eq_right hJ1, ite_eq_right hlt_ba.not_gt,
          ite_eq_right hlt_ba.ne', ite_eq_left hthr₂]
        exact (witOptimalIndex_mem_Icc hCa hCt hκI hJ hNp₁ hlt₁).1
      · have hthr₁ : ¬((Ct / Ca) ^ ((1 : ℝ) / (2 * ((J : ℝ) - 1))) * κI⁻¹ ≤ (Np₁ : ℝ)) :=
          fun h ↦ hthr₂ (h.trans (by exact_mod_cast hlt12.le))
        rw [witOptimalIndex_def (Np := Np₂), ite_eq_right hJ1, ite_eq_right hlt_ba.not_gt,
          ite_eq_right hlt_ba.ne', ite_eq_right hthr₂,
          witOptimalIndex_def (Np := Np₁), ite_eq_right hJ1, ite_eq_right hlt_ba.not_gt,
          ite_eq_right hlt_ba.ne', ite_eq_right hthr₁]
        set lT₁ := witContinuousOptIndex Ca Ct κI Np₁ J
        set lT₂ := witContinuousOptIndex Ca Ct κI Np₂ J
        have hlT21 : lT₂ < lT₁ :=
          witContinuousOptIndex_strictAnti_Np hCt hlt_ba hκI hNp₁ hlt12 hlt₂ J
        have ⟨_, hltJ₁⟩ := witContinuousOptIndex_bounds_of_interior hCa hCt hκI hNp₁ hJ2 hlt₁
          (fun h ↦ hlt_ba.not_gt h.1) (fun h ↦ hthr₁ h.2)
        have ⟨hgt1₂, _⟩ := witContinuousOptIndex_bounds_of_interior hCa hCt hκI hNp₂ hJ2 hlt₂
          (fun h ↦ hlt_ba.not_gt h.1) (fun h ↦ hthr₂ h.2)
        rcases Nat.eq_zero_or_pos Na with rfl | hNa
        · have hp1 : witArgMaxPair Ca Ct σSq κI 0 Np₁ J (Nat.floor lT₁) (Nat.ceil lT₁) =
              Nat.floor lT₁ := by rw [witArgMaxPair_def]; simp [gammaOpt_def]
          have hp2 : witArgMaxPair Ca Ct σSq κI 0 Np₂ J (Nat.floor lT₂) (Nat.ceil lT₂) =
              Nat.floor lT₂ := by rw [witArgMaxPair_def]; simp [gammaOpt_def]
          rw [hp2, hp1]; exact Nat.floor_mono hlT21.le
        · rcases le_or_gt (Nat.ceil lT₂) (Nat.floor lT₁) with hsep | hov
          · exact (witArgMaxPair_le (Nat.floor_le_ceil lT₂)).trans
              (hsep.trans (le_witArgMaxPair (Nat.floor_le_ceil lT₁)))
          · obtain ⟨hfl_eq, hce₂_eq, hce₁_eq⟩ := floor_ceil_overlap (by linarith) hlT21 hov
            rw [hfl_eq, hce₁_eq, hce₂_eq]
            set m := Nat.floor lT₂
            have hm_pos : 1 ≤ m := Nat.le_floor (by exact_mod_cast hgt1₂.le)
            have hmJ : m + 1 ≤ J := by rw [← hce₁_eq]; exact Nat.ceil_le.mpr hltJ₁.le
            have hmid : 2 * m ≤ J := by
              have hlt_mid := witContinuousOptIndex_lt_mid hCt hlt_ba hκI hNp₂ hlt₂ J
              have hfl_le : (m : ℝ) ≤ lT₂ := Nat.floor_le (by linarith)
              have hnat : 2 * m < J + 1 := by
                exact_mod_cast (by linarith : 2 * (m : ℝ) < (J : ℝ) + 1)
              omega
            rw [witArgMaxPair_def (Np := Np₂)]
            split_ifs with hcmp
            · exact le_witArgMaxPair (by omega : m ≤ m + 1)
            · have hlt1 : gammaOpt Ca Ct σSq κI Na Np₁ J m <
                  gammaOpt Ca Ct σSq κI Na Np₁ J (m + 1) := by
                by_contra hle1
                push Not at hle1
                exact hcmp (gammaOpt_succ_le_anti_Np hCa hCt hσ hκI hNa hNp₁ (Np₂ := Np₂)
                  hlt12 hlt₂ hm_pos hmJ hmid hle1)
              rw [witArgMaxPair_eq_right_of_lt hlt1]

/-- In Case I (`0 < Ca < Ct`), `witContinuousOptIndex` is strictly increasing in `Np * κI` when
`0 < Np₁ * κI₁ < Np₂ * κI₂ < 1` (Section III.C). -/
theorem witContinuousOptIndex_strictMono_prod {Ca Ct κI₁ κI₂ : ℝ}
    (hCa : 0 < Ca) (hlt_ab : Ca < Ct) (hκI₁ : 0 < κI₁) (hκI₂ : 0 < κI₂)
    {Np₁ Np₂ : ℕ} (hNp₁ : 1 ≤ Np₁) (hNp₂ : 1 ≤ Np₂)
    (h12 : (Np₁ : ℝ) * κI₁ < (Np₂ : ℝ) * κI₂) (hlt₂ : (Np₂ : ℝ) * κI₂ < 1) (J : ℕ) :
    witContinuousOptIndex Ca Ct κI₁ Np₁ J < witContinuousOptIndex Ca Ct κI₂ Np₂ J := by
  have hCt : 0 < Ct := hCa.trans hlt_ab
  have hx₁ : 0 < (Np₁ : ℝ) * κI₁ := prod_Np_kappaI_pos hκI₁ hNp₁
  have hlog_x12 : Real.log ((Np₁ : ℝ) * κI₁) < Real.log ((Np₂ : ℝ) * κI₂) :=
    Real.log_lt_log hx₁ h12
  have hlog_x2 : Real.log ((Np₂ : ℝ) * κI₂) < 0 := log_prod_Np_kappaI_neg hκI₂ hNp₂ hlt₂
  have hlog_ab : Real.log (Ca / Ct) < 0 :=
    Real.log_neg (div_pos hCa hCt) ((div_lt_one hCt).mpr hlt_ab)
  have hinv : (- (4 * Real.log ((Np₁ : ℝ) * κI₁)))⁻¹ < (- (4 * Real.log ((Np₂ : ℝ) * κI₂)))⁻¹ :=
    inv_strictAnti₀ (by linarith) (by linarith)
  have hmul := mul_lt_mul_of_pos_left hinv (neg_pos.mpr hlog_ab)
  rw [witContinuousOptIndex_eq_four_log hκI₁ hNp₁ J, witContinuousOptIndex_eq_four_log hκI₂ hNp₂ J]
  have heq1 : -Real.log (Ca / Ct) * (- (4 * Real.log ((Np₁ : ℝ) * κI₁)))⁻¹ =
      Real.log (Ca / Ct) / (4 * Real.log ((Np₁ : ℝ) * κI₁)) := by ring
  have heq2 : -Real.log (Ca / Ct) * (- (4 * Real.log ((Np₂ : ℝ) * κI₂)))⁻¹ =
      Real.log (Ca / Ct) / (4 * Real.log ((Np₂ : ℝ) * κI₂)) := by ring
  linarith

/-- In Case I (`0 < Ca < Ct`), `witOptimalIndex` is monotone non-decreasing in `Np * κI` when
`0 < Np₁ * κI₁ ≤ Np₂ * κI₂ < 1` (Section III.C). -/
theorem witOptimalIndex_mono_prod {Ca Ct σSq κI₁ κI₂ : ℝ}
    (hCa : 0 < Ca) (hlt_ab : Ca < Ct) (hσ : 0 < σSq) (hκI₁ : 0 < κI₁) (hκI₂ : 0 < κI₂)
    {Na Np₁ Np₂ J : ℕ} (hJ : 1 ≤ J) (hNp₁ : 1 ≤ Np₁) (hNp₂ : 1 ≤ Np₂)
    (h12 : (Np₁ : ℝ) * κI₁ ≤ (Np₂ : ℝ) * κI₂) (hlt₂ : (Np₂ : ℝ) * κI₂ < 1) :
    witOptimalIndex Ca Ct σSq κI₁ Na Np₁ J ≤ witOptimalIndex Ca Ct σSq κI₂ Na Np₂ J := by
  have hCt : 0 < Ct := hCa.trans hlt_ab
  rcases eq_or_lt_of_le h12 with heq12 | hlt12
  · exact (witOptimalIndex_eq_of_prod_eq hκI₁ hκI₂ heq12).le
  · have hlt₁ : (Np₁ : ℝ) * κI₁ < 1 := hlt12.trans hlt₂
    by_cases hJ1 : J ≤ 1
    · simp only [witOptimalIndex_def, hJ1, ↓reduceIte]; exact le_rfl
    · have hJ2 : 2 ≤ J := by omega
      by_cases hthr₂ : (Ca / Ct) ^ ((1 : ℝ) / (2 * ((J : ℝ) - 1))) * κI₂⁻¹ ≤ (Np₂ : ℝ)
      · rw [witOptimalIndex_def (κI := κI₂) (Np := Np₂)]
        simp only [hJ1, ↓reduceIte, hlt_ab, hthr₂]
        exact (witOptimalIndex_mem_Icc hCa hCt hκI₁ hJ hNp₁ hlt₁).2
      · have hthr₁ : ¬((Ca / Ct) ^ ((1 : ℝ) / (2 * ((J : ℝ) - 1))) * κI₁⁻¹ ≤ (Np₁ : ℝ)) := by
          intro h
          rw [← div_eq_mul_inv, div_le_iff₀ hκI₁] at h
          exact hthr₂ (by rw [← div_eq_mul_inv, div_le_iff₀ hκI₂]; exact h.trans hlt12.le)
        rw [witOptimalIndex_def (κI := κI₁) (Np := Np₁),
          witOptimalIndex_def (κI := κI₂) (Np := Np₂)]
        simp only [hJ1, ↓reduceIte, hlt_ab, hthr₁, hthr₂]
        set lT₁ := witContinuousOptIndex Ca Ct κI₁ Np₁ J
        set lT₂ := witContinuousOptIndex Ca Ct κI₂ Np₂ J
        have hlT12 : lT₁ < lT₂ :=
          witContinuousOptIndex_strictMono_prod hCa hlt_ab hκI₁ hκI₂ hNp₁ hNp₂ hlt12 hlt₂ J
        have ⟨hgt1₁, _⟩ := witContinuousOptIndex_bounds_of_interior hCa hCt hκI₁ hNp₁ hJ2 hlt₁
          (fun h ↦ hthr₁ h.2) (fun h ↦ by linarith [h.1])
        have ⟨_, hltJ₂⟩ := witContinuousOptIndex_bounds_of_interior hCa hCt hκI₂ hNp₂ hJ2 hlt₂
          (fun h ↦ hthr₂ h.2) (fun h ↦ by linarith [h.1])
        rcases Nat.eq_zero_or_pos Na with rfl | hNa
        · have hp1 : witArgMaxPair Ca Ct σSq κI₁ 0 Np₁ J (Nat.floor lT₁) (Nat.ceil lT₁) =
              Nat.floor lT₁ := by
            simp only [witArgMaxPair_def, gammaOpt_def, Nat.cast_zero, mul_zero, zero_mul,
              zero_div, le_rfl, ↓reduceIte]
          have hp2 : witArgMaxPair Ca Ct σSq κI₂ 0 Np₂ J (Nat.floor lT₂) (Nat.ceil lT₂) =
              Nat.floor lT₂ := by
            simp only [witArgMaxPair_def, gammaOpt_def, Nat.cast_zero, mul_zero, zero_mul,
              zero_div, le_rfl, ↓reduceIte]
          rw [hp1, hp2]; exact Nat.floor_mono hlT12.le
        · rcases le_or_gt (Nat.ceil lT₁) (Nat.floor lT₂) with hsep | hov
          · exact (witArgMaxPair_le (Nat.floor_le_ceil lT₁)).trans
              (hsep.trans (le_witArgMaxPair (Nat.floor_le_ceil lT₂)))
          · obtain ⟨hfl_eq, hce₁_eq, hce₂_eq⟩ := floor_ceil_overlap (by linarith) hlT12 hov
            rw [hfl_eq, hce₁_eq, hce₂_eq]
            set m := Nat.floor lT₁
            rw [witArgMaxPair_def (κI := κI₁) (Np := Np₁)]
            split_ifs with hcmp
            · exact le_witArgMaxPair (by omega : m ≤ m + 1)
            · push Not at hcmp
              have hm_pos : 1 ≤ m := Nat.le_floor (by exact_mod_cast hgt1₁.le)
              have hmJ : m + 1 ≤ J := by rw [← hce₂_eq]; exact Nat.ceil_le.mpr hltJ₂.le
              have hmid : J ≤ 2 * m := by
                have hgt_mid := witContinuousOptIndex_gt_mid hCa hlt_ab hκI₁ hNp₁ hlt₁ J
                have hlt_fl : lT₁ < (m : ℝ) + 1 := Nat.lt_floor_add_one lT₁
                have hnat : J < 2 * m + 1 := by
                  exact_mod_cast (by linarith : (J : ℝ) < 2 * (m : ℝ) + 1)
                omega
              rw [witArgMaxPair_eq_right_of_lt
                (gammaOpt_lt_succ_mono_prod hCa hCt hσ hκI₁ hκI₂ hNa hNp₁ hNp₂ hlt12 hlt₂
                  hm_pos hmJ hmid hcmp)]

/-- In Case III (`0 < Ct < Ca`), `witContinuousOptIndex` is strictly decreasing in `Np * κI` when
`0 < Np₁ * κI₁ < Np₂ * κI₂ < 1` (Section III.C). -/
theorem witContinuousOptIndex_strictAnti_prod {Ca Ct κI₁ κI₂ : ℝ}
    (hCt : 0 < Ct) (hlt_ba : Ct < Ca) (hκI₁ : 0 < κI₁) (hκI₂ : 0 < κI₂)
    {Np₁ Np₂ : ℕ} (hNp₁ : 1 ≤ Np₁) (hNp₂ : 1 ≤ Np₂)
    (h12 : (Np₁ : ℝ) * κI₁ < (Np₂ : ℝ) * κI₂) (hlt₂ : (Np₂ : ℝ) * κI₂ < 1) (J : ℕ) :
    witContinuousOptIndex Ca Ct κI₂ Np₂ J < witContinuousOptIndex Ca Ct κI₁ Np₁ J := by
  have hx₁ : 0 < (Np₁ : ℝ) * κI₁ := prod_Np_kappaI_pos hκI₁ hNp₁
  have hlog_x12 : Real.log ((Np₁ : ℝ) * κI₁) < Real.log ((Np₂ : ℝ) * κI₂) :=
    Real.log_lt_log hx₁ h12
  have hlog_x2 : Real.log ((Np₂ : ℝ) * κI₂) < 0 := log_prod_Np_kappaI_neg hκI₂ hNp₂ hlt₂
  have hlog_ab : 0 < Real.log (Ca / Ct) := Real.log_pos ((one_lt_div hCt).mpr hlt_ba)
  have hinv : (- (4 * Real.log ((Np₁ : ℝ) * κI₁)))⁻¹ < (- (4 * Real.log ((Np₂ : ℝ) * κI₂)))⁻¹ :=
    inv_strictAnti₀ (by linarith) (by linarith)
  have hmul := mul_lt_mul_of_pos_left hinv hlog_ab
  rw [witContinuousOptIndex_eq_four_log hκI₁ hNp₁ J, witContinuousOptIndex_eq_four_log hκI₂ hNp₂ J]
  have heq1 : Real.log (Ca / Ct) * (- (4 * Real.log ((Np₁ : ℝ) * κI₁)))⁻¹ =
      -(Real.log (Ca / Ct) / (4 * Real.log ((Np₁ : ℝ) * κI₁))) := by ring
  have heq2 : Real.log (Ca / Ct) * (- (4 * Real.log ((Np₂ : ℝ) * κI₂)))⁻¹ =
      -(Real.log (Ca / Ct) / (4 * Real.log ((Np₂ : ℝ) * κI₂))) := by ring
  linarith

/-- In Case III (`0 < Ct < Ca`), `witOptimalIndex` is anti-monotone (non-increasing) in `Np * κI`
when `0 < Np₁ * κI₁ ≤ Np₂ * κI₂ < 1` (Section III.C). -/
theorem witOptimalIndex_anti_prod {Ca Ct σSq κI₁ κI₂ : ℝ}
    (hCt : 0 < Ct) (hlt_ba : Ct < Ca) (hσ : 0 < σSq) (hκI₁ : 0 < κI₁) (hκI₂ : 0 < κI₂)
    {Na Np₁ Np₂ J : ℕ} (hJ : 1 ≤ J) (hNp₁ : 1 ≤ Np₁) (hNp₂ : 1 ≤ Np₂)
    (h12 : (Np₁ : ℝ) * κI₁ ≤ (Np₂ : ℝ) * κI₂) (hlt₂ : (Np₂ : ℝ) * κI₂ < 1) :
    witOptimalIndex Ca Ct σSq κI₂ Na Np₂ J ≤ witOptimalIndex Ca Ct σSq κI₁ Na Np₁ J := by
  have hCa : 0 < Ca := hCt.trans hlt_ba
  rcases eq_or_lt_of_le h12 with heq12 | hlt12
  · exact (witOptimalIndex_eq_of_prod_eq hκI₁ hκI₂ heq12).symm.le
  · have hlt₁ : (Np₁ : ℝ) * κI₁ < 1 := hlt12.trans hlt₂
    by_cases hJ1 : J ≤ 1
    · simp only [witOptimalIndex_def, hJ1, ↓reduceIte]; exact le_rfl
    · have hJ2 : 2 ≤ J := by omega
      by_cases hthr₂ : (Ct / Ca) ^ ((1 : ℝ) / (2 * ((J : ℝ) - 1))) * κI₂⁻¹ ≤ (Np₂ : ℝ)
      · rw [witOptimalIndex_def (κI := κI₂) (Np := Np₂)]
        simp only [hJ1, ↓reduceIte, hlt_ba.not_gt, hlt_ba.ne', hthr₂]
        exact (witOptimalIndex_mem_Icc hCa hCt hκI₁ hJ hNp₁ hlt₁).1
      · have hthr₁ : ¬((Ct / Ca) ^ ((1 : ℝ) / (2 * ((J : ℝ) - 1))) * κI₁⁻¹ ≤ (Np₁ : ℝ)) := by
          intro h
          rw [← div_eq_mul_inv, div_le_iff₀ hκI₁] at h
          exact hthr₂ (by rw [← div_eq_mul_inv, div_le_iff₀ hκI₂]; exact h.trans hlt12.le)
        rw [witOptimalIndex_def (κI := κI₂) (Np := Np₂),
          witOptimalIndex_def (κI := κI₁) (Np := Np₁)]
        simp only [hJ1, ↓reduceIte, hlt_ba.not_gt, hlt_ba.ne', hthr₁, hthr₂]
        set lT₁ := witContinuousOptIndex Ca Ct κI₁ Np₁ J
        set lT₂ := witContinuousOptIndex Ca Ct κI₂ Np₂ J
        have hlT21 : lT₂ < lT₁ :=
          witContinuousOptIndex_strictAnti_prod hCt hlt_ba hκI₁ hκI₂ hNp₁ hNp₂ hlt12 hlt₂ J
        have ⟨_, hltJ₁⟩ := witContinuousOptIndex_bounds_of_interior hCa hCt hκI₁ hNp₁ hJ2 hlt₁
          (fun h ↦ hlt_ba.not_gt h.1) (fun h ↦ hthr₁ h.2)
        have ⟨hgt1₂, _⟩ := witContinuousOptIndex_bounds_of_interior hCa hCt hκI₂ hNp₂ hJ2 hlt₂
          (fun h ↦ hlt_ba.not_gt h.1) (fun h ↦ hthr₂ h.2)
        rcases Nat.eq_zero_or_pos Na with rfl | hNa
        · have hp1 : witArgMaxPair Ca Ct σSq κI₁ 0 Np₁ J (Nat.floor lT₁) (Nat.ceil lT₁) =
              Nat.floor lT₁ := by
            simp only [witArgMaxPair_def, gammaOpt_def, Nat.cast_zero, mul_zero, zero_mul,
              zero_div, le_rfl, ↓reduceIte]
          have hp2 : witArgMaxPair Ca Ct σSq κI₂ 0 Np₂ J (Nat.floor lT₂) (Nat.ceil lT₂) =
              Nat.floor lT₂ := by
            simp only [witArgMaxPair_def, gammaOpt_def, Nat.cast_zero, mul_zero, zero_mul,
              zero_div, le_rfl, ↓reduceIte]
          rw [hp2, hp1]; exact Nat.floor_mono hlT21.le
        · rcases le_or_gt (Nat.ceil lT₂) (Nat.floor lT₁) with hsep | hov
          · exact (witArgMaxPair_le (Nat.floor_le_ceil lT₂)).trans
              (hsep.trans (le_witArgMaxPair (Nat.floor_le_ceil lT₁)))
          · obtain ⟨hfl_eq, hce₂_eq, hce₁_eq⟩ := floor_ceil_overlap (by linarith) hlT21 hov
            rw [hfl_eq, hce₁_eq, hce₂_eq]
            set m := Nat.floor lT₂
            have hm_pos : 1 ≤ m := Nat.le_floor (by exact_mod_cast hgt1₂.le)
            have hmJ : m + 1 ≤ J := by rw [← hce₁_eq]; exact Nat.ceil_le.mpr hltJ₁.le
            have hmid : 2 * m ≤ J := by
              have hlt_mid := witContinuousOptIndex_lt_mid hCt hlt_ba hκI₂ hNp₂ hlt₂ J
              have hfl_le : (m : ℝ) ≤ lT₂ := Nat.floor_le (by linarith)
              have hnat : 2 * m < J + 1 := by
                exact_mod_cast (by linarith : 2 * (m : ℝ) < (J : ℝ) + 1)
              omega
            rw [witArgMaxPair_def (κI := κI₂) (Np := Np₂)]
            split_ifs with hcmp
            · exact le_witArgMaxPair (by omega : m ≤ m + 1)
            · have hlt1 : gammaOpt Ca Ct σSq κI₁ Na Np₁ J m <
                  gammaOpt Ca Ct σSq κI₁ Na Np₁ J (m + 1) := by
                by_contra hle1
                push Not at hle1
                exact hcmp (gammaOpt_succ_le_anti_prod hCa hCt hσ hκI₁ hκI₂ hNa hNp₁ hNp₂
                  hlt12 hlt₂ hm_pos hmJ hmid hle1)
              rw [witArgMaxPair_eq_right_of_lt hlt1]

end WitOptimalIndexRemarks

/-! ### 2. Large-`Np` Asymptotic Scaling and Monotonicity of Received SNR (`Eq:SNR-Np`) -/

section WitAsymptotics

private lemma gammaOpt_eq_div_inv {Ca Ct σSq κI : ℝ} (hκI : 0 < κI) {Na Np J l : ℕ}
    (hNp : 1 ≤ Np) (hl : 1 ≤ l) (hlJ : l ≤ J) :
    let x := (Np : ℝ) * κI
    gammaOpt Ca Ct σSq κI Na Np J l =
      (Ca * Ct * (Na : ℝ)) /
        (σSq * Ca * (x ^ (2 * (l - 1)))⁻¹ +
          σSq * Ct * (x ^ (2 * (J - l)))⁻¹ +
          σSq ^ 2 * (x ^ (2 * (J - 1)))⁻¹) := by
  dsimp only
  have hb : (Np : ℝ) * κI ≠ 0 := (prod_Np_kappaI_pos hκI hNp).ne'
  have hpow : ((Np : ℝ) * κI) ^ (2 * (J - 1)) =
      ((Np : ℝ) * κI) ^ (2 * (l - 1)) * ((Np : ℝ) * κI) ^ (2 * (J - l)) := by
    rw [← pow_add]; congr 1; omega
  rw [gammaOpt_def, hpow]
  field_simp [hb]
  ring

/-- `gammaOpt` is strictly increasing in `Np` when `Ca, Ct, σ², κI > 0`, `Na ≥ 1`, `J ≥ 2`,
`1 ≤ l ≤ J`, and `1 ≤ Np₁ < Np₂` (Section III.A). -/
theorem gammaOpt_strictMono_Np {Ca Ct σSq κI : ℝ}
    (hCa : 0 < Ca) (hCt : 0 < Ct) (hσ : 0 < σSq) (hκI : 0 < κI)
    {Na Np₁ Np₂ J l : ℕ} (hNa : 1 ≤ Na) (hJ : 2 ≤ J) (hl : 1 ≤ l) (hlJ : l ≤ J)
    (hNp₁ : 1 ≤ Np₁) (h12 : Np₁ < Np₂) :
    gammaOpt Ca Ct σSq κI Na Np₁ J l < gammaOpt Ca Ct σSq κI Na Np₂ J l := by
  have hNp₂ : 1 ≤ Np₂ := hNp₁.trans h12.le
  rw [gammaOpt_eq_div_inv hκI hNp₁ hl hlJ, gammaOpt_eq_div_inv hκI hNp₂ hl hlJ]
  set x₁ := (Np₁ : ℝ) * κI
  set x₂ := (Np₂ : ℝ) * κI
  have hx₁ : 0 < x₁ := prod_Np_kappaI_pos hκI hNp₁
  have hx12 : x₁ < x₂ := mul_lt_mul_of_pos_right (Nat.cast_lt.mpr h12) hκI
  have h1 : (x₂ ^ (2 * (l - 1)))⁻¹ ≤ (x₁ ^ (2 * (l - 1)))⁻¹ :=
    inv_anti₀ (pow_pos hx₁ _) (pow_le_pow_left₀ hx₁.le hx12.le _)
  have h2 : (x₂ ^ (2 * (J - l)))⁻¹ ≤ (x₁ ^ (2 * (J - l)))⁻¹ :=
    inv_anti₀ (pow_pos hx₁ _) (pow_le_pow_left₀ hx₁.le hx12.le _)
  have h3 : (x₂ ^ (2 * (J - 1)))⁻¹ < (x₁ ^ (2 * (J - 1)))⁻¹ :=
    inv_strictAnti₀ (pow_pos hx₁ _) (pow_lt_pow_left₀ hx12 hx₁.le (by omega))
  have hden2 : 0 < σSq * Ca * (x₂ ^ (2 * (l - 1)))⁻¹ +
      σSq * Ct * (x₂ ^ (2 * (J - l)))⁻¹ + σSq ^ 2 * (x₂ ^ (2 * (J - 1)))⁻¹ := by positivity
  have hden_lt : σSq * Ca * (x₂ ^ (2 * (l - 1)))⁻¹ +
        σSq * Ct * (x₂ ^ (2 * (J - l)))⁻¹ + σSq ^ 2 * (x₂ ^ (2 * (J - 1)))⁻¹ <
      σSq * Ca * (x₁ ^ (2 * (l - 1)))⁻¹ +
        σSq * Ct * (x₁ ^ (2 * (J - l)))⁻¹ + σSq ^ 2 * (x₁ ^ (2 * (J - 1)))⁻¹ := by
    nlinarith [sq_pos_of_ne_zero hσ.ne', mul_pos hσ hCa, mul_pos hσ hCt]
  have hnum : 0 < Ca * Ct * (Na : ℝ) := by
    have hNa_pos : (0 : ℝ) < (Na : ℝ) := Nat.cast_pos.mpr hNa
    exact mul_pos (mul_pos hCa hCt) hNa_pos
  exact div_lt_div_of_pos_left hnum hden2 hden_lt

/-- `gammaOpt` is monotone non-decreasing in `Np` when `Ca, Ct, σ² > 0`, `κI ≥ 0`, `1 ≤ l ≤ J`,
and `Np₁ ≤ Np₂` (Section III.A). -/
theorem gammaOpt_mono_Np {Ca Ct σSq κI : ℝ}
    (hCa : 0 < Ca) (hCt : 0 < Ct) (hσ : 0 < σSq) (hκI : 0 ≤ κI)
    {Na Np₁ Np₂ J l : ℕ} (hl : 1 ≤ l) (hlJ : l ≤ J) (h12 : Np₁ ≤ Np₂) :
    gammaOpt Ca Ct σSq κI Na Np₁ J l ≤ gammaOpt Ca Ct σSq κI Na Np₂ J l := by
  rcases Nat.eq_zero_or_pos Na with rfl | hNa
  · simp only [gammaOpt_def, Nat.cast_zero, mul_zero, zero_mul, zero_div, le_rfl]
  · rcases le_or_gt J 1 with hJ1 | hJ2
    · have hl1 : l = 1 := by omega
      have hJ_eq : J = 1 := by omega
      rw [hl1, hJ_eq]
      simp only [gammaOpt_def, Nat.sub_self, mul_zero, pow_zero, le_rfl]
    · rcases eq_or_lt_of_le hκI with rfl | hκI_pos
      · simp only [gammaOpt_def, mul_zero, zero_pow (by omega : 2 * (J - 1) ≠ 0),
          zero_div, le_rfl]
      · rcases Nat.eq_zero_or_pos Np₁ with rfl | hNp₁
        · rw [gammaOpt_def, Nat.cast_zero, zero_mul, zero_pow (by omega), mul_zero, zero_div]
          exact gammaOpt_nonneg hCa.le hCt.le hσ.le Na Np₂ J l
        · rcases eq_or_lt_of_le h12 with rfl | hlt12
          · exact le_rfl
          · exact (gammaOpt_strictMono_Np hCa hCt hσ hκI_pos hNa hJ2 hl hlJ hNp₁ hlt12).le

/-- First regime of Equation (13): for `1 ≤ l` and `l < (J + 1) / 2` (`2 * l < J + 1`),
`γ(l) / (Ct * Na * (Np * κI) ^ (2 * (l - 1)) / σ²) → 1` as `Np → ∞`. -/
theorem tendsto_gammaOpt_ratio_left {Ca Ct σSq κI : ℝ}
    (hCa : 0 < Ca) (hCt : 0 < Ct) (hσ : 0 < σSq) (hκI : 0 < κI)
    {Na J l : ℕ} (hNa : 1 ≤ Na) (hl : 1 ≤ l) (hlt : 2 * l < J + 1) :
    Tendsto
      (fun Np : ℕ ↦
        gammaOpt Ca Ct σSq κI Na Np J l /
          (Ct * (Na : ℝ) * ((Np : ℝ) * κI) ^ (2 * (l - 1)) / σSq))
      atTop (𝓝 1) := by
  have ht1 := tendsto_natCast_mul_pow_neg_atTop hκI (by omega : 1 ≤ 2 * (J + 1 - 2 * l))
  have ht2 := tendsto_natCast_mul_pow_neg_atTop hκI (by omega : 1 ≤ 2 * (J - l))
  have hden_lim : Tendsto (fun Np : ℕ ↦ σSq ^ 2 * Ca +
      σSq ^ 2 * Ct * (((Np : ℝ) * κI) ^ (2 * (J + 1 - 2 * l)))⁻¹ +
      σSq ^ 3 * (((Np : ℝ) * κI) ^ (2 * (J - l)))⁻¹) atTop (𝓝 (σSq ^ 2 * Ca)) := by
    have h := ((tendsto_const_nhds (x := σSq ^ 2 * Ca)).add (ht1.const_mul (σSq ^ 2 * Ct))).add
      (ht2.const_mul (σSq ^ 3))
    rw [mul_zero, mul_zero, add_zero, add_zero] at h
    exact h.congr (fun Np ↦ by ring)
  have hquot : Tendsto (fun Np : ℕ ↦ (σSq ^ 2 * Ca) / (σSq ^ 2 * Ca +
      σSq ^ 2 * Ct * (((Np : ℝ) * κI) ^ (2 * (J + 1 - 2 * l)))⁻¹ +
      σSq ^ 3 * (((Np : ℝ) * κI) ^ (2 * (J - l)))⁻¹)) atTop (𝓝 1) := by
    have h1 : (σSq ^ 2 * Ca) / (σSq ^ 2 * Ca) = 1 := div_self (by positivity)
    rw [← h1]
    exact tendsto_const_nhds.div hden_lim (by positivity)
  refine hquot.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with Np hNp
  have hb : (Np : ℝ) * κI ≠ 0 := (prod_Np_kappaI_pos hκI hNp).ne'
  have hpow1 : ((Np : ℝ) * κI) ^ (2 * (J - 1)) =
      ((Np : ℝ) * κI) ^ (2 * (l - 1)) * ((Np : ℝ) * κI) ^ (2 * (J - l)) := by
    rw [← pow_add]; congr 1; omega
  have hpow2 : ((Np : ℝ) * κI) ^ (2 * (J - l)) =
      ((Np : ℝ) * κI) ^ (2 * (l - 1)) * ((Np : ℝ) * κI) ^ (2 * (J + 1 - 2 * l)) := by
    rw [← pow_add]; congr 1; omega
  rw [gammaOpt_def, hpow1, hpow2]
  field_simp [hb, hCa.ne', hCt.ne', hσ.ne', (Nat.cast_ne_zero.mpr (by omega : Na ≠ 0))]
  ring_nf

/-- Second regime of Equation (13): for `l ≤ J` and `l > (J + 1) / 2` (`J + 1 < 2 * l`),
`γ(l) / (Ca * Na * (Np * κI) ^ (2 * (J - l)) / σ²) → 1` as `Np → ∞`. -/
theorem tendsto_gammaOpt_ratio_right {Ca Ct σSq κI : ℝ}
    (hCa : 0 < Ca) (hCt : 0 < Ct) (hσ : 0 < σSq) (hκI : 0 < κI)
    {Na J l : ℕ} (hNa : 1 ≤ Na) (hlJ : l ≤ J) (hgt : J + 1 < 2 * l) :
    Tendsto
      (fun Np : ℕ ↦
        gammaOpt Ca Ct σSq κI Na Np J l /
          (Ca * (Na : ℝ) * ((Np : ℝ) * κI) ^ (2 * (J - l)) / σSq))
      atTop (𝓝 1) := by
  have ht1 := tendsto_natCast_mul_pow_neg_atTop hκI (by omega : 1 ≤ 2 * (2 * l - (J + 1)))
  have ht2 := tendsto_natCast_mul_pow_neg_atTop hκI (by omega : 1 ≤ 2 * (l - 1))
  have hden_lim : Tendsto (fun Np : ℕ ↦
      σSq ^ 2 * Ca * (((Np : ℝ) * κI) ^ (2 * (2 * l - (J + 1))))⁻¹ +
      σSq ^ 2 * Ct + σSq ^ 3 * (((Np : ℝ) * κI) ^ (2 * (l - 1)))⁻¹)
      atTop (𝓝 (σSq ^ 2 * Ct)) := by
    have h := ((ht1.const_mul (σSq ^ 2 * Ca)).add (tendsto_const_nhds (x := σSq ^ 2 * Ct))).add
      (ht2.const_mul (σSq ^ 3))
    rw [mul_zero, mul_zero, zero_add, add_zero] at h
    exact h.congr (fun Np ↦ by ring)
  have hquot : Tendsto (fun Np : ℕ ↦ (σSq ^ 2 * Ct) /
      (σSq ^ 2 * Ca * (((Np : ℝ) * κI) ^ (2 * (2 * l - (J + 1))))⁻¹ +
        σSq ^ 2 * Ct + σSq ^ 3 * (((Np : ℝ) * κI) ^ (2 * (l - 1)))⁻¹)) atTop (𝓝 1) := by
    have h1 : (σSq ^ 2 * Ct) / (σSq ^ 2 * Ct) = 1 := div_self (by positivity)
    rw [← h1]
    exact tendsto_const_nhds.div hden_lim (by positivity)
  refine hquot.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with Np hNp
  have hb : (Np : ℝ) * κI ≠ 0 := (prod_Np_kappaI_pos hκI hNp).ne'
  have hpow1 : ((Np : ℝ) * κI) ^ (2 * (J - 1)) =
      ((Np : ℝ) * κI) ^ (2 * (l - 1)) * ((Np : ℝ) * κI) ^ (2 * (J - l)) := by
    rw [← pow_add]; congr 1; omega
  have hpow2 : ((Np : ℝ) * κI) ^ (2 * (l - 1)) =
      ((Np : ℝ) * κI) ^ (2 * (J - l)) * ((Np : ℝ) * κI) ^ (2 * (2 * l - (J + 1))) := by
    rw [← pow_add]; congr 1; omega
  rw [gammaOpt_def, hpow1, hpow2]
  field_simp [hb, hCa.ne', hCt.ne', hσ.ne', (Nat.cast_ne_zero.mpr (by omega : Na ≠ 0))]
  ring_nf

/-- Exact midpoint regime of Equation (13) when `1 < J` and `2 * l = J + 1`:
`γ(l) / ((Ca * Ct / (Ca + Ct)) * Na * (Np * κI) ^ (2 * (J - l)) / σ²) → 1` as `Np → ∞`. -/
theorem tendsto_gammaOpt_ratio_mid {Ca Ct σSq κI : ℝ}
    (hCa : 0 < Ca) (hCt : 0 < Ct) (hσ : 0 < σSq) (hκI : 0 < κI)
    {Na J l : ℕ} (hNa : 1 ≤ Na) (hJ : 1 < J) (hmid : 2 * l = J + 1) :
    Tendsto
      (fun Np : ℕ ↦
        gammaOpt Ca Ct σSq κI Na Np J l /
          ((Ca * Ct / (Ca + Ct)) * (Na : ℝ) * ((Np : ℝ) * κI) ^ (2 * (J - l)) / σSq))
      atTop (𝓝 1) := by
  have ht := tendsto_natCast_mul_pow_neg_atTop hκI (by omega : 1 ≤ 2 * (J - l))
  have hden_lim : Tendsto (fun Np : ℕ ↦
      σSq ^ 2 * (Ca + Ct) + σSq ^ 3 * (((Np : ℝ) * κI) ^ (2 * (J - l)))⁻¹)
      atTop (𝓝 (σSq ^ 2 * (Ca + Ct))) := by
    have h := (tendsto_const_nhds (x := σSq ^ 2 * (Ca + Ct))).add (ht.const_mul (σSq ^ 3))
    rw [mul_zero, add_zero] at h
    exact h
  have hquot : Tendsto (fun Np : ℕ ↦ (σSq ^ 2 * (Ca + Ct)) /
      (σSq ^ 2 * (Ca + Ct) + σSq ^ 3 * (((Np : ℝ) * κI) ^ (2 * (J - l)))⁻¹))
      atTop (𝓝 1) := by
    have h1 : (σSq ^ 2 * (Ca + Ct)) / (σSq ^ 2 * (Ca + Ct)) = 1 := div_self (by positivity)
    rw [← h1]
    exact tendsto_const_nhds.div hden_lim (by positivity)
  refine hquot.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with Np hNp
  have hb : (Np : ℝ) * κI ≠ 0 := (prod_Np_kappaI_pos hκI hNp).ne'
  have hJl : J - l = l - 1 := by omega
  have hpow1 : ((Np : ℝ) * κI) ^ (2 * (J - 1)) =
      ((Np : ℝ) * κI) ^ (2 * (l - 1)) * ((Np : ℝ) * κI) ^ (2 * (J - l)) := by
    rw [← pow_add]; congr 1; omega
  rw [gammaOpt_def, hpow1, hJl]
  field_simp [hb, hCa.ne', hCt.ne', hσ.ne', (by positivity : Ca + Ct ≠ 0),
    (Nat.cast_ne_zero.mpr (by omega : Na ≠ 0))]
  ring_nf

/-- Concrete witness (`Ca = 1, Ct = 1, σSq = 1, κI = 1, Na = 1, J = 3, l = 2`, satisfying
`1 ≤ 2`, `2 ≤ 3`, and `(3 + 1) / 2 ≤ 2`) showing that at the exact midpoint `l = (J + 1) / 2`
the ratio in the second branch of Equation (13) converges to `1 / 2` rather than `1`. -/
theorem gammaOpt_asymptotic_mid_paperEq_counterexample :
    Tendsto
      (fun Np : ℕ ↦
        gammaOpt 1 1 1 1 1 Np 3 2 / (1 * (1 : ℝ) * ((Np : ℝ) * 1) ^ (2 * (3 - 2)) / 1))
      atTop (𝓝 (1 / 2 : ℝ)) ∧
    ¬ Tendsto
      (fun Np : ℕ ↦
        gammaOpt 1 1 1 1 1 Np 3 2 / (1 * (1 : ℝ) * ((Np : ℝ) * 1) ^ (2 * (3 - 2)) / 1))
      atTop (𝓝 1) := by
  have hmid := tendsto_gammaOpt_ratio_mid one_pos one_pos one_pos one_pos
    (Na := 1) (J := 3) (l := 2) le_rfl (by decide) (by decide)
  have hhalf :
      Tendsto
        (fun Np : ℕ ↦
          gammaOpt 1 1 1 1 1 Np 3 2 / (1 * (1 : ℝ) * ((Np : ℝ) * 1) ^ (2 * (3 - 2)) / 1))
        atTop (𝓝 (1 / 2 : ℝ)) := by
    have hmul := hmid.const_mul (1 / 2 : ℝ)
    rw [show (1 / 2 : ℝ) * 1 = 1 / 2 by norm_num] at hmul
    refine hmul.congr fun Np ↦ by
      push_cast
      ring
  refine ⟨hhalf, fun h1 ↦ ?_⟩
  have heq : (1 / 2 : ℝ) = 1 := tendsto_nhds_unique hhalf h1
  norm_num at heq

/-- Non-asymptotic upper bound `γ(l) ≤ Ct * Na * (Np * κI) ^ (2 * (l - 1)) / σ²` for `1 ≤ l ≤ J`. -/
theorem gammaOpt_le_asymptotic_left {Ca Ct σSq κI : ℝ}
    (hCa : 0 ≤ Ca) (hCt : 0 ≤ Ct) (hσ : 0 < σSq) (hκI : 0 ≤ κI)
    (Na Np : ℕ) {J l : ℕ} (hl : 1 ≤ l) (hlJ : l ≤ J) :
    gammaOpt Ca Ct σSq κI Na Np J l ≤
      Ct * (Na : ℝ) * ((Np : ℝ) * κI) ^ (2 * (l - 1)) / σSq := by
  have hb : 0 ≤ (Np : ℝ) * κI := by positivity
  have hpow1 : ((Np : ℝ) * κI) ^ (2 * (J - 1)) =
      ((Np : ℝ) * κI) ^ (2 * (l - 1)) * ((Np : ℝ) * κI) ^ (2 * (J - l)) := by
    rw [← pow_add]; congr 1; omega
  rw [gammaOpt_def, hpow1, div_le_div_iff₀ (by positivity) hσ]
  have hdiff : (Ct * (Na : ℝ) * ((Np : ℝ) * κI) ^ (2 * (l - 1))) *
        (σSq * Ca * ((Np : ℝ) * κI) ^ (2 * (J - l)) +
          σSq * (Ct * ((Np : ℝ) * κI) ^ (2 * (l - 1)) + σSq)) -
      (Ca * Ct * (Na : ℝ) * (((Np : ℝ) * κI) ^ (2 * (l - 1)) *
        ((Np : ℝ) * κI) ^ (2 * (J - l)))) * σSq =
      Ct * (Na : ℝ) * ((Np : ℝ) * κI) ^ (2 * (l - 1)) * σSq *
        (Ct * ((Np : ℝ) * κI) ^ (2 * (l - 1)) + σSq) := by ring
  linarith [show 0 ≤ Ct * (Na : ℝ) * ((Np : ℝ) * κI) ^ (2 * (l - 1)) * σSq *
    (Ct * ((Np : ℝ) * κI) ^ (2 * (l - 1)) + σSq) by positivity]

/-- Non-asymptotic upper bound `γ(l) ≤ Ca * Na * (Np * κI) ^ (2 * (J - l)) / σ²` for `1 ≤ l ≤ J`. -/
theorem gammaOpt_le_asymptotic_right {Ca Ct σSq κI : ℝ}
    (hCa : 0 ≤ Ca) (hCt : 0 ≤ Ct) (hσ : 0 < σSq) (hκI : 0 ≤ κI)
    (Na Np : ℕ) {J l : ℕ} (hl : 1 ≤ l) (hlJ : l ≤ J) :
    gammaOpt Ca Ct σSq κI Na Np J l ≤
      Ca * (Na : ℝ) * ((Np : ℝ) * κI) ^ (2 * (J - l)) / σSq := by
  have hb : 0 ≤ (Np : ℝ) * κI := by positivity
  have hpow1 : ((Np : ℝ) * κI) ^ (2 * (J - 1)) =
      ((Np : ℝ) * κI) ^ (2 * (l - 1)) * ((Np : ℝ) * κI) ^ (2 * (J - l)) := by
    rw [← pow_add]; congr 1; omega
  rw [gammaOpt_def, hpow1, div_le_div_iff₀ (by positivity) hσ]
  have hdiff : (Ca * (Na : ℝ) * ((Np : ℝ) * κI) ^ (2 * (J - l))) *
        (σSq * Ca * ((Np : ℝ) * κI) ^ (2 * (J - l)) +
          σSq * (Ct * ((Np : ℝ) * κI) ^ (2 * (l - 1)) + σSq)) -
      (Ca * Ct * (Na : ℝ) * (((Np : ℝ) * κI) ^ (2 * (l - 1)) *
        ((Np : ℝ) * κI) ^ (2 * (J - l)))) * σSq =
      Ca * (Na : ℝ) * ((Np : ℝ) * κI) ^ (2 * (J - l)) * σSq *
        (Ca * ((Np : ℝ) * κI) ^ (2 * (J - l)) + σSq) := by ring
  linarith [show 0 ≤ Ca * (Na : ℝ) * ((Np : ℝ) * κI) ^ (2 * (J - l)) * σSq *
    (Ca * ((Np : ℝ) * κI) ^ (2 * (J - l)) + σSq) by positivity]

/-- Big-O scaling `γ(l) = O(Np ^ (2 * (l - 1)))` as `Np → ∞` for `1 ≤ l ≤ J`
(Equation 13, first branch). -/
theorem gammaOpt_isBigO_left {Ca Ct σSq κI : ℝ}
    (hCa : 0 ≤ Ca) (hCt : 0 ≤ Ct) (hσ : 0 < σSq) (hκI : 0 ≤ κI)
    (Na J l : ℕ) (hl : 1 ≤ l) (hlJ : l ≤ J) :
    (fun Np : ℕ ↦ gammaOpt Ca Ct σSq κI Na Np J l) =O[atTop]
      (fun Np : ℕ ↦ (Np : ℝ) ^ (2 * (l - 1))) := by
  refine IsBigO.of_bound (Ct * (Na : ℝ) * κI ^ (2 * (l - 1)) / σSq) ?_
  refine .of_forall fun Np ↦ ?_
  have hnn : 0 ≤ gammaOpt Ca Ct σSq κI Na Np J l := gammaOpt_nonneg hCa hCt hσ.le Na Np J l
  have hp_nn : 0 ≤ (Np : ℝ) ^ (2 * (l - 1)) := by positivity
  rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg hp_nn]
  calc
    gammaOpt Ca Ct σSq κI Na Np J l
      ≤ Ct * (Na : ℝ) * ((Np : ℝ) * κI) ^ (2 * (l - 1)) / σSq :=
        gammaOpt_le_asymptotic_left hCa hCt hσ hκI Na Np hl hlJ
    _ = (Ct * (Na : ℝ) * κI ^ (2 * (l - 1)) / σSq) * (Np : ℝ) ^ (2 * (l - 1)) := by
        rw [mul_pow]; ring

/-- Big-O scaling `γ(l) = O(Np ^ (2 * (J - l)))` as `Np → ∞` for `1 ≤ l ≤ J`
(Equation 13, second branch). -/
theorem gammaOpt_isBigO_right {Ca Ct σSq κI : ℝ}
    (hCa : 0 ≤ Ca) (hCt : 0 ≤ Ct) (hσ : 0 < σSq) (hκI : 0 ≤ κI)
    (Na J l : ℕ) (hl : 1 ≤ l) (hlJ : l ≤ J) :
    (fun Np : ℕ ↦ gammaOpt Ca Ct σSq κI Na Np J l) =O[atTop]
      (fun Np : ℕ ↦ (Np : ℝ) ^ (2 * (J - l))) := by
  refine IsBigO.of_bound (Ca * (Na : ℝ) * κI ^ (2 * (J - l)) / σSq) ?_
  refine .of_forall fun Np ↦ ?_
  have hnn : 0 ≤ gammaOpt Ca Ct σSq κI Na Np J l := gammaOpt_nonneg hCa hCt hσ.le Na Np J l
  have hp_nn : 0 ≤ (Np : ℝ) ^ (2 * (J - l)) := by positivity
  rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg hp_nn]
  calc
    gammaOpt Ca Ct σSq κI Na Np J l
      ≤ Ca * (Na : ℝ) * ((Np : ℝ) * κI) ^ (2 * (J - l)) / σSq :=
        gammaOpt_le_asymptotic_right hCa hCt hσ hκI Na Np hl hlJ
    _ = (Ca * (Na : ℝ) * κI ^ (2 * (J - l)) / σSq) * (Np : ℝ) ^ (2 * (J - l)) := by
        rw [mul_pow]; ring

end WitAsymptotics

end Papers.arxiv_2301_05469
