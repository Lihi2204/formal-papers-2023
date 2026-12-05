/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifan Shi, Yingqi Liu, Yan Sun, Zihao Lin,
   Li Shen, Xueqian Wang, Dacheng Tao, "Towards More Suitable Personalization in Federated
   Learning via Decentralized Partial Model Training", arXiv:2305.15157 (v1),
   https://arxiv.org/abs/2305.15157v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_15157.NoiseVariance

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algebraic Drift Helpers and Local Personal-Model Drift (Lemma 2)

Provides Young-inequality norm bounds (`norm_add_sq_le_young`, `norm_sub_sq_le_young`), linear
geometric-recurrence bounds, and Lemma 2 for the local `v`-SGD trajectory during
round `t`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Finset TauCeti.Probability
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2305_15157

section DriftHelpers

theorem norm_add_sq_le_young {E : Type*} [NormedAddCommGroup E] (x y : E)
    {c : ℝ} (hc : 0 < c) :
    ‖x + y‖ ^ 2 ≤ (1 + c⁻¹) * ‖x‖ ^ 2 + (1 + c) * ‖y‖ ^ 2 := by
  have hsq : ‖x + y‖ ^ 2 ≤ (‖x‖ + ‖y‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2
  have hmul : c * (‖x‖ + ‖y‖) ^ 2 ≤
      c * ((1 + c⁻¹) * ‖x‖ ^ 2 + (1 + c) * ‖y‖ ^ 2) := by
    have hdiff : c * ((1 + c⁻¹) * ‖x‖ ^ 2 + (1 + c) * ‖y‖ ^ 2) - c * (‖x‖ + ‖y‖) ^ 2 =
        (‖x‖ - c * ‖y‖) ^ 2 := by
      field_simp [hc.ne']
      ring
    linarith [sq_nonneg (‖x‖ - c * ‖y‖)]
  exact hsq.trans (le_of_mul_le_mul_left hmul hc)

theorem norm_sub_sq_le_young {E : Type*} [NormedAddCommGroup E] (x y : E)
    {c : ℝ} (hc : 0 < c) :
    ‖x - y‖ ^ 2 ≤ (1 + c⁻¹) * ‖x‖ ^ 2 + (1 + c) * ‖y‖ ^ 2 := by
  simpa [sub_eq_add_neg, norm_neg] using norm_add_sq_le_young x (-y) hc

theorem norm_add_sq_le_two {E : Type*} [NormedAddCommGroup E] (x y : E) :
    ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have h := norm_add_sq_le_young x y one_pos
  norm_num at h
  exact h

theorem norm_add_three_sq_le {E : Type*} [NormedAddCommGroup E] (x y z : E) :
    ‖x + y + z‖ ^ 2 ≤ 3 * ‖x‖ ^ 2 + 3 * ‖y‖ ^ 2 + 3 * ‖z‖ ^ 2 := by
  have h1 := norm_add_sq_le_young (x + y) z (c := 2) (by norm_num)
  have h2 := norm_add_sq_le_two x y
  linarith

theorem linear_recurrence_le {r B : ℝ} (hr1 : 1 < r)
    {a : ℕ → ℝ} (ha0 : a 0 = 0) (hstep : ∀ k, a (k + 1) ≤ r * a k + B) (k : ℕ) :
    a k ≤ ((r ^ k - 1) / (r - 1)) * B := by
  have hr_sub_pos : 0 < r - 1 := sub_pos.mpr hr1
  have hr0 : 0 ≤ r := by linarith
  induction k with
  | zero =>
    simp [ha0]
  | succ k ih =>
    have h1 := (hstep k).trans (add_le_add (mul_le_mul_of_nonneg_left ih hr0) le_rfl)
    have hcalc : r * (((r ^ k - 1) / (r - 1)) * B) + B =
        ((r ^ (k + 1) - 1) / (r - 1)) * B := by
      field_simp [hr_sub_pos.ne']
      ring
    linarith

theorem geom_sum_mono_of_le {r B : ℝ} (hr1 : 1 < r) (hB : 0 ≤ B) {k K : ℕ}
    (hk : k ≤ K) :
    ((r ^ k - 1) / (r - 1)) * B ≤ ((r ^ K - 1) / (r - 1)) * B := by
  have hr_sub_pos : 0 < r - 1 := sub_pos.mpr hr1
  have hpow : r ^ k ≤ r ^ K := pow_le_pow_right₀ hr1.le hk
  have hdiv : (r ^ k - 1) / (r - 1) ≤ (r ^ K - 1) / (r - 1) :=
    div_le_div_of_nonneg_right (sub_le_sub_right hpow 1) hr_sub_pos.le
  exact mul_le_mul_of_nonneg_right hdiv hB

private lemma geom_sum_bound_of_exp_two {K : ℕ} (hK : 1 ≤ K) :
    ((1 + 2 / (K : ℝ)) ^ K - 1) / ((1 + 2 / (K : ℝ)) - 1) ≤ 4 * (K : ℝ) := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hexp1 : 1 + 2 / (K : ℝ) ≤ Real.exp (2 / (K : ℝ)) := by
    simpa [add_comm] using Real.add_one_le_exp (2 / (K : ℝ))
  have hpow : (1 + 2 / (K : ℝ)) ^ K ≤ Real.exp 2 := by
    have h1 : (1 + 2 / (K : ℝ)) ^ K ≤ (Real.exp (2 / (K : ℝ))) ^ K :=
      pow_le_pow_left₀ (by positivity) hexp1 K
    have h2 : (Real.exp (2 / (K : ℝ))) ^ K = Real.exp 2 := by
      rw [← Real.exp_nat_mul]
      congr 1
      field_simp [hK_pos.ne']
    exact h1.trans_eq h2
  have hexp2_lt : Real.exp 2 < 9 := by
    have hlt3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    have h2eq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos 1]
  have hden : (1 + 2 / (K : ℝ)) - 1 = 2 / (K : ℝ) := by ring
  rw [hden, div_le_iff₀ (by positivity)]
  have hnum : (1 + 2 / (K : ℝ)) ^ K - 1 ≤ 8 := by linarith
  have hrhs : 4 * (K : ℝ) * (2 / (K : ℝ)) = 8 := by
    field_simp [hK_pos.ne']
    ring
  linarith

end DriftHelpers

section VDrift

variable {m : ℕ} {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [MeasurableSpace U] [BorelSpace U]
  {V : Fin m → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  [∀ i, CompleteSpace (V i)] [∀ i, MeasurableSpace (V i)] [∀ i, BorelSpace (V i)]
  {Ωs : Fin m → Type*} [∀ i, MeasurableSpace (Ωs i)] {Ω : Type*} [MeasurableSpace Ω]

private lemma v_clean_step_pw {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V']
    (vDiff g0 gk : V') (Kv : ℕ) (ηv Lv : ℝ)
    (hKv : 1 ≤ Kv) (hηv : 0 ≤ ηv) (hLv : 0 ≤ Lv)
    (hstep : 2 * (Kv : ℝ) * Lv * ηv ≤ 1) (hlip : ‖gk - g0‖ ≤ Lv * ‖vDiff‖) :
    ‖vDiff - ηv • gk‖ ^ 2 ≤
      (1 + 2 / (Kv : ℝ)) * ‖vDiff‖ ^ 2 + 4 * (Kv : ℝ) * ηv ^ 2 * ‖g0‖ ^ 2 := by
  have hKv_pos : (0 : ℝ) < Kv := Nat.cast_pos.mpr hKv
  have hc_pos : (0 : ℝ) < 2 * (Kv : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (Kv : ℝ) := by exact_mod_cast hKv
    linarith only [this]
  have hy1 := norm_sub_sq_le_young vDiff (ηv • gk) hc_pos
  have hy2 : ‖gk‖ ^ 2 ≤ 2 * Lv ^ 2 * ‖vDiff‖ ^ 2 + 2 * ‖g0‖ ^ 2 := by
    have hde : gk = (gk - g0) + g0 := by abel
    have h2 := norm_add_sq_le_two (gk - g0) g0
    rw [← hde] at h2
    have hsq : ‖gk - g0‖ ^ 2 ≤ (Lv * ‖vDiff‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hlip 2
    nlinarith only [h2, hsq]
  have hsmul : ‖ηv • gk‖ ^ 2 = ηv ^ 2 * ‖gk‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have h1c : 1 + (2 * (Kv : ℝ) - 1) = 2 * (Kv : ℝ) := by ring
  have hc_inv : (2 * (Kv : ℝ) - 1)⁻¹ ≤ (Kv : ℝ)⁻¹ := by
    refine inv_anti₀ hKv_pos ?_
    have : (1 : ℝ) ≤ Kv := by exact_mod_cast hKv
    linarith only [this]
  have hstep_sq : 4 * (Kv : ℝ) * ηv ^ 2 * Lv ^ 2 ≤ (Kv : ℝ)⁻¹ := by
    have hnn : 0 ≤ 2 * (Kv : ℝ) * Lv * ηv := by positivity
    have hsq : (2 * (Kv : ℝ) * Lv * ηv) ^ 2 ≤ 1 := by nlinarith only [hnn, hstep]
    have hdiv : 4 * (Kv : ℝ) * ηv ^ 2 * Lv ^ 2 = (2 * (Kv : ℝ) * Lv * ηv) ^ 2 * (Kv : ℝ)⁻¹ := by
      field_simp [hKv_pos.ne']
      ring
    rw [hdiv]
    exact mul_le_of_le_one_left (inv_nonneg.mpr hKv_pos.le) hsq
  have hcoeff : 1 + (2 * (Kv : ℝ) - 1)⁻¹ + 4 * (Kv : ℝ) * ηv ^ 2 * Lv ^ 2 ≤
      1 + 2 / (Kv : ℝ) := by
    have h2 : 2 / (Kv : ℝ) = (Kv : ℝ)⁻¹ + (Kv : ℝ)⁻¹ := by ring
    linarith only [hc_inv, hstep_sq, h2]
  have hmul2 := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hy2 (sq_nonneg ηv)) (by positivity : 0 ≤ 2 * (Kv : ℝ))
  have hcomb : ‖vDiff - ηv • gk‖ ^ 2 ≤
      (1 + (2 * (Kv : ℝ) - 1)⁻¹ + 4 * (Kv : ℝ) * ηv ^ 2 * Lv ^ 2) * ‖vDiff‖ ^ 2 +
        4 * (Kv : ℝ) * ηv ^ 2 * ‖g0‖ ^ 2 := by
    rw [h1c, hsmul] at hy1
    linarith only [hy1, hmul2]
  exact hcomb.trans (add_le_add (mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)) le_rfl)

/-- **Lemma 2 (`\label{le:v}`, Pillutla et al. 2022 Lemma 23)**: Per-client drift bound for the
local `v`-SGD trajectory during round `t` for all `k ≤ K_v`, under `2 K_v L_v η_v ≤ 1`. -/
theorem dfedVLocal_sub_dfedV_memLp_sq_le {useSAM : Bool} {ρ ηu ηv : ℝ} {Ku Kv : ℕ}
    {W : Matrix (Fin m) (Fin m) ℝ} {Lu Lv Luv Lvu σu σv : ℝ}
    {F : (i : Fin m) → U → V i → ℝ}
    {gradU : (i : Fin m) → U → V i → U} {gradV : (i : Fin m) → U → V i → V i}
    {stocGradU : (i : Fin m) → U → V i → Ωs i → U}
    {stocGradV : (i : Fin m) → U → V i → Ωs i → V i}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : (i : Fin m) → Measure (Ωs i)} [∀ i, IsProbabilityMeasure (μ i)]
    (hSmooth : IsPartialSmooth Lu Lv Luv Lvu F gradU gradV)
    (hVar : IsBoundedStocGradVar σu σv gradU gradV stocGradU stocGradV μ)
    (hPer : useSAM = true → IsPerSampleUSmooth Lu stocGradU)
    (hGU_sm : ∀ i,
      StronglyMeasurable (fun p : (U × V i) × Ωs i ↦ stocGradU i p.1.1 p.1.2 p.2))
    (hGV_sm : ∀ i,
      StronglyMeasurable (fun p : (U × V i) × Ωs i ↦ stocGradV i p.1.1 p.1.2 p.2))
    (u0 : Fin m → U) (v0 : (i : Fin m) → V i)
    {ξ : ∀ idx : ℕ × Bool × ℕ × Fin m, Ω → Ωs idx.2.2.2}
    (hξ_meas : ∀ idx, Measurable (ξ idx)) (hξ_map : ∀ idx, P.map (ξ idx) = μ idx.2.2.2)
    (hξ_indep : iIndepFun ξ P)
    (hKv : 1 ≤ Kv) (hηv : 0 ≤ ηv) (hstep : 2 * (Kv : ℝ) * Lv * ηv ≤ 1)
    (t : ℕ) (i : Fin m) {k : ℕ} (hk : k ≤ Kv) :
    ∫ ω, ‖dfedVLocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i ω -
        dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω‖ ^ 2 ∂P ≤
      16 * ηv ^ 2 * (Kv : ℝ) ^ 2 *
        ∫ ω, ‖gradV i (dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω)
          (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω)‖ ^ 2 ∂P +
        8 * ηv ^ 2 * (Kv : ℝ) ^ 2 * σv ^ 2 := by
  let uInit := dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i
  let vInit := dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i
  let vK := fun s ↦ dfedVLocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t s i
  let a : ℕ → ℝ := fun s ↦ ∫ ω, ‖vK s ω - vInit ω‖ ^ 2 ∂P
  let G0 : ℝ := ∫ ω, ‖gradV i (uInit ω) (vInit ω)‖ ^ 2 ∂P
  have hG0_nn : 0 ≤ G0 := integral_nonneg fun _ ↦ sq_nonneg _
  have hu_sm := (dfedRound_stronglyMeasurable (useSAM := useSAM) (ρ := ρ) (ηu := ηu) (ηv := ηv)
    (Ku := Ku) (Kv := Kv) (W := W) hGU_sm hGV_sm u0 v0 ξ t).1 i
  have hv0_sm := (dfedRound_stronglyMeasurable (useSAM := useSAM) (ρ := ρ) (ηu := ηu) (ηv := ηv)
    (Ku := Ku) (Kv := Kv) (W := W) hGU_sm hGV_sm u0 v0 ξ t).2 i
  have hu_L2 := dfedU_memLp (useSAM := useSAM) (ρ := ρ) (ηu := ηu) (ηv := ηv)
    (Ku := Ku) (Kv := Kv) (W := W) hSmooth hVar hPer hGU_sm hGV_sm u0 v0 hξ_meas hξ_map hξ_indep t i
  have hv0_L2 := dfedV_memLp (useSAM := useSAM) (ρ := ρ) (ηu := ηu) (ηv := ηv)
    (Ku := Ku) (Kv := Kv) (W := W) hSmooth hVar hPer hGU_sm hGV_sm u0 v0 hξ_meas hξ_map hξ_indep t i
  have hgrad0_L2 : MemLp (fun ω ↦ gradV i (uInit ω) (vInit ω)) 2 P :=
    hSmooth.memLp_gradV i hu_L2 hv0_L2
  have ha0 : a 0 = 0 := by simp [a, vK, vInit, dfedVLocal_zero]
  let r : ℝ := 1 + 2 / (Kv : ℝ)
  let B : ℝ := 4 * (Kv : ℝ) * ηv ^ 2 * G0 + ηv ^ 2 * σv ^ 2
  have hstep_rec : ∀ s, a (s + 1) ≤ r * a s + B := fun s ↦ by
    have hvk_sm := dfedVLocal_stronglyMeasurable (useSAM := useSAM) (ρ := ρ) (ηu := ηu)
      (ηv := ηv) (Ku := Ku) (Kv := Kv) (W := W) hGU_sm hGV_sm u0 v0 ξ t s i
    have hvk_L2 := dfedVLocal_memLp (useSAM := useSAM) (ρ := ρ) (ηu := ηu) (ηv := ηv)
      (Ku := Ku) (Kv := Kv) (W := W) hSmooth hVar hPer hGU_sm hGV_sm
      u0 v0 hξ_meas hξ_map hξ_indep t s i
    have hdiff_L2 : MemLp (fun ω ↦ vK s ω - vInit ω) 2 P := hvk_L2.sub hv0_L2
    have hA_blk : Measurable[blockSigma ξ (beforeVStep m t s)] (fun ω ↦ (uInit ω, vK s ω)) :=
      (hu_sm.mono (blockSigma_mono (beforeRound_subset_beforeVStep m t s))).measurable.prodMk
        hvk_sm.measurable
    have hZ_blk : Measurable[blockSigma ξ (beforeVStep m t s)] (fun ω ↦ vK s ω - vInit ω) :=
      (hvk_sm.sub (hv0_sm.mono (blockSigma_mono
        (beforeRound_subset_beforeVStep m t s)))).measurable
    have hInd := indepFun_of_blockSigma hξ_meas hξ_indep (disjoint_beforeVStep_singleton m t s i)
      (hZ_blk.prodMk hA_blk) (measurable_blockSigma_of_mem (Set.mem_singleton _))
    have hIndA := indepFun_of_blockSigma hξ_meas hξ_indep (disjoint_beforeVStep_singleton m t s i)
      hA_blk (measurable_blockSigma_of_mem (Set.mem_singleton _))
    have hA_meas := measurable_of_blockSigma hξ_meas hA_blk
    have hmean_aem := continuous_aestronglyMeasurable_map_prod (P := P)
      (stronglyMeasurable_of_blockSigma hξ_meas hu_sm)
      (stronglyMeasurable_of_blockSigma hξ_meas hvk_sm) (hSmooth.continuous_gradV i)
    have hgV_L2 := dfedVLocal_stocGradV_memLp (useSAM := useSAM) (ρ := ρ) (ηu := ηu) (ηv := ηv)
      (Ku := Ku) (Kv := Kv) (W := W) hSmooth hVar hPer hGU_sm hGV_sm
      u0 v0 hξ_meas hξ_map hξ_indep t s i
    have hgrad_k_L2 : MemLp (fun ω ↦ gradV i (uInit ω) (vK s ω)) 2 P :=
      hSmooth.memLp_gradV i hu_L2 hvk_L2
    have hsplit : a (s + 1) =
        ∫ ω, ‖(vK s ω - vInit ω) - ηv • gradV i (uInit ω) (vK s ω)‖ ^ 2 ∂P +
          ηv ^ 2 * ∫ ω, ‖stocGradV i (uInit ω) (vK s ω) (ξ (t, false, s, i) ω) -
            gradV i (uInit ω) (vK s ω)‖ ^ 2 ∂P := by
      have heq : (fun ω ↦ ‖vK (s + 1) ω - vInit ω‖ ^ 2) =
          fun ω ↦ ‖(vK s ω - vInit ω) - ηv • stocGradV i (uInit ω) (vK s ω)
            (ξ (t, false, s, i) ω)‖ ^ 2 := by
        ext ω
        dsimp only [vK]
        rw [dfedVLocal_succ]
        congr 2
        dsimp only [uInit]
        abel
      dsimp only [a]
      rw [heq]
      exact integral_norm_sub_step_sq_eq_of_indepFun (hGV_sm i)
        (fun p ↦ hVar.memLp_v i p.1 p.2) (fun p ↦ hVar.unbiased_v i p.1 p.2)
        hA_meas hmean_aem (hξ_meas _) (hξ_map _) hInd hdiff_L2 hgV_L2 hgrad_k_L2 ηv
    have hvar_bd : ∫ ω, ‖stocGradV i (uInit ω) (vK s ω) (ξ (t, false, s, i) ω) -
        gradV i (uInit ω) (vK s ω)‖ ^ 2 ∂P ≤ σv ^ 2 :=
      integral_norm_sub_mean_sq_le_of_indepFun (hGV_sm i)
        (fun p ↦ hVar.var_v i p.1 p.2) hA_meas hmean_aem (hξ_meas _) (hξ_map _) hIndA
        hgV_L2 hgrad_k_L2
    have hpw : ∀ ω : Ω, ‖(vK s ω - vInit ω) - ηv • gradV i (uInit ω) (vK s ω)‖ ^ 2 ≤
        r * ‖vK s ω - vInit ω‖ ^ 2 + 4 * (Kv : ℝ) * ηv ^ 2 * ‖gradV i (uInit ω) (vInit ω)‖ ^ 2 :=
      fun ω ↦ v_clean_step_pw (vK s ω - vInit ω) (gradV i (uInit ω) (vInit ω))
        (gradV i (uInit ω) (vK s ω)) Kv ηv Lv hKv hηv hSmooth.nonneg_Lv hstep
        ((hSmooth.smoothV i (uInit ω)).lipschitz _ _)
    have hint_lhs : Integrable
        (fun ω ↦ ‖(vK s ω - vInit ω) - ηv • gradV i (uInit ω) (vK s ω)‖ ^ 2) P :=
      (hdiff_L2.sub (hgrad_k_L2.const_smul ηv)).integrable_norm_pow (by norm_num)
    have hint_rhs : Integrable (fun ω ↦ r * ‖vK s ω - vInit ω‖ ^ 2 +
        4 * (Kv : ℝ) * ηv ^ 2 * ‖gradV i (uInit ω) (vInit ω)‖ ^ 2) P :=
      ((hdiff_L2.integrable_norm_pow (by norm_num)).const_mul r).add
        ((hgrad0_L2.integrable_norm_pow (by norm_num)).const_mul (4 * (Kv : ℝ) * ηv ^ 2))
    have hint_mono := integral_mono hint_lhs hint_rhs hpw
    rw [integral_add ((hdiff_L2.integrable_norm_pow (by norm_num)).const_mul r)
        ((hgrad0_L2.integrable_norm_pow (by norm_num)).const_mul _),
      integral_const_mul, integral_const_mul] at hint_mono
    have hvar_mul : ηv ^ 2 * ∫ ω, ‖stocGradV i (uInit ω) (vK s ω) (ξ (t, false, s, i) ω) -
        gradV i (uInit ω) (vK s ω)‖ ^ 2 ∂P ≤ ηv ^ 2 * σv ^ 2 :=
      mul_le_mul_of_nonneg_left hvar_bd (sq_nonneg ηv)
    dsimp only [a, B] at hint_mono ⊢
    linarith only [hsplit, hint_mono, hvar_mul]
  have hKv_pos : (0 : ℝ) < Kv := Nat.cast_pos.mpr hKv
  have hr1 : 1 < r := by
    dsimp only [r]
    linarith only [show (0 : ℝ) < 2 / (Kv : ℝ) by positivity]
  have hB0 : 0 ≤ B := by
    dsimp only [B]
    positivity
  have hrec := (linear_recurrence_le hr1 ha0 hstep_rec k).trans
    (geom_sum_mono_of_le hr1 hB0 hk)
  have hgeom := mul_le_mul_of_nonneg_right (geom_sum_bound_of_exp_two hKv) hB0
  have hfinal : 4 * (Kv : ℝ) * B ≤ 16 * ηv ^ 2 * (Kv : ℝ) ^ 2 * G0 +
      8 * ηv ^ 2 * (Kv : ℝ) ^ 2 * σv ^ 2 := by
    dsimp only [B]
    have hKv_ge : (1 : ℝ) ≤ (Kv : ℝ) := by exact_mod_cast hKv
    have hKv_le_sq : (Kv : ℝ) ≤ (Kv : ℝ) ^ 2 := by nlinarith only [hKv_ge]
    have h1 : 4 * (Kv : ℝ) * (ηv ^ 2 * σv ^ 2) ≤ 8 * ηv ^ 2 * (Kv : ℝ) ^ 2 * σv ^ 2 := by
      have h2 : 4 * (Kv : ℝ) ≤ 8 * (Kv : ℝ) ^ 2 := by linarith only [hKv_le_sq, hKv_ge]
      exact (mul_le_mul_of_nonneg_right h2 (by positivity)).trans_eq (by ring)
    linarith only [h1]
  exact (hrec.trans hgeom).trans hfinal

/-- Client-averaged version of Lemma 2. -/
theorem avg_dfedVLocal_sub_dfedV_sq_le {useSAM : Bool} {ρ ηu ηv : ℝ} {Ku Kv : ℕ}
    {W : Matrix (Fin m) (Fin m) ℝ} {Lu Lv Luv Lvu σu σv : ℝ}
    {F : (i : Fin m) → U → V i → ℝ}
    {gradU : (i : Fin m) → U → V i → U} {gradV : (i : Fin m) → U → V i → V i}
    {stocGradU : (i : Fin m) → U → V i → Ωs i → U}
    {stocGradV : (i : Fin m) → U → V i → Ωs i → V i}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : (i : Fin m) → Measure (Ωs i)} [∀ i, IsProbabilityMeasure (μ i)]
    (hSmooth : IsPartialSmooth Lu Lv Luv Lvu F gradU gradV)
    (hVar : IsBoundedStocGradVar σu σv gradU gradV stocGradU stocGradV μ)
    (hPer : useSAM = true → IsPerSampleUSmooth Lu stocGradU)
    (hGU_sm : ∀ i,
      StronglyMeasurable (fun p : (U × V i) × Ωs i ↦ stocGradU i p.1.1 p.1.2 p.2))
    (hGV_sm : ∀ i,
      StronglyMeasurable (fun p : (U × V i) × Ωs i ↦ stocGradV i p.1.1 p.1.2 p.2))
    (u0 : Fin m → U) (v0 : (i : Fin m) → V i)
    {ξ : ∀ idx : ℕ × Bool × ℕ × Fin m, Ω → Ωs idx.2.2.2}
    (hξ_meas : ∀ idx, Measurable (ξ idx)) (hξ_map : ∀ idx, P.map (ξ idx) = μ idx.2.2.2)
    (hξ_indep : iIndepFun ξ P)
    (hKv : 1 ≤ Kv) (hηv : 0 ≤ ηv) (hstep : 2 * (Kv : ℝ) * Lv * ηv ≤ 1)
    (t : ℕ) {k : ℕ} (hk : k ≤ Kv) :
    (m : ℝ)⁻¹ * ∑ i : Fin m,
        ∫ ω, ‖dfedVLocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i ω -
          dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω‖ ^ 2 ∂P ≤
      16 * ηv ^ 2 * (Kv : ℝ) ^ 2 * ((m : ℝ)⁻¹ * ∑ i : Fin m,
          ∫ ω, ‖gradV i (dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω)
            (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω)‖ ^ 2 ∂P) +
        8 * ηv ^ 2 * (Kv : ℝ) ^ 2 * σv ^ 2 := by
  by_cases hm : m = 0
  · subst hm
    simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero]
    positivity
  · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    have hsum : ∑ i : Fin m,
        ∫ ω, ‖dfedVLocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i ω -
          dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω‖ ^ 2 ∂P ≤
        ∑ i : Fin m, (16 * ηv ^ 2 * (Kv : ℝ) ^ 2 *
          ∫ ω, ‖gradV i (dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω)
            (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω)‖ ^ 2 ∂P +
          8 * ηv ^ 2 * (Kv : ℝ) ^ 2 * σv ^ 2) :=
      Finset.sum_le_sum fun i _ ↦ dfedVLocal_sub_dfedV_memLp_sq_le hSmooth hVar hPer
        hGU_sm hGV_sm u0 v0 hξ_meas hξ_map hξ_indep hKv hηv hstep t i hk
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul] at hsum
    have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hm_pos.le)
    have hconst : (m : ℝ)⁻¹ * ((m : ℝ) * (8 * ηv ^ 2 * (Kv : ℝ) ^ 2 * σv ^ 2)) =
        8 * ηv ^ 2 * (Kv : ℝ) ^ 2 * σv ^ 2 := by
      field_simp [hm_pos.ne']
    have hfact : (m : ℝ)⁻¹ * (16 * ηv ^ 2 * (Kv : ℝ) ^ 2 * ∑ i : Fin m,
        ∫ ω, ‖gradV i (dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω)
          (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω)‖ ^ 2 ∂P) =
      16 * ηv ^ 2 * (Kv : ℝ) ^ 2 * ((m : ℝ)⁻¹ * ∑ i : Fin m,
        ∫ ω, ‖gradV i (dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω)
          (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω)‖ ^ 2 ∂P) := by
      ring
    linarith only [hmul, hconst, hfact]

end VDrift

end Papers.arxiv_2305_15157
