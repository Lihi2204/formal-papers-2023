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

public import Papers.arxiv_2305_15157.LocalVDrift

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shared Local `u`-Step Bounds and Repaired Lemma 3 (DFedAlt)

Provides shared martingale/gradient decomposition lemmas for local `u`-updates and proves the
repaired client-averaged local `u`-drift bound for DFedAlt under the
missing stepsize cap `4 K_u L_u η_u ≤ 1`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Finset TauCeti.Probability
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2305_15157

section SharedUDriftHelpers

variable {m : ℕ} {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [MeasurableSpace U] [BorelSpace U]
  {V : Fin m → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  [∀ i, CompleteSpace (V i)] [∀ i, MeasurableSpace (V i)] [∀ i, BorelSpace (V i)]
  {Ωs : Fin m → Type*} [∀ i, MeasurableSpace (Ωs i)] {Ω : Type*} [MeasurableSpace Ω]

omit [CompleteSpace U] [MeasurableSpace U] [BorelSpace U]
  [∀ i, CompleteSpace (V i)] [∀ i, MeasurableSpace (V i)] [∀ i, BorelSpace (V i)] in
private lemma norm_gradU_at_local_sq_le [NeZero m] {Lu Lv Luv Lvu δ : ℝ}
    {F : (i : Fin m) → U → V i → ℝ}
    {gradU : (i : Fin m) → U → V i → U} {gradV : (i : Fin m) → U → V i → V i}
    (hSmooth : IsPartialSmooth Lu Lv Luv Lvu F gradU gradV)
    (hDiv : IsPartialGradDiversity δ gradU)
    (uK u0 : Fin m → U) (vNext : (i : Fin m) → V i) :
    (m : ℝ)⁻¹ * ∑ i : Fin m, ‖gradU i (uK i) (vNext i)‖ ^ 2 ≤
      3 * Lu ^ 2 * ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖uK i - u0 i‖ ^ 2) + 3 * δ ^ 2 +
        3 * ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖avgGradU gradU (u0 i) vNext‖ ^ 2) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hterm : ∀ i : Fin m, ‖gradU i (uK i) (vNext i)‖ ^ 2 ≤
      3 * Lu ^ 2 * ‖uK i - u0 i‖ ^ 2 +
        3 * ‖gradU i (u0 i) (vNext i) - avgGradU gradU (u0 i) vNext‖ ^ 2 +
        3 * ‖avgGradU gradU (u0 i) vNext‖ ^ 2 := fun i ↦ by
    have hde : gradU i (uK i) (vNext i) =
        (gradU i (uK i) (vNext i) - gradU i (u0 i) (vNext i)) +
          (gradU i (u0 i) (vNext i) - avgGradU gradU (u0 i) vNext) +
          avgGradU gradU (u0 i) vNext := by abel
    have h3 := norm_add_three_sq_le
      (gradU i (uK i) (vNext i) - gradU i (u0 i) (vNext i))
      (gradU i (u0 i) (vNext i) - avgGradU gradU (u0 i) vNext)
      (avgGradU gradU (u0 i) vNext)
    rw [← hde] at h3
    have hlip : ‖gradU i (uK i) (vNext i) - gradU i (u0 i) (vNext i)‖ ^ 2 ≤
        (Lu * ‖uK i - u0 i‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) ((hSmooth.smoothU i (vNext i)).lipschitz _ _) 2
    nlinarith only [h3, hlip]
  have hsum : ∑ i : Fin m, ‖gradU i (uK i) (vNext i)‖ ^ 2 ≤
      3 * Lu ^ 2 * ∑ i : Fin m, ‖uK i - u0 i‖ ^ 2 +
        3 * ∑ i : Fin m, ‖gradU i (u0 i) (vNext i) - avgGradU gradU (u0 i) vNext‖ ^ 2 +
        3 * ∑ i : Fin m, ‖avgGradU gradU (u0 i) vNext‖ ^ 2 := by
    have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
    simpa [Finset.sum_add_distrib, ← Finset.mul_sum] using hs
  have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hm_pos.le)
  have hdiv_bd := mul_le_mul_of_nonneg_left (hDiv.bound u0 vNext) (by norm_num : (0 : ℝ) ≤ 3)
  linarith only [hmul, hdiv_bd]

theorem dfedULocal_clean_step_sq_le {useSAM : Bool} {ρ ηu ηv : ℝ} {Ku Kv : ℕ}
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
    (hξ_indep : iIndepFun ξ P) (t s : ℕ) (i : Fin m) :
    ∫ ω, ‖(dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t s i ω -
        dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω) -
        ηu • stocGradU i
          (dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t s i ω)
          (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i ω)
          (ξ (t, true, s, i) ω)‖ ^ 2 ∂P ≤
      ∫ ω, ‖(dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t s i ω -
          dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω) -
          ηu • gradU i
            (dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t s i ω)
            (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i ω)‖ ^ 2 ∂P +
        ηu ^ 2 * σu ^ 2 := by
  have hu_sm := (dfedRound_stronglyMeasurable (useSAM := useSAM) (ρ := ρ) (ηu := ηu) (ηv := ηv)
    (Ku := Ku) (Kv := Kv) (W := W) hGU_sm hGV_sm u0 v0 ξ t).1 i
  have hv_sm := dfedV_succ_stronglyMeasurable_afterVPhase (useSAM := useSAM) (ρ := ρ)
    (ηu := ηu) (ηv := ηv) (Ku := Ku) (Kv := Kv) (W := W) hGU_sm hGV_sm u0 v0 ξ t i
  have huk_sm := dfedULocal_stronglyMeasurable (useSAM := useSAM) (ρ := ρ) (ηu := ηu)
    (ηv := ηv) (Ku := Ku) (Kv := Kv) (W := W) hGU_sm hGV_sm u0 v0 ξ t s i
  have hu_L2 := dfedU_memLp (useSAM := useSAM) (ρ := ρ) (ηu := ηu) (ηv := ηv)
    (Ku := Ku) (Kv := Kv) (W := W) hSmooth hVar hPer hGU_sm hGV_sm u0 v0 hξ_meas hξ_map hξ_indep
    t i
  have hv_L2 := dfedV_memLp (useSAM := useSAM) (ρ := ρ) (ηu := ηu) (ηv := ηv)
    (Ku := Ku) (Kv := Kv) (W := W) hSmooth hVar hPer hGU_sm hGV_sm u0 v0 hξ_meas hξ_map hξ_indep
    (t + 1) i
  have huk_L2 := dfedULocal_memLp (useSAM := useSAM) (ρ := ρ) (ηu := ηu) (ηv := ηv)
    (Ku := Ku) (Kv := Kv) (W := W) hSmooth hVar hPer hGU_sm hGV_sm
    u0 v0 hξ_meas hξ_map hξ_indep t s i
  have hdiff_L2 := huk_L2.sub hu_L2
  have hA_blk : Measurable[blockSigma ξ (beforeUStep m t s)] (fun ω ↦
      (dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t s i ω,
       dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i ω)) :=
    huk_sm.measurable.prodMk
      (hv_sm.mono (blockSigma_mono (afterVPhase_subset_beforeUStep m t s))).measurable
  have hZ_blk : Measurable[blockSigma ξ (beforeUStep m t s)] (fun ω ↦
      dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t s i ω -
      dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω) :=
    (huk_sm.sub (hu_sm.mono (blockSigma_mono
      ((beforeRound_subset_beforeVStep m t 0).trans ((beforeVStep_subset_afterVPhase m t 0).trans
        (afterVPhase_subset_beforeUStep m t s)))))).measurable
  have hInd := indepFun_of_blockSigma hξ_meas hξ_indep (disjoint_beforeUStep_singleton m t s i)
    (hZ_blk.prodMk hA_blk) (measurable_blockSigma_of_mem (Set.mem_singleton _))
  have hIndA := indepFun_of_blockSigma hξ_meas hξ_indep (disjoint_beforeUStep_singleton m t s i)
    hA_blk (measurable_blockSigma_of_mem (Set.mem_singleton _))
  have hA_meas := measurable_of_blockSigma hξ_meas hA_blk
  have hmean_aem := continuous_aestronglyMeasurable_map_prod (P := P)
    (stronglyMeasurable_of_blockSigma hξ_meas huk_sm)
    (stronglyMeasurable_of_blockSigma hξ_meas hv_sm) (hSmooth.continuous_gradU i)
  have hgU_L2 := dfedULocal_stocGradU_memLp (useSAM := useSAM) (ρ := ρ) (ηu := ηu) (ηv := ηv)
    (Ku := Ku) (Kv := Kv) (W := W) hSmooth hVar hPer hGU_sm hGV_sm
    u0 v0 hξ_meas hξ_map hξ_indep t s i
  have hgrad_k_L2 := hSmooth.memLp_gradU i huk_L2 hv_L2
  rw [integral_norm_sub_step_sq_eq_of_indepFun (hGU_sm i)
    (fun p ↦ hVar.memLp_u i p.1 p.2) (fun p ↦ hVar.unbiased_u i p.1 p.2)
    hA_meas hmean_aem (hξ_meas _) (hξ_map _) hInd hdiff_L2 hgU_L2 hgrad_k_L2 ηu]
  have hvar_bd := integral_norm_sub_mean_sq_le_of_indepFun (hGU_sm i)
    (fun p ↦ hVar.var_u i p.1 p.2) hA_meas hmean_aem (hξ_meas _) (hξ_map _) hIndA
    hgU_L2 hgrad_k_L2
  linarith only [mul_le_mul_of_nonneg_left hvar_bd (sq_nonneg ηu)]

theorem dfedULocal_clean_grad_young_le {useSAM : Bool} {ρ ηu ηv : ℝ} {Ku Kv : ℕ}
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
    (hξ_indep : iIndepFun ξ P) (hKu2 : 2 ≤ Ku) (t s : ℕ) (i : Fin m) :
    ∫ ω, ‖(dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t s i ω -
        dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω) -
        ηu • gradU i
          (dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t s i ω)
          (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i ω)‖ ^ 2 ∂P ≤
      (1 + (2 * (Ku : ℝ) - 1)⁻¹) * ∫ ω,
        ‖dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t s i ω -
          dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω‖ ^ 2 ∂P +
        2 * (Ku : ℝ) * ηu ^ 2 * ∫ ω, ‖gradU i
          (dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t s i ω)
          (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i ω)‖ ^ 2 ∂P := by
  have hc_pos : (0 : ℝ) < 2 * (Ku : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Ku : ℝ) := by exact_mod_cast hKu2
    linarith only [this]
  have hu_L2 := dfedU_memLp (useSAM := useSAM) (ρ := ρ) (ηu := ηu) (ηv := ηv)
    (Ku := Ku) (Kv := Kv) (W := W) hSmooth hVar hPer hGU_sm hGV_sm u0 v0 hξ_meas hξ_map hξ_indep
    t i
  have hv_L2 := dfedV_memLp (useSAM := useSAM) (ρ := ρ) (ηu := ηu) (ηv := ηv)
    (Ku := Ku) (Kv := Kv) (W := W) hSmooth hVar hPer hGU_sm hGV_sm u0 v0 hξ_meas hξ_map hξ_indep
    (t + 1) i
  have huk_L2 := dfedULocal_memLp (useSAM := useSAM) (ρ := ρ) (ηu := ηu) (ηv := ηv)
    (Ku := Ku) (Kv := Kv) (W := W) hSmooth hVar hPer hGU_sm hGV_sm
    u0 v0 hξ_meas hξ_map hξ_indep t s i
  have hdiff_L2 := huk_L2.sub hu_L2
  have hgrad_L2 := hSmooth.memLp_gradU i huk_L2 hv_L2
  have hpw : ∀ ω : Ω,
      ‖(dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t s i ω -
          dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω) -
          ηu • gradU i
            (dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t s i ω)
            (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i ω)‖ ^ 2 ≤
        (1 + (2 * (Ku : ℝ) - 1)⁻¹) *
          ‖dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t s i ω -
            dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω‖ ^ 2 +
          2 * (Ku : ℝ) * ηu ^ 2 * ‖gradU i
            (dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t s i ω)
            (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i ω)‖ ^ 2 :=
    fun ω ↦ by
      have hy := norm_sub_sq_le_young
        (dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t s i ω -
          dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω)
        (ηu • gradU i
          (dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t s i ω)
          (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i ω)) hc_pos
      have h1c : 1 + (2 * (Ku : ℝ) - 1) = 2 * (Ku : ℝ) := by ring
      have hsmul : ‖ηu • gradU i
          (dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t s i ω)
          (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i ω)‖ ^ 2 =
          ηu ^ 2 * ‖gradU i
            (dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t s i ω)
            (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i ω)‖ ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      rw [h1c, hsmul] at hy
      linarith only [hy]
  have hint_l : Integrable (fun ω ↦
      ‖(dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t s i ω -
          dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω) -
          ηu • gradU i
            (dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t s i ω)
            (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i ω)‖ ^ 2) P :=
    (hdiff_L2.sub (hgrad_L2.const_smul ηu)).integrable_norm_pow (by norm_num)
  have hint_r1 : Integrable (fun ω ↦
      (1 + (2 * (Ku : ℝ) - 1)⁻¹) *
        ‖dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t s i ω -
          dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω‖ ^ 2) P :=
    (hdiff_L2.integrable_norm_pow (by norm_num)).const_mul _
  have hint_r2 : Integrable (fun ω ↦
      2 * (Ku : ℝ) * ηu ^ 2 * ‖gradU i
        (dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t s i ω)
        (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i ω)‖ ^ 2) P :=
    (hgrad_L2.integrable_norm_pow (by norm_num)).const_mul _
  have hint_r : Integrable (fun ω ↦
      (1 + (2 * (Ku : ℝ) - 1)⁻¹) *
        ‖dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t s i ω -
          dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω‖ ^ 2 +
      2 * (Ku : ℝ) * ηu ^ 2 * ‖gradU i
        (dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t s i ω)
        (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i ω)‖ ^ 2) P :=
    hint_r1.add hint_r2
  have hm_i := integral_mono hint_l hint_r hpw
  rw [integral_add hint_r1 hint_r2, integral_const_mul, integral_const_mul] at hm_i
  exact hm_i

theorem avg_dfedULocal_grad_sq_le [NeZero m] {useSAM : Bool} {ρ ηu ηv : ℝ} {Ku Kv : ℕ}
    {W : Matrix (Fin m) (Fin m) ℝ} {Lu Lv Luv Lvu σu σv δ : ℝ}
    {F : (i : Fin m) → U → V i → ℝ}
    {gradU : (i : Fin m) → U → V i → U} {gradV : (i : Fin m) → U → V i → V i}
    {stocGradU : (i : Fin m) → U → V i → Ωs i → U}
    {stocGradV : (i : Fin m) → U → V i → Ωs i → V i}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : (i : Fin m) → Measure (Ωs i)} [∀ i, IsProbabilityMeasure (μ i)]
    (hSmooth : IsPartialSmooth Lu Lv Luv Lvu F gradU gradV)
    (hVar : IsBoundedStocGradVar σu σv gradU gradV stocGradU stocGradV μ)
    (hDiv : IsPartialGradDiversity δ gradU)
    (hPer : useSAM = true → IsPerSampleUSmooth Lu stocGradU)
    (hGU_sm : ∀ i,
      StronglyMeasurable (fun p : (U × V i) × Ωs i ↦ stocGradU i p.1.1 p.1.2 p.2))
    (hGV_sm : ∀ i,
      StronglyMeasurable (fun p : (U × V i) × Ωs i ↦ stocGradV i p.1.1 p.1.2 p.2))
    (u0 : Fin m → U) (v0 : (i : Fin m) → V i)
    {ξ : ∀ idx : ℕ × Bool × ℕ × Fin m, Ω → Ωs idx.2.2.2}
    (hξ_meas : ∀ idx, Measurable (ξ idx)) (hξ_map : ∀ idx, P.map (ξ idx) = μ idx.2.2.2)
    (hξ_indep : iIndepFun ξ P) (t s : ℕ) :
    (m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω, ‖gradU i
        (dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t s i ω)
        (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i ω)‖ ^ 2 ∂P ≤
      3 * Lu ^ 2 * ((m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω,
        ‖dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t s i ω -
          dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω‖ ^ 2 ∂P) +
        3 * δ ^ 2 + 3 * ((m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω, ‖avgGradU gradU
          (dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω)
          (fun j ↦ dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) j ω)‖ ^ 2
            ∂P) := by
  have hu_L2 := fun i ↦ dfedU_memLp (useSAM := useSAM) (ρ := ρ) (ηu := ηu) (ηv := ηv)
    (Ku := Ku) (Kv := Kv) (W := W) hSmooth hVar hPer hGU_sm hGV_sm u0 v0 hξ_meas hξ_map hξ_indep
    t i
  have hv_L2 := fun i ↦ dfedV_memLp (useSAM := useSAM) (ρ := ρ) (ηu := ηu) (ηv := ηv)
    (Ku := Ku) (Kv := Kv) (W := W) hSmooth hVar hPer hGU_sm hGV_sm u0 v0 hξ_meas hξ_map hξ_indep
    (t + 1) i
  have huk_L2 := fun i ↦ dfedULocal_memLp (useSAM := useSAM) (ρ := ρ) (ηu := ηu) (ηv := ηv)
    (Ku := Ku) (Kv := Kv) (W := W) hSmooth hVar hPer hGU_sm hGV_sm
    u0 v0 hξ_meas hξ_map hξ_indep t s i
  have havg_L2 : ∀ i : Fin m, MemLp (fun ω ↦ avgGradU gradU
      (dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω)
      (fun j ↦ dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) j ω)) 2 P :=
    fun i ↦ hSmooth.memLp_avgGradU (hu_L2 i) hv_L2
  have hpw : ∀ ω : Ω, (m : ℝ)⁻¹ * ∑ i : Fin m, ‖gradU i
      (dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t s i ω)
      (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i ω)‖ ^ 2 ≤
      3 * Lu ^ 2 * ((m : ℝ)⁻¹ * ∑ i : Fin m,
        ‖dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t s i ω -
          dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω‖ ^ 2) +
        3 * δ ^ 2 + 3 * ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖avgGradU gradU
          (dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω)
          (fun j ↦ dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) j ω)‖ ^ 2) :=
    fun ω ↦ norm_gradU_at_local_sq_le hSmooth hDiv
      (fun i ↦ dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t s i ω)
      (fun i ↦ dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω)
      (fun j ↦ dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) j ω)
  have hint_g : ∀ i : Fin m, Integrable (fun ω ↦ ‖gradU i
      (dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t s i ω)
      (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i ω)‖ ^ 2) P :=
    fun i ↦ (hSmooth.memLp_gradU i (huk_L2 i) (hv_L2 i)).integrable_norm_pow (by norm_num)
  have hint_d : ∀ i : Fin m, Integrable (fun ω ↦
      ‖dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t s i ω -
        dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω‖ ^ 2) P :=
    fun i ↦ ((huk_L2 i).sub (hu_L2 i)).integrable_norm_pow (by norm_num)
  have hint_a : ∀ i : Fin m, Integrable (fun ω ↦ ‖avgGradU gradU
      (dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω)
      (fun j ↦ dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) j ω)‖ ^ 2) P :=
    fun i ↦ (havg_L2 i).integrable_norm_pow (by norm_num)
  have hint_l : Integrable (fun ω ↦ (m : ℝ)⁻¹ * ∑ i : Fin m, ‖gradU i
      (dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t s i ω)
      (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i ω)‖ ^ 2) P :=
    (integrable_finsetSum Finset.univ fun i _ ↦ hint_g i).const_mul _
  have hint_diff : Integrable (fun ω ↦ (m : ℝ)⁻¹ * ∑ i : Fin m,
      ‖dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t s i ω -
        dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω‖ ^ 2) P :=
    (integrable_finsetSum Finset.univ fun i _ ↦ hint_d i).const_mul _
  have hint_avg : Integrable (fun ω ↦ (m : ℝ)⁻¹ * ∑ i : Fin m, ‖avgGradU gradU
      (dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω)
      (fun j ↦ dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) j ω)‖ ^ 2) P :=
    (integrable_finsetSum Finset.univ fun i _ ↦ hint_a i).const_mul _
  have hint_r1 : Integrable (fun ω ↦ 3 * Lu ^ 2 * ((m : ℝ)⁻¹ * ∑ i : Fin m,
      ‖dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t s i ω -
        dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω‖ ^ 2)) P :=
    hint_diff.const_mul _
  have hint_r2 : Integrable (fun _ : Ω ↦ 3 * δ ^ 2) P := integrable_const _
  have hint_12 : Integrable (fun ω ↦ 3 * Lu ^ 2 * ((m : ℝ)⁻¹ * ∑ i : Fin m,
      ‖dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t s i ω -
        dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω‖ ^ 2) + 3 * δ ^ 2) P :=
    hint_r1.add hint_r2
  have hint_r3 : Integrable (fun ω ↦ 3 * ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖avgGradU gradU
      (dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω)
      (fun j ↦ dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) j ω)‖ ^ 2)) P :=
    hint_avg.const_mul _
  have hint_r : Integrable (fun ω ↦ 3 * Lu ^ 2 * ((m : ℝ)⁻¹ * ∑ i : Fin m,
      ‖dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t s i ω -
        dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω‖ ^ 2) + 3 * δ ^ 2 +
      3 * ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖avgGradU gradU
        (dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω)
        (fun j ↦ dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) j ω)‖ ^ 2)) P :=
    hint_12.add hint_r3
  have hm_i := integral_mono hint_l hint_r hpw
  rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hint_g i] at hm_i
  rw [integral_add hint_12 hint_r3, integral_add hint_r1 hint_r2, integral_const, probReal_univ,
    one_smul, integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_finsetSum Finset.univ fun i _ ↦ hint_d i,
    integral_finsetSum Finset.univ fun i _ ↦ hint_a i] at hm_i
  exact hm_i

end SharedUDriftHelpers

section RepairedLemma3

variable {m : ℕ} {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [MeasurableSpace U] [BorelSpace U]
  {V : Fin m → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  [∀ i, CompleteSpace (V i)] [∀ i, MeasurableSpace (V i)] [∀ i, BorelSpace (V i)]
  {Ωs : Fin m → Type*} [∀ i, MeasurableSpace (Ωs i)] {Ω : Type*} [MeasurableSpace Ω]

private lemma geom_sum_bound_of_exp_three_halves {K : ℕ} (hK : 1 ≤ K) :
    ((1 + 3 / (2 * (K : ℝ))) ^ K - 1) / ((1 + 3 / (2 * (K : ℝ))) - 1) ≤ 3 * (K : ℝ) := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hexp1 : 1 + 3 / (2 * (K : ℝ)) ≤ Real.exp (3 / (2 * (K : ℝ))) := by
    simpa [add_comm] using Real.add_one_le_exp (3 / (2 * (K : ℝ)))
  have hpow : (1 + 3 / (2 * (K : ℝ))) ^ K ≤ Real.exp (3 / 2) := by
    have h1 : (1 + 3 / (2 * (K : ℝ))) ^ K ≤ (Real.exp (3 / (2 * (K : ℝ)))) ^ K :=
      pow_le_pow_left₀ (by positivity) hexp1 K
    have h2 : (Real.exp (3 / (2 * (K : ℝ)))) ^ K = Real.exp (3 / 2) := by
      rw [← Real.exp_nat_mul]
      congr 1
      field_simp [hK_pos.ne']
    exact h1.trans_eq h2
  have hexp32_lt : Real.exp (3 / 2) < 5 := by
    have hlt272 : Real.exp 1 < 2.72 := Real.exp_one_lt_d9.trans (by norm_num)
    have hsq : (Real.exp (3 / 2)) ^ 2 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_nat_mul]
      have h3 : ((2 : ℕ) : ℝ) * (3 / 2) = 1 + 1 + 1 := by norm_num
      rw [h3, Real.exp_add, Real.exp_add]
    have hcube : Real.exp 1 * Real.exp 1 * Real.exp 1 < 25 := by
      have hp := Real.exp_pos 1
      nlinarith only [hlt272, hp]
    nlinarith only [hsq, hcube, Real.exp_pos (3 / 2)]
  have hden : (1 + 3 / (2 * (K : ℝ))) - 1 = 3 / (2 * (K : ℝ)) := by ring
  rw [hden, div_le_iff₀ (by positivity)]
  have hnum : (1 + 3 / (2 * (K : ℝ))) ^ K - 1 ≤ 4 := by linarith only [hpow, hexp32_lt]
  have hrhs : 3 * (K : ℝ) * (3 / (2 * (K : ℝ))) = 9 / 2 := by
    field_simp [hK_pos.ne']
    ring
  linarith only [hnum, hrhs]

private lemma alt_rate_le {Ku : ℕ} {Lu ηu : ℝ} (hKu2 : 2 ≤ Ku) (hLu : 0 ≤ Lu) (hηu : 0 ≤ ηu)
    (hstep : 4 * (Ku : ℝ) * Lu * ηu ≤ 1) :
    1 + (2 * (Ku : ℝ) - 1)⁻¹ + 6 * (Ku : ℝ) * ηu ^ 2 * Lu ^ 2 ≤ 1 + 3 / (2 * (Ku : ℝ)) := by
  have hKu_pos : (0 : ℝ) < Ku := by exact_mod_cast (by omega : 0 < Ku)
  have hKu2r : (2 : ℝ) ≤ Ku := by exact_mod_cast hKu2
  have hc_inv : (2 * (Ku : ℝ) - 1)⁻¹ ≤ 3 / (4 * (Ku : ℝ)) := by
    have h34 : 4 / 3 * (Ku : ℝ) ≤ 2 * (Ku : ℝ) - 1 := by linarith only [hKu2r]
    have hinv := inv_anti₀ (by positivity) h34
    have heq : (4 / 3 * (Ku : ℝ))⁻¹ = 3 / (4 * (Ku : ℝ)) := by field_simp [hKu_pos.ne']
    linarith only [hinv, heq]
  have hstep_sq : 6 * (Ku : ℝ) * ηu ^ 2 * Lu ^ 2 ≤ 3 / (8 * (Ku : ℝ)) := by
    have hnn : 0 ≤ 4 * (Ku : ℝ) * Lu * ηu := by positivity
    have hsq : (4 * (Ku : ℝ) * Lu * ηu) ^ 2 ≤ 1 := by nlinarith only [hnn, hstep]
    have hdiv : 6 * (Ku : ℝ) * ηu ^ 2 * Lu ^ 2 =
        (4 * (Ku : ℝ) * Lu * ηu) ^ 2 * (3 / (8 * (Ku : ℝ))) := by
      field_simp [hKu_pos.ne']
      ring
    rw [hdiv]
    exact mul_le_of_le_one_left (by positivity) hsq
  have hadd : 3 / (4 * (Ku : ℝ)) + 3 / (8 * (Ku : ℝ)) ≤ 3 / (2 * (Ku : ℝ)) := by
    have h1 : 3 / (4 * (Ku : ℝ)) = 6 / (8 * (Ku : ℝ)) := by field_simp [hKu_pos.ne']; ring
    have h2 : 3 / (2 * (Ku : ℝ)) = 12 / (8 * (Ku : ℝ)) := by field_simp [hKu_pos.ne']; ring
    have h3 : 9 / (8 * (Ku : ℝ)) ≤ 12 / (8 * (Ku : ℝ)) :=
      div_le_div_of_nonneg_right (by norm_num) (by positivity)
    have h4 : 6 / (8 * (Ku : ℝ)) + 3 / (8 * (Ku : ℝ)) = 9 / (8 * (Ku : ℝ)) := by ring
    linarith only [h1, h2, h3, h4]
  linarith only [hc_inv, hstep_sq, hadd]

/-- **Repaired Lemma 3**: Client-averaged local `u`-iterate drift bound
for DFedAlt (`useSAM = false`) across all `k ≤ K_u` under the missing stepsize hypothesis
`4 K_u L_u η_u ≤ 1`. -/
theorem avg_dfedULocal_sub_dfedU_sq_le_alt [NeZero m] {ρ ηu ηv : ℝ} {Ku Kv : ℕ}
    {W : Matrix (Fin m) (Fin m) ℝ} {Lu Lv Luv Lvu σu σv δ : ℝ}
    {F : (i : Fin m) → U → V i → ℝ}
    {gradU : (i : Fin m) → U → V i → U} {gradV : (i : Fin m) → U → V i → V i}
    {stocGradU : (i : Fin m) → U → V i → Ωs i → U}
    {stocGradV : (i : Fin m) → U → V i → Ωs i → V i}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : (i : Fin m) → Measure (Ωs i)} [∀ i, IsProbabilityMeasure (μ i)]
    (hSmooth : IsPartialSmooth Lu Lv Luv Lvu F gradU gradV)
    (hVar : IsBoundedStocGradVar σu σv gradU gradV stocGradU stocGradV μ)
    (hDiv : IsPartialGradDiversity δ gradU)
    (hGU_sm : ∀ i,
      StronglyMeasurable (fun p : (U × V i) × Ωs i ↦ stocGradU i p.1.1 p.1.2 p.2))
    (hGV_sm : ∀ i,
      StronglyMeasurable (fun p : (U × V i) × Ωs i ↦ stocGradV i p.1.1 p.1.2 p.2))
    (u0 : Fin m → U) (v0 : (i : Fin m) → V i)
    {ξ : ∀ idx : ℕ × Bool × ℕ × Fin m, Ω → Ωs idx.2.2.2}
    (hξ_meas : ∀ idx, Measurable (ξ idx)) (hξ_map : ∀ idx, P.map (ξ idx) = μ idx.2.2.2)
    (hξ_indep : iIndepFun ξ P)
    (hKu : 1 ≤ Ku) (hηu : 0 ≤ ηu) (hstep : 4 * (Ku : ℝ) * Lu * ηu ≤ 1)
    (t : ℕ) {k : ℕ} (hk : k ≤ Ku) :
    (m : ℝ)⁻¹ * ∑ i : Fin m,
        ∫ ω, ‖dfedULocal false ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i ω -
          dfedU false ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω‖ ^ 2 ∂P ≤
      18 * ηu ^ 2 * (Ku : ℝ) ^ 2 * (σu ^ 2 + δ ^ 2 + (m : ℝ)⁻¹ * ∑ i : Fin m,
        ∫ ω, ‖avgGradU gradU (dfedU false ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω)
          (fun j ↦ dfedV false ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) j ω)‖ ^ 2
          ∂P) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hPer : (false : Bool) = true → IsPerSampleUSmooth Lu stocGradU := fun h ↦ by contradiction
  let a : ℕ → ℝ := fun s ↦ (m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω,
    ‖dfedULocal false ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t s i ω -
      dfedU false ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω‖ ^ 2 ∂P
  let G0 : ℝ := (m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω, ‖avgGradU gradU
    (dfedU false ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω)
    (fun j ↦ dfedV false ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) j ω)‖ ^ 2 ∂P
  have hG0_nn : 0 ≤ G0 := mul_nonneg (inv_nonneg.mpr hm_pos.le)
    (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
  by_cases hKu1 : Ku = 1
  · subst hKu1
    have hle1 : k = 0 ∨ k = 1 := by omega
    rcases hle1 with rfl | rfl
    · simp only [dfedULocal_zero, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, integral_zero, Finset.sum_const_zero, mul_zero]
      positivity [hVar.nonneg_u, hDiv.nonneg]
    · have hstep0 : ∀ i : Fin m, ∫ ω,
          ‖dfedULocal false ρ ηu ηv 1 Kv W stocGradU stocGradV u0 v0 ξ t 1 i ω -
            dfedU false ρ ηu ηv 1 Kv W stocGradU stocGradV u0 v0 ξ t i ω‖ ^ 2 ∂P ≤
          ηu ^ 2 * ∫ ω, ‖gradU i
            (dfedU false ρ ηu ηv 1 Kv W stocGradU stocGradV u0 v0 ξ t i ω)
            (dfedV false ρ ηu ηv 1 Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i ω)‖ ^ 2 ∂P +
            ηu ^ 2 * σu ^ 2 := fun i ↦ by
        have hs0 := dfedULocal_clean_step_sq_le (useSAM := false) hSmooth hVar hPer hGU_sm hGV_sm
          u0 v0 hξ_meas hξ_map hξ_indep t 0 i (ρ := ρ) (ηu := ηu) (ηv := ηv) (Ku := 1) (Kv := Kv)
          (W := W)
        have hloc : ∀ ω, dfedULocal false ρ ηu ηv 1 Kv W stocGradU stocGradV u0 v0 ξ t 1 i ω -
            dfedU false ρ ηu ηv 1 Kv W stocGradU stocGradV u0 v0 ξ t i ω =
            (dfedULocal false ρ ηu ηv 1 Kv W stocGradU stocGradV u0 v0 ξ t 0 i ω -
              dfedU false ρ ηu ηv 1 Kv W stocGradU stocGradV u0 v0 ξ t i ω) -
              ηu • stocGradU i
                (dfedULocal false ρ ηu ηv 1 Kv W stocGradU stocGradV u0 v0 ξ t 0 i ω)
                (dfedV false ρ ηu ηv 1 Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i ω)
                (ξ (t, true, 0, i) ω) := fun ω ↦ by
          rw [dfedULocal_succ, uLocalStep_false]
          abel
        simp_rw [hloc]
        simpa [dfedULocal_zero, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, integral_const_mul]
          using hs0
      have havg0 := avg_dfedULocal_grad_sq_le (useSAM := false) hSmooth hVar hDiv hPer hGU_sm hGV_sm
        u0 v0 hξ_meas hξ_map hξ_indep t 0 (ρ := ρ) (ηu := ηu) (ηv := ηv) (Ku := 1) (Kv := Kv)
        (W := W)
      simp only [dfedULocal_zero, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, integral_zero, Finset.sum_const_zero, mul_zero,
        zero_add] at havg0
      have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hstep0 i
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin,
        nsmul_eq_mul] at hsum
      have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hm_pos.le)
      have hcancel : (m : ℝ)⁻¹ * ((m : ℝ) * (ηu ^ 2 * σu ^ 2)) = ηu ^ 2 * σu ^ 2 := by
        field_simp [hm_pos.ne']
      have ha1 : a 1 ≤ 3 * ηu ^ 2 * (δ ^ 2 + G0) + ηu ^ 2 * σu ^ 2 := by
        have havg_mul := mul_le_mul_of_nonneg_left havg0 (sq_nonneg ηu)
        dsimp only [a, G0] at havg_mul ⊢
        nlinarith only [hmul, hcancel, havg_mul]
      have h18_pre : 3 * ηu ^ 2 * (δ ^ 2 + G0) + ηu ^ 2 * σu ^ 2 ≤
          18 * ηu ^ 2 * (σu ^ 2 + δ ^ 2 + G0) := by
        nlinarith only [sq_nonneg ηu, sq_nonneg σu, sq_nonneg δ, hG0_nn]
      have h18_eq : 18 * ηu ^ 2 * (σu ^ 2 + δ ^ 2 + G0) =
          18 * ηu ^ 2 * ((1 : ℕ) : ℝ) ^ 2 * (σu ^ 2 + δ ^ 2 + G0) := by norm_num
      exact (ha1.trans h18_pre).trans_eq h18_eq
  · have hKu2 : 2 ≤ Ku := by omega
    have hKu_pos : (0 : ℝ) < Ku := Nat.cast_pos.mpr hKu
    have ha0 : a 0 = 0 := by simp [a, dfedULocal_zero]
    let r : ℝ := 1 + 3 / (2 * (Ku : ℝ))
    let B : ℝ := 6 * (Ku : ℝ) * ηu ^ 2 * (σu ^ 2 + δ ^ 2 + G0)
    have hr_le := alt_rate_le hKu2 hSmooth.nonneg_Lu hηu hstep
    have hstep_rec : ∀ s, a (s + 1) ≤ r * a s + B := fun s ↦ by
      have hcomb_i : ∀ i : Fin m, ∫ ω,
          ‖dfedULocal false ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t (s + 1) i ω -
            dfedU false ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω‖ ^ 2 ∂P ≤
          (1 + (2 * (Ku : ℝ) - 1)⁻¹) * ∫ ω,
            ‖dfedULocal false ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t s i ω -
              dfedU false ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω‖ ^ 2 ∂P +
            2 * (Ku : ℝ) * ηu ^ 2 * ∫ ω, ‖gradU i
              (dfedULocal false ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t s i ω)
              (dfedV false ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i ω)‖ ^ 2 ∂P +
            ηu ^ 2 * σu ^ 2 := fun i ↦ by
        have hloc : ∀ ω,
            dfedULocal false ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t (s + 1) i ω -
            dfedU false ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω =
            (dfedULocal false ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t s i ω -
              dfedU false ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω) -
              ηu • stocGradU i
                (dfedULocal false ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t s i ω)
                (dfedV false ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i ω)
                (ξ (t, true, s, i) ω) := fun ω ↦ by
          rw [dfedULocal_succ, uLocalStep_false]
          abel
        simp_rw [hloc]
        have hs := dfedULocal_clean_step_sq_le (useSAM := false) hSmooth hVar hPer hGU_sm hGV_sm
          u0 v0 hξ_meas hξ_map hξ_indep t s i (ρ := ρ) (ηu := ηu) (ηv := ηv) (Ku := Ku) (Kv := Kv)
          (W := W)
        have hy := dfedULocal_clean_grad_young_le (useSAM := false) hSmooth hVar hPer hGU_sm hGV_sm
          u0 v0 hξ_meas hξ_map hξ_indep hKu2 t s i (ρ := ρ) (ηu := ηu) (ηv := ηv) (Kv := Kv)
          (W := W)
        linarith only [hs, hy]
      have hsum_all := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hcomb_i i
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hsum_all
      have hmul_all := mul_le_mul_of_nonneg_left hsum_all (inv_nonneg.mpr hm_pos.le)
      have hgrad_avg := avg_dfedULocal_grad_sq_le (useSAM := false) hSmooth hVar hDiv hPer hGU_sm
        hGV_sm u0 v0 hξ_meas hξ_map hξ_indep t s (ρ := ρ) (ηu := ηu) (ηv := ηv) (Ku := Ku)
        (Kv := Kv) (W := W)
      have hcancel : (m : ℝ)⁻¹ * ((m : ℝ) * (ηu ^ 2 * σu ^ 2)) = ηu ^ 2 * σu ^ 2 := by
        field_simp [hm_pos.ne']
      have hgrad_mul := mul_le_mul_of_nonneg_left hgrad_avg
        (by positivity : 0 ≤ 2 * (Ku : ℝ) * ηu ^ 2)
      have ha_nn : 0 ≤ a s := mul_nonneg (inv_nonneg.mpr hm_pos.le)
        (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      have h1_6Ku : (1 : ℝ) ≤ 6 * (Ku : ℝ) := by
        have : (1 : ℝ) ≤ (Ku : ℝ) := by exact_mod_cast hKu
        linarith only [this]
      have hsigma_le : ηu ^ 2 * σu ^ 2 ≤ 6 * (Ku : ℝ) * ηu ^ 2 * σu ^ 2 :=
        (le_mul_of_one_le_left (by positivity) h1_6Ku).trans_eq (by ring)
      have ha_sub : a (s + 1) ≤ (1 + (2 * (Ku : ℝ) - 1)⁻¹) * a s +
          2 * (Ku : ℝ) * ηu ^ 2 * (3 * Lu ^ 2 * a s + 3 * δ ^ 2 + 3 * G0) + ηu ^ 2 * σu ^ 2 := by
        dsimp only [a, G0] at hmul_all hgrad_mul ⊢
        nlinarith only [hmul_all, hcancel, hgrad_mul]
      have hr_mul := mul_le_mul_of_nonneg_right hr_le ha_nn
      dsimp only [r, B] at hr_mul ⊢
      linarith only [ha_sub, hr_mul, hsigma_le]
    have hr1 : 1 < r := by
      dsimp only [r]
      linarith only [show (0 : ℝ) < 3 / (2 * (Ku : ℝ)) by positivity]
    have hB0 : 0 ≤ B := by
      dsimp only [B]
      positivity [hVar.nonneg_u, hDiv.nonneg]
    have hrec := (linear_recurrence_le hr1 ha0 hstep_rec k).trans
      (geom_sum_mono_of_le hr1 hB0 hk)
    have hgeom := mul_le_mul_of_nonneg_right (geom_sum_bound_of_exp_three_halves hKu) hB0
    have hprod : 3 * (Ku : ℝ) * B = 18 * ηu ^ 2 * (Ku : ℝ) ^ 2 * (σu ^ 2 + δ ^ 2 + G0) := by
      dsimp only [B]
      ring
    exact (hrec.trans hgeom).trans_eq hprod

end RepairedLemma3

end Papers.arxiv_2305_15157
