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

public import Papers.arxiv_2305_15157.IterateMemLp

import Mathlib.Tactic.Linarith

/-!
# Stochastic Gradient Integrability and Space-Time Noise Variance

Proves `MemLp _ 2 P` for local `v`-, `u`-, and SAM-perturbed `u`-stochastic gradients along
`DFedAlt`/`DFedSalt` trajectories, and establishes the space-time orthogonality variance bound
`∫ ‖∑_{k<K_u, i} (g_{t,k,i} - ∇_u Fᵢ)‖² ≤ K_u m σ_u²`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Finset TauCeti.Probability
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2305_15157

section NoiseVariance

variable {m : ℕ} {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [MeasurableSpace U] [BorelSpace U]
  {V : Fin m → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  [∀ i, CompleteSpace (V i)] [∀ i, MeasurableSpace (V i)] [∀ i, BorelSpace (V i)]
  {Ωs : Fin m → Type*} [∀ i, MeasurableSpace (Ωs i)] {Ω : Type*} [MeasurableSpace Ω]

theorem dfedVLocal_stocGradV_memLp {useSAM : Bool} {ρ ηu ηv : ℝ} {Ku Kv : ℕ}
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
    (hξ_indep : iIndepFun ξ P) (t k : ℕ) (i : Fin m) :
    MemLp (fun ω ↦ stocGradV i
      (dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω)
      (dfedVLocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i ω)
      (ξ (t, false, k, i) ω)) 2 P := by
  have hu_sm := (dfedRound_stronglyMeasurable (useSAM := useSAM) (ρ := ρ) (ηu := ηu) (ηv := ηv)
    (Ku := Ku) (Kv := Kv) (W := W) hGU_sm hGV_sm u0 v0 ξ t).1 i
  have hv_sm := dfedVLocal_stronglyMeasurable (useSAM := useSAM) (ρ := ρ) (ηu := ηu) (ηv := ηv)
    (Ku := Ku) (Kv := Kv) (W := W) hGU_sm hGV_sm u0 v0 ξ t k i
  have hA_blk : Measurable[blockSigma ξ (beforeVStep m t k)] (fun ω ↦
      (dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω,
       dfedVLocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i ω)) :=
    (hu_sm.mono (blockSigma_mono (beforeRound_subset_beforeVStep m t k))).measurable.prodMk
      hv_sm.measurable
  have hA_meas := measurable_of_blockSigma hξ_meas hA_blk
  have hInd := indepFun_of_blockSigma hξ_meas hξ_indep (disjoint_beforeVStep_singleton m t k i)
    hA_blk (measurable_blockSigma_of_mem (Set.mem_singleton _))
  have hu_L2 := dfedU_memLp (useSAM := useSAM) (ρ := ρ) (ηu := ηu) (ηv := ηv)
    (Ku := Ku) (Kv := Kv) (W := W) hSmooth hVar hPer hGU_sm hGV_sm u0 v0 hξ_meas hξ_map hξ_indep t i
  have hv_L2 := dfedVLocal_memLp (useSAM := useSAM) (ρ := ρ) (ηu := ηu) (ηv := ηv)
    (Ku := Ku) (Kv := Kv) (W := W) hSmooth hVar hPer hGU_sm hGV_sm u0 v0 hξ_meas hξ_map hξ_indep
    t k i
  have hu_sm' : StronglyMeasurable
      (dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i) :=
    stronglyMeasurable_of_blockSigma hξ_meas hu_sm
  have hv_sm' : StronglyMeasurable
      (dfedVLocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i) :=
    stronglyMeasurable_of_blockSigma hξ_meas hv_sm
  exact memLp_comp_of_indepFun (hGV_sm i)
    (fun a ↦ hVar.memLp_v i a.1 a.2) (fun a ↦ hVar.unbiased_v i a.1 a.2)
    (fun a ↦ hVar.var_v i a.1 a.2) hA_meas
    (continuous_aestronglyMeasurable_map_prod hu_sm' hv_sm' (hSmooth.continuous_gradV i))
    (hξ_meas _) (hξ_map _) hInd
    (hSmooth.memLp_gradV i hu_L2 hv_L2)

theorem dfedULocal_stocGradU_memLp {useSAM : Bool} {ρ ηu ηv : ℝ} {Ku Kv : ℕ}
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
    (hξ_indep : iIndepFun ξ P) (t k : ℕ) (i : Fin m) :
    MemLp (fun ω ↦ stocGradU i
      (dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i ω)
      (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i ω)
      (ξ (t, true, k, i) ω)) 2 P := by
  have hu_sm := dfedULocal_stronglyMeasurable (useSAM := useSAM) (ρ := ρ) (ηu := ηu) (ηv := ηv)
    (Ku := Ku) (Kv := Kv) (W := W) hGU_sm hGV_sm u0 v0 ξ t k i
  have hv_sm := dfedV_succ_stronglyMeasurable_afterVPhase (useSAM := useSAM) (ρ := ρ) (ηu := ηu)
    (ηv := ηv) (Ku := Ku) (Kv := Kv) (W := W) hGU_sm hGV_sm u0 v0 ξ t i
  have hA_blk : Measurable[blockSigma ξ (beforeUStep m t k)] (fun ω ↦
      (dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i ω,
       dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i ω)) :=
    hu_sm.measurable.prodMk
      (hv_sm.mono (blockSigma_mono (afterVPhase_subset_beforeUStep m t k))).measurable
  have hA_meas := measurable_of_blockSigma hξ_meas hA_blk
  have hInd := indepFun_of_blockSigma hξ_meas hξ_indep (disjoint_beforeUStep_singleton m t k i)
    hA_blk (measurable_blockSigma_of_mem (Set.mem_singleton _))
  have hu_L2 := dfedULocal_memLp (useSAM := useSAM) (ρ := ρ) (ηu := ηu) (ηv := ηv)
    (Ku := Ku) (Kv := Kv) (W := W) hSmooth hVar hPer hGU_sm hGV_sm u0 v0 hξ_meas hξ_map hξ_indep
    t k i
  have hv_L2 :=
    dfedV_memLp (useSAM := useSAM) (ρ := ρ) (ηu := ηu) (ηv := ηv)
      (Ku := Ku) (Kv := Kv) (W := W) hSmooth hVar hPer hGU_sm hGV_sm u0 v0 hξ_meas hξ_map hξ_indep
      (t + 1) i
  have hu_sm' : StronglyMeasurable
      (dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i) :=
    stronglyMeasurable_of_blockSigma hξ_meas hu_sm
  have hv_sm' : StronglyMeasurable
      (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i) :=
    stronglyMeasurable_of_blockSigma hξ_meas hv_sm
  exact memLp_comp_of_indepFun (hGU_sm i)
    (fun a ↦ hVar.memLp_u i a.1 a.2) (fun a ↦ hVar.unbiased_u i a.1 a.2)
    (fun a ↦ hVar.var_u i a.1 a.2) hA_meas
    (continuous_aestronglyMeasurable_map_prod hu_sm' hv_sm' (hSmooth.continuous_gradU i))
    (hξ_meas _) (hξ_map _) hInd
    (hSmooth.memLp_gradU i hu_L2 hv_L2)

theorem dfedULocal_samGradU_memLp {ρ ηu ηv : ℝ} {Ku Kv : ℕ}
    {W : Matrix (Fin m) (Fin m) ℝ} {Lu Lv Luv Lvu σu σv : ℝ}
    {F : (i : Fin m) → U → V i → ℝ}
    {gradU : (i : Fin m) → U → V i → U} {gradV : (i : Fin m) → U → V i → V i}
    {stocGradU : (i : Fin m) → U → V i → Ωs i → U}
    {stocGradV : (i : Fin m) → U → V i → Ωs i → V i}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : (i : Fin m) → Measure (Ωs i)} [∀ i, IsProbabilityMeasure (μ i)]
    (hSmooth : IsPartialSmooth Lu Lv Luv Lvu F gradU gradV)
    (hVar : IsBoundedStocGradVar σu σv gradU gradV stocGradU stocGradV μ)
    (hPer : IsPerSampleUSmooth Lu stocGradU)
    (hGU_sm : ∀ i,
      StronglyMeasurable (fun p : (U × V i) × Ωs i ↦ stocGradU i p.1.1 p.1.2 p.2))
    (hGV_sm : ∀ i,
      StronglyMeasurable (fun p : (U × V i) × Ωs i ↦ stocGradV i p.1.1 p.1.2 p.2))
    (u0 : Fin m → U) (v0 : (i : Fin m) → V i)
    {ξ : ∀ idx : ℕ × Bool × ℕ × Fin m, Ω → Ωs idx.2.2.2}
    (hξ_meas : ∀ idx, Measurable (ξ idx)) (hξ_map : ∀ idx, P.map (ξ idx) = μ idx.2.2.2)
    (hξ_indep : iIndepFun ξ P) (t k : ℕ) (i : Fin m) :
    MemLp (fun ω ↦
      let uCur := dfedULocal true ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i ω
      let vCur := dfedV true ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i ω
      let g := stocGradU i uCur vCur (ξ (t, true, k, i) ω)
      stocGradU i (uCur + samPerturb ρ g) vCur (ξ (t, true, k, i) ω)) 2 P := by
  have hu_sm := dfedULocal_stronglyMeasurable hGU_sm hGV_sm u0 v0 ξ t k i
    (useSAM := true) (ρ := ρ) (ηu := ηu) (ηv := ηv) (Ku := Ku) (Kv := Kv) (W := W)
  have hv_sm := dfedV_succ_stronglyMeasurable_afterVPhase hGU_sm hGV_sm u0 v0 ξ t i
    (useSAM := true) (ρ := ρ) (ηu := ηu) (ηv := ηv) (Ku := Ku) (Kv := Kv) (W := W)
  have hA_blk : Measurable[blockSigma ξ (beforeUStep m t k)] (fun ω ↦
      (dfedULocal true ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i ω,
       dfedV true ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i ω)) :=
    hu_sm.measurable.prodMk
      (hv_sm.mono (blockSigma_mono (afterVPhase_subset_beforeUStep m t k))).measurable
  have hgU := dfedULocal_stocGradU_memLp (useSAM := true) (ρ := ρ) (ηu := ηu) (ηv := ηv)
    (Ku := Ku) (Kv := Kv) (W := W) hSmooth hVar (fun _ ↦ hPer) hGU_sm hGV_sm
    u0 v0 hξ_meas hξ_map hξ_indep t k i
  have hstep_sm : StronglyMeasurable (fun ω ↦
      let uCur := dfedULocal true ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i ω
      let vCur := dfedV true ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i ω
      let g := stocGradU i uCur vCur (ξ (t, true, k, i) ω)
      stocGradU i (uCur + samPerturb ρ g) vCur (ξ (t, true, k, i) ω)) := by
    have hxi_k : Measurable[blockSigma ξ (beforeUStep m t (k + 1))] (ξ (t, true, k, i)) :=
      measurable_blockSigma_of_mem (mem_beforeUStep_succ_of_uStep m t k i)
    have hA_succ := hA_blk.mono (blockSigma_mono (beforeUStep_subset_succ m t k)) le_rfl
    have hg_succ := (hGU_sm i).comp_measurable (hA_succ.prodMk hxi_k)
    have hu_pert :=
      (hu_sm.mono (blockSigma_mono (beforeUStep_subset_succ m t k))).add
        (stronglyMeasurable_samPerturb hg_succ ρ)
    have hv_succ :=
      hv_sm.mono (blockSigma_mono (afterVPhase_subset_beforeUStep m t (k + 1)))
    exact stronglyMeasurable_of_blockSigma hξ_meas
      ((hGU_sm i).comp_measurable ((hu_pert.measurable.prodMk hv_succ.measurable).prodMk hxi_k))
  have hbd : MemLp (fun ω ↦ ‖stocGradU i
      (dfedULocal true ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i ω)
      (dfedV true ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i ω)
      (ξ (t, true, k, i) ω)‖ + Lu * |ρ|) 2 P :=
    hgU.norm.add (memLp_const (Lu * |ρ|))
  refine hbd.mono' hstep_sm.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
  set uCur := dfedULocal true ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i ω
  set vCur := dfedV true ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i ω
  set g := stocGradU i uCur vCur (ξ (t, true, k, i) ω)
  have hPer_un := isPerSampleUSmooth_iff.mp hPer
  have hlip := hPer_un.2 i (uCur + samPerturb ρ g) uCur vCur (ξ (t, true, k, i) ω)
  rw [add_sub_cancel_left] at hlip
  have hnorm_p : ‖samPerturb ρ g‖ ≤ |ρ| := by
    rw [samPerturb_def, norm_smul, Real.norm_eq_abs, abs_div, abs_of_nonneg (norm_nonneg g)]
    by_cases hg : ‖g‖ = 0
    · simp [hg]
    · rw [div_mul_cancel₀ _ hg]
  have hm := mul_le_mul_of_nonneg_left hnorm_p hPer_un.1
  linarith [norm_le_insert' (stocGradU i (uCur + samPerturb ρ g) vCur (ξ (t, true, k, i) ω)) g]

private lemma beforeUStep_mono {m t k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    beforeUStep m t k₁ ⊆ beforeUStep m t k₂ := by
  rw [beforeUStep_def, beforeUStep_def]
  rintro idx (h | ⟨ht, hf | hk1⟩)
  · exact Or.inl h
  · exact Or.inr ⟨ht, Or.inl hf⟩
  · exact Or.inr ⟨ht, Or.inr (lt_of_lt_of_le hk1 hk)⟩

private lemma disjoint_beforeUStep_insert_singleton (m t k : ℕ) {i₁ i₂ : Fin m} (hne : i₁ ≠ i₂) :
    Disjoint (beforeUStep m t k ∪ {(t, true, k, i₁)}) {(t, true, k, i₂)} := by
  rw [Set.disjoint_union_left]
  refine ⟨disjoint_beforeUStep_singleton m t k i₂, ?_⟩
  rw [Set.disjoint_singleton]
  intro heq
  apply hne
  exact congrArg (fun idx : ℕ × Bool × ℕ × Fin m ↦ idx.2.2.2) heq

theorem dfedULocal_sum_noise_var_le {useSAM : Bool} {ρ ηu ηv : ℝ} {Ku Kv : ℕ}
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
    (hξ_indep : iIndepFun ξ P) (t : ℕ) :
    ∫ ω, ‖∑ k ∈ Finset.range Ku, ∑ i : Fin m,
      (stocGradU i
        (dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i ω)
        (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i ω)
        (ξ (t, true, k, i) ω) -
      gradU i
        (dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i ω)
        (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i ω))‖ ^ 2 ∂P ≤
      (Ku : ℝ) * (m : ℝ) * σu ^ 2 := by
  let noiseU : ℕ × Fin m → Ω → U := fun p ω ↦
    stocGradU p.2
      (dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t p.1 p.2 ω)
      (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) p.2 ω)
      (ξ (t, true, p.1, p.2) ω) -
    gradU p.2
      (dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t p.1 p.2 ω)
      (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) p.2 ω)
  have hnoise_L2 : ∀ p : ℕ × Fin m, MemLp (noiseU p) 2 P := fun p ↦ by
    have hg := dfedULocal_stocGradU_memLp (useSAM := useSAM) (ρ := ρ) (ηu := ηu) (ηv := ηv)
      (Ku := Ku) (Kv := Kv) (W := W) hSmooth hVar hPer hGU_sm hGV_sm
      u0 v0 hξ_meas hξ_map hξ_indep t p.1 p.2
    have hu := dfedULocal_memLp (useSAM := useSAM) (ρ := ρ) (ηu := ηu) (ηv := ηv)
      (Ku := Ku) (Kv := Kv) (W := W) hSmooth hVar hPer hGU_sm hGV_sm
      u0 v0 hξ_meas hξ_map hξ_indep t p.1 p.2
    have hv := dfedV_memLp (useSAM := useSAM) (ρ := ρ) (ηu := ηu) (ηv := ηv)
      (Ku := Ku) (Kv := Kv) (W := W) hSmooth hVar hPer hGU_sm hGV_sm
      u0 v0 hξ_meas hξ_map hξ_indep (t + 1) p.2
    exact hg.sub (hSmooth.memLp_gradU p.2 hu hv)
  have horth_ordered : ∀ {k₁ k₂ : ℕ} {i₁ i₂ : Fin m},
      (k₁ < k₂ ∨ (k₁ = k₂ ∧ i₁ ≠ i₂)) →
      ∫ ω, ⟪noiseU (k₁, i₁) ω, noiseU (k₂, i₂) ω⟫_ℝ ∂P = 0 := by
    intro k₁ k₂ i₁ i₂ hord
    let S : Set (ℕ × Bool × ℕ × Fin m) :=
      if k₁ < k₂ then beforeUStep m t k₂ else beforeUStep m t k₁ ∪ {(t, true, k₁, i₁)}
    have hdisj : Disjoint S {(t, true, k₂, i₂)} := by
      rcases hord with hk | ⟨rfl, hne⟩
      · dsimp only [S]
        rw [ite_eq_left_of_eq_true _ _ (eq_true hk)]
        exact disjoint_beforeUStep_singleton m t k₂ i₂
      · dsimp only [S]
        rw [ite_eq_right_of_eq_false _ _ (eq_false (lt_irrefl k₁))]
        exact disjoint_beforeUStep_insert_singleton m t k₁ hne
    have hS1_base : beforeUStep m t k₁ ⊆ S := by
      rcases hord with hk | ⟨rfl, _⟩
      · dsimp only [S]
        rw [ite_eq_left_of_eq_true _ _ (eq_true hk)]
        exact beforeUStep_mono hk.le
      · dsimp only [S]
        rw [ite_eq_right_of_eq_false _ _ (eq_false (lt_irrefl k₁))]
        exact Set.subset_union_left
    have hS1_xi : (t, true, k₁, i₁) ∈ S := by
      rcases hord with hk | ⟨rfl, _⟩
      · dsimp only [S]
        rw [ite_eq_left_of_eq_true _ _ (eq_true hk), beforeUStep_def]
        exact Or.inr ⟨rfl, Or.inr hk⟩
      · dsimp only [S]
        rw [ite_eq_right_of_eq_false _ _ (eq_false (lt_irrefl k₁))]
        exact Set.mem_union_right _ (Set.mem_singleton _)
    have hS2_base : beforeUStep m t k₂ ⊆ S := by
      rcases hord with hk | ⟨rfl, _⟩
      · dsimp only [S]
        rw [ite_eq_left_of_eq_true _ _ (eq_true hk)]
      · dsimp only [S]
        rw [ite_eq_right_of_eq_false _ _ (eq_false (lt_irrefl k₁))]
        exact Set.subset_union_left
    have hu1_blk : StronglyMeasurable[blockSigma ξ S]
        (dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k₁ i₁) :=
      (dfedULocal_stronglyMeasurable (useSAM := useSAM) (ρ := ρ) (ηu := ηu) (ηv := ηv)
        (Ku := Ku) (Kv := Kv) (W := W) hGU_sm hGV_sm u0 v0 ξ t k₁ i₁).mono
        (blockSigma_mono hS1_base)
    have hv1_blk : StronglyMeasurable[blockSigma ξ S]
        (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i₁) :=
      (dfedV_succ_stronglyMeasurable_afterVPhase (useSAM := useSAM) (ρ := ρ) (ηu := ηu)
        (ηv := ηv) (Ku := Ku) (Kv := Kv) (W := W) hGU_sm hGV_sm u0 v0 ξ t i₁).mono
        (blockSigma_mono ((afterVPhase_subset_beforeUStep m t k₁).trans hS1_base))
    have hxi1_blk : Measurable[blockSigma ξ S] (ξ (t, true, k₁, i₁)) :=
      measurable_blockSigma_of_mem hS1_xi
    have hnoise1_sm : StronglyMeasurable[blockSigma ξ S] (noiseU (k₁, i₁)) := by
      have hg1 : StronglyMeasurable[blockSigma ξ S] (fun ω ↦ stocGradU i₁
          (dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k₁ i₁ ω)
          (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i₁ ω)
          (ξ (t, true, k₁, i₁) ω)) :=
        (hGU_sm i₁).comp_measurable ((hu1_blk.measurable.prodMk hv1_blk.measurable).prodMk hxi1_blk)
      have hm1 : StronglyMeasurable[blockSigma ξ S] (fun ω ↦ gradU i₁
          (dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k₁ i₁ ω)
          (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i₁ ω)) :=
        (hSmooth.continuous_gradU i₁).comp_stronglyMeasurable (hu1_blk.prodMk hv1_blk)
      exact hg1.sub hm1
    have hu2_blk : StronglyMeasurable[blockSigma ξ S]
        (dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k₂ i₂) :=
      (dfedULocal_stronglyMeasurable (useSAM := useSAM) (ρ := ρ) (ηu := ηu) (ηv := ηv)
        (Ku := Ku) (Kv := Kv) (W := W) hGU_sm hGV_sm u0 v0 ξ t k₂ i₂).mono
        (blockSigma_mono hS2_base)
    have hv2_blk : StronglyMeasurable[blockSigma ξ S]
        (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i₂) :=
      (dfedV_succ_stronglyMeasurable_afterVPhase (useSAM := useSAM) (ρ := ρ) (ηu := ηu)
        (ηv := ηv) (Ku := Ku) (Kv := Kv) (W := W) hGU_sm hGV_sm u0 v0 ξ t i₂).mono
        (blockSigma_mono ((afterVPhase_subset_beforeUStep m t k₂).trans hS2_base))
    have hYA_blk : Measurable[blockSigma ξ S] (fun ω ↦
        (noiseU (k₁, i₁) ω,
         (dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k₂ i₂ ω,
          dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i₂ ω))) :=
      hnoise1_sm.measurable.prodMk (hu2_blk.measurable.prodMk hv2_blk.measurable)
    have hA_blk : Measurable[blockSigma ξ (beforeUStep m t k₂)] (fun ω ↦
        (dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k₂ i₂ ω,
         dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i₂ ω)) :=
      (dfedULocal_stronglyMeasurable (useSAM := useSAM) (ρ := ρ) (ηu := ηu) (ηv := ηv)
        (Ku := Ku) (Kv := Kv) (W := W) hGU_sm hGV_sm u0 v0 ξ t k₂ i₂).measurable.prodMk
        ((dfedV_succ_stronglyMeasurable_afterVPhase (useSAM := useSAM) (ρ := ρ) (ηu := ηu)
          (ηv := ηv) (Ku := Ku) (Kv := Kv) (W := W) hGU_sm hGV_sm u0 v0 ξ t i₂).mono
          (blockSigma_mono (afterVPhase_subset_beforeUStep m t k₂))).measurable
    have hInd := indepFun_of_blockSigma hξ_meas hξ_indep hdisj
      hYA_blk (measurable_blockSigma_of_mem (Set.mem_singleton _))
    have hA_meas := measurable_of_blockSigma hξ_meas hA_blk
    have hg2_L2 := dfedULocal_stocGradU_memLp (useSAM := useSAM) (ρ := ρ) (ηu := ηu) (ηv := ηv)
      (Ku := Ku) (Kv := Kv) (W := W) hSmooth hVar hPer hGU_sm hGV_sm
      u0 v0 hξ_meas hξ_map hξ_indep t k₂ i₂
    have hu2_L2 := dfedULocal_memLp (useSAM := useSAM) (ρ := ρ) (ηu := ηu) (ηv := ηv)
      (Ku := Ku) (Kv := Kv) (W := W) hSmooth hVar hPer hGU_sm hGV_sm
      u0 v0 hξ_meas hξ_map hξ_indep t k₂ i₂
    have hv2_L2 := dfedV_memLp (useSAM := useSAM) (ρ := ρ) (ηu := ηu) (ηv := ηv)
      (Ku := Ku) (Kv := Kv) (W := W) hSmooth hVar hPer hGU_sm hGV_sm
      u0 v0 hξ_meas hξ_map hξ_indep (t + 1) i₂
    have hu2_sm' : StronglyMeasurable
        (dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k₂ i₂) :=
      stronglyMeasurable_of_blockSigma hξ_meas
        (dfedULocal_stronglyMeasurable (useSAM := useSAM) (ρ := ρ) (ηu := ηu) (ηv := ηv)
          (Ku := Ku) (Kv := Kv) (W := W) hGU_sm hGV_sm u0 v0 ξ t k₂ i₂)
    have hv2_sm' : StronglyMeasurable
        (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i₂) :=
      stronglyMeasurable_of_blockSigma hξ_meas
        (dfedV_succ_stronglyMeasurable_afterVPhase (useSAM := useSAM) (ρ := ρ) (ηu := ηu)
          (ηv := ηv) (Ku := Ku) (Kv := Kv) (W := W) hGU_sm hGV_sm u0 v0 ξ t i₂)
    have hmean2_L2 := hSmooth.memLp_gradU i₂ hu2_L2 hv2_L2
    exact integral_inner_sub_mean_eq_zero_of_indepFun (hGU_sm i₂)
      (fun a ↦ hVar.memLp_u i₂ a.1 a.2) (fun a ↦ hVar.unbiased_u i₂ a.1 a.2)
      hA_meas
      (continuous_aestronglyMeasurable_map_prod hu2_sm' hv2_sm' (hSmooth.continuous_gradU i₂))
      (hξ_meas _) (hξ_map _) hInd (hnoise_L2 (k₁, i₁)) hg2_L2 hmean2_L2
  have horth : ∀ p ∈ Finset.range Ku ×ˢ (Finset.univ : Finset (Fin m)),
      ∀ q ∈ Finset.range Ku ×ˢ (Finset.univ : Finset (Fin m)),
      p ≠ q → ∫ ω, ⟪noiseU p ω, noiseU q ω⟫_ℝ ∂P = 0 := by
    intro p _ q _ hpq
    rcases lt_trichotomy p.1 q.1 with hlt | heq | hgt
    · exact horth_ordered (Or.inl hlt)
    · have hne : p.2 ≠ q.2 := fun hi ↦ hpq (Prod.ext heq hi)
      exact horth_ordered (Or.inr ⟨heq, hne⟩)
    · have hswap : (fun ω ↦ ⟪noiseU p ω, noiseU q ω⟫_ℝ) = fun ω ↦ ⟪noiseU q ω, noiseU p ω⟫_ℝ :=
        funext fun ω ↦ real_inner_comm _ _
      rw [hswap]
      exact horth_ordered (Or.inl hgt)
  have hsum_eq :
      (fun ω ↦ ∑ k ∈ Finset.range Ku, ∑ i : Fin m, noiseU (k, i) ω) =
        fun ω ↦ ∑ p ∈ Finset.range Ku ×ˢ (Finset.univ : Finset (Fin m)), noiseU p ω := by
    ext ω
    exact (Finset.sum_product (Finset.range Ku) (Finset.univ : Finset (Fin m))
      (fun p ↦ noiseU p ω)).symm
  calc ∫ ω, ‖∑ k ∈ Finset.range Ku, ∑ i : Fin m,
        (stocGradU i
          (dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i ω)
          (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i ω)
          (ξ (t, true, k, i) ω) -
        gradU i
          (dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i ω)
          (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i ω))‖ ^ 2 ∂P
      = ∫ ω, ‖∑ p ∈ Finset.range Ku ×ˢ (Finset.univ : Finset (Fin m)), noiseU p ω‖ ^ 2 ∂P := by
        refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
        exact congrArg (fun v : U ↦ ‖v‖ ^ 2) (congrFun hsum_eq ω)
    _ = ∑ p ∈ Finset.range Ku ×ˢ (Finset.univ : Finset (Fin m)), ∫ ω, ‖noiseU p ω‖ ^ 2 ∂P :=
        integral_norm_sum_sq_eq_sum_of_pairwise_inner_zero (fun p _ ↦ hnoise_L2 p) horth
    _ ≤ ∑ _p ∈ Finset.range Ku ×ˢ (Finset.univ : Finset (Fin m)), σu ^ 2 := by
        refine Finset.sum_le_sum fun p _ ↦ ?_
        have hu_sm := dfedULocal_stronglyMeasurable hGU_sm hGV_sm u0 v0 ξ t p.1 p.2
          (useSAM := useSAM) (ρ := ρ) (ηu := ηu) (ηv := ηv) (Ku := Ku) (Kv := Kv) (W := W)
        have hv_sm := dfedV_succ_stronglyMeasurable_afterVPhase hGU_sm hGV_sm u0 v0 ξ t p.2
          (useSAM := useSAM) (ρ := ρ) (ηu := ηu) (ηv := ηv) (Ku := Ku) (Kv := Kv) (W := W)
        have hA_blk : Measurable[blockSigma ξ (beforeUStep m t p.1)] (fun ω ↦
            (dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t p.1 p.2 ω,
             dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) p.2 ω)) :=
          hu_sm.measurable.prodMk
            (hv_sm.mono (blockSigma_mono (afterVPhase_subset_beforeUStep m t p.1))).measurable
        have hA_meas := measurable_of_blockSigma hξ_meas hA_blk
        have hInd := indepFun_of_blockSigma hξ_meas hξ_indep
          (disjoint_beforeUStep_singleton m t p.1 p.2)
          hA_blk (measurable_blockSigma_of_mem (Set.mem_singleton _))
        have hg_L2 := dfedULocal_stocGradU_memLp (useSAM := useSAM) (ρ := ρ) (ηu := ηu)
          (ηv := ηv) (Ku := Ku) (Kv := Kv) (W := W) hSmooth hVar hPer hGU_sm hGV_sm
          u0 v0 hξ_meas hξ_map hξ_indep t p.1 p.2
        have hu_L2 := dfedULocal_memLp (useSAM := useSAM) (ρ := ρ) (ηu := ηu) (ηv := ηv)
          (Ku := Ku) (Kv := Kv) (W := W) hSmooth hVar hPer hGU_sm hGV_sm
          u0 v0 hξ_meas hξ_map hξ_indep t p.1 p.2
        have hv_L2 := dfedV_memLp (useSAM := useSAM) (ρ := ρ) (ηu := ηu) (ηv := ηv)
          (Ku := Ku) (Kv := Kv) (W := W) hSmooth hVar hPer hGU_sm hGV_sm
          u0 v0 hξ_meas hξ_map hξ_indep (t + 1) p.2
        have hu_sm' : StronglyMeasurable
            (dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t p.1 p.2) :=
          stronglyMeasurable_of_blockSigma hξ_meas hu_sm
        have hv_sm' : StronglyMeasurable
            (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) p.2) :=
          stronglyMeasurable_of_blockSigma hξ_meas hv_sm
        dsimp only [noiseU]
        exact integral_norm_sub_mean_sq_le_of_indepFun
          (hGU_sm p.2)
          (fun a ↦ hVar.var_u p.2 a.1 a.2) hA_meas
          (continuous_aestronglyMeasurable_map_prod hu_sm' hv_sm' (hSmooth.continuous_gradU p.2))
          (hξ_meas _) (hξ_map _) hInd
          hg_L2 (hSmooth.memLp_gradU p.2 hu_L2 hv_L2)
    _ = (Ku : ℝ) * (m : ℝ) * σu ^ 2 := by
        rw [Finset.sum_const, Finset.card_product, Finset.card_range, Finset.card_fin,
          nsmul_eq_mul, Nat.cast_mul, mul_assoc]

end NoiseVariance

end Papers.arxiv_2305_15157
