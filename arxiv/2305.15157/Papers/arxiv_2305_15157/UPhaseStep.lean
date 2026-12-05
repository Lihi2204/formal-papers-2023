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

public import Papers.arxiv_2305_15157.VPhaseDescent

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Single-Step Shared-Model (`u`-Phase) Inner-Product Bound

Defines the effective stochastic gradient `uEffGrad` (unperturbed for `DFedAlt`, SAM-perturbed for
`DFedSalt`) and proves the single-step `k`-th inner-product bound `u_phase_step_inner_le` used
inside the `u`-phase descent proof.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Finset TauCeti.Probability
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2305_15157

section UPhaseStepHelpers

/-- Effective local `u`-gradient at step `k`: clean `stocGradU` for `DFedAlt` (`useSAM = false`),
or SAM-perturbed `stocGradU (u + samPerturb ρ g)` for `DFedSalt` (`useSAM = true`). -/
def uEffGrad {U V Ωs : Type*} [NormedAddCommGroup U] [SMul ℝ U]
    (useSAM : Bool) (ρ : ℝ) (stocGradU : U → V → Ωs → U) (u : U) (v : V) (ξ : Ωs) : U :=
  let g := stocGradU u v ξ
  if useSAM then stocGradU (u + samPerturb ρ g) v ξ else g

theorem uEffGrad_def {U V Ωs : Type*} [NormedAddCommGroup U] [SMul ℝ U]
    (useSAM : Bool) (ρ : ℝ) (stocGradU : U → V → Ωs → U) (u : U) (v : V) (ξ : Ωs) :
    uEffGrad useSAM ρ stocGradU u v ξ =
      let g := stocGradU u v ξ
      if useSAM then stocGradU (u + samPerturb ρ g) v ξ else g := by
  rfl

@[simp]
theorem uEffGrad_false {U V Ωs : Type*} [NormedAddCommGroup U] [SMul ℝ U]
    (ρ : ℝ) (stocGradU : U → V → Ωs → U) (u : U) (v : V) (ξ : Ωs) :
    uEffGrad false ρ stocGradU u v ξ = stocGradU u v ξ := by
  rfl

@[simp]
theorem uEffGrad_true {U V Ωs : Type*} [NormedAddCommGroup U] [SMul ℝ U]
    (ρ : ℝ) (stocGradU : U → V → Ωs → U) (u : U) (v : V) (ξ : Ωs) :
    uEffGrad true ρ stocGradU u v ξ =
      stocGradU (u + samPerturb ρ (stocGradU u v ξ)) v ξ := by
  rfl

private lemma inner_le_third_three_fourths {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x y : E) :
    ⟪x, y⟫_ℝ ≤ (1 / 3 : ℝ) * ‖x‖ ^ 2 + (3 / 4 : ℝ) * ‖y‖ ^ 2 := by
  have hsq : 0 ≤ ‖(2 : ℝ) • x - (3 : ℝ) • y‖ ^ 2 := sq_nonneg _
  have hexp : ‖(2 : ℝ) • x - (3 : ℝ) • y‖ ^ 2 =
      4 * ‖x‖ ^ 2 + 9 * ‖y‖ ^ 2 - 12 * ⟪x, y⟫_ℝ := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num),
      Real.norm_of_nonneg (by norm_num), real_inner_smul_left, real_inner_smul_right]
    ring
  linarith only [hsq, hexp]

private lemma inner_le_eighth_two {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) :
    ⟪x, y⟫_ℝ ≤ (1 / 8 : ℝ) * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have hsq : 0 ≤ ‖x - (4 : ℝ) • y‖ ^ 2 := sq_nonneg _
  have hexp : ‖x - (4 : ℝ) • y‖ ^ 2 = ‖x‖ ^ 2 + 16 * ‖y‖ ^ 2 - 8 * ⟪x, y⟫_ℝ := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (by norm_num), real_inner_smul_right]
    ring
  linarith only [hsq, hexp]

end UPhaseStepHelpers

section UPhaseStep

variable {m : ℕ} {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [MeasurableSpace U] [BorelSpace U]
  {V : Fin m → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  [∀ i, CompleteSpace (V i)] [∀ i, MeasurableSpace (V i)] [∀ i, BorelSpace (V i)]
  {Ωs : Fin m → Type*} [∀ i, MeasurableSpace (Ωs i)] {Ω : Type*} [MeasurableSpace Ω]

/-- Single local-step `u`-phase inner-product bound across clients `i : Fin m`. -/
theorem u_phase_step_inner_le [NeZero m] {useSAM : Bool} {ρ ηu ηv : ℝ} {Ku Kv : ℕ}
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
    (hξ_indep : iIndepFun ξ P) (hρ : useSAM = true → 0 ≤ ρ) (hηu : 0 ≤ ηu) (t k : ℕ) :
    (m : ℝ)⁻¹ * ∑ i : Fin m, (-ηu) * ∫ ω,
        ⟪avgGradU gradU (dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω)
            (fun j ↦ dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) j ω),
          uEffGrad useSAM ρ (stocGradU i)
            (dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i ω)
            (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i ω)
            (ξ (t, true, k, i) ω)⟫_ℝ ∂P ≤
      -(13 / 24 : ℝ) * ηu * ∫ ω, ‖avgGradU gradU
          (dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω)
          (fun j ↦ dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) j ω)‖ ^ 2 ∂P +
        (3 / 4 : ℝ) * ηu * Lu ^ 2 * ((m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω,
          ‖dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i ω -
            dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω‖ ^ 2 ∂P) +
        2 * ηu * (if useSAM then Lu ^ 2 * ρ ^ 2 else 0) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hub_sm := dfedUBar_stronglyMeasurable (useSAM := useSAM) (ρ := ρ) (ηu := ηu) (ηv := ηv)
    (Ku := Ku) (Kv := Kv) (W := W) hGU_sm hGV_sm u0 v0 ξ t
  have hv_after_sm := dfedV_succ_stronglyMeasurable_afterVPhase (useSAM := useSAM) (ρ := ρ)
    (ηu := ηu) (ηv := ηv) (Ku := Ku) (Kv := Kv) (W := W) hGU_sm hGV_sm u0 v0 ξ t
  have hub_L2 := dfedUBar_memLp (useSAM := useSAM) (ρ := ρ) (ηu := ηu) (ηv := ηv)
    (Ku := Ku) (Kv := Kv) (W := W) hSmooth hVar hPer hGU_sm hGV_sm u0 v0 hξ_meas hξ_map hξ_indep t
  have hv1_L2 := fun j ↦ dfedV_memLp (useSAM := useSAM) (ρ := ρ) (ηu := ηu) (ηv := ηv)
    (Ku := Ku) (Kv := Kv) (W := W) hSmooth hVar hPer hGU_sm hGV_sm u0 v0 hξ_meas hξ_map
    hξ_indep (t + 1) j
  let gBar : Ω → U := fun ω ↦ avgGradU gradU
    (dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω)
    (fun j ↦ dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) j ω)
  have hgBar_L2 : MemLp gBar 2 P := hSmooth.memLp_avgGradU hub_L2 hv1_L2
  have hgBar_sm : StronglyMeasurable[blockSigma ξ (beforeUStep m t k)] gBar := by
    have hsum_sm : StronglyMeasurable[blockSigma ξ (afterVPhase m t)] (fun ω ↦ ∑ j : Fin m,
        gradU j (dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω)
          (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) j ω)) := by
      refine Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ ↦ ?_
      have hub_a := hub_sm.mono (blockSigma_mono
        ((beforeRound_subset_beforeVStep m t 0).trans (beforeVStep_subset_afterVPhase m t 0)))
      exact (hSmooth.continuous_gradU j).comp_stronglyMeasurable (hub_a.prodMk (hv_after_sm j))
    have hsm_after : StronglyMeasurable[blockSigma ξ (afterVPhase m t)] gBar := by
      convert hsum_sm.const_smul (m : ℝ)⁻¹ using 1
      ext ω
      simp [gBar, avgGradU_apply]
    exact hsm_after.mono (blockSigma_mono (afterVPhase_subset_beforeUStep m t k))
  let samR : ℝ := if useSAM then Lu ^ 2 * ρ ^ 2 else 0
  have heff_mem : ∀ i : Fin m, MemLp (fun ω ↦ uEffGrad useSAM ρ (stocGradU i)
      (dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i ω)
      (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i ω)
      (ξ (t, true, k, i) ω)) 2 P := fun i ↦ by
    cases useSAM
    · simpa [uEffGrad] using dfedULocal_stocGradU_memLp (useSAM := false) (ρ := ρ) (ηu := ηu)
        (ηv := ηv) (Ku := Ku) (Kv := Kv) (W := W) hSmooth hVar hPer hGU_sm hGV_sm u0 v0 hξ_meas
        hξ_map hξ_indep t k i
    · simpa [uEffGrad] using dfedULocal_samGradU_memLp (ρ := ρ) (ηu := ηu) (ηv := ηv)
        (Ku := Ku) (Kv := Kv) (W := W) hSmooth hVar (hPer rfl) hGU_sm hGV_sm u0 v0 hξ_meas
        hξ_map hξ_indep t k i
  have hclean_mem : ∀ i : Fin m, MemLp (fun ω ↦ stocGradU i
      (dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i ω)
      (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i ω)
      (ξ (t, true, k, i) ω)) 2 P := fun i ↦
    dfedULocal_stocGradU_memLp (useSAM := useSAM) (ρ := ρ) (ηu := ηu) (ηv := ηv)
      (Ku := Ku) (Kv := Kv) (W := W) hSmooth hVar hPer hGU_sm hGV_sm u0 v0 hξ_meas hξ_map
      hξ_indep t k i
  have hterm : ∀ i : Fin m, (-ηu) * ∫ ω, ⟪gBar ω, uEffGrad useSAM ρ (stocGradU i)
        (dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i ω)
        (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i ω)
        (ξ (t, true, k, i) ω)⟫_ℝ ∂P ≤
      (-ηu) * ∫ ω, ⟪gBar ω, gradU i
          (dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω)
          (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i ω)⟫_ℝ ∂P +
        (1 / 3 : ℝ) * ηu * ∫ ω, ‖gBar ω‖ ^ 2 ∂P +
        (3 / 4 : ℝ) * ηu * Lu ^ 2 * ∫ ω,
          ‖dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i ω -
            dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω‖ ^ 2 ∂P +
        (1 / 8 : ℝ) * ηu * ∫ ω, ‖gBar ω‖ ^ 2 ∂P + 2 * ηu * samR := fun i ↦ by
    have huk_sm := dfedULocal_stronglyMeasurable (useSAM := useSAM) (ρ := ρ) (ηu := ηu)
      (ηv := ηv) (Ku := Ku) (Kv := Kv) (W := W) hGU_sm hGV_sm u0 v0 ξ t k i
    have huk_L2 := dfedULocal_memLp (useSAM := useSAM) (ρ := ρ) (ηu := ηu) (ηv := ηv)
      (Ku := Ku) (Kv := Kv) (W := W) hSmooth hVar hPer hGU_sm hGV_sm u0 v0 hξ_meas hξ_map
      hξ_indep t k i
    have hg0_L2 := hSmooth.memLp_gradU i hub_L2 (hv1_L2 i)
    have hgk_L2 := hSmooth.memLp_gradU i huk_L2 (hv1_L2 i)
    have hA_blk : Measurable[blockSigma ξ (beforeUStep m t k)] (fun ω ↦
        (dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i ω,
         dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i ω)) :=
      huk_sm.measurable.prodMk
        ((hv_after_sm i).mono (blockSigma_mono (afterVPhase_subset_beforeUStep m t k))).measurable
    have hInd := indepFun_of_blockSigma hξ_meas hξ_indep (disjoint_beforeUStep_singleton m t k i)
      (hgBar_sm.measurable.prodMk hA_blk) (measurable_blockSigma_of_mem (Set.mem_singleton _))
    have hA_meas := measurable_of_blockSigma hξ_meas hA_blk
    have huk_sm' := stronglyMeasurable_of_blockSigma hξ_meas huk_sm
    have hv1_sm' := stronglyMeasurable_of_blockSigma hξ_meas (hv_after_sm i)
    have hmean_aem := continuous_aestronglyMeasurable_map_prod (P := P) huk_sm' hv1_sm'
      (hSmooth.continuous_gradU i)
    have hfub := integral_inner_eq_inner_mean_of_indepFun (hGU_sm i)
      (fun p ↦ hVar.memLp_u i p.1 p.2) (fun p ↦ hVar.unbiased_u i p.1 p.2)
      hA_meas hmean_aem (hξ_meas _) (hξ_map _) hInd hgBar_L2 (hclean_mem i) hgk_L2
    let cleanG : Ω → U := fun ω ↦ stocGradU i
      (dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i ω)
      (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i ω)
      (ξ (t, true, k, i) ω)
    let effG : Ω → U := fun ω ↦ uEffGrad useSAM ρ (stocGradU i)
      (dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i ω)
      (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i ω)
      (ξ (t, true, k, i) ω)
    have hsplit : (fun ω ↦ ⟪gBar ω, effG ω⟫_ℝ) =
        fun ω ↦ ⟪gBar ω, cleanG ω⟫_ℝ + ⟪gBar ω, effG ω - cleanG ω⟫_ℝ := by
      ext ω
      rw [← inner_add_right]
      congr 1
      abel
    have hi1 : Integrable (fun ω ↦ ⟪gBar ω, cleanG ω⟫_ℝ) P :=
      integrable_real_inner hgBar_L2 (hclean_mem i)
    have hi2 : Integrable (fun ω ↦ ⟪gBar ω, effG ω - cleanG ω⟫_ℝ) P :=
      integrable_real_inner hgBar_L2 ((heff_mem i).sub (hclean_mem i))
    have hclean_eq : (-ηu) * ∫ ω, ⟪gBar ω, cleanG ω⟫_ℝ ∂P =
        (-ηu) * ∫ ω, ⟪gBar ω, gradU i
            (dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω)
            (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i ω)⟫_ℝ ∂P +
          ηu * ∫ ω, ⟪gBar ω, gradU i
            (dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω)
            (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i ω) -
            gradU i (dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i ω)
              (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i ω)⟫_ℝ ∂P := by
      have hi_g0 := integrable_real_inner hgBar_L2 hg0_L2
      have hi_diff := integrable_real_inner hgBar_L2 (hg0_L2.sub hgk_L2)
      have hsub : (fun ω ↦ ⟪gBar ω, gradU i
          (dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i ω)
          (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i ω)⟫_ℝ) =
          fun ω ↦ ⟪gBar ω, gradU i
            (dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω)
            (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i ω)⟫_ℝ -
          ⟪gBar ω, gradU i
            (dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω)
            (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i ω) -
            gradU i (dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i ω)
              (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i ω)⟫_ℝ := by
        ext ω
        rw [← inner_sub_right]
        congr 1
        abel
      have his := integral_sub hi_g0 hi_diff
      simp only [Pi.sub_apply] at his
      rw [hfub, hsub, his]
      ring
    have hdiff_bd : ηu * ∫ ω, ⟪gBar ω, gradU i
          (dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω)
          (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i ω) -
          gradU i (dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i ω)
            (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i ω)⟫_ℝ ∂P ≤
        (1 / 3 : ℝ) * ηu * ∫ ω, ‖gBar ω‖ ^ 2 ∂P +
        (3 / 4 : ℝ) * ηu * Lu ^ 2 * ∫ ω,
          ‖dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i ω -
            dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω‖ ^ 2 ∂P := by
      have hint_r1 : Integrable (fun ω ↦ (1 / 3 : ℝ) * ‖gBar ω‖ ^ 2) P :=
        (hgBar_L2.integrable_norm_pow (by norm_num)).const_mul _
      have hint_r2 : Integrable (fun ω ↦ (3 / 4 : ℝ) * (Lu ^ 2 *
          ‖dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i ω -
            dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω‖ ^ 2)) P :=
        (((huk_L2.sub hub_L2).integrable_norm_pow (by norm_num)).const_mul _).const_mul _
      have hpw : ∀ ω : Ω, ⟪gBar ω, gradU i
            (dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω)
            (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i ω) -
            gradU i (dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i ω)
              (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i ω)⟫_ℝ ≤
          (1 / 3 : ℝ) * ‖gBar ω‖ ^ 2 + (3 / 4 : ℝ) * (Lu ^ 2 *
            ‖dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i ω -
              dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω‖ ^ 2) := fun ω ↦ by
        have hy := inner_le_third_three_fourths (gBar ω) (gradU i
            (dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω)
            (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i ω) -
          gradU i (dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i ω)
            (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i ω))
        have hlip := pow_le_pow_left₀ (norm_nonneg _)
          ((hSmooth.smoothU i
            (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i ω)).lipschitz
            (dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω)
            (dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i ω)) 2
        rw [mul_pow, norm_sub_rev
          (dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω)
          (dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i ω)] at hlip
        linarith only [hy, hlip]
      have hm := integral_mono (integrable_real_inner hgBar_L2 (hg0_L2.sub hgk_L2))
        (hint_r1.add hint_r2) hpw
      have hadd := integral_add hint_r1 hint_r2
      simp only [Pi.add_apply, Pi.sub_apply] at hm hadd
      rw [hadd, integral_const_mul, integral_const_mul, integral_const_mul] at hm
      have hmul := mul_le_mul_of_nonneg_left hm hηu
      linarith only [hmul]
    have hsam_bd : (-ηu) * ∫ ω, ⟪gBar ω, effG ω - cleanG ω⟫_ℝ ∂P ≤
        (1 / 8 : ℝ) * ηu * ∫ ω, ‖gBar ω‖ ^ 2 ∂P + 2 * ηu * samR := by
      have hneg_eq : (-ηu) * ∫ ω, ⟪gBar ω, effG ω - cleanG ω⟫_ℝ ∂P =
          ηu * ∫ ω, ⟪gBar ω, cleanG ω - effG ω⟫_ℝ ∂P := by
        have hs : (fun ω ↦ ⟪gBar ω, cleanG ω - effG ω⟫_ℝ) =
            fun ω ↦ -⟪gBar ω, effG ω - cleanG ω⟫_ℝ := by
          ext ω
          rw [← inner_neg_right, neg_sub]
        rw [hs, integral_neg]
        ring
      rw [hneg_eq]
      have hint_r : Integrable (fun ω ↦ (1 / 8 : ℝ) * ‖gBar ω‖ ^ 2 + 2 * samR) P :=
        ((hgBar_L2.integrable_norm_pow (by norm_num)).const_mul _).add (integrable_const _)
      have hpw : ∀ ω : Ω, ⟪gBar ω, cleanG ω - effG ω⟫_ℝ ≤
          (1 / 8 : ℝ) * ‖gBar ω‖ ^ 2 + 2 * samR := fun ω ↦ by
        have hy := inner_le_eighth_two (gBar ω) (cleanG ω - effG ω)
        have hsam_sq : ‖cleanG ω - effG ω‖ ^ 2 ≤ samR := by
          cases useSAM
          · simp [cleanG, effG, uEffGrad, samR]
          · have hPer_un := isPerSampleUSmooth_iff.mp (hPer rfl)
            have hlip := hPer_un.2 i
              (dfedULocal true ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i ω +
                samPerturb ρ (cleanG ω))
              (dfedULocal true ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i ω)
              (dfedV true ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i ω)
              (ξ (t, true, k, i) ω)
            rw [add_sub_cancel_left] at hlip
            have hnorm_b : ‖cleanG ω - effG ω‖ ≤ Lu * ρ := by
              rw [norm_sub_rev]
              exact hlip.trans (mul_le_mul_of_nonneg_left (norm_samPerturb_le (hρ rfl) _) hPer_un.1)
            have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm_b 2
            simpa [samR, mul_pow] using hsq
        linarith only [hy, hsam_sq]
      have hi2' := integrable_real_inner hgBar_L2 ((hclean_mem i).sub (heff_mem i))
      have hm_sam := integral_mono hi2' hint_r hpw
      have hint_r_eq : ∫ ω, ((1 / 8 : ℝ) * ‖gBar ω‖ ^ 2 + 2 * samR) ∂P =
          (1 / 8 : ℝ) * ∫ ω, ‖gBar ω‖ ^ 2 ∂P + 2 * samR := by
        have hadd := integral_add
          ((hgBar_L2.integrable_norm_pow (by norm_num)).const_mul (1 / 8 : ℝ))
          (integrable_const (2 * samR))
        dsimp only [Pi.add_apply] at hadd
        rw [hadd, integral_const_mul, integral_const, probReal_univ, one_smul]
      have hm_mul := mul_le_mul_of_nonneg_left (hm_sam.trans_eq hint_r_eq) hηu
      simp only [Pi.sub_apply] at hm_mul
      dsimp only [cleanG, effG]
      linarith only [hm_mul]
    have hadd_i := integral_add hi1 hi2
    rw [show (fun ω ↦ ⟪gBar ω, uEffGrad useSAM ρ (stocGradU i)
          (dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i ω)
          (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i ω)
          (ξ (t, true, k, i) ω)⟫_ℝ) = fun ω ↦ ⟪gBar ω, effG ω⟫_ℝ from rfl,
      hsplit, hadd_i]
    dsimp only [cleanG, effG] at hclean_eq hsam_bd
    linarith only [hclean_eq, hdiff_bd, hsam_bd]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
  have hgBar_id : (m : ℝ)⁻¹ * ∑ i : Fin m, (-ηu) * ∫ ω, ⟪gBar ω, gradU i
        (dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω)
        (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i ω)⟫_ℝ ∂P =
      -ηu * ∫ ω, ‖gBar ω‖ ^ 2 ∂P := by
    have hint_g0 : ∀ i : Fin m, Integrable (fun ω ↦ ⟪gBar ω, gradU i
        (dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω)
        (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i ω)⟫_ℝ) P := fun i ↦
      integrable_real_inner hgBar_L2 (hSmooth.memLp_gradU i hub_L2 (hv1_L2 i))
    rw [← Finset.mul_sum, ← integral_finsetSum Finset.univ fun i _ ↦ hint_g0 i]
    have hpt : (fun ω ↦ ∑ i : Fin m, ⟪gBar ω, gradU i
        (dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω)
        (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i ω)⟫_ℝ) =
        fun ω ↦ (m : ℝ) * ‖gBar ω‖ ^ 2 := by
      ext ω
      rw [← inner_sum]
      have hsm : ∑ i : Fin m, gradU i
          (dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω)
          (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i ω) =
          (m : ℝ) • gBar ω := by
        dsimp only [gBar]
        rw [avgGradU_apply, smul_smul, mul_inv_cancel₀ hm_ne, one_smul]
      rw [hsm, real_inner_smul_right, real_inner_self_eq_norm_sq]
    rw [hpt, integral_const_mul]
    field_simp [hm_ne]
  simp only [Finset.sum_add_distrib] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hm_pos.le)
  have hrhs_eq : (m : ℝ)⁻¹ * (∑ i : Fin m, (-ηu) * ∫ ω, ⟪gBar ω, gradU i
          (dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω)
          (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i ω)⟫_ℝ ∂P +
        ∑ _i : Fin m, (1 / 3 : ℝ) * ηu * ∫ ω, ‖gBar ω‖ ^ 2 ∂P +
        ∑ i : Fin m, (3 / 4 : ℝ) * ηu * Lu ^ 2 * ∫ ω,
          ‖dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i ω -
            dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω‖ ^ 2 ∂P +
        ∑ _i : Fin m, (1 / 8 : ℝ) * ηu * ∫ ω, ‖gBar ω‖ ^ 2 ∂P +
        ∑ _i : Fin m, 2 * ηu * samR) =
      -(13 / 24 : ℝ) * ηu * ∫ ω, ‖gBar ω‖ ^ 2 ∂P +
        (3 / 4 : ℝ) * ηu * Lu ^ 2 * ((m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω,
          ‖dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i ω -
            dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω‖ ^ 2 ∂P) +
        2 * ηu * samR := by
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    rw [mul_add, mul_add, mul_add, mul_add, hgBar_id, ← Finset.mul_sum]
    field_simp [hm_ne]
    ring
  exact hmul.trans_eq hrhs_eq

end UPhaseStep

end Papers.arxiv_2305_15157
