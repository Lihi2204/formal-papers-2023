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

public import Papers.arxiv_2305_15157.LocalUDrift

import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-Step Personal-Model (`v`-Phase) Descent Inequality

Proves `integrable_real_inner` and the per-round `v`-phase descent bound `v_phase_descent_le`
for both `DFedAlt` (`useSAM = false`) and `DFedSalt` (`useSAM = true`) under `40 K_v L_v η_v ≤ 1`,
repairing the `v_i^{t,k}` vs `v_i^t` mismatch and eliminating the spurious `L_v + 1` artifact via
the exact three-vector inner-product identity.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Finset TauCeti.Probability
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2305_15157

section VPhaseHelpers

private noncomputable def realInnerSL (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] : E →L[ℝ] E →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun x ↦
        { toFun := fun y ↦ ⟪x, y⟫_ℝ
          map_add' := fun y z ↦ inner_add_right x y z
          map_smul' := fun c y ↦ real_inner_smul_right x y c }
      map_add' := fun x y ↦ by ext z; exact inner_add_left x y z
      map_smul' := fun c x ↦ by ext z; exact real_inner_smul_left x z c }
    1 (fun x y ↦ by simpa using abs_real_inner_le_norm x y)

theorem integrable_real_inner {E Ω : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → E}
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    Integrable (fun ω ↦ ⟪X ω, Y ω⟫_ℝ) P :=
  memLp_one_iff_integrable.mp ((realInnerSL E).memLp_of_bilin 1 hX hY)

private lemma neg_inner_le_of_three {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (gBar g₀ gₖ : E) :
    -⟪gBar, gₖ⟫_ℝ ≤
      -(1 / 2 : ℝ) * ‖g₀‖ ^ 2 + (1 / 2 : ℝ) * ‖gBar - g₀‖ ^ 2 + (1 / 2 : ℝ) * ‖gₖ - g₀‖ ^ 2 := by
  set a : E := gBar - g₀
  set b : E := gₖ - g₀
  have hgBar : gBar = a + g₀ := by simp [a]
  have hgₖ : gₖ = b + g₀ := by simp [b]
  have hsq : 0 ≤ ‖a + b + g₀‖ ^ 2 := sq_nonneg _
  have hnorm : ‖a + b + g₀‖ ^ 2 =
      ‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖g₀‖ ^ 2 + 2 * ⟪a, b⟫_ℝ + 2 * ⟪a, g₀⟫_ℝ + 2 * ⟪b, g₀⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq a,
      ← real_inner_self_eq_norm_sq b, ← real_inner_self_eq_norm_sq g₀]
    simp only [inner_add_left, inner_add_right, real_inner_comm b a, real_inner_comm g₀ a,
      real_inner_comm g₀ b]
    ring
  have hgin : ⟪gBar, gₖ⟫_ℝ = ⟪a, b⟫_ℝ + ⟪a, g₀⟫_ℝ + ⟪b, g₀⟫_ℝ + ‖g₀‖ ^ 2 := by
    rw [hgBar, hgₖ, ← real_inner_self_eq_norm_sq g₀]
    simp only [inner_add_left, inner_add_right, real_inner_comm g₀ b]
    ring
  linarith only [hsq, hnorm, hgin]

private lemma vLocalIter_sub_init {m : ℕ} {U : Type*} {V : Fin m → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℝ (V i)] {Ωs : Fin m → Type*} {Ω : Type*}
    (stocGradV : (i : Fin m) → U → V i → Ωs i → V i)
    (ηv : ℝ) (uInit : Fin m → Ω → U) (vInit : (i : Fin m) → Ω → V i)
    (ξV : ℕ → (i : Fin m) → Ω → Ωs i) (K : ℕ) (i : Fin m) (ω : Ω) :
    vLocalIter stocGradV ηv uInit vInit ξV K i ω - vInit i ω =
      ∑ k ∈ Finset.range K,
        (-ηv) • stocGradV i (uInit i ω)
          (vLocalIter stocGradV ηv uInit vInit ξV k i ω) (ξV k i ω) := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [vLocalIter_succ, Finset.sum_range_succ, ← ih]
    rw [neg_smul]
    abel

end VPhaseHelpers

section VPhaseDescent

variable {m : ℕ} {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [MeasurableSpace U] [BorelSpace U]
  {V : Fin m → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  [∀ i, CompleteSpace (V i)] [∀ i, MeasurableSpace (V i)] [∀ i, BorelSpace (V i)]
  {Ωs : Fin m → Type*} [∀ i, MeasurableSpace (Ωs i)] {Ω : Type*} [MeasurableSpace Ω]

private lemma v_phase_step_inner_le [NeZero m] {useSAM : Bool} {ρ ηu ηv : ℝ} {Ku Kv : ℕ}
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
    (hξ_indep : iIndepFun ξ P) (hηv : 0 ≤ ηv) (t k : ℕ) :
    (m : ℝ)⁻¹ * ∑ i : Fin m, (-ηv) * ∫ ω,
        ⟪gradV i (dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω)
            (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω),
          stocGradV i (dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω)
            (dfedVLocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i ω)
            (ξ (t, false, k, i) ω)⟫_ℝ ∂P ≤
      -(ηv / 2) * ((m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω,
          ‖gradV i (dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω)
            (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω)‖ ^ 2 ∂P) +
        (1 / 2 : ℝ) * ηv * Lvu ^ 2 * ((m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω,
          ‖dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω -
            dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω‖ ^ 2 ∂P) +
        (1 / 2 : ℝ) * ηv * Lv ^ 2 * ((m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω,
          ‖dfedVLocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i ω -
            dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω‖ ^ 2 ∂P) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hub_sm := dfedUBar_stronglyMeasurable (useSAM := useSAM) (ρ := ρ) (ηu := ηu) (ηv := ηv)
    (Ku := Ku) (Kv := Kv) (W := W) hGU_sm hGV_sm u0 v0 ξ t
  have hub_L2 := dfedUBar_memLp (useSAM := useSAM) (ρ := ρ) (ηu := ηu) (ηv := ηv)
    (Ku := Ku) (Kv := Kv) (W := W) hSmooth hVar hPer hGU_sm hGV_sm u0 v0 hξ_meas hξ_map hξ_indep t
  have hclient : ∀ i : Fin m, (-ηv) * ∫ ω,
      ⟪gradV i (dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω)
          (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω),
        stocGradV i (dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω)
          (dfedVLocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i ω)
          (ξ (t, false, k, i) ω)⟫_ℝ ∂P ≤
      -(ηv / 2) * ∫ ω, ‖gradV i (dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω)
          (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω)‖ ^ 2 ∂P +
        (1 / 2 : ℝ) * ηv * Lvu ^ 2 * ∫ ω,
          ‖dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω -
            dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω‖ ^ 2 ∂P +
        (1 / 2 : ℝ) * ηv * Lv ^ 2 * ∫ ω,
          ‖dfedVLocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i ω -
            dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω‖ ^ 2 ∂P := fun i ↦ by
    have hu_sm := (dfedRound_stronglyMeasurable (useSAM := useSAM) (ρ := ρ) (ηu := ηu)
      (ηv := ηv) (Ku := Ku) (Kv := Kv) (W := W) hGU_sm hGV_sm u0 v0 ξ t).1 i
    have hv0_sm := (dfedRound_stronglyMeasurable (useSAM := useSAM) (ρ := ρ) (ηu := ηu)
      (ηv := ηv) (Ku := Ku) (Kv := Kv) (W := W) hGU_sm hGV_sm u0 v0 ξ t).2 i
    have hvk_sm := dfedVLocal_stronglyMeasurable (useSAM := useSAM) (ρ := ρ) (ηu := ηu)
      (ηv := ηv) (Ku := Ku) (Kv := Kv) (W := W) hGU_sm hGV_sm u0 v0 ξ t k i
    have hu_L2 := dfedU_memLp (useSAM := useSAM) (ρ := ρ) (ηu := ηu) (ηv := ηv)
      (Ku := Ku) (Kv := Kv) (W := W) hSmooth hVar hPer hGU_sm hGV_sm u0 v0 hξ_meas hξ_map
      hξ_indep t i
    have hv0_L2 := dfedV_memLp (useSAM := useSAM) (ρ := ρ) (ηu := ηu) (ηv := ηv)
      (Ku := Ku) (Kv := Kv) (W := W) hSmooth hVar hPer hGU_sm hGV_sm u0 v0 hξ_meas hξ_map
      hξ_indep t i
    have hvk_L2 := dfedVLocal_memLp (useSAM := useSAM) (ρ := ρ) (ηu := ηu) (ηv := ηv)
      (Ku := Ku) (Kv := Kv) (W := W) hSmooth hVar hPer hGU_sm hGV_sm u0 v0 hξ_meas hξ_map
      hξ_indep t k i
    have hgBar_L2 := hSmooth.memLp_gradV i hub_L2 hv0_L2
    have hg0_L2 := hSmooth.memLp_gradV i hu_L2 hv0_L2
    have hgk_L2 := hSmooth.memLp_gradV i hu_L2 hvk_L2
    have hgV_L2 := dfedVLocal_stocGradV_memLp (useSAM := useSAM) (ρ := ρ) (ηu := ηu) (ηv := ηv)
      (Ku := Ku) (Kv := Kv) (W := W) hSmooth hVar hPer hGU_sm hGV_sm u0 v0 hξ_meas hξ_map
      hξ_indep t k i
    have hY_blk : StronglyMeasurable[blockSigma ξ (beforeVStep m t k)] (fun ω ↦
        gradV i (dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω)
          (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω)) :=
      ((hSmooth.continuous_gradV i).comp_stronglyMeasurable (hub_sm.prodMk hv0_sm)).mono
        (blockSigma_mono (beforeRound_subset_beforeVStep m t k))
    have hA_blk : Measurable[blockSigma ξ (beforeVStep m t k)] (fun ω ↦
        (dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω,
         dfedVLocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i ω)) :=
      (hu_sm.mono (blockSigma_mono (beforeRound_subset_beforeVStep m t k))).measurable.prodMk
        hvk_sm.measurable
    have hInd := indepFun_of_blockSigma hξ_meas hξ_indep (disjoint_beforeVStep_singleton m t k i)
      (hY_blk.measurable.prodMk hA_blk) (measurable_blockSigma_of_mem (Set.mem_singleton _))
    have hA_meas := measurable_of_blockSigma hξ_meas hA_blk
    have hu_sm' := stronglyMeasurable_of_blockSigma hξ_meas hu_sm
    have hvk_sm' := stronglyMeasurable_of_blockSigma hξ_meas hvk_sm
    have hmean_aem := continuous_aestronglyMeasurable_map_prod (P := P) hu_sm' hvk_sm'
      (hSmooth.continuous_gradV i)
    have hfub := integral_inner_eq_inner_mean_of_indepFun (hGV_sm i)
      (fun p ↦ hVar.memLp_v i p.1 p.2) (fun p ↦ hVar.unbiased_v i p.1 p.2)
      hA_meas hmean_aem (hξ_meas _) (hξ_map _) hInd hgBar_L2 hgV_L2 hgk_L2
    rw [hfub]
    have hneg_eq : (-ηv) * ∫ ω, ⟪gradV i
        (dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω)
        (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω),
        gradV i (dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω)
          (dfedVLocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i ω)⟫_ℝ ∂P =
        ηv * ∫ ω, -⟪gradV i
          (dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω)
          (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω),
          gradV i (dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω)
            (dfedVLocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i ω)⟫_ℝ ∂P := by
      rw [integral_neg]
      ring
    rw [hneg_eq]
    have hpw : ∀ ω : Ω, -⟪gradV i
          (dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω)
          (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω),
          gradV i (dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω)
            (dfedVLocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i ω)⟫_ℝ ≤
        -(1 / 2 : ℝ) * ‖gradV i (dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω)
            (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω)‖ ^ 2 +
          (1 / 2 : ℝ) * (Lvu ^ 2 *
            ‖dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω -
              dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω‖ ^ 2) +
          (1 / 2 : ℝ) * (Lv ^ 2 *
            ‖dfedVLocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i ω -
              dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω‖ ^ 2) := fun ω ↦ by
      have h3 := neg_inner_le_of_three
        (gradV i (dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω)
          (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω))
        (gradV i (dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω)
          (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω))
        (gradV i (dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω)
          (dfedVLocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i ω))
      have hlu := pow_le_pow_left₀ (norm_nonneg _)
        (hSmooth.lipschitzVU i
          (dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω)
          (dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω)
          (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω)) 2
      rw [mul_pow, norm_sub_rev (dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω)
        (dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω)] at hlu
      have hlv := pow_le_pow_left₀ (norm_nonneg _)
        ((hSmooth.smoothV i
          (dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω)).lipschitz
          (dfedVLocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i ω)
          (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω)) 2
      rw [mul_pow] at hlv
      linarith only [h3, hlu, hlv]
    have hint_l : Integrable (fun ω ↦ -⟪gradV i
        (dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω)
        (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω),
        gradV i (dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω)
          (dfedVLocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i ω)⟫_ℝ) P :=
      (integrable_real_inner hgBar_L2 hgk_L2).neg
    have hint1 : Integrable (fun ω ↦ -(1 / 2 : ℝ) * ‖gradV i
        (dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω)
        (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω)‖ ^ 2) P :=
      (hg0_L2.integrable_norm_pow (by norm_num)).const_mul _
    have hint2 : Integrable (fun ω ↦ (1 / 2 : ℝ) * (Lvu ^ 2 *
        ‖dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω -
          dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω‖ ^ 2)) P :=
      (((hu_L2.sub hub_L2).integrable_norm_pow (by norm_num)).const_mul _).const_mul _
    have hint3 : Integrable (fun ω ↦ (1 / 2 : ℝ) * (Lv ^ 2 *
        ‖dfedVLocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i ω -
          dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω‖ ^ 2)) P :=
      (((hvk_L2.sub hv0_L2).integrable_norm_pow (by norm_num)).const_mul _).const_mul _
    have hm := integral_mono hint_l ((hint1.add hint2).add hint3) hpw
    have hadd1 := integral_add (hint1.add hint2) hint3
    have hadd2 := integral_add hint1 hint2
    simp only [Pi.add_apply] at hm hadd1 hadd2
    rw [hadd1, hadd2, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const_mul] at hm
    have hmul := mul_le_mul_of_nonneg_left hm hηv
    linarith only [hmul]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hclient i
  simp only [Finset.sum_add_distrib] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hm_pos.le)
  have hring : (m : ℝ)⁻¹ * (∑ i : Fin m, -(ηv / 2) * ∫ ω, ‖gradV i
          (dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω)
          (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω)‖ ^ 2 ∂P +
        ∑ i : Fin m, (1 / 2 : ℝ) * ηv * Lvu ^ 2 * ∫ ω,
          ‖dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω -
            dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω‖ ^ 2 ∂P +
        ∑ i : Fin m, (1 / 2 : ℝ) * ηv * Lv ^ 2 * ∫ ω,
          ‖dfedVLocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i ω -
            dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω‖ ^ 2 ∂P) =
      -(ηv / 2) * ((m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω, ‖gradV i
          (dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω)
          (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω)‖ ^ 2 ∂P) +
        (1 / 2 : ℝ) * ηv * Lvu ^ 2 * ((m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω,
          ‖dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω -
            dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω‖ ^ 2 ∂P) +
        (1 / 2 : ℝ) * ηv * Lv ^ 2 * ((m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω,
          ‖dfedVLocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i ω -
            dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω‖ ^ 2 ∂P) := by
    simp only [← Finset.mul_sum]
    ring
  exact hmul.trans_eq hring

/-- **One-step `v`-phase descent bound** across round `t` for both `DFedAlt` and `DFedSalt` under
`40 K_v L_v η_v ≤ 1`, avoiding any spurious `L_v + 1` artifact. -/
theorem v_phase_descent_le [NeZero m] {useSAM : Bool} {ρ ηu ηv : ℝ} {Ku Kv : ℕ}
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
    (hKv : 1 ≤ Kv) (hηv : 0 ≤ ηv) (hstep : 40 * (Kv : ℝ) * Lv * ηv ≤ 1) (t : ℕ) :
    let Δv := (m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω, ‖gradV i
      (dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω)
      (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω)‖ ^ 2 ∂P
    let D := (m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω,
      ‖dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω -
        dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω‖ ^ 2 ∂P
    ∫ ω, (avgObj F (dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω)
          (fun i ↦ dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i ω) -
        avgObj F (dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω)
          (fun i ↦ dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω)) ∂P ≤
      -(ηv * (Kv : ℝ) / 4) * Δv + 5 * Lv * ηv ^ 2 * (Kv : ℝ) ^ 2 * σv ^ 2 +
        (1 / 2 : ℝ) * ηv * (Kv : ℝ) * Lvu ^ 2 * D := by
  intro Δv D
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hLv : 0 ≤ Lv := hSmooth.nonneg_Lv
  have h2 : 2 * (Kv : ℝ) * Lv * ηv ≤ 1 := by
    have hnn : 0 ≤ (Kv : ℝ) * Lv * ηv :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hLv) hηv
    linarith only [hstep, hnn]
  have hub_L2 := dfedUBar_memLp (useSAM := useSAM) (ρ := ρ) (ηu := ηu) (ηv := ηv)
    (Ku := Ku) (Kv := Kv) (W := W) hSmooth hVar hPer hGU_sm hGV_sm u0 v0 hξ_meas hξ_map hξ_indep t
  have hv0_L2 := fun i ↦ dfedV_memLp (useSAM := useSAM) (ρ := ρ) (ηu := ηu) (ηv := ηv)
    (Ku := Ku) (Kv := Kv) (W := W) hSmooth hVar hPer hGU_sm hGV_sm u0 v0 hξ_meas hξ_map hξ_indep t i
  have hv1_L2 := fun i ↦ dfedV_memLp (useSAM := useSAM) (ρ := ρ) (ηu := ηu) (ηv := ηv)
    (Ku := Ku) (Kv := Kv) (W := W) hSmooth hVar hPer hGU_sm hGV_sm u0 v0 hξ_meas hξ_map
    hξ_indep (t + 1) i
  have hint_lhs : Integrable (fun ω ↦
      avgObj F (dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω)
        (fun i ↦ dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i ω) -
      avgObj F (dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω)
        (fun i ↦ dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω)) P :=
    (hSmooth.integrable_avgObj hub_L2 hv1_L2).sub (hSmooth.integrable_avgObj hub_L2 hv0_L2)
  have hint_in : ∀ i : Fin m, Integrable (fun ω ↦
      ⟪gradV i (dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω)
          (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω),
        dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i ω -
          dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω⟫_ℝ) P := fun i ↦
    integrable_real_inner (hSmooth.memLp_gradV i hub_L2 (hv0_L2 i)) ((hv1_L2 i).sub (hv0_L2 i))
  have hint_sq : ∀ i : Fin m, Integrable (fun ω ↦
      (Lv / 2) * ‖dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i ω -
        dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω‖ ^ 2) P := fun i ↦
    (((hv1_L2 i).sub (hv0_L2 i)).integrable_norm_pow (by norm_num)).const_mul _
  have hint_rhs : Integrable (fun ω ↦ (m : ℝ)⁻¹ * ∑ i : Fin m,
      (⟪gradV i (dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω)
          (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω),
        dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i ω -
          dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω⟫_ℝ +
      (Lv / 2) * ‖dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i ω -
        dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω‖ ^ 2)) P :=
    (integrable_finsetSum Finset.univ fun i _ ↦ (hint_in i).add (hint_sq i)).const_mul _
  have hpw : ∀ ω : Ω,
      avgObj F (dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω)
        (fun i ↦ dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i ω) -
      avgObj F (dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω)
        (fun i ↦ dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω) ≤
      (m : ℝ)⁻¹ * ∑ i : Fin m,
        (⟪gradV i (dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω)
            (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω),
          dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i ω -
            dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω⟫_ℝ +
        (Lv / 2) * ‖dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i ω -
          dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω‖ ^ 2) := fun ω ↦ by
    simp only [avgObj_apply, ← mul_sub, ← Finset.sum_sub_distrib]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (inv_nonneg.mpr hm_pos.le)
    have hquad := (hSmooth.smoothV i
        (dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ
          t ω)).apply_le_add_inner_add_div_norm_sq
      (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω)
      (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i ω)
    linarith only [hquad]
  have hm := integral_mono hint_lhs hint_rhs hpw
  have hsum_int := integral_finsetSum Finset.univ fun i _ ↦ (hint_in i).add (hint_sq i)
  dsimp only [Pi.add_apply] at hsum_int
  rw [integral_const_mul, hsum_int] at hm
  have hsplit_i : ∀ i : Fin m, ∫ ω,
      (⟪gradV i (dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω)
          (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω),
        dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i ω -
          dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω⟫_ℝ +
      (Lv / 2) * ‖dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i ω -
        dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω‖ ^ 2) ∂P =
      (∑ k ∈ Finset.range Kv, (-ηv) * ∫ ω, ⟪gradV i
          (dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω)
          (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω),
          stocGradV i (dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω)
            (dfedVLocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i ω)
            (ξ (t, false, k, i) ω)⟫_ℝ ∂P) +
      (Lv / 2) * ∫ ω, ‖dfedVLocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t Kv i ω -
        dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω‖ ^ 2 ∂P := fun i ↦ by
    rw [integral_add (hint_in i) (hint_sq i), integral_const_mul]
    congr 1
    · have hexp : (fun ω ↦ ⟪gradV i
          (dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω)
          (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω),
          dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i ω -
            dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω⟫_ℝ) =
          fun ω ↦ ∑ k ∈ Finset.range Kv, (-ηv) * ⟪gradV i
            (dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω)
            (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω),
            stocGradV i (dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω)
              (dfedVLocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i ω)
              (ξ (t, false, k, i) ω)⟫_ℝ := by
        ext ω
        rw [dfedV_succ, dfedVLocal_def, vLocalIter_sub_init, inner_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [real_inner_smul_right, ← dfedVLocal_def]
      have hint_k : ∀ k ∈ Finset.range Kv, Integrable (fun ω ↦ (-ηv) * ⟪gradV i
          (dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω)
          (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω),
          stocGradV i (dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω)
            (dfedVLocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i ω)
            (ξ (t, false, k, i) ω)⟫_ℝ) P := fun k _ ↦
        (integrable_real_inner (hSmooth.memLp_gradV i hub_L2 (hv0_L2 i))
          (dfedVLocal_stocGradV_memLp (useSAM := useSAM) (ρ := ρ) (ηu := ηu) (ηv := ηv)
            (Ku := Ku) (Kv := Kv) (W := W) hSmooth hVar hPer hGU_sm hGV_sm u0 v0 hξ_meas hξ_map
            hξ_indep t k i)).const_mul _
      rw [hexp, integral_finsetSum (Finset.range Kv) hint_k]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      exact integral_const_mul _ _
    · rw [dfedV_succ]
  have hm_eq : (m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω,
      (⟪gradV i (dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω)
          (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω),
        dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i ω -
          dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω⟫_ℝ +
      (Lv / 2) * ‖dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i ω -
        dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω‖ ^ 2) ∂P =
      (∑ k ∈ Finset.range Kv, (m : ℝ)⁻¹ * ∑ i : Fin m, (-ηv) * ∫ ω, ⟪gradV i
          (dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω)
          (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω),
          stocGradV i (dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω)
            (dfedVLocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i ω)
            (ξ (t, false, k, i) ω)⟫_ℝ ∂P) +
      (Lv / 2) * ((m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω,
        ‖dfedVLocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t Kv i ω -
          dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω‖ ^ 2 ∂P) := by
    simp_rw [hsplit_i, Finset.sum_add_distrib, Finset.sum_comm (s := Finset.univ),
      ← Finset.mul_sum, mul_add]
    ring
  have ht1_sum : ∑ k ∈ Finset.range Kv, (m : ℝ)⁻¹ * ∑ i : Fin m, (-ηv) * ∫ ω, ⟪gradV i
        (dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω)
        (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω),
        stocGradV i (dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω)
          (dfedVLocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i ω)
          (ξ (t, false, k, i) ω)⟫_ℝ ∂P ≤
      ∑ k ∈ Finset.range Kv, (-(ηv / 2) * Δv + (1 / 2 : ℝ) * ηv * Lvu ^ 2 * D +
        (1 / 2 : ℝ) * ηv * Lv ^ 2 * (16 * ηv ^ 2 * (Kv : ℝ) ^ 2 * Δv +
          8 * ηv ^ 2 * (Kv : ℝ) ^ 2 * σv ^ 2)) := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk_le : k ≤ Kv := (Finset.mem_range.mp hk).le
    have h1 := v_phase_step_inner_le (ρ := ρ) (ηu := ηu) (Ku := Ku) (Kv := Kv) (W := W)
      hSmooth hVar hPer hGU_sm hGV_sm u0 v0 hξ_meas hξ_map hξ_indep hηv t k
    have h2v := avg_dfedVLocal_sub_dfedV_sq_le (useSAM := useSAM) (ρ := ρ) (ηu := ηu) (ηv := ηv)
      (Ku := Ku) (Kv := Kv) (W := W) hSmooth hVar hPer hGU_sm hGV_sm u0 v0 hξ_meas hξ_map
      hξ_indep hKv hηv h2 t hk_le
    have h2v_mul := mul_le_mul_of_nonneg_left h2v (by positivity : 0 ≤ (1 / 2 : ℝ) * ηv * Lv ^ 2)
    dsimp only [Δv, D] at h1 h2v_mul ⊢
    linarith only [h1, h2v_mul]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at ht1_sum
  have ht2_bd : (Lv / 2) * ((m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω,
      ‖dfedVLocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t Kv i ω -
        dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω‖ ^ 2 ∂P) ≤
      (Lv / 2) * (16 * ηv ^ 2 * (Kv : ℝ) ^ 2 * Δv + 8 * ηv ^ 2 * (Kv : ℝ) ^ 2 * σv ^ 2) := by
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hSmooth.nonneg_Lv zero_le_two)
    exact avg_dfedVLocal_sub_dfedV_sq_le hSmooth hVar hPer hGU_sm hGV_sm u0 v0
      hξ_meas hξ_map hξ_indep hKv hηv h2 t le_rfl
  have hΔv_nn : 0 ≤ Δv := mul_nonneg (inv_nonneg.mpr hm_pos.le)
    (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
  have hstep_nn : 0 ≤ (Kv : ℝ) * Lv * ηv :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hSmooth.nonneg_Lv) hηv
  have h40_1 : (Kv : ℝ) * Lv * ηv ≤ 1 / 40 := by linarith only [hstep]
  have h40_sq : ((Kv : ℝ) * Lv * ηv) ^ 2 ≤ 1 / 1600 := by
    have h1 : ((Kv : ℝ) * Lv * ηv) ^ 2 ≤ (1 / 40 : ℝ) ^ 2 :=
      pow_le_pow_left₀ hstep_nn h40_1 2
    linarith only [h1]
  have hΔ_coeff1 : 8 * (Kv : ℝ) ^ 3 * Lv ^ 2 * ηv ^ 3 ≤ (1 / 200 : ℝ) * (ηv * (Kv : ℝ)) := by
    have heq : 8 * (Kv : ℝ) ^ 3 * Lv ^ 2 * ηv ^ 3 =
        (8 * (ηv * (Kv : ℝ))) * ((Kv : ℝ) * Lv * ηv) ^ 2 := by ring
    have hmul := mul_le_mul_of_nonneg_left h40_sq (by positivity : 0 ≤ 8 * (ηv * (Kv : ℝ)))
    linarith only [heq, hmul]
  have hΔ_coeff2 : 8 * Lv * ηv ^ 2 * (Kv : ℝ) ^ 2 ≤ (1 / 5 : ℝ) * (ηv * (Kv : ℝ)) := by
    have heq : 8 * Lv * ηv ^ 2 * (Kv : ℝ) ^ 2 =
        (8 * (ηv * (Kv : ℝ))) * ((Kv : ℝ) * Lv * ηv) := by ring
    have hmul := mul_le_mul_of_nonneg_left h40_1 (by positivity : 0 ≤ 8 * (ηv * (Kv : ℝ)))
    linarith only [heq, hmul]
  have hσ_coeff : 4 * (Kv : ℝ) ^ 3 * Lv ^ 2 * ηv ^ 3 ≤
      (1 / 10 : ℝ) * (Lv * ηv ^ 2 * (Kv : ℝ) ^ 2) := by
    have heq : 4 * (Kv : ℝ) ^ 3 * Lv ^ 2 * ηv ^ 3 =
        (4 * (Lv * ηv ^ 2 * (Kv : ℝ) ^ 2)) * ((Kv : ℝ) * Lv * ηv) := by ring
    have hmul := mul_le_mul_of_nonneg_left h40_1
      (by positivity : 0 ≤ 4 * (Lv * ηv ^ 2 * (Kv : ℝ) ^ 2))
    linarith only [heq, hmul]
  have hΔ_mul := mul_le_mul_of_nonneg_right (add_le_add hΔ_coeff1 hΔ_coeff2) hΔv_nn
  have hσ_mul := mul_le_mul_of_nonneg_right hσ_coeff (sq_nonneg σv)
  have hσ_extra : (41 / 10 : ℝ) * (Lv * ηv ^ 2 * (Kv : ℝ) ^ 2 * σv ^ 2) ≤
      5 * Lv * ηv ^ 2 * (Kv : ℝ) ^ 2 * σv ^ 2 := by
    have hnn : 0 ≤ Lv * ηv ^ 2 * (Kv : ℝ) ^ 2 * σv ^ 2 := by positivity
    linarith only [hnn]
  have hΔ_extra : (-(1 / 2 : ℝ) + 1 / 200 + 1 / 5) * (ηv * (Kv : ℝ) * Δv) ≤
      -(ηv * (Kv : ℝ) / 4) * Δv := by
    have hnn : 0 ≤ ηv * (Kv : ℝ) * Δv := mul_nonneg (by positivity) hΔv_nn
    linarith only [hnn]
  have hexpand : (Kv : ℝ) * (-(ηv / 2) * Δv + (1 / 2 : ℝ) * ηv * Lvu ^ 2 * D +
        (1 / 2 : ℝ) * ηv * Lv ^ 2 *
          (16 * ηv ^ 2 * (Kv : ℝ) ^ 2 * Δv + 8 * ηv ^ 2 * (Kv : ℝ) ^ 2 * σv ^ 2)) +
      (Lv / 2) * (16 * ηv ^ 2 * (Kv : ℝ) ^ 2 * Δv + 8 * ηv ^ 2 * (Kv : ℝ) ^ 2 * σv ^ 2) =
      -(1 / 2 : ℝ) * (ηv * (Kv : ℝ) * Δv) +
        (8 * (Kv : ℝ) ^ 3 * Lv ^ 2 * ηv ^ 3 + 8 * Lv * ηv ^ 2 * (Kv : ℝ) ^ 2) * Δv +
        4 * (Kv : ℝ) ^ 3 * Lv ^ 2 * ηv ^ 3 * σv ^ 2 +
        4 * Lv * ηv ^ 2 * (Kv : ℝ) ^ 2 * σv ^ 2 +
        (1 / 2 : ℝ) * ηv * (Kv : ℝ) * Lvu ^ 2 * D := by
    ring
  linarith only [hm, hm_eq, ht1_sum, ht2_bd, hexpand, hΔ_mul, hσ_mul, hσ_extra, hΔ_extra]

end VPhaseDescent

end Papers.arxiv_2305_15157
