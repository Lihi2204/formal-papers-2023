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

public import Papers.arxiv_2305_15157.UPhaseStep

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-Step Shared-Model (`u`-Phase) Descent Inequality

Proves the per-round `u`-phase descent bound `u_phase_descent_le` for both `DFedAlt`
(`useSAM = false`) and `DFedSalt` (`useSAM = true`) under `12 K_u L_u η_u ≤ 1`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Finset TauCeti.Probability
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2305_15157

section UPhaseHelpers

private lemma sum_real_sq_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ x ∈ s, f x) ^ 2 ≤ (s.card : ℝ) * ∑ x ∈ s, f x ^ 2 := by
  have hnonneg : 0 ≤ ∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexpand : ∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 =
      2 * ((s.card : ℝ) * ∑ x ∈ s, f x ^ 2 - (∑ x ∈ s, f x) ^ 2) := by
    have hinner : ∀ x : ι, ∑ y ∈ s, (f x - f y) ^ 2 =
        (s.card : ℝ) * f x ^ 2 - (2 * ∑ y ∈ s, f y) * f x + ∑ y ∈ s, f y ^ 2 := fun x ↦ by
      simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        nsmul_eq_mul]
      rw [← Finset.mul_sum]
      ring
    simp_rw [hinner, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    ring
  linarith only [hnonneg, hexpand]

private lemma norm_sum_sq_le_card_mul_sum_norm_sq {ι E : Type*} [NormedAddCommGroup E]
    (s : Finset ι) (f : ι → E) :
    ‖∑ x ∈ s, f x‖ ^ 2 ≤ (s.card : ℝ) * ∑ x ∈ s, ‖f x‖ ^ 2 := by
  have h1 : ‖∑ x ∈ s, f x‖ ^ 2 ≤ (∑ x ∈ s, ‖f x‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s f) 2
  exact h1.trans (sum_real_sq_le_card_mul_sum_sq s (fun x ↦ ‖f x‖))

private lemma norm_add_four_sq_le {E : Type*} [NormedAddCommGroup E] (a b c d : E) :
    ‖a + b + c + d‖ ^ 2 ≤ 4 * ‖a‖ ^ 2 + 4 * ‖b‖ ^ 2 + 4 * ‖c‖ ^ 2 + 4 * ‖d‖ ^ 2 := by
  have heq : a + b + c + d = (a + b) + (c + d) := by abel
  rw [heq]
  have h0 := norm_add_sq_le_two (a + b) (c + d)
  have h1 := norm_add_sq_le_two a b
  have h2 := norm_add_sq_le_two c d
  linarith only [h0, h1, h2]

private lemma uLocalIter_sub_init {m : ℕ} {U : Type*} [NormedAddCommGroup U] [Module ℝ U]
    {V : Fin m → Type*} {Ωs : Fin m → Type*} {Ω : Type*}
    (useSAM : Bool) (ρ ηu : ℝ) (stocGradU : (i : Fin m) → U → V i → Ωs i → U)
    (uInit : Fin m → Ω → U) (vFixed : (i : Fin m) → Ω → V i)
    (ξU : ℕ → (i : Fin m) → Ω → Ωs i) (K : ℕ) (i : Fin m) (ω : Ω) :
    uLocalIter useSAM ρ ηu stocGradU uInit vFixed ξU K i ω - uInit i ω =
      ∑ k ∈ Finset.range K,
        (-ηu) • uEffGrad useSAM ρ (stocGradU i)
          (uLocalIter useSAM ρ ηu stocGradU uInit vFixed ξU k i ω) (vFixed i ω) (ξU k i ω) := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [uLocalIter_succ, Finset.sum_range_succ, ← ih]
    cases useSAM
    · simp only [uLocalStep_false, uEffGrad_false, neg_smul]
      abel
    · simp only [uLocalStep_true, uEffGrad_true, neg_smul]
      abel

end UPhaseHelpers

section UPhaseDescent

variable {m : ℕ} {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [MeasurableSpace U] [BorelSpace U]
  {V : Fin m → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  [∀ i, CompleteSpace (V i)] [∀ i, MeasurableSpace (V i)] [∀ i, BorelSpace (V i)]
  {Ωs : Fin m → Type*} [∀ i, MeasurableSpace (Ωs i)] {Ω : Type*} [MeasurableSpace Ω]

/-- **One-step `u`-phase descent bound** across round `t` for both `DFedAlt` and `DFedSalt` under
`12 K_u L_u η_u ≤ 1`. -/
theorem u_phase_descent_le [NeZero m] {useSAM : Bool} {ρ ηu ηv : ℝ} {Ku Kv : ℕ}
    {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ} {Lu Lv Luv Lvu σu σv δ : ℝ}
    {F : (i : Fin m) → U → V i → ℝ}
    {gradU : (i : Fin m) → U → V i → U} {gradV : (i : Fin m) → U → V i → V i}
    {stocGradU : (i : Fin m) → U → V i → Ωs i → U}
    {stocGradV : (i : Fin m) → U → V i → Ωs i → V i}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : (i : Fin m) → Measure (Ωs i)} [∀ i, IsProbabilityMeasure (μ i)]
    (hW : IsPaperGossipMatrix G W)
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
    (hξ_indep : iIndepFun ξ P)
    (hKu : 1 ≤ Ku) (hρ : useSAM = true → 0 ≤ ρ) (hηu : 0 ≤ ηu)
    (hstep : 12 * (Ku : ℝ) * Lu * ηu ≤ 1) (t : ℕ) :
    let samR := if useSAM then Lu ^ 2 * ρ ^ 2 else 0
    let C_bias := samR + σu ^ 2 + δ ^ 2
    let ΔuBar := ∫ ω, ‖avgGradU gradU
      (dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω)
      (fun j ↦ dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) j ω)‖ ^ 2 ∂P
    let G0 := (m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω, ‖avgGradU gradU
      (dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω)
      (fun j ↦ dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) j ω)‖ ^ 2 ∂P
    let D := (m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω,
      ‖dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω -
        dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω‖ ^ 2 ∂P
    ∫ ω, (avgObj F (dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) ω)
          (fun j ↦ dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) j ω) -
        avgObj F (dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω)
          (fun j ↦ dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) j ω)) ∂P ≤
      -(3 / 8 : ℝ) * ηu * (Ku : ℝ) * ΔuBar + 2 * ηu * (Ku : ℝ) * Lu ^ 2 * D +
        33 * ηu ^ 3 * (Ku : ℝ) ^ 3 * Lu ^ 2 * (C_bias + G0) +
        2 * Lu * ηu ^ 2 * (Ku : ℝ) * σu ^ 2 + 3 * ηu * (Ku : ℝ) * samR := by
  intro samR C_bias ΔuBar G0 D
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hm_ge : (1 : ℝ) ≤ m := by exact_mod_cast NeZero.pos m
  have hLu : 0 ≤ Lu := hSmooth.nonneg_Lu
  have h6 : 6 * (Ku : ℝ) * Lu * ηu ≤ 1 := by
    have hnn : 0 ≤ (Ku : ℝ) * Lu * ηu :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hLu) hηu
    linarith only [hstep, hnn]
  have hub_L2 := dfedUBar_memLp (useSAM := useSAM) (ρ := ρ) (ηu := ηu) (ηv := ηv)
    (Ku := Ku) (Kv := Kv) (W := W) hSmooth hVar hPer hGU_sm hGV_sm u0 v0 hξ_meas hξ_map hξ_indep t
  have hub1_L2 := dfedUBar_memLp (useSAM := useSAM) (ρ := ρ) (ηu := ηu) (ηv := ηv)
    (Ku := Ku) (Kv := Kv) (W := W) hSmooth hVar hPer hGU_sm hGV_sm u0 v0 hξ_meas hξ_map
    hξ_indep (t + 1)
  have hv1_L2 := fun j ↦ dfedV_memLp (useSAM := useSAM) (ρ := ρ) (ηu := ηu) (ηv := ηv)
    (Ku := Ku) (Kv := Kv) (W := W) hSmooth hVar hPer hGU_sm hGV_sm u0 v0 hξ_meas hξ_map
    hξ_indep (t + 1) j
  have huk_L2 : ∀ k (i : Fin m), MemLp (fun ω ↦
      dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i ω) 2 P := fun k i ↦
    dfedULocal_memLp (useSAM := useSAM) (ρ := ρ) (ηu := ηu) (ηv := ηv) (Ku := Ku) (Kv := Kv)
      (W := W) hSmooth hVar hPer hGU_sm hGV_sm u0 v0 hξ_meas hξ_map hξ_indep t k i
  have hclean_L2 : ∀ k (i : Fin m), MemLp (fun ω ↦ stocGradU i
      (dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i ω)
      (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i ω)
      (ξ (t, true, k, i) ω)) 2 P := fun k i ↦
    dfedULocal_stocGradU_memLp (useSAM := useSAM) (ρ := ρ) (ηu := ηu) (ηv := ηv) (Ku := Ku)
      (Kv := Kv) (W := W) hSmooth hVar hPer hGU_sm hGV_sm u0 v0 hξ_meas hξ_map hξ_indep t k i
  let gBar : Ω → U := fun ω ↦ avgGradU gradU
    (dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω)
    (fun j ↦ dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) j ω)
  have hgBar_L2 : MemLp gBar 2 P := hSmooth.memLp_avgGradU hub_L2 hv1_L2
  have hint_lhs : Integrable (fun ω ↦
      avgObj F (dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) ω)
        (fun j ↦ dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) j ω) -
      avgObj F (dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω)
        (fun j ↦ dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) j ω)) P :=
    (hSmooth.integrable_avgObj hub1_L2 hv1_L2).sub (hSmooth.integrable_avgObj hub_L2 hv1_L2)
  have hint_in : Integrable (fun ω ↦ ⟪gBar ω,
      dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) ω -
        dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω⟫_ℝ) P :=
    integrable_real_inner hgBar_L2 (hub1_L2.sub hub_L2)
  have hint_sq : Integrable (fun ω ↦ (Lu / 2) *
      ‖dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) ω -
        dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω‖ ^ 2) P :=
    ((hub1_L2.sub hub_L2).integrable_norm_pow (by norm_num)).const_mul _
  have hpw_quad : ∀ ω : Ω,
      avgObj F (dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) ω)
        (fun j ↦ dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) j ω) -
      avgObj F (dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω)
        (fun j ↦ dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) j ω) ≤
      ⟪gBar ω,
        dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) ω -
          dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω⟫_ℝ +
      (Lu / 2) * ‖dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) ω -
        dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω‖ ^ 2 := fun ω ↦ by
    have hq := (hSmooth.hasLipschitzGrad_avgObj
        (fun j ↦ dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ
          (t + 1) j ω)).apply_le_add_inner_add_div_norm_sq
      (dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω)
      (dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) ω)
    linarith only [hq]
  have hm := integral_mono hint_lhs (hint_in.add hint_sq) hpw_quad
  have hadd_int := integral_add hint_in hint_sq
  simp only [Pi.add_apply] at hm hadd_int
  rw [hadd_int, integral_const_mul] at hm
  have hub_diff : ∀ ω : Ω,
      dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) ω -
        dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω =
      (m : ℝ)⁻¹ • ∑ i : Fin m, ∑ k ∈ Finset.range Ku, (-ηu) • uEffGrad useSAM ρ (stocGradU i)
        (dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i ω)
        (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i ω)
        (ξ (t, true, k, i) ω) := fun ω ↦ by
    rw [dfedUBar_succ hW, dfedUBar_def, ← smul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [dfedULocal_def, uLocalIter_sub_init]
    simp_rw [← dfedULocal_def]
  have heff_mem : ∀ k (i : Fin m), MemLp (fun ω ↦ uEffGrad useSAM ρ (stocGradU i)
      (dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i ω)
      (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i ω)
      (ξ (t, true, k, i) ω)) 2 P := fun k i ↦ by
    cases useSAM
    · simpa only [uEffGrad_false] using dfedULocal_stocGradU_memLp (useSAM := false) (ρ := ρ)
        (ηu := ηu) (ηv := ηv) (Ku := Ku) (Kv := Kv) (W := W) hSmooth hVar hPer hGU_sm hGV_sm
        u0 v0 hξ_meas hξ_map hξ_indep t k i
    · simpa only [uEffGrad_true] using dfedULocal_samGradU_memLp (ρ := ρ) (ηu := ηu) (ηv := ηv)
        (Ku := Ku) (Kv := Kv) (W := W) hSmooth hVar (hPer rfl) hGU_sm hGV_sm u0 v0 hξ_meas
        hξ_map hξ_indep t k i
  have hT1_eq : ∫ ω, ⟪gBar ω,
      dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) ω -
        dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω⟫_ℝ ∂P =
      ∑ k ∈ Finset.range Ku, (m : ℝ)⁻¹ * ∑ i : Fin m, (-ηu) * ∫ ω, ⟪gBar ω,
        uEffGrad useSAM ρ (stocGradU i)
          (dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i ω)
          (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i ω)
          (ξ (t, true, k, i) ω)⟫_ℝ ∂P := by
    have hpt : (fun ω ↦ ⟪gBar ω,
        dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) ω -
          dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω⟫_ℝ) =
        fun ω ↦ ∑ k ∈ Finset.range Ku, (m : ℝ)⁻¹ * ∑ i : Fin m, (-ηu) * ⟪gBar ω,
          uEffGrad useSAM ρ (stocGradU i)
            (dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i ω)
            (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i ω)
            (ξ (t, true, k, i) ω)⟫_ℝ := by
      ext ω
      rw [hub_diff, real_inner_smul_right, inner_sum]
      simp_rw [inner_sum, real_inner_smul_right]
      rw [Finset.sum_comm, Finset.mul_sum]
    have hint_k : ∀ k ∈ Finset.range Ku, Integrable (fun ω ↦ (m : ℝ)⁻¹ * ∑ i : Fin m, (-ηu) *
        ⟪gBar ω, uEffGrad useSAM ρ (stocGradU i)
          (dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i ω)
          (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i ω)
          (ξ (t, true, k, i) ω)⟫_ℝ) P := fun k _ ↦
      (integrable_finsetSum Finset.univ fun i _ ↦
        (integrable_real_inner hgBar_L2 (heff_mem k i)).const_mul _).const_mul _
    rw [hpt, integral_finsetSum (Finset.range Ku) hint_k]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦
      (integrable_real_inner hgBar_L2 (heff_mem k i)).const_mul _]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _
  have hT1_bd : ∫ ω, ⟪gBar ω,
      dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) ω -
        dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω⟫_ℝ ∂P ≤
      -(13 / 24 : ℝ) * ηu * (Ku : ℝ) * ΔuBar +
        (3 / 4 : ℝ) * ηu * Lu ^ 2 * ∑ k ∈ Finset.range Ku, ((m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω,
          ‖dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i ω -
            dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω‖ ^ 2 ∂P) +
        2 * ηu * (Ku : ℝ) * samR := by
    rw [hT1_eq]
    have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.range Ku) ↦
      u_phase_step_inner_le (ρ := ρ) (ηv := ηv) (Ku := Ku) (Kv := Kv) (W := W)
        hSmooth hVar hPer hGU_sm hGV_sm u0 v0 hξ_meas hξ_map hξ_indep hρ hηu t k
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    have hrhs_pull : ∑ x ∈ Finset.range Ku, (3 / 4 : ℝ) * ηu * Lu ^ 2 * ((m : ℝ)⁻¹ * ∑ i : Fin m,
          ∫ ω, ‖dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t x i ω -
            dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω‖ ^ 2 ∂P) =
        (3 / 4 : ℝ) * ηu * Lu ^ 2 * ∑ k ∈ Finset.range Ku, ((m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω,
          ‖dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i ω -
            dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω‖ ^ 2 ∂P) := by
      rw [← Finset.mul_sum]
    dsimp only [ΔuBar, samR]
    linarith only [hsum, hrhs_pull]
  let X₁ : Ω → U := fun ω ↦ ∑ k ∈ Finset.range Ku, ∑ i : Fin m,
    (uEffGrad useSAM ρ (stocGradU i)
        (dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i ω)
        (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i ω)
        (ξ (t, true, k, i) ω) -
      stocGradU i
        (dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i ω)
        (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i ω)
        (ξ (t, true, k, i) ω))
  let X₂ : Ω → U := fun ω ↦ ∑ k ∈ Finset.range Ku, ∑ i : Fin m,
    (stocGradU i
        (dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i ω)
        (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i ω)
        (ξ (t, true, k, i) ω) -
      gradU i
        (dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i ω)
        (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i ω))
  let X₃ : Ω → U := fun ω ↦ ∑ k ∈ Finset.range Ku, ∑ i : Fin m,
    (gradU i
        (dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i ω)
        (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i ω) -
      gradU i
        (dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω)
        (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i ω))
  let X₄ : Ω → U := fun ω ↦ ∑ k ∈ Finset.range Ku, ∑ i : Fin m,
    gradU i
      (dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω)
      (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i ω)
  have hX₁_L2 : MemLp X₁ 2 P := by
    convert memLp_finsetSum' (Finset.range Ku) fun k _ ↦ memLp_finsetSum' Finset.univ fun i _ ↦
      (heff_mem k i).sub (hclean_L2 k i) using 1
    ext ω
    simp only [X₁, Finset.sum_apply, Pi.sub_apply]
  have hX₂_L2 : MemLp X₂ 2 P := by
    convert memLp_finsetSum' (Finset.range Ku) fun k _ ↦ memLp_finsetSum' Finset.univ fun i _ ↦
      (hclean_L2 k i).sub (hSmooth.memLp_gradU i (huk_L2 k i) (hv1_L2 i)) using 1
    ext ω
    simp only [X₂, Finset.sum_apply, Pi.sub_apply]
  have hX₃_L2 : MemLp X₃ 2 P := by
    convert memLp_finsetSum' (Finset.range Ku) fun k _ ↦ memLp_finsetSum' Finset.univ fun i _ ↦
      (hSmooth.memLp_gradU i (huk_L2 k i) (hv1_L2 i)).sub
        (hSmooth.memLp_gradU i hub_L2 (hv1_L2 i)) using 1
    ext ω
    simp only [X₃, Finset.sum_apply, Pi.sub_apply]
  have hX₄_L2 : MemLp X₄ 2 P := by
    convert memLp_finsetSum' (Finset.range Ku) fun k _ ↦ memLp_finsetSum' Finset.univ fun i _ ↦
      hSmooth.memLp_gradU i hub_L2 (hv1_L2 i) using 1
    ext ω
    simp only [X₄, Finset.sum_apply]
  have hsum_X : ∀ ω : Ω,
      dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) ω -
        dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω =
      -(ηu / (m : ℝ)) • (X₁ ω + X₂ ω + X₃ ω + X₄ ω) := fun ω ↦ by
    rw [hub_diff]
    have hinner : X₁ ω + X₂ ω + X₃ ω + X₄ ω =
        ∑ k ∈ Finset.range Ku, ∑ i : Fin m, uEffGrad useSAM ρ (stocGradU i)
          (dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i ω)
          (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i ω)
          (ξ (t, true, k, i) ω) := by
      dsimp only [X₁, X₂, X₃, X₄]
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      abel
    rw [hinner]
    have hsm : ∑ i : Fin m, ∑ k ∈ Finset.range Ku, (-ηu) • uEffGrad useSAM ρ (stocGradU i)
          (dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i ω)
          (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i ω)
          (ξ (t, true, k, i) ω) =
        (-ηu) • ∑ i : Fin m, ∑ k ∈ Finset.range Ku, uEffGrad useSAM ρ (stocGradU i)
          (dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i ω)
          (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i ω)
          (ξ (t, true, k, i) ω) := by
      simp_rw [← Finset.smul_sum]
    rw [hsm, smul_smul, Finset.sum_comm]
    congr 1
    ring
  have hnorm_split : ∫ ω, ‖dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) ω -
        dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω‖ ^ 2 ∂P ≤
      (4 * ηu ^ 2 / (m : ℝ) ^ 2) *
        (∫ ω, ‖X₁ ω‖ ^ 2 ∂P + ∫ ω, ‖X₂ ω‖ ^ 2 ∂P + ∫ ω, ‖X₃ ω‖ ^ 2 ∂P + ∫ ω, ‖X₄ ω‖ ^ 2 ∂P) := by
    have hpw : ∀ ω : Ω,
        ‖dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) ω -
          dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω‖ ^ 2 ≤
        (4 * ηu ^ 2 / (m : ℝ) ^ 2) *
          (‖X₁ ω‖ ^ 2 + ‖X₂ ω‖ ^ 2 + ‖X₃ ω‖ ^ 2 + ‖X₄ ω‖ ^ 2) := fun ω ↦ by
      rw [hsum_X, norm_smul, Real.norm_eq_abs, abs_neg, mul_pow, sq_abs, div_pow]
      have h4 := norm_add_four_sq_le (X₁ ω) (X₂ ω) (X₃ ω) (X₄ ω)
      have hmul := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ ηu ^ 2 / (m : ℝ) ^ 2)
      exact hmul.trans_eq (by ring)
    have hint_l := (hub1_L2.sub hub_L2).integrable_norm_pow (by norm_num)
    have hint1 := hX₁_L2.integrable_norm_pow (by norm_num)
    have hint2 := hX₂_L2.integrable_norm_pow (by norm_num)
    have hint3 := hX₃_L2.integrable_norm_pow (by norm_num)
    have hint4 := hX₄_L2.integrable_norm_pow (by norm_num)
    have hint_r := (((hint1.add hint2).add hint3).add hint4).const_mul (4 * ηu ^ 2 / (m : ℝ) ^ 2)
    have hm_n := integral_mono hint_l hint_r hpw
    have hadd12 := integral_add hint1 hint2
    have hadd123 := integral_add (hint1.add hint2) hint3
    have hadd1234 := integral_add ((hint1.add hint2).add hint3) hint4
    simp only [Pi.add_apply] at hm_n hadd12 hadd123 hadd1234
    rw [integral_const_mul, hadd1234, hadd123, hadd12] at hm_n
    exact hm_n
  have hX₁_bd : ∫ ω, ‖X₁ ω‖ ^ 2 ∂P ≤ (Ku : ℝ) ^ 2 * (m : ℝ) ^ 2 * samR := by
    have hpw : ∀ ω : Ω, ‖X₁ ω‖ ^ 2 ≤ (Ku : ℝ) ^ 2 * (m : ℝ) ^ 2 * samR := fun ω ↦ by
      let f₁ : ℕ × Fin m → U := fun p ↦
        uEffGrad useSAM ρ (stocGradU p.2)
          (dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t p.1 p.2 ω)
          (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) p.2 ω)
          (ξ (t, true, p.1, p.2) ω) -
        stocGradU p.2
          (dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t p.1 p.2 ω)
          (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) p.2 ω)
          (ξ (t, true, p.1, p.2) ω)
      have hflat : X₁ ω = ∑ p ∈ Finset.range Ku ×ˢ (Finset.univ : Finset (Fin m)), f₁ p := by
        dsimp only [X₁, f₁]
        rw [Finset.sum_product]
      rw [hflat]
      have hcs := norm_sum_sq_le_card_mul_sum_norm_sq
        (Finset.range Ku ×ˢ (Finset.univ : Finset (Fin m))) f₁
      have hterm : ∀ p ∈ Finset.range Ku ×ˢ (Finset.univ : Finset (Fin m)),
          ‖f₁ p‖ ^ 2 ≤ samR := fun p _ ↦ by
        cases useSAM
        · simp [f₁, uEffGrad_false, samR]
        · have hPer_un := isPerSampleUSmooth_iff.mp (hPer rfl)
          have hlip := hPer_un.2 p.2
            (dfedULocal true ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t p.1 p.2 ω +
              samPerturb ρ (stocGradU p.2
                (dfedULocal true ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t p.1 p.2 ω)
                (dfedV true ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) p.2 ω)
                (ξ (t, true, p.1, p.2) ω)))
            (dfedULocal true ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t p.1 p.2 ω)
            (dfedV true ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) p.2 ω)
            (ξ (t, true, p.1, p.2) ω)
          rw [add_sub_cancel_left] at hlip
          have hnorm_b := hlip.trans (mul_le_mul_of_nonneg_left (norm_samPerturb_le (hρ rfl) _)
            hPer_un.1)
          have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm_b 2
          simpa [f₁, uEffGrad_true, samR, mul_pow] using hsq
      have hsum_t : ∑ p ∈ Finset.range Ku ×ˢ (Finset.univ : Finset (Fin m)), ‖f₁ p‖ ^ 2 ≤
          ((Ku : ℝ) * (m : ℝ)) * samR := by
        simpa [Finset.card_product, Finset.card_range, Finset.card_fin, Nat.cast_mul] using
          Finset.sum_le_sum hterm
      rw [Finset.card_product, Finset.card_range, Finset.card_fin, Nat.cast_mul] at hcs
      have hmul := mul_le_mul_of_nonneg_left hsum_t (by positivity : 0 ≤ (Ku : ℝ) * (m : ℝ))
      exact (hcs.trans hmul).trans_eq (by ring)
    have hm1 := integral_mono (hX₁_L2.integrable_norm_pow (by norm_num)) (integrable_const _) hpw
    simpa using hm1
  have hX₂_bd : ∫ ω, ‖X₂ ω‖ ^ 2 ∂P ≤ (Ku : ℝ) * (m : ℝ) * σu ^ 2 :=
    dfedULocal_sum_noise_var_le hSmooth hVar hPer hGU_sm hGV_sm u0 v0 hξ_meas hξ_map hξ_indep t
  have hX₃_bd : ∫ ω, ‖X₃ ω‖ ^ 2 ∂P ≤ (Ku : ℝ) * (m : ℝ) * Lu ^ 2 *
      ∑ k ∈ Finset.range Ku, ∑ i : Fin m, ∫ ω,
        ‖dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i ω -
          dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω‖ ^ 2 ∂P := by
    have hpw : ∀ ω : Ω, ‖X₃ ω‖ ^ 2 ≤ (Ku : ℝ) * (m : ℝ) * Lu ^ 2 *
        ∑ k ∈ Finset.range Ku, ∑ i : Fin m,
          ‖dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i ω -
            dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω‖ ^ 2 := fun ω ↦ by
      let f₃ : ℕ × Fin m → U := fun p ↦
        gradU p.2
          (dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t p.1 p.2 ω)
          (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) p.2 ω) -
        gradU p.2
          (dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω)
          (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) p.2 ω)
      have hflat : X₃ ω = ∑ p ∈ Finset.range Ku ×ˢ (Finset.univ : Finset (Fin m)), f₃ p := by
        dsimp only [X₃, f₃]
        rw [Finset.sum_product]
      rw [hflat]
      have hcs := norm_sum_sq_le_card_mul_sum_norm_sq
        (Finset.range Ku ×ˢ (Finset.univ : Finset (Fin m))) f₃
      have hterm : ∀ p ∈ Finset.range Ku ×ˢ (Finset.univ : Finset (Fin m)),
          ‖f₃ p‖ ^ 2 ≤ Lu ^ 2 *
            ‖dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t p.1 p.2 ω -
              dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω‖ ^ 2 := fun p _ ↦ by
        have hlip := pow_le_pow_left₀ (norm_nonneg _)
          ((hSmooth.smoothU p.2
            (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) p.2 ω)).lipschitz
            (dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t p.1 p.2 ω)
            (dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω)) 2
        simpa [f₃, mul_pow] using hlip
      have hsum_t := Finset.sum_le_sum hterm
      have hsum_flat : ∑ p ∈ Finset.range Ku ×ˢ (Finset.univ : Finset (Fin m)),
          ‖dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t p.1 p.2 ω -
            dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω‖ ^ 2 =
          ∑ k ∈ Finset.range Ku, ∑ i : Fin m,
            ‖dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i ω -
              dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω‖ ^ 2 := by
        rw [Finset.sum_product]
      rw [← Finset.mul_sum, hsum_flat] at hsum_t
      rw [Finset.card_product, Finset.card_range, Finset.card_fin, Nat.cast_mul] at hcs
      have hmul := mul_le_mul_of_nonneg_left hsum_t (by positivity : 0 ≤ (Ku : ℝ) * (m : ℝ))
      exact (hcs.trans hmul).trans_eq (by ring)
    have hint_diff : ∀ k (i : Fin m), Integrable (fun ω ↦
        ‖dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i ω -
          dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω‖ ^ 2) P := fun k i ↦
      ((huk_L2 k i).sub hub_L2).integrable_norm_pow (by norm_num)
    have hint_r : Integrable (fun ω ↦ (Ku : ℝ) * (m : ℝ) * Lu ^ 2 *
        ∑ k ∈ Finset.range Ku, ∑ i : Fin m,
          ‖dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i ω -
            dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω‖ ^ 2) P :=
      (integrable_finsetSum (Finset.range Ku) fun k _ ↦
        integrable_finsetSum Finset.univ fun i _ ↦ hint_diff k i).const_mul _
    have hm3 := integral_mono (hX₃_L2.integrable_norm_pow (by norm_num)) hint_r hpw
    refine hm3.trans_eq ?_
    rw [integral_const_mul]
    congr 1
    have h1 := integral_finsetSum (Finset.range Ku) fun k _ ↦
      integrable_finsetSum Finset.univ fun i _ ↦ hint_diff k i
    rw [h1]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact integral_finsetSum Finset.univ fun i _ ↦ hint_diff k i
  have hX₄_bd : ∫ ω, ‖X₄ ω‖ ^ 2 ∂P = (Ku : ℝ) ^ 2 * (m : ℝ) ^ 2 * ΔuBar := by
    have hpt : (fun ω ↦ ‖X₄ ω‖ ^ 2) = fun ω ↦ ((Ku : ℝ) * (m : ℝ)) ^ 2 * ‖gBar ω‖ ^ 2 := by
      ext ω
      have hx : X₄ ω = ((Ku : ℝ) * (m : ℝ)) • gBar ω := by
        dsimp only [X₄, gBar]
        rw [Finset.sum_const, Finset.card_range, avgGradU_apply, ← Nat.cast_smul_eq_nsmul ℝ,
          smul_smul, mul_assoc, mul_inv_cancel₀ hm_ne, mul_one]
      rw [hx, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
    rw [hpt, integral_const_mul]
    dsimp only [ΔuBar, gBar]
    ring
  have hT2_bd : (Lu / 2) * ∫ ω,
      ‖dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) ω -
        dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω‖ ^ 2 ∂P ≤
      2 * Lu * ηu ^ 2 * (Ku : ℝ) ^ 2 * samR +
        2 * Lu * ηu ^ 2 * ((Ku : ℝ) / (m : ℝ)) * σu ^ 2 +
        (2 * (Ku : ℝ) * Lu * ηu) * ηu * Lu ^ 2 * ∑ k ∈ Finset.range Ku,
          ((m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω,
            ‖dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i ω -
              dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω‖ ^ 2 ∂P) +
        2 * Lu * ηu ^ 2 * (Ku : ℝ) ^ 2 * ΔuBar := by
    have hadd := add_le_add (add_le_add (add_le_add hX₁_bd hX₂_bd) hX₃_bd) hX₄_bd.le
    have hmul1 := (hnorm_split.trans (mul_le_mul_of_nonneg_left hadd (by positivity)))
    have hmul2 := mul_le_mul_of_nonneg_left hmul1 (div_nonneg hSmooth.nonneg_Lu zero_le_two)
    refine hmul2.trans_eq ?_
    have hpull : ∑ k ∈ Finset.range Ku, ((m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω,
          ‖dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i ω -
            dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω‖ ^ 2 ∂P) =
        (m : ℝ)⁻¹ * ∑ k ∈ Finset.range Ku, ∑ i : Fin m, ∫ ω,
          ‖dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i ω -
            dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω‖ ^ 2 ∂P := by
      rw [Finset.mul_sum]
    rw [hpull]
    field_simp [hm_ne]
    ring
  have h12_1 : (Ku : ℝ) * Lu * ηu ≤ 1 / 12 := by linarith only [hstep]
  have hsam_nn : 0 ≤ samR := by dsimp only [samR]; split_ifs <;> positivity
  have hΔ_nn : 0 ≤ ΔuBar := integral_nonneg fun _ ↦ sq_nonneg _
  have hdrift_nn : 0 ≤ ∑ k ∈ Finset.range Ku, ((m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω,
      ‖dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i ω -
        dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω‖ ^ 2 ∂P) :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (inv_nonneg.mpr hm_pos.le)
      (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
  have hsam_term : 2 * Lu * ηu ^ 2 * (Ku : ℝ) ^ 2 * samR ≤ (1 / 6 : ℝ) * ηu * (Ku : ℝ) * samR := by
    have heq : 2 * Lu * ηu ^ 2 * (Ku : ℝ) ^ 2 * samR =
        (2 * (Ku : ℝ) * Lu * ηu) * (ηu * (Ku : ℝ) * samR) := by ring
    have hmul := mul_le_mul_of_nonneg_right
      (by linarith only [h12_1] : 2 * (Ku : ℝ) * Lu * ηu ≤ 1 / 6)
      (mul_nonneg (mul_nonneg hηu (Nat.cast_nonneg Ku)) hsam_nn)
    linarith only [heq, hmul]
  have hΔ_term : 2 * Lu * ηu ^ 2 * (Ku : ℝ) ^ 2 * ΔuBar ≤ (1 / 6 : ℝ) * ηu * (Ku : ℝ) * ΔuBar := by
    have heq : 2 * Lu * ηu ^ 2 * (Ku : ℝ) ^ 2 * ΔuBar =
        (2 * (Ku : ℝ) * Lu * ηu) * (ηu * (Ku : ℝ) * ΔuBar) := by ring
    have hmul := mul_le_mul_of_nonneg_right
      (by linarith only [h12_1] : 2 * (Ku : ℝ) * Lu * ηu ≤ 1 / 6)
      (mul_nonneg (mul_nonneg hηu (Nat.cast_nonneg Ku)) hΔ_nn)
    linarith only [heq, hmul]
  have hdrift_term : (2 * (Ku : ℝ) * Lu * ηu) * ηu * Lu ^ 2 * ∑ k ∈ Finset.range Ku,
        ((m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω,
          ‖dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i ω -
            dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω‖ ^ 2 ∂P) ≤
      (1 / 6 : ℝ) * ηu * Lu ^ 2 * ∑ k ∈ Finset.range Ku,
        ((m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω,
          ‖dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i ω -
            dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω‖ ^ 2 ∂P) := by
    have heq1 : (2 * (Ku : ℝ) * Lu * ηu) * ηu * Lu ^ 2 * ∑ k ∈ Finset.range Ku,
          ((m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω,
            ‖dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i ω -
              dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω‖ ^ 2 ∂P) =
        (2 * (Ku : ℝ) * Lu * ηu) * (ηu * Lu ^ 2 * ∑ k ∈ Finset.range Ku,
          ((m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω,
            ‖dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i ω -
              dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω‖ ^ 2 ∂P)) := by
      ring
    have hmul := mul_le_mul_of_nonneg_right
      (by linarith only [h12_1] : 2 * (Ku : ℝ) * Lu * ηu ≤ 1 / 6)
      (mul_nonneg (mul_nonneg hηu (sq_nonneg Lu)) hdrift_nn)
    linarith only [heq1, hmul]
  have hσ_term : 2 * Lu * ηu ^ 2 * ((Ku : ℝ) / (m : ℝ)) * σu ^ 2 ≤
      2 * Lu * ηu ^ 2 * (Ku : ℝ) * σu ^ 2 := by
    have hdiv : (Ku : ℝ) / (m : ℝ) ≤ (Ku : ℝ) :=
      div_le_self (Nat.cast_nonneg _) hm_ge
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ 2 * Lu * ηu ^ 2)) (sq_nonneg σu)
    linarith only [hmul]
  have hdrift_split : ∀ k ∈ Finset.range Ku,
      (m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω,
        ‖dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i ω -
          dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω‖ ^ 2 ∂P ≤
      2 * (18 * ηu ^ 2 * (Ku : ℝ) ^ 2 * (C_bias + G0)) + 2 * D := fun k hk ↦ by
    have hk_le : k ≤ Ku := (Finset.mem_range.mp hk).le
    have hu_drift := avg_dfedULocal_sub_dfedU_sq_le (useSAM := useSAM) (ρ := ρ) (ηu := ηu)
      (ηv := ηv) (Ku := Ku) (Kv := Kv) (W := W) hSmooth hVar hDiv hPer hGU_sm hGV_sm u0 v0
      hξ_meas hξ_map hξ_indep hKu hρ hηu h6 t hk_le
    have hpt_avg : (m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω,
        ‖dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i ω -
          dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω‖ ^ 2 ∂P ≤
        2 * ((m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω,
          ‖dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i ω -
            dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω‖ ^ 2 ∂P) +
        2 * D := by
      have hi : ∀ i : Fin m, ∫ ω,
          ‖dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i ω -
            dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω‖ ^ 2 ∂P ≤
          2 * ∫ ω,
            ‖dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i ω -
              dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω‖ ^ 2 ∂P +
          2 * ∫ ω,
            ‖dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω -
              dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω‖ ^ 2 ∂P := fun i ↦ by
        have hu_L2 := dfedU_memLp (useSAM := useSAM) (ρ := ρ) (ηu := ηu) (ηv := ηv)
          (Ku := Ku) (Kv := Kv) (W := W) hSmooth hVar hPer hGU_sm hGV_sm u0 v0 hξ_meas hξ_map
          hξ_indep t i
        have hint_l := ((huk_L2 k i).sub hub_L2).integrable_norm_pow (by norm_num)
        have hint_r1 := (((huk_L2 k i).sub hu_L2).integrable_norm_pow (by norm_num)).const_mul 2
        have hint_r2 := ((hu_L2.sub hub_L2).integrable_norm_pow (by norm_num)).const_mul 2
        have hpw : ∀ ω : Ω,
            ‖dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i ω -
              dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω‖ ^ 2 ≤
            2 * ‖dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i ω -
              dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω‖ ^ 2 +
            2 * ‖dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω -
              dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω‖ ^ 2 := fun ω ↦ by
          have heq : dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i ω -
              dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω =
              (dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i ω -
                dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω) +
              (dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω -
                dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω) := by abel
          rw [heq]
          exact norm_add_sq_le_two _ _
        have hmi := integral_mono hint_l (hint_r1.add hint_r2) hpw
        have hadd := integral_add hint_r1 hint_r2
        simp only [Pi.add_apply] at hmi hadd
        rw [hadd, integral_const_mul, integral_const_mul] at hmi
        exact hmi
      have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hi i
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
      have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hm_pos.le)
      refine hmul.trans_eq ?_
      dsimp only [D]
      ring
    dsimp only [C_bias, samR, G0] at hu_drift ⊢
    linarith only [hpt_avg, hu_drift]
  have hdrift_sum := Finset.sum_le_sum hdrift_split
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hdrift_sum
  have hdrift_mul := mul_le_mul_of_nonneg_left hdrift_sum
    (by positivity : 0 ≤ (11 / 12 : ℝ) * ηu * Lu ^ 2)
  have hD_nn : 0 ≤ D := mul_nonneg (inv_nonneg.mpr hm_pos.le)
    (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
  have hD_extra : (11 / 6 : ℝ) * ηu * (Ku : ℝ) * Lu ^ 2 * D ≤
      2 * ηu * (Ku : ℝ) * Lu ^ 2 * D := by
    have hnn : 0 ≤ ηu * (Ku : ℝ) * Lu ^ 2 * D := by positivity
    linarith only [hnn]
  have hsam_extra : (13 / 6 : ℝ) * ηu * (Ku : ℝ) * samR ≤ 3 * ηu * (Ku : ℝ) * samR := by
    have hnn : 0 ≤ ηu * (Ku : ℝ) * samR := by positivity
    linarith only [hnn]
  have hΔ_eq : -(13 / 24 : ℝ) * ηu * (Ku : ℝ) * ΔuBar + (1 / 6 : ℝ) * ηu * (Ku : ℝ) * ΔuBar =
      -(3 / 8 : ℝ) * ηu * (Ku : ℝ) * ΔuBar := by ring
  have hcoeff_eq : (3 / 4 : ℝ) * ηu * Lu ^ 2 * ∑ k ∈ Finset.range Ku, ((m : ℝ)⁻¹ * ∑ i : Fin m,
        ∫ ω, ‖dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i ω -
          dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω‖ ^ 2 ∂P) +
      (1 / 6 : ℝ) * ηu * Lu ^ 2 * ∑ k ∈ Finset.range Ku, ((m : ℝ)⁻¹ * ∑ i : Fin m,
        ∫ ω, ‖dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i ω -
          dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω‖ ^ 2 ∂P) =
      (11 / 12 : ℝ) * ηu * Lu ^ 2 * ∑ k ∈ Finset.range Ku, ((m : ℝ)⁻¹ * ∑ i : Fin m,
        ∫ ω, ‖dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i ω -
          dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω‖ ^ 2 ∂P) := by ring
  have hdrift_expand : (11 / 12 : ℝ) * ηu * Lu ^ 2 *
      ((Ku : ℝ) * (2 * (18 * ηu ^ 2 * (Ku : ℝ) ^ 2 * (C_bias + G0)) + 2 * D)) =
      33 * ηu ^ 3 * (Ku : ℝ) ^ 3 * Lu ^ 2 * (C_bias + G0) +
        (11 / 6 : ℝ) * ηu * (Ku : ℝ) * Lu ^ 2 * D := by ring
  have hsam_combine : 2 * ηu * (Ku : ℝ) * samR + (1 / 6 : ℝ) * ηu * (Ku : ℝ) * samR =
      (13 / 6 : ℝ) * ηu * (Ku : ℝ) * samR := by ring
  linarith only [hm, hT1_bd, hT2_bd, hsam_term, hΔ_term, hdrift_term, hσ_term, hdrift_mul,
    hD_extra, hsam_extra, hΔ_eq, hcoeff_eq, hdrift_expand, hsam_combine]

end UPhaseDescent

end Papers.arxiv_2305_15157
