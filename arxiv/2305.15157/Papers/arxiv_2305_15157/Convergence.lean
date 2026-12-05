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

public import Papers.arxiv_2305_15157.ConsensusShift
public import Papers.arxiv_2305_15157.UPhaseDescent

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Repaired Finite-Horizon Convergence and O(1/√T) Rates for DFedAlt and DFedSalt

Combines the one-step `v`-phase and `u`-phase descent inequalities with the finite-horizon
consensus-shift bounds to establish `dfed_round_descent_le`, `dfed_convergence_finite`, the
unified `O(1/√T)` rate `dfed_convergence_rate`, and the repaired specializations
`conver_alt_repaired` (Theorem 1) and `conver_salt_repaired`
(Theorem 2).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Finset TauCeti.Probability
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2305_15157

section ConvergenceHelpers

private lemma integrable_avgObj_round {m : ℕ} {U : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] [CompleteSpace U] [MeasurableSpace U] [BorelSpace U]
    {V : Fin m → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
    [∀ i, CompleteSpace (V i)] [∀ i, MeasurableSpace (V i)] [∀ i, BorelSpace (V i)]
    {Ωs : Fin m → Type*} [∀ i, MeasurableSpace (Ωs i)] {Ω : Type*} [MeasurableSpace Ω]
    {useSAM : Bool} {ρ ηu ηv : ℝ} {Ku Kv : ℕ} {W : Matrix (Fin m) (Fin m) ℝ}
    {Lu Lv Luv Lvu σu σv : ℝ} {F : (i : Fin m) → U → V i → ℝ}
    {gradU : (i : Fin m) → U → V i → U} {gradV : (i : Fin m) → U → V i → V i}
    {stocGradU : (i : Fin m) → U → V i → Ωs i → U}
    {stocGradV : (i : Fin m) → U → V i → Ωs i → V i} {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : (i : Fin m) → Measure (Ωs i)} [∀ i, IsProbabilityMeasure (μ i)]
    (hSmooth : IsPartialSmooth Lu Lv Luv Lvu F gradU gradV)
    (hVar : IsBoundedStocGradVar σu σv gradU gradV stocGradU stocGradV μ)
    (hPer : useSAM = true → IsPerSampleUSmooth Lu stocGradU)
    (hGU_sm : ∀ i, StronglyMeasurable (fun p : (U × V i) × Ωs i ↦ stocGradU i p.1.1 p.1.2 p.2))
    (hGV_sm : ∀ i, StronglyMeasurable (fun p : (U × V i) × Ωs i ↦ stocGradV i p.1.1 p.1.2 p.2))
    (u0 : Fin m → U) (v0 : (i : Fin m) → V i)
    {ξ : ∀ idx : ℕ × Bool × ℕ × Fin m, Ω → Ωs idx.2.2.2} (hξ_meas : ∀ idx, Measurable (ξ idx))
    (hξ_map : ∀ idx, P.map (ξ idx) = μ idx.2.2.2) (hξ_indep : iIndepFun ξ P) (tu tv : ℕ) :
    Integrable (fun ω ↦
      avgObj F (dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ tu ω)
        (fun j ↦ dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ tv j ω)) P :=
  hSmooth.integrable_avgObj
    (dfedUBar_memLp (useSAM := useSAM) (ρ := ρ) (ηu := ηu) (ηv := ηv) (Ku := Ku) (Kv := Kv)
      (W := W) hSmooth hVar hPer hGU_sm hGV_sm u0 v0 hξ_meas hξ_map hξ_indep tu)
    (fun j ↦ dfedV_memLp (useSAM := useSAM) (ρ := ρ) (ηu := ηu) (ηv := ηv) (Ku := Ku)
      (Kv := Kv) (W := W) hSmooth hVar hPer hGU_sm hGV_sm u0 v0 hξ_meas hξ_map hξ_indep tv j)

private lemma horizon_sqrt_bounds {lam : ℝ} {T : ℕ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hT : (1 : ℝ) ≤ (1 - lam) * Real.sqrt T) :
    0 < 1 - lam ∧ 1 ≤ Real.sqrt T ∧ Real.sqrt T ^ 2 = (T : ℝ) ∧ (0 : ℝ) < (T : ℝ) := by
  have h1lam : 0 < 1 - lam := sub_pos.mpr hlam1
  have h1lam_le : 1 - lam ≤ 1 := by linarith only [hlam0]
  have hsq1 : 1 ≤ Real.sqrt T := by
    nlinarith only [hT, h1lam, h1lam_le, Real.sqrt_nonneg (T : ℝ)]
  have hsq : Real.sqrt T ^ 2 = (T : ℝ) := Real.sq_sqrt (Nat.cast_nonneg T)
  exact ⟨h1lam, hsq1, hsq, by nlinarith only [hsq1, hsq]⟩

private lemma coupled_u_coeff_le {lam Lu Lvu ηu ηv ku kv : ℝ}
    (hlam0 : 0 ≤ lam) (h1lam : 0 < 1 - lam) (hLu : 0 ≤ Lu) (hku : 0 ≤ ku) (hηu : 0 ≤ ηu)
    (hstep_u : 48 * ku * Lu * ηu ≤ 1 - lam)
    (hstep_uv : 576 * ku * kv * Lvu ^ 2 * ηu * ηv ≤ (1 - lam) ^ 2) :
    36 * ηv * kv * Lvu ^ 2 * ηu ^ 2 * ku ^ 2 / (1 - lam) ^ 2 +
      144 * ηu ^ 3 * ku ^ 3 * Lu ^ 2 / (1 - lam) ^ 2 + 99 * ηu ^ 3 * ku ^ 3 * Lu ^ 2 ≤
      (1 / 4 : ℝ) * ηu * ku := by
  have h1lam_sq : 0 < (1 - lam) ^ 2 := sq_pos_of_pos h1lam
  have h1lam_sq_le1 : (1 - lam) ^ 2 ≤ 1 := by nlinarith only [hlam0, h1lam]
  have hu_sq : 2304 * ηu ^ 2 * ku ^ 2 * Lu ^ 2 ≤ (1 - lam) ^ 2 := by
    calc 2304 * ηu ^ 2 * ku ^ 2 * Lu ^ 2 = (48 * ku * Lu * ηu) ^ 2 := by ring
      _ ≤ (1 - lam) ^ 2 := pow_le_pow_left₀ (by positivity) hstep_u 2
  have huv_c : 36 * ηv * kv * Lvu ^ 2 * ηu ^ 2 * ku ^ 2 / (1 - lam) ^ 2 ≤
      (1 / 16 : ℝ) * ηu * ku := by
    rw [div_le_iff₀ h1lam_sq]
    calc 36 * ηv * kv * Lvu ^ 2 * ηu ^ 2 * ku ^ 2
        = (ηu * ku / 16) * (576 * ku * kv * Lvu ^ 2 * ηu * ηv) := by ring
      _ ≤ (ηu * ku / 16) * (1 - lam) ^ 2 := mul_le_mul_of_nonneg_left hstep_uv (by positivity)
      _ = (1 / 16 : ℝ) * ηu * ku * (1 - lam) ^ 2 := by ring
  have hu_c1 : 144 * ηu ^ 3 * ku ^ 3 * Lu ^ 2 / (1 - lam) ^ 2 ≤ (1 / 16 : ℝ) * ηu * ku := by
    rw [div_le_iff₀ h1lam_sq]
    calc 144 * ηu ^ 3 * ku ^ 3 * Lu ^ 2
        = (ηu * ku / 16) * (2304 * ηu ^ 2 * ku ^ 2 * Lu ^ 2) := by ring
      _ ≤ (ηu * ku / 16) * (1 - lam) ^ 2 := mul_le_mul_of_nonneg_left hu_sq (by positivity)
      _ = (1 / 16 : ℝ) * ηu * ku * (1 - lam) ^ 2 := by ring
  have hu_c2 : 99 * ηu ^ 3 * ku ^ 3 * Lu ^ 2 ≤ (99 / 2304 : ℝ) * ηu * ku := by
    calc 99 * ηu ^ 3 * ku ^ 3 * Lu ^ 2
        = (99 / 2304 * (ηu * ku)) * (2304 * ηu ^ 2 * ku ^ 2 * Lu ^ 2) := by ring
      _ ≤ (99 / 2304 * (ηu * ku)) * 1 :=
          mul_le_mul_of_nonneg_left (hu_sq.trans h1lam_sq_le1) (by positivity)
      _ = (99 / 2304 : ℝ) * ηu * ku := by ring
  have hnn : 0 ≤ ηu * ku := by positivity
  linarith only [huv_c, hu_c1, hu_c2, hnn]

end ConvergenceHelpers

section ConvergenceAnalysis

variable {m : ℕ} {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [MeasurableSpace U] [BorelSpace U]
  {V : Fin m → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  [∀ i, CompleteSpace (V i)] [∀ i, MeasurableSpace (V i)] [∀ i, BorelSpace (V i)]
  {Ωs : Fin m → Type*} [∀ i, MeasurableSpace (Ωs i)] {Ω : Type*} [MeasurableSpace Ω]

/-- **One-round expected objective descent bound** combining the `v`-phase and `u`-phase descent
inequalities for both `DFedAlt` (`useSAM = false`) and `DFedSalt` (`useSAM = true`). -/
theorem dfed_round_descent_le [NeZero m] {useSAM : Bool} {ρ ηu ηv : ℝ} {Ku Kv : ℕ}
    {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ} {Lu Lv Luv Lvu σu σv δ : ℝ}
    {F : (i : Fin m) → U → V i → ℝ} {gradU : (i : Fin m) → U → V i → U}
    {gradV : (i : Fin m) → U → V i → V i} {stocGradU : (i : Fin m) → U → V i → Ωs i → U}
    {stocGradV : (i : Fin m) → U → V i → Ωs i → V i} {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : (i : Fin m) → Measure (Ωs i)} [∀ i, IsProbabilityMeasure (μ i)]
    (hW : IsPaperGossipMatrix G W) (hSmooth : IsPartialSmooth Lu Lv Luv Lvu F gradU gradV)
    (hVar : IsBoundedStocGradVar σu σv gradU gradV stocGradU stocGradV μ)
    (hDiv : IsPartialGradDiversity δ gradU)
    (hPer : useSAM = true → IsPerSampleUSmooth Lu stocGradU)
    (hGU_sm : ∀ i, StronglyMeasurable (fun p : (U × V i) × Ωs i ↦ stocGradU i p.1.1 p.1.2 p.2))
    (hGV_sm : ∀ i, StronglyMeasurable (fun p : (U × V i) × Ωs i ↦ stocGradV i p.1.1 p.1.2 p.2))
    (u0 : Fin m → U) (v0 : (i : Fin m) → V i)
    {ξ : ∀ idx : ℕ × Bool × ℕ × Fin m, Ω → Ωs idx.2.2.2} (hξ_meas : ∀ idx, Measurable (ξ idx))
    (hξ_map : ∀ idx, P.map (ξ idx) = μ idx.2.2.2) (hξ_indep : iIndepFun ξ P)
    (hKu : 1 ≤ Ku) (hKv : 1 ≤ Kv) (hρ : useSAM = true → 0 ≤ ρ) (hηu : 0 ≤ ηu) (hηv : 0 ≤ ηv)
    (hstep_u : 12 * (Ku : ℝ) * Lu * ηu ≤ 1) (hstep_v : 40 * (Kv : ℝ) * Lv * ηv ≤ 1) (t : ℕ) :
    let samR := if useSAM then Lu ^ 2 * ρ ^ 2 else 0
    let C_bias := samR + σu ^ 2 + δ ^ 2
    let ΔuBar := ∫ ω, ‖avgGradU gradU
      (dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω)
      (fun j ↦ dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) j ω)‖ ^ 2 ∂P
    let Δv := (m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω, ‖gradV i
      (dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω)
      (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω)‖ ^ 2 ∂P
    let G0 := (m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω, ‖avgGradU gradU
      (dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω)
      (fun j ↦ dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) j ω)‖ ^ 2 ∂P
    let D := (m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω,
      ‖dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω -
        dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω‖ ^ 2 ∂P
    ∫ ω, (avgObj F (dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) ω)
          (fun j ↦ dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) j ω) -
        avgObj F (dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω)
          (fun j ↦ dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t j ω)) ∂P ≤
      -(3 / 8 : ℝ) * ηu * (Ku : ℝ) * ΔuBar - (ηv * (Kv : ℝ) / 4) * Δv +
        ((1 / 2 : ℝ) * ηv * (Kv : ℝ) * Lvu ^ 2 + 2 * ηu * (Ku : ℝ) * Lu ^ 2) * D +
        33 * ηu ^ 3 * (Ku : ℝ) ^ 3 * Lu ^ 2 * (C_bias + G0) +
        5 * Lv * ηv ^ 2 * (Kv : ℝ) ^ 2 * σv ^ 2 +
        2 * Lu * ηu ^ 2 * (Ku : ℝ) * σu ^ 2 + 3 * ηu * (Ku : ℝ) * samR := by
  intro samR C_bias ΔuBar Δv G0 D
  have hv := v_phase_descent_le (useSAM := useSAM) (ρ := ρ) (ηu := ηu) (ηv := ηv)
    (Ku := Ku) (Kv := Kv) (W := W) hSmooth hVar hPer hGU_sm hGV_sm u0 v0
    hξ_meas hξ_map hξ_indep hKv hηv hstep_v t
  have hu := u_phase_descent_le (useSAM := useSAM) (ρ := ρ) (ηu := ηu) (ηv := ηv)
    (Ku := Ku) (Kv := Kv) hW hSmooth hVar hDiv hPer hGU_sm hGV_sm u0 v0
    hξ_meas hξ_map hξ_indep hKu hρ hηu hstep_u t
  have hf (tu tv : ℕ) := integrable_avgObj_round (useSAM := useSAM) (ρ := ρ) (ηu := ηu)
    (ηv := ηv) (Ku := Ku) (Kv := Kv) (W := W) hSmooth hVar hPer hGU_sm hGV_sm u0 v0
    hξ_meas hξ_map hξ_indep tu tv
  let f (tu tv : ℕ) (ω : Ω) := avgObj F
    (dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ tu ω)
    (fun j ↦ dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ tv j ω)
  change ∫ ω, (f (t + 1) (t + 1) ω - f t t ω) ∂P ≤ _
  simp_rw [show ∀ ω, f (t + 1) (t + 1) ω - f t t ω =
      (f t (t + 1) ω - f t t ω) + (f (t + 1) (t + 1) ω - f t (t + 1) ω) from fun _ ↦ by ring]
  rw [integral_add]
  · dsimp only [f, samR, C_bias, ΔuBar, Δv, G0, D] at hv hu ⊢
    exact (add_le_add hv hu).trans_eq (by ring)
  · exact (hf t (t + 1)).sub (hf t t)
  · exact (hf (t + 1) (t + 1)).sub (hf t (t + 1))

/-- **Finite-horizon convergence bound** for `DFedAlt` and `DFedSalt` under consensus
initialization and the coupled stepsize conditions `48 K_u L_u η_u ≤ 1 - λ`, `40 K_v L_v η_v ≤ 1`,
and `576 K_u K_v L_{vu}^2 η_u η_v ≤ (1 - λ)^2`. -/
theorem dfed_convergence_finite [NeZero m] {useSAM : Bool} {ρ ηu ηv : ℝ} {Ku Kv : ℕ}
    {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ} {Lu Lv Luv Lvu σu σv δ : ℝ}
    {F : (i : Fin m) → U → V i → ℝ} {gradU : (i : Fin m) → U → V i → U}
    {gradV : (i : Fin m) → U → V i → V i} {stocGradU : (i : Fin m) → U → V i → Ωs i → U}
    {stocGradV : (i : Fin m) → U → V i → Ωs i → V i} {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : (i : Fin m) → Measure (Ωs i)} [∀ i, IsProbabilityMeasure (μ i)]
    (hW : IsPaperGossipMatrix G W) (hSmooth : IsPartialSmooth Lu Lv Luv Lvu F gradU gradV)
    (hVar : IsBoundedStocGradVar σu σv gradU gradV stocGradU stocGradV μ)
    (hDiv : IsPartialGradDiversity δ gradU)
    (hPer : useSAM = true → IsPerSampleUSmooth Lu stocGradU)
    (hGU_sm : ∀ i, StronglyMeasurable (fun p : (U × V i) × Ωs i ↦ stocGradU i p.1.1 p.1.2 p.2))
    (hGV_sm : ∀ i, StronglyMeasurable (fun p : (U × V i) × Ωs i ↦ stocGradV i p.1.1 p.1.2 p.2))
    (u0 : Fin m → U) (hconst : ∀ i j : Fin m, u0 i = u0 j) (v0 : (i : Fin m) → V i)
    {ξ : ∀ idx : ℕ × Bool × ℕ × Fin m, Ω → Ωs idx.2.2.2} (hξ_meas : ∀ idx, Measurable (ξ idx))
    (hξ_map : ∀ idx, P.map (ξ idx) = μ idx.2.2.2) (hξ_indep : iIndepFun ξ P)
    (FStar : ℝ) (hFStar : ∀ (u : U) (v : (i : Fin m) → V i), FStar ≤ avgObj F u v)
    (hKu : 1 ≤ Ku) (hKv : 1 ≤ Kv) (hρ : useSAM = true → 0 ≤ ρ) (hηu : 0 ≤ ηu) (hηv : 0 ≤ ηv)
    (hstep_u : 48 * (Ku : ℝ) * Lu * ηu ≤ 1 - spectralMixingParam W)
    (hstep_v : 40 * (Kv : ℝ) * Lv * ηv ≤ 1)
    (hstep_uv : 576 * (Ku : ℝ) * (Kv : ℝ) * Lvu ^ 2 * ηu * ηv ≤ (1 - spectralMixingParam W) ^ 2)
    (T : ℕ) :
    let lam := spectralMixingParam W
    let samR := if useSAM then Lu ^ 2 * ρ ^ 2 else 0
    let C_bias := samR + σu ^ 2 + δ ^ 2
    let ΔuBar : ℕ → ℝ := fun t ↦ ∫ ω, ‖avgGradU gradU
      (dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω)
      (fun j ↦ dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) j ω)‖ ^ 2 ∂P
    let Δv : ℕ → ℝ := fun t ↦ (m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω, ‖gradV i
      (dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω)
      (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω)‖ ^ 2 ∂P
    (1 / 8 : ℝ) * ηu * (Ku : ℝ) * ∑ t ∈ Finset.range T, ΔuBar t +
      (1 / 4 : ℝ) * ηv * (Kv : ℝ) * ∑ t ∈ Finset.range T, Δv t ≤
      (avgObj F (u0 0) v0 - FStar) +
        (T : ℝ) * (5 * Lv * ηv ^ 2 * (Kv : ℝ) ^ 2 * σv ^ 2 +
          2 * Lu * ηu ^ 2 * (Ku : ℝ) * σu ^ 2 + 3 * ηu * (Ku : ℝ) * samR +
          18 * ηv * (Kv : ℝ) * Lvu ^ 2 * ηu ^ 2 * (Ku : ℝ) ^ 2 * C_bias / (1 - lam) ^ 2 +
          138 * ηu ^ 3 * (Ku : ℝ) ^ 3 * Lu ^ 2 * C_bias / (1 - lam) ^ 2) := by
  intro lam samR C_bias ΔuBar Δv
  have hlam0 : 0 ≤ lam := spectralMixingParam_nonneg W
  have h1lam_pos : 0 < 1 - lam := sub_pos.mpr hW.spectralMixingParam_lt_one
  have hstep12_lam : 12 * (Ku : ℝ) * Lu * ηu ≤ 1 - lam := by
    have hnn : 0 ≤ (Ku : ℝ) * Lu * ηu := by positivity [hSmooth.nonneg_Lu]
    linarith only [hstep_u, hnn]
  have hstep12 : 12 * (Ku : ℝ) * Lu * ηu ≤ 1 := by linarith only [hstep12_lam, hlam0]
  let D : ℕ → ℝ := fun t ↦ (m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω,
    ‖dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω -
      dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω‖ ^ 2 ∂P
  let G0 : ℕ → ℝ := fun t ↦ (m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω, ‖avgGradU gradU
    (dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω)
    (fun j ↦ dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) j ω)‖ ^ 2 ∂P
  let Φ : ℕ → ℝ := fun t ↦ ∫ ω,
    avgObj F (dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω)
      (fun j ↦ dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t j ω) ∂P
  have hΦ_int (t : ℕ) := integrable_avgObj_round (useSAM := useSAM) (ρ := ρ) (ηu := ηu)
    (ηv := ηv) (Ku := Ku) (Kv := Kv) (W := W) hSmooth hVar hPer hGU_sm hGV_sm u0 v0
    hξ_meas hξ_map hξ_indep t t
  have hΦ0 : Φ 0 = avgObj F (u0 0) v0 := by
    have hpt : (fun ω ↦
        avgObj F (dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ 0 ω)
          (fun j ↦ dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ 0 j ω)) =
        fun _ ↦ avgObj F (u0 0) v0 := funext fun ω ↦ by
      rw [dfedUBar_zero hconst 0]; congr 1; ext j; exact dfedV_zero j ω
    simp only [Φ, hpt, integral_const, probReal_univ, one_smul]
  have hΦT : FStar ≤ Φ T := by
    simpa [Φ] using integral_mono (integrable_const FStar) (hΦ_int T) (fun ω ↦ hFStar _ _)
  have htel : FStar - avgObj F (u0 0) v0 ≤ ∑ t ∈ Finset.range T, (Φ (t + 1) - Φ t) := by
    rw [Finset.sum_range_sub Φ T, hΦ0]; linarith only [hΦT]
  have hround : ∀ t ∈ Finset.range T, Φ (t + 1) - Φ t ≤
      -(3 / 8 : ℝ) * ηu * (Ku : ℝ) * ΔuBar t - (ηv * (Kv : ℝ) / 4) * Δv t +
        ((1 / 2 : ℝ) * ηv * (Kv : ℝ) * Lvu ^ 2 + 2 * ηu * (Ku : ℝ) * Lu ^ 2) * D t +
        33 * ηu ^ 3 * (Ku : ℝ) ^ 3 * Lu ^ 2 * (C_bias + G0 t) +
        5 * Lv * ηv ^ 2 * (Kv : ℝ) ^ 2 * σv ^ 2 +
        2 * Lu * ηu ^ 2 * (Ku : ℝ) * σu ^ 2 + 3 * ηu * (Ku : ℝ) * samR := fun t _ ↦ by
    rw [show Φ (t + 1) - Φ t = ∫ ω,
        (avgObj F (dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) ω)
          (fun j ↦ dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) j ω) -
        avgObj F (dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω)
          (fun j ↦ dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t j ω)) ∂P from
      (integral_sub (hΦ_int (t + 1)) (hΦ_int t)).symm]
    exact dfed_round_descent_le hW hSmooth hVar hDiv hPer hGU_sm hGV_sm u0 v0
      hξ_meas hξ_map hξ_indep hKu hKv hρ hηu hηv hstep12 hstep_v t
  set SΔu : ℝ := ∑ t ∈ Finset.range T, ΔuBar t
  set SΔv : ℝ := ∑ t ∈ Finset.range T, Δv t
  set SD : ℝ := ∑ t ∈ Finset.range T, D t
  set SG0 : ℝ := ∑ t ∈ Finset.range T, G0 t
  have hsum_round : ∑ t ∈ Finset.range T, (Φ (t + 1) - Φ t) ≤
      -(3 / 8 : ℝ) * ηu * (Ku : ℝ) * SΔu - (1 / 4 : ℝ) * ηv * (Kv : ℝ) * SΔv +
        ((1 / 2 : ℝ) * ηv * (Kv : ℝ) * Lvu ^ 2 + 2 * ηu * (Ku : ℝ) * Lu ^ 2) * SD +
        (T : ℝ) * (33 * ηu ^ 3 * (Ku : ℝ) ^ 3 * Lu ^ 2 * C_bias +
          5 * Lv * ηv ^ 2 * (Kv : ℝ) ^ 2 * σv ^ 2 + 2 * Lu * ηu ^ 2 * (Ku : ℝ) * σu ^ 2 +
          3 * ηu * (Ku : ℝ) * samR) + 33 * ηu ^ 3 * (Ku : ℝ) ^ 3 * Lu ^ 2 * SG0 := by
    refine (Finset.sum_le_sum hround).trans_eq ?_
    simp only [sub_eq_add_neg, mul_add, ← neg_mul, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]
    simp only [SΔu, SΔv, SD, SG0]; ring
  have hcs := sum_consensus_shift_and_grad_sq_le (ηv := ηv) (Kv := Kv) hW hSmooth hVar hDiv hPer
    hGU_sm hGV_sm u0 hconst v0 hξ_meas hξ_map hξ_indep hKu hρ hηu hstep12_lam T
  dsimp only at hcs
  change SD ≤ (36 * ηu ^ 2 * (Ku : ℝ) ^ 2 / (1 - lam) ^ 2) *
      ((T : ℝ) * C_bias + 2 * SΔu) ∧ SG0 ≤ (T : ℝ) * C_bias + 3 * SΔu at hcs
  have hD_bd : ((1 / 2 : ℝ) * ηv * (Kv : ℝ) * Lvu ^ 2 + 2 * ηu * (Ku : ℝ) * Lu ^ 2) * SD ≤
      (T : ℝ) * (18 * ηv * (Kv : ℝ) * Lvu ^ 2 * ηu ^ 2 * (Ku : ℝ) ^ 2 * C_bias / (1 - lam) ^ 2 +
        72 * ηu ^ 3 * (Ku : ℝ) ^ 3 * Lu ^ 2 * C_bias / (1 - lam) ^ 2) +
      (36 * ηv * (Kv : ℝ) * Lvu ^ 2 * ηu ^ 2 * (Ku : ℝ) ^ 2 / (1 - lam) ^ 2 +
        144 * ηu ^ 3 * (Ku : ℝ) ^ 3 * Lu ^ 2 / (1 - lam) ^ 2) * SΔu := by
    have hD_nn : 0 ≤ (1 / 2 : ℝ) * ηv * (Kv : ℝ) * Lvu ^ 2 + 2 * ηu * (Ku : ℝ) * Lu ^ 2 := by
      positivity [hSmooth.nonneg_Lu, hSmooth.nonneg_Lvu]
    exact (mul_le_mul_of_nonneg_left hcs.1 hD_nn).trans_eq (by ring)
  have hG0_bd : 33 * ηu ^ 3 * (Ku : ℝ) ^ 3 * Lu ^ 2 * SG0 ≤
      (T : ℝ) * (33 * ηu ^ 3 * (Ku : ℝ) ^ 3 * Lu ^ 2 * C_bias) +
      99 * ηu ^ 3 * (Ku : ℝ) ^ 3 * Lu ^ 2 * SΔu := by
    have hnn : 0 ≤ 33 * ηu ^ 3 * (Ku : ℝ) ^ 3 * Lu ^ 2 := by positivity [hSmooth.nonneg_Lu]
    exact (mul_le_mul_of_nonneg_left hcs.2 hnn).trans_eq (by ring)
  have hSΔu_nn : 0 ≤ SΔu := Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hC_nn : 0 ≤ C_bias := by dsimp only [C_bias, samR]; split_ifs <;> positivity
  have h66_bd : (T : ℝ) * (66 * ηu ^ 3 * (Ku : ℝ) ^ 3 * Lu ^ 2 * C_bias) ≤
      (T : ℝ) * (66 * ηu ^ 3 * (Ku : ℝ) ^ 3 * Lu ^ 2 * C_bias / (1 - lam) ^ 2) := by
    rw [mul_div_assoc', le_div_iff₀ (sq_pos_of_pos h1lam_pos)]
    exact mul_le_of_le_one_right (by positivity) (by nlinarith only [h1lam_pos, hlam0])
  have hSΔu_bd := mul_le_mul_of_nonneg_right
    (coupled_u_coeff_le hlam0 h1lam_pos hSmooth.nonneg_Lu (Nat.cast_nonneg _) hηu
      hstep_u hstep_uv)
    hSΔu_nn
  set A_u := 36 * ηv * (Kv : ℝ) * Lvu ^ 2 * ηu ^ 2 * (Ku : ℝ) ^ 2 / (1 - lam) ^ 2 +
    144 * ηu ^ 3 * (Ku : ℝ) ^ 3 * Lu ^ 2 / (1 - lam) ^ 2
  set B_u := 99 * ηu ^ 3 * (Ku : ℝ) ^ 3 * Lu ^ 2
  set C33 := 33 * ηu ^ 3 * (Ku : ℝ) ^ 3 * Lu ^ 2 * C_bias
  have hring_u : A_u * SΔu + B_u * SΔu = (A_u + B_u) * SΔu := by ring
  have hring_rhs : (T : ℝ) * (C33 + 5 * Lv * ηv ^ 2 * (Kv : ℝ) ^ 2 * σv ^ 2 +
        2 * Lu * ηu ^ 2 * (Ku : ℝ) * σu ^ 2 + 3 * ηu * (Ku : ℝ) * samR) +
      (T : ℝ) * (18 * ηv * (Kv : ℝ) * Lvu ^ 2 * ηu ^ 2 * (Ku : ℝ) ^ 2 * C_bias / (1 - lam) ^ 2 +
        72 * ηu ^ 3 * (Ku : ℝ) ^ 3 * Lu ^ 2 * C_bias / (1 - lam) ^ 2) +
      (T : ℝ) * C33 - (T : ℝ) * (66 * ηu ^ 3 * (Ku : ℝ) ^ 3 * Lu ^ 2 * C_bias) +
      (T : ℝ) * (66 * ηu ^ 3 * (Ku : ℝ) ^ 3 * Lu ^ 2 * C_bias / (1 - lam) ^ 2) =
      (T : ℝ) * (5 * Lv * ηv ^ 2 * (Kv : ℝ) ^ 2 * σv ^ 2 +
        2 * Lu * ηu ^ 2 * (Ku : ℝ) * σu ^ 2 + 3 * ηu * (Ku : ℝ) * samR +
        18 * ηv * (Kv : ℝ) * Lvu ^ 2 * ηu ^ 2 * (Ku : ℝ) ^ 2 * C_bias / (1 - lam) ^ 2 +
        138 * ηu ^ 3 * (Ku : ℝ) ^ 3 * Lu ^ 2 * C_bias / (1 - lam) ^ 2) := by
    dsimp only [C33]; ring
  linarith only [htel, hsum_round, hD_bd, hG0_bd, h66_bd, hSΔu_bd, hring_u, hring_rhs]

/-- **Unified `O(1/√T)` convergence rate** for `DFedAlt` and `DFedSalt` with stepsizes
`η_u = (48 (1 + χ) L_u K_u √T)⁻¹` and `η_v = (48 (1 + χ) L_v K_v √T)⁻¹` under
`1 ≤ (1 - λ) √T`. -/
theorem dfed_convergence_rate [NeZero m] {useSAM : Bool} {ρ : ℝ} {Ku Kv : ℕ}
    {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ} {Lu Lv Luv Lvu σu σv δ : ℝ}
    {F : (i : Fin m) → U → V i → ℝ} {gradU : (i : Fin m) → U → V i → U}
    {gradV : (i : Fin m) → U → V i → V i} {stocGradU : (i : Fin m) → U → V i → Ωs i → U}
    {stocGradV : (i : Fin m) → U → V i → Ωs i → V i} {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : (i : Fin m) → Measure (Ωs i)} [∀ i, IsProbabilityMeasure (μ i)]
    (hW : IsPaperGossipMatrix G W) (hSmooth : IsPartialSmooth Lu Lv Luv Lvu F gradU gradV)
    (hVar : IsBoundedStocGradVar σu σv gradU gradV stocGradU stocGradV μ)
    (hDiv : IsPartialGradDiversity δ gradU)
    (hPer : useSAM = true → IsPerSampleUSmooth Lu stocGradU)
    (hGU_sm : ∀ i, StronglyMeasurable (fun p : (U × V i) × Ωs i ↦ stocGradU i p.1.1 p.1.2 p.2))
    (hGV_sm : ∀ i, StronglyMeasurable (fun p : (U × V i) × Ωs i ↦ stocGradV i p.1.1 p.1.2 p.2))
    (u0 : Fin m → U) (hconst : ∀ i j : Fin m, u0 i = u0 j) (v0 : (i : Fin m) → V i)
    {ξ : ∀ idx : ℕ × Bool × ℕ × Fin m, Ω → Ωs idx.2.2.2} (hξ_meas : ∀ idx, Measurable (ξ idx))
    (hξ_map : ∀ idx, P.map (ξ idx) = μ idx.2.2.2) (hξ_indep : iIndepFun ξ P)
    (FStar : ℝ) (hFStar : ∀ (u : U) (v : (i : Fin m) → V i), FStar ≤ avgObj F u v)
    (hKu : 1 ≤ Ku) (hKv : 1 ≤ Kv) (hρ : useSAM = true → 0 ≤ ρ) (hLu : 0 < Lu) (hLv : 0 < Lv)
    {T : ℕ} (hT : (1 : ℝ) ≤ (1 - spectralMixingParam W) * Real.sqrt T) :
    let lam := spectralMixingParam W
    let χ := crossSensitivity Lu Lv Luv Lvu
    let c := (1 : ℝ) / (48 * (1 + χ))
    let ηu := c / (Lu * (Ku : ℝ) * Real.sqrt T)
    let ηv := c / (Lv * (Kv : ℝ) * Real.sqrt T)
    let samR := if useSAM then Lu ^ 2 * ρ ^ 2 else 0
    let C_bias := samR + σu ^ 2 + δ ^ 2
    let ΔuBar : ℕ → ℝ := fun t ↦ ∫ ω, ‖avgGradU gradU
      (dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω)
      (fun j ↦ dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) j ω)‖ ^ 2 ∂P
    let Δv : ℕ → ℝ := fun t ↦ (m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω, ‖gradV i
      (dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω)
      (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω)‖ ^ 2 ∂P
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ((1 / Lu) * ΔuBar t + (1 / Lv) * Δv t) ≤
      384 * (1 + χ) * (avgObj F (u0 0) v0 - FStar) / Real.sqrt T +
        σv ^ 2 / (Lv * Real.sqrt T) + σu ^ 2 / (Lu * (Ku : ℝ) * Real.sqrt T) +
        24 * samR / Lu + C_bias / (Lu * (T : ℝ) * (1 - lam) ^ 2) := by
  intro lam χ c ηu ηv samR C_bias ΔuBar Δv
  obtain ⟨h1lam_pos, hsqrt_ge1, hsqrt_sq, hT_pos⟩ := horizon_sqrt_bounds
    (spectralMixingParam_nonneg W) hW.spectralMixingParam_lt_one hT
  have hsqrt_pos : 0 < Real.sqrt T := by linarith only [hsqrt_ge1]
  have hχ0 : 0 ≤ χ := crossSensitivity_nonneg hSmooth.nonneg_Luv
  have h1χ_ge1 : 1 ≤ 1 + χ := by linarith only [hχ0]
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  have hc_le : c ≤ 1 / 48 := by
    dsimp only [c]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hχ0]
  have hKu_pos : (0 : ℝ) < (Ku : ℝ) := Nat.cast_pos.mpr hKu
  have hKv_pos : (0 : ℝ) < (Kv : ℝ) := Nat.cast_pos.mpr hKv
  have hstep_u : 48 * (Ku : ℝ) * Lu * ηu ≤ 1 - lam := by
    have heq : 48 * (Ku : ℝ) * Lu * ηu = 1 / ((1 + χ) * Real.sqrt T) := by
      dsimp only [ηu, c]; field_simp [hLu.ne', hKu_pos.ne', hsqrt_pos.ne']
    rw [heq, div_le_iff₀ (by positivity)]
    nlinarith only [hT, h1lam_pos, hsqrt_pos, hχ0]
  have hstep_v : 40 * (Kv : ℝ) * Lv * ηv ≤ 1 := by
    have heq : 40 * (Kv : ℝ) * Lv * ηv = 40 / (48 * ((1 + χ) * Real.sqrt T)) := by
      dsimp only [ηv, c]; field_simp [hLv.ne', hKv_pos.ne', hsqrt_pos.ne']
    rw [heq, div_le_one (by positivity)]; nlinarith only [h1χ_ge1, hsqrt_ge1]
  have hLvu_le : Lvu ^ 2 ≤ (1 + χ) ^ 2 * (Lu * Lv) := by
    have hmul_pos : 0 < Lu * Lv := mul_pos hLu hLv
    have hχ_sq : χ ^ 2 * (Lu * Lv) = (max Luv Lvu) ^ 2 := by
      dsimp only [χ]
      rw [crossSensitivity_def, div_pow, Real.sq_sqrt hmul_pos.le,
        div_mul_cancel₀ _ hmul_pos.ne']
    have hsq : Lvu ^ 2 ≤ (max Luv Lvu) ^ 2 :=
      pow_le_pow_left₀ hSmooth.nonneg_Lvu (le_max_right _ _) 2
    calc Lvu ^ 2 ≤ χ ^ 2 * (Lu * Lv) := by linarith only [hsq, hχ_sq]
      _ ≤ (1 + χ) ^ 2 * (Lu * Lv) :=
          mul_le_mul_of_nonneg_right (by nlinarith only [hχ0]) hmul_pos.le
  have hstep_uv : 576 * (Ku : ℝ) * (Kv : ℝ) * Lvu ^ 2 * ηu * ηv ≤ (1 - lam) ^ 2 := by
    have heq : 576 * (Ku : ℝ) * (Kv : ℝ) * Lvu ^ 2 * ηu * ηv =
        Lvu ^ 2 / (4 * (1 + χ) ^ 2 * (Lu * Lv) * (T : ℝ)) := by
      dsimp only [ηu, ηv, c]; have hden : 48 * (1 + χ) ≠ 0 := by positivity
      field_simp [hKu_pos.ne', hKv_pos.ne', hLu.ne', hLv.ne', hsqrt_pos.ne', hden]
      rw [hsqrt_sq]; ring
    have hdiv1 : Lvu ^ 2 / (4 * (1 + χ) ^ 2 * (Lu * Lv) * (T : ℝ)) ≤ 1 / (4 * (T : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      exact (mul_le_mul_of_nonneg_right hLvu_le (by positivity)).trans_eq (by ring)
    have h1lam_T : 1 ≤ (1 - lam) ^ 2 * (T : ℝ) := by
      have hsq := pow_le_pow_left₀ zero_le_one hT 2
      rwa [one_pow, mul_pow, hsqrt_sq] at hsq
    have hdiv2 : 1 / (4 * (T : ℝ)) ≤ (1 - lam) ^ 2 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith only [h1lam_T, hT_pos]
    exact heq.trans_le (hdiv1.trans hdiv2)
  have hfin := dfed_convergence_finite hW hSmooth hVar hDiv hPer hGU_sm hGV_sm u0 hconst v0
    hξ_meas hξ_map hξ_indep FStar hFStar hKu hKv hρ
    (by dsimp only [ηu]; positivity) (by dsimp only [ηv]; positivity) hstep_u hstep_v hstep_uv T
  dsimp only at hfin
  set SΔu : ℝ := ∑ t ∈ Finset.range T, ΔuBar t
  set SΔv : ℝ := ∑ t ∈ Finset.range T, Δv t
  set A : ℝ := (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ((1 / Lu) * ΔuBar t + (1 / Lv) * Δv t)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hSΔv_nn : 0 ≤ SΔv := Finset.sum_nonneg fun _ _ ↦ mul_nonneg (inv_nonneg.mpr hm_pos.le)
    (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
  have hLHS_le : (c * (T : ℝ) / (8 * Real.sqrt T)) * A ≤
      (1 / 8 : ℝ) * ηu * (Ku : ℝ) * SΔu + (1 / 4 : ℝ) * ηv * (Kv : ℝ) * SΔv := by
    have heq : (c * (T : ℝ) / (8 * Real.sqrt T)) * A =
        (1 / 8 : ℝ) * ηu * (Ku : ℝ) * SΔu + (1 / 8 : ℝ) * ηv * (Kv : ℝ) * SΔv := by
      have hA : A = (T : ℝ)⁻¹ * ((1 / Lu) * SΔu + (1 / Lv) * SΔv) := by
        dsimp only [A, SΔu, SΔv]; simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hA]; dsimp only [ηu, ηv]
      field_simp [hT_pos.ne', hLu.ne', hLv.ne', hKu_pos.ne', hKv_pos.ne', hsqrt_pos.ne']
    have hnn : 0 ≤ ηv * (Kv : ℝ) * SΔv := by dsimp only [ηv]; positivity
    linarith only [heq, hnn]
  set S : ℝ := 8 * Real.sqrt T / (c * (T : ℝ))
  have hS_pos : 0 < S := by positivity
  have hscaled := mul_le_mul_of_nonneg_left (hLHS_le.trans hfin) hS_pos.le
  have hLHS_eq : S * ((c * (T : ℝ) / (8 * Real.sqrt T)) * A) = A := by
    dsimp only [S]; field_simp [hT_pos.ne', hc_pos.ne', hsqrt_pos.ne']
  rw [hLHS_eq] at hscaled
  have hterm0 : S * (avgObj F (u0 0) v0 - FStar) =
      384 * (1 + χ) * (avgObj F (u0 0) v0 - FStar) / Real.sqrt T := by
    dsimp only [S, c]; field_simp [hT_pos.ne', hsqrt_pos.ne']; rw [hsqrt_sq]; ring
  have hterm1 : S * ((T : ℝ) * (5 * Lv * ηv ^ 2 * (Kv : ℝ) ^ 2 * σv ^ 2)) ≤
      σv ^ 2 / (Lv * Real.sqrt T) := by
    rw [show S * ((T : ℝ) * (5 * Lv * ηv ^ 2 * (Kv : ℝ) ^ 2 * σv ^ 2)) =
        (40 * c) * (σv ^ 2 / (Lv * Real.sqrt T)) by
      dsimp only [S, ηv]
      field_simp [hT_pos.ne', hc_pos.ne', hsqrt_pos.ne', hLv.ne', hKv_pos.ne']; ring]
    exact mul_le_of_le_one_left (by positivity) (by linarith only [hc_le])
  have hterm2 : S * ((T : ℝ) * (2 * Lu * ηu ^ 2 * (Ku : ℝ) * σu ^ 2)) ≤
      σu ^ 2 / (Lu * (Ku : ℝ) * Real.sqrt T) := by
    rw [show S * ((T : ℝ) * (2 * Lu * ηu ^ 2 * (Ku : ℝ) * σu ^ 2)) =
        (16 * c) * (σu ^ 2 / (Lu * (Ku : ℝ) * Real.sqrt T)) by
      dsimp only [S, ηu]
      field_simp [hT_pos.ne', hc_pos.ne', hsqrt_pos.ne', hLu.ne', hKu_pos.ne']; ring]
    exact mul_le_of_le_one_left (by positivity) (by linarith only [hc_le])
  have hterm3 : S * ((T : ℝ) * (3 * ηu * (Ku : ℝ) * samR)) = 24 * samR / Lu := by
    dsimp only [S, ηu]; field_simp [hT_pos.ne', hc_pos.ne', hsqrt_pos.ne', hLu.ne', hKu_pos.ne']
    ring
  have hC_nn : 0 ≤ C_bias := by dsimp only [C_bias, samR]; split_ifs <;> positivity
  have hterm45 : S * ((T : ℝ) * (18 * ηv * (Kv : ℝ) * Lvu ^ 2 * ηu ^ 2 * (Ku : ℝ) ^ 2 * C_bias /
        (1 - lam) ^ 2 + 138 * ηu ^ 3 * (Ku : ℝ) ^ 3 * Lu ^ 2 * C_bias / (1 - lam) ^ 2)) ≤
      C_bias / (Lu * (T : ℝ) * (1 - lam) ^ 2) := by
    rw [show S * ((T : ℝ) * (18 * ηv * (Kv : ℝ) * Lvu ^ 2 * ηu ^ 2 * (Ku : ℝ) ^ 2 * C_bias /
          (1 - lam) ^ 2 + 138 * ηu ^ 3 * (Ku : ℝ) ^ 3 * Lu ^ 2 * C_bias / (1 - lam) ^ 2)) =
        (144 * c ^ 2 * (Lvu ^ 2 / (Lu * Lv)) + 1104 * c ^ 2) *
          (C_bias / (Lu * (T : ℝ) * (1 - lam) ^ 2)) by
      dsimp only [S, ηu, ηv]
      field_simp [hT_pos.ne', hc_pos.ne', hsqrt_pos.ne', hLu.ne', hLv.ne', hKu_pos.ne',
        hKv_pos.ne', h1lam_pos.ne']
      rw [hsqrt_sq]; ring]
    have hc_prod : c ^ 2 * (Lvu ^ 2 / (Lu * Lv)) ≤ 1 / 2304 := by
      rw [show c ^ 2 * (Lvu ^ 2 / (Lu * Lv)) = Lvu ^ 2 / (2304 * (1 + χ) ^ 2 * (Lu * Lv)) by
        dsimp only [c]; have hden : 1 + χ ≠ 0 := by positivity
        field_simp [hLu.ne', hLv.ne', hden]; ring, div_le_iff₀ (by positivity)]
      exact hLvu_le.trans_eq (by ring)
    have hc_sq : c ^ 2 ≤ 1 / 2304 := by linarith only [pow_le_pow_left₀ hc_pos.le hc_le 2]
    have h1 : 144 * (c ^ 2 * (Lvu ^ 2 / (Lu * Lv))) ≤ 144 * (1 / 2304) :=
      mul_le_mul_of_nonneg_left hc_prod (by norm_num)
    exact mul_le_of_le_one_left (by positivity) (by linarith only [h1, hc_sq,
      show 144 * c ^ 2 * (Lvu ^ 2 / (Lu * Lv)) = 144 * (c ^ 2 * (Lvu ^ 2 / (Lu * Lv))) by ring])
  rw [mul_add, mul_add (T : ℝ), mul_add S, mul_add (T : ℝ), mul_add S, mul_add (T : ℝ),
    mul_add S] at hscaled
  linarith only [hscaled, hterm0, hterm1, hterm2, hterm3, hterm45]

/-- **Repaired Theorem 1**: Finite-horizon `O(1/√T)` convergence rate
for `DFedAlt` (`useSAM = false`), retaining the non-vanishing `σ_u^2 / (L_u K_u √T)` and
`(σ_u^2 + δ^2) / (L_u T (1 - λ)^2)` stationary-error terms (`06_theory.tex:78`). -/
theorem conver_alt_repaired [NeZero m] {ρ : ℝ} {Ku Kv : ℕ}
    {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ} {Lu Lv Luv Lvu σu σv δ : ℝ}
    {F : (i : Fin m) → U → V i → ℝ} {gradU : (i : Fin m) → U → V i → U}
    {gradV : (i : Fin m) → U → V i → V i} {stocGradU : (i : Fin m) → U → V i → Ωs i → U}
    {stocGradV : (i : Fin m) → U → V i → Ωs i → V i} {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : (i : Fin m) → Measure (Ωs i)} [∀ i, IsProbabilityMeasure (μ i)]
    (hW : IsPaperGossipMatrix G W) (hSmooth : IsPartialSmooth Lu Lv Luv Lvu F gradU gradV)
    (hVar : IsBoundedStocGradVar σu σv gradU gradV stocGradU stocGradV μ)
    (hDiv : IsPartialGradDiversity δ gradU)
    (hGU_sm : ∀ i, StronglyMeasurable (fun p : (U × V i) × Ωs i ↦ stocGradU i p.1.1 p.1.2 p.2))
    (hGV_sm : ∀ i, StronglyMeasurable (fun p : (U × V i) × Ωs i ↦ stocGradV i p.1.1 p.1.2 p.2))
    (u0 : Fin m → U) (hconst : ∀ i j : Fin m, u0 i = u0 j) (v0 : (i : Fin m) → V i)
    {ξ : ∀ idx : ℕ × Bool × ℕ × Fin m, Ω → Ωs idx.2.2.2} (hξ_meas : ∀ idx, Measurable (ξ idx))
    (hξ_map : ∀ idx, P.map (ξ idx) = μ idx.2.2.2) (hξ_indep : iIndepFun ξ P)
    (FStar : ℝ) (hFStar : ∀ (u : U) (v : (i : Fin m) → V i), FStar ≤ avgObj F u v)
    (hKu : 1 ≤ Ku) (hKv : 1 ≤ Kv) (hLu : 0 < Lu) (hLv : 0 < Lv)
    {T : ℕ} (hT : (1 : ℝ) ≤ (1 - spectralMixingParam W) * Real.sqrt T) :
    let ηu :=
      (1 : ℝ) / (48 * (1 + crossSensitivity Lu Lv Luv Lvu)) / (Lu * (Ku : ℝ) * Real.sqrt T)
    let ηv :=
      (1 : ℝ) / (48 * (1 + crossSensitivity Lu Lv Luv Lvu)) / (Lv * (Kv : ℝ) * Real.sqrt T)
    let ΔuBar : ℕ → ℝ := fun t ↦ ∫ ω, ‖avgGradU gradU
      (dfedUBar false ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω)
      (fun j ↦ dfedV false ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) j ω)‖ ^ 2 ∂P
    let Δv : ℕ → ℝ := fun t ↦ (m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω, ‖gradV i
      (dfedU false ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω)
      (dfedV false ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω)‖ ^ 2 ∂P
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ((1 / Lu) * ΔuBar t + (1 / Lv) * Δv t) ≤
      384 * (1 + crossSensitivity Lu Lv Luv Lvu) * (avgObj F (u0 0) v0 - FStar) / Real.sqrt T +
        σv ^ 2 / (Lv * Real.sqrt T) + σu ^ 2 / (Lu * (Ku : ℝ) * Real.sqrt T) +
        (σu ^ 2 + δ ^ 2) / (Lu * (T : ℝ) * (1 - spectralMixingParam W) ^ 2) := by
  intro ηu ηv ΔuBar Δv
  have hrate := dfed_convergence_rate (useSAM := false) (ρ := ρ) hW hSmooth hVar hDiv
    (fun h ↦ by contradiction) hGU_sm hGV_sm u0 hconst v0 hξ_meas hξ_map hξ_indep
    FStar hFStar hKu hKv (fun h ↦ by contradiction) hLu hLv hT
  dsimp only [ηu, ηv, ΔuBar, Δv] at hrate ⊢
  simpa using hrate

/-- **Repaired Theorem 2**: Finite-horizon `O(1/√T)` convergence rate
for `DFedSalt` (`useSAM = true`) under `IsPerSampleUSmooth` and `0 ≤ ρ ≤ R / √T`
(`06_theory.tex:109`). -/
theorem conver_salt_repaired [NeZero m] {ρ R : ℝ} {Ku Kv : ℕ}
    {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ} {Lu Lv Luv Lvu σu σv δ : ℝ}
    {F : (i : Fin m) → U → V i → ℝ} {gradU : (i : Fin m) → U → V i → U}
    {gradV : (i : Fin m) → U → V i → V i} {stocGradU : (i : Fin m) → U → V i → Ωs i → U}
    {stocGradV : (i : Fin m) → U → V i → Ωs i → V i} {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : (i : Fin m) → Measure (Ωs i)} [∀ i, IsProbabilityMeasure (μ i)]
    (hW : IsPaperGossipMatrix G W) (hSmooth : IsPartialSmooth Lu Lv Luv Lvu F gradU gradV)
    (hVar : IsBoundedStocGradVar σu σv gradU gradV stocGradU stocGradV μ)
    (hDiv : IsPartialGradDiversity δ gradU) (hPer : IsPerSampleUSmooth Lu stocGradU)
    (hGU_sm : ∀ i, StronglyMeasurable (fun p : (U × V i) × Ωs i ↦ stocGradU i p.1.1 p.1.2 p.2))
    (hGV_sm : ∀ i, StronglyMeasurable (fun p : (U × V i) × Ωs i ↦ stocGradV i p.1.1 p.1.2 p.2))
    (u0 : Fin m → U) (hconst : ∀ i j : Fin m, u0 i = u0 j) (v0 : (i : Fin m) → V i)
    {ξ : ∀ idx : ℕ × Bool × ℕ × Fin m, Ω → Ωs idx.2.2.2} (hξ_meas : ∀ idx, Measurable (ξ idx))
    (hξ_map : ∀ idx, P.map (ξ idx) = μ idx.2.2.2) (hξ_indep : iIndepFun ξ P)
    (FStar : ℝ) (hFStar : ∀ (u : U) (v : (i : Fin m) → V i), FStar ≤ avgObj F u v)
    (hKu : 1 ≤ Ku) (hKv : 1 ≤ Kv) (hLu : 0 < Lu) (hLv : 0 < Lv) {T : ℕ}
    (hρ_rate : 0 ≤ ρ ∧ ρ ≤ R / Real.sqrt T)
    (hT : (1 : ℝ) ≤ (1 - spectralMixingParam W) * Real.sqrt T) :
    let lam := spectralMixingParam W
    let step := (1 : ℝ) / (48 * (1 + crossSensitivity Lu Lv Luv Lvu))
    let ηu := step / (Lu * (Ku : ℝ) * Real.sqrt T)
    let ηv := step / (Lv * (Kv : ℝ) * Real.sqrt T)
    let ΔuBar : ℕ → ℝ := fun t ↦ ∫ ω, ‖avgGradU gradU
      (dfedUBar true ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω)
      (fun j ↦ dfedV true ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) j ω)‖ ^ 2 ∂P
    let Δv : ℕ → ℝ := fun t ↦ (m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω, ‖gradV i
      (dfedU true ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω)
      (dfedV true ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω)‖ ^ 2 ∂P
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ((1 / Lu) * ΔuBar t + (1 / Lv) * Δv t) ≤
      384 * (1 + crossSensitivity Lu Lv Luv Lvu) * (avgObj F (u0 0) v0 - FStar) / Real.sqrt T +
        σv ^ 2 / (Lv * Real.sqrt T) + σu ^ 2 / (Lu * (Ku : ℝ) * Real.sqrt T) +
        24 * Lu * R ^ 2 / (T : ℝ) +
        (Lu ^ 2 * R ^ 2 / (T : ℝ) + σu ^ 2 + δ ^ 2) / (Lu * (T : ℝ) * (1 - lam) ^ 2) := by
  intro lam step ηu ηv ΔuBar Δv
  have hrate := dfed_convergence_rate (useSAM := true) (ρ := ρ) hW hSmooth hVar hDiv
    (fun _ ↦ hPer) hGU_sm hGV_sm u0 hconst v0 hξ_meas hξ_map hξ_indep
    FStar hFStar hKu hKv (fun _ ↦ hρ_rate.1) hLu hLv hT
  simp only [↓reduceIte] at hrate
  obtain ⟨h1lam_pos, _, hsqrt_sq, hT_pos⟩ := horizon_sqrt_bounds
    (spectralMixingParam_nonneg W) hW.spectralMixingParam_lt_one hT
  have hρ_sq : ρ ^ 2 ≤ R ^ 2 / (T : ℝ) := by
    simpa only [div_pow, hsqrt_sq] using pow_le_pow_left₀ hρ_rate.1 hρ_rate.2 2
  have hsam1 : 24 * (Lu ^ 2 * ρ ^ 2) / Lu ≤ 24 * Lu * R ^ 2 / (T : ℝ) := by
    rw [show 24 * (Lu ^ 2 * ρ ^ 2) / Lu = (24 * Lu) * ρ ^ 2 by field_simp [hLu.ne'],
      show 24 * Lu * R ^ 2 / (T : ℝ) = (24 * Lu) * (R ^ 2 / (T : ℝ)) by ring]
    exact mul_le_mul_of_nonneg_left hρ_sq (by positivity)
  have hsam2 : (Lu ^ 2 * ρ ^ 2 + σu ^ 2 + δ ^ 2) / (Lu * (T : ℝ) * (1 - lam) ^ 2) ≤
      (Lu ^ 2 * R ^ 2 / (T : ℝ) + σu ^ 2 + δ ^ 2) / (Lu * (T : ℝ) * (1 - lam) ^ 2) := by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have h1 : Lu ^ 2 * ρ ^ 2 ≤ Lu ^ 2 * R ^ 2 / (T : ℝ) :=
      (mul_le_mul_of_nonneg_left hρ_sq (sq_nonneg Lu)).trans_eq (by ring)
    linarith only [h1]
  dsimp only [lam, step, ηu, ηv, ΔuBar, Δv] at hrate hsam2 ⊢
  linarith only [hrate, hsam1, hsam2]

end ConvergenceAnalysis

end Papers.arxiv_2305_15157
