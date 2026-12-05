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

public import Papers.arxiv_2305_15157.LocalUDriftAlt

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Repaired Lemma 4 (DFedSalt) and Unified Local `u`-Drift Bound

Proves the repaired client-averaged local `u`-iterate drift bound for DFedSalt under
`IsPerSampleUSmooth` and `6 K_u L_u η_u ≤ 1` (repairing the missing `K_u` factor in
`K_u^2 L_u^2 ρ^2`), together with the unified `useSAM : Bool` wrapper.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Finset TauCeti.Probability
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2305_15157

section RepairedLemma4

variable {m : ℕ} {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [MeasurableSpace U] [BorelSpace U]
  {V : Fin m → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  [∀ i, CompleteSpace (V i)] [∀ i, MeasurableSpace (V i)] [∀ i, BorelSpace (V i)]
  {Ωs : Fin m → Type*} [∀ i, MeasurableSpace (Ωs i)] {Ω : Type*} [MeasurableSpace Ω]

private lemma geom_sum_bound_of_exp_seven_sixths {K : ℕ} (hK : 1 ≤ K) :
    ((1 + 7 / (6 * (K : ℝ))) ^ K - 1) / ((1 + 7 / (6 * (K : ℝ))) - 1) ≤ 2 * (K : ℝ) := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hexp1 : 1 + 7 / (6 * (K : ℝ)) ≤ Real.exp (7 / (6 * (K : ℝ))) := by
    simpa [add_comm] using Real.add_one_le_exp (7 / (6 * (K : ℝ)))
  have hpow : (1 + 7 / (6 * (K : ℝ))) ^ K ≤ Real.exp (7 / 6) := by
    have h1 : (1 + 7 / (6 * (K : ℝ))) ^ K ≤ (Real.exp (7 / (6 * (K : ℝ)))) ^ K :=
      pow_le_pow_left₀ (by positivity) hexp1 K
    have h2 : (Real.exp (7 / (6 * (K : ℝ)))) ^ K = Real.exp (7 / 6) := by
      rw [← Real.exp_nat_mul]
      congr 1
      field_simp [hK_pos.ne']
    exact h1.trans_eq h2
  have hexp76_lt : Real.exp (7 / 6) < 33 / 10 := by
    have hlt272 : Real.exp 1 < 2.7183 := Real.exp_one_lt_d9.trans (by norm_num)
    have hpow6 : (Real.exp (7 / 6)) ^ 6 = (Real.exp 1) ^ 7 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      congr 1
      norm_num
    have hlt7 : (Real.exp 1) ^ 7 < (33 / 10 : ℝ) ^ 6 := by
      have h7 : (Real.exp 1) ^ 7 < (2.7183 : ℝ) ^ 7 :=
        pow_lt_pow_left₀ hlt272 (Real.exp_pos 1).le (by norm_num)
      exact h7.trans (by norm_num)
    rw [← hpow6] at hlt7
    exact lt_of_pow_lt_pow_left₀ 6 (by norm_num) hlt7
  have hden : (1 + 7 / (6 * (K : ℝ))) - 1 = 7 / (6 * (K : ℝ)) := by ring
  rw [hden, div_le_iff₀ (by positivity)]
  have hnum : (1 + 7 / (6 * (K : ℝ))) ^ K - 1 ≤ 23 / 10 := by linarith only [hpow, hexp76_lt]
  have hrhs : 2 * (K : ℝ) * (7 / (6 * (K : ℝ))) = 7 / 3 := by
    field_simp [hK_pos.ne']
    ring
  linarith only [hnum, hrhs]

private lemma salt_rate_le {Ku : ℕ} {Lu ηu : ℝ} (hKu2 : 2 ≤ Ku) (hLu : 0 ≤ Lu) (hηu : 0 ≤ ηu)
    (hstep : 6 * (Ku : ℝ) * Lu * ηu ≤ 1) :
    (1 + (6 * (Ku : ℝ) - 1)⁻¹) *
        (1 + (2 * (Ku : ℝ) - 1)⁻¹ + 6 * (Ku : ℝ) * ηu ^ 2 * Lu ^ 2) ≤
      1 + 7 / (6 * (Ku : ℝ)) := by
  have hKu_pos : (0 : ℝ) < Ku := by exact_mod_cast (by omega : 0 < Ku)
  have hKu2r : (2 : ℝ) ≤ Ku := by exact_mod_cast hKu2
  have hc1_le : 1 + (6 * (Ku : ℝ) - 1)⁻¹ ≤ 1 + 1 / (5 * (Ku : ℝ)) := by
    have h5 : 5 * (Ku : ℝ) ≤ 6 * (Ku : ℝ) - 1 := by linarith only [hKu2r]
    have hinv := inv_anti₀ (by positivity : 0 < 5 * (Ku : ℝ)) h5
    linarith only [hinv, show 1 / (5 * (Ku : ℝ)) = (5 * (Ku : ℝ))⁻¹ by rw [one_div]]
  have hc2_le : (2 * (Ku : ℝ) - 1)⁻¹ ≤ 2 / (3 * (Ku : ℝ)) := by
    have h32 : 3 / 2 * (Ku : ℝ) ≤ 2 * (Ku : ℝ) - 1 := by linarith only [hKu2r]
    have hinv := inv_anti₀ (by positivity : 0 < 3 / 2 * (Ku : ℝ)) h32
    have heq : (3 / 2 * (Ku : ℝ))⁻¹ = 2 / (3 * (Ku : ℝ)) := by field_simp [hKu_pos.ne']
    linarith only [hinv, heq]
  have hstep_sq : 6 * (Ku : ℝ) * ηu ^ 2 * Lu ^ 2 ≤ 1 / (6 * (Ku : ℝ)) := by
    have hnn : 0 ≤ 6 * (Ku : ℝ) * Lu * ηu := by positivity
    have hsq : (6 * (Ku : ℝ) * Lu * ηu) ^ 2 ≤ 1 := by nlinarith only [hnn, hstep]
    have hdiv : 6 * (Ku : ℝ) * ηu ^ 2 * Lu ^ 2 =
        (6 * (Ku : ℝ) * Lu * ηu) ^ 2 * (1 / (6 * (Ku : ℝ))) := by
      field_simp [hKu_pos.ne']
    rw [hdiv]
    exact mul_le_of_le_one_left (by positivity) hsq
  have hinner_le : 1 + (2 * (Ku : ℝ) - 1)⁻¹ + 6 * (Ku : ℝ) * ηu ^ 2 * Lu ^ 2 ≤
      1 + 5 / (6 * (Ku : ℝ)) := by
    have heq : 2 / (3 * (Ku : ℝ)) + 1 / (6 * (Ku : ℝ)) = 5 / (6 * (Ku : ℝ)) := by
      field_simp [hKu_pos.ne']
      ring
    linarith only [hc2_le, hstep_sq, heq]
  have hinner_nn : 0 ≤ 1 + (2 * (Ku : ℝ) - 1)⁻¹ + 6 * (Ku : ℝ) * ηu ^ 2 * Lu ^ 2 := by
    have : (1 : ℝ) ≤ 2 * (Ku : ℝ) - 1 := by linarith only [hKu2r]
    positivity
  have hmul := mul_le_mul hc1_le hinner_le hinner_nn (by positivity)
  have hexpand : (1 + 1 / (5 * (Ku : ℝ))) * (1 + 5 / (6 * (Ku : ℝ))) =
      1 + 31 / (30 * (Ku : ℝ)) + 1 / (6 * (Ku : ℝ) ^ 2) := by
    field_simp [hKu_pos.ne']
    ring
  have h3 : 1 / (6 * (Ku : ℝ) ^ 2) ≤ 1 / (12 * (Ku : ℝ)) := by
    refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
    nlinarith only [hKu2r]
  have h4 : 31 / (30 * (Ku : ℝ)) + 1 / (12 * (Ku : ℝ)) = 67 / (60 * (Ku : ℝ)) := by
    field_simp [hKu_pos.ne']
    ring
  have h5 : 67 / (60 * (Ku : ℝ)) ≤ 7 / (6 * (Ku : ℝ)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hKu_pos]
  linarith only [hmul, hexpand, h3, h4, h5]

private lemma salt_bias_le {Ku : ℕ} {ηu Lu ρ σu δ G0 : ℝ}
    (hKu2 : 2 ≤ Ku) (hG0 : 0 ≤ G0) :
    (1 + (6 * (Ku : ℝ) - 1)⁻¹) * (6 * (Ku : ℝ) * ηu ^ 2 * (δ ^ 2 + G0) + ηu ^ 2 * σu ^ 2) +
        6 * (Ku : ℝ) * ηu ^ 2 * Lu ^ 2 * ρ ^ 2 ≤
      8 * (Ku : ℝ) * ηu ^ 2 * (Lu ^ 2 * ρ ^ 2 + σu ^ 2 + δ ^ 2 + G0) := by
  have hKu2r : (2 : ℝ) ≤ Ku := by exact_mod_cast hKu2
  have hKu_pos : (0 : ℝ) < Ku := by linarith only [hKu2r]
  have hc1_le : 1 + (6 * (Ku : ℝ) - 1)⁻¹ ≤ 12 / 11 := by
    have h11 : (11 : ℝ) ≤ 6 * (Ku : ℝ) - 1 := by linarith only [hKu2r]
    have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 11) h11
    linarith only [hinv]
  have hc1_nn : 0 ≤ 1 + (6 * (Ku : ℝ) - 1)⁻¹ := by
    have : (1 : ℝ) ≤ 6 * (Ku : ℝ) - 1 := by linarith only [hKu2r]
    positivity
  have hσ_le : ηu ^ 2 * σu ^ 2 ≤ 6 * (Ku : ℝ) * ηu ^ 2 * σu ^ 2 := by
    have h6 : (1 : ℝ) ≤ 6 * (Ku : ℝ) := by linarith only [hKu2r]
    exact (le_mul_of_one_le_left (by positivity) h6).trans_eq (by ring)
  have hsum1 : 6 * (Ku : ℝ) * ηu ^ 2 * (δ ^ 2 + G0) + ηu ^ 2 * σu ^ 2 ≤
      6 * (Ku : ℝ) * ηu ^ 2 * (σu ^ 2 + δ ^ 2 + G0) := by
    linarith only [hσ_le]
  have h12 : (1 + (6 * (Ku : ℝ) - 1)⁻¹) * (6 * (Ku : ℝ) * ηu ^ 2 * (δ ^ 2 + G0) + ηu ^ 2 * σu ^ 2) ≤
      (12 / 11) * (6 * (Ku : ℝ) * ηu ^ 2 * (σu ^ 2 + δ ^ 2 + G0)) := by
    have ha := mul_le_mul_of_nonneg_left hsum1 hc1_nn
    have hb : 0 ≤ 6 * (Ku : ℝ) * ηu ^ 2 * (σu ^ 2 + δ ^ 2 + G0) := by positivity
    have hc := mul_le_mul_of_nonneg_right hc1_le hb
    exact ha.trans hc
  have h72 : (12 / 11 : ℝ) * (6 * (Ku : ℝ) * ηu ^ 2 * (σu ^ 2 + δ ^ 2 + G0)) ≤
      8 * (Ku : ℝ) * ηu ^ 2 * (σu ^ 2 + δ ^ 2 + G0) := by
    have hnn : 0 ≤ (Ku : ℝ) * ηu ^ 2 * (σu ^ 2 + δ ^ 2 + G0) := by positivity
    nlinarith only [hnn]
  have hrho : 6 * (Ku : ℝ) * ηu ^ 2 * Lu ^ 2 * ρ ^ 2 ≤
      8 * (Ku : ℝ) * ηu ^ 2 * (Lu ^ 2 * ρ ^ 2) := by
    have hnn : 0 ≤ (Ku : ℝ) * ηu ^ 2 * Lu ^ 2 * ρ ^ 2 := by positivity
    nlinarith only [hnn]
  linarith only [h12, h72, hrho]

private lemma salt_sam_step_le {ρ ηu ηv : ℝ} {Ku Kv : ℕ}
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
    (hξ_indep : iIndepFun ξ P) (hKu2 : 2 ≤ Ku) (hρ : 0 ≤ ρ) (t s : ℕ) (i : Fin m) :
    ∫ ω, ‖dfedULocal true ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t (s + 1) i ω -
        dfedU true ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω‖ ^ 2 ∂P ≤
      (1 + (6 * (Ku : ℝ) - 1)⁻¹) * ∫ ω,
          ‖(dfedULocal true ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t s i ω -
              dfedU true ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω) -
            ηu • stocGradU i
              (dfedULocal true ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t s i ω)
              (dfedV true ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i ω)
              (ξ (t, true, s, i) ω)‖ ^ 2 ∂P +
        6 * (Ku : ℝ) * ηu ^ 2 * Lu ^ 2 * ρ ^ 2 := by
  have hc1_pos : (0 : ℝ) < 6 * (Ku : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Ku := by exact_mod_cast hKu2
    linarith only [this]
  have hPer' : (true : Bool) = true → IsPerSampleUSmooth Lu stocGradU := fun _ ↦ hPer
  have hu_L2 := dfedU_memLp (useSAM := true) (ρ := ρ) (ηu := ηu) (ηv := ηv)
    (Ku := Ku) (Kv := Kv) (W := W) hSmooth hVar hPer' hGU_sm hGV_sm u0 v0 hξ_meas hξ_map hξ_indep
    t i
  have huk_L2 := dfedULocal_memLp (useSAM := true) (ρ := ρ) (ηu := ηu) (ηv := ηv)
    (Ku := Ku) (Kv := Kv) (W := W) hSmooth hVar hPer' hGU_sm hGV_sm
    u0 v0 hξ_meas hξ_map hξ_indep t s i
  have huk1_L2 := dfedULocal_memLp (useSAM := true) (ρ := ρ) (ηu := ηu) (ηv := ηv)
    (Ku := Ku) (Kv := Kv) (W := W) hSmooth hVar hPer' hGU_sm hGV_sm
    u0 v0 hξ_meas hξ_map hξ_indep t (s + 1) i
  have hgU_L2 := dfedULocal_stocGradU_memLp (useSAM := true) (ρ := ρ) (ηu := ηu) (ηv := ηv)
    (Ku := Ku) (Kv := Kv) (W := W) hSmooth hVar hPer' hGU_sm hGV_sm
    u0 v0 hξ_meas hξ_map hξ_indep t s i
  have hZ_L2 : MemLp (fun ω ↦
      (dfedULocal true ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t s i ω -
        dfedU true ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω) -
      ηu • stocGradU i
        (dfedULocal true ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t s i ω)
        (dfedV true ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i ω)
        (ξ (t, true, s, i) ω)) 2 P :=
    ((huk_L2.sub hu_L2).sub (hgU_L2.const_smul ηu))
  have hpw : ∀ ω : Ω,
      ‖dfedULocal true ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t (s + 1) i ω -
        dfedU true ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω‖ ^ 2 ≤
      (1 + (6 * (Ku : ℝ) - 1)⁻¹) *
        ‖(dfedULocal true ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t s i ω -
            dfedU true ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω) -
          ηu • stocGradU i
            (dfedULocal true ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t s i ω)
            (dfedV true ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i ω)
            (ξ (t, true, s, i) ω)‖ ^ 2 +
        6 * (Ku : ℝ) * ηu ^ 2 * Lu ^ 2 * ρ ^ 2 := fun ω ↦ by
    rw [dfedULocal_succ, uLocalStep_true]
    set uC := dfedULocal true ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t s i ω
    set u0c := dfedU true ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω
    set vC := dfedV true ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i ω
    set g := stocGradU i uC vC (ξ (t, true, s, i) ω)
    set gs := stocGradU i (uC + samPerturb ρ g) vC (ξ (t, true, s, i) ω)
    have heq : (uC - ηu • gs) - u0c = ((uC - u0c) - ηu • g) - ηu • (gs - g) := by
      rw [smul_sub]
      abel
    rw [heq]
    have hy := norm_sub_sq_le_young ((uC - u0c) - ηu • g) (ηu • (gs - g)) hc1_pos
    have h1c : 1 + (6 * (Ku : ℝ) - 1) = 6 * (Ku : ℝ) := by ring
    have hlip : ‖gs - g‖ ≤ Lu * ρ := by
      have hPer_un := isPerSampleUSmooth_iff.mp hPer
      have h1 := hPer_un.2 i (uC + samPerturb ρ g) uC vC (ξ (t, true, s, i) ω)
      rw [add_sub_cancel_left] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (norm_samPerturb_le hρ _) hPer_un.1)
    have hsd : ‖ηu • (gs - g)‖ ^ 2 ≤ ηu ^ 2 * (Lu * ρ) ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hlip 2) (sq_nonneg ηu)
    rw [h1c] at hy
    have hKu_nn : 0 ≤ 6 * (Ku : ℝ) := by positivity
    nlinarith only [hy, hsd, hKu_nn]
  have hint_l : Integrable (fun ω ↦
      ‖dfedULocal true ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t (s + 1) i ω -
        dfedU true ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω‖ ^ 2) P :=
    (huk1_L2.sub hu_L2).integrable_norm_pow (by norm_num)
  have hint_r : Integrable (fun ω ↦ (1 + (6 * (Ku : ℝ) - 1)⁻¹) *
      ‖(dfedULocal true ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t s i ω -
          dfedU true ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω) -
        ηu • stocGradU i
          (dfedULocal true ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t s i ω)
          (dfedV true ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i ω)
          (ξ (t, true, s, i) ω)‖ ^ 2 +
      6 * (Ku : ℝ) * ηu ^ 2 * Lu ^ 2 * ρ ^ 2) P :=
    ((hZ_L2.integrable_norm_pow (by norm_num)).const_mul _).add (integrable_const _)
  have hm_i := integral_mono hint_l hint_r hpw
  rw [integral_add ((hZ_L2.integrable_norm_pow (by norm_num)).const_mul _) (integrable_const _),
    integral_const_mul, integral_const, probReal_univ, one_smul] at hm_i
  exact hm_i

/-- **Repaired Lemma 4**: Client-averaged local `u`-iterate drift bound
for DFedSalt (`useSAM = true`) across all `k ≤ K_u` under `IsPerSampleUSmooth` and
`6 K_u L_u η_u ≤ 1`. Notice the SAM perturbation term scales as `K_u^2`, repairing the missing
`K_u` factor in `09_appendix.tex:234`. -/
theorem avg_dfedULocal_sub_dfedU_sq_le_salt [NeZero m] {ρ ηu ηv : ℝ} {Ku Kv : ℕ}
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
    (hPer : IsPerSampleUSmooth Lu stocGradU)
    (hGU_sm : ∀ i,
      StronglyMeasurable (fun p : (U × V i) × Ωs i ↦ stocGradU i p.1.1 p.1.2 p.2))
    (hGV_sm : ∀ i,
      StronglyMeasurable (fun p : (U × V i) × Ωs i ↦ stocGradV i p.1.1 p.1.2 p.2))
    (u0 : Fin m → U) (v0 : (i : Fin m) → V i)
    {ξ : ∀ idx : ℕ × Bool × ℕ × Fin m, Ω → Ωs idx.2.2.2}
    (hξ_meas : ∀ idx, Measurable (ξ idx)) (hξ_map : ∀ idx, P.map (ξ idx) = μ idx.2.2.2)
    (hξ_indep : iIndepFun ξ P)
    (hKu : 1 ≤ Ku) (hρ : 0 ≤ ρ) (hηu : 0 ≤ ηu) (hstep : 6 * (Ku : ℝ) * Lu * ηu ≤ 1)
    (t : ℕ) {k : ℕ} (hk : k ≤ Ku) :
    (m : ℝ)⁻¹ * ∑ i : Fin m,
        ∫ ω, ‖dfedULocal true ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i ω -
          dfedU true ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω‖ ^ 2 ∂P ≤
      18 * ηu ^ 2 * (Ku : ℝ) ^ 2 * (Lu ^ 2 * ρ ^ 2 + σu ^ 2 + δ ^ 2 + (m : ℝ)⁻¹ * ∑ i : Fin m,
        ∫ ω, ‖avgGradU gradU (dfedU true ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω)
          (fun j ↦ dfedV true ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) j ω)‖ ^ 2
          ∂P) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hPer' : (true : Bool) = true → IsPerSampleUSmooth Lu stocGradU := fun _ ↦ hPer
  let a : ℕ → ℝ := fun s ↦ (m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω,
    ‖dfedULocal true ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t s i ω -
      dfedU true ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω‖ ^ 2 ∂P
  let G0 : ℝ := (m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω, ‖avgGradU gradU
    (dfedU true ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω)
    (fun j ↦ dfedV true ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) j ω)‖ ^ 2 ∂P
  have hG0_nn : 0 ≤ G0 := mul_nonneg (inv_nonneg.mpr hm_pos.le)
    (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
  by_cases hKu1 : Ku = 1
  · subst hKu1
    have hle1 : k = 0 ∨ k = 1 := by omega
    rcases hle1 with rfl | rfl
    · simp only [dfedULocal_zero, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, integral_zero, Finset.sum_const_zero, mul_zero]
      positivity [hSmooth.nonneg_Lu, hVar.nonneg_u, hDiv.nonneg]
    · have hu_L2 := fun i ↦ dfedU_memLp (useSAM := true) (ρ := ρ) (ηu := ηu) (ηv := ηv)
        (Ku := 1) (Kv := Kv) (W := W) hSmooth hVar hPer' hGU_sm hGV_sm u0 v0 hξ_meas hξ_map
        hξ_indep t i
      have hstep0 : ∀ i : Fin m, ∫ ω,
          ‖dfedULocal true ρ ηu ηv 1 Kv W stocGradU stocGradV u0 v0 ξ t 1 i ω -
            dfedU true ρ ηu ηv 1 Kv W stocGradU stocGradV u0 v0 ξ t i ω‖ ^ 2 ∂P ≤
          2 * ηu ^ 2 * Lu ^ 2 * ρ ^ 2 + 2 * ηu ^ 2 * ∫ ω, ‖gradU i
            (dfedU true ρ ηu ηv 1 Kv W stocGradU stocGradV u0 v0 ξ t i ω)
            (dfedV true ρ ηu ηv 1 Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i ω)‖ ^ 2 ∂P +
            2 * ηu ^ 2 * σu ^ 2 := fun i ↦ by
        have hgU_L2 := dfedULocal_stocGradU_memLp (useSAM := true) (ρ := ρ) (ηu := ηu)
          (ηv := ηv) (Ku := 1) (Kv := Kv) (W := W) hSmooth hVar hPer' hGU_sm hGV_sm
          u0 v0 hξ_meas hξ_map hξ_indep t 0 i
        have huk1_L2 := dfedULocal_memLp (useSAM := true) (ρ := ρ) (ηu := ηu) (ηv := ηv)
          (Ku := 1) (Kv := Kv) (W := W) hSmooth hVar hPer' hGU_sm hGV_sm u0 v0 hξ_meas hξ_map
          hξ_indep t 1 i
        have hpw : ∀ ω : Ω,
            ‖dfedULocal true ρ ηu ηv 1 Kv W stocGradU stocGradV u0 v0 ξ t 1 i ω -
              dfedU true ρ ηu ηv 1 Kv W stocGradU stocGradV u0 v0 ξ t i ω‖ ^ 2 ≤
            2 * ηu ^ 2 * Lu ^ 2 * ρ ^ 2 +
              2 * ‖0 - ηu • stocGradU i
                (dfedU true ρ ηu ηv 1 Kv W stocGradU stocGradV u0 v0 ξ t i ω)
                (dfedV true ρ ηu ηv 1 Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i ω)
                (ξ (t, true, 0, i) ω)‖ ^ 2 := fun ω ↦ by
          rw [dfedULocal_succ, uLocalStep_true, dfedULocal_zero]
          set u0c := dfedU true ρ ηu ηv 1 Kv W stocGradU stocGradV u0 v0 ξ t i ω
          set vC := dfedV true ρ ηu ηv 1 Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i ω
          set g := stocGradU i u0c vC (ξ (t, true, 0, i) ω)
          set gs := stocGradU i (u0c + samPerturb ρ g) vC (ξ (t, true, 0, i) ω)
          have heq : (u0c - ηu • gs) - u0c = -(ηu • (gs - g)) + (-(ηu • g)) := by
            rw [smul_sub]
            abel
          rw [heq]
          have hy := norm_add_sq_le_two (-(ηu • (gs - g))) (-(ηu • g))
          have hlip : ‖gs - g‖ ≤ Lu * ρ := by
            have hPer_un := isPerSampleUSmooth_iff.mp hPer
            have h1 := hPer_un.2 i (u0c + samPerturb ρ g) u0c vC (ξ (t, true, 0, i) ω)
            rw [add_sub_cancel_left] at h1
            exact h1.trans (mul_le_mul_of_nonneg_left (norm_samPerturb_le hρ _) hPer_un.1)
          have h1 : ‖-(ηu • (gs - g))‖ ^ 2 ≤ ηu ^ 2 * (Lu * ρ) ^ 2 := by
            rw [norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hlip 2)
              (sq_nonneg ηu)
          have h2 : ‖-(ηu • g)‖ ^ 2 = ‖0 - ηu • g‖ ^ 2 := by simp
          nlinarith only [hy, h1, h2]
        have hint_l : Integrable (fun ω ↦
            ‖dfedULocal true ρ ηu ηv 1 Kv W stocGradU stocGradV u0 v0 ξ t 1 i ω -
              dfedU true ρ ηu ηv 1 Kv W stocGradU stocGradV u0 v0 ξ t i ω‖ ^ 2) P :=
          (huk1_L2.sub (hu_L2 i)).integrable_norm_pow (by norm_num)
        have hint_r1 : Integrable (fun _ : Ω ↦ 2 * ηu ^ 2 * Lu ^ 2 * ρ ^ 2) P :=
          integrable_const _
        have hgU_L2' : MemLp (fun ω ↦ stocGradU i
            (dfedU true ρ ηu ηv 1 Kv W stocGradU stocGradV u0 v0 ξ t i ω)
            (dfedV true ρ ηu ηv 1 Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i ω)
            (ξ (t, true, 0, i) ω)) 2 P := by
          simpa [dfedULocal_zero] using hgU_L2
        have hint_r2 : Integrable (fun ω ↦ 2 * ‖0 - ηu • stocGradU i
            (dfedU true ρ ηu ηv 1 Kv W stocGradU stocGradV u0 v0 ξ t i ω)
            (dfedV true ρ ηu ηv 1 Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i ω)
            (ξ (t, true, 0, i) ω)‖ ^ 2) P :=
          (((memLp_const (0 : U)).sub (hgU_L2'.const_smul ηu)).integrable_norm_pow
            (by norm_num)).const_mul 2
        have hint_r : Integrable (fun ω ↦ 2 * ηu ^ 2 * Lu ^ 2 * ρ ^ 2 +
            2 * ‖0 - ηu • stocGradU i
              (dfedU true ρ ηu ηv 1 Kv W stocGradU stocGradV u0 v0 ξ t i ω)
              (dfedV true ρ ηu ηv 1 Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i ω)
              (ξ (t, true, 0, i) ω)‖ ^ 2) P := hint_r1.add hint_r2
        have hm_i := integral_mono hint_l hint_r hpw
        rw [integral_add hint_r1 hint_r2, integral_const, probReal_univ, one_smul,
          integral_const_mul] at hm_i
        have hs0 := dfedULocal_clean_step_sq_le (useSAM := true) hSmooth hVar hPer' hGU_sm hGV_sm
          u0 v0 hξ_meas hξ_map hξ_indep t 0 i (ρ := ρ) (ηu := ηu) (ηv := ηv) (Ku := 1) (Kv := Kv)
          (W := W)
        simp only [zero_sub, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          integral_const_mul] at hm_i
        simp only [dfedULocal_zero, sub_self, zero_sub, norm_neg, norm_smul, Real.norm_eq_abs,
          mul_pow, sq_abs, integral_const_mul] at hs0
        linarith only [hm_i, hs0]
      have havg0 := avg_dfedULocal_grad_sq_le (useSAM := true) hSmooth hVar hDiv hPer' hGU_sm hGV_sm
        u0 v0 hξ_meas hξ_map hξ_indep t 0 (ρ := ρ) (ηu := ηu) (ηv := ηv) (Ku := 1) (Kv := Kv)
        (W := W)
      simp only [dfedULocal_zero, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, integral_zero, Finset.sum_const_zero, mul_zero,
        zero_add] at havg0
      have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hstep0 i
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin,
        nsmul_eq_mul, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum] at hsum
      have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hm_pos.le)
      have hrhs_eq : (m : ℝ)⁻¹ * ((m : ℝ) * (2 * ηu ^ 2 * Lu ^ 2 * ρ ^ 2) +
          2 * ηu ^ 2 * ∑ x : Fin m, ∫ ω, ‖gradU x
            (dfedU true ρ ηu ηv 1 Kv W stocGradU stocGradV u0 v0 ξ t x ω)
            (dfedV true ρ ηu ηv 1 Kv W stocGradU stocGradV u0 v0 ξ (t + 1) x ω)‖ ^ 2 ∂P +
          (m : ℝ) * (2 * ηu ^ 2 * σu ^ 2)) =
          2 * ηu ^ 2 * Lu ^ 2 * ρ ^ 2 +
            2 * ηu ^ 2 * ((m : ℝ)⁻¹ * ∑ x : Fin m, ∫ ω, ‖gradU x
              (dfedU true ρ ηu ηv 1 Kv W stocGradU stocGradV u0 v0 ξ t x ω)
              (dfedV true ρ ηu ηv 1 Kv W stocGradU stocGradV u0 v0 ξ (t + 1) x ω)‖ ^ 2 ∂P) +
            2 * ηu ^ 2 * σu ^ 2 := by
        field_simp [hm_pos.ne']
      have havg_mul := mul_le_mul_of_nonneg_left havg0 (by positivity : 0 ≤ 2 * ηu ^ 2)
      have ha1 : a 1 ≤ 2 * ηu ^ 2 * Lu ^ 2 * ρ ^ 2 + 6 * ηu ^ 2 * (δ ^ 2 + G0) +
          2 * ηu ^ 2 * σu ^ 2 := by
        dsimp only [a, G0] at havg_mul ⊢
        linarith only [hmul.trans_eq hrhs_eq, havg_mul]
      have h18_diff : 18 * ηu ^ 2 * (Lu ^ 2 * ρ ^ 2 + σu ^ 2 + δ ^ 2 + G0) -
          (2 * ηu ^ 2 * Lu ^ 2 * ρ ^ 2 + 6 * ηu ^ 2 * (δ ^ 2 + G0) + 2 * ηu ^ 2 * σu ^ 2) =
          16 * (ηu ^ 2 * Lu ^ 2 * ρ ^ 2) + 16 * (ηu ^ 2 * σu ^ 2) + 12 * (ηu ^ 2 * δ ^ 2) +
            12 * (ηu ^ 2 * G0) := by ring
      have hnn1 : 0 ≤ ηu ^ 2 * Lu ^ 2 * ρ ^ 2 := by positivity
      have hnn2 : 0 ≤ ηu ^ 2 * σu ^ 2 := by positivity
      have hnn3 : 0 ≤ ηu ^ 2 * δ ^ 2 := by positivity
      have hnn4 : 0 ≤ ηu ^ 2 * G0 := by positivity
      have h18_pre : 2 * ηu ^ 2 * Lu ^ 2 * ρ ^ 2 + 6 * ηu ^ 2 * (δ ^ 2 + G0) + 2 * ηu ^ 2 * σu ^ 2 ≤
          18 * ηu ^ 2 * (Lu ^ 2 * ρ ^ 2 + σu ^ 2 + δ ^ 2 + G0) := by
        linarith only [h18_diff, hnn1, hnn2, hnn3, hnn4]
      have h18_eq : 18 * ηu ^ 2 * (Lu ^ 2 * ρ ^ 2 + σu ^ 2 + δ ^ 2 + G0) =
          18 * ηu ^ 2 * ((1 : ℕ) : ℝ) ^ 2 * (Lu ^ 2 * ρ ^ 2 + σu ^ 2 + δ ^ 2 + G0) := by norm_num
      exact (ha1.trans h18_pre).trans_eq h18_eq
  · have hKu2 : 2 ≤ Ku := by omega
    have hKu_pos : (0 : ℝ) < Ku := Nat.cast_pos.mpr hKu
    have ha0 : a 0 = 0 := by simp [a, dfedULocal_zero]
    let r : ℝ := 1 + 7 / (6 * (Ku : ℝ))
    let B : ℝ := 8 * (Ku : ℝ) * ηu ^ 2 * (Lu ^ 2 * ρ ^ 2 + σu ^ 2 + δ ^ 2 + G0)
    have hr_le := salt_rate_le hKu2 hSmooth.nonneg_Lu hηu hstep
    have hB_le := salt_bias_le (Ku := Ku) (ηu := ηu) (Lu := Lu) (ρ := ρ) (σu := σu) (δ := δ)
      hKu2 hG0_nn
    have hc1_nn : 0 ≤ 1 + (6 * (Ku : ℝ) - 1)⁻¹ := by
      have : (0 : ℝ) ≤ 6 * (Ku : ℝ) - 1 := by
        linarith only [show (2 : ℝ) ≤ Ku by exact_mod_cast hKu2]
      positivity
    have hstep_rec : ∀ s, a (s + 1) ≤ r * a s + B := fun s ↦ by
      have hcomb_i : ∀ i : Fin m, ∫ ω,
          ‖dfedULocal true ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t (s + 1) i ω -
            dfedU true ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω‖ ^ 2 ∂P ≤
          (1 + (6 * (Ku : ℝ) - 1)⁻¹) *
            ((1 + (2 * (Ku : ℝ) - 1)⁻¹) * ∫ ω,
              ‖dfedULocal true ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t s i ω -
                dfedU true ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω‖ ^ 2 ∂P +
              2 * (Ku : ℝ) * ηu ^ 2 * ∫ ω, ‖gradU i
                (dfedULocal true ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t s i ω)
                (dfedV true ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i ω)‖ ^ 2 ∂P +
              ηu ^ 2 * σu ^ 2) +
            6 * (Ku : ℝ) * ηu ^ 2 * Lu ^ 2 * ρ ^ 2 := fun i ↦ by
        have h1 := salt_sam_step_le hSmooth hVar hPer hGU_sm hGV_sm u0 v0 hξ_meas hξ_map hξ_indep
          hKu2 hρ t s i (ηu := ηu) (ηv := ηv) (Kv := Kv) (W := W)
        have h2 := dfedULocal_clean_step_sq_le (useSAM := true) hSmooth hVar hPer' hGU_sm hGV_sm
          u0 v0 hξ_meas hξ_map hξ_indep t s i (ρ := ρ) (ηu := ηu) (ηv := ηv) (Ku := Ku) (Kv := Kv)
          (W := W)
        have h3 := dfedULocal_clean_grad_young_le (useSAM := true) hSmooth hVar hPer' hGU_sm hGV_sm
          u0 v0 hξ_meas hξ_map hξ_indep hKu2 t s i (ρ := ρ) (ηu := ηu) (ηv := ηv) (Ku := Ku)
          (Kv := Kv) (W := W)
        have hA := add_le_add h3 (le_refl (ηu ^ 2 * σu ^ 2))
        exact h1.trans (add_le_add (mul_le_mul_of_nonneg_left (h2.trans hA) hc1_nn) le_rfl)
      have hsum_all := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hcomb_i i
      have hmul_all := mul_le_mul_of_nonneg_left hsum_all (inv_nonneg.mpr hm_pos.le)
      have havg_sum : (m : ℝ)⁻¹ * ∑ i : Fin m,
          ((1 + (6 * (Ku : ℝ) - 1)⁻¹) *
            ((1 + (2 * (Ku : ℝ) - 1)⁻¹) * ∫ ω,
              ‖dfedULocal true ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t s i ω -
                dfedU true ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω‖ ^ 2 ∂P +
              2 * (Ku : ℝ) * ηu ^ 2 * ∫ ω, ‖gradU i
                (dfedULocal true ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t s i ω)
                (dfedV true ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i ω)‖ ^ 2 ∂P +
              ηu ^ 2 * σu ^ 2) +
            6 * (Ku : ℝ) * ηu ^ 2 * Lu ^ 2 * ρ ^ 2) =
          (1 + (6 * (Ku : ℝ) - 1)⁻¹) *
            ((1 + (2 * (Ku : ℝ) - 1)⁻¹) * a s +
              2 * (Ku : ℝ) * ηu ^ 2 * ((m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω, ‖gradU i
                (dfedULocal true ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t s i ω)
                (dfedV true ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i ω)‖ ^ 2 ∂P) +
              ηu ^ 2 * σu ^ 2) +
            6 * (Ku : ℝ) * ηu ^ 2 * Lu ^ 2 * ρ ^ 2 := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin,
          nsmul_eq_mul]
        dsimp only [a]
        field_simp [hm_pos.ne']
      have hlin := hmul_all.trans_eq havg_sum
      have hgrad_avg := avg_dfedULocal_grad_sq_le (useSAM := true) hSmooth hVar hDiv hPer' hGU_sm
        hGV_sm u0 v0 hξ_meas hξ_map hξ_indep t s (ρ := ρ) (ηu := ηu) (ηv := ηv) (Ku := Ku)
        (Kv := Kv) (W := W)
      have hgrad_mul := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hgrad_avg (by positivity : 0 ≤ 2 * (Ku : ℝ) * ηu ^ 2)) hc1_nn
      have ha_nn : 0 ≤ a s := mul_nonneg (inv_nonneg.mpr hm_pos.le)
        (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      have hr_mul := mul_le_mul_of_nonneg_right hr_le ha_nn
      have hsplit : a (s + 1) ≤ (1 + (6 * (Ku : ℝ) - 1)⁻¹) *
          ((1 + (2 * (Ku : ℝ) - 1)⁻¹ + 6 * (Ku : ℝ) * ηu ^ 2 * Lu ^ 2) * a s +
            6 * (Ku : ℝ) * ηu ^ 2 * (δ ^ 2 + G0) + ηu ^ 2 * σu ^ 2) +
          6 * (Ku : ℝ) * ηu ^ 2 * Lu ^ 2 * ρ ^ 2 := by
        dsimp only [a, G0] at hlin hgrad_mul ⊢
        nlinarith only [hlin, hgrad_mul]
      have hdist : (1 + (6 * (Ku : ℝ) - 1)⁻¹) *
          ((1 + (2 * (Ku : ℝ) - 1)⁻¹ + 6 * (Ku : ℝ) * ηu ^ 2 * Lu ^ 2) * a s +
            6 * (Ku : ℝ) * ηu ^ 2 * (δ ^ 2 + G0) + ηu ^ 2 * σu ^ 2) +
          6 * (Ku : ℝ) * ηu ^ 2 * Lu ^ 2 * ρ ^ 2 =
          ((1 + (6 * (Ku : ℝ) - 1)⁻¹) *
            (1 + (2 * (Ku : ℝ) - 1)⁻¹ + 6 * (Ku : ℝ) * ηu ^ 2 * Lu ^ 2)) * a s +
            ((1 + (6 * (Ku : ℝ) - 1)⁻¹) *
              (6 * (Ku : ℝ) * ηu ^ 2 * (δ ^ 2 + G0) + ηu ^ 2 * σu ^ 2) +
              6 * (Ku : ℝ) * ηu ^ 2 * Lu ^ 2 * ρ ^ 2) := by
        ring
      dsimp only [r, B] at hr_mul hB_le ⊢
      linarith only [hsplit, hdist, hr_mul, hB_le]
    have hr1 : 1 < r := by
      dsimp only [r]
      linarith only [show (0 : ℝ) < 7 / (6 * (Ku : ℝ)) by positivity]
    have hB0 : 0 ≤ B := by
      dsimp only [B]
      positivity [hSmooth.nonneg_Lu, hVar.nonneg_u, hDiv.nonneg]
    have hrec := (linear_recurrence_le hr1 ha0 hstep_rec k).trans
      (geom_sum_mono_of_le hr1 hB0 hk)
    have hgeom := mul_le_mul_of_nonneg_right (geom_sum_bound_of_exp_seven_sixths hKu) hB0
    have h16_18 : 2 * (Ku : ℝ) * B ≤
        18 * ηu ^ 2 * (Ku : ℝ) ^ 2 * (Lu ^ 2 * ρ ^ 2 + σu ^ 2 + δ ^ 2 + G0) := by
      dsimp only [B]
      have hdiff : 18 * ηu ^ 2 * (Ku : ℝ) ^ 2 * (Lu ^ 2 * ρ ^ 2 + σu ^ 2 + δ ^ 2 + G0) -
          2 * (Ku : ℝ) * (8 * (Ku : ℝ) * ηu ^ 2 * (Lu ^ 2 * ρ ^ 2 + σu ^ 2 + δ ^ 2 + G0)) =
          2 * ((Ku : ℝ) ^ 2 * ηu ^ 2 * (Lu ^ 2 * ρ ^ 2 + σu ^ 2 + δ ^ 2 + G0)) := by ring
      have hnn : 0 ≤ (Ku : ℝ) ^ 2 * ηu ^ 2 * (Lu ^ 2 * ρ ^ 2 + σu ^ 2 + δ ^ 2 + G0) := by
        positivity [hG0_nn]
      linarith only [hdiff, hnn]
    exact (hrec.trans hgeom).trans h16_18

/-- Unified client-averaged local `u`-iterate drift bound covering both `DFedAlt`
(`useSAM = false`) and `DFedSalt` (`useSAM = true`). -/
theorem avg_dfedULocal_sub_dfedU_sq_le [NeZero m] {useSAM : Bool} {ρ ηu ηv : ℝ} {Ku Kv : ℕ}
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
    (hξ_indep : iIndepFun ξ P)
    (hKu : 1 ≤ Ku) (hρ : useSAM = true → 0 ≤ ρ) (hηu : 0 ≤ ηu)
    (hstep : 6 * (Ku : ℝ) * Lu * ηu ≤ 1)
    (t : ℕ) {k : ℕ} (hk : k ≤ Ku) :
    (m : ℝ)⁻¹ * ∑ i : Fin m,
        ∫ ω, ‖dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i ω -
          dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω‖ ^ 2 ∂P ≤
      18 * ηu ^ 2 * (Ku : ℝ) ^ 2 *
        ((if useSAM then Lu ^ 2 * ρ ^ 2 else 0) + σu ^ 2 + δ ^ 2 +
          (m : ℝ)⁻¹ * ∑ i : Fin m,
            ∫ ω, ‖avgGradU gradU (dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω)
              (fun j ↦ dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) j ω)‖ ^ 2
              ∂P) := by
  cases useSAM
  · have h4 : 4 * (Ku : ℝ) * Lu * ηu ≤ 1 := by
      have : 0 ≤ (Ku : ℝ) * Lu * ηu := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hSmooth.nonneg_Lu)
        hηu
      linarith only [hstep, this]
    simpa using avg_dfedULocal_sub_dfedU_sq_le_alt hSmooth hVar hDiv hGU_sm hGV_sm u0 v0
      hξ_meas hξ_map hξ_indep hKu hηu h4 t hk
  · simpa using avg_dfedULocal_sub_dfedU_sq_le_salt hSmooth hVar hDiv (hPer rfl) hGU_sm hGV_sm
      u0 v0 hξ_meas hξ_map hξ_indep hKu (hρ rfl) hηu hstep t hk

end RepairedLemma4

end Papers.arxiv_2305_15157
