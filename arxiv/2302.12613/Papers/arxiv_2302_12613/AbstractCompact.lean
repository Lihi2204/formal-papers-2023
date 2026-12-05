module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao-Qiang Zhao, "The Linear Stability and
   Basic Reproduction Numbers for Autonomous FDEs", arXiv:2302.12613,
   https://arxiv.org/abs/2302.12613. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_12613.AbstractStability
public import PaperLib.Analysis.OperatorSemigroup.Regularity

import TauCeti.Analysis.Normed.Operator.Compact.Basic
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Compactness of the Abstract Autonomous FDE Solution Semigroup for `t > τ`

This module proves Arzelà–Ascoli compactness of the abstract FDE solution semigroup
`abstractFdeSemigroup T_A hτ B t` for `t > τ` when `T_A` is immediately compact, used in Section 3
of Xiao-Qiang Zhao, *The Linear Stability and Basic Reproduction Numbers for Autonomous FDEs*
(`arXiv:2302.12613v1`), under standard Lean axioms.

## Main declarations

* `isCompactOperator_abstractFdeSemigroup_of_gt`: `abstractFdeSemigroup T_A hτ B t` is compact for
  every `t > τ` when `T_A` is immediately compact.

## Source correspondence

* `main.tex`, Section 3 (lines 419–454):
  eventual compactness of the solution semigroup `𝒯(t)` for `t > τ`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped NNReal ENNReal

namespace Papers.arxiv_2302_12613

open scoped Papers.arxiv_2302_12613
open TauCeti TauCeti.Semigroups

section Compactness

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

private lemma integrableOn_duhamel_conv (T_A : StronglyContinuousSemigroup X) {τ : ℝ}
    (hτ : 0 ≤ τ) (B : C(Set.Icc (-τ) 0, X) →L[ℝ] X) (φ : C(Set.Icc (-τ) 0, X)) {s : ℝ} :
    IntegrableOn
      (fun r ↦ T_A.realOperator (s - r)
        (B (clampedHistorySegment τ (abstractFdeSolution T_A hτ B φ)
          ((continuous_abstractFdeSolution T_A hτ B φ).continuousOn (s := Set.Ici (-τ))) r)))
      (Set.Ioc 0 s) volume := by
  have hu := (continuous_abstractFdeSolution T_A hτ B φ).continuousOn (s := Set.Ici (-τ))
  have hf : Continuous (fun r ↦ B (clampedHistorySegment τ _ hu r)) :=
    B.continuous.comp (continuous_clampedHistorySegment hτ hu)
  have hc : ContinuousOn
      (fun r ↦ T_A.realOperator (s - r) (B (clampedHistorySegment τ _ hu r))) (Set.Icc 0 s) :=
    T_A.continuousOn_realOperator_apply (continuous_const.sub continuous_id).continuousOn
      hf.continuousOn
  exact (hc.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self

private lemma norm_abstractFdeSolution_of_norm_le_one (T_A : StronglyContinuousSemigroup X)
    {τ T : ℝ} (hτ : 0 ≤ τ) (hT : 0 ≤ T) (B : C(Set.Icc (-τ) 0, X) →L[ℝ] X)
    {ω M : ℝ} (hb : T_A.HasGrowthBound ω M) {φ : C(Set.Icc (-τ) 0, X)} (hφ : ‖φ‖ ≤ 1) :
    let M₀ : ℝ := M * Real.exp (max ω 0 * T)
    let K : ℝ := M₀ * ‖B‖
    let C₀ : ℝ := M₀ * (1 + K * T * Real.exp (K * T))
    (∀ r ∈ Set.Icc (-τ) T, ‖abstractFdeSolution T_A hτ B φ r‖ ≤ C₀) ∧
      (∀ r ∈ Set.Icc 0 T,
        ‖B (clampedHistorySegment τ (abstractFdeSolution T_A hτ B φ)
          (continuous_abstractFdeSolution T_A hτ B φ).continuousOn r)‖ ≤ ‖B‖ * C₀) := by
  intro M₀ K C₀
  have hM₀_nn : 0 ≤ M₀ := mul_nonneg (zero_le_one.trans hb.one_le) (Real.exp_nonneg _)
  have hK_nn : 0 ≤ K := mul_nonneg hM₀_nn (norm_nonneg B)
  have hC₀_nn : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  have hu_le : ∀ r ∈ Set.Icc (-τ) T, ‖abstractFdeSolution T_A hτ B φ r‖ ≤ C₀ := fun r hr ↦ by
    have h := norm_abstractFdeSolution_le T_A hτ hT B hb φ hr
    exact h.trans (mul_le_of_le_one_right hC₀_nn hφ)
  refine ⟨hu_le, fun r hr ↦ (B.le_opNorm _).trans ?_⟩
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg B)
  refine (ContinuousMap.norm_le _ hC₀_nn).mpr fun θ ↦ ?_
  rw [clampedHistorySegment_apply_of_nonneg _ hr.1]
  exact hu_le (r + θ.1) ⟨by linarith [hr.1, θ.2.1], by linarith [hr.2, θ.2.2]⟩

private lemma exists_eta_equicont_abstractFdeSolution (T_A : StronglyContinuousSemigroup X)
    (hTA_comp : T_A.IsImmediatelyCompact) {τ T s₀ : ℝ} (hτ : 0 ≤ τ)
    (hs₀ : 0 < s₀) (hs₀T : s₀ ≤ T) (B : C(Set.Icc (-τ) 0, X) →L[ℝ] X)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ φ : C(Set.Icc (-τ) 0, X), ‖φ‖ ≤ 1 →
      ∀ s₁ s₂ : ℝ, s₁ ∈ Set.Icc s₀ T → s₂ ∈ Set.Icc s₀ T → s₁ ≤ s₂ → s₂ - s₁ < η →
        ‖abstractFdeSolution T_A hτ B φ s₂ - abstractFdeSolution T_A hτ B φ s₁‖ < ε := by
  have hT_nn : 0 ≤ T := hs₀.le.trans hs₀T
  obtain ⟨ω_A, M_A, hbA⟩ := T_A.existsGrowthBound
  set M₀ : ℝ := M_A * Real.exp (max ω_A 0 * T)
  set K : ℝ := M₀ * ‖B‖
  set C₀ : ℝ := M₀ * (1 + K * T * Real.exp (K * T))
  set C₁ : ℝ := ‖B‖ * C₀
  have hM₀_nn : 0 ≤ M₀ := mul_nonneg (zero_le_one.trans hbA.one_le) (Real.exp_nonneg _)
  have hK_nn : 0 ≤ K := mul_nonneg hM₀_nn (norm_nonneg B)
  have hC₀_nn : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  have hC₁_nn : 0 ≤ C₁ := mul_nonneg (norm_nonneg B) hC₀_nn
  set δ : ℝ := min (s₀ / 2) (ε / (8 * (M₀ * C₁ + 1)))
  have hδ_pos : 0 < δ := lt_min (half_pos hs₀) (by positivity)
  have hδ_le_half : δ ≤ s₀ / 2 := min_le_left _ _
  have hδ_le_eps : δ ≤ ε / (8 * (M₀ * C₁ + 1)) := min_le_right _ _
  have huc : UniformContinuousOn T_A.realOperator (Set.Icc δ T) :=
    isCompact_Icc.uniformContinuousOn_of_continuous
      (hTA_comp.isImmediatelyNormContinuous.continuousOn_Ioi.mono fun r hr ↦ hδ_pos.trans_le hr.1)
  set γ : ℝ := ε / (4 * (T + 1) * (C₁ + 1))
  have hγ_pos : 0 < γ := by positivity
  obtain ⟨η₁, hη₁_pos, hη₁⟩ := Metric.uniformContinuousOn_iff.mp huc γ hγ_pos
  refine ⟨min η₁ δ, lt_min hη₁_pos hδ_pos, fun φ hφ s₁ s₂ hs₁ hs₂ hs₁₂ hs_dist ↦ ?_⟩
  obtain ⟨_, hf_le⟩ := norm_abstractFdeSolution_of_norm_le_one T_A hτ hT_nn B hbA hφ
  obtain ⟨hu_c, _, hu_duh⟩ := isAbstractFdeMildSolution_abstractFdeSolution T_A hτ B φ
  let f : ℝ → X := fun r ↦ B (clampedHistorySegment τ (abstractFdeSolution T_A hτ B φ) hu_c r)
  have h01 : 0 ≤ s₁ - δ := by linarith [hs₁.1]
  have h12 : s₁ - δ ≤ s₁ := by linarith
  have hs₁_nn : 0 ≤ s₁ := hs₀.le.trans hs₁.1
  have hs₂_nn : 0 ≤ s₂ := hs₁_nn.trans hs₁₂
  have hsplit₁ :
      (∫ r in Set.Ioc 0 s₁, T_A.realOperator (s₁ - r) (f r)) =
        (∫ r in Set.Ioc 0 (s₁ - δ), T_A.realOperator (s₁ - r) (f r)) +
          ∫ r in Set.Ioc (s₁ - δ) s₁, T_A.realOperator (s₁ - r) (f r) := by
    rw [← Set.Ioc_union_Ioc_eq_Ioc h01 h12]
    have hint1 := integrableOn_duhamel_conv T_A hτ B φ (s := s₁)
    exact setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hint1.mono_set (Set.Ioc_subset_Ioc_right h12))
      (hint1.mono_set (Set.Ioc_subset_Ioc_left h01))
  have hsplit₂ :
      (∫ r in Set.Ioc 0 s₂, T_A.realOperator (s₂ - r) (f r)) =
        ((∫ r in Set.Ioc 0 (s₁ - δ), T_A.realOperator (s₂ - r) (f r)) +
          ∫ r in Set.Ioc (s₁ - δ) s₁, T_A.realOperator (s₂ - r) (f r)) +
          ∫ r in Set.Ioc s₁ s₂, T_A.realOperator (s₂ - r) (f r) := by
    have hint2 := integrableOn_duhamel_conv T_A hτ B φ (s := s₂)
    have hu1 :
        (∫ r in Set.Ioc 0 s₂, T_A.realOperator (s₂ - r) (f r)) =
          (∫ r in Set.Ioc 0 s₁, T_A.realOperator (s₂ - r) (f r)) +
            ∫ r in Set.Ioc s₁ s₂, T_A.realOperator (s₂ - r) (f r) := by
      rw [← Set.Ioc_union_Ioc_eq_Ioc hs₁_nn hs₁₂]
      exact setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hint2.mono_set (Set.Ioc_subset_Ioc_right hs₁₂))
        (hint2.mono_set (Set.Ioc_subset_Ioc_left hs₁_nn))
    have hu2 :
        (∫ r in Set.Ioc 0 s₁, T_A.realOperator (s₂ - r) (f r)) =
          (∫ r in Set.Ioc 0 (s₁ - δ), T_A.realOperator (s₂ - r) (f r)) +
            ∫ r in Set.Ioc (s₁ - δ) s₁, T_A.realOperator (s₂ - r) (f r) := by
      rw [← Set.Ioc_union_Ioc_eq_Ioc h01 h12]
      have hint21 := hint2.mono_set (Set.Ioc_subset_Ioc_right hs₁₂)
      exact setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hint21.mono_set (Set.Ioc_subset_Ioc_right h12))
        (hint21.mono_set (Set.Ioc_subset_Ioc_left h01))
    rw [hu1, hu2]
  have hint_sub :
      (∫ r in Set.Ioc 0 (s₁ - δ), T_A.realOperator (s₂ - r) (f r)) -
          ∫ r in Set.Ioc 0 (s₁ - δ), T_A.realOperator (s₁ - r) (f r) =
        ∫ r in Set.Ioc 0 (s₁ - δ),
          (T_A.realOperator (s₂ - r) - T_A.realOperator (s₁ - r)) (f r) := by
    have h2' := (integrableOn_duhamel_conv T_A hτ B φ (s := s₂)).mono_set
      (Set.Ioc_subset_Ioc_right (h12.trans hs₁₂))
    have h1' := (integrableOn_duhamel_conv T_A hτ B φ (s := s₁)).mono_set
      (Set.Ioc_subset_Ioc_right h12)
    rw [← integral_sub h2' h1']
    refine setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ ?_
    rw [sub_apply]
  have hdiff_eq :
      abstractFdeSolution T_A hτ B φ s₂ - abstractFdeSolution T_A hτ B φ s₁ =
        (T_A.realOperator s₂ - T_A.realOperator s₁)
            (φ ⟨0, ⟨neg_nonpos.mpr hτ, le_rfl⟩⟩) +
          (∫ r in Set.Ioc 0 (s₁ - δ),
            (T_A.realOperator (s₂ - r) - T_A.realOperator (s₁ - r)) (f r)) +
          (∫ r in Set.Ioc (s₁ - δ) s₁, T_A.realOperator (s₂ - r) (f r)) -
          (∫ r in Set.Ioc (s₁ - δ) s₁, T_A.realOperator (s₁ - r) (f r)) +
          (∫ r in Set.Ioc s₁ s₂, T_A.realOperator (s₂ - r) (f r)) := by
    rw [hu_duh s₂ hs₂_nn, hu_duh s₁ hs₁_nn, T_A.duhamel_apply, T_A.duhamel_apply,
      hsplit₁, hsplit₂, ← hint_sub, sub_apply]
    abel
  have hop_close : ∀ {u v : ℝ}, u ∈ Set.Icc δ T → v ∈ Set.Icc δ T → u ≤ v → v - u < η₁ →
      ‖T_A.realOperator v - T_A.realOperator u‖ < γ := fun {u v} hu hv huv hlt ↦ by
    have hdist : dist v u < η₁ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr huv)]
      exact hlt
    simpa only [dist_eq_norm] using hη₁ v hv u hu hdist
  have hs₁_mem : s₁ ∈ Set.Icc δ T := ⟨by linarith [hs₁.1], hs₁.2⟩
  have hs₂_mem : s₂ ∈ Set.Icc δ T := ⟨by linarith [hs₂.1], hs₂.2⟩
  have hinit_le :
      ‖(T_A.realOperator s₂ - T_A.realOperator s₁)
          (φ ⟨0, ⟨neg_nonpos.mpr hτ, le_rfl⟩⟩)‖ ≤ ε / 4 := by
    have hnorm0 : ‖φ ⟨0, ⟨neg_nonpos.mpr hτ, le_rfl⟩⟩‖ ≤ 1 :=
      (φ.norm_coe_le_norm _).trans hφ
    have hop : ‖T_A.realOperator s₂ - T_A.realOperator s₁‖ < γ :=
      hop_close hs₁_mem hs₂_mem hs₁₂ (hs_dist.trans_le (min_le_left _ _))
    calc ‖(T_A.realOperator s₂ - T_A.realOperator s₁) _‖
        ≤ ‖T_A.realOperator s₂ - T_A.realOperator s₁‖ *
            ‖φ ⟨0, ⟨neg_nonpos.mpr hτ, le_rfl⟩⟩‖ := (T_A.realOperator s₂ - _).le_opNorm _
      _ ≤ γ * 1 := mul_le_mul hop.le hnorm0 (norm_nonneg _) hγ_pos.le
      _ = ε / (4 * (T + 1) * (C₁ + 1)) := mul_one _
      _ ≤ ε / 4 := by
          refine div_le_div_of_nonneg_left hε.le (by positivity) ?_
          have h1 : 1 ≤ T + 1 := by linarith
          have h2 : 1 ≤ C₁ + 1 := by linarith
          calc (4 : ℝ) = 4 * 1 * 1 := by ring
            _ ≤ 4 * (T + 1) * (C₁ + 1) := by gcongr
  have hmain_le :
      ‖∫ r in Set.Ioc 0 (s₁ - δ),
          (T_A.realOperator (s₂ - r) - T_A.realOperator (s₁ - r)) (f r)‖ ≤ ε / 4 := by
    have hbd := norm_setIntegral_le_of_norm_le_const (measure_Ioc_lt_top (μ := volume))
      fun r (hr : r ∈ Set.Ioc 0 (s₁ - δ)) ↦ by
        have hr_T : r ∈ Set.Icc 0 T := ⟨hr.1.le, hr.2.trans (h12.trans hs₁.2)⟩
        have h1m : s₁ - r ∈ Set.Icc δ T := ⟨by linarith [hr.2], by linarith [hr.1, hs₁.2]⟩
        have h2m : s₂ - r ∈ Set.Icc δ T :=
          ⟨by linarith [hr.2, hs₁₂], by linarith [hr.1, hs₂.2]⟩
        have hop : ‖T_A.realOperator (s₂ - r) - T_A.realOperator (s₁ - r)‖ < γ :=
          hop_close h1m h2m (by linarith [hs₁₂])
            (by linarith [hs_dist.trans_le (min_le_left _ _)])
        calc ‖(T_A.realOperator (s₂ - r) - T_A.realOperator (s₁ - r)) (f r)‖
            ≤ ‖T_A.realOperator (s₂ - r) - T_A.realOperator (s₁ - r)‖ * ‖f r‖ :=
              (T_A.realOperator (s₂ - r) - T_A.realOperator (s₁ - r)).le_opNorm _
          _ ≤ γ * C₁ := mul_le_mul hop.le (hf_le r hr_T) (norm_nonneg _) hγ_pos.le
    rw [Real.volume_real_Ioc_of_le h01, sub_zero] at hbd
    refine hbd.trans ?_
    have hs1d : s₁ - δ ≤ T + 1 := by linarith [hs₁.2]
    have hC1 : C₁ ≤ C₁ + 1 := by linarith
    calc γ * C₁ * (s₁ - δ)
        ≤ γ * (C₁ + 1) * (T + 1) := by gcongr
      _ = ε / 4 := by dsimp only [γ]; field_simp
  have hmid_le : ∀ {s : ℝ}, s ∈ Set.Icc s₁ s₂ →
      ‖∫ r in Set.Ioc (s₁ - δ) s₁, T_A.realOperator (s - r) (f r)‖ ≤ ε / 8 := fun {s} hs ↦ by
    have hbd := norm_setIntegral_le_of_norm_le_const (measure_Ioc_lt_top (μ := volume))
      fun r (hr : r ∈ Set.Ioc (s₁ - δ) s₁) ↦ by
        have hr_nn : 0 ≤ r := h01.trans hr.1.le
        have hr_T : r ∈ Set.Icc 0 T := ⟨hr_nn, hr.2.trans hs₁.2⟩
        have hsr_nn : 0 ≤ s - r := by linarith [hr.2, hs.1]
        have hsr_T : s - r ≤ T := by linarith [hs.2, hs₂.2, hr_nn]
        calc ‖T_A.realOperator (s - r) (f r)‖
            ≤ ‖T_A.realOperator (s - r)‖ * ‖f r‖ := (T_A.realOperator (s - r)).le_opNorm _
          _ ≤ M₀ * C₁ := mul_le_mul (hbA.norm_le_mul_exp_max_zero_mul_of_le hsr_nn hsr_T)
              (hf_le r hr_T) (norm_nonneg _) hM₀_nn
    rw [Real.volume_real_Ioc_of_le h12, sub_sub_cancel] at hbd
    refine hbd.trans ?_
    calc M₀ * C₁ * δ ≤ M₀ * C₁ * (ε / (8 * (M₀ * C₁ + 1))) := by gcongr
      _ ≤ (M₀ * C₁ + 1) * (ε / (8 * (M₀ * C₁ + 1))) := by gcongr; linarith
      _ = ε / 8 := by field_simp
  have htail_le : ‖∫ r in Set.Ioc s₁ s₂, T_A.realOperator (s₂ - r) (f r)‖ ≤ ε / 8 := by
    have hbd := norm_setIntegral_le_of_norm_le_const (measure_Ioc_lt_top (μ := volume))
      fun r (hr : r ∈ Set.Ioc s₁ s₂) ↦ by
        have hr_nn : 0 ≤ r := hs₁_nn.trans hr.1.le
        have hr_T : r ∈ Set.Icc 0 T := ⟨hr_nn, hr.2.trans hs₂.2⟩
        have hsr_nn : 0 ≤ s₂ - r := sub_nonneg.mpr hr.2
        have hsr_T : s₂ - r ≤ T := by linarith [hs₂.2, hr_nn]
        calc ‖T_A.realOperator (s₂ - r) (f r)‖
            ≤ ‖T_A.realOperator (s₂ - r)‖ * ‖f r‖ := (T_A.realOperator (s₂ - r)).le_opNorm _
          _ ≤ M₀ * C₁ := mul_le_mul (hbA.norm_le_mul_exp_max_zero_mul_of_le hsr_nn hsr_T)
              (hf_le r hr_T) (norm_nonneg _) hM₀_nn
    rw [Real.volume_real_Ioc_of_le hs₁₂] at hbd
    refine hbd.trans ?_
    have hs_lt_δ : s₂ - s₁ ≤ δ := (hs_dist.trans_le (min_le_right _ _)).le
    calc M₀ * C₁ * (s₂ - s₁) ≤ M₀ * C₁ * δ := by gcongr
      _ ≤ M₀ * C₁ * (ε / (8 * (M₀ * C₁ + 1))) := by gcongr
      _ ≤ (M₀ * C₁ + 1) * (ε / (8 * (M₀ * C₁ + 1))) := by gcongr; linarith
      _ = ε / 8 := by field_simp
  rw [hdiff_eq]
  have hnorm_sum :
      ‖(T_A.realOperator s₂ - T_A.realOperator s₁)
            (φ ⟨0, ⟨neg_nonpos.mpr hτ, le_rfl⟩⟩) +
          (∫ r in Set.Ioc 0 (s₁ - δ),
            (T_A.realOperator (s₂ - r) - T_A.realOperator (s₁ - r)) (f r)) +
          (∫ r in Set.Ioc (s₁ - δ) s₁, T_A.realOperator (s₂ - r) (f r)) -
          (∫ r in Set.Ioc (s₁ - δ) s₁, T_A.realOperator (s₁ - r) (f r)) +
          (∫ r in Set.Ioc s₁ s₂, T_A.realOperator (s₂ - r) (f r))‖ ≤
        ‖(T_A.realOperator s₂ - T_A.realOperator s₁)
            (φ ⟨0, ⟨neg_nonpos.mpr hτ, le_rfl⟩⟩)‖ +
          ‖∫ r in Set.Ioc 0 (s₁ - δ),
            (T_A.realOperator (s₂ - r) - T_A.realOperator (s₁ - r)) (f r)‖ +
          ‖∫ r in Set.Ioc (s₁ - δ) s₁, T_A.realOperator (s₂ - r) (f r)‖ +
          ‖∫ r in Set.Ioc (s₁ - δ) s₁, T_A.realOperator (s₁ - r) (f r)‖ +
          ‖∫ r in Set.Ioc s₁ s₂, T_A.realOperator (s₂ - r) (f r)‖ := by
    have h4 := norm_sub_le
      ((T_A.realOperator s₂ - T_A.realOperator s₁)
          (φ ⟨0, ⟨neg_nonpos.mpr hτ, le_rfl⟩⟩) +
        (∫ r in Set.Ioc 0 (s₁ - δ),
          (T_A.realOperator (s₂ - r) - T_A.realOperator (s₁ - r)) (f r)) +
        (∫ r in Set.Ioc (s₁ - δ) s₁, T_A.realOperator (s₂ - r) (f r)))
      (∫ r in Set.Ioc (s₁ - δ) s₁, T_A.realOperator (s₁ - r) (f r))
    have h3 := norm_add_le
      ((T_A.realOperator s₂ - T_A.realOperator s₁)
          (φ ⟨0, ⟨neg_nonpos.mpr hτ, le_rfl⟩⟩) +
        (∫ r in Set.Ioc 0 (s₁ - δ),
          (T_A.realOperator (s₂ - r) - T_A.realOperator (s₁ - r)) (f r)))
      (∫ r in Set.Ioc (s₁ - δ) s₁, T_A.realOperator (s₂ - r) (f r))
    have h2 := norm_add_le
      ((T_A.realOperator s₂ - T_A.realOperator s₁)
          (φ ⟨0, ⟨neg_nonpos.mpr hτ, le_rfl⟩⟩))
      (∫ r in Set.Ioc 0 (s₁ - δ),
        (T_A.realOperator (s₂ - r) - T_A.realOperator (s₁ - r)) (f r))
    exact (norm_add_le _ _).trans (add_le_add
      (h4.trans (add_le_add (h3.trans (add_le_add h2 le_rfl)) le_rfl)) le_rfl)
  linarith [hnorm_sum, hinit_le, hmain_le,
    hmid_le ⟨hs₁₂, le_rfl⟩, hmid_le ⟨le_rfl, hs₁₂⟩, htail_le]

/-- **Compactness of the abstract FDE solution semigroup for `t > τ`**: if `T_A` is an
immediately compact `C₀`-semigroup on a real Banach space `X` and `B : C([-τ, 0], X) →L[ℝ] X`,
then `abstractFdeSemigroup T_A hτ B t` is a compact operator for every `t > τ`. -/
theorem isCompactOperator_abstractFdeSemigroup_of_gt
    (T_A : StronglyContinuousSemigroup X) (hTA_comp : T_A.IsImmediatelyCompact)
    {τ : ℝ} (hτ : 0 ≤ τ) (B : C(Set.Icc (-τ) 0, X) →L[ℝ] X)
    {t : ℝ≥0} (ht : τ < (t : ℝ)) :
    IsCompactOperator (abstractFdeSemigroup T_A hτ B t :
      C(Set.Icc (-τ) 0, X) → C(Set.Icc (-τ) 0, X)) := by
  let E := C(Set.Icc (-τ) 0, X)
  let T_op : E →L[ℝ] E := abstractFdeSemigroup T_A hτ B t
  let A_set : Set E := ⇑T_op '' Metric.closedBall 0 1
  change IsCompactOperator ⇑(T_op : E →ₗ[ℝ] E)
  rw [isCompactOperator_iff_isCompact_closure_image_closedBall (T_op : E →ₗ[ℝ] E) zero_lt_one]
  change IsCompact (closure A_set)
  refine ArzelaAscoli.isCompact_closure_of_equicontinuous_of_totallyBounded dense_univ ?_ ?_
  · intro θ₁
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    have hs₀ : 0 < (t : ℝ) - τ := sub_pos.mpr ht
    obtain ⟨η, hη_pos, hη⟩ := exists_eta_equicont_abstractFdeSolution T_A hTA_comp hτ hs₀
      (by linarith : (t : ℝ) - τ ≤ (t : ℝ)) B hε
    refine ⟨η, hη_pos, fun θ₂ hdist ⟨_, ⟨φ, hφ, rfl⟩⟩ ↦ ?_⟩
    rw [mem_closedBall_zero_iff] at hφ
    change dist (abstractFdeSolution T_A hτ B φ ((t : ℝ) + θ₁.1))
      (abstractFdeSolution T_A hτ B φ ((t : ℝ) + θ₂.1)) < ε
    rw [dist_eq_norm]
    have hθ_dist : |(θ₁ : ℝ) - (θ₂ : ℝ)| < η := by
      simpa only [Subtype.dist_eq, Real.dist_eq, abs_sub_comm] using hdist
    have hs₁ : (t : ℝ) + (θ₁ : ℝ) ∈ Set.Icc ((t : ℝ) - τ) (t : ℝ) :=
      ⟨by linarith [θ₁.2.1], by linarith [θ₁.2.2]⟩
    have hs₂ : (t : ℝ) + (θ₂ : ℝ) ∈ Set.Icc ((t : ℝ) - τ) (t : ℝ) :=
      ⟨by linarith [θ₂.2.1], by linarith [θ₂.2.2]⟩
    rcases le_total ((t : ℝ) + (θ₁ : ℝ)) ((t : ℝ) + (θ₂ : ℝ)) with hle | hle
    · rw [norm_sub_rev]
      exact hη φ hφ _ _ hs₁ hs₂ hle (by
        have heq : ((t : ℝ) + (θ₂ : ℝ)) - ((t : ℝ) + (θ₁ : ℝ)) = (θ₂ : ℝ) - (θ₁ : ℝ) := by ring
        rw [heq]
        rw [abs_sub_comm] at hθ_dist
        exact (le_abs_self _).trans_lt hθ_dist)
    · exact hη φ hφ _ _ hs₂ hs₁ hle (by
        have heq : ((t : ℝ) + (θ₁ : ℝ)) - ((t : ℝ) + (θ₂ : ℝ)) = (θ₁ : ℝ) - (θ₂ : ℝ) := by ring
        rw [heq]
        exact (le_abs_self _).trans_lt hθ_dist)
  · intro θ _
    rw [Metric.totallyBounded_iff]
    intro ε hε
    set s : ℝ := (t : ℝ) + (θ : ℝ)
    have hs_pos : 0 < s := by linarith [ht, θ.2.1]
    have hs_le : s ≤ (t : ℝ) := by linarith [θ.2.2]
    obtain ⟨ω_A, M_A, hbA⟩ := T_A.existsGrowthBound
    set M₀ : ℝ := M_A * Real.exp (max ω_A 0 * (t : ℝ))
    set K : ℝ := M₀ * ‖B‖
    set C₀ : ℝ := M₀ * (1 + K * (t : ℝ) * Real.exp (K * (t : ℝ)))
    set C₁ : ℝ := ‖B‖ * C₀
    have hM₀_nn : 0 ≤ M₀ := mul_nonneg (zero_le_one.trans hbA.one_le) (Real.exp_nonneg _)
    have hK_nn : 0 ≤ K := mul_nonneg hM₀_nn (norm_nonneg B)
    have hC₀_nn : 0 ≤ C₀ := by dsimp only [C₀]; positivity
    have hC₁_nn : 0 ≤ C₁ := mul_nonneg (norm_nonneg B) hC₀_nn
    set δ : ℝ := min (s / 2) ((ε / 2) / (M₀ * C₁ + 1))
    have hδ_pos : 0 < δ := lt_min (half_pos hs_pos) (by positivity)
    have hδ_lt_s : δ < s := (min_le_left _ _).trans_lt (half_lt_self hs_pos)
    have hδ_le_eps : δ ≤ (ε / 2) / (M₀ * C₁ + 1) := min_le_right _ _
    have hTδ_comp : IsCompactOperator (T_A.realOperator δ : X → X) :=
      StronglyContinuousSemigroup.isImmediatelyCompact_iff_forall_pos.mp hTA_comp δ hδ_pos
    have htb : TotallyBounded (T_A.realOperator δ '' Metric.closedBall 0 C₀) :=
      hTδ_comp.totallyBounded_image_closedBall C₀
    obtain ⟨S_net, hS_fin, hS_cov⟩ := Metric.totallyBounded_iff.mp htb (ε / 2) (half_pos hε)
    refine ⟨S_net, hS_fin, ?_⟩
    rintro x ⟨_, ⟨φ, hφ, rfl⟩, rfl⟩
    rw [mem_closedBall_zero_iff] at hφ
    obtain ⟨hu_le, _⟩ := norm_abstractFdeSolution_of_norm_le_one T_A hτ t.coe_nonneg B hbA hφ
    have hsd_nn : 0 ≤ s - δ := (sub_pos.mpr hδ_lt_s).le
    have hsd_mem : s - δ ∈ Set.Icc (-τ) (t : ℝ) := ⟨by linarith [hτ], by linarith [hs_le]⟩
    have hmem_im : T_A.realOperator δ (abstractFdeSolution T_A hτ B φ (s - δ)) ∈
        T_A.realOperator δ '' Metric.closedBall 0 C₀ :=
      ⟨_, mem_closedBall_zero_iff.mpr (hu_le (s - δ) hsd_mem), rfl⟩
    obtain ⟨y, hy_net, hy_ball⟩ := mem_iUnion₂.mp (hS_cov hmem_im)
    refine mem_iUnion₂.mpr ⟨y, hy_net, ?_⟩
    change dist (abstractFdeSolution T_A hτ B φ s) y < ε
    let hu_cont := (continuous_abstractFdeSolution T_A hτ B φ).continuousOn (s := Set.Ici (-τ))
    let ψ : E := abstractHistorySegment (τ := τ) hu_cont hsd_nn
    have hshift : abstractFdeSolution T_A hτ B φ s =
        abstractFdeSolution T_A hτ B ψ δ := by
      have h := abstractFdeSolution_shift T_A hτ B φ hsd_nn (by linarith [hτ, hδ_pos] : -τ ≤ δ)
      simpa only [sub_add_cancel] using h
    obtain ⟨hψ_cont, _, hψ_duh⟩ := isAbstractFdeMildSolution_abstractFdeSolution T_A hτ B ψ
    have hψ_val : abstractFdeSolution T_A hτ B ψ δ =
        T_A.realOperator δ (abstractFdeSolution T_A hτ B φ (s - δ)) +
          ∫ r in Set.Ioc 0 δ, T_A.realOperator (δ - r)
            (B (clampedHistorySegment τ (abstractFdeSolution T_A hτ B ψ) hψ_cont r)) := by
      rw [hψ_duh δ hδ_pos.le, T_A.duhamel_apply]
      dsimp only [ψ]
      rw [abstractHistorySegment_apply, add_zero]
    have hint_le :
        ‖∫ r in Set.Ioc 0 δ, T_A.realOperator (δ - r)
            (B (clampedHistorySegment τ (abstractFdeSolution T_A hτ B ψ) hψ_cont r))‖ ≤
          ε / 2 := by
      have hbd := norm_setIntegral_le_of_norm_le_const (measure_Ioc_lt_top (μ := volume))
        fun r (hr : r ∈ Set.Ioc 0 δ) ↦ by
          have hB_le :
              ‖B (clampedHistorySegment τ (abstractFdeSolution T_A hτ B ψ) hψ_cont r)‖ ≤ C₁ := by
            refine (B.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg B))
            refine (ContinuousMap.norm_le _ hC₀_nn).mpr fun θ' ↦ ?_
            rw [clampedHistorySegment_apply_of_nonneg _ hr.1.le]
            have hsh := abstractFdeSolution_shift T_A hτ B φ hsd_nn
              (by linarith [hr.1, θ'.2.1] : -τ ≤ r + (θ' : ℝ))
            rw [← hsh]
            exact hu_le ((s - δ) + (r + (θ' : ℝ)))
              ⟨by linarith [hsd_nn, hr.1, θ'.2.1], by linarith [hr.2, θ'.2.2, hs_le]⟩
          have hT_le : ‖T_A.realOperator (δ - r)‖ ≤ M₀ :=
            hbA.norm_le_mul_exp_max_zero_mul_of_le (sub_nonneg.mpr hr.2)
              (by linarith [hr.1, hδ_lt_s, hs_le])
          calc ‖T_A.realOperator (δ - r)
                  (B (clampedHistorySegment τ (abstractFdeSolution T_A hτ B ψ) hψ_cont r))‖
              ≤ ‖T_A.realOperator (δ - r)‖ *
                  ‖B (clampedHistorySegment τ (abstractFdeSolution T_A hτ B ψ) hψ_cont r)‖ :=
                (T_A.realOperator (δ - r)).le_opNorm _
            _ ≤ M₀ * C₁ := mul_le_mul hT_le hB_le (norm_nonneg _) hM₀_nn
      rw [Real.volume_real_Ioc_of_le hδ_pos.le, sub_zero] at hbd
      refine hbd.trans ?_
      calc M₀ * C₁ * δ ≤ M₀ * C₁ * ((ε / 2) / (M₀ * C₁ + 1)) := by gcongr
        _ ≤ (M₀ * C₁ + 1) * ((ε / 2) / (M₀ * C₁ + 1)) := by gcongr; linarith
        _ = ε / 2 := by field_simp
    have hdist_sub :
        dist (abstractFdeSolution T_A hτ B φ s)
          (T_A.realOperator δ (abstractFdeSolution T_A hτ B φ (s - δ))) ≤ ε / 2 := by
      rw [hshift, hψ_val, dist_eq_norm, add_sub_cancel_left]
      exact hint_le
    calc dist (abstractFdeSolution T_A hτ B φ s) y
        ≤ dist (abstractFdeSolution T_A hτ B φ s)
            (T_A.realOperator δ (abstractFdeSolution T_A hτ B φ (s - δ))) +
          dist (T_A.realOperator δ (abstractFdeSolution T_A hτ B φ (s - δ))) y :=
          dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt hdist_sub hy_ball
      _ = ε := add_halves ε

end Compactness

end Papers.arxiv_2302_12613

end
