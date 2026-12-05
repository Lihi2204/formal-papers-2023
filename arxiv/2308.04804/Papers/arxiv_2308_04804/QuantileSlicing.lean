

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yevgeniia Yevgenieva, Alexander Zuyev,
   Peter Benner, Andreas Seidel-Morgenstern, "Periodic optimal control of a plug flow reactor
   model with an isoperimetric constraint", arXiv:2308.04804v1, https://arxiv.org/abs/2308.04804v1,
   DOI: https://doi.org/10.1007/s10957-024-02439-w. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.Order.IntermediateValue

/-!
# Atomless Quantile Slicing on `[0, τ)` for Plug Flow Reactor Control

Proves unweighted and positively weighted atomless quantile-slicing partition theorems on `[0, τ)`
via measure continuity on sublevel/superlevel sets and the intermediate value theorem for the
cumulative density along any residual flat level set.

## Main declarations

* `PlugFlowReactor.exists_weighted_quantile_partition_Ico`: partitions `[0, τ)` into measurable
  `APlus ⊔ AMinus` separated a.e. by an interior threshold `cTilde ∈ (cMin, cMax)` with prescribed
  `w`-weighted integral `∫_{APlus} w = (∫_{[0, τ)} (c - cMin) * w) / (cMax - cMin)`.
* `PlugFlowReactor.exists_quantile_partition_Ico`: unweighted (`w ≡ 1`) specialization matching
  the single-input level-set partition of Lemma `\ref{lem2}`.

## Source correspondence

Supports Lemma `\ref{lem2}` and the weighted quantile repair of Lemma `\ref{lem3.5}` in
`main.tex` (`arXiv:2308.04804`).

-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology Interval ENNReal

namespace Papers.arxiv_2308_04804.PlugFlowReactor

section WeightedQuantileSlicing

/-- Atomless weighted quantile slicing on `[0, τ)`: given bounded measurable `c ∈ [cMin, cMax]` and
positive weight `w ∈ [wMin, wMax]` on `[0, τ)` (`wMin > 0`), there exist an interior threshold
`cTilde ∈ (cMin, cMax)` and a measurable partition `APlus ⊔ AMinus = [0, τ)` such that
`cTilde ≤ c` a.e. on `APlus`, `c ≤ cTilde` a.e. on `AMinus`, and
`∫ t in APlus, w t = (∫ t in Ico 0 τ, (c t - cMin) * w t) / (cMax - cMin)`. -/
theorem exists_weighted_quantile_partition_Ico {τ cMin cMax wMin wMax : ℝ} {c w : ℝ → ℝ}
    (hτ : 0 < τ) (hcMinMax : cMin < cMax) (hwMin : 0 < wMin)
    (hc_meas : AEStronglyMeasurable c (volume.restrict (Ico 0 τ)))
    (hw_meas : AEStronglyMeasurable w (volume.restrict (Ico 0 τ)))
    (hc_bounds : ∀ᵐ t ∂volume.restrict (Ico 0 τ), c t ∈ Icc cMin cMax)
    (hw_bounds : ∀ᵐ t ∂volume.restrict (Ico 0 τ), w t ∈ Icc wMin wMax) :
    ∃ (cTilde : ℝ) (APlus AMinus : Set ℝ),
      cTilde ∈ Ioo cMin cMax ∧
      MeasurableSet APlus ∧ MeasurableSet AMinus ∧
      APlus ⊆ Ico 0 τ ∧ AMinus ⊆ Ico 0 τ ∧
      Disjoint APlus AMinus ∧ APlus ∪ AMinus = Ico 0 τ ∧
      (∀ᵐ t ∂volume.restrict APlus, cTilde ≤ c t) ∧
      (∀ᵐ t ∂volume.restrict AMinus, c t ≤ cTilde) ∧
      ∫ t in APlus, w t = (∫ t in Ico 0 τ, (c t - cMin) * w t) / (cMax - cMin) := by
  have hwMinMax : wMin ≤ wMax := by
    have hpos_vol : volume (Ico 0 τ) ≠ 0 := by
      rw [Real.volume_Ico, sub_zero]
      exact (ENNReal.ofReal_pos.2 hτ).ne'
    have hnonempty : (Ico 0 τ ∩ {t | w t ∈ Icc wMin wMax}).Nonempty := by
      by_contra hempty
      rw [not_nonempty_iff_eq_empty] at hempty
      have hzero : volume.restrict (Ico 0 τ) {t | w t ∉ Icc wMin wMax} = 0 := ae_iff.1 hw_bounds
      have hfull : Ico 0 τ ⊆ {t | w t ∉ Icc wMin wMax} := fun t ht hw_in ↦
        (Set.eq_empty_iff_forall_notMem.1 hempty t) ⟨ht, hw_in⟩
      have hvol0 : volume (Ico 0 τ) = 0 := by
        have hmon := measure_mono_null hfull hzero
        rwa [Measure.restrict_apply measurableSet_Ico, inter_self] at hmon
      exact hpos_vol hvol0
    obtain ⟨t₀, _, ht₀⟩ := hnonempty
    exact ht₀.1.trans ht₀.2
  have hcMinMax_le : cMin ≤ cMax := hcMinMax.le
  let c' : ℝ → ℝ := fun t ↦ max cMin (min cMax (hc_meas.mk c t))
  let w' : ℝ → ℝ := fun t ↦ max wMin (min wMax (hw_meas.mk w t))
  have hc'_meas : Measurable c' :=
    measurable_const.max (measurable_const.min hc_meas.stronglyMeasurable_mk.measurable)
  have hw'_meas : Measurable w' :=
    measurable_const.max (measurable_const.min hw_meas.stronglyMeasurable_mk.measurable)
  have hc'_bounds : ∀ t, c' t ∈ Icc cMin cMax := fun t ↦
    ⟨le_max_left _ _, max_le hcMinMax_le (min_le_left _ _)⟩
  have hw'_bounds : ∀ t, w' t ∈ Icc wMin wMax := fun t ↦
    ⟨le_max_left _ _, max_le hwMinMax (min_le_left _ _)⟩
  have hc_ae : c =ᵐ[volume.restrict (Ico 0 τ)] c' := by
    filter_upwards [hc_meas.ae_eq_mk, hc_bounds] with t ht hbt
    rw [ht] at hbt ⊢
    simp only [c', min_eq_right hbt.2, max_eq_right hbt.1]
  have hw_ae : w =ᵐ[volume.restrict (Ico 0 τ)] w' := by
    filter_upwards [hw_meas.ae_eq_mk, hw_bounds] with t ht hbt
    rw [ht] at hbt ⊢
    simp only [w', min_eq_right hbt.2, max_eq_right hbt.1]
  have hIco_fin : volume (Ico 0 τ) < ⊤ := measure_Ico_lt_top
  have hw'_int_on : ∀ {S : Set ℝ}, S ⊆ Ico 0 τ → IntegrableOn w' S volume := fun hS ↦
    IntegrableOn.of_bound (measure_mono hS |>.trans_lt hIco_fin) hw'_meas.aestronglyMeasurable wMax
      (ae_of_all _ fun t ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (hwMin.trans_le (hw'_bounds t).1)]
        exact (hw'_bounds t).2)
  have hw_eq_on : ∀ {S : Set ℝ}, MeasurableSet S → S ⊆ Ico 0 τ →
      ∫ t in S, w t = ∫ t in S, w' t := fun hS hS_sub ↦
    setIntegral_congr_ae hS
      (((ae_restrict_iff' measurableSet_Ico).1 hw_ae).mono fun _ ht hts ↦ ht (hS_sub hts))
  let M_tot : ℝ := ∫ t in Ico 0 τ, w t
  let M_target : ℝ := (∫ t in Ico 0 τ, (c t - cMin) * w t) / (cMax - cMin)
  have hM_tot_eq : M_tot = ∫ t in Ico 0 τ, w' t :=
    hw_eq_on measurableSet_Ico Subset.rfl
  have hM_target_num_eq : ∫ t in Ico 0 τ, (c t - cMin) * w t =
      ∫ t in Ico 0 τ, (c' t - cMin) * w' t := by
    refine setIntegral_congr_ae measurableSet_Ico ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ico).1 hc_ae,
      (ae_restrict_iff' measurableSet_Ico).1 hw_ae] with t htc htw ht
    rw [htc ht, htw ht]
  have hM_target_eq : M_target = (∫ t in Ico 0 τ, (c' t - cMin) * w' t) / (cMax - cMin) := by
    simp only [M_target, hM_target_num_eq]
  have hcw'_int : IntegrableOn (fun t ↦ (c' t - cMin) * w' t) (Ico 0 τ) volume := by
    refine IntegrableOn.of_bound hIco_fin
      (((hc'_meas.sub measurable_const).mul hw'_meas).aestronglyMeasurable)
      ((cMax - cMin) * wMax) (ae_of_all _ fun t ↦ ?_)
    have hc0 : 0 ≤ c' t - cMin := sub_nonneg.2 (hc'_bounds t).1
    have hw0 : 0 ≤ w' t := (hwMin.trans_le (hw'_bounds t).1).le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hc0 hw0)]
    exact mul_le_mul (sub_le_sub_right (hc'_bounds t).2 cMin) (hw'_bounds t).2 hw0
      (sub_nonneg.2 hcMinMax_le)
  have hM_bounds : 0 ≤ M_target ∧ M_target ≤ M_tot := by
    have hba : 0 < cMax - cMin := sub_pos.2 hcMinMax
    rw [hM_target_eq, hM_tot_eq]
    constructor
    · refine div_nonneg (setIntegral_nonneg measurableSet_Ico fun t _ ↦ ?_) hba.le
      exact mul_nonneg (sub_nonneg.2 (hc'_bounds t).1) (hwMin.trans_le (hw'_bounds t).1).le
    · rw [div_le_iff₀ hba]
      have hmul : (∫ t in Ico 0 τ, w' t) * (cMax - cMin) =
          ∫ t in Ico 0 τ, (cMax - cMin) * w' t := by
        rw [mul_comm, ← integral_const_mul]
      rw [hmul]
      refine setIntegral_mono_on hcw'_int ((hw'_int_on Subset.rfl).const_mul (cMax - cMin))
        measurableSet_Ico fun t _ ↦ ?_
      exact mul_le_mul_of_nonneg_right (sub_le_sub_right (hc'_bounds t).2 cMin)
        (hwMin.trans_le (hw'_bounds t).1).le
  let ν : Measure ℝ := (volume.restrict (Ico 0 τ)).withDensity (fun t ↦ ENNReal.ofReal (w' t))
  have hν_fin : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    calc ∫⁻ t in Ico 0 τ, ENNReal.ofReal (w' t)
        ≤ ∫⁻ _ in Ico 0 τ, ENNReal.ofReal wMax :=
          lintegral_mono fun t ↦ ENNReal.ofReal_le_ofReal (hw'_bounds t).2
      _ = ENNReal.ofReal wMax * volume (Ico 0 τ) := by rw [setLIntegral_const]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hIco_fin
  have hν_toReal : ∀ {S : Set ℝ}, MeasurableSet S → S ⊆ Ico 0 τ →
      (ν S).toReal = ∫ t in S, w' t := by
    intro S hS hS_sub
    have hofReal : ∫⁻ t in S, ENNReal.ofReal (w' t) = ENNReal.ofReal (∫ t in S, w' t) :=
      (ofReal_integral_eq_lintegral_ofReal (hw'_int_on hS_sub)
        (ae_of_all _ fun t ↦ (hwMin.trans_le (hw'_bounds t).1).le)).symm
    have hνS : ν S = ENNReal.ofReal (∫ t in S, w' t) := by
      dsimp only [ν]
      rw [withDensity_apply _ hS, Measure.restrict_restrict hS, inter_eq_left.2 hS_sub, hofReal]
    rw [hνS, ENNReal.toReal_ofReal (setIntegral_nonneg hS fun t _ ↦
      (hwMin.trans_le (hw'_bounds t).1).le)]
  let mid : ℝ := (cMin + cMax) / 2
  have hmid_mem : mid ∈ Ioo cMin cMax :=
    ⟨by dsimp only [mid]; linarith, by dsimp only [mid]; linarith⟩
  by_cases hM0 : M_target = 0
  · refine ⟨mid, ∅, Ico 0 τ, hmid_mem, MeasurableSet.empty, measurableSet_Ico,
      empty_subset _, Subset.rfl, empty_disjoint _, empty_union _, ?_, ?_, ?_⟩
    · simp
    · have hzero : ∫ t in Ico 0 τ, (c' t - cMin) * w' t = 0 := by
        have hmul := congrArg (· * (cMax - cMin)) hM0
        rw [hM_target_eq, div_mul_cancel₀ _ (sub_ne_zero.2 hcMinMax.ne'), zero_mul] at hmul
        exact hmul
      have hae0 : ∀ᵐ t ∂volume.restrict (Ico 0 τ), (c' t - cMin) * w' t = 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun t ↦
          mul_nonneg (sub_nonneg.2 (hc'_bounds t).1) (hwMin.trans_le (hw'_bounds t).1).le)
          hcw'_int).1 hzero
      filter_upwards [hae0, hc_ae] with t hte hce
      rcases mul_eq_zero.1 hte with hc_eq | hw_eq
      · rw [hce, sub_eq_zero.1 hc_eq]
        exact hmid_mem.1.le
      · exact False.elim ((hwMin.trans_le (hw'_bounds t).1).ne' hw_eq)
    · simpa [M_target] using hM0.symm
  · by_cases hMtot : M_target = M_tot
    · refine ⟨mid, Ico 0 τ, ∅, hmid_mem, measurableSet_Ico, MeasurableSet.empty,
        Subset.rfl, empty_subset _, disjoint_empty _, union_empty _, ?_, ?_, ?_⟩
      · have hdiff_zero : ∫ t in Ico 0 τ, (cMax - c' t) * w' t = 0 := by
          have hsub : ∫ t in Ico 0 τ, (cMax - c' t) * w' t =
              (cMax - cMin) * M_tot - (cMax - cMin) * M_target := by
            rw [hM_tot_eq, hM_target_eq, mul_div_cancel₀ _ (sub_ne_zero.2 hcMinMax.ne'),
              ← integral_const_mul, ← integral_sub ((hw'_int_on Subset.rfl).const_mul _) hcw'_int]
            refine setIntegral_congr_fun measurableSet_Ico fun t _ ↦ ?_
            ring
          rw [hsub, hMtot, sub_self]
        have hint_diff : IntegrableOn (fun t ↦ (cMax - c' t) * w' t) (Ico 0 τ) volume :=
          IntegrableOn.congr_fun
            (((hw'_int_on Subset.rfl).const_mul (cMax - cMin)).sub hcw'_int)
            (fun t _ ↦ by simp only [Pi.sub_apply]; ring) measurableSet_Ico
        have hae0 : ∀ᵐ t ∂volume.restrict (Ico 0 τ), (cMax - c' t) * w' t = 0 :=
          (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun t ↦
            mul_nonneg (sub_nonneg.2 (hc'_bounds t).2) (hwMin.trans_le (hw'_bounds t).1).le)
            hint_diff).1 hdiff_zero
        filter_upwards [hae0, hc_ae] with t hte hce
        rcases mul_eq_zero.1 hte with hc_eq | hw_eq
        · rw [hce, ← sub_eq_zero.1 hc_eq]
          exact hmid_mem.2.le
        · exact False.elim ((hwMin.trans_le (hw'_bounds t).1).ne' hw_eq)
      · simp
      · simpa [M_tot] using hMtot.symm
    · have hM_strict : M_target ∈ Ioo 0 M_tot :=
        ⟨lt_of_le_of_ne hM_bounds.1 (Ne.symm hM0), lt_of_le_of_ne hM_bounds.2 hMtot⟩
      let S_gt : ℝ → Set ℝ := fun y ↦ {t ∈ Ico 0 τ | y < c' t}
      let S_ge : ℝ → Set ℝ := fun y ↦ {t ∈ Ico 0 τ | y ≤ c' t}
      let g : ℝ → ℝ := fun y ↦ (ν (S_gt y)).toReal
      have hS_gt_meas : ∀ y, MeasurableSet (S_gt y) := fun y ↦
        measurableSet_Ico.inter (measurableSet_lt measurable_const hc'_meas)
      have hS_ge_meas : ∀ y, MeasurableSet (S_ge y) := fun y ↦
        measurableSet_Ico.inter (measurableSet_le measurable_const hc'_meas)
      have hS_gt_sub : ∀ y, S_gt y ⊆ Ico 0 τ := fun _ _ ht ↦ ht.1
      have hS_ge_sub : ∀ y, S_ge y ⊆ Ico 0 τ := fun _ _ ht ↦ ht.1
      have hg_anti : Antitone g := fun y₁ y₂ hy ↦
        ENNReal.toReal_mono (measure_ne_top ν _)
          (measure_mono fun _ ⟨ht, h⟩ ↦ ⟨ht, hy.trans_lt h⟩)
      have hg_right_cont : ∀ y,
          Tendsto (fun k : ℕ ↦ g (y + 1 / ((k : ℝ) + 1))) atTop (𝓝 (g y)) := by
        intro y
        have hmono : Monotone (fun k : ℕ ↦ S_gt (y + 1 / ((k : ℝ) + 1))) := by
          intro k₁ k₂ hk t ⟨ht, h⟩
          refine ⟨ht, lt_of_le_of_lt ?_ h⟩
          have hdiv : (1 : ℝ) / ((k₂ : ℝ) + 1) ≤ 1 / ((k₁ : ℝ) + 1) := by gcongr
          linarith
        have hunion : (⋃ k : ℕ, S_gt (y + 1 / ((k : ℝ) + 1))) = S_gt y := by
          ext t
          simp only [mem_iUnion, mem_ofPred_eq, S_gt]
          constructor
          · rintro ⟨k, ht, h⟩
            exact ⟨ht, lt_of_le_of_lt
              (by linarith [show (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) by positivity]) h⟩
          · rintro ⟨ht, hy⟩
            obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 hy)
            exact ⟨k, ht, by linarith⟩
        have hν_lim := tendsto_measure_iUnion_atTop (μ := ν) hmono
        rw [hunion] at hν_lim
        exact (ENNReal.continuousAt_toReal (measure_ne_top ν _)).tendsto.comp hν_lim
      have hg_left_lim : ∀ y,
          Tendsto (fun k : ℕ ↦ g (y - 1 / ((k : ℝ) + 1))) atTop (𝓝 (ν (S_ge y)).toReal) := by
        intro y
        have hanti : Antitone (fun k : ℕ ↦ S_gt (y - 1 / ((k : ℝ) + 1))) := by
          intro k₁ k₂ hk t ⟨ht, h⟩
          refine ⟨ht, lt_of_le_of_lt ?_ h⟩
          have hdiv : (1 : ℝ) / ((k₂ : ℝ) + 1) ≤ 1 / ((k₁ : ℝ) + 1) := by gcongr
          linarith
        have hinter : (⋂ k : ℕ, S_gt (y - 1 / ((k : ℝ) + 1))) = S_ge y := by
          ext t
          simp only [mem_iInter, mem_ofPred_eq, S_gt, S_ge]
          constructor
          · intro h
            refine ⟨(h 0).1, le_of_forall_pos_lt_add fun ε hε ↦ ?_⟩
            obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
            linarith [(h k).2]
          · rintro ⟨ht, hy⟩ k
            exact ⟨ht, by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]⟩
        have hν_lim := tendsto_measure_iInter_atTop (μ := ν)
          (fun k ↦ (hS_gt_meas _).nullMeasurableSet) hanti ⟨0, measure_ne_top ν _⟩
        rw [hinter] at hν_lim
        exact (ENNReal.continuousAt_toReal (measure_ne_top ν _)).tendsto.comp hν_lim
      let G_hi : ℝ := (ν (S_ge cMax)).toReal
      let g_lo : ℝ := g cMin
      have hG_hi_le : G_hi ≤ M_target := by
        have hnum : (cMax - cMin) * G_hi ≤ ∫ t in Ico 0 τ, (c' t - cMin) * w' t := by
          dsimp only [G_hi]
          rw [hν_toReal (hS_ge_meas cMax) (hS_ge_sub cMax), ← integral_const_mul]
          calc ∫ t in S_ge cMax, (cMax - cMin) * w' t
              = ∫ t in S_ge cMax, (c' t - cMin) * w' t := by
                refine setIntegral_congr_fun (hS_ge_meas cMax) fun t ht ↦ ?_
                have hc_eq : c' t = cMax := le_antisymm (hc'_bounds t).2 ht.2
                rw [hc_eq]
            _ ≤ ∫ t in Ico 0 τ, (c' t - cMin) * w' t :=
                setIntegral_mono_set hcw'_int (ae_of_all _ fun t ↦
                  mul_nonneg (sub_nonneg.2 (hc'_bounds t).1)
                    (hwMin.trans_le (hw'_bounds t).1).le)
                  (hS_ge_sub cMax).eventuallySubset
        rw [hM_target_eq, le_div_iff₀ (sub_pos.2 hcMinMax), mul_comm]
        exact hnum
      have hg_lo_ge : M_target ≤ g_lo := by
        have hsplit : ∫ t in Ico 0 τ, (c' t - cMin) * w' t =
            (∫ t in S_gt cMin, (c' t - cMin) * w' t) +
              ∫ t in Ico 0 τ \ S_gt cMin, (c' t - cMin) * w' t := by
          rw [← setIntegral_union disjoint_sdiff_self_right
            (measurableSet_Ico.diff (hS_gt_meas cMin))
            (hcw'_int.mono_set (hS_gt_sub cMin)) (hcw'_int.mono_set sdiff_subset),
            union_sdiff_cancel (hS_gt_sub cMin)]
        have hcompl0 : ∫ t in Ico 0 τ \ S_gt cMin, (c' t - cMin) * w' t = 0 := by
          refine setIntegral_eq_zero_of_forall_eq_zero fun t ⟨ht, hnot⟩ ↦ ?_
          have hle : c' t ≤ cMin := not_lt.1 fun hgt ↦ hnot ⟨ht, hgt⟩
          have hc_eq : c' t = cMin := le_antisymm hle (hc'_bounds t).1
          simp [hc_eq]
        rw [hsplit, hcompl0, add_zero] at hM_target_eq
        have hnum : ∫ t in S_gt cMin, (c' t - cMin) * w' t ≤ (cMax - cMin) * g_lo := by
          dsimp only [g_lo, g]
          rw [hν_toReal (hS_gt_meas cMin) (hS_gt_sub cMin), ← integral_const_mul]
          refine setIntegral_mono_on (hcw'_int.mono_set (hS_gt_sub cMin))
            ((hw'_int_on (hS_gt_sub cMin)).const_mul _) (hS_gt_meas cMin) fun t _ ↦ ?_
          exact mul_le_mul_of_nonneg_right (sub_le_sub_right (hc'_bounds t).2 cMin)
            (hwMin.trans_le (hw'_bounds t).1).le
        rw [hM_target_eq, div_le_iff₀ (sub_pos.2 hcMinMax), mul_comm]
        exact hnum
      by_cases hG_eq : M_target = G_hi
      · refine ⟨mid, S_ge cMax, Ico 0 τ \ S_ge cMax, hmid_mem,
          hS_ge_meas cMax, measurableSet_Ico.diff (hS_ge_meas cMax),
          hS_ge_sub cMax, sdiff_subset, disjoint_sdiff_self_right,
          union_sdiff_cancel (hS_ge_sub cMax), ?_, ?_, ?_⟩
        · filter_upwards [ae_restrict_of_ae_restrict_of_subset (hS_ge_sub cMax) hc_ae,
            ae_restrict_mem (hS_ge_meas cMax)] with t hce ht
          rw [hce]
          exact hmid_mem.2.le.trans ht.2
        · have hcompl_eq : ∫ t in Ico 0 τ \ S_ge cMax, (c' t - cMin) * w' t = 0 := by
            have hsplit : ∫ t in Ico 0 τ, (c' t - cMin) * w' t =
                (∫ t in S_ge cMax, (c' t - cMin) * w' t) +
                  ∫ t in Ico 0 τ \ S_ge cMax, (c' t - cMin) * w' t := by
              rw [← setIntegral_union disjoint_sdiff_self_right
                (measurableSet_Ico.diff (hS_ge_meas cMax))
                (hcw'_int.mono_set (hS_ge_sub cMax)) (hcw'_int.mono_set sdiff_subset),
                union_sdiff_cancel (hS_ge_sub cMax)]
            have hSge_val : ∫ t in S_ge cMax, (c' t - cMin) * w' t = (cMax - cMin) * G_hi := by
              dsimp only [G_hi]
              rw [hν_toReal (hS_ge_meas cMax) (hS_ge_sub cMax), ← integral_const_mul]
              refine setIntegral_congr_fun (hS_ge_meas cMax) fun t ht ↦ ?_
              rw [le_antisymm (hc'_bounds t).2 ht.2]
            have hmul := congrArg (· * (cMax - cMin)) hG_eq
            rw [hM_target_eq, div_mul_cancel₀ _ (sub_ne_zero.2 hcMinMax.ne')] at hmul
            linarith
          have hae0 : ∀ᵐ t ∂volume.restrict (Ico 0 τ \ S_ge cMax), (c' t - cMin) * w' t = 0 :=
            (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun t ↦
              mul_nonneg (sub_nonneg.2 (hc'_bounds t).1) (hwMin.trans_le (hw'_bounds t).1).le)
              (hcw'_int.mono_set sdiff_subset)).1 hcompl_eq
          filter_upwards [hae0, ae_restrict_of_ae_restrict_of_subset sdiff_subset hc_ae]
            with t hte hce
          rcases mul_eq_zero.1 hte with hc_eq | hw_eq
          · rw [hce, sub_eq_zero.1 hc_eq]
            exact hmid_mem.1.le
          · exact False.elim ((hwMin.trans_le (hw'_bounds t).1).ne' hw_eq)
        · rw [hw_eq_on (hS_ge_meas cMax) (hS_ge_sub cMax),
            ← hν_toReal (hS_ge_meas cMax) (hS_ge_sub cMax)]
          exact hG_eq.symm
      · by_cases hg_eq : M_target = g_lo
        · refine ⟨mid, S_gt cMin, Ico 0 τ \ S_gt cMin, hmid_mem,
            hS_gt_meas cMin, measurableSet_Ico.diff (hS_gt_meas cMin),
            hS_gt_sub cMin, sdiff_subset, disjoint_sdiff_self_right,
            union_sdiff_cancel (hS_gt_sub cMin), ?_, ?_, ?_⟩
          · have hdiff_int : IntegrableOn (fun t ↦ (cMax - c' t) * w' t) (S_gt cMin) volume :=
              IntegrableOn.congr_fun
                (((hw'_int_on (hS_gt_sub cMin)).const_mul (cMax - cMin)).sub
                  (hcw'_int.mono_set (hS_gt_sub cMin)))
                (fun t _ ↦ by simp only [Pi.sub_apply]; ring) (hS_gt_meas cMin)
            have hdiff_zero : ∫ t in S_gt cMin, (cMax - c' t) * w' t = 0 := by
              have hSgt_eq : ∫ t in S_gt cMin, (c' t - cMin) * w' t =
                  (cMax - cMin) * g_lo := by
                have h1 : ∫ t in Ico 0 τ \ S_gt cMin, (c' t - cMin) * w' t = 0 := by
                  refine setIntegral_eq_zero_of_forall_eq_zero fun t ⟨ht, hnot⟩ ↦ ?_
                  have hle : c' t ≤ cMin := not_lt.1 fun hgt ↦ hnot ⟨ht, hgt⟩
                  simp [le_antisymm hle (hc'_bounds t).1]
                have hsplit : ∫ t in Ico 0 τ, (c' t - cMin) * w' t =
                    (∫ t in S_gt cMin, (c' t - cMin) * w' t) +
                      ∫ t in Ico 0 τ \ S_gt cMin, (c' t - cMin) * w' t := by
                  rw [← setIntegral_union disjoint_sdiff_self_right
                    (measurableSet_Ico.diff (hS_gt_meas cMin))
                    (hcw'_int.mono_set (hS_gt_sub cMin)) (hcw'_int.mono_set sdiff_subset),
                    union_sdiff_cancel (hS_gt_sub cMin)]
                have hmul := congrArg (· * (cMax - cMin)) hg_eq
                rw [hM_target_eq, div_mul_cancel₀ _ (sub_ne_zero.2 hcMinMax.ne')] at hmul
                linarith
              have htot_eq : ∫ t in S_gt cMin, (cMax - cMin) * w' t = (cMax - cMin) * g_lo := by
                dsimp only [g_lo, g]
                rw [hν_toReal (hS_gt_meas cMin) (hS_gt_sub cMin), ← integral_const_mul]
              have heq_sub :
                  ∫ t in S_gt cMin, ((cMax - cMin) * w' t - (c' t - cMin) * w' t) =
                    ∫ t in S_gt cMin, (cMax - c' t) * w' t :=
                setIntegral_congr_fun (hS_gt_meas cMin) fun t _ ↦ by ring
              have hsub_tot : ∫ t in S_gt cMin, (cMax - c' t) * w' t =
                  (∫ t in S_gt cMin, (cMax - cMin) * w' t) -
                    ∫ t in S_gt cMin, (c' t - cMin) * w' t := by
                rw [← heq_sub, integral_sub ((hw'_int_on (hS_gt_sub cMin)).const_mul _)
                  (hcw'_int.mono_set (hS_gt_sub cMin))]
              linarith
            have hae0 : ∀ᵐ t ∂volume.restrict (S_gt cMin), (cMax - c' t) * w' t = 0 :=
              (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun t ↦
                mul_nonneg (sub_nonneg.2 (hc'_bounds t).2) (hwMin.trans_le (hw'_bounds t).1).le)
                hdiff_int).1 hdiff_zero
            filter_upwards [hae0, ae_restrict_of_ae_restrict_of_subset (hS_gt_sub cMin) hc_ae]
              with t hte hce
            rcases mul_eq_zero.1 hte with hc_eq | hw_eq
            · rw [hce, ← sub_eq_zero.1 hc_eq]
              exact hmid_mem.2.le
            · exact False.elim ((hwMin.trans_le (hw'_bounds t).1).ne' hw_eq)
          · filter_upwards [ae_restrict_of_ae_restrict_of_subset sdiff_subset hc_ae,
              ae_restrict_mem (measurableSet_Ico.diff (hS_gt_meas cMin))]
              with t hce ⟨ht, hnot⟩
            have hle : c' t ≤ cMin := not_lt.1 fun hgt ↦ hnot ⟨ht, hgt⟩
            rw [hce]
            exact hle.trans hmid_mem.1.le
          · rw [hw_eq_on (hS_gt_meas cMin) (hS_gt_sub cMin),
              ← hν_toReal (hS_gt_meas cMin) (hS_gt_sub cMin)]
            exact hg_eq.symm
        · have hG_lt : G_hi < M_target := lt_of_le_of_ne hG_hi_le (Ne.symm hG_eq)
          have hg_lt : M_target < g_lo := lt_of_le_of_ne hg_lo_ge hg_eq
          let U : Set ℝ := {y ∈ Ioo cMin cMax | M_target < g y}
          have hU_ne : U.Nonempty := by
            have hlim := hg_right_cont cMin
            rw [Metric.tendsto_atTop] at hlim
            obtain ⟨N, hN⟩ := hlim ((g_lo - M_target) / 2) (by linarith)
            obtain ⟨N', hN'⟩ := exists_nat_one_div_lt (sub_pos.2 hcMinMax)
            let k : ℕ := max N N'
            have hk1 : dist (g (cMin + 1 / ((k : ℝ) + 1))) g_lo < (g_lo - M_target) / 2 :=
              hN k (le_max_left _ _)
            have hk2 : (1 : ℝ) / ((k : ℝ) + 1) < cMax - cMin :=
              lt_of_le_of_lt (by gcongr; exact le_max_right _ _) hN'
            have hy_mem : cMin + 1 / ((k : ℝ) + 1) ∈ Ioo cMin cMax :=
              ⟨by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity], by linarith⟩
            have hy_gt : M_target < g (cMin + 1 / ((k : ℝ) + 1)) := by
              rw [Real.dist_eq, abs_lt] at hk1
              linarith
            exact ⟨cMin + 1 / ((k : ℝ) + 1), hy_mem, hy_gt⟩
          have hU_bdd : BddAbove U := ⟨cMax, fun _ hy ↦ hy.1.2.le⟩
          let cTilde : ℝ := sSup U
          have hcTilde_gt : cMin < cTilde := by
            obtain ⟨y, hy⟩ := hU_ne
            exact hy.1.1.trans_le (le_csSup hU_bdd hy)
          have hcTilde_le : cTilde ≤ cMax := csSup_le hU_ne fun _ hy ↦ hy.1.2.le
          have hcTilde_lt : cTilde < cMax := by
            by_contra hnot
            have hceq : cTilde = cMax := le_antisymm hcTilde_le (not_lt.1 hnot)
            have hlim := hg_left_lim cMax
            rw [Metric.tendsto_atTop] at hlim
            obtain ⟨N, hN⟩ := hlim ((M_target - G_hi) / 2) (by linarith)
            have hdist := hN N le_rfl
            have hlt_eps : g (cMax - 1 / ((N : ℝ) + 1)) < M_target := by
              rw [Real.dist_eq, abs_lt] at hdist
              dsimp only [G_hi] at hdist ⊢
              linarith
            obtain ⟨y, hyU, hy_gt⟩ := exists_lt_of_lt_csSup (b := cMax - 1 / ((N : ℝ) + 1))
              hU_ne (by
                dsimp only [cTilde] at hceq
                rw [hceq]
                linarith [show (0 : ℝ) < 1 / ((N : ℝ) + 1) by positivity])
            have hanti := hg_anti hy_gt.le
            linarith [hyU.2]
          have hcTilde_mem : cTilde ∈ Ioo cMin cMax := ⟨hcTilde_gt, hcTilde_lt⟩
          have hg_cTilde_le : g cTilde ≤ M_target := by
            by_contra hnot
            have hgt : M_target < g cTilde := not_le.1 hnot
            have hlim := hg_right_cont cTilde
            rw [Metric.tendsto_atTop] at hlim
            obtain ⟨N, hN⟩ := hlim ((g cTilde - M_target) / 2) (by linarith)
            obtain ⟨N', hN'⟩ := exists_nat_one_div_lt (sub_pos.2 hcTilde_lt)
            let k : ℕ := max N N'
            have hk1 : dist (g (cTilde + 1 / ((k : ℝ) + 1))) (g cTilde) <
                (g cTilde - M_target) / 2 := hN k (le_max_left _ _)
            have hk2 : (1 : ℝ) / ((k : ℝ) + 1) < cMax - cTilde :=
              lt_of_le_of_lt (by gcongr; exact le_max_right _ _) hN'
            have hy_mem : cTilde + 1 / ((k : ℝ) + 1) ∈ Ioo cMin cMax :=
              ⟨by linarith [hcTilde_gt, show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity],
                by linarith⟩
            have hy_gt : M_target < g (cTilde + 1 / ((k : ℝ) + 1)) := by
              rw [Real.dist_eq, abs_lt] at hk1
              linarith
            have hle_sup : cTilde + 1 / ((k : ℝ) + 1) ≤ cTilde :=
              le_csSup hU_bdd ⟨hy_mem, hy_gt⟩
            linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
          have hM_le_Sge : M_target ≤ (ν (S_ge cTilde)).toReal := by
            have hleft := hg_left_lim cTilde
            refine le_of_tendsto_of_tendsto tendsto_const_nhds hleft
              (Filter.Eventually.of_forall fun k ↦ ?_)
            obtain ⟨y, hyU, hy_gt⟩ := exists_lt_of_lt_csSup
              (b := cTilde - 1 / ((k : ℝ) + 1)) hU_ne
              (by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity])
            exact hyU.2.le.trans (hg_anti hy_gt.le)
          let E : Set ℝ := {t ∈ Ico 0 τ | c' t = cTilde}
          have hE_meas : MeasurableSet E :=
            measurableSet_Ico.inter (hc'_meas (measurableSet_singleton cTilde))
          have hE_sub : E ⊆ Ico 0 τ := fun _ ht ↦ ht.1
          have hSge_split : S_ge cTilde = S_gt cTilde ∪ E := by
            ext t
            simp only [mem_ofPred_eq, mem_union, S_ge, S_gt, E, le_iff_lt_or_eq, and_or_left,
              eq_comm]
          have hdisj_gt_E : Disjoint (S_gt cTilde) E :=
            Set.disjoint_left.2 fun _ h1 h2 ↦ h1.2.ne' h2.2
          have hν_Sge_eq : (ν (S_ge cTilde)).toReal = g cTilde + (ν E).toReal := by
            rw [hSge_split, measure_union hdisj_gt_E hE_meas,
              ENNReal.toReal_add (measure_ne_top ν _) (measure_ne_top ν _)]
          let α : ℝ := M_target - g cTilde
          have hα_bounds : α ∈ Icc 0 (ν E).toReal :=
            ⟨sub_nonneg.2 hg_cTilde_le, by linarith [hM_le_Sge, hν_Sge_eq]⟩
          let F : ℝ → ℝ := fun r ↦ (ν (E ∩ Icc 0 r)).toReal
          have hF_mono : MonotoneOn F (Icc 0 τ) := fun r₁ _ r₂ _ hr ↦
            ENNReal.toReal_mono (measure_ne_top ν _)
              (measure_mono (inter_subset_inter_right E (Icc_subset_Icc_right hr)))
          have hF_sub_le : ∀ a b, a ≤ b → F b - F a ≤ wMax * (b - a) := fun a b hab ↦ by
            have hsub_E : E ∩ Icc 0 a ⊆ E ∩ Icc 0 b :=
              inter_subset_inter_right E (Icc_subset_Icc_right hab)
            have hm_a : MeasurableSet (E ∩ Icc 0 a) := hE_meas.inter measurableSet_Icc
            dsimp only [F]
            rw [← ENNReal.toReal_sub_of_le (measure_mono hsub_E) (measure_ne_top ν _),
              ← measure_sdiff hsub_E hm_a.nullMeasurableSet (measure_ne_top ν _)]
            have hsdiff_sub : (E ∩ Icc 0 b) \ (E ∩ Icc 0 a) ⊆ E ∩ Ioc a b := by
              intro t ⟨⟨htE, ht0, htb⟩, hnot⟩
              refine ⟨htE, not_le.1 fun hta ↦ hnot ⟨htE, ht0, hta⟩, htb⟩
            have hm_Ioc : MeasurableSet (E ∩ Ioc a b) := hE_meas.inter measurableSet_Ioc
            calc (ν ((E ∩ Icc 0 b) \ (E ∩ Icc 0 a))).toReal
                ≤ (ν (E ∩ Ioc a b)).toReal :=
                  ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono hsdiff_sub)
              _ = ∫ t in E ∩ Ioc a b, w' t := hν_toReal hm_Ioc (inter_subset_left.trans hE_sub)
              _ ≤ ∫ _ in E ∩ Ioc a b, wMax :=
                  setIntegral_mono_on (hw'_int_on (inter_subset_left.trans hE_sub))
                    (integrableOn_const (hs := (measure_mono
                      (inter_subset_left.trans hE_sub) |>.trans_lt hIco_fin).ne))
                    hm_Ioc fun t _ ↦ (hw'_bounds t).2
              _ = wMax * (volume (E ∩ Ioc a b)).toReal := by
                  rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real]
              _ ≤ wMax * (volume (Ioc a b)).toReal :=
                  mul_le_mul_of_nonneg_left
                    (ENNReal.toReal_mono measure_Ioc_lt_top.ne (measure_mono inter_subset_right))
                    (hwMin.trans_le hwMinMax).le
              _ = wMax * (b - a) := by
                  rw [Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.2 hab)]
          have hF_lip : LipschitzOnWith ⟨wMax, (hwMin.trans_le hwMinMax).le⟩ F (Icc 0 τ) := by
            refine LipschitzOnWith.of_dist_le_mul fun r₁ hr₁ r₂ hr₂ ↦ ?_
            wlog hle : r₁ ≤ r₂ generalizing r₁ r₂
            · rw [dist_comm, dist_comm r₁ r₂]
              exact this r₂ hr₂ r₁ hr₁ (le_of_not_ge hle)
            rw [Real.dist_eq, ← abs_neg (F r₁ - F r₂), neg_sub,
              abs_of_nonneg (sub_nonneg.2 (hF_mono hr₁ hr₂ hle)),
              Real.dist_eq, ← abs_neg (r₁ - r₂), neg_sub, abs_of_nonneg (sub_nonneg.2 hle)]
            exact hF_sub_le r₁ r₂ hle
          have hF0 : F 0 = 0 := by
            have hν_ac : ν ≪ volume.restrict (Ico 0 τ) := withDensity_absolutelyContinuous _ _
            have hvol0 : (volume.restrict (Ico 0 τ)) (E ∩ Icc 0 0) = 0 :=
              measure_mono_null inter_subset_right (by
                rw [Measure.restrict_apply measurableSet_Icc]
                exact measure_mono_null inter_subset_left (by simp [Icc_self]))
            dsimp only [F]
            rw [hν_ac hvol0, ENNReal.toReal_zero]
          have hFτ : F τ = (ν E).toReal := by
            have hE_Icc : E ⊆ Icc 0 τ := hE_sub.trans Ico_subset_Icc_self
            simp [F, inter_eq_left.2 hE_Icc]
          have hα_mem : α ∈ Icc (F 0) (F τ) := by
            rw [hF0, hFτ]
            exact hα_bounds
          obtain ⟨r, _, hr_eq⟩ := intermediate_value_Icc hτ.le hF_lip.continuousOn hα_mem
          let APlus : Set ℝ := S_gt cTilde ∪ (E ∩ Icc 0 r)
          let AMinus : Set ℝ := Ico 0 τ \ APlus
          have hAPlus_meas : MeasurableSet APlus :=
            (hS_gt_meas cTilde).union (hE_meas.inter measurableSet_Icc)
          have hAPlus_sub : APlus ⊆ Ico 0 τ :=
            union_subset (hS_gt_sub cTilde) (inter_subset_left.trans hE_sub)
          refine ⟨cTilde, APlus, AMinus, hcTilde_mem, hAPlus_meas,
            measurableSet_Ico.diff hAPlus_meas, hAPlus_sub, sdiff_subset,
            disjoint_sdiff_self_right, union_sdiff_cancel hAPlus_sub, ?_, ?_, ?_⟩
          · filter_upwards [ae_restrict_of_ae_restrict_of_subset hAPlus_sub hc_ae,
              ae_restrict_mem hAPlus_meas] with t hce ht
            rw [hce]
            rcases ht with hgt | hE
            · exact hgt.2.le
            · exact hE.1.2.ge
          · filter_upwards [ae_restrict_of_ae_restrict_of_subset sdiff_subset hc_ae,
              ae_restrict_mem (measurableSet_Ico.diff hAPlus_meas)] with t hce ⟨ht, hnot⟩
            rw [hce]
            exact not_lt.1 fun hgt ↦ hnot (Or.inl ⟨ht, hgt⟩)
          · have hdisj_plus : Disjoint (S_gt cTilde) (E ∩ Icc 0 r) :=
              hdisj_gt_E.mono_right inter_subset_left
            rw [hw_eq_on hAPlus_meas hAPlus_sub, ← hν_toReal hAPlus_meas hAPlus_sub]
            dsimp only [APlus]
            rw [measure_union hdisj_plus (hE_meas.inter measurableSet_Icc),
              ENNReal.toReal_add (measure_ne_top ν _) (measure_ne_top ν _)]
            have hr_val : (ν (E ∩ Icc 0 r)).toReal = M_target - g cTilde := hr_eq
            linarith

/-- Unweighted (`w ≡ 1`) atomless quantile slicing on `[0, τ)`: partitions `[0, τ)` into
measurable sets `APlus ⊔ AMinus` separated a.e. by an interior threshold `cTilde ∈ (cMin, cMax)`
with exact prescribed Lebesgue measure `volume AMinus = ofReal ((cMax - cBar) / (cMax - cMin) * τ)`.
-/
theorem exists_quantile_partition_Ico {τ cMin cMax cBar : ℝ} {c : ℝ → ℝ}
    (hτ : 0 < τ) (hcMinMax : cMin < cMax)
    (hc_meas : AEStronglyMeasurable c (volume.restrict (Ico 0 τ)))
    (hc_bounds : ∀ᵐ t ∂volume.restrict (Ico 0 τ), c t ∈ Icc cMin cMax)
    (hc_mean : (1 / τ) * ∫ t in Ico 0 τ, c t = cBar) :
    ∃ (cTilde : ℝ) (APlus AMinus : Set ℝ),
      cTilde ∈ Ioo cMin cMax ∧
      MeasurableSet APlus ∧ MeasurableSet AMinus ∧
      APlus ⊆ Ico 0 τ ∧ AMinus ⊆ Ico 0 τ ∧
      Disjoint APlus AMinus ∧ APlus ∪ AMinus = Ico 0 τ ∧
      (∀ᵐ t ∂volume.restrict APlus, cTilde ≤ c t) ∧
      (∀ᵐ t ∂volume.restrict AMinus, c t ≤ cTilde) ∧
      volume AMinus = ENNReal.ofReal ((cMax - cBar) / (cMax - cMin) * τ) := by
  obtain ⟨cTilde, APlus, AMinus, hcT_mem, hAp_m, hAm_m, hAp_s, hAm_s, hdisj, hunion,
      hae_p, hae_m, hM⟩ :=
    exists_weighted_quantile_partition_Ico (w := fun _ ↦ (1 : ℝ)) (wMin := 1) (wMax := 1)
      hτ hcMinMax zero_lt_one hc_meas aestronglyMeasurable_const hc_bounds
      (ae_of_all _ fun _ ↦ ⟨le_rfl, le_rfl⟩)
  have hint_c : IntegrableOn c (Ico 0 τ) volume :=
    IntegrableOn.of_bound measure_Ico_lt_top hc_meas (max |cMin| |cMax|)
      (hc_bounds.mono fun t ht ↦ by
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨(neg_le_neg (le_max_left |cMin| |cMax|)).trans ((neg_abs_le cMin).trans ht.1),
          ht.2.trans ((le_abs_self cMax).trans (le_max_right |cMin| |cMax|))⟩)
  have hc_sum : ∫ t in Ico 0 τ, c t = cBar * τ := by
    calc ∫ t in Ico 0 τ, c t = ((1 / τ) * ∫ t in Ico 0 τ, c t) * τ := by field_simp [hτ.ne']
      _ = cBar * τ := by rw [hc_mean]
  have hM_val : (∫ t in Ico 0 τ, (c t - cMin) * (1 : ℝ)) / (cMax - cMin) =
      (cBar - cMin) / (cMax - cMin) * τ := by
    have hIco_real : ∫ _ in Ico 0 τ, cMin = cMin * τ := by
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ico, sub_zero,
        ENNReal.toReal_ofReal hτ.le, mul_comm]
    have hsub : ∫ t in Ico 0 τ, (c t - cMin) * (1 : ℝ) = cBar * τ - cMin * τ := by
      simp only [mul_one]
      rw [integral_sub hint_c (integrableOn_const (hs := measure_Ico_lt_top.ne)), hc_sum, hIco_real]
    rw [hsub]
    ring
  have hAp_vol : (volume APlus).toReal = (cBar - cMin) / (cMax - cMin) * τ := by
    have h1 : ∫ _ in APlus, (1 : ℝ) = (volume APlus).toReal := by
      rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real]
    rw [← h1, hM, hM_val]
  have hvol_tot : volume APlus + volume AMinus = ENNReal.ofReal τ := by
    rw [← measure_union hdisj hAm_m, hunion, Real.volume_Ico, sub_zero]
  have hAp_fin : volume APlus ≠ ⊤ :=
    (measure_mono hAp_s |>.trans_lt measure_Ico_lt_top).ne
  have hAm_fin : volume AMinus ≠ ⊤ :=
    (measure_mono hAm_s |>.trans_lt measure_Ico_lt_top).ne
  have hsum_real : (volume APlus).toReal + (volume AMinus).toReal = τ := by
    rw [← ENNReal.toReal_add hAp_fin hAm_fin, hvol_tot, ENNReal.toReal_ofReal hτ.le]
  have hcBar_le : cBar ≤ cMax := by
    have hle : ∫ t in Ico 0 τ, c t ≤ ∫ _ in Ico 0 τ, cMax :=
      integral_mono_ae hint_c (integrableOn_const (hs := measure_Ico_lt_top.ne))
        (hc_bounds.mono fun _ ht ↦ ht.2)
    have hconst : ∫ _ in Ico 0 τ, cMax = cMax * τ := by
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ico, sub_zero,
        ENNReal.toReal_ofReal hτ.le, mul_comm]
    rw [hc_sum, hconst] at hle
    exact le_of_mul_le_mul_right hle hτ
  have hAm_nonneg : 0 ≤ (cMax - cBar) / (cMax - cMin) * τ :=
    mul_nonneg (div_nonneg (sub_nonneg.2 hcBar_le) (sub_pos.2 hcMinMax).le) hτ.le
  have hAm_real : (volume AMinus).toReal = (cMax - cBar) / (cMax - cMin) * τ := by
    have hsum_target : (cBar - cMin) / (cMax - cMin) * τ +
        (cMax - cBar) / (cMax - cMin) * τ = τ := by
      have hba : cMax - cMin ≠ 0 := sub_ne_zero.2 hcMinMax.ne'
      field_simp [hba]
      ring
    linarith
  refine ⟨cTilde, APlus, AMinus, hcT_mem, hAp_m, hAm_m, hAp_s, hAm_s, hdisj, hunion,
    hae_p, hae_m, ?_⟩
  rw [← hAm_real, ENNReal.ofReal_toReal hAm_fin]

end WeightedQuantileSlicing

end Papers.arxiv_2308_04804.PlugFlowReactor
