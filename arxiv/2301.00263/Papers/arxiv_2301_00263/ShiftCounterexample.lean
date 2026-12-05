/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philippe Cieutat, "On Bochner's
   Almost-periodicity criterion", arXiv:2301.00263, https://arxiv.org/abs/2301.00263v1. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2301_00263.PeriodicTrajectories

import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-!
# Right-Shift Semigroup on $L^1(0,1)$ and Non-Extendable Positive Trajectories
(`arXiv:2301.00263v1`)

Formalization of Remark 5.6 of Philippe Cieutat, *On Bochner's almost-periodicity
criterion* (`arXiv:2301.00263v1`).

## Main declarations

* `unitIntervalMeasure`: Lebesgue measure restricted to `(0, 1)`.
* `L1Unit`: the Banach space `L¹(0, 1)` realized as `MeasureTheory.Lp ℝ 1 unitIntervalMeasure`.
* `rawShift`, `rawShift_apply`: pointwise right-shift on `(0, 1)` truncated outside `(t, 1)`.
* `shiftL1Semigroup`: the right-shift semigroup `(S t)_{t ≥ 0}` on `L¹(0, 1)` defined by
  `(S t x)(s) = x(s - t)` for `t < s < 1` and `0` for `0 < s < t` (`S t = 0` for `t ≥ 1`).
* `shiftL1Semigroup_isDynamicalSystem`: `shiftL1Semigroup` is a 1-Lipschitz (bounded) dynamical
  system on `L¹(0, 1)`.
* `shiftL1Semigroup_positiveTrajectory_properties`: every positive trajectory `u` of
  `shiftL1Semigroup` satisfies `u t = 0` for `t ≥ 1`, has compact range, and has equicontinuous
  restriction of `shiftL1Semigroup` to `Set.range u`.
* `shiftL1Semigroup_completeTrajectory_eq_zero`: the unique complete trajectory of
  `shiftL1Semigroup` is the zero function.
* `shiftL1Semigroup_isExtendable_iff_eq_zero`: universal Remark 5.6 characterization showing that
  a positive trajectory `u` of `shiftL1Semigroup` is extendable to a periodic complete trajectory
  if and only if `u = 0`.
* `remark_5_6_nonextendable_witness`: explicit nonzero positive trajectory on `L¹(0, 1)` that is
  eventually periodic (with `t₀ = 1 > 0`), has compact range, and is equicontinuous on its range,
  yet is not extendable to any periodic complete trajectory.

## Source correspondence

* Source: `main.tex` (`arXiv:2301.00263v1`), Section 5, Remark 5.6.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_00263

open Filter MeasureTheory Metric Set Topology

open scoped BoundedContinuousFunction ENNReal NNReal

/-! ### $L^1(0, 1)$ Space and Right-Shift Operator -/

section ShiftSemigroupDefs

/-- Lebesgue measure restricted to the open unit interval `(0, 1)`. -/
noncomputable abbrev unitIntervalMeasure : Measure ℝ :=
  MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)

/-- The Banach space `L¹(0, 1)` realized on Mathlib's `MeasureTheory.Lp ℝ 1 unitIntervalMeasure`. -/
abbrev L1Unit : Type :=
  MeasureTheory.Lp ℝ 1 unitIntervalMeasure

private instance instIsFiniteMeasure_unitInterval : IsFiniteMeasure unitIntervalMeasure :=
  MeasureTheory.isFiniteMeasure_restrict.2 (by simp [Real.volume_Ioo])

/-- Pointwise right-shift of a real-valued function on `(0, 1)` by `t ≥ 0`, truncated outside
`(t, 1)`. -/
noncomputable def rawShift (t : ℝ≥0) (f : ℝ → ℝ) : ℝ → ℝ :=
  fun s ↦ if (t : ℝ) < s ∧ s < 1 then f (s - (t : ℝ)) else 0

/-- Evaluation formula for `rawShift`. -/
@[simp, grind =]
theorem rawShift_apply (t : ℝ≥0) (f : ℝ → ℝ) (s : ℝ) :
    rawShift t f s = if (t : ℝ) < s ∧ s < 1 then f (s - (t : ℝ)) else 0 := by
  rfl

private lemma rawShift_eq_indicator (t : ℝ≥0) (f : ℝ → ℝ) :
    rawShift t f = (Set.Ioo (t : ℝ) 1).indicator (fun s ↦ f (s - (t : ℝ))) := by
  ext s
  simp [rawShift, Set.indicator, Set.mem_Ioo]

private lemma rawShift_eq_rawShift_indicator (t : ℝ≥0) (f : ℝ → ℝ) :
    rawShift t f = rawShift t ((Set.Ioo (0 : ℝ) 1).indicator f) := by
  ext s
  simp only [rawShift, Set.indicator, Set.mem_Ioo]
  split_ifs with h1 h2
  · rfl
  · exfalso
    apply h2
    exact ⟨sub_pos.mpr h1.1, by linarith [h1.2, t.coe_nonneg]⟩
  · rfl

private lemma rawShift_zero_of_one_le {t : ℝ≥0} (ht : 1 ≤ (t : ℝ)) (f : ℝ → ℝ) :
    rawShift t f = 0 := by
  ext s
  simp only [rawShift, Pi.zero_apply, ite_eq_right_iff, and_imp]
  intro hts hs1
  linarith

private lemma rawShift_zero_eq_indicator (f : ℝ → ℝ) :
    rawShift 0 f = (Set.Ioo (0 : ℝ) 1).indicator f := by
  ext s
  simp [rawShift, Set.indicator, Set.mem_Ioo]

private lemma rawShift_comp (t₁ t₂ : ℝ≥0) (f : ℝ → ℝ) :
    rawShift t₁ (rawShift t₂ f) = rawShift (t₁ + t₂) f := by
  ext s
  simp only [rawShift]
  by_cases h1 : (t₁ : ℝ) < s ∧ s < 1
  · rw [ite_eq_left h1]
    by_cases h2 : (t₂ : ℝ) < s - (t₁ : ℝ) ∧ s - (t₁ : ℝ) < 1
    · have h12 : ((t₁ + t₂ : ℝ≥0) : ℝ) < s ∧ s < 1 := by
        rw [NNReal.coe_add]
        exact ⟨by linarith [h1.1, h2.1], h1.2⟩
      rw [ite_eq_left h2, ite_eq_left h12, NNReal.coe_add]
      ring_nf
    · have h12 : ¬ (((t₁ + t₂ : ℝ≥0) : ℝ) < s ∧ s < 1) := by
        rw [NNReal.coe_add]
        rintro ⟨ha, hb⟩
        exact h2 ⟨by linarith, by linarith [t₁.coe_nonneg]⟩
      rw [ite_eq_right h2, ite_eq_right h12]
  · have h12 : ¬ (((t₁ + t₂ : ℝ≥0) : ℝ) < s ∧ s < 1) := by
      rw [NNReal.coe_add]
      rintro ⟨ha, hb⟩
      exact h1 ⟨by linarith [t₂.coe_nonneg], hb⟩
    rw [ite_eq_right h1, ite_eq_right h12]

private lemma rawShift_sub (t : ℝ≥0) (f₁ f₂ : ℝ → ℝ) :
    rawShift t (f₁ - f₂) = rawShift t f₁ - rawShift t f₂ := by
  ext s
  simp only [rawShift, Pi.sub_apply]
  split_ifs <;> ring

private lemma rawShift_aestronglyMeasurable {t : ℝ≥0} {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f unitIntervalMeasure) :
    AEStronglyMeasurable (rawShift t f) unitIntervalMeasure := by
  rw [rawShift_eq_rawShift_indicator, rawShift_eq_indicator]
  have hg : AEStronglyMeasurable ((Set.Ioo (0 : ℝ) 1).indicator f) volume :=
    (aestronglyMeasurable_indicator_iff measurableSet_Ioo).2 hf
  have hsub : AEStronglyMeasurable
      (fun s : ℝ ↦ (Set.Ioo (0 : ℝ) 1).indicator f (s - (t : ℝ))) volume :=
    hg.comp_quasiMeasurePreserving
      (measurePreserving_sub_right volume (t : ℝ)).quasiMeasurePreserving
  exact (hsub.mono_measure Measure.restrict_le_self).indicator measurableSet_Ioo

private lemma eLpNorm_rawShift_le {t : ℝ≥0} {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f unitIntervalMeasure) :
    eLpNorm (rawShift t f) 1 unitIntervalMeasure ≤ eLpNorm f 1 unitIntervalMeasure := by
  have hmeas_shift : AEStronglyMeasurable (rawShift t f) unitIntervalMeasure :=
    rawShift_aestronglyMeasurable hf
  rw [eLpNorm_one_eq_lintegral_eNorm hmeas_shift, eLpNorm_one_eq_lintegral_eNorm hf]
  rw [rawShift_eq_rawShift_indicator, rawShift_eq_indicator]
  set g : ℝ → ℝ := (Set.Ioo (0 : ℝ) 1).indicator f
  have h1 :
      ∫⁻ s, ‖(Set.Ioo (t : ℝ) 1).indicator (fun s ↦ g (s - (t : ℝ))) s‖ₑ ∂unitIntervalMeasure ≤
        ∫⁻ s, ‖g (s - (t : ℝ))‖ₑ ∂volume := by
    calc
      ∫⁻ s, ‖(Set.Ioo (t : ℝ) 1).indicator (fun s ↦ g (s - (t : ℝ))) s‖ₑ ∂unitIntervalMeasure ≤
          ∫⁻ s, ‖(Set.Ioo (t : ℝ) 1).indicator (fun s ↦ g (s - (t : ℝ))) s‖ₑ ∂volume :=
        lintegral_mono' Measure.restrict_le_self le_rfl
      _ ≤ ∫⁻ s, ‖g (s - (t : ℝ))‖ₑ ∂volume := by
        refine lintegral_mono fun s ↦ ?_
        by_cases hs : s ∈ Set.Ioo (t : ℝ) 1 <;> simp [hs]
  have h2 : ∫⁻ s, ‖g (s - (t : ℝ))‖ₑ ∂volume = ∫⁻ y, ‖g y‖ₑ ∂volume :=
    (measurePreserving_sub_right volume (t : ℝ)).lintegral_comp_emb
      (measurableEmbedding_subRight (t : ℝ)) (fun y ↦ ‖g y‖ₑ)
  have h3 : ∫⁻ y, ‖g y‖ₑ ∂volume = ∫⁻ y, ‖f y‖ₑ ∂unitIntervalMeasure := by
    have heq : (fun y ↦ ‖g y‖ₑ) = (Set.Ioo (0 : ℝ) 1).indicator (fun y ↦ ‖f y‖ₑ) := by
      ext y
      by_cases hy : y ∈ Set.Ioo (0 : ℝ) 1 <;> simp [g, hy]
    rw [heq, lintegral_indicator measurableSet_Ioo]
  exact h1.trans_eq (h2.trans h3)

private lemma rawShift_memLp {t : ℝ≥0} {f : ℝ → ℝ} (hf : MemLp f 1 unitIntervalMeasure) :
    MemLp (rawShift t f) 1 unitIntervalMeasure :=
  (eLpNorm_rawShift_le hf.aestronglyMeasurable).trans_lt hf

private lemma rawShift_ae_eq {t : ℝ≥0} {f₁ f₂ : ℝ → ℝ}
    (hf₁ : AEStronglyMeasurable f₁ unitIntervalMeasure)
    (hf₂ : AEStronglyMeasurable f₂ unitIntervalMeasure)
    (hae : f₁ =ᵐ[unitIntervalMeasure] f₂) :
    rawShift t f₁ =ᵐ[unitIntervalMeasure] rawShift t f₂ := by
  have hdiff : AEStronglyMeasurable (f₁ - f₂) unitIntervalMeasure := hf₁.sub hf₂
  have hzero : eLpNorm (f₁ - f₂) 1 unitIntervalMeasure = 0 := by
    rw [eLpNorm_one_eq_lintegral_eNorm hdiff, lintegral_eq_zero_iff' hdiff.eNorm]
    filter_upwards [hae] with s hs
    simp [hs]
  have hshift_zero : eLpNorm (rawShift t f₁ - rawShift t f₂) 1 unitIntervalMeasure = 0 := by
    rw [← rawShift_sub]
    exact le_antisymm ((eLpNorm_rawShift_le hdiff).trans_eq hzero) bot_le
  have hmeas_sub : AEStronglyMeasurable (rawShift t f₁ - rawShift t f₂) unitIntervalMeasure :=
    (rawShift_aestronglyMeasurable hf₁).sub (rawShift_aestronglyMeasurable hf₂)
  rw [eLpNorm_one_eq_lintegral_eNorm hmeas_sub,
    lintegral_eq_zero_iff' hmeas_sub.eNorm] at hshift_zero
  filter_upwards [hshift_zero] with s hs
  exact sub_eq_zero.1 (eNorm_eq_zero.1 hs)

/-- The right-shift semigroup `(S t)_{t ≥ 0}` on `L¹(0, 1)` from Remark 5.6 of `arXiv:2301.00263v1`:
for `0 ≤ t < 1`, `(S t x)(s) = x(s - t)` if `t < s < 1` and `0` if `0 < s ≤ t`; for `t ≥ 1`,
`S t x = 0`. -/
noncomputable def shiftL1Semigroup (t : ℝ≥0) (x : L1Unit) : L1Unit :=
  MemLp.toLp (rawShift t (x : ℝ → ℝ)) (rawShift_memLp (Lp.memLp x))

private lemma shiftL1Semigroup_coeFn (t : ℝ≥0) (x : L1Unit) :
    (shiftL1Semigroup t x : ℝ → ℝ) =ᵐ[unitIntervalMeasure] rawShift t (x : ℝ → ℝ) :=
  MemLp.coeFn_toLp (rawShift_memLp (Lp.memLp x))

private lemma shiftL1Semigroup_zero (x : L1Unit) : shiftL1Semigroup 0 x = x := by
  apply Lp.ext
  filter_upwards [shiftL1Semigroup_coeFn 0 x, ae_restrict_mem measurableSet_Ioo] with s hs hmem
  rw [hs, rawShift_zero_eq_indicator, Set.indicator_of_mem hmem]

private lemma shiftL1Semigroup_of_one_le {t : ℝ≥0} (ht : 1 ≤ (t : ℝ)) (x : L1Unit) :
    shiftL1Semigroup t x = 0 := by
  apply Lp.ext
  filter_upwards [shiftL1Semigroup_coeFn t x, Lp.coeFn_zero ℝ 1 unitIntervalMeasure] with s hs hz
  rw [hs, rawShift_zero_of_one_le ht, hz, Pi.zero_apply]

private lemma shiftL1Semigroup_add (s t : ℝ≥0) (x : L1Unit) :
    shiftL1Semigroup (t + s) x = shiftL1Semigroup t (shiftL1Semigroup s x) := by
  apply Lp.ext
  have h1 := shiftL1Semigroup_coeFn (t + s) x
  have h2 := shiftL1Semigroup_coeFn t (shiftL1Semigroup s x)
  have h3 := rawShift_ae_eq (t := t) (Lp.aestronglyMeasurable (shiftL1Semigroup s x))
    (rawShift_aestronglyMeasurable (Lp.aestronglyMeasurable x)) (shiftL1Semigroup_coeFn s x)
  filter_upwards [h1, h2, h3] with r hr1 hr2 hr3
  rw [hr1, hr2, hr3, rawShift_comp]

private lemma shiftL1Semigroup_apply_zero (t : ℝ≥0) : shiftL1Semigroup t 0 = 0 := by
  apply Lp.ext
  have h1 := shiftL1Semigroup_coeFn t 0
  have h2 := rawShift_ae_eq (t := t) (Lp.aestronglyMeasurable 0) aestronglyMeasurable_zero
    (Lp.coeFn_zero ℝ 1 unitIntervalMeasure)
  have h3 := Lp.coeFn_zero ℝ 1 unitIntervalMeasure
  filter_upwards [h1, h2, h3] with s hs1 hs2 hs3
  rw [hs1, hs2, hs3]
  simp only [rawShift_apply, Pi.zero_apply, ite_self]

private lemma norm_shiftL1Semigroup_sub_le (t : ℝ≥0) (x₁ x₂ : L1Unit) :
    ‖shiftL1Semigroup t x₁ - shiftL1Semigroup t x₂‖ ≤ ‖x₁ - x₂‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  have hae :
      ((shiftL1Semigroup t x₁ - shiftL1Semigroup t x₂ : L1Unit) : ℝ → ℝ) =ᵐ[unitIntervalMeasure]
        rawShift t ((x₁ - x₂ : L1Unit) : ℝ → ℝ) := by
    have hsub1 := Lp.coeFn_sub (shiftL1Semigroup t x₁) (shiftL1Semigroup t x₂)
    have hsub2 := Lp.coeFn_sub x₁ x₂
    have hs1 := shiftL1Semigroup_coeFn t x₁
    have hs2 := shiftL1Semigroup_coeFn t x₂
    have hs3 := rawShift_ae_eq (t := t) (Lp.aestronglyMeasurable (x₁ - x₂))
      ((Lp.aestronglyMeasurable x₁).sub (Lp.aestronglyMeasurable x₂)) hsub2
    filter_upwards [hsub1, hs1, hs2, hs3] with s h1 h2 h3 h4
    rw [h1, Pi.sub_apply, h2, h3, ← Pi.sub_apply, ← rawShift_sub, ← h4]
  rw [eLpNorm_congr_ae hae]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top (x₁ - x₂))
    (eLpNorm_rawShift_le (Lp.aestronglyMeasurable (x₁ - x₂)))

end ShiftSemigroupDefs

/-! ### Dynamical System Properties and Remark 5.6 Counterexample -/

section ShiftSemigroupProperties

private lemma continuous_shiftL1Semigroup_toLp_bcf (g : ℝ →ᵇ ℝ) :
    Continuous (fun t : ℝ≥0 ↦
      shiftL1Semigroup t (BoundedContinuousFunction.toLp 1 unitIntervalMeasure ℝ g)) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  rw [ContinuousAt, tendsto_iff_seq_tendsto]
  intro u hu
  rw [tendsto_iff_dist_tendsto_zero]
  let y : L1Unit := BoundedContinuousFunction.toLp 1 unitIntervalMeasure ℝ g
  have hgc : ∀ s : ℝ, ‖g s‖ ≤ ‖g‖ := fun s ↦ g.norm_coe_le_norm s
  let F : ℕ → ℝ → ℝ≥0∞ := fun n s ↦ ‖rawShift (u n) g s - rawShift t₀ g s‖ₑ
  have hF_meas : ∀ n : ℕ, Measurable (F n) := by
    intro n
    have hmeas : Measurable (fun s : ℝ ↦ rawShift (u n) g s - rawShift t₀ g s) := by
      simp only [rawShift_apply]
      exact ((g.continuous.comp (continuous_id.sub continuous_const)).measurable.ite
        measurableSet_Ioo measurable_const).sub
        ((g.continuous.comp (continuous_id.sub continuous_const)).measurable.ite
          measurableSet_Ioo measurable_const)
    exact hmeas.eNorm
  have h_bound : ∀ n : ℕ, F n ≤ᵐ[unitIntervalMeasure] fun _ ↦ ENNReal.ofReal (2 * ‖g‖) := by
    intro n
    refine ae_of_all _ fun s ↦ ?_
    have h1 : ‖rawShift (u n) g s‖ ≤ ‖g‖ := by
      simp only [rawShift_apply]
      split_ifs
      · exact hgc _
      · simp
    have h2 : ‖rawShift t₀ g s‖ ≤ ‖g‖ := by
      simp only [rawShift_apply]
      split_ifs
      · exact hgc _
      · simp
    have hnorm : ‖rawShift (u n) g s - rawShift t₀ g s‖ ≤ 2 * ‖g‖ := by
      calc
        ‖rawShift (u n) g s - rawShift t₀ g s‖ ≤ ‖rawShift (u n) g s‖ + ‖rawShift t₀ g s‖ :=
          norm_sub_le _ _
        _ ≤ ‖g‖ + ‖g‖ := add_le_add h1 h2
        _ = 2 * ‖g‖ := by ring
    dsimp only [F]
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hnorm
  have h_fin : ∫⁻ _ : ℝ, ENNReal.ofReal (2 * ‖g‖) ∂unitIntervalMeasure ≠ ⊤ := by
    rw [lintegral_const]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have h_ae : ∀ᵐ s : ℝ ∂unitIntervalMeasure,
      Tendsto (fun n ↦ F n s) atTop (nhds 0) := by
    have hne : ∀ᵐ s : ℝ ∂unitIntervalMeasure, s ≠ (t₀ : ℝ) := by
      rw [ae_iff]
      have hsub : {s : ℝ | ¬ s ≠ (t₀ : ℝ)} ⊆ {(t₀ : ℝ)} := fun s hs ↦ by
        simpa using hs
      exact measure_mono_null hsub
        (le_antisymm ((Measure.restrict_apply_le _ _).trans (by simp)) bot_le)
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hne] with s hs hne_s
    have hpt : Tendsto (fun n ↦ rawShift (u n) g s - rawShift t₀ g s) atTop (nhds 0) := by
      rcases lt_or_gt_of_ne hne_s with hlt | hgt
      · have hev : ∀ᶠ n in atTop, rawShift (u n) g s = 0 := by
          have ht_lim : Tendsto (fun n ↦ ((u n : ℝ≥0) : ℝ)) atTop (nhds (t₀ : ℝ)) :=
            NNReal.continuous_coe.tendsto t₀ |>.comp hu
          filter_upwards [ht_lim.eventually (Ioi_mem_nhds hlt)] with n hn
          simp only [rawShift_apply, ite_eq_right_iff, and_imp]
          intro hns _
          linarith [Set.mem_Ioi.1 hn]
        have h0 : rawShift t₀ g s = 0 := by
          simp only [rawShift_apply, ite_eq_right_iff, and_imp]
          intro hts _
          linarith
        rw [h0]
        refine Tendsto.congr' ?_ tendsto_const_nhds
        filter_upwards [hev] with n hn
        rw [hn, sub_zero]
      · have hev : ∀ᶠ n in atTop, rawShift (u n) g s = g (s - ((u n : ℝ≥0) : ℝ)) := by
          have ht_lim : Tendsto (fun n ↦ ((u n : ℝ≥0) : ℝ)) atTop (nhds (t₀ : ℝ)) :=
            NNReal.continuous_coe.tendsto t₀ |>.comp hu
          filter_upwards [ht_lim.eventually (Iio_mem_nhds hgt)] with n hn
          simp only [rawShift_apply, ite_eq_left_iff, not_and]
          intro hnot
          exfalso
          exact hnot (Set.mem_Iio.1 hn) hs.2
        have h0 : rawShift t₀ g s = g (s - (t₀ : ℝ)) := by
          simp only [rawShift_apply, hgt, hs.2, and_self, ↓reduceIte]
        rw [h0]
        have hcont_s : Tendsto (fun n ↦ g (s - ((u n : ℝ≥0) : ℝ))) atTop
            (nhds (g (s - (t₀ : ℝ)))) :=
          (g.continuous.tendsto _).comp
            (tendsto_const_nhds.sub (NNReal.continuous_coe.tendsto t₀ |>.comp hu))
        refine Tendsto.congr' ?_ (sub_self (g (s - (t₀ : ℝ))) ▸ hcont_s.sub tendsto_const_nhds)
        filter_upwards [hev] with n hn
        rw [hn]
    exact (eNorm_zero : ‖(0 : ℝ)‖ₑ = 0) ▸ (continuous_eNorm.tendsto (0 : ℝ)).comp hpt
  have h_int_lim := tendsto_lintegral_of_dominated_convergence
    (fun _ ↦ ENNReal.ofReal (2 * ‖g‖)) hF_meas h_bound h_fin h_ae
  rw [lintegral_zero] at h_int_lim
  have h_dist_eq : ∀ n : ℕ, dist (shiftL1Semigroup (u n) y) (shiftL1Semigroup t₀ y) =
      (∫⁻ s, F n s ∂unitIntervalMeasure).toReal := by
    intro n
    rw [dist_eq_norm, Lp.norm_def]
    have hae_n : ((shiftL1Semigroup (u n) y - shiftL1Semigroup t₀ y : L1Unit) : ℝ → ℝ) =ᵐ[
        unitIntervalMeasure] fun s ↦ rawShift (u n) g s - rawShift t₀ g s := by
      have hsub := Lp.coeFn_sub (shiftL1Semigroup (u n) y) (shiftL1Semigroup t₀ y)
      have h1 := shiftL1Semigroup_coeFn (u n) y
      have h2 := shiftL1Semigroup_coeFn t₀ y
      have hg_ae : (y : ℝ → ℝ) =ᵐ[unitIntervalMeasure] g :=
        BoundedContinuousFunction.coeFn_toLp 1 unitIntervalMeasure ℝ g
      have h1' := rawShift_ae_eq (t := u n) (Lp.aestronglyMeasurable y)
        g.continuous.aestronglyMeasurable hg_ae
      have h2' := rawShift_ae_eq (t := t₀) (Lp.aestronglyMeasurable y)
        g.continuous.aestronglyMeasurable hg_ae
      filter_upwards [hsub, h1, h2, h1', h2'] with s hs hs1 hs2 hs1' hs2'
      rw [hs, Pi.sub_apply, hs1, hs2, hs1', hs2']
    rw [eLpNorm_congr_ae hae_n]
    change (eLpNorm (rawShift (u n) g - rawShift t₀ g) 1 unitIntervalMeasure).toReal =
      (∫⁻ s, F n s ∂unitIntervalMeasure).toReal
    rw [eLpNorm_one_eq_lintegral_eNorm ((rawShift_aestronglyMeasurable
        g.continuous.aestronglyMeasurable).sub
        (rawShift_aestronglyMeasurable g.continuous.aestronglyMeasurable))]
    rfl
  have h_toReal : Tendsto (fun n ↦ (∫⁻ s, F n s ∂unitIntervalMeasure).toReal)
      atTop (nhds 0) :=
    (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h_int_lim
  rw [← funext h_dist_eq] at h_toReal
  exact h_toReal

/-- `shiftL1Semigroup` is a 1-Lipschitz (bounded) dynamical system on `L¹(0, 1)`. -/
theorem shiftL1Semigroup_isDynamicalSystem :
    IsDynamicalSystem shiftL1Semigroup ∧
      IsBoundedDynamicalSystem shiftL1Semigroup := by
  have hbdd : IsBoundedDynamicalSystem shiftL1Semigroup :=
    isBoundedDynamicalSystem_iff.2 ⟨1, le_rfl, fun t x₁ x₂ ↦ by
      rw [one_mul, dist_eq_norm, dist_eq_norm]
      exact norm_shiftL1Semigroup_sub_le t x₁ x₂⟩
  have hcont_orbit : ∀ x : L1Unit, Continuous (fun t : ℝ≥0 ↦ shiftL1Semigroup t x) := by
    intro x
    rw [Metric.continuous_iff]
    intro t₀ ε hε
    have hdense :=
      BoundedContinuousFunction.toLp_denseRange ℝ unitIntervalMeasure ℝ ENNReal.one_ne_top
    obtain ⟨g, hg⟩ := hdense.exists_dist_lt x (by positivity : 0 < ε / 3)
    rw [dist_eq_norm] at hg
    let y : L1Unit := BoundedContinuousFunction.toLp 1 unitIntervalMeasure ℝ g
    obtain ⟨δ, hδ, hy_cont⟩ := Metric.continuous_iff.1
      (continuous_shiftL1Semigroup_toLp_bcf g) t₀ (ε / 3) (by positivity)
    refine ⟨δ, hδ, fun t ht ↦ ?_⟩
    have h1 : dist (shiftL1Semigroup t x) (shiftL1Semigroup t y) < ε / 3 := by
      rw [dist_eq_norm]
      exact (norm_shiftL1Semigroup_sub_le t x y).trans_lt hg
    have h2 : dist (shiftL1Semigroup t y) (shiftL1Semigroup t₀ y) < ε / 3 := hy_cont t ht
    have h3 : dist (shiftL1Semigroup t₀ y) (shiftL1Semigroup t₀ x) < ε / 3 := by
      rw [dist_comm, dist_eq_norm]
      exact (norm_shiftL1Semigroup_sub_le t₀ x y).trans_lt hg
    calc
      dist (shiftL1Semigroup t x) (shiftL1Semigroup t₀ x) ≤
          dist (shiftL1Semigroup t x) (shiftL1Semigroup t y) +
            dist (shiftL1Semigroup t y) (shiftL1Semigroup t₀ y) +
            dist (shiftL1Semigroup t₀ y) (shiftL1Semigroup t₀ x) :=
        dist_triangle4 _ _ _ _
      _ < ε / 3 + ε / 3 + ε / 3 := add_lt_add (add_lt_add h1 h2) h3
      _ = ε := by ring
  have hS : IsDynamicalSystem shiftL1Semigroup :=
    isDynamicalSystem_iff.2
      ⟨fun t ↦ Metric.continuous_iff.2 fun x ε hε ↦ ⟨ε, hε, fun x' hx' ↦ by
        rw [dist_eq_norm] at hx' ⊢
        exact (norm_shiftL1Semigroup_sub_le t x' x).trans_lt hx'⟩,
       shiftL1Semigroup_zero,
       shiftL1Semigroup_add,
       hcont_orbit⟩
  exact ⟨hS, hbdd⟩

/-- Every positive trajectory `u` of `shiftL1Semigroup` vanishes for `t ≥ 1`, is `1`-periodic on
`[1, ∞)`, has compact range, and has equicontinuous restriction of `shiftL1Semigroup` to
`Set.range u`. -/
theorem shiftL1Semigroup_positiveTrajectory_properties {u : ℝ≥0 → L1Unit}
    (hu : IsPositiveTrajectory shiftL1Semigroup u) :
    (∀ t : ℝ≥0, 1 ≤ (t : ℝ) → u t = 0) ∧
      IsEventuallyPeriodicOn u 1 1 ∧
      IsCompact (Set.range u) ∧
      IsEquicontinuousOn shiftL1Semigroup (Set.range u) := by
  have hvanish : ∀ t : ℝ≥0, 1 ≤ (t : ℝ) → u t = 0 := by
    intro t ht
    rw [hu.eq_apply_zero t, shiftL1Semigroup_of_one_le ht]
  have hper : IsEventuallyPeriodicOn u 1 1 := by
    rw [isEventuallyPeriodicOn_iff]
    intro t ht
    have ht1 : 1 ≤ (t : ℝ) := NNReal.coe_le_coe.2 ht
    have ht2 : 1 ≤ ((t + 1 : ℝ≥0) : ℝ) := by
      rw [NNReal.coe_add, NNReal.coe_one]
      linarith
    rw [hvanish (t + 1) ht2, hvanish t ht1]
  have hrange_eq : Set.range u = u '' Set.Icc 0 1 := by
    refine Set.Subset.antisymm ?_ (Set.image_subset_range _ _)
    rintro _ ⟨t, rfl⟩
    rcases le_total t 1 with hle | hge
    · exact ⟨t, ⟨bot_le, hle⟩, rfl⟩
    · refine ⟨1, ⟨bot_le, le_rfl⟩, ?_⟩
      rw [hvanish 1 le_rfl, hvanish t (NNReal.coe_le_coe.2 hge)]
  obtain ⟨hS, hbdd⟩ := shiftL1Semigroup_isDynamicalSystem
  have hcomp : IsCompact (Set.range u) := by
    rw [hrange_eq]
    exact isCompact_Icc.image (hu.continuous hS)
  have heq : IsEquicontinuousOn shiftL1Semigroup (Set.range u) := by
    rw [isEquicontinuousOn_iff]
    intro ε hε
    obtain ⟨M, hM1, hM⟩ := isBoundedDynamicalSystem_iff.1 hbdd
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
    refine ⟨ε / M, div_pos hε hM_pos, fun x₁ _ x₂ _ hx t ↦ ?_⟩
    exact (hM t x₁ x₂).trans ((mul_le_mul_of_nonneg_left hx hM_pos.le).trans_eq
      (mul_div_cancel₀ _ hM_pos.ne'))
  exact ⟨hvanish, hper, hcomp, heq⟩

/-- The unique complete trajectory of `shiftL1Semigroup` is the zero trajectory. -/
theorem shiftL1Semigroup_completeTrajectory_eq_zero {v : ℝ → L1Unit}
    (hv : IsCompleteTrajectory shiftL1Semigroup v) : v = 0 := by
  ext t
  have harg : t = (t - 1) + ((1 : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_one]
    ring
  rw [Pi.zero_apply, harg, isCompleteTrajectory_iff.1 hv (t - 1) 1,
    shiftL1Semigroup_of_one_le (by simp)]

/-- **Remark 5.6 universal non-extendability**: a positive trajectory `u` of `shiftL1Semigroup`
is extendable to a periodic complete trajectory if and only if `u = 0`. -/
theorem shiftL1Semigroup_isExtendable_iff_eq_zero {u : ℝ≥0 → L1Unit}
    (hu : IsPositiveTrajectory shiftL1Semigroup u) :
    IsExtendableToPeriodicCompleteTrajectory shiftL1Semigroup u ↔ u = 0 := by
  rw [isExtendableToPeriodicCompleteTrajectory_iff]
  constructor
  · rintro ⟨v, _, _, _, hv_traj, hv_ext⟩
    have hv_zero : v = 0 := shiftL1Semigroup_completeTrajectory_eq_zero hv_traj
    ext t
    rw [hu.eq_apply_zero t, ← hv_ext 0, hv_zero, Pi.zero_apply,
      shiftL1Semigroup_apply_zero, Pi.zero_apply]
  · rintro rfl
    refine ⟨0, 1, zero_lt_one, fun _ ↦ rfl, ?_, fun _ ↦ rfl⟩
    rw [isCompleteTrajectory_iff]
    intro t τ
    simpa only [Pi.zero_apply] using (shiftL1Semigroup_apply_zero τ).symm

/-- **Remark 5.6 counterexample**: the positive trajectory `u t = shiftL1Semigroup t 1` in
`L¹(0, 1)` starts at a unit-norm element (`‖u 0‖ = 1`), is `1`-periodic on `[1, ∞)`
(`t₀ = 1 > 0`), has compact range, and has equicontinuous restriction of `shiftL1Semigroup` to
`Set.range u`, yet is **not** extendable to any periodic complete trajectory of
`shiftL1Semigroup`. -/
theorem remark_5_6_nonextendable_witness :
    let x₀ : L1Unit := BoundedContinuousFunction.toLp 1 unitIntervalMeasure ℝ 1
    let u : ℝ≥0 → L1Unit := fun t ↦ shiftL1Semigroup t x₀
    IsPositiveTrajectory shiftL1Semigroup u ∧
      ‖u 0‖ = 1 ∧
      IsEventuallyPeriodicOn u 1 1 ∧
      IsCompact (Set.range u) ∧
      IsEquicontinuousOn shiftL1Semigroup (Set.range u) ∧
      ¬ IsExtendableToPeriodicCompleteTrajectory shiftL1Semigroup u := by
  intro x₀ u
  obtain ⟨hS, _⟩ := shiftL1Semigroup_isDynamicalSystem
  have hu : IsPositiveTrajectory shiftL1Semigroup u := hS.isPositiveTrajectory_orbit x₀
  obtain ⟨_, hper, hcomp, heq⟩ := shiftL1Semigroup_positiveTrajectory_properties hu
  have hnorm0 : ‖u 0‖ = 1 := by
    have hu0 : u 0 = x₀ := shiftL1Semigroup_zero x₀
    rw [hu0, Lp.norm_def]
    have hae : (x₀ : ℝ → ℝ) =ᵐ[unitIntervalMeasure] (1 : ℝ →ᵇ ℝ) := by
      change (BoundedContinuousFunction.toLp 1 unitIntervalMeasure ℝ 1 : ℝ → ℝ) =ᵐ[
        unitIntervalMeasure] (1 : ℝ →ᵇ ℝ)
      exact BoundedContinuousFunction.coeFn_toLp 1 unitIntervalMeasure ℝ 1
    rw [eLpNorm_congr_ae hae]
    change (eLpNorm (fun _ : ℝ ↦ (1 : ℝ)) 1 unitIntervalMeasure).toReal = 1
    rw [eLpNorm_one_eq_lintegral_eNorm aestronglyMeasurable_const]
    simp [Real.volume_Ioo]
  have hnot_ext : ¬ IsExtendableToPeriodicCompleteTrajectory shiftL1Semigroup u := by
    rw [shiftL1Semigroup_isExtendable_iff_eq_zero hu]
    intro hu0
    have h0 : u 0 = 0 := congrFun hu0 0
    rw [h0, norm_zero] at hnorm0
    norm_num at hnorm0
  exact ⟨hu, hnorm0, hper, hcomp, heq, hnot_ext⟩

end ShiftSemigroupProperties

end Papers.arxiv_2301_00263
