module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Colombo, Gianluca Crippa, Elio
   Marconi, Laura V. Spinolo, "An overview on the local limit of non-local conservation laws,
   and a new proof of a compactness estimate", arXiv:2311.14528,
   https://arxiv.org/abs/2311.14528. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_14528.KernelBounds

import PaperLib.Analysis.Convolution.HolderMollifier
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Truncated and Mollified Nonlocal Kernels for `arXiv:2311.14528`

This module constructs the truncated and smoothly mollified approximations `smoothTruncKernel` of
the rescaled look-ahead kernel `nonlocalKernel ε η`, together with uniform `L¹` translation and
derivative bounds needed in `WeakKernelRep.lean`:

* `kernelTrunc`: restriction of `kernelMeasRep ε η` to `(-R, 0)`.
* `smoothTruncKernel`: convolution of `kernelTrunc ε η R` with a 1D smooth radial bump `bump1D δ`.
* `integral_abs_smoothTruncKernel_add_sub_le`, `integral_abs_deriv_smoothTruncKernel_le`,
  `integral_abs_smoothTruncKernel_sub_kernelTrunc_le`,
  `tendsto_integral_abs_kernelTrunc_sub_kernelMeasRep`: uniform `2 * kernelBound η / ε` variation
  bounds and `L¹` convergence to `kernelMeasRep ε η`.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_14528

open Filter Function MeasureTheory Set
open scoped ContDiff Convolution Topology

section SmoothTruncKernel

private def bump1D (δ x : ℝ) : ℝ :=
  rescaledMollifier (normalizedRadialBump : ℝ → ℝ) δ x

private lemma bump1D_nonneg {δ : ℝ} (hδ : 0 ≤ δ) (x : ℝ) : 0 ≤ bump1D δ x :=
  rescaledMollifier_nonneg hδ normalizedRadialBump_nonneg x

private lemma bump1D_eq_zero_of_le_abs {δ : ℝ} (hδ : 0 < δ) {x : ℝ} (hx : δ ≤ |x|) :
    bump1D δ x = 0 :=
  rescaledMollifier_eq_zero_of_le_norm hδ
    (fun _ ↦ normalizedRadialBump_eq_zero_of_one_le_norm) (by simpa [Real.norm_eq_abs] using hx)

private lemma contDiff_bump1D (δ : ℝ) : ContDiff ℝ ∞ (bump1D δ) :=
  contDiff_rescaledMollifier δ contDiff_normalizedRadialBump

private lemma hasCompactSupport_bump1D {δ : ℝ} (hδ : 0 < δ) : HasCompactSupport (bump1D δ) :=
  hasCompactSupport_rescaledMollifier hδ fun _ ↦ normalizedRadialBump_eq_zero_of_one_le_norm

private lemma integrable_bump1D {δ : ℝ} (hδ : 0 < δ) : Integrable (bump1D δ) volume :=
  integrable_rescaledMollifier hδ integrable_normalizedRadialBump

private lemma integral_bump1D {δ : ℝ} (hδ : 0 < δ) : ∫ x : ℝ, bump1D δ x = 1 :=
  (integral_rescaledMollifier hδ).trans integral_normalizedRadialBump

/-- Spatial truncation of `kernelMeasRep ε η` to `(-R, 0)`. -/
def kernelTrunc (ε : ℝ) (η : ℝ → ℝ) (R x : ℝ) : ℝ :=
  (Ioo (-R) 0).indicator (kernelMeasRep ε η) x

/-- Definitional unfolding of `kernelTrunc`. -/
theorem kernelTrunc_def (ε : ℝ) (η : ℝ → ℝ) (R x : ℝ) :
    kernelTrunc ε η R x = (Ioo (-R) 0).indicator (kernelMeasRep ε η) x := by rfl

private def truncMonoExt (ε : ℝ) (η : ℝ → ℝ) (R x : ℝ) : ℝ :=
  if x ≤ -R then 0 else if x < 0 then kernelExt η (x / ε) else kernelSup η

private lemma truncMonoExt_mono {ε : ℝ} (hε : 0 < ε) {η : ℝ → ℝ} (hη : IsAdmissibleKernel η)
    (R : ℝ) : Monotone (truncMonoExt ε η R) := by
  intro a b hab
  simp only [truncMonoExt]
  split_ifs with ha1 hb1 hb2 ha2 hb3 hb4
  · exact le_rfl
  · exact (hη.kernelExt_bounds _).1
  · exact hη.kernelSup_nonneg
  · linarith
  · exact hη.monotone_kernelExt (div_le_div_of_nonneg_right hab hε.le)
  · have hle : kernelExt η (a / ε) ≤ kernelExt η 0 :=
      hη.monotone_kernelExt (div_neg_of_neg_of_pos ha2 hε).le
    simpa [kernelExt_def] using hle
  · linarith
  · linarith
  · exact le_rfl

private lemma truncMonoExt_bounds (ε : ℝ) {η : ℝ → ℝ} (hη : IsAdmissibleKernel η)
    (R x : ℝ) : 0 ≤ truncMonoExt ε η R x ∧ truncMonoExt ε η R x ≤ kernelBound η := by
  simp only [truncMonoExt]
  split_ifs with h1 h2
  · exact ⟨le_rfl, kernelBound_nonneg η⟩
  · exact hη.kernelExt_bounds _
  · exact ⟨hη.kernelSup_nonneg, hη.kernelSup_le_kernelBound⟩

private lemma kernelTrunc_eq {ε : ℝ} (hε : 0 < ε) {η : ℝ → ℝ} (hη : IsAdmissibleKernel η)
    {R : ℝ} (_hR : 0 < R) (x : ℝ) :
    kernelTrunc ε η R x =
      (1 / ε) * (truncMonoExt ε η R x - (Ici 0).indicator (fun _ ↦ kernelSup η) x) := by
  rw [kernelTrunc_def]
  simp only [truncMonoExt]
  by_cases h1 : x ≤ -R
  · have hnot2 : x ∉ Ici (0 : ℝ) := fun hm ↦ by linarith [mem_Ici.mp hm]
    simp [Set.indicator_of_notMem hnot2, h1]
  · push Not at h1
    by_cases h2 : x < 0
    · have hmem : x ∈ Ioo (-R) 0 := ⟨h1, h2⟩
      have hnot_ind : x ∉ Ici (0 : ℝ) := fun hm ↦ by linarith [mem_Ici.mp hm]
      have hdiv_neg : x / ε < 0 := div_neg_of_neg_of_pos h2 hε
      simp only [Set.indicator_of_mem hmem, Set.indicator_of_notMem hnot_ind,
        not_le.mpr h1, ↓reduceIte, h2, sub_zero]
      rw [← hη.nonlocalKernel_eq_kernelMeasRep_of_ne_zero hε h2.ne,
        nonlocalKernel_apply, kernelExt_def]
      simp [hdiv_neg]
    · push Not at h2
      have hmem_i : x ∈ Ici (0 : ℝ) := mem_Ici.mpr h2
      simp [Set.indicator_of_mem hmem_i, not_le.mpr h1, not_lt.mpr h2]

/-- `kernelTrunc ε η R` is non-negative everywhere. -/
theorem kernelTrunc_nonneg {ε : ℝ} (hε : 0 < ε) {η : ℝ → ℝ} (hη : IsAdmissibleKernel η)
    (R x : ℝ) : 0 ≤ kernelTrunc ε η R x := by
  rw [kernelTrunc_def]
  exact Set.indicator_nonneg (fun _ _ ↦ (hη.integrable_kernelMeasRep hε).2.2 _) x

/-- `kernelTrunc ε η R x ≤ kernelBound η / ε` everywhere for `0 < R`. -/
theorem kernelTrunc_le {ε : ℝ} (hε : 0 < ε) {η : ℝ → ℝ} (hη : IsAdmissibleKernel η)
    {R : ℝ} (hR : 0 < R) (x : ℝ) : kernelTrunc ε η R x ≤ kernelBound η / ε := by
  rw [kernelTrunc_eq hε hη hR x]
  have h1 := truncMonoExt_bounds ε hη R x
  have h2 : 0 ≤ (Ici (0 : ℝ)).indicator (fun _ ↦ kernelSup η) x :=
    Set.indicator_nonneg (fun _ _ ↦ hη.kernelSup_nonneg) x
  calc (1 / ε) * (truncMonoExt ε η R x - (Ici 0).indicator (fun _ ↦ kernelSup η) x)
      ≤ (1 / ε) * kernelBound η := by gcongr; linarith
    _ = kernelBound η / ε := by ring

/-- `kernelTrunc ε η R` is Borel measurable. -/
theorem measurable_kernelTrunc {ε : ℝ} {η : ℝ → ℝ} (hη : IsAdmissibleKernel η) (R : ℝ) :
    Measurable (kernelTrunc ε η R) :=
  (hη.measurable_kernelMeasRep ε).indicator measurableSet_Ioo

/-- `kernelTrunc ε η R` is integrable. -/
theorem integrable_kernelTrunc {ε : ℝ} (hε : 0 < ε) {η : ℝ → ℝ} (hη : IsAdmissibleKernel η)
    (R : ℝ) : Integrable (kernelTrunc ε η R) volume := by
  refine (hη.integrable_kernelMeasRep hε).1.mono' (measurable_kernelTrunc hη R).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (kernelTrunc_nonneg hε hη R x)]
  by_cases hx : x ∈ Ioo (-R) 0
  · rw [kernelTrunc_def, Set.indicator_of_mem hx]
  · rw [kernelTrunc_def, Set.indicator_of_notMem hx]
    exact (hη.integrable_kernelMeasRep hε).2.2 x

/-- Uniform `L¹` translation bound for `kernelTrunc ε η R`. -/
theorem integral_abs_kernelTrunc_add_sub_le {ε : ℝ} (hε : 0 < ε) {η : ℝ → ℝ}
    (hη : IsAdmissibleKernel η) {R : ℝ} (hR : 0 < R) (h : ℝ) :
    Integrable (fun x : ℝ ↦ |kernelTrunc ε η R (x + h) - kernelTrunc ε η R x|) volume ∧
    ∫ x : ℝ, |kernelTrunc ε η R (x + h) - kernelTrunc ε η R x| ≤
      (2 * kernelBound η / ε) * |h| := by
  have hnonneg_h : ∀ h' : ℝ, 0 ≤ h' →
      Integrable (fun x : ℝ ↦ |kernelTrunc ε η R (x + h') - kernelTrunc ε η R x|) volume ∧
      ∫ x : ℝ, |kernelTrunc ε η R (x + h') - kernelTrunc ε η R x| ≤
        (2 * kernelBound η / ε) * h' := by
    intro h' hh'
    have hint : Integrable (fun x : ℝ ↦ |kernelTrunc ε η R (x + h') - kernelTrunc ε η R x|)
        volume := by
      refine ((integrable_kernelTrunc hε hη R).comp_add_right h').sub
        (integrable_kernelTrunc hε hη R) |>.norm.congr (Eventually.of_forall fun x ↦ ?_)
      simp [Real.norm_eq_abs]
    let m := truncMonoExt ε η R
    have hm_mono : Monotone m := truncMonoExt_mono hε hη R
    have hm_bd : ∀ z, 0 ≤ m z ∧ m z ≤ kernelBound η := truncMonoExt_bounds ε hη R
    let A : ℝ := -R - h' - 1
    let B : ℝ := 1
    have hAB : A ≤ B := by dsimp [A, B]; linarith
    have hm_out : ∀ x : ℝ, x ∉ Ioc A B → m (x + h') - m x = 0 := by
      intro x hx
      rw [mem_Ioc, not_and_or, not_lt, not_le] at hx
      rcases hx with hx1 | hx2
      · have h1 : x ≤ -R := by dsimp [A] at hx1; linarith
        have h2 : x + h' ≤ -R := by dsimp [A] at hx1; linarith
        simp [m, truncMonoExt, h1, h2]
      · have h1 : ¬ x ≤ -R := by dsimp [B] at hx2; linarith
        have h2 : ¬ x < 0 := by dsimp [B] at hx2; linarith
        have h3 : ¬ x + h' ≤ -R := by dsimp [B] at hx2; linarith
        have h4 : ¬ x + h' < 0 := by dsimp [B] at hx2; linarith
        simp [m, truncMonoExt, h1, h2, h3, h4]
    have hind_eq : ∀ x : ℝ,
        |(Ici (0 : ℝ)).indicator (fun _ ↦ kernelSup η) (x + h') -
          (Ici (0 : ℝ)).indicator (fun _ ↦ kernelSup η) x| =
        (Ico (-h') 0).indicator (fun _ ↦ kernelSup η) x := by
      intro x
      by_cases hx1 : x < -h'
      · have hnot1 : x + h' ∉ Ici (0 : ℝ) := fun hm ↦ by linarith [mem_Ici.mp hm]
        have hnot2 : x ∉ Ici (0 : ℝ) := fun hm ↦ by linarith [mem_Ici.mp hm]
        have hnot3 : x ∉ Ico (-h') 0 := fun hm ↦ by linarith [hm.1]
        simp [Set.indicator_of_notMem hnot1, Set.indicator_of_notMem hnot2,
          Set.indicator_of_notMem hnot3]
      · push Not at hx1
        by_cases hx2 : x < 0
        · have hmem1 : x + h' ∈ Ici (0 : ℝ) := mem_Ici.mpr (by linarith)
          have hnot2 : x ∉ Ici (0 : ℝ) := fun hm ↦ by linarith [mem_Ici.mp hm]
          have hmem3 : x ∈ Ico (-h') 0 := ⟨hx1, hx2⟩
          simp [Set.indicator_of_mem hmem1, Set.indicator_of_notMem hnot2,
            Set.indicator_of_mem hmem3, abs_of_nonneg hη.kernelSup_nonneg]
        · push Not at hx2
          have hmem1 : x + h' ∈ Ici (0 : ℝ) := mem_Ici.mpr (by linarith)
          have hmem2 : x ∈ Ici (0 : ℝ) := mem_Ici.mpr hx2
          have hnot3 : x ∉ Ico (-h') 0 := fun hm ↦ by linarith [hm.2]
          simp [Set.indicator_of_mem hmem1, Set.indicator_of_mem hmem2,
            Set.indicator_of_notMem hnot3]
    have hm_int : Integrable (fun x : ℝ ↦ (1 / ε) * (m (x + h') - m x)) volume := by
      have heq : (fun x : ℝ ↦ (1 / ε) * (m (x + h') - m x)) =
          (Ioc A B).indicator (fun x ↦ (1 / ε) * (m (x + h') - m x)) := by
        ext x; by_cases hx : x ∈ Ioc A B
        · rw [Set.indicator_of_mem hx]
        · rw [Set.indicator_of_notMem hx, hm_out x hx, mul_zero]
      rw [heq, integrable_indicator_iff measurableSet_Ioc]
      have hmeas_m : Measurable (fun x : ℝ ↦ (1 / ε) * (m (x + h') - m x)) :=
        measurable_const.mul
          (((hm_mono.comp (fun _ _ h ↦ by linarith : Monotone (· + h'))).measurable).sub
            hm_mono.measurable)
      refine (integrableOn_const (C := (1 / ε) * kernelBound η) measure_Ioc_lt_top.ne).mono'
        hmeas_m.aestronglyMeasurable.restrict (Eventually.of_forall fun x ↦ ?_)
      have hnn : 0 ≤ m (x + h') - m x := sub_nonneg.mpr (hm_mono (by linarith))
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (one_div_pos.mpr hε), abs_of_nonneg hnn]
      exact mul_le_mul_of_nonneg_left (by linarith [(hm_bd (x + h')).2, (hm_bd x).1])
        (one_div_nonneg.mpr hε.le)
    have hind_int :
        Integrable (fun x : ℝ ↦ (1 / ε) * (Ico (-h') 0).indicator (fun _ ↦ kernelSup η) x)
          volume := by
      have heq : (fun x : ℝ ↦ (1 / ε) * (Ico (-h') 0).indicator (fun _ ↦ kernelSup η) x) =
          (Ico (-h') 0).indicator (fun _ ↦ (1 / ε) * kernelSup η) := by
        ext x; by_cases hx : x ∈ Ico (-h') 0 <;> simp [hx]
      rw [heq, integrable_indicator_iff measurableSet_Ico]
      exact integrableOn_const measure_Ico_lt_top.ne
    have hdom : ∀ x : ℝ, |kernelTrunc ε η R (x + h') - kernelTrunc ε η R x| ≤
        (1 / ε) * (m (x + h') - m x) +
        (1 / ε) * (Ico (-h') 0).indicator (fun _ ↦ kernelSup η) x := fun x ↦ by
      rw [kernelTrunc_eq hε hη hR (x + h'), kernelTrunc_eq hε hη hR x, ← mul_sub, abs_mul,
        abs_of_pos (one_div_pos.mpr hε)]
      have hsub : (m (x + h') - (Ici 0).indicator (fun _ ↦ kernelSup η) (x + h')) -
            (m x - (Ici 0).indicator (fun _ ↦ kernelSup η) x) =
          (m (x + h') - m x) -
            ((Ici 0).indicator (fun _ ↦ kernelSup η) (x + h') -
              (Ici 0).indicator (fun _ ↦ kernelSup η) x) := by ring
      rw [hsub]
      have htri := abs_sub (m (x + h') - m x)
        ((Ici 0).indicator (fun _ ↦ kernelSup η) (x + h') -
          (Ici 0).indicator (fun _ ↦ kernelSup η) x)
      rw [abs_of_nonneg (sub_nonneg.mpr (hm_mono (by linarith))), hind_eq x] at htri
      calc (1 / ε) * |(m (x + h') - m x) - _|
          ≤ (1 / ε) * ((m (x + h') - m x) +
              (Ico (-h') 0).indicator (fun _ ↦ kernelSup η) x) :=
            mul_le_mul_of_nonneg_left htri (one_div_nonneg.mpr hε.le)
        _ = _ := by ring
    have hle_sum : ∫ x : ℝ, |kernelTrunc ε η R (x + h') - kernelTrunc ε η R x| ≤
        (∫ x : ℝ, (1 / ε) * (m (x + h') - m x)) +
          ∫ x : ℝ, (1 / ε) * (Ico (-h') 0).indicator (fun _ ↦ kernelSup η) x := by
      rw [← integral_add hm_int hind_int]
      exact integral_mono hint (hm_int.add hind_int) hdom
    have hm_le : ∫ x : ℝ, (1 / ε) * (m (x + h') - m x) ≤ (kernelBound η / ε) * h' := by
      have heq : ∫ x : ℝ, (1 / ε) * (m (x + h') - m x) =
          (1 / ε) * ∫ x in A..B, (m (x + h') - m x) := by
        rw [integral_const_mul, intervalIntegral.integral_of_le hAB,
          ← integral_indicator measurableSet_Ioc]
        congr 1; refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        by_cases hx : x ∈ Ioc A B
        · rw [Set.indicator_of_mem hx]
        · rw [Set.indicator_of_notMem hx]; exact hm_out x hx
      rw [heq]
      have hbd := integral_monotone_add_sub_le hm_mono hm_bd hh' A B hAB
      calc (1 / ε) * ∫ x in A..B, (m (x + h') - m x)
          ≤ (1 / ε) * (kernelBound η * h') :=
            mul_le_mul_of_nonneg_left hbd (one_div_nonneg.mpr hε.le)
        _ = (kernelBound η / ε) * h' := by ring
    have hind_le : ∫ x : ℝ, (1 / ε) * (Ico (-h') 0).indicator (fun _ ↦ kernelSup η) x ≤
        (kernelBound η / ε) * h' := by
      rw [integral_const_mul, integral_indicator measurableSet_Ico, setIntegral_const,
        smul_eq_mul, Real.volume_real_Ico_of_le (by linarith), sub_neg_eq_add, zero_add]
      calc (1 / ε) * (h' * kernelSup η)
          ≤ (1 / ε) * (h' * kernelBound η) := by
            gcongr; exact hη.kernelSup_le_kernelBound
        _ = (kernelBound η / ε) * h' := by ring
    refine ⟨hint, hle_sum.trans ?_⟩
    calc (∫ x : ℝ, (1 / ε) * (m (x + h') - m x)) +
          (∫ x : ℝ, (1 / ε) * (Ico (-h') 0).indicator (fun _ ↦ kernelSup η) x)
        ≤ (kernelBound η / ε) * h' + (kernelBound η / ε) * h' := add_le_add hm_le hind_le
      _ = (2 * kernelBound η / ε) * h' := by ring
  rcases le_total 0 h with hh | hh
  · simpa [abs_of_nonneg hh] using hnonneg_h h hh
  · obtain ⟨hint, hbd⟩ := hnonneg_h (-h) (neg_nonneg.mpr hh)
    have hint' : Integrable (fun x : ℝ ↦ |kernelTrunc ε η R (x + h) - kernelTrunc ε η R x|)
        volume := by
      have hcomp := hint.comp_add_right h
      refine hcomp.congr (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [add_assoc, add_neg_cancel, add_zero, abs_sub_comm]
    have hEq : ∫ x : ℝ, |kernelTrunc ε η R (x + h) - kernelTrunc ε η R x| =
        ∫ x : ℝ, |kernelTrunc ε η R (x + (-h)) - kernelTrunc ε η R x| := by
      rw [← integral_add_right_eq_self
        (fun y ↦ |kernelTrunc ε η R (y + (-h)) - kernelTrunc ε η R y|) h]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [add_assoc, add_neg_cancel, add_zero, abs_sub_comm]
    rw [hEq, abs_of_nonpos hh]
    exact ⟨hint', hbd⟩

/-- Smooth compactly supported approximation of `nonlocalKernel ε η` by truncating to `(-R, 0)`
and convolving with `bump1D δ`. -/
def smoothTruncKernel (ε : ℝ) (η : ℝ → ℝ) (R δ y : ℝ) : ℝ :=
  (bump1D δ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] kernelTrunc ε η R) y

private lemma smoothTruncKernel_def (ε : ℝ) (η : ℝ → ℝ) (R δ y : ℝ) :
    smoothTruncKernel ε η R δ y =
      (bump1D δ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] kernelTrunc ε η R) y := by rfl

private lemma smoothTruncKernel_apply (ε : ℝ) (η : ℝ → ℝ) (R δ y : ℝ) :
    smoothTruncKernel ε η R δ y = ∫ ξ : ℝ, bump1D δ ξ * kernelTrunc ε η R (y - ξ) := by
  rw [smoothTruncKernel_def, convolution_lsmul]
  simp only [smul_eq_mul]

/-- `smoothTruncKernel ε η R δ` is `C^∞` for `0 < ε` and `0 < δ`. -/
theorem smoothTruncKernel_contDiff {ε : ℝ} (hε : 0 < ε) {η : ℝ → ℝ} (hη : IsAdmissibleKernel η)
    (R : ℝ) {δ : ℝ} (hδ : 0 < δ) : ContDiff ℝ ∞ (smoothTruncKernel ε η R δ) :=
  (hasCompactSupport_bump1D hδ).contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
    (contDiff_bump1D δ) (integrable_kernelTrunc hε hη R).locallyIntegrable

/-- Vanishing outside `[-(R + δ), δ]` for `smoothTruncKernel`. -/
theorem smoothTruncKernel_eq_zero_of_notMem {R δ : ℝ} (hδ : 0 < δ) (ε : ℝ) (η : ℝ → ℝ) {y : ℝ}
    (hy : y ∉ Icc (-(R + δ)) δ) : smoothTruncKernel ε η R δ y = 0 := by
  rw [smoothTruncKernel_apply]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun ξ ↦ ?_)
  by_cases hξ : δ ≤ |ξ|
  · dsimp only; rw [bump1D_eq_zero_of_le_abs hδ hξ, zero_mul]; rfl
  · push Not at hξ
    have hnot : y - ξ ∉ Ioo (-R) 0 := by
      intro hm
      apply hy
      exact ⟨by linarith [(abs_lt.mp hξ).1, hm.1], by linarith [(abs_lt.mp hξ).2, hm.2]⟩
    dsimp only; rw [kernelTrunc_def, Set.indicator_of_notMem hnot, mul_zero]; rfl

/-- `smoothTruncKernel ε η R δ` has compact support for `0 < δ`. -/
theorem hasCompactSupport_smoothTruncKernel (ε : ℝ) (η : ℝ → ℝ) (R : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    HasCompactSupport (smoothTruncKernel ε η R δ) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun _ hy ↦ by
    by_contra hnot
    exact hy (smoothTruncKernel_eq_zero_of_notMem hδ ε η hnot)

/-- `smoothTruncKernel ε η R δ` is non-negative everywhere. -/
theorem smoothTruncKernel_nonneg {ε : ℝ} (hε : 0 < ε) {η : ℝ → ℝ} (hη : IsAdmissibleKernel η)
    (R : ℝ) {δ : ℝ} (hδ : 0 < δ) (y : ℝ) : 0 ≤ smoothTruncKernel ε η R δ y := by
  rw [smoothTruncKernel_apply]
  exact integral_nonneg fun ξ ↦ mul_nonneg (bump1D_nonneg hδ.le ξ) (kernelTrunc_nonneg hε hη R _)

/-- Uniform `L¹` translation bound for `smoothTruncKernel`. -/
theorem integral_abs_smoothTruncKernel_add_sub_le {ε : ℝ} (hε : 0 < ε)
    {η : ℝ → ℝ} (hη : IsAdmissibleKernel η) {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ) (h : ℝ) :
    ∫ y : ℝ, |smoothTruncKernel ε η R δ (y + h) - smoothTruncKernel ε η R δ y| ≤
      (2 * kernelBound η / ε) * |h| := by
  have hint_shift : ∀ z : ℝ,
      Integrable (fun ξ : ℝ ↦ bump1D δ ξ * kernelTrunc ε η R (z - ξ)) volume := fun z ↦
    ((hasCompactSupport_bump1D hδ).convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
      (contDiff_bump1D δ).continuous
      (integrable_kernelTrunc hε hη R).locallyIntegrable z).integrable
  have hdiff_pt : ∀ y : ℝ, |smoothTruncKernel ε η R δ (y + h) - smoothTruncKernel ε η R δ y| ≤
      ∫ ξ : ℝ, bump1D δ ξ * |kernelTrunc ε η R (y + h - ξ) - kernelTrunc ε η R (y - ξ)| := by
    intro y
    rw [smoothTruncKernel_apply, smoothTruncKernel_apply,
      ← integral_sub (hint_shift (y + h)) (hint_shift y)]
    have heq : (fun ξ : ℝ ↦ bump1D δ ξ * kernelTrunc ε η R (y + h - ξ) -
          bump1D δ ξ * kernelTrunc ε η R (y - ξ)) =
        fun ξ ↦ bump1D δ ξ * (kernelTrunc ε η R (y + h - ξ) - kernelTrunc ε η R (y - ξ)) := by
      ext ξ; ring
    rw [heq, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (bump1D_nonneg hδ.le ξ)]
  let F : ℝ → ℝ → ℝ := fun y ξ ↦
    bump1D δ ξ * |kernelTrunc ε η R (y + h - ξ) - kernelTrunc ε η R (y - ξ)|
  have hF_meas : Measurable (uncurry F) := by
    have hm1 : Measurable (fun p : ℝ × ℝ ↦ bump1D δ p.2) :=
      (contDiff_bump1D δ).continuous.measurable.comp measurable_snd
    have hm2 : Measurable (fun p : ℝ × ℝ ↦ kernelTrunc ε η R (p.1 + h - p.2)) :=
      (measurable_kernelTrunc hη R).comp ((measurable_fst.add_const h).sub measurable_snd)
    have hm3 : Measurable (fun p : ℝ × ℝ ↦ kernelTrunc ε η R (p.1 - p.2)) :=
      (measurable_kernelTrunc hη R).comp (measurable_fst.sub measurable_snd)
    exact hm1.mul (continuous_abs.measurable.comp (hm2.sub hm3))
  let Ay : ℝ := -(R + δ + |h| + 1)
  let By : ℝ := δ + |h| + 1
  have hF_supp : ∀ p : ℝ × ℝ, p ∉ Icc Ay By ×ˢ Icc (-δ) δ → F p.1 p.2 = 0 := by
    intro ⟨y, ξ⟩ hp
    dsimp [F]
    by_cases hξ : δ ≤ |ξ|
    · rw [bump1D_eq_zero_of_le_abs hδ hξ, zero_mul]
    · push Not at hξ
      have hξ_mem : ξ ∈ Icc (-δ) δ := ⟨(abs_lt.mp hξ).1.le, (abs_lt.mp hξ).2.le⟩
      have hy_not : y ∉ Icc Ay By := fun hy ↦ hp ⟨hy, hξ_mem⟩
      rw [mem_Icc, not_and_or, not_le] at hy_not
      rcases hy_not with hy_lo | hy_hi
      · have h1 : y + h - ξ ∉ Ioo (-R) 0 := fun hm ↦ by
          have := (abs_lt.mp hξ).1; have := le_abs_self h
          dsimp [Ay] at hy_lo; linarith [hm.1]
        have h2 : y - ξ ∉ Ioo (-R) 0 := fun hm ↦ by
          have := (abs_lt.mp hξ).1; have := abs_nonneg h
          dsimp [Ay] at hy_lo; linarith [hm.1]
        simp [kernelTrunc_def, Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
      · have h1 : y + h - ξ ∉ Ioo (-R) 0 := fun hm ↦ by
          have := (abs_lt.mp hξ).2; have := neg_abs_le h
          dsimp [By] at hy_hi; linarith [hm.2]
        have h2 : y - ξ ∉ Ioo (-R) 0 := fun hm ↦ by
          have := (abs_lt.mp hξ).2; have := abs_nonneg h
          dsimp [By] at hy_hi; linarith [hm.2]
        simp [kernelTrunc_def, Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
  obtain ⟨C_b, hC_b⟩ :=
    (contDiff_bump1D δ).continuous.bounded_above_of_compact_support (hasCompactSupport_bump1D hδ)
  let C_F : ℝ := max C_b 0 * (2 * kernelBound η / ε)
  have hF_int : Integrable (uncurry F) (volume.prod volume) := by
    let S : Set (ℝ × ℝ) := Icc Ay By ×ˢ Icc (-δ) δ
    have hS_fin : (volume.prod volume) S < ⊤ := by
      dsimp [S]; rw [Measure.prod_prod]
      exact ENNReal.mul_lt_top measure_Icc_lt_top measure_Icc_lt_top
    have heq : uncurry F = S.indicator (uncurry F) := by
      ext p; by_cases hp : p ∈ S
      · rw [Set.indicator_of_mem hp]
      · rw [Set.indicator_of_notMem hp]; exact hF_supp p hp
    rw [heq, integrable_indicator_iff (measurableSet_Icc.prod measurableSet_Icc)]
    refine (integrableOn_const (C := C_F) hS_fin.ne).mono' hF_meas.aestronglyMeasurable.restrict
      (Eventually.of_forall fun p ↦ ?_)
    dsimp [uncurry, F]
    have hb_bd : |bump1D δ p.2| ≤ max C_b 0 :=
      ((Real.norm_eq_abs _).symm.trans_le (hC_b p.2)).trans (le_max_left _ _)
    have hk_bd : |kernelTrunc ε η R (p.1 + h - p.2) - kernelTrunc ε η R (p.1 - p.2)| ≤
        2 * kernelBound η / ε := by
      have h1 := kernelTrunc_le hε hη hR (p.1 + h - p.2)
      have h1n := kernelTrunc_nonneg hε hη R (p.1 + h - p.2)
      have h2 := kernelTrunc_le hε hη hR (p.1 - p.2)
      have h2n := kernelTrunc_nonneg hε hη R (p.1 - p.2)
      have h2x : 2 * kernelBound η / ε = kernelBound η / ε + kernelBound η / ε := by ring
      rw [h2x, abs_le]
      exact ⟨by linarith, by linarith⟩
    change |(bump1D δ p.2) *
        (|kernelTrunc ε η R (p.1 + h - p.2) - kernelTrunc ε η R (p.1 - p.2)|)| ≤ C_F
    rw [abs_mul, abs_abs]
    exact mul_le_mul hb_bd hk_bd (abs_nonneg _) (le_max_right _ _)
  have hint_lhs : Integrable
      (fun y : ℝ ↦ |smoothTruncKernel ε η R δ (y + h) - smoothTruncKernel ε η R δ y|) volume :=
    ((smoothTruncKernel_contDiff hε hη R hδ).continuous.comp
      (continuous_id.add continuous_const) |>.sub
        (smoothTruncKernel_contDiff hε hη R hδ).continuous).abs.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := Ay) (b := By))
        fun y hy ↦ by
          by_contra hnot
          have h1 : y + h ∉ Icc (-(R + δ)) δ := fun hm ↦ hnot
            ⟨by dsimp [Ay]; linarith [hm.1, le_abs_self h],
             by dsimp [By]; linarith [hm.2, neg_le_abs h]⟩
          have h2 : y ∉ Icc (-(R + δ)) δ := fun hm ↦ hnot
            ⟨by dsimp [Ay]; linarith [hm.1, abs_nonneg h],
             by dsimp [By]; linarith [hm.2, abs_nonneg h]⟩
          exact hy (by simp [smoothTruncKernel_eq_zero_of_notMem hδ ε η h1,
            smoothTruncKernel_eq_zero_of_notMem hδ ε η h2]))
  have hmono_int : ∫ y : ℝ, |smoothTruncKernel ε η R δ (y + h) - smoothTruncKernel ε η R δ y| ≤
      ∫ y : ℝ, ∫ ξ : ℝ, F y ξ :=
    integral_mono hint_lhs hF_int.integral_prod_left hdiff_pt
  rw [integral_integral_swap hF_int] at hmono_int
  have hinner : ∀ ξ : ℝ, ∫ y : ℝ, F y ξ =
      bump1D δ ξ * ∫ y : ℝ, |kernelTrunc ε η R (y + h) - kernelTrunc ε η R y| := by
    intro ξ
    dsimp [F]
    rw [integral_const_mul]
    congr 1
    rw [← integral_sub_right_eq_self
      (fun z ↦ |kernelTrunc ε η R (z + h) - kernelTrunc ε η R z|) ξ]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    ring_nf
  simp_rw [hinner] at hmono_int
  rw [integral_mul_const, integral_bump1D hδ, one_mul] at hmono_int
  exact hmono_int.trans (integral_abs_kernelTrunc_add_sub_le hε hη hR h).2

/-- Uniform `L¹` derivative bound `∫ |deriv (smoothTruncKernel ε η R δ)| ≤ 2 M_η / ε`. -/
theorem integral_abs_deriv_smoothTruncKernel_le {ε : ℝ} (hε : 0 < ε)
    {η : ℝ → ℝ} (hη : IsAdmissibleKernel η) {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ) :
    ∫ y : ℝ, |deriv (smoothTruncKernel ε η R δ) y| ≤ 2 * kernelBound η / ε := by
  let κ := smoothTruncKernel ε η R δ
  have hκ_diff : ContDiff ℝ ∞ κ := smoothTruncKernel_contDiff hε hη R hδ
  have hκ'_cont : Continuous (deriv κ) := hκ_diff.continuous_deriv (by simp)
  have hκ'_supp : HasCompactSupport (deriv κ) :=
    (hasCompactSupport_smoothTruncKernel ε η R hδ).deriv
  obtain ⟨Cd, hCd⟩ := hκ'_cont.bounded_above_of_compact_support hκ'_supp
  let S : Set ℝ := Icc (-(R + δ + 2)) (δ + 2)
  have hS_fin : volume S < ⊤ := measure_Icc_lt_top
  let hSeq (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  let qSeq (n : ℕ) (y : ℝ) : ℝ := |(κ (y + hSeq n) - κ y) / hSeq n|
  have hq_out : ∀ n : ℕ, ∀ y : ℝ, y ∉ S → qSeq n y = 0 := by
    intro n y hy
    have hh_pos : 0 < hSeq n := by dsimp [hSeq]; positivity
    have hh_le : hSeq n ≤ 1 := by
      dsimp [hSeq]
      exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
    have h1 : y + hSeq n ∉ Icc (-(R + δ)) δ := fun hm ↦ hy
      ⟨by linarith [hm.1], by linarith [hm.2]⟩
    have h2 : y ∉ Icc (-(R + δ)) δ := fun hm ↦ hy
      ⟨by linarith [hm.1], by linarith [hm.2]⟩
    dsimp [qSeq, κ]
    rw [smoothTruncKernel_eq_zero_of_notMem hδ ε η h1,
      smoothTruncKernel_eq_zero_of_notMem hδ ε η h2, sub_self, zero_div, abs_zero]
  have hq_bd : ∀ n : ℕ, ∀ y : ℝ, qSeq n y ≤ S.indicator (fun _ ↦ max Cd 0) y := by
    intro n y
    by_cases hy : y ∈ S
    · rw [Set.indicator_of_mem hy]
      have hh_pos : 0 < hSeq n := by dsimp [hSeq]; positivity
      have hmvt : ‖κ (y + hSeq n) - κ y‖ ≤ max Cd 0 * ‖(y + hSeq n) - y‖ := by
        refine convex_univ.norm_image_sub_le_of_norm_deriv_le
          (fun z _ ↦ hκ_diff.differentiable (by simp) z) (fun z _ ↦ ?_)
          (mem_univ y) (mem_univ (y + hSeq n))
        exact (hCd z).trans (le_max_left _ _)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, add_sub_cancel_left, abs_of_pos hh_pos] at hmvt
      dsimp [qSeq]
      rw [abs_div, abs_of_pos hh_pos]
      exact (div_le_iff₀ hh_pos).mpr hmvt
    · rw [Set.indicator_of_notMem hy, hq_out n y hy]
  have hdom_int : Integrable (S.indicator (fun _ : ℝ ↦ max Cd 0)) volume := by
    rw [integrable_indicator_iff measurableSet_Icc]
    exact integrableOn_const hS_fin.ne
  have hq_meas : ∀ n : ℕ, AEStronglyMeasurable (qSeq n) volume := fun n ↦
    (((hκ_diff.continuous.comp (continuous_id.add continuous_const)).sub
      hκ_diff.continuous).div_const _).abs.aestronglyMeasurable
  have hq_lim : ∀ y : ℝ, Tendsto (fun n : ℕ ↦ qSeq n y) atTop (𝓝 |deriv κ y|) := fun y ↦ by
    have hd : HasDerivAt κ (deriv κ y) y := (hκ_diff.differentiable (by simp) y).hasDerivAt
    have hslope := hd.tendsto_slope_zero
    have hh_lim : Tendsto hSeq atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨by simpa [hSeq, one_div] using
              (tendsto_one_div_add_atTop_nhds_zero_nat :
                Tendsto (fun n : ℕ ↦ (1 : ℝ) / (↑n + 1)) _ _),
          Eventually.of_forall fun n ↦ by
            dsimp [hSeq]; exact div_ne_zero one_ne_zero (by positivity)⟩
    have hcomp := (hslope.comp hh_lim).abs
    refine hcomp.congr fun n ↦ ?_
    dsimp [qSeq, Function.comp_apply]
    rw [inv_mul_eq_div]
  have hlim_int : Tendsto (fun n : ℕ ↦ ∫ y : ℝ, qSeq n y) atTop
      (𝓝 (∫ y : ℝ, |deriv κ y|)) :=
    tendsto_integral_of_dominated_convergence (S.indicator (fun _ ↦ max Cd 0))
      hq_meas hdom_int (fun n ↦ Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]; exact hq_bd n y)
      (Eventually.of_forall hq_lim)
  refine le_of_tendsto hlim_int (Eventually.of_forall fun n ↦ ?_)
  have hh_pos : 0 < hSeq n := by dsimp [hSeq]; positivity
  have heq : (fun y : ℝ ↦ qSeq n y) =
      fun y : ℝ ↦ (hSeq n)⁻¹ * |κ (y + hSeq n) - κ y| := by
    ext y; dsimp [qSeq]; rw [abs_div, abs_of_pos hh_pos, div_eq_inv_mul, mul_comm]
  rw [heq, integral_const_mul]
  have hbd := integral_abs_smoothTruncKernel_add_sub_le hε hη hR hδ (hSeq n)
  rw [abs_of_pos hh_pos] at hbd
  calc (hSeq n)⁻¹ * ∫ y : ℝ, |κ (y + hSeq n) - κ y|
      ≤ (hSeq n)⁻¹ * ((2 * kernelBound η / ε) * hSeq n) :=
        mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr hh_pos.le)
    _ = 2 * kernelBound η / ε := by field_simp

/-- `L¹` approximation error of smoothing `kernelTrunc ε η R` at scale `δ`. -/
theorem integral_abs_smoothTruncKernel_sub_kernelTrunc_le {ε : ℝ} (hε : 0 < ε)
    {η : ℝ → ℝ} (hη : IsAdmissibleKernel η) {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ) :
    ∫ y : ℝ, |smoothTruncKernel ε η R δ y - kernelTrunc ε η R y| ≤
      (2 * kernelBound η / ε) * δ := by
  have hint_conv : ∀ y : ℝ,
      Integrable (fun ξ : ℝ ↦ bump1D δ ξ * kernelTrunc ε η R (y - ξ)) volume := fun y ↦
    ((hasCompactSupport_bump1D hδ).convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
      (contDiff_bump1D δ).continuous
      (integrable_kernelTrunc hε hη R).locallyIntegrable y).integrable
  have hdiff_pt : ∀ y : ℝ, |smoothTruncKernel ε η R δ y - kernelTrunc ε η R y| ≤
      ∫ ξ : ℝ, bump1D δ ξ * |kernelTrunc ε η R (y - ξ) - kernelTrunc ε η R y| := by
    intro y
    rw [smoothTruncKernel_apply]
    have hky : kernelTrunc ε η R y = ∫ ξ : ℝ, bump1D δ ξ * kernelTrunc ε η R y := by
      rw [integral_mul_const, integral_bump1D hδ, one_mul]
    conv_lhs => rhs; rw [hky]
    rw [← integral_sub (hint_conv y) ((integrable_bump1D hδ).mul_const _)]
    have heq : (fun ξ : ℝ ↦ bump1D δ ξ * kernelTrunc ε η R (y - ξ) -
          bump1D δ ξ * kernelTrunc ε η R y) =
        fun ξ ↦ bump1D δ ξ * (kernelTrunc ε η R (y - ξ) - kernelTrunc ε η R y) := by
      ext ξ; ring
    rw [heq, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (bump1D_nonneg hδ.le ξ)]
  let F : ℝ → ℝ → ℝ := fun y ξ ↦
    bump1D δ ξ * |kernelTrunc ε η R (y - ξ) - kernelTrunc ε η R y|
  have hF_meas : Measurable (uncurry F) := by
    have hm1 : Measurable (fun p : ℝ × ℝ ↦ bump1D δ p.2) :=
      (contDiff_bump1D δ).continuous.measurable.comp measurable_snd
    have hm2 : Measurable (fun p : ℝ × ℝ ↦ kernelTrunc ε η R (p.1 - p.2)) :=
      (measurable_kernelTrunc hη R).comp (measurable_fst.sub measurable_snd)
    have hm3 : Measurable (fun p : ℝ × ℝ ↦ kernelTrunc ε η R p.1) :=
      (measurable_kernelTrunc hη R).comp measurable_fst
    exact hm1.mul (continuous_abs.measurable.comp (hm2.sub hm3))
  let S : Set (ℝ × ℝ) := Icc (-(R + δ + 1)) (δ + 1) ×ˢ Icc (-δ) δ
  have hF_supp : ∀ p : ℝ × ℝ, p ∉ S → F p.1 p.2 = 0 := by
    intro ⟨y, ξ⟩ hp
    dsimp [F]
    by_cases hξ : δ ≤ |ξ|
    · rw [bump1D_eq_zero_of_le_abs hδ hξ, zero_mul]
    · push Not at hξ
      have hξ_mem : ξ ∈ Icc (-δ) δ := ⟨(abs_lt.mp hξ).1.le, (abs_lt.mp hξ).2.le⟩
      have hy_not : y ∉ Icc (-(R + δ + 1)) (δ + 1) := fun hy ↦ hp ⟨hy, hξ_mem⟩
      rw [mem_Icc, not_and_or, not_le] at hy_not
      rcases hy_not with hy_lo | hy_hi
      · have h1 : y - ξ ∉ Ioo (-R) 0 := fun hm ↦ by
          have := (abs_lt.mp hξ).1; linarith [hm.1]
        have h2 : y ∉ Ioo (-R) 0 := fun hm ↦ by linarith [hm.1]
        simp [kernelTrunc_def, Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
      · have h1 : y - ξ ∉ Ioo (-R) 0 := fun hm ↦ by
          have := (abs_lt.mp hξ).2; linarith [hm.2]
        have h2 : y ∉ Ioo (-R) 0 := fun hm ↦ by linarith [hm.2]
        simp [kernelTrunc_def, Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
  obtain ⟨C_b, hC_b⟩ :=
    (contDiff_bump1D δ).continuous.bounded_above_of_compact_support (hasCompactSupport_bump1D hδ)
  have hF_int : Integrable (uncurry F) (volume.prod volume) := by
    have hS_fin : (volume.prod volume) S < ⊤ := by
      dsimp [S]; rw [Measure.prod_prod]
      exact ENNReal.mul_lt_top measure_Icc_lt_top measure_Icc_lt_top
    have heq : uncurry F = S.indicator (uncurry F) := by
      ext p; by_cases hp : p ∈ S
      · rw [Set.indicator_of_mem hp]
      · rw [Set.indicator_of_notMem hp]; exact hF_supp p hp
    rw [heq, integrable_indicator_iff (measurableSet_Icc.prod measurableSet_Icc)]
    refine (integrableOn_const (C := max C_b 0 * (2 * kernelBound η / ε)) hS_fin.ne).mono'
      hF_meas.aestronglyMeasurable.restrict (Eventually.of_forall fun p ↦ ?_)
    dsimp [uncurry, F]
    have hb_bd : |bump1D δ p.2| ≤ max C_b 0 :=
      ((Real.norm_eq_abs _).symm.trans_le (hC_b p.2)).trans (le_max_left _ _)
    have hk_bd : |kernelTrunc ε η R (p.1 - p.2) - kernelTrunc ε η R p.1| ≤
        2 * kernelBound η / ε := by
      have h1 := kernelTrunc_le hε hη hR (p.1 - p.2)
      have h1n := kernelTrunc_nonneg hε hη R (p.1 - p.2)
      have h2 := kernelTrunc_le hε hη hR p.1
      have h2n := kernelTrunc_nonneg hε hη R p.1
      have h2x : 2 * kernelBound η / ε = kernelBound η / ε + kernelBound η / ε := by ring
      rw [h2x, abs_le]
      exact ⟨by linarith, by linarith⟩
    change |(bump1D δ p.2) * (|kernelTrunc ε η R (p.1 - p.2) - kernelTrunc ε η R p.1|)| ≤
      max C_b 0 * (2 * kernelBound η / ε)
    rw [abs_mul, abs_abs]
    exact mul_le_mul hb_bd hk_bd (abs_nonneg _) (le_max_right _ _)
  have hint_lhs : Integrable (fun y : ℝ ↦ |smoothTruncKernel ε η R δ y - kernelTrunc ε η R y|)
      volume :=
    ((smoothTruncKernel_contDiff hε hη R hδ).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_smoothTruncKernel ε η R hδ) |>.sub
      (integrable_kernelTrunc hε hη R) |>.norm).mono'
      (continuous_abs.comp_aestronglyMeasurable
        ((smoothTruncKernel_contDiff hε hη R hδ).continuous.aestronglyMeasurable.sub
          (integrable_kernelTrunc hε hη R).aestronglyMeasurable))
      (Eventually.of_forall fun y ↦ by simp [Real.norm_eq_abs])
  have hmono_int : ∫ y : ℝ, |smoothTruncKernel ε η R δ y - kernelTrunc ε η R y| ≤
      ∫ y : ℝ, ∫ ξ : ℝ, F y ξ :=
    integral_mono hint_lhs hF_int.integral_prod_left hdiff_pt
  rw [integral_integral_swap hF_int] at hmono_int
  have hinner : ∀ ξ : ℝ, ∫ y : ℝ, F y ξ ≤
      bump1D δ ξ * ((2 * kernelBound η / ε) * |ξ|) := fun ξ ↦ by
    dsimp [F]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left
      (by simpa [sub_eq_add_neg, abs_neg] using
        (integral_abs_kernelTrunc_add_sub_le hε hη hR (-ξ)).2)
      (bump1D_nonneg hδ.le ξ)
  have hdom_ξ : Integrable (fun ξ : ℝ ↦ bump1D δ ξ * ((2 * kernelBound η / ε) * δ)) volume :=
    (integrable_bump1D hδ).mul_const _
  have hint_F_ξ : Integrable (fun ξ : ℝ ↦ ∫ y : ℝ, F y ξ) volume := hF_int.integral_prod_right
  have hstep : ∫ ξ : ℝ, ∫ y : ℝ, F y ξ ≤
      ∫ ξ : ℝ, bump1D δ ξ * ((2 * kernelBound η / ε) * δ) := by
    refine integral_mono hint_F_ξ hdom_ξ fun ξ ↦ (hinner ξ).trans ?_
    by_cases hξ : δ ≤ |ξ|
    · rw [bump1D_eq_zero_of_le_abs hδ hξ, zero_mul, zero_mul]
    · push Not at hξ
      have hC_nn : 0 ≤ 2 * kernelBound η / ε :=
        div_nonneg (mul_nonneg zero_le_two (kernelBound_nonneg η)) hε.le
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hξ.le hC_nn)
        (bump1D_nonneg hδ.le ξ)
  rw [integral_mul_const, integral_bump1D hδ, one_mul] at hstep
  exact hmono_int.trans hstep

/-- `L¹` convergence of `kernelTrunc ε η (n + 1)` to `kernelMeasRep ε η`. -/
theorem tendsto_integral_abs_kernelTrunc_sub_kernelMeasRep {ε : ℝ} (hε : 0 < ε)
    {η : ℝ → ℝ} (hη : IsAdmissibleKernel η) :
    Tendsto (fun n : ℕ ↦
        ∫ y : ℝ, |kernelTrunc ε η ((n : ℝ) + 1) y - kernelMeasRep ε η y|)
      atTop (𝓝 0) := by
  obtain ⟨hkm_int, _, hkm_nn⟩ := hη.integrable_kernelMeasRep hε
  have hkm_zero_pos : ∀ y : ℝ, 0 < y → kernelMeasRep ε η y = 0 := fun y hy ↦ by
    rw [← hη.nonlocalKernel_eq_kernelMeasRep_of_ne_zero hε hy.ne', nonlocalKernel_apply]
    have hnot : y / ε ∉ tsupport η := fun hm ↦ by
      have hle : y / ε ≤ 0 := hη.tsupport_subset hm
      linarith [div_pos hy hε]
    rw [image_eq_zero_of_notMem_tsupport hnot, mul_zero]
  have hdom : ∀ n : ℕ, ∀ y : ℝ,
      ‖|kernelTrunc ε η ((n : ℝ) + 1) y - kernelMeasRep ε η y|‖ ≤ kernelMeasRep ε η y :=
    fun n y ↦ by
      rw [Real.norm_eq_abs, abs_abs]
      by_cases hy : y ∈ Ioo (-((n : ℝ) + 1)) 0
      · rw [kernelTrunc_def, Set.indicator_of_mem hy, sub_self, abs_zero]
        exact hkm_nn y
      · rw [kernelTrunc_def, Set.indicator_of_notMem hy, zero_sub, abs_neg,
          abs_of_nonneg (hkm_nn y)]
  have hlim_ae : ∀ᵐ y ∂volume,
      Tendsto (fun n : ℕ ↦ |kernelTrunc ε η ((n : ℝ) + 1) y - kernelMeasRep ε η y|)
        atTop (𝓝 0) := by
    have hne : ∀ᵐ y : ℝ ∂volume, y ≠ 0 := ae_iff.mpr (by simp)
    filter_upwards [hne] with y hy0
    rcases lt_or_gt_of_ne hy0 with hy | hy
    · obtain ⟨N, hN⟩ := exists_nat_gt (-y)
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
      have hlt : -((n : ℝ) + 1) < y := by
        have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      have hy_mem : y ∈ Ioo (-((n : ℝ) + 1)) 0 := ⟨hlt, hy⟩
      rw [kernelTrunc_def, Set.indicator_of_mem hy_mem, sub_self, abs_zero]
    · have hconst : ∀ n : ℕ, |kernelTrunc ε η ((n : ℝ) + 1) y - kernelMeasRep ε η y| = 0 :=
        fun n ↦ by
          have hnot : y ∉ Ioo (-((n : ℝ) + 1)) 0 := fun hm ↦ by linarith [hm.2]
          rw [kernelTrunc_def, Set.indicator_of_notMem hnot, hkm_zero_pos y hy, sub_self, abs_zero]
      simp [hconst]
  have hlim := tendsto_integral_of_dominated_convergence (kernelMeasRep ε η)
    (fun n ↦ (continuous_abs.measurable.comp
      ((measurable_kernelTrunc hη ((n : ℝ) + 1)).sub
        (hη.measurable_kernelMeasRep ε))).aestronglyMeasurable)
    hkm_int (fun n ↦ Eventually.of_forall (hdom n)) hlim_ae
  simpa only [Function.comp_apply, Pi.sub_apply, integral_zero] using hlim

end SmoothTruncKernel

end Papers.arxiv_2311_14528
