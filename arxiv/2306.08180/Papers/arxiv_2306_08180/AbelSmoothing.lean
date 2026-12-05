module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James W. Webber, "Generalized Abel
   equations and applications to translation invariant Radon transforms", arXiv:2306.08180 (v1),
   https://arxiv.org/abs/2306.08180v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2306_08180.WeaklySingularVolterra

import PaperLib.Analysis.RadonTransform.AbelFunkInversion
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Abel Smoothing Transform and Transformed Kernel $L_\beta$

This module formalizes the Abel smoothing step in the proof of Theorem 3.1 (`\label{weak_volt_thm}`,
equation `\label{weak_volt_1}`) of `arXiv:2306.08180v1`: for $j \in \{0, 1\}$, $a \le b$,
$\beta \in (0, 1)$, and a kernel $K$ with continuous first-variable partial derivative on $T_j$, we
establish product-level Fubini integrability of the Abel-Volterra composition
(`integrable_abelVolterra_prod`), define the Abel transform (`abelTransform`), the transformed
kernel $L_\beta$ (`abelTransformKernel`) and its $r$-derivative (`abelTransformKernelDeriv`),
evaluate the diagonal $L_\beta(r, r) = \frac{\pi}{\sin(\pi\beta)} K(r, r)$
(`abelTransformKernel_diag`), establish continuity and off-diagonal partial differentiability of
$L_\beta$ on $T_j$ (`continuousOn_abelTransformKernel_and_deriv`), and prove the Abel composition
identity (`abelTransform_weaklySingularVolterra_eq`).

## Main declarations

* `Papers.arxiv_2306_08180.integrable_abelVolterra_prod`.
* `Papers.arxiv_2306_08180.abelTransform`,
  `Papers.arxiv_2306_08180.memLp_abelTransform`,
  `Papers.arxiv_2306_08180.abelTransform_integrableOn_Icc`,
  `Papers.arxiv_2306_08180.abelTransform_congr_ae`,
  `Papers.arxiv_2306_08180.abelTransform_eq_zero_of_ae_zero`,
  `Papers.arxiv_2306_08180.abelTransform_sub_ae`.
* `Papers.arxiv_2306_08180.abelTransformKernel`,
  `Papers.arxiv_2306_08180.abelTransformKernelDeriv`,
  `Papers.arxiv_2306_08180.abelTransformKernel_diag`,
  `Papers.arxiv_2306_08180.abelTransformKernel_diag_ne_zero`,
  `Papers.arxiv_2306_08180.continuousOn_abelTransformKernel_and_deriv`,
  `Papers.arxiv_2306_08180.hasContinuousFstDerivOnVolterra_abelTransformKernel`.
* `Papers.arxiv_2306_08180.abelTransform_weaklySingularVolterra_eq`.

## Source correspondence

* `paper_5.tex` (`arXiv:2306.08180v1`):
  - `\label{weak_volt_thm}`, `\label{weak_volt_1}` (Theorem 3.1, Abel smoothing step):
    `abelTransform`, `memLp_abelTransform`, `abelTransform_integrableOn_Icc`,
    `abelTransform_congr_ae`, `abelTransform_eq_zero_of_ae_zero`, `abelTransform_sub_ae`,
    `abelTransformKernel`, `abelTransformKernelDeriv`, `abelTransformKernel_diag`,
    `abelTransformKernel_diag_ne_zero`, `continuousOn_abelTransformKernel_and_deriv`,
    `hasContinuousFstDerivOnVolterra_abelTransformKernel`,
    `abelTransform_weaklySingularVolterra_eq`.

## Formalization Notes

None (the proof in `paper_5.tex` writes an asymmetric substitution
$p = \omega + j(r - \omega) + (-1)^j(r - \omega)t$ where the $j = 1$ exponent swap and
derivative sign are superseded here by the symmetric parameterization $p = \omega + t(r - \omega)$
for both $j = 0$ and $j = 1$).
-/

public section
noncomputable section

namespace Papers.arxiv_2306_08180

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

/-! ### 1. Product Fubini integrability of the Abel-Volterra composition -/

/-- Product-level Fubini integrability of
`(p, ω) ↦ ((-1)^j * (r - p)) ^ (β - 1) * (weaklySingularKernel j β K (p, ω) * f ω)` on the
double Volterra region `{(p, ω) | p ∈ B_j(r), ω ∈ B_j(p)}` for `f ∈ L^2([a, b])`
(`r ∈ [a, b]`, `β ∈ (0, 1)`). -/
theorem integrable_abelVolterra_prod {j : ℕ} (hj : j = 0 ∨ j = 1) {a b r β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hr : r ∈ Icc a b) {K : ℝ × ℝ → ℝ}
    (hK : ContinuousOn K (volterraTriangle j a b)) {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Icc a b))) :
    Integrable ({q : ℝ × ℝ | q.1 ∈ volterraSlice j a b r ∧ q.2 ∈ volterraSlice j a b q.1}.indicator
        fun q : ℝ × ℝ ↦ (((-1 : ℝ) ^ j * (r - q.1)) ^ (β - 1)) *
          (weaklySingularKernel j β K (q.1, q.2) * f q.2))
      ((volume.restrict (Icc a b)).prod (volume.restrict (Icc a b))) := by
  classical
  let μ := volume.restrict (Icc a b)
  obtain ⟨M₀, hM₀⟩ := (isCompact_volterraTriangle j a b).exists_bound_of_continuousOn hK
  let M : ℝ := max M₀ 0
  have hM0 : 0 ≤ M := le_max_right M₀ 0
  have hbound_K : ∀ p ω, (p, ω) ∈ volterraTriangle j a b → |K (p, ω)| ≤ M := fun p ω hmem ↦
    (Real.norm_eq_abs (K (p, ω)) ▸ hM₀ (p, ω) hmem).trans (le_max_left M₀ 0)
  let c : ℝ := Real.Gamma (1 - β) * Real.Gamma β / Real.Gamma 1
  have hpos_c : 0 ≤ c := by
    have := Real.Gamma_pos_of_pos (sub_pos.mpr hβ1)
    have := Real.Gamma_pos_of_pos hβ0
    have := Real.Gamma_pos_of_pos (zero_lt_one' ℝ)
    positivity
  let S_prod : Set (ℝ × ℝ) :=
    {q : ℝ × ℝ | q.1 ∈ volterraSlice j a b r ∧ q.2 ∈ volterraSlice j a b q.1}
  let k_const : ℝ × ℝ → ℝ := S_prod.indicator fun q ↦
    (((-1 : ℝ) ^ j * (r - q.1)) ^ (β - 1)) *
      (weaklySingularKernel j β K (q.1, q.2) * f q.2)
  have hmeas : AEStronglyMeasurable k_const (μ.prod μ) := by
    let Kext : ℝ × ℝ → ℝ := (volterraTriangle j a b).indicator K
    have hKext_meas : AEStronglyMeasurable Kext (μ.prod μ) := by
      have htri : AEStronglyMeasurable K (volume.restrict (volterraTriangle j a b)) :=
        hK.aestronglyMeasurable (measurableSet_volterraTriangle j a b)
      have hrest : ((μ.prod μ).restrict (volterraTriangle j a b)) =
          volume.restrict (volterraTriangle j a b) := by
        rw [Measure.prod_restrict, ← Measure.volume_eq_prod,
          Measure.restrict_restrict_of_subset (volterraTriangle_subset_Icc_prod hj a b)]
      exact (aestronglyMeasurable_indicator_iff (measurableSet_volterraTriangle j a b)).mpr
        (hrest ▸ htri)
    let F_raw : ℝ × ℝ → ℝ := fun q ↦
      (if 0 < (-1 : ℝ) ^ j * (r - q.1) then ((-1 : ℝ) ^ j * (r - q.1)) ^ (β - 1) else 0) *
        (Kext q * (if 0 < (-1 : ℝ) ^ j * (q.1 - q.2) then
          ((-1 : ℝ) ^ j * (q.1 - q.2)) ^ (-β) else 0) * f q.2)
    have hset : MeasurableSet
        {q : ℝ × ℝ | q.1 ∈ volterraSlice j a b r ∧ q.2 ∈ volterraSlice j a b q.1} := by
      have heq :
          {q : ℝ × ℝ | q.1 ∈ volterraSlice j a b r ∧ q.2 ∈ volterraSlice j a b q.1} =
            (Prod.fst ⁻¹' volterraSlice j a b r) ∩
              ({q : ℝ × ℝ | a + (j : ℝ) * (q.1 - a) ≤ q.2} ∩
                {q : ℝ × ℝ | q.2 ≤ q.1 + (j : ℝ) * (b - q.1)}) := by
        ext q
        simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, volterraSlice_def, mem_Icc,
          and_assoc]
      rw [heq]
      exact (measurable_fst (measurableSet_volterraSlice j a b r)).inter
        ((measurableSet_le (by fun_prop) measurable_snd).inter
          (measurableSet_le measurable_snd (by fun_prop)))
    have hm1 : Measurable (fun q : ℝ × ℝ ↦
        if 0 < (-1 : ℝ) ^ j * (r - q.1) then ((-1 : ℝ) ^ j * (r - q.1)) ^ (β - 1) else 0) :=
      ((measurable_const.mul (measurable_const.sub measurable_fst)).pow_const (β - 1)).indicator
        (measurableSet_lt measurable_const
          (measurable_const.mul (measurable_const.sub measurable_fst)))
    have hm2 : Measurable (fun q : ℝ × ℝ ↦
        if 0 < (-1 : ℝ) ^ j * (q.1 - q.2) then ((-1 : ℝ) ^ j * (q.1 - q.2)) ^ (-β) else 0) :=
      ((measurable_const.mul (measurable_fst.sub measurable_snd)).pow_const (-β)).indicator
        (measurableSet_lt measurable_const
          (measurable_const.mul (measurable_fst.sub measurable_snd)))
    have hF_meas : AEStronglyMeasurable
        ({q : ℝ × ℝ |
          q.1 ∈ volterraSlice j a b r ∧ q.2 ∈ volterraSlice j a b q.1}.indicator F_raw)
        (μ.prod μ) :=
      (hm1.aestronglyMeasurable.mul
        ((hKext_meas.mul hm2.aestronglyMeasurable).mul
          hf.aestronglyMeasurable.comp_snd)).indicator hset
    have hr_meas : MeasurableSet {q : ℝ × ℝ | q.1 = r} :=
      (isClosed_eq continuous_fst continuous_const).measurableSet
    have hnull₁ : (μ.prod μ) {q : ℝ × ℝ | q.1 = r} = 0 := by
      rw [Measure.prod_apply hr_meas]
      refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left hr_meas)).mpr ?_
      rw [EventuallyEq, ae_iff]
      refine measure_mono_null (fun p hp ↦ ?_)
        (nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ {r}).trans_eq Real.volume_singleton))
      dsimp only [Pi.zero_apply, mem_ofPred_eq] at hp
      by_contra hne
      apply hp
      simp only [mem_singleton_iff] at hne
      have hpre : Prod.mk p ⁻¹' {q : ℝ × ℝ | q.1 = r} = ∅ := by ext ω; simp [hne]
      simp [hpre]
    have hdiag_meas : MeasurableSet {q : ℝ × ℝ | q.1 = q.2} :=
      (isClosed_eq continuous_fst continuous_snd).measurableSet
    have hnull₂ : (μ.prod μ) {q : ℝ × ℝ | q.1 = q.2} = 0 := by
      rw [Measure.prod_apply hdiag_meas]
      refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left hdiag_meas)).mpr ?_
      refine ae_of_all _ fun p ↦ ?_
      dsimp only [Pi.zero_apply]
      have hpre : Prod.mk p ⁻¹' {q : ℝ × ℝ | q.1 = q.2} = {p} := by ext ω; simp [eq_comm]
      rw [hpre]
      exact nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ {p}).trans_eq Real.volume_singleton)
    have hae₁ : ∀ᵐ q ∂(μ.prod μ), q.1 ≠ r := by
      rwa [ae_iff, show {q : ℝ × ℝ | ¬q.1 ≠ r} = {q : ℝ × ℝ | q.1 = r} by ext q; simp]
    have hae₂ : ∀ᵐ q ∂(μ.prod μ), q.1 ≠ q.2 := by
      rwa [ae_iff, show {q : ℝ × ℝ | ¬q.1 ≠ q.2} = {q : ℝ × ℝ | q.1 = q.2} by ext q; simp]
    refine hF_meas.congr ?_
    filter_upwards [hae₁, hae₂] with q hq1 hq2
    by_cases hmem : q.1 ∈ volterraSlice j a b r ∧ q.2 ∈ volterraSlice j a b q.1
    · have hq1_Icc : q.1 ∈ Icc a b := volterraSlice_subset_Icc hj hr hmem.1
      have htri : q ∈ volterraTriangle j a b := mk_mem_volterraTriangle_iff.mpr ⟨hq1_Icc, hmem.2⟩
      have hpos1 : 0 < (-1 : ℝ) ^ j * (r - q.1) :=
        pos_signed_sub_of_mem_volterraOffDiag hj
          (mem_volterraOffDiag.mpr
            ⟨mk_mem_volterraTriangle_iff.mpr ⟨hr, hmem.1⟩, fun h ↦ hq1 h.symm⟩)
      have hpos2 : 0 < (-1 : ℝ) ^ j * (q.1 - q.2) :=
        pos_signed_sub_of_mem_volterraOffDiag hj (mem_volterraOffDiag.mpr ⟨htri, hq2⟩)
      have hqS : q ∈ {q : ℝ × ℝ | q.1 ∈ volterraSlice j a b r ∧ q.2 ∈ volterraSlice j a b q.1} :=
        hmem
      dsimp only [k_const, S_prod]
      rw [indicator_of_mem hqS, indicator_of_mem hqS]
      simp only [F_raw, Kext, indicator_of_mem htri, hpos1, hpos2, ↓reduceIte,
        weaklySingularKernel_apply, div_eq_mul_inv, ← Real.rpow_neg hpos2.le, mul_assoc]
    · have hqS : q ∉ {q : ℝ × ℝ | q.1 ∈ volterraSlice j a b r ∧ q.2 ∈ volterraSlice j a b q.1} :=
        hmem
      dsimp only [k_const, S_prod]
      rw [indicator_of_notMem hqS, indicator_of_notMem hqS]
  refine ⟨hmeas, ?_⟩
  rw [HasFiniteIntegral]
  have htonelli : (∫⁻ q : ℝ × ℝ, ‖k_const q‖ₑ ∂(μ.prod μ)) =
      ∫⁻ ω : ℝ, (∫⁻ p : ℝ, ‖k_const (p, ω)‖ₑ ∂μ) ∂μ := by
    rw [lintegral_prod_symm _ hmeas.eNorm]
  rw [htonelli]
  have hf_L1 : Integrable f μ := by
    have : Fact (μ univ < ∞) := ⟨by simp [μ]⟩
    exact memLp_one_iff_integrable.mp (hf.mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2))
  have hinner_le : ∀ ω ∈ Icc a b,
      (∫⁻ p : ℝ, ‖k_const (p, ω)‖ₑ ∂μ) ≤ ENNReal.ofReal (M * c) * ‖f ω‖ₑ := by
    intro ω hω
    let S_open : Set ℝ := if j = 0 then Ioo ω r else Ioo r ω
    have hS_meas : MeasurableSet S_open := by
      rcases hj with rfl | rfl <;> simp [S_open, measurableSet_Ioo]
    have hS_sub_Icc : S_open ⊆ Icc a b := by
      intro p hp
      rcases hj with rfl | rfl
      · simp only [S_open, ↓reduceIte, mem_Ioo] at hp
        exact ⟨hω.1.trans hp.1.le, hp.2.le.trans hr.2⟩
      · simp only [S_open, Nat.one_ne_zero, ↓reduceIte, mem_Ioo] at hp
        exact ⟨hr.1.trans hp.1.le, hp.2.le.trans hω.2⟩
    by_cases hω_mem : ω ∈ volterraSlice j a b r
    · have hpt_le : ∀ᵐ p ∂μ, ‖k_const (p, ω)‖ₑ ≤
          S_open.indicator (fun p ↦ ENNReal.ofReal
            (M * (((-1 : ℝ) ^ j * (r - p)) ^ (β - 1) * ((-1 : ℝ) ^ j * (p - ω)) ^ (-β))) *
              ‖f ω‖ₑ) p := by
        have hnull_pts : μ ({r, ω} : Set ℝ) = 0 := by
          refine measure_mono_null (fun x hx ↦ hx) ?_
          rw [insert_eq]
          refine measure_union_null ?_ ?_ <;>
            exact nonpos_iff_eq_zero.mp
              ((Measure.restrict_apply_le _ _).trans_eq Real.volume_singleton)
        have hae_pts : ∀ᵐ p ∂μ, p ≠ r ∧ p ≠ ω := by
          rw [ae_iff]
          have heq : {p : ℝ | ¬(p ≠ r ∧ p ≠ ω)} = {r, ω} := by
            ext p
            simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, ne_eq]
            tauto
          rw [heq]
          exact hnull_pts
        filter_upwards [ae_restrict_mem measurableSet_Icc, hae_pts] with p hp ⟨hpr, hpω⟩
        by_cases hpS : p ∈ S_open
        · have hp_mem : p ∈ volterraSlice j a b r ∧ ω ∈ volterraSlice j a b p := by
            rcases hj with rfl | rfl
            · simp only [S_open, ↓reduceIte, mem_Ioo] at hpS
              simp only [volterraSlice_zero] at hω_mem ⊢
              exact ⟨⟨hω_mem.1.trans hpS.1.le, hpS.2.le⟩, hω_mem.1, hpS.1.le⟩
            · simp only [S_open, Nat.one_ne_zero, ↓reduceIte, mem_Ioo] at hpS
              simp only [volterraSlice_one] at hω_mem ⊢
              exact ⟨⟨hpS.1.le, hpS.2.le.trans hω_mem.2⟩, hpS.2.le, hω_mem.2⟩
          have htri : (p, ω) ∈ volterraTriangle j a b :=
            mk_mem_volterraTriangle_iff.mpr ⟨hp, hp_mem.2⟩
          have hpos1 : 0 < (-1 : ℝ) ^ j * (r - p) :=
            pos_signed_sub_of_mem_volterraOffDiag hj
              (mem_volterraOffDiag.mpr ⟨mk_mem_volterraTriangle_iff.mpr ⟨hr, hp_mem.1⟩,
                fun h ↦ hpr h.symm⟩)
          have hpos2 : 0 < (-1 : ℝ) ^ j * (p - ω) :=
            pos_signed_sub_of_mem_volterraOffDiag hj (mem_volterraOffDiag.mpr ⟨htri, hpω⟩)
          rw [indicator_of_mem hpS]
          have hpS_prod : (p, ω) ∈ S_prod := hp_mem
          simp only [k_const, indicator_of_mem hpS_prod, weaklySingularKernel_apply,
            div_eq_mul_inv, eNorm_mul, Real.eNorm_eq_ofReal_abs,
            abs_of_pos (Real.rpow_pos_of_pos hpos1 _),
            abs_of_pos (Real.rpow_pos_of_pos hpos2 _),
            ← Real.rpow_neg hpos2.le]
          rw [← ENNReal.ofReal_mul (abs_nonneg _), ← mul_assoc,
            ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos hpos1 _).le]
          refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le
          have hKM := hbound_K p ω htri
          calc ((-1 : ℝ) ^ j * (r - p)) ^ (β - 1) *
                  (|K (p, ω)| * ((-1 : ℝ) ^ j * (p - ω)) ^ (-β))
              ≤ ((-1 : ℝ) ^ j * (r - p)) ^ (β - 1) *
                  (M * ((-1 : ℝ) ^ j * (p - ω)) ^ (-β)) := by
                gcongr
            _ = M * (((-1 : ℝ) ^ j * (r - p)) ^ (β - 1) *
                  ((-1 : ℝ) ^ j * (p - ω)) ^ (-β)) := by ring
        · have hnot : (p, ω) ∉ S_prod := by
            rintro ⟨hp1, hp2⟩
            apply hpS
            rcases hj with rfl | rfl
            · simp only [S_open, ↓reduceIte, mem_Ioo]
              simp only [volterraSlice_zero] at hp1 hp2
              exact ⟨lt_of_le_of_ne hp2.2 hpω.symm, lt_of_le_of_ne hp1.2 hpr⟩
            · simp only [S_open, Nat.one_ne_zero, ↓reduceIte, mem_Ioo]
              simp only [volterraSlice_one] at hp1 hp2
              exact ⟨lt_of_le_of_ne hp1.1 hpr.symm, lt_of_le_of_ne hp2.1 hpω⟩
          simp [k_const, indicator_of_notMem hnot]
      have hint_beta : IntegrableOn
          (fun p ↦ ((-1 : ℝ) ^ j * (r - p)) ^ (β - 1) * ((-1 : ℝ) ^ j * (p - ω)) ^ (-β))
          S_open volume := by
        have h1β : 0 < 1 - β := sub_pos.mpr hβ1
        rcases hj with rfl | rfl
        · simp only [S_open, ↓reduceIte, pow_zero, one_mul]
          rw [volterraSlice_zero] at hω_mem
          rcases eq_or_lt_of_le hω_mem.2 with rfl | hlt
          · simp
          · refine (integrableOn_Ioo_sub_rpow_mul_sub_rpow hβ0 h1β hlt).congr_fun
              (fun p _ ↦ by ring_nf) measurableSet_Ioo
        · simp only [S_open, Nat.one_ne_zero, ↓reduceIte, pow_one, neg_one_mul, neg_sub]
          rw [volterraSlice_one] at hω_mem
          rcases eq_or_lt_of_le hω_mem.1 with rfl | hlt
          · simp
          · refine (integrableOn_Ioo_sub_rpow_mul_sub_rpow h1β hβ0 hlt).congr_fun
              (fun p _ ↦ by rw [mul_comm]; ring_nf) measurableSet_Ioo
      have hval_beta : (∫ p in S_open,
          ((-1 : ℝ) ^ j * (r - p)) ^ (β - 1) * ((-1 : ℝ) ^ j * (p - ω)) ^ (-β)) ≤ c := by
        have h1β : 0 < 1 - β := sub_pos.mpr hβ1
        rcases hj with rfl | rfl
        · simp only [S_open, ↓reduceIte, pow_zero, one_mul]
          rw [volterraSlice_zero] at hω_mem
          rcases eq_or_lt_of_le hω_mem.2 with rfl | hlt
          · simp [hpos_c]
          · have hsub := integral_sub_rpow_mul_sub_rpow hβ0 h1β hlt
            rw [intervalIntegral.integral_of_le hlt.le, integral_Ioc_eq_integral_Ioo] at hsub
            have heq : (∫ p in Ioo ω r, (r - p) ^ (β - 1) * (p - ω) ^ (-β)) =
                ∫ p in Ioo ω r, (r - p) ^ (β - 1) * (p - ω) ^ ((1 - β) - 1) :=
              setIntegral_congr_fun measurableSet_Ioo fun p _ ↦ by ring_nf
            rw [heq, hsub, show β + (1 - β) - 1 = 0 by ring, Real.rpow_zero, one_mul]
            exact le_of_eq (by simp [c]; ring)
        · simp only [S_open, Nat.one_ne_zero, ↓reduceIte, pow_one, neg_one_mul, neg_sub]
          rw [volterraSlice_one] at hω_mem
          rcases eq_or_lt_of_le hω_mem.1 with rfl | hlt
          · simp [hpos_c]
          · have hsub := integral_sub_rpow_mul_sub_rpow h1β hβ0 hlt
            rw [intervalIntegral.integral_of_le hlt.le, integral_Ioc_eq_integral_Ioo] at hsub
            have heq : (∫ p in Ioo r ω, (p - r) ^ (β - 1) * (ω - p) ^ (-β)) =
                ∫ p in Ioo r ω, (ω - p) ^ ((1 - β) - 1) * (p - r) ^ (β - 1) :=
              setIntegral_congr_fun measurableSet_Ioo fun p _ ↦ by rw [mul_comm]; ring_nf
            rw [heq, hsub, show (1 - β) + β - 1 = 0 by ring, Real.rpow_zero, one_mul]
            exact le_of_eq (by simp [c])
      calc (∫⁻ p : ℝ, ‖k_const (p, ω)‖ₑ ∂μ)
          ≤ ∫⁻ p : ℝ, S_open.indicator (fun p ↦ ENNReal.ofReal
              (M * (((-1 : ℝ) ^ j * (r - p)) ^ (β - 1) *
                ((-1 : ℝ) ^ j * (p - ω)) ^ (-β))) * ‖f ω‖ₑ) p ∂μ :=
            lintegral_mono_ae hpt_le
        _ = (∫⁻ p in S_open, ENNReal.ofReal
              (M * (((-1 : ℝ) ^ j * (r - p)) ^ (β - 1) * ((-1 : ℝ) ^ j * (p - ω)) ^ (-β)))
              ∂volume) * ‖f ω‖ₑ := by
            rw [lintegral_indicator hS_meas, Measure.restrict_restrict_of_subset hS_sub_Icc,
              lintegral_mul_const _ (Measurable.ennreal_ofReal (by fun_prop))]
        _ = ENNReal.ofReal (M * ∫ p in S_open,
              ((-1 : ℝ) ^ j * (r - p)) ^ (β - 1) *
                ((-1 : ℝ) ^ j * (p - ω)) ^ (-β)) * ‖f ω‖ₑ := by
            rw [← integral_const_mul,
              ofReal_integral_eq_lintegral_ofReal (hint_beta.const_mul M)]
            filter_upwards [ae_restrict_mem hS_meas] with p hp
            rcases hj with rfl | rfl
            · simp only [S_open, ↓reduceIte, mem_Ioo] at hp
              exact mul_nonneg hM0 (mul_nonneg (Real.rpow_nonneg (by linarith [hp.2]) _)
                (Real.rpow_nonneg (by linarith [hp.1]) _))
            · simp only [S_open, Nat.one_ne_zero, ↓reduceIte, mem_Ioo] at hp
              exact mul_nonneg hM0 (mul_nonneg (Real.rpow_nonneg (by linarith [hp.1]) _)
                (Real.rpow_nonneg (by linarith [hp.2]) _))
        _ ≤ ENNReal.ofReal (M * c) * ‖f ω‖ₑ := by
            gcongr
    · have hzero : ∀ p, k_const (p, ω) = 0 := fun p ↦ by
        have hnot : (p, ω) ∉ S_prod := by
          rintro ⟨hp1, hp2⟩
          apply hω_mem
          rcases hj with rfl | rfl
          · simp only [volterraSlice_zero] at hp1 hp2 ⊢
            exact ⟨hp2.1, hp2.2.trans hp1.2⟩
          · simp only [volterraSlice_one] at hp1 hp2 ⊢
            exact ⟨hp1.1.trans hp2.1, hp2.2⟩
        simp [k_const, indicator_of_notMem hnot]
      simp [hzero]
  calc (∫⁻ ω : ℝ, (∫⁻ p : ℝ, ‖k_const (p, ω)‖ₑ ∂μ) ∂μ)
      ≤ ∫⁻ ω : ℝ, ENNReal.ofReal (M * c) * ‖f ω‖ₑ ∂μ :=
        lintegral_mono_ae ((ae_restrict_mem measurableSet_Icc).mono hinner_le)
    _ = ENNReal.ofReal (M * c) * ∫⁻ ω : ℝ, ‖f ω‖ₑ ∂μ :=
        lintegral_const_mul'' _ hf.aestronglyMeasurable.eNorm
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf_L1.hasFiniteIntegral

/-! ### 2. Abel transform, transformed kernel $L_\beta$, and Fubini Beta evaluation -/

/-- The Abel smoothing transform
`abelTransform j a b β g r = ∫ p in volterraSlice j a b r, g p / ((-1) ^ j * (r - p)) ^ (1 - β)`. -/
def abelTransform (j : ℕ) (a b β : ℝ) (g : ℝ → ℝ) (r : ℝ) : ℝ :=
  weaklySingularVolterra j a b (1 - β) (fun _ ↦ 1) g r

theorem abelTransform_def (j : ℕ) (a b β : ℝ) (g : ℝ → ℝ) :
    abelTransform j a b β g = weaklySingularVolterra j a b (1 - β) (fun _ ↦ 1) g := by rfl

@[simp, grind =]
theorem abelTransform_apply (j : ℕ) (a b β : ℝ) (g : ℝ → ℝ) (r : ℝ) :
    abelTransform j a b β g r =
      ∫ p in volterraSlice j a b r,
        g p / ((-1 : ℝ) ^ j * (r - p)) ^ (1 - β) := by
  simp [abelTransform, weaklySingularVolterra_apply, weaklySingularKernel_apply, div_eq_mul_inv,
    mul_comm]

/-- The transformed kernel
`L_β(r, ω) = ∫ t in 0..1, K (ω + t * (r - ω), ω) / (t ^ β * (1 - t) ^ (1 - β))` for
`β ∈ (0, 1)`, matching equation `\label{weak_volt_1}` via `t ↦ 1 - t` when `j = 1`. -/
def abelTransformKernel (β : ℝ) (K : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, K (q.2 + t * (q.1 - q.2), q.2) / (t ^ β * (1 - t) ^ (1 - β))

theorem abelTransformKernel_def (β : ℝ) (K : ℝ × ℝ → ℝ) :
    abelTransformKernel β K = fun q ↦
      ∫ t in (0 : ℝ)..1, K (q.2 + t * (q.1 - q.2), q.2) / (t ^ β * (1 - t) ^ (1 - β)) := by
  rfl

@[simp, grind =]
theorem abelTransformKernel_apply (β : ℝ) (K : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    abelTransformKernel β K q =
      ∫ t in (0 : ℝ)..1, K (q.2 + t * (q.1 - q.2), q.2) / (t ^ β * (1 - t) ^ (1 - β)) := by rfl

/-- The $r$-derivative kernel
`∫ t in 0..1, t * Kp (ω + t * (r - ω), ω) / (t ^ β * (1 - t) ^ (1 - β))` of
`abelTransformKernel`. -/
def abelTransformKernelDeriv (β : ℝ) (Kp : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, t * Kp (q.2 + t * (q.1 - q.2), q.2) / (t ^ β * (1 - t) ^ (1 - β))

theorem abelTransformKernelDeriv_def (β : ℝ) (Kp : ℝ × ℝ → ℝ) :
    abelTransformKernelDeriv β Kp = fun q ↦
      ∫ t in (0 : ℝ)..1, t * Kp (q.2 + t * (q.1 - q.2), q.2) / (t ^ β * (1 - t) ^ (1 - β)) := by
  rfl

@[simp, grind =]
theorem abelTransformKernelDeriv_apply (β : ℝ) (Kp : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    abelTransformKernelDeriv β Kp q =
      ∫ t in (0 : ℝ)..1, t * Kp (q.2 + t * (q.1 - q.2), q.2) / (t ^ β * (1 - t) ^ (1 - β)) := by
  rfl

/-- Diagonal evaluation `L_β(r, r) = (π / sin (π * β)) * K (r, r)` for `β ∈ (0, 1)`. -/
theorem abelTransformKernel_diag {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (K : ℝ × ℝ → ℝ) (r : ℝ) :
    abelTransformKernel β K (r, r) = (Real.pi / Real.sin (Real.pi * β)) * K (r, r) := by
  rw [abelTransformKernel_apply]
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hcongr : ∫ t in (0 : ℝ)..1, K (r + t * (r - r), r) / (t ^ β * (1 - t) ^ (1 - β)) =
      K (r, r) * ∫ t in (0 : ℝ)..1, t ^ ((1 - β) - 1) * (1 - t) ^ (β - 1) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_uIoo fun t ht ↦ ?_
    rw [uIoo_of_le zero_le_one] at ht
    simp only [sub_self, mul_zero, add_zero, div_eq_mul_inv, mul_inv]
    rw [← Real.rpow_neg ht.1.le, ← Real.rpow_neg (sub_nonneg.mpr ht.2.le)]
    congr 1; ring_nf
  have hbeta := integral_rpow_mul_sub_rpow h1β hβ0 zero_lt_one
  have hgam : Real.Gamma (1 - β) * Real.Gamma β / Real.Gamma (1 - β + β) =
      Real.pi / Real.sin (Real.pi * β) := by
    rw [sub_add_cancel, Real.Gamma_one, div_one, mul_comm, Real.Gamma_mul_Gamma_one_sub]
  rw [hcongr, hbeta, Real.one_rpow, one_mul, hgam, mul_comm]

/-- Continuity and $r$-differentiability of `abelTransformKernel` and continuity of
`abelTransformKernelDeriv` on `volterraTriangle j a b`. -/
theorem continuousOn_abelTransformKernel_and_deriv {j : ℕ} (hj : j = 0 ∨ j = 1)
    {a b β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {K : ℝ × ℝ → ℝ}
    (hK : HasContinuousFstDerivOnVolterra j a b K) :
    ContinuousOn (abelTransformKernel β K) (volterraTriangle j a b) ∧
      ContinuousOn (abelTransformKernelDeriv β (volterraFstDeriv j a b K hK))
        (volterraTriangle j a b) ∧
      (∀ r ω, (r, ω) ∈ volterraOffDiag j a b →
        HasDerivWithinAt (fun x ↦ abelTransformKernel β K (x, ω))
          (abelTransformKernelDeriv β (volterraFstDeriv j a b K hK) (r, ω))
          (volterraOpenPSlice j a b ω) r) := by
  let Kp := volterraFstDeriv j a b K hK
  have hK_cont : ContinuousOn K (volterraTriangle j a b) := hK.continuousOn
  have hKp_cont : ContinuousOn Kp (volterraTriangle j a b) := volterraFstDeriv_continuousOn hK
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hbeta_int : IntervalIntegrable (fun t : ℝ ↦ t ^ ((1 - β) - 1) * (1 - t) ^ (β - 1))
      volume 0 1 :=
    TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow h1β hβ0 ⟨le_rfl, zero_le_one⟩
      ⟨zero_le_one, le_rfl⟩
  have hbeta_Ioo : IntegrableOn (fun t : ℝ ↦ t ^ ((1 - β) - 1) * (1 - t) ^ (β - 1))
      (Ioo (0 : ℝ) 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hbeta_int
  have h_eq_L : ∀ r ω, abelTransformKernel β K (r, ω) =
      ∫ t in Ioo (0 : ℝ) 1,
        K (ω + t * (r - ω), ω) * (t ^ ((1 - β) - 1) * (1 - t) ^ (β - 1)) := by
    intro r ω
    rw [abelTransformKernel_apply, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    simp only [div_eq_mul_inv, mul_inv, ← Real.rpow_neg ht.1.le,
      ← Real.rpow_neg (sub_nonneg.mpr ht.2.le)]
    ring_nf
  have h_eq_Lp : ∀ r ω, abelTransformKernelDeriv β Kp (r, ω) =
      ∫ t in Ioo (0 : ℝ) 1,
        t * Kp (ω + t * (r - ω), ω) * (t ^ ((1 - β) - 1) * (1 - t) ^ (β - 1)) := by
    intro r ω
    rw [abelTransformKernelDeriv_apply, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    simp only [div_eq_mul_inv, mul_inv, ← Real.rpow_neg ht.1.le,
      ← Real.rpow_neg (sub_nonneg.mpr ht.2.le)]
    ring_nf
  obtain ⟨MK0, hMK0⟩ := (isCompact_volterraTriangle j a b).exists_bound_of_continuousOn hK_cont
  obtain ⟨MKp0, hMKp0⟩ := (isCompact_volterraTriangle j a b).exists_bound_of_continuousOn hKp_cont
  let MK : ℝ := max MK0 0
  let MKp : ℝ := max MKp0 0
  have hcont_L : ContinuousOn (abelTransformKernel β K) (volterraTriangle j a b) := by
    refine continuousOn_iff_continuous_domRestrict.mpr ?_
    have heq_sub : (volterraTriangle j a b).domRestrict (abelTransformKernel β K) =
        fun q : volterraTriangle j a b ↦ ∫ t in Ioo (0 : ℝ) 1,
          K (q.1.2 + t * (q.1.1 - q.1.2), q.1.2) *
            (t ^ ((1 - β) - 1) * (1 - t) ^ (β - 1)) := by
      ext q; exact h_eq_L q.1.1 q.1.2
    rw [heq_sub]
    refine continuous_of_dominated
      (bound := fun t : ℝ ↦ MK * (t ^ ((1 - β) - 1) * (1 - t) ^ (β - 1))) ?_ ?_ ?_ ?_
    · intro q
      have hcont_t : ContinuousOn (fun t : ℝ ↦ K (q.1.2 + t * (q.1.1 - q.1.2), q.1.2))
          (Ioo (0 : ℝ) 1) :=
        hK_cont.comp (by fun_prop) fun t ht ↦ by
          simpa [mul_comm t] using segment_mem_volterraTriangle hj q.2 ⟨ht.1.le, ht.2.le⟩
      exact (hcont_t.aestronglyMeasurable measurableSet_Ioo).mul hbeta_Ioo.aestronglyMeasurable
    · intro q
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hmem : (q.1.2 + t * (q.1.1 - q.1.2), q.1.2) ∈ volterraTriangle j a b := by
        simpa [mul_comm t] using segment_mem_volterraTriangle hj q.2 ⟨ht.1.le, ht.2.le⟩
      have hKM : |K (q.1.2 + t * (q.1.1 - q.1.2), q.1.2)| ≤ MK :=
        (Real.norm_eq_abs _ ▸ hMK0 _ hmem).trans (le_max_left MK0 0)
      have hw_nonneg : 0 ≤ t ^ ((1 - β) - 1) * (1 - t) ^ (β - 1) :=
        mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw_nonneg]
      exact mul_le_mul_of_nonneg_right hKM hw_nonneg
    · exact hbeta_Ioo.const_mul MK
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hcont_q : Continuous (fun q : volterraTriangle j a b ↦
          K (q.1.2 + t * (q.1.1 - q.1.2), q.1.2)) := by
        refine hK_cont.comp_continuous (by fun_prop) fun q ↦ by
          simpa [mul_comm t] using segment_mem_volterraTriangle hj q.2 ⟨ht.1.le, ht.2.le⟩
      exact hcont_q.mul continuous_const
  have hcont_Lp : ContinuousOn (abelTransformKernelDeriv β Kp) (volterraTriangle j a b) := by
    refine continuousOn_iff_continuous_domRestrict.mpr ?_
    have heq_sub : (volterraTriangle j a b).domRestrict (abelTransformKernelDeriv β Kp) =
        fun q : volterraTriangle j a b ↦ ∫ t in Ioo (0 : ℝ) 1,
          t * Kp (q.1.2 + t * (q.1.1 - q.1.2), q.1.2) *
            (t ^ ((1 - β) - 1) * (1 - t) ^ (β - 1)) := by
      ext q; exact h_eq_Lp q.1.1 q.1.2
    rw [heq_sub]
    refine continuous_of_dominated
      (bound := fun t : ℝ ↦ MKp * (t ^ ((1 - β) - 1) * (1 - t) ^ (β - 1))) ?_ ?_ ?_ ?_
    · intro q
      have hcont_t : ContinuousOn (fun t : ℝ ↦ t * Kp (q.1.2 + t * (q.1.1 - q.1.2), q.1.2))
          (Ioo (0 : ℝ) 1) :=
        continuousOn_id.mul (hKp_cont.comp (by fun_prop) fun t ht ↦ by
          simpa [mul_comm t] using segment_mem_volterraTriangle hj q.2 ⟨ht.1.le, ht.2.le⟩)
      exact (hcont_t.aestronglyMeasurable measurableSet_Ioo).mul hbeta_Ioo.aestronglyMeasurable
    · intro q
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hmem : (q.1.2 + t * (q.1.1 - q.1.2), q.1.2) ∈ volterraTriangle j a b := by
        simpa [mul_comm t] using segment_mem_volterraTriangle hj q.2 ⟨ht.1.le, ht.2.le⟩
      have hKM : |Kp (q.1.2 + t * (q.1.1 - q.1.2), q.1.2)| ≤ MKp :=
        (Real.norm_eq_abs _ ▸ hMKp0 _ hmem).trans (le_max_left MKp0 0)
      have hw_nonneg : 0 ≤ t ^ ((1 - β) - 1) * (1 - t) ^ (β - 1) :=
        mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos ht.1, abs_of_nonneg hw_nonneg]
      calc t * |Kp (q.1.2 + t * (q.1.1 - q.1.2), q.1.2)| *
              (t ^ ((1 - β) - 1) * (1 - t) ^ (β - 1))
          ≤ 1 * MKp * (t ^ ((1 - β) - 1) * (1 - t) ^ (β - 1)) := by gcongr; exact ht.2.le
        _ = MKp * (t ^ ((1 - β) - 1) * (1 - t) ^ (β - 1)) := by ring
    · exact hbeta_Ioo.const_mul MKp
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hcont_q : Continuous (fun q : volterraTriangle j a b ↦
          t * Kp (q.1.2 + t * (q.1.1 - q.1.2), q.1.2)) := by
        refine continuous_const.mul (hKp_cont.comp_continuous (by fun_prop) fun q ↦ by
          simpa [mul_comm t] using segment_mem_volterraTriangle hj q.2 ⟨ht.1.le, ht.2.le⟩)
      exact hcont_q.mul continuous_const
  refine ⟨hcont_L, hcont_Lp, fun r ω hrω ↦ ?_⟩
  have hrω_tri : (r, ω) ∈ volterraTriangle j a b := (mem_volterraOffDiag.mp hrω).1
  have hω_Icc : ω ∈ Icc a b := (volterraTriangle_subset_Icc_prod hj a b hrω_tri).2
  have h_eq_fn : (fun x ↦ abelTransformKernel β K (x, ω)) =
      fun x ↦ ∫ t in Ioo (0 : ℝ) 1,
        K (ω + t * (x - ω), ω) * (t ^ ((1 - β) - 1) * (1 - t) ^ (β - 1)) :=
    funext fun x ↦ h_eq_L x ω
  rw [h_eq_fn, h_eq_Lp]
  have hr_slice : r ∈ volterraOpenPSlice j a b ω :=
    (mk_mem_volterraOffDiag_iff_mem_volterraOpenPSlice hj hω_Icc).mp hrω
  let Φ : ℝ → ℝ → ℝ := fun x t ↦
    K (ω + t * (x - ω), ω) * (t ^ ((1 - β) - 1) * (1 - t) ^ (β - 1))
  let Φ' : ℝ → ℝ := fun t ↦
    t * Kp (ω + t * (r - ω), ω) * (t ^ ((1 - β) - 1) * (1 - t) ^ (β - 1))
  let δ₀ : ℝ := if j = 0 then (r - ω) / 2 else (ω - r) / 2
  have hδ₀_pos : 0 < δ₀ := by
    rcases hj with rfl | rfl
    · rw [volterraOpenPSlice_zero hω_Icc.1] at hr_slice
      simp only [δ₀, ↓reduceIte]; linarith [hr_slice.1]
    · rw [volterraOpenPSlice_one hω_Icc.2] at hr_slice
      simp only [δ₀, Nat.one_ne_zero, ↓reduceIte]; linarith [hr_slice.2]
  have hseg_slice : ∀ x ∈ ball r δ₀ ∩ volterraOpenPSlice j a b ω, ∀ u ∈ uIcc r x,
      u ∈ volterraOpenPSlice j a b ω := by
    intro x hx u hu
    have hord : Set.OrdConnected (volterraOpenPSlice j a b ω) := by
      rcases hj with rfl | rfl
      · rw [volterraOpenPSlice_zero hω_Icc.1]; exact ordConnected_Ioc
      · rw [volterraOpenPSlice_one hω_Icc.2]; exact ordConnected_Ico
    exact hord.uIcc_subset hr_slice hx.2 hu
  have hΦ_int : ∀ x ∈ ball r δ₀ ∩ volterraOpenPSlice j a b ω,
      IntegrableOn (Φ x) (Ioo (0 : ℝ) 1) volume := by
    intro x hx
    have hx_tri : (x, ω) ∈ volterraTriangle j a b :=
      (mem_volterraOffDiag.mp
        ((mk_mem_volterraOffDiag_iff_mem_volterraOpenPSlice hj hω_Icc).mpr hx.2)).1
    refine (hbeta_Ioo.const_mul MK).mono' ?_ ?_
    · have hcont_t : ContinuousOn (fun t ↦ K (ω + t * (x - ω), ω)) (Ioo (0 : ℝ) 1) :=
        hK_cont.comp (by fun_prop) fun t ht ↦ by
          simpa [mul_comm t] using segment_mem_volterraTriangle hj hx_tri ⟨ht.1.le, ht.2.le⟩
      exact (hcont_t.aestronglyMeasurable measurableSet_Ioo).mul hbeta_Ioo.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hmem : (ω + t * (x - ω), ω) ∈ volterraTriangle j a b := by
        simpa [mul_comm t] using segment_mem_volterraTriangle hj hx_tri ⟨ht.1.le, ht.2.le⟩
      have hKM : |K (ω + t * (x - ω), ω)| ≤ MK :=
        (Real.norm_eq_abs _ ▸ hMK0 _ hmem).trans (le_max_left MK0 0)
      have hw_nonneg : 0 ≤ t ^ ((1 - β) - 1) * (1 - t) ^ (β - 1) :=
        mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw_nonneg]
      exact mul_le_mul_of_nonneg_right hKM hw_nonneg
  have hΦ'_int : IntegrableOn Φ' (Ioo (0 : ℝ) 1) volume := by
    refine (hbeta_Ioo.const_mul MKp).mono' ?_ ?_
    · have hcont_t : ContinuousOn (fun t ↦ t * Kp (ω + t * (r - ω), ω)) (Ioo (0 : ℝ) 1) :=
        continuousOn_id.mul (hKp_cont.comp (by fun_prop) fun t ht ↦ by
          simpa [mul_comm t] using segment_mem_volterraTriangle hj hrω_tri ⟨ht.1.le, ht.2.le⟩)
      exact (hcont_t.aestronglyMeasurable measurableSet_Ioo).mul hbeta_Ioo.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hmem : (ω + t * (r - ω), ω) ∈ volterraTriangle j a b := by
        simpa [mul_comm t] using segment_mem_volterraTriangle hj hrω_tri ⟨ht.1.le, ht.2.le⟩
      have hKM : |Kp (ω + t * (r - ω), ω)| ≤ MKp :=
        (Real.norm_eq_abs _ ▸ hMKp0 _ hmem).trans (le_max_left MKp0 0)
      have hw_nonneg : 0 ≤ t ^ ((1 - β) - 1) * (1 - t) ^ (β - 1) :=
        mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos ht.1, abs_of_nonneg hw_nonneg]
      calc t * |Kp (ω + t * (r - ω), ω)| * (t ^ ((1 - β) - 1) * (1 - t) ^ (β - 1))
          ≤ 1 * MKp * (t ^ ((1 - β) - 1) * (1 - t) ^ (β - 1)) := by gcongr; exact ht.2.le
        _ = MKp * (t ^ ((1 - β) - 1) * (1 - t) ^ (β - 1)) := by ring
  let cβ : ℝ := ∫ t in Ioo (0 : ℝ) 1, t ^ ((1 - β) - 1) * (1 - t) ^ (β - 1)
  have hcβ_pos : 0 < cβ := by
    have hval := integral_rpow_mul_sub_rpow h1β hβ0 zero_lt_one
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at hval
    have hgam : Real.Gamma (1 - β) * Real.Gamma β / Real.Gamma (1 - β + β) =
        Real.pi / Real.sin (Real.pi * β) := by
      rw [sub_add_cancel, Real.Gamma_one, div_one, mul_comm, Real.Gamma_mul_Gamma_one_sub]
    have hsin_pos : 0 < Real.sin (Real.pi * β) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hβ0) (by nlinarith [Real.pi_pos])
    dsimp only [cβ]
    rw [hval, Real.one_rpow, one_mul, hgam]
    exact div_pos Real.pi_pos hsin_pos
  have hdiff_diffquot : ∀ ε > 0, ∃ s ∈ 𝓝[volterraOpenPSlice j a b ω] r,
      ∀ x ∈ s, x ≠ r → |(x - r)⁻¹ * ((∫ t in Ioo (0 : ℝ) 1, Φ x t) -
        ∫ t in Ioo (0 : ℝ) 1, Φ r t) - ∫ t in Ioo (0 : ℝ) 1, Φ' t| ≤ ε := by
    intro ε hε
    have huc : UniformContinuousOn Kp (volterraTriangle j a b) :=
      (isCompact_volterraTriangle j a b).uniformContinuousOn_of_continuous hKp_cont
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨δ₁, hδ₁, huc_bound⟩ := huc (ε / (cβ + 1)) (by positivity)
    let δ : ℝ := min δ₀ δ₁
    have hδ : 0 < δ := lt_min hδ₀_pos hδ₁
    refine ⟨ball r δ ∩ volterraOpenPSlice j a b ω,
      inter_mem (nhdsWithin_le_nhds (ball_mem_nhds r hδ)) self_mem_nhdsWithin,
      fun x hx hxr ↦ ?_⟩
    have hx_ball : x ∈ ball r δ₀ := mem_ball.mpr ((mem_ball.mp hx.1).trans_le (min_le_left _ _))
    have hx_δ₁ : |x - r| < δ₁ := by
      have h := mem_ball.mp hx.1
      rw [Real.dist_eq] at h
      exact h.trans_le (min_le_right _ _)
    have hΦx_int := hΦ_int x ⟨hx_ball, hx.2⟩
    have hΦr_int := hΦ_int r ⟨mem_ball_self hδ₀_pos, hr_slice⟩
    have hsub_eq : (x - r)⁻¹ * ((∫ t in Ioo (0 : ℝ) 1, Φ x t) -
        ∫ t in Ioo (0 : ℝ) 1, Φ r t) - ∫ t in Ioo (0 : ℝ) 1, Φ' t =
        ∫ t in Ioo (0 : ℝ) 1, ((x - r)⁻¹ * (Φ x t - Φ r t) - Φ' t) := by
      rw [← integral_sub hΦx_int hΦr_int, ← integral_const_mul]
      exact (integral_sub (f := fun t ↦ (x - r)⁻¹ * (Φ x t - Φ r t))
        ((hΦx_int.sub hΦr_int).const_mul (x - r)⁻¹) hΦ'_int).symm
    rw [hsub_eq]
    have hpt_bound : ∀ t ∈ Ioo (0 : ℝ) 1,
        ‖(x - r)⁻¹ * (Φ x t - Φ r t) - Φ' t‖ ≤
          (ε / (cβ + 1)) * (t ^ ((1 - β) - 1) * (1 - t) ^ (β - 1)) := by
      intro t ht
      let g_line : ℝ → ℝ := fun u ↦ K (ω + t * (u - ω), ω)
      let gp_line : ℝ → ℝ := fun u ↦ t * Kp (ω + t * (u - ω), ω)
      have hderiv_line : ∀ u ∈ uIcc r x,
          HasDerivWithinAt g_line (gp_line u) (uIcc r x) u := by
        intro u hu
        have hu_slice : u ∈ volterraOpenPSlice j a b ω := hseg_slice x ⟨hx_ball, hx.2⟩ u hu
        have hu_off : (u, ω) ∈ volterraOffDiag j a b :=
          (mk_mem_volterraOffDiag_iff_mem_volterraOpenPSlice hj hω_Icc).mpr hu_slice
        have hmem_off : (ω + t * (u - ω), ω) ∈ volterraOffDiag j a b := by
          have hu_tri : (u, ω) ∈ volterraTriangle j a b := (mem_volterraOffDiag.mp hu_off).1
          refine mem_volterraOffDiag.mpr ⟨?_, ?_⟩
          · simpa [mul_comm t] using segment_mem_volterraTriangle hj hu_tri ⟨ht.1.le, ht.2.le⟩
          · have hu_ne : u ≠ ω := (mem_volterraOffDiag.mp hu_off).2
            intro heq
            dsimp only at heq
            have hmul : t * (u - ω) = 0 := by linarith
            exact (mul_eq_zero.mp hmul).elim ht.1.ne' (fun h ↦ hu_ne (sub_eq_zero.mp h))
        have hmap_uIcc : MapsTo (fun v : ℝ ↦ ω + t * (v - ω)) (uIcc r x)
            (volterraOpenPSlice j a b ω) := by
          intro v hv
          have hv_slice : v ∈ volterraOpenPSlice j a b ω := hseg_slice x ⟨hx_ball, hx.2⟩ v hv
          have hv_off : (v, ω) ∈ volterraOffDiag j a b :=
            (mk_mem_volterraOffDiag_iff_mem_volterraOpenPSlice hj hω_Icc).mpr hv_slice
          have hv_tri : (v, ω) ∈ volterraTriangle j a b := (mem_volterraOffDiag.mp hv_off).1
          have hseg : (ω + t * (v - ω), ω) ∈ volterraTriangle j a b := by
            simpa [mul_comm t] using segment_mem_volterraTriangle hj hv_tri ⟨ht.1.le, ht.2.le⟩
          refine (mk_mem_volterraOffDiag_iff_mem_volterraOpenPSlice hj hω_Icc).mp
            (mem_volterraOffDiag.mpr ⟨hseg, ?_⟩)
          have hv_ne : v ≠ ω := (mem_volterraOffDiag.mp hv_off).2
          intro heq
          dsimp only at heq
          have hmul : t * (v - ω) = 0 := by linarith
          exact (mul_eq_zero.mp hmul).elim ht.1.ne' (fun h ↦ hv_ne (sub_eq_zero.mp h))
        have hK_d := volterraFstDeriv_hasDerivWithinAt hK hmem_off
        have haff : HasDerivWithinAt (fun v : ℝ ↦ ω + t * (v - ω)) t (uIcc r x) u := by
          simpa using ((hasDerivWithinAt_id u (uIcc r x)).sub_const ω).const_mul t |>.const_add ω
        have hd := hK_d.comp u haff hmap_uIcc
        exact hd.congr_deriv (show volterraFstDeriv j a b K hK (ω + t * (u - ω), ω) * t =
          gp_line u by simp only [gp_line, Kp]; ring)
      have hderiv_err : ∀ u ∈ uIcc r x,
          HasDerivWithinAt (fun v ↦ g_line v - v * gp_line r) (gp_line u - gp_line r)
            (uIcc r x) u := fun u hu ↦
        (hderiv_line u hu).fun_sub
          (((hasDerivWithinAt_id u (uIcc r x)).mul_const (gp_line r)).congr_deriv (one_mul _))
      have hderiv_bound : ∀ u ∈ uIcc r x,
          ‖gp_line u - gp_line r‖ ≤ ε / (cβ + 1) := by
        intro u hu
        have hu_slice : u ∈ volterraOpenPSlice j a b ω := hseg_slice x ⟨hx_ball, hx.2⟩ u hu
        have hu_tri : (u, ω) ∈ volterraTriangle j a b :=
          (mem_volterraOffDiag.mp
            ((mk_mem_volterraOffDiag_iff_mem_volterraOpenPSlice hj hω_Icc).mpr hu_slice)).1
        have hp1 : (ω + t * (u - ω), ω) ∈ volterraTriangle j a b := by
          simpa [mul_comm t] using segment_mem_volterraTriangle hj hu_tri ⟨ht.1.le, ht.2.le⟩
        have hp2 : (ω + t * (r - ω), ω) ∈ volterraTriangle j a b := by
          simpa [mul_comm t] using segment_mem_volterraTriangle hj hrω_tri ⟨ht.1.le, ht.2.le⟩
        have hdist_pt : dist (ω + t * (u - ω), ω) (ω + t * (r - ω), ω) < δ₁ := by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
          have heq_sub : (ω + t * (u - ω), ω).1 - (ω + t * (r - ω), ω).1 = t * (u - r) := by ring
          rw [heq_sub, abs_mul, abs_of_pos ht.1]
          have hur : |u - r| ≤ |x - r| := by
            rcases mem_uIcc.mp hu with ⟨hru, hux⟩ | ⟨hxu, hur'⟩
            · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
              linarith
            · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
              linarith
          calc t * |u - r| ≤ 1 * |x - r| := mul_le_mul ht.2.le hur (abs_nonneg _) zero_le_one
            _ = |x - r| := one_mul _
            _ < δ₁ := hx_δ₁
        have hKp_diff :
            |Kp (ω + t * (u - ω), ω) - Kp (ω + t * (r - ω), ω)| < ε / (cβ + 1) := by
          simpa [Real.dist_eq] using huc_bound _ hp1 _ hp2 hdist_pt
        rw [Real.norm_eq_abs]
        calc |gp_line u - gp_line r|
            = t * |Kp (ω + t * (u - ω), ω) - Kp (ω + t * (r - ω), ω)| := by
              dsimp [gp_line]; rw [← mul_sub, abs_mul, abs_of_pos ht.1]
          _ ≤ 1 * (ε / (cβ + 1)) := mul_le_mul ht.2.le hKp_diff.le (abs_nonneg _) zero_le_one
          _ = ε / (cβ + 1) := one_mul _
      have hmvt := (convex_uIcc r x).norm_image_sub_le_of_norm_hasDerivWithin_le
        hderiv_err hderiv_bound left_mem_uIcc right_mem_uIcc
      have hdiff_id : (g_line x - x * gp_line r) - (g_line r - r * gp_line r) =
          g_line x - g_line r - (x - r) * gp_line r := by ring
      rw [hdiff_id, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
      have hquot_le : |(x - r)⁻¹ * (g_line x - g_line r) - gp_line r| ≤ ε / (cβ + 1) := by
        have hxr' : x - r ≠ 0 := sub_ne_zero.mpr hxr
        calc |(x - r)⁻¹ * (g_line x - g_line r) - gp_line r|
            = |(x - r)⁻¹ * (g_line x - g_line r - (x - r) * gp_line r)| := by
              congr 1; field_simp [hxr']
          _ = |x - r|⁻¹ * |g_line x - g_line r - (x - r) * gp_line r| := by rw [abs_mul, abs_inv]
          _ ≤ |x - r|⁻¹ * ((ε / (cβ + 1)) * |x - r|) := by gcongr
          _ = ε / (cβ + 1) := by field_simp [abs_ne_zero.mpr hxr']
      have hw_nonneg : 0 ≤ t ^ ((1 - β) - 1) * (1 - t) ^ (β - 1) :=
        mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _)
      rw [Real.norm_eq_abs]
      calc |(x - r)⁻¹ * (Φ x t - Φ r t) - Φ' t|
          = |((x - r)⁻¹ * (g_line x - g_line r) - gp_line r) *
              (t ^ ((1 - β) - 1) * (1 - t) ^ (β - 1))| := by
            congr 1; simp only [Φ, Φ', g_line, gp_line]; ring
        _ = |(x - r)⁻¹ * (g_line x - g_line r) - gp_line r| *
              (t ^ ((1 - β) - 1) * (1 - t) ^ (β - 1)) := by
            rw [abs_mul, abs_of_nonneg hw_nonneg]
        _ ≤ (ε / (cβ + 1)) * (t ^ ((1 - β) - 1) * (1 - t) ^ (β - 1)) := by gcongr
    have hnorm_int : ‖∫ t in Ioo (0 : ℝ) 1, ((x - r)⁻¹ * (Φ x t - Φ r t) - Φ' t)‖ ≤
        ∫ t in Ioo (0 : ℝ) 1, (ε / (cβ + 1)) * (t ^ ((1 - β) - 1) * (1 - t) ^ (β - 1)) :=
      norm_integral_le_of_norm_le (hbeta_Ioo.const_mul (ε / (cβ + 1)))
        ((ae_restrict_mem measurableSet_Ioo).mono hpt_bound)
    rw [Real.norm_eq_abs] at hnorm_int
    refine hnorm_int.trans ?_
    rw [integral_const_mul]
    have hcβ_eq : ∫ t in Ioo (0 : ℝ) 1, t ^ ((1 - β) - 1) * (1 - t) ^ (β - 1) = cβ := rfl
    rw [hcβ_eq]
    calc (ε / (cβ + 1)) * cβ ≤ (ε / (cβ + 1)) * (cβ + 1) := by gcongr; linarith
      _ = ε := div_mul_cancel₀ ε (by linarith)
  rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨s, hs, hbound⟩ := hdiff_diffquot (ε / 2) (by positivity)
  rw [Metric.mem_nhdsWithin_iff] at hs
  obtain ⟨δ, hδ, hsub⟩ := hs
  refine ⟨δ, hδ, fun {x} hx hdist ↦ ?_⟩
  simp only [slope, Real.dist_eq, vsub_eq_sub, smul_eq_mul]
  exact (hbound x (hsub ⟨hdist, hx.1⟩) hx.2).trans_lt (half_lt_self hε)

/-- For `j = 0` or `j = 1`, `a ≤ b`, `0 < β`, and `f ∈ L^2([a, b])`, the Abel smoothing transform
has slicewise integrable integrand a.e. and belongs to `L^2([a, b])`. -/
theorem memLp_abelTransform {j : ℕ} (hj : j = 0 ∨ j = 1) {a b β : ℝ} (hab : a ≤ b) (hβ : 0 < β)
    {f : ℝ → ℝ} (hf : MemLp f 2 (volume.restrict (Icc a b))) :
    (∀ᵐ p ∂(volume.restrict (Icc a b)),
        IntegrableOn (fun ω ↦ f ω / ((-1 : ℝ) ^ j * (p - ω)) ^ (1 - β))
          (volterraSlice j a b p) volume) ∧
      MemLp (abelTransform j a b β f) 2 (volume.restrict (Icc a b)) := by
  have h := memLp_weaklySingularVolterra hj hab (sub_lt_self 1 hβ)
    (continuousOn_const : ContinuousOn (fun _ : ℝ × ℝ ↦ (1 : ℝ)) (volterraTriangle j a b)) hf
  refine ⟨h.1.mono fun p hp ↦ hp.congr_fun (fun ω _ ↦ ?_) (measurableSet_volterraSlice j a b p), ?_⟩
  · simp only [weaklySingularKernel_apply, div_eq_mul_inv, one_mul, mul_comm]
  · rw [abelTransform_def]
    exact h.2

/-- `abelTransform j a b β g` is integrable on `Icc a b` when `0 < β` and `g ∈ L^2([a, b])`. -/
theorem abelTransform_integrableOn_Icc {j : ℕ} (hj : j = 0 ∨ j = 1) {a b β : ℝ} (hab : a ≤ b)
    (hβ : 0 < β) {g : ℝ → ℝ} (hg : MemLp g 2 (volume.restrict (Icc a b))) :
    IntegrableOn (abelTransform j a b β g) (Icc a b) volume := by
  rw [abelTransform_def]
  exact weaklySingularVolterra_integrableOn_Icc hj hab (sub_lt_self 1 hβ) continuousOn_const hg

/-- Congruence for `abelTransform` under a.e. equality on `Icc a b`. -/
theorem abelTransform_congr_ae {j : ℕ} (hj : j = 0 ∨ j = 1) {a b : ℝ} (β : ℝ)
    {g₁ g₂ : ℝ → ℝ} (hg : g₁ =ᵐ[volume.restrict (Icc a b)] g₂) {r : ℝ} (hr : r ∈ Icc a b) :
    abelTransform j a b β g₁ r = abelTransform j a b β g₂ r := by
  rw [abelTransform_def, abelTransform_def]
  exact weaklySingularVolterra_congr_ae hj (1 - β) (fun _ ↦ 1) hg hr

/-- Vanishing of `abelTransform` for functions equal to `0` a.e. on `Icc a b`. -/
theorem abelTransform_eq_zero_of_ae_zero {j : ℕ} (hj : j = 0 ∨ j = 1) {a b : ℝ} (β : ℝ)
    {g : ℝ → ℝ} (hg : g =ᵐ[volume.restrict (Icc a b)] 0) {r : ℝ} (hr : r ∈ Icc a b) :
    abelTransform j a b β g r = 0 := by
  rw [abelTransform_congr_ae hj β hg hr, abelTransform_apply]
  simp

/-- Subtraction linearity of `abelTransform` almost everywhere on `Icc a b`. -/
theorem abelTransform_sub_ae {j : ℕ} (hj : j = 0 ∨ j = 1) {a b β : ℝ} (hab : a ≤ b) (hβ : 0 < β)
    {g₁ g₂ : ℝ → ℝ} (hg₁ : MemLp g₁ 2 (volume.restrict (Icc a b)))
    (hg₂ : MemLp g₂ 2 (volume.restrict (Icc a b))) :
    abelTransform j a b β (g₁ - g₂) =ᵐ[volume.restrict (Icc a b)]
      abelTransform j a b β g₁ - abelTransform j a b β g₂ := by
  rw [abelTransform_def, abelTransform_def, abelTransform_def]
  exact weaklySingularVolterra_sub_ae hj hab (sub_lt_self 1 hβ) continuousOn_const hg₁ hg₂

/-- `abelTransformKernel β K` inherits `HasContinuousFstDerivOnVolterra` from `K`. -/
theorem hasContinuousFstDerivOnVolterra_abelTransformKernel {j : ℕ} (hj : j = 0 ∨ j = 1)
    {a b β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {K : ℝ × ℝ → ℝ}
    (hK : HasContinuousFstDerivOnVolterra j a b K) :
    HasContinuousFstDerivOnVolterra j a b (abelTransformKernel β K) := by
  obtain ⟨hL, hLp, hd⟩ := continuousOn_abelTransformKernel_and_deriv hj hβ0 hβ1 hK
  exact HasContinuousFstDerivOnVolterra.of_hasDerivWithinAt hL hLp hd

/-- Nonvanishing on the diagonal: `abelTransformKernel β K (r, r) ≠ 0` when `0 < β < 1` and
`K (r, r) ≠ 0`. -/
theorem abelTransformKernel_diag_ne_zero {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    {K : ℝ × ℝ → ℝ} {r : ℝ} (hK : K (r, r) ≠ 0) :
    abelTransformKernel β K (r, r) ≠ 0 := by
  rw [abelTransformKernel_diag hβ0 hβ1]
  have hsin : 0 < Real.sin (Real.pi * β) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hβ0) (by nlinarith [Real.pi_pos])
  exact mul_ne_zero (div_ne_zero Real.pi_pos.ne' hsin.ne') hK

/-- **Abel smoothing identity**: for `j = 0` or `j = 1`, `β ∈ (0, 1)`,
`r ∈ [a, b]`, continuous `K` on `volterraTriangle j a b`, and `f ∈ L^2([a, b])`, applying
`abelTransform j a b β` to `weaklySingularVolterra j a b β K f` yields the integral operator with
kernel `abelTransformKernel β K`. -/
theorem abelTransform_weaklySingularVolterra_eq {j : ℕ} (hj : j = 0 ∨ j = 1)
    {a b r β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hr : r ∈ Icc a b)
    {K : ℝ × ℝ → ℝ} (hK : ContinuousOn K (volterraTriangle j a b)) {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Icc a b))) :
    abelTransform j a b β (weaklySingularVolterra j a b β K f) r =
      ∫ ω in volterraSlice j a b r, abelTransformKernel β K (r, ω) * f ω := by
  classical
  let μ := volume.restrict (Icc a b)
  let S_prod : Set (ℝ × ℝ) :=
    {q : ℝ × ℝ | q.1 ∈ volterraSlice j a b r ∧ q.2 ∈ volterraSlice j a b q.1}
  let F : ℝ × ℝ → ℝ := S_prod.indicator fun q ↦
    (((-1 : ℝ) ^ j * (r - q.1)) ^ (β - 1)) *
      (weaklySingularKernel j β K (q.1, q.2) * f q.2)
  have hF_int : Integrable F (μ.prod μ) :=
    integrable_abelVolterra_prod hj hβ0 hβ1 hr hK hf
  have hfubini : (∫ p, (∫ ω, F (p, ω) ∂μ) ∂μ) = ∫ ω, (∫ p, F (p, ω) ∂μ) ∂μ :=
    (integral_prod F hF_int).symm.trans (integral_prod_symm F hF_int)
  have hlhs : (∫ p, (∫ ω, F (p, ω) ∂μ) ∂μ) =
      abelTransform j a b β (weaklySingularVolterra j a b β K f) r := by
    have hinner : (fun p ↦ ∫ ω, F (p, ω) ∂μ) =
        (volterraSlice j a b r).indicator (fun p ↦
          weaklySingularVolterra j a b β K f p / ((-1 : ℝ) ^ j * (r - p)) ^ (1 - β)) := by
      ext p
      by_cases hp : p ∈ volterraSlice j a b r
      · have hp_Icc : p ∈ Icc a b := volterraSlice_subset_Icc hj hr hp
        have hsub : volterraSlice j a b p ⊆ Icc a b := volterraSlice_subset_Icc hj hp_Icc
        have hslice_eq : (fun ω ↦ F (p, ω)) = (volterraSlice j a b p).indicator (fun ω ↦
            (((-1 : ℝ) ^ j * (r - p)) ^ (β - 1)) *
              (weaklySingularKernel j β K (p, ω) * f ω)) := by
          ext ω
          by_cases hω : ω ∈ volterraSlice j a b p
          · have hpω : (p, ω) ∈ S_prod := ⟨hp, hω⟩
            simp only [F, indicator_of_mem hpω, indicator_of_mem hω]
          · have hpω : (p, ω) ∉ S_prod := fun h ↦ hω h.2
            simp only [F, indicator_of_notMem hpω, indicator_of_notMem hω]
        have hnonneg : 0 ≤ (-1 : ℝ) ^ j * (r - p) :=
          nonneg_signed_sub_of_mem_volterraSlice hj hp
        rw [hslice_eq, integral_indicator (measurableSet_volterraSlice j a b p),
          Measure.restrict_restrict_of_subset hsub, integral_const_mul, indicator_of_mem hp,
          ← weaklySingularVolterra_apply, div_eq_mul_inv,
          ← Real.rpow_neg hnonneg, show -(1 - β) = β - 1 by ring, mul_comm]
      · have hzero : ∀ ω, F (p, ω) = 0 := fun ω ↦ by
          have hpω : (p, ω) ∉ S_prod := fun h ↦ hp h.1
          simp only [F, indicator_of_notMem hpω]
        simp only [hzero, integral_zero, indicator_of_notMem hp]
    rw [hinner, integral_indicator (measurableSet_volterraSlice j a b r),
      Measure.restrict_restrict_of_subset (volterraSlice_subset_Icc hj hr),
      abelTransform_apply]
  have hrhs : (∫ ω, (∫ p, F (p, ω) ∂μ) ∂μ) =
      ∫ ω in volterraSlice j a b r, abelTransformKernel β K (r, ω) * f ω := by
    have hae_ne : ∀ᵐ ω ∂μ, ω ≠ r := by
      rw [ae_iff, show {ω : ℝ | ¬ω ≠ r} = {r} by ext ω; simp]
      exact nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ {r}).trans_eq Real.volume_singleton)
    have hae_eq : (fun ω ↦ ∫ p, F (p, ω) ∂μ) =ᵐ[μ]
        (volterraSlice j a b r).indicator (fun ω ↦ abelTransformKernel β K (r, ω) * f ω) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc, hae_ne] with ω hω hωr
      by_cases hω_mem : ω ∈ volterraSlice j a b r
      · rw [indicator_of_mem hω_mem]
        have hpow_cancel : ∀ {d : ℝ}, 0 < d →
            d * (d ^ (β - 1) * (d ^ β)⁻¹) = 1 := fun {d} hd ↦ by
          calc d * (d ^ (β - 1) * (d ^ β)⁻¹)
              = d ^ (1 : ℝ) * d ^ (β - 1) * d ^ (-β) := by
                rw [Real.rpow_one, Real.rpow_neg hd.le, mul_assoc]
            _ = d ^ (1 + (β - 1) + -β) := by
                rw [← Real.rpow_add hd, ← Real.rpow_add hd]
            _ = 1 := by
                rw [show (1 : ℝ) + (β - 1) + -β = 0 by ring, Real.rpow_zero]
        rcases hj with rfl | rfl
        · rw [volterraSlice_zero] at hω_mem
          have hlt : ω < r := lt_of_le_of_ne hω_mem.2 hωr
          have hd : 0 < r - ω := sub_pos.mpr hlt
          have hsub : Icc ω r ⊆ Icc a b := Icc_subset_Icc hω.1 hr.2
          have hp_eq : (fun p ↦ F (p, ω)) = (Icc ω r).indicator (fun p ↦
              ((r - p) ^ (β - 1) * (K (p, ω) / (p - ω) ^ β)) * f ω) := by
            ext p
            by_cases hp : p ∈ Icc ω r
            · have hpS : (p, ω) ∈ S_prod := by
                simp only [S_prod, mem_ofPred_eq, volterraSlice_zero, mem_Icc]
                exact ⟨⟨hω_mem.1.trans hp.1, hp.2⟩, hω_mem.1, hp.1⟩
              dsimp only [F]
              rw [indicator_of_mem hp, indicator_of_mem hpS, weaklySingularKernel_apply]
              dsimp only
              simp only [pow_zero, one_mul, mul_assoc]
            · have hpS : (p, ω) ∉ S_prod := by
                simp only [S_prod, mem_ofPred_eq, volterraSlice_zero, mem_Icc]
                rintro ⟨⟨_, hpr⟩, _, hωp⟩
                exact hp ⟨hωp, hpr⟩
              dsimp only [F]
              rw [indicator_of_notMem hp, indicator_of_notMem hpS]
          rw [hp_eq, integral_indicator measurableSet_Icc,
            Measure.restrict_restrict_of_subset hsub, integral_Icc_eq_integral_Ioc,
            ← intervalIntegral.integral_of_le hlt.le, intervalIntegral.integral_mul_const]
          congr 1
          have hcomp := intervalIntegral.smul_integral_comp_mul_add
            (fun p ↦ (r - p) ^ (β - 1) * (K (p, ω) / (p - ω) ^ β)) (r - ω) ω (a := 0) (b := 1)
          simp only [mul_zero, zero_add, mul_one, sub_add_cancel, smul_eq_mul] at hcomp
          rw [← hcomp, ← intervalIntegral.integral_const_mul, abelTransformKernel_apply]
          refine intervalIntegral.integral_congr_uIoo fun t ht ↦ ?_
          rw [uIoo_of_le zero_le_one] at ht
          have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
          have h1 : r - ((r - ω) * t + ω) = (1 - t) * (r - ω) := by ring
          have h2 : (r - ω) * t + ω - ω = t * (r - ω) := by ring
          have h3 : ω + t * (r - ω) = (r - ω) * t + ω := by ring
          rw [h1, h2, h3, Real.mul_rpow ht1.le hd.le, Real.mul_rpow ht.1.le hd.le]
          have hinv : (1 - t) ^ (β - 1) = ((1 - t) ^ (1 - β))⁻¹ := by
            rw [show β - 1 = -(1 - β) by ring, Real.rpow_neg ht1.le]
          have hc : (r - ω) * (((1 - t) ^ (β - 1) * (r - ω) ^ (β - 1)) *
              (K ((r - ω) * t + ω, ω) / (t ^ β * (r - ω) ^ β))) =
              ((r - ω) * ((r - ω) ^ (β - 1) * ((r - ω) ^ β)⁻¹)) *
                (K ((r - ω) * t + ω, ω) / (t ^ β * (1 - t) ^ (1 - β))) := by
            rw [hinv, div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_inv]
            ring
          rw [hc, hpow_cancel hd, one_mul]
        · rw [volterraSlice_one] at hω_mem
          have hlt : r < ω := lt_of_le_of_ne hω_mem.1 hωr.symm
          have hd : 0 < ω - r := sub_pos.mpr hlt
          have hsub : Icc r ω ⊆ Icc a b := Icc_subset_Icc hr.1 hω.2
          have hp_eq : (fun p ↦ F (p, ω)) = (Icc r ω).indicator (fun p ↦
              ((p - r) ^ (β - 1) * (K (p, ω) / (ω - p) ^ β)) * f ω) := by
            ext p
            by_cases hp : p ∈ Icc r ω
            · have hpS : (p, ω) ∈ S_prod := by
                simp only [S_prod, mem_ofPred_eq, volterraSlice_one, mem_Icc]
                exact ⟨⟨hp.1, hp.2.trans hω_mem.2⟩, hp.2, hω_mem.2⟩
              dsimp only [F]
              rw [indicator_of_mem hp, indicator_of_mem hpS, weaklySingularKernel_apply]
              dsimp only
              rw [pow_one, neg_one_mul, neg_sub, neg_one_mul, neg_sub]
              ring
            · have hpS : (p, ω) ∉ S_prod := by
                simp only [S_prod, mem_ofPred_eq, volterraSlice_one, mem_Icc]
                rintro ⟨⟨hrp, _⟩, hpω, _⟩
                exact hp ⟨hrp, hpω⟩
              dsimp only [F]
              rw [indicator_of_notMem hp, indicator_of_notMem hpS]
          rw [hp_eq, integral_indicator measurableSet_Icc,
            Measure.restrict_restrict_of_subset hsub, integral_Icc_eq_integral_Ioc,
            ← intervalIntegral.integral_of_le hlt.le, intervalIntegral.integral_mul_const]
          congr 1
          rw [intervalIntegral.integral_symm ω r]
          have hcomp := intervalIntegral.smul_integral_comp_mul_add
            (fun p ↦ (p - r) ^ (β - 1) * (K (p, ω) / (ω - p) ^ β)) (r - ω) ω (a := 0) (b := 1)
          simp only [mul_zero, zero_add, mul_one, sub_add_cancel, smul_eq_mul] at hcomp
          rw [← hcomp, show -((r - ω) * ∫ t in (0 : ℝ)..1,
              ((r - ω) * t + ω - r) ^ (β - 1) *
                (K ((r - ω) * t + ω, ω) / (ω - ((r - ω) * t + ω)) ^ β)) =
              (ω - r) * ∫ t in (0 : ℝ)..1,
              ((r - ω) * t + ω - r) ^ (β - 1) *
                (K ((r - ω) * t + ω, ω) / (ω - ((r - ω) * t + ω)) ^ β) by ring,
            ← intervalIntegral.integral_const_mul, abelTransformKernel_apply]
          refine intervalIntegral.integral_congr_uIoo fun t ht ↦ ?_
          rw [uIoo_of_le zero_le_one] at ht
          have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
          have h1 : (r - ω) * t + ω - r = (1 - t) * (ω - r) := by ring
          have h2 : ω - ((r - ω) * t + ω) = t * (ω - r) := by ring
          have h3 : ω + t * (r - ω) = (r - ω) * t + ω := by ring
          rw [h1, h2, h3, Real.mul_rpow ht1.le hd.le, Real.mul_rpow ht.1.le hd.le]
          have hinv : (1 - t) ^ (β - 1) = ((1 - t) ^ (1 - β))⁻¹ := by
            rw [show β - 1 = -(1 - β) by ring, Real.rpow_neg ht1.le]
          have hc : (ω - r) * (((1 - t) ^ (β - 1) * (ω - r) ^ (β - 1)) *
              (K ((r - ω) * t + ω, ω) / (t ^ β * (ω - r) ^ β))) =
              ((ω - r) * ((ω - r) ^ (β - 1) * ((ω - r) ^ β)⁻¹)) *
                (K ((r - ω) * t + ω, ω) / (t ^ β * (1 - t) ^ (1 - β))) := by
            rw [hinv, div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_inv]
            ring
          rw [hc, hpow_cancel hd, one_mul]
      · have hzero : ∀ p, F (p, ω) = 0 := fun p ↦ by
          have hpS : (p, ω) ∉ S_prod := by
            rintro ⟨hp1, hp2⟩
            apply hω_mem
            rcases hj with rfl | rfl
            · simp only [volterraSlice_zero] at hp1 hp2 ⊢
              exact ⟨hp2.1, hp2.2.trans hp1.2⟩
            · simp only [volterraSlice_one] at hp1 hp2 ⊢
              exact ⟨hp1.1.trans hp2.1, hp2.2⟩
          simp only [F, indicator_of_notMem hpS]
        simp only [hzero, integral_zero, indicator_of_notMem hω_mem]
    rw [integral_congr_ae hae_eq,
      integral_indicator (measurableSet_volterraSlice j a b r),
      Measure.restrict_restrict_of_subset (volterraSlice_subset_Icc hj hr)]
  exact hlhs.symm.trans (hfubini.trans hrhs)

end Papers.arxiv_2306_08180

end
end
