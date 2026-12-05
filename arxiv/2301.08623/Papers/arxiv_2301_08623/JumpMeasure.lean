module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karma Dajani, Slade Sanderson, "Ergodic
   properties of a parameterised family of symmetric golden maps: the matching phenomenon
   revisited", arXiv:2301.08623, https://arxiv.org/abs/2301.08623. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_08623.Ergodicity

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Section 3.1 (Part 3): Jump Measure `μ_α`, Invariance, Uniqueness, and Theorem 3.1

Formalizes the jump-measure characterization, invariance, uniqueness, ergodicity, and Theorem 3.1
for `T_α` (`α ∈ (1, β]`) in Subsection 3.1 of Dajani and Sanderson (arXiv:2301.08623):
- `muMeasure_apply_eq`: Equation (12) `μ_α(A) = ν_α(S_α⁻¹(A) ∩ J_0) / ν_α(J_0)`.
- `isProbabilityMeasure_muMeasure` and `muMeasure_equiv_volume`: probability and equivalence to
  Lebesgue measure on `[-1, 1]` for all `α ∈ [1, β]`.
- `measurePreserving_T_muMeasure`: `T_α`-invariance for all `α ∈ [1, β]`.
- `unique_acipm_T` and `ergodic_T_muMeasure`: uniqueness via Eq. (13) and ergodicity for
  `α ∈ (1, β]`.
- `mu_alpha_thm`: Theorem 3.1 (`mu_alpha_thm`).

## Source correspondence
Compiled LaTeX lines 880–905 (`mu_alpha`, `mu_alpha_thm`, `rho_alpha`) of
`arXiv:2301.08623`
`ergodic_properties_of_a_parameterised_family_of_symmetric_golden_maps.tex`
(arXiv:2301.08623v1).
-/

public section

namespace Papers.arxiv_2301_08623

open Set Filter Topology MeasureTheory
open scoped ENNReal

/-! ### Jump-measure formula, invariance, uniqueness, ergodicity, and Theorem 3.1 for `μ_α` -/

/-- Equation (12): for `α ∈ (1, β]` and measurable `A`, `μ_α(A) = ν_α(S_α⁻¹(A) ∩ J_0) / ν_α(J_0)`.
When `A ⊆ [-1, 1]`, `(S α) ⁻¹' A ∩ J_zero = (fun x => β * x) ⁻¹' A = (1 / β) • A`. -/
theorem muMeasure_apply_eq {α : ℝ} (hα : α ∈ Ioc (1 : ℝ) β) {A : Set ℝ} (hA : MeasurableSet A) :
    muMeasure α A = nuMeasure α ((S α) ⁻¹' A ∩ J_zero) / nuMeasure α J_zero := by
  have hαIcc : α ∈ Icc (1 : ℝ) β := ⟨hα.1.le, hα.2⟩
  have : IsProbabilityMeasure (nuMeasure α) := isProbabilityMeasure_nuMeasure hαIcc
  have hJ0_pos : 0 < (nuMeasure α).real J_zero := nuMeasure_J_zero_pos hαIcc
  have hJ0_top : nuMeasure α J_zero ≠ ⊤ := measure_ne_top _ _
  have hm_pre : MeasurableSet ((S α) ⁻¹' A ∩ J_zero) :=
    (hA.preimage (measurable_S α)).inter measurableSet_J_zero
  have hnu : nuMeasure α ((S α) ⁻¹' A ∩ J_zero) =
      ENNReal.ofReal (1 / β) * ∫⁻ y in A ∩ Icc (-1 : ℝ) 1, ENNReal.ofReal (fDensity α (y / β)) := by
    rw [nuMeasure_def, withDensity_apply _ hm_pre, Measure.restrict_restrict hm_pre,
      inter_eq_left.mpr (inter_subset_right.trans J_zero_subset_Icc), (S_preimage_J_branches α A).1]
    let h : ℝ → ℝ≥0∞ := (A ∩ Icc (-1 : ℝ) 1).indicator fun y => ENNReal.ofReal (fDensity α (y / β))
    have hm_h : Measurable h :=
      (((measurable_fDensity α).comp (measurable_id.div_const β)).ennreal_ofReal).indicator
        (hA.inter measurableSet_Icc)
    have hpt (x : ℝ) :
        ((fun y : ℝ => β * y + 0) ⁻¹' (A ∩ Icc (-1 : ℝ) 1)).indicator
          (fun z => ENNReal.ofReal (fDensity α z)) x = h (β * x) := by
      simp only [add_zero]
      by_cases hx : β * x ∈ A ∩ Icc (-1 : ℝ) 1
      · rw [indicator_of_mem (show x ∈ (fun y => β * y) ⁻¹' (A ∩ Icc (-1 : ℝ) 1) from hx)]
        simp [h, indicator_of_mem hx, mul_div_cancel_left₀ x β_ne_zero]
      · rw [indicator_of_notMem (show x ∉ (fun y => β * y) ⁻¹' (A ∩ Icc (-1 : ℝ) 1) from hx)]
        simp [h, indicator_of_notMem hx]
    rw [← lintegral_indicator
      ((hA.inter measurableSet_Icc).preimage ((measurable_const_mul β).add_const 0))]
    simp_rw [hpt]
    rw [← lintegral_map hm_h (measurable_const_mul β), Real.map_volume_mul_left β_ne_zero,
      lintegral_smul_measure, smul_eq_mul, abs_of_pos (inv_pos.mpr β_pos), one_div,
      lintegral_indicator (hA.inter measurableSet_Icc)]
  rw [muMeasure_def, withDensity_apply _ hA, Measure.restrict_restrict hA]
  have hg_eq : ∀ x ∈ A ∩ Icc (-1 : ℝ) 1, ENNReal.ofReal (gDensity α x) =
      ENNReal.ofReal (1 / (β * (nuMeasure α).real J_zero)) *
        ENNReal.ofReal (fDensity α (x / β)) := fun x _ => by
    simp only [gDensity_def, ne_of_gt hα.1, ↓reduceIte]
    rw [← ENNReal.ofReal_mul (by positivity [β_pos, hJ0_pos])]; congr 1; ring
  have hdiv : ∀ a b : ℝ≥0∞, a / b = b⁻¹ * a := fun a b => by rw [div_eq_mul_inv, mul_comm]
  rw [setLIntegral_congr_fun (hA.inter measurableSet_Icc) hg_eq,
    lintegral_const_mul' (ENNReal.ofReal (1 / (β * (nuMeasure α).real J_zero))) _
      ENNReal.ofReal_ne_top,
    hnu, hdiv, ← mul_assoc]
  congr 1
  rw [show 1 / (β * (nuMeasure α).real J_zero) =
      ((nuMeasure α).real J_zero)⁻¹ * (1 / β) by field_simp [β_ne_zero, hJ0_pos.ne'],
    ENNReal.ofReal_mul (inv_nonneg.mpr hJ0_pos.le), ENNReal.ofReal_inv_of_pos hJ0_pos,
    Measure.real_def, ENNReal.ofReal_toReal hJ0_top]

/-- Rescaled preimage form of Equation (12) on `[-1, 1]`. -/
lemma muMeasure_apply_eq_preimage_mul {α : ℝ} (hα : α ∈ Ioc (1 : ℝ) β) {A : Set ℝ}
    (hA : MeasurableSet A) (hAsub : A ⊆ Icc (-1 : ℝ) 1) :
    muMeasure α A = nuMeasure α ((fun x => β * x) ⁻¹' A) / nuMeasure α J_zero := by
  rw [muMeasure_apply_eq hα hA, (S_preimage_J_branches α A).1, inter_eq_left.mpr hAsub]
  simp only [add_zero]

/-- For every `α ∈ [1, β]`, `μ_α` is a probability measure on `[-1, 1]`. -/
theorem isProbabilityMeasure_muMeasure {α : ℝ} (hα : α ∈ Icc (1 : ℝ) β) :
    IsProbabilityMeasure (muMeasure α) := ⟨by
  by_cases h1 : α = 1
  · subst h1
    rw [muMeasure_def, withDensity_apply _ .univ, Measure.restrict_univ,
      setLIntegral_congr_fun measurableSet_Icc (g := fun _ => ENNReal.ofReal (1 / 2))
        (fun x hx => by rw [gDensity_def]; simp [hx]),
      setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  · have hα' : α ∈ Ioc (1 : ℝ) β := ⟨lt_of_le_of_ne hα.1 (Ne.symm h1), hα.2⟩
    have : IsProbabilityMeasure (nuMeasure α) := isProbabilityMeasure_nuMeasure hα
    have hJ0_pos : 0 < (nuMeasure α).real J_zero := nuMeasure_J_zero_pos hα
    have hJ0_ne0 : nuMeasure α J_zero ≠ 0 := fun h0 => by simp [Measure.real_def, h0] at hJ0_pos
    rw [muMeasure_apply_eq hα' .univ, preimage_univ, univ_inter,
      ENNReal.div_self hJ0_ne0 (measure_ne_top _ _)]⟩

/-- For every `α ∈ [1, β]`, `μ_α` is mutually absolutely continuous with respect to Lebesgue
measure restricted to `[-1, 1]`. -/
theorem muMeasure_equiv_volume {α : ℝ} (hα : α ∈ Icc (1 : ℝ) β) :
    muMeasure α ≪ volume.restrict (Icc (-1 : ℝ) 1) ∧
      volume.restrict (Icc (-1 : ℝ) 1) ≪ muMeasure α := by
  refine ⟨by rw [muMeasure_def]; exact withDensity_absolutelyContinuous _ _,
    Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_⟩
  by_cases h1 : α = 1
  · subst h1
    rw [muMeasure_def, withDensity_apply _ hA, Measure.restrict_restrict hA,
      setLIntegral_congr_fun (hA.inter measurableSet_Icc) (g := fun _ => ENNReal.ofReal (1 / 2))
        (fun x hx => by rw [gDensity_def]; simp [hx.2]),
      setLIntegral_const, mul_eq_zero] at h0
    rcases h0 with hc | hv
    · norm_num [ENNReal.ofReal_eq_zero] at hc
    · rwa [Measure.restrict_apply hA]
  · have hα' : α ∈ Ioc (1 : ℝ) β := ⟨lt_of_le_of_ne hα.1 (Ne.symm h1), hα.2⟩
    have : IsProbabilityMeasure (nuMeasure α) := isProbabilityMeasure_nuMeasure hα
    rw [Measure.restrict_apply hA]
    have h0' : muMeasure α (A ∩ Icc (-1 : ℝ) 1) = 0 := measure_mono_null inter_subset_left h0
    rw [muMeasure_apply_eq_preimage_mul hα' (hA.inter measurableSet_Icc) inter_subset_right,
      ENNReal.div_eq_zero_iff] at h0'
    have hvol0 := (nuMeasure_equiv_volume hα).2 (h0'.resolve_right (measure_ne_top _ _))
    have hsub : (fun x => β * x) ⁻¹' (A ∩ Icc (-1 : ℝ) 1) ⊆ Icc (-1 : ℝ) 1 := fun x hx =>
      ⟨by nlinarith [hx.2.1, β_pos, one_lt_β], by nlinarith [hx.2.2, β_pos, one_lt_β]⟩
    rw [Measure.restrict_apply ((hA.inter measurableSet_Icc).preimage (measurable_const_mul β)),
      inter_eq_left.mpr hsub, Real.volume_preimage_mul_left β_ne_zero, mul_eq_zero] at hvol0
    exact hvol0.resolve_left (by positivity [β_pos])

private lemma measure_inter_Icc_of_compl_null {μ : Measure ℝ} (h0 : μ (Icc (-1 : ℝ) 1)ᶜ = 0)
    (A : Set ℝ) : μ (A ∩ Icc (-1 : ℝ) 1) = μ A :=
  measure_congr (ae_eq_set.mpr ⟨by rw [sdiff_eq_empty.mpr inter_subset_left, measure_empty],
    measure_mono_null (t := (Icc (-1 : ℝ) 1)ᶜ) (fun _ h hn => h.2 ⟨h.1, hn⟩) h0⟩)

private lemma nuMeasure_inter_Icc {α : ℝ} (A : Set ℝ) :
    nuMeasure α (A ∩ Icc (-1 : ℝ) 1) = nuMeasure α A :=
  measure_inter_Icc_of_compl_null (by
    rw [nuMeasure_def, withDensity_apply _ measurableSet_Icc.compl,
      Measure.restrict_restrict measurableSet_Icc.compl, compl_inter_self, Measure.restrict_empty,
      lintegral_zero_measure]) A

private lemma preimage_T_inter_Icc {α : ℝ} (hα : α ∈ Icc (1 : ℝ) β) (A : Set ℝ) :
    (T α) ⁻¹' A ∩ Icc (-1 : ℝ) 1 = ((S α) ⁻¹' A ∩ J_zero) ∪ ((S α) ⁻¹' ((S α) ⁻¹' A) ∩ J_pm) := by
  rw [← J_zero_union_J_pm, inter_union_distrib_left]
  refine congrArg₂ (· ∪ ·) (Set.ext fun x => ?_) (Set.ext fun x => ?_)
  · simp only [mem_inter_iff, mem_preimage]
    exact ⟨fun ⟨h, hx⟩ => ⟨by rwa [← T_eq_S_of_mem_J_zero hx], hx⟩,
      fun ⟨h, hx⟩ => ⟨by rwa [T_eq_S_of_mem_J_zero hx], hx⟩⟩
  · simp only [mem_inter_iff, mem_preimage]
    exact ⟨fun ⟨h, hx⟩ => ⟨by rwa [← T_eq_S_sq_of_mem_J_pm hα hx], hx⟩,
      fun ⟨h, hx⟩ => ⟨by rwa [T_eq_S_sq_of_mem_J_pm hα hx], hx⟩⟩

/-- For every `α ∈ [1, β]`, `T_α` preserves the probability measure `μ_α`. -/
theorem measurePreserving_T_muMeasure {α : ℝ} (hα : α ∈ Icc (1 : ℝ) β) :
    MeasurePreserving (T α) (muMeasure α) (muMeasure α) := by
  by_cases h1 : α = 1
  · subst h1; exact measurePreserving_T_muMeasure_one
  · have hα' : α ∈ Ioc (1 : ℝ) β := ⟨lt_of_le_of_ne hα.1 (Ne.symm h1), hα.2⟩
    have hmpS := measurePreserving_S_nuMeasure hα
    refine ⟨measurable_T α, Measure.ext fun A hA => ?_⟩
    rw [Measure.map_apply (measurable_T α) hA,
      muMeasure_apply_eq hα' (hA.preimage (measurable_T α)), muMeasure_apply_eq hα' hA]
    congr 1
    set A₀ := (S α) ⁻¹' A ∩ J_zero
    have hmA₀ : MeasurableSet A₀ := (hA.preimage (measurable_S α)).inter measurableSet_J_zero
    have hpm_eq : (S α) ⁻¹' A₀ ∩ J_pm = (S α) ⁻¹' ((S α) ⁻¹' A) ∩ J_pm := by
      ext x; simp only [A₀, mem_inter_iff, mem_preimage]
      exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩,
        fun ⟨h1, h2⟩ => ⟨⟨h1, S_mem_J_zero_of_mem_J_pm hα h2⟩, h2⟩⟩
    have hpre_T : ((S α) ⁻¹' ((T α) ⁻¹' A) ∩ J_zero) =
        (S α) ⁻¹' ((T α) ⁻¹' A ∩ Icc (-1 : ℝ) 1) ∩ J_zero := by
      ext x; simp only [mem_inter_iff, mem_preimage]
      exact ⟨fun ⟨h, hx⟩ => ⟨⟨h, S_mem_Icc hα (J_zero_subset_Icc hx)⟩, hx⟩,
        fun ⟨⟨h, _⟩, hx⟩ => ⟨h, hx⟩⟩
    have hm_pm : MeasurableSet ((S α) ⁻¹' A₀ ∩ J_pm) :=
      (hmA₀.preimage (measurable_S α)).inter measurableSet_J_pm
    have hdisj_TA : Disjoint A₀ ((S α) ⁻¹' A₀ ∩ J_pm) :=
      Disjoint.mono inter_subset_right inter_subset_right disjoint_J_zero_J_pm
    have heq_0 : (S α) ⁻¹' ((S α) ⁻¹' A₀ ∩ J_pm) ∩ J_zero =
        (S α) ⁻¹' ((S α) ⁻¹' A₀ ∩ J_pm) ∩ Icc (-1 : ℝ) 1 := by
      refine Subset.antisymm (inter_subset_inter_right _ J_zero_subset_Icc)
        (subset_inter inter_subset_left fun x ⟨hxB, hxI⟩ => ?_)
      rw [← J_zero_union_J_pm] at hxI
      exact hxI.resolve_right fun hxpm =>
        disjoint_left.mp disjoint_J_zero_J_pm (S_mem_J_zero_of_mem_J_pm hα hxpm) hxB.2
    calc nuMeasure α ((S α) ⁻¹' ((T α) ⁻¹' A) ∩ J_zero)
        = nuMeasure α (((S α) ⁻¹' A₀ ∩ J_zero) ∪ ((S α) ⁻¹' ((S α) ⁻¹' A₀ ∩ J_pm) ∩ J_zero)) := by
          rw [hpre_T, preimage_T_inter_Icc hα, ← hpm_eq, preimage_union, union_inter_distrib_right]
      _ = nuMeasure α ((S α) ⁻¹' A₀ ∩ J_zero) + nuMeasure α ((S α) ⁻¹' A₀ ∩ J_pm) := by
          rw [measure_union
              (Disjoint.mono inter_subset_left inter_subset_left (hdisj_TA.preimage (S α)))
              ((hm_pm.preimage (measurable_S α)).inter measurableSet_J_zero),
            heq_0, nuMeasure_inter_Icc, hmpS.measure_preimage hm_pm.nullMeasurableSet]
      _ = nuMeasure α A₀ := by
          rw [← measure_union (Disjoint.mono inter_subset_right inter_subset_right
              disjoint_J_zero_J_pm) hm_pm, ← inter_union_distrib_left, J_zero_union_J_pm,
            nuMeasure_inter_Icc, hmpS.measure_preimage hmA₀.nullMeasurableSet]

/-- Equation (13) uniqueness proof: for every `α ∈ (1, β]`, `μ_α` is the unique `T_α`-invariant
probability measure absolutely continuous with respect to Lebesgue measure on `[-1, 1]`. -/
theorem unique_acipm_T {α : ℝ} (hα : α ∈ Ioc (1 : ℝ) β) {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (hmp : MeasurePreserving (T α) ρ ρ) (hac : ρ ≪ volume.restrict (Icc (-1 : ℝ) 1)) :
    ρ = muMeasure α := by
  have hαIcc : α ∈ Icc (1 : ℝ) β := ⟨hα.1.le, hα.2⟩
  have : IsProbabilityMeasure (nuMeasure α) := isProbabilityMeasure_nuMeasure hαIcc
  have hρ_Icc := measure_inter_Icc_of_compl_null
    (hac (by rw [Measure.restrict_apply' measurableSet_Icc, compl_inter_self, measure_empty]))
  let ρTilde : Measure ℝ := ρ + (ρ.restrict J_pm).map (S α)
  have hρT_apply {E : Set ℝ} (hE : MeasurableSet E) : ρTilde E = ρ E + ρ ((S α) ⁻¹' E ∩ J_pm) := by
    dsimp only [ρTilde]
    rw [add_apply, Measure.map_apply (measurable_S α) hE,
      Measure.restrict_apply (hE.preimage (measurable_S α))]
  have hmp_S : MeasurePreserving (S α) ρTilde ρTilde := by
    refine ⟨measurable_S α, Measure.ext fun A hA => ?_⟩
    have hmSA : MeasurableSet ((S α) ⁻¹' A) := hA.preimage (measurable_S α)
    rw [Measure.map_apply (measurable_S α) hA, hρT_apply hmSA, hρT_apply hA]
    have hS_split : ρ ((S α) ⁻¹' A) = ρ ((S α) ⁻¹' A ∩ J_zero) + ρ ((S α) ⁻¹' A ∩ J_pm) := by
      rw [← hρ_Icc ((S α) ⁻¹' A), ← J_zero_union_J_pm, inter_union_distrib_left,
        measure_union (Disjoint.mono inter_subset_right inter_subset_right disjoint_J_zero_J_pm)
          (hmSA.inter measurableSet_J_pm)]
    have hT_split : ρ A = ρ ((S α) ⁻¹' A ∩ J_zero) + ρ ((S α) ⁻¹' ((S α) ⁻¹' A) ∩ J_pm) := by
      rw [← hmp.measure_preimage hA.nullMeasurableSet, ← hρ_Icc ((T α) ⁻¹' A),
        preimage_T_inter_Icc hαIcc, measure_union
          (Disjoint.mono inter_subset_right inter_subset_right disjoint_J_zero_J_pm)
          ((hmSA.preimage (measurable_S α)).inter measurableSet_J_pm)]
    rw [hS_split, hT_split]; ring
  have hac_T : ρTilde ≪ volume.restrict (Icc (-1 : ℝ) 1) := by
    refine Measure.AbsolutelyContinuous.mk fun E hE hv0 => ?_
    rw [hρT_apply hE, add_eq_zero]
    refine ⟨hac hv0, hac ?_⟩
    rw [Measure.restrict_apply hE] at hv0
    rw [Measure.restrict_apply ((hE.preimage (measurable_S α)).inter measurableSet_J_pm)]
    obtain ⟨_, hJn, hJp⟩ := S_preimage_J_branches α E
    have hsub_pm : J_pm ⊆ Icc (-1 : ℝ) 1 := by rw [← J_zero_union_J_pm]; exact subset_union_right
    have haff_null (c : ℝ) {I : Set ℝ} (hsub : E ∩ I ⊆ E ∩ Icc (-1 : ℝ) 1) :
        volume ((fun y : ℝ => β * y + c) ⁻¹' (E ∩ I)) = 0 := by
      rw [show (fun y : ℝ => β * y + c) ⁻¹' (E ∩ I) =
          (fun y => β * y) ⁻¹' ((fun z => z + c) ⁻¹' (E ∩ I)) from rfl,
        Real.volume_preimage_mul_left β_ne_zero, measure_preimage_add_right,
        measure_mono_null hsub hv0, mul_zero]
    rw [inter_eq_left.mpr (inter_subset_right.trans hsub_pm), J_pm_def, inter_union_distrib_left]
    exact measure_union_null
      (hJn ▸ haff_null α fun _ ⟨hxE, hy⟩ =>
        ⟨hxE, by linarith [hy.1, hαIcc.1, β_lt_two], by linarith [hy.2, hαIcc.2, β_lt_two]⟩)
      (hJp ▸ haff_null (-α) fun _ ⟨hxE, hy⟩ =>
        ⟨hxE, by linarith [hy.1, hαIcc.2, β_lt_two], by linarith [hy.2, hαIcc.1, β_lt_two]⟩)
  set c : ℝ≥0∞ := ρTilde univ
  have hc_pos : c ≠ 0 := by
    rw [show c = ρ univ + ρ ((S α) ⁻¹' univ ∩ J_pm) from hρT_apply .univ]; simp [measure_univ]
  have hc_top : c ≠ ⊤ := by
    rw [show c = ρ univ + ρ ((S α) ⁻¹' univ ∩ J_pm) from hρT_apply .univ]
    exact ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩
  let σ : Measure ℝ := c⁻¹ • ρTilde
  have hσ_prob : IsProbabilityMeasure σ :=
    ⟨by simp only [σ, smul_apply, smul_eq_mul]; exact ENNReal.inv_mul_cancel hc_pos hc_top⟩
  have hσ_eq : σ = nuMeasure α := unique_acipm_S hα
    ⟨measurable_S α, Measure.ext fun E hE => by
      simp only [σ, Measure.map_apply (measurable_S α) hE, smul_apply, smul_eq_mul,
        hmp_S.measure_preimage hE.nullMeasurableSet]⟩
    (Measure.AbsolutelyContinuous.mk fun E _ hv0 => by
      simp only [σ, smul_apply, smul_eq_mul, hac_T hv0, mul_zero])
  have hρT_eq (E : Set ℝ) : ρTilde E = c * nuMeasure α E := by
    have := congrArg (c * ·) (congrFun (congrArg (⇑) hσ_eq) E)
    simpa only [σ, smul_apply, smul_eq_mul, ← mul_assoc, ENNReal.mul_inv_cancel hc_pos hc_top,
      one_mul] using this
  have hρT_on_pm {E : Set ℝ} (hE : MeasurableSet E) (hEsub : E ⊆ J_pm) : ρTilde E = ρ E := by
    rw [hρT_apply hE]
    have hemp : (S α) ⁻¹' E ∩ J_pm = ∅ := Set.eq_empty_of_forall_notMem fun x ⟨hxE, hxpm⟩ =>
      disjoint_left.mp disjoint_J_zero_J_pm (S_mem_J_zero_of_mem_J_pm hαIcc hxpm) (hEsub hxE)
    rw [hemp, measure_empty, add_zero]
  have hρ_formula {A : Set ℝ} (hA : MeasurableSet A) :
      ρ A = c * nuMeasure α ((S α) ⁻¹' A ∩ J_zero) := by
    have hm_pm : MeasurableSet ((S α) ⁻¹' A ∩ J_pm) :=
      (hA.preimage (measurable_S α)).inter measurableSet_J_pm
    have h1 : ρTilde A = ρ A + ρTilde ((S α) ⁻¹' A ∩ J_pm) := by
      rw [hρT_apply hA, hρT_on_pm hm_pm inter_subset_right]
    have h2 : ρTilde A = ρTilde ((S α) ⁻¹' A ∩ J_zero) + ρTilde ((S α) ⁻¹' A ∩ J_pm) := by
      rw [← hmp_S.measure_preimage hA.nullMeasurableSet, hρT_eq ((S α) ⁻¹' A),
        ← nuMeasure_inter_Icc ((S α) ⁻¹' A), ← J_zero_union_J_pm, inter_union_distrib_left,
        measure_union (Disjoint.mono inter_subset_right inter_subset_right disjoint_J_zero_J_pm)
          hm_pm, mul_add, ← hρT_eq, ← hρT_eq]
    have hfin : ρTilde ((S α) ⁻¹' A ∩ J_pm) ≠ ⊤ := by
      rw [hρT_eq]; exact ENNReal.mul_ne_top hc_top (measure_ne_top _ _)
    rw [(ENNReal.add_left_inj hfin).mp (h1.symm.trans h2), hρT_eq]
  have hc_J0 : c * nuMeasure α J_zero = 1 := by
    simpa [preimage_univ, univ_inter, measure_univ] using (hρ_formula .univ).symm
  have hJ0_pos : 0 < (nuMeasure α).real J_zero := nuMeasure_J_zero_pos hαIcc
  have hJ0_ne0 : nuMeasure α J_zero ≠ 0 := fun h0 => by simp [Measure.real_def, h0] at hJ0_pos
  have hc_val : c = (nuMeasure α J_zero)⁻¹ := by
    rw [← mul_one c, ← ENNReal.mul_inv_cancel hJ0_ne0 (measure_ne_top _ _), ← mul_assoc, hc_J0,
      one_mul]
  ext A hA
  rw [hρ_formula hA, hc_val, muMeasure_apply_eq hα hA, div_eq_mul_inv, mul_comm]

/-- For every `α ∈ (1, β]`, `T_α` is ergodic with respect to `μ_α`. -/
theorem ergodic_T_muMeasure {α : ℝ} (hα : α ∈ Ioc (1 : ℝ) β) : Ergodic (T α) (muMeasure α) := by
  have hαIcc : α ∈ Icc (1 : ℝ) β := ⟨hα.1.le, hα.2⟩
  have hmpT := measurePreserving_T_muMeasure hαIcc
  have : IsProbabilityMeasure (muMeasure α) := isProbabilityMeasure_muMeasure hαIcc
  refine Ergodic.of_preimage_eq hmpT fun A hA hpre => ?_
  rw [eventuallyEmptyOrUniv_iff', ae_eq_empty, ae_eq_univ]
  by_cases h0 : muMeasure α A = 0
  · exact Or.inl h0
  · right
    by_cases hfull : muMeasure α A = 1
    · rw [measure_compl hA (measure_ne_top _ _), measure_univ, hfull, tsub_self]
    · exfalso
      have htop : muMeasure α A ≠ ⊤ := measure_ne_top _ _
      let ρ : Measure ℝ := (muMeasure α A)⁻¹ • (muMeasure α).restrict A
      have hρ_prob : IsProbabilityMeasure ρ := ⟨by simp [ρ, ENNReal.inv_mul_cancel h0 htop]⟩
      have hA_one : ρ A = 1 := by
        simp [ρ, Measure.restrict_apply hA, ENNReal.inv_mul_cancel h0 htop]
      have hρ_eq : ρ = muMeasure α := unique_acipm_T hα
        ⟨measurable_T α, Measure.ext fun E hE => by
          simp only [ρ, Measure.map_apply (measurable_T α) hE, smul_apply, smul_eq_mul,
            Measure.restrict_apply (hE.preimage (measurable_T α)), Measure.restrict_apply hE]
          rw [show (T α) ⁻¹' E ∩ A = (T α) ⁻¹' (E ∩ A) by rw [preimage_inter, hpre],
            hmpT.measure_preimage (hE.inter hA).nullMeasurableSet]⟩
        (Measure.AbsolutelyContinuous.mk fun E hE hv0 => by
          simp [ρ, Measure.restrict_apply hE,
            measure_mono_null inter_subset_left ((muMeasure_equiv_volume hαIcc).1 hv0)])
      exact hfull (hρ_eq ▸ hA_one)

/-- Theorem 3.1: for every `α ∈ (1, β]`, `μ_α` is the unique (hence ergodic) `T_α`-invariant
probability measure absolutely continuous with respect to Lebesgue measure on `[-1, 1]`, and `μ_α`
is equivalent to Lebesgue measure on `[-1, 1]`. -/
theorem mu_alpha_thm {α : ℝ} (hα : α ∈ Ioc (1 : ℝ) β) :
    IsProbabilityMeasure (muMeasure α) ∧
    MeasurePreserving (T α) (muMeasure α) (muMeasure α) ∧
    Ergodic (T α) (muMeasure α) ∧
    (muMeasure α ≪ volume.restrict (Icc (-1 : ℝ) 1) ∧
      volume.restrict (Icc (-1 : ℝ) 1) ≪ muMeasure α) ∧
    ∀ ρ : Measure ℝ, IsProbabilityMeasure ρ →
      MeasurePreserving (T α) ρ ρ → ρ ≪ volume.restrict (Icc (-1 : ℝ) 1) → ρ = muMeasure α :=
  have hαIcc : α ∈ Icc (1 : ℝ) β := ⟨hα.1.le, hα.2⟩
  ⟨isProbabilityMeasure_muMeasure hαIcc, measurePreserving_T_muMeasure hαIcc,
    ergodic_T_muMeasure hα, muMeasure_equiv_volume hαIcc, fun _ _ hmp hac =>
      unique_acipm_T hα hmp hac⟩

end Papers.arxiv_2301_08623
