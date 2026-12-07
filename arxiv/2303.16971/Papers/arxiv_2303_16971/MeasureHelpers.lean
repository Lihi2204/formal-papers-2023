module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dirk Tasche, "Sparse joint shift in
   multinomial classification", arXiv:2303.16971 (v3), https://arxiv.org/abs/2303.16971, DOI:
   https://doi.org/10.3934/fods.2024012. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_16971.Defs
public import Mathlib.MeasureTheory.Function.ConditionalLExpectation
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import TauCeti.MeasureTheory.Function.ConditionalLExpectation
import TauCeti.MeasureTheory.Function.ConditionalExpectation.WithDensity

/-!
# Measure-Theoretic and Conditional-Expectation Helpers

Provides trimmed-measure absolute continuity transfer, conditional-expectation characterization
lemmas, and the generalized Bayes formula used across the formalization
of `arXiv:2303.16971v3`.

## Main declarations

* `Papers.arxiv_2303_16971.ae_ac_transfer_of_measurable`: transport a.e. equality of
  `m`-measurable functions across `Q.trim hm ≪ P.trim hm`.
* `Papers.arxiv_2303_16971.ac_of_rnDeriv_pos_ae`: absolute continuity from Radon–Nikodym
  support domination.
* `Papers.arxiv_2303_16971.ae_eq_condExp_iff_common_version`: characterization of common
  conditional expectation versions under absolute continuity.
* `Papers.arxiv_2303_16971.cond_condLExp_ae_eq_div` and
  `Papers.arxiv_2303_16971.cond_condExp_ae_eq_div`: class-conditional Bayes quotient rules.
* `Papers.arxiv_2303_16971.generalized_bayes_condLExp` and
  `Papers.arxiv_2303_16971.generalized_bayes_condExp`: generalized Bayes formula for `σ(F ∪ A)`.

## Source correspondence

* `SparseJointShift.tex` (`arXiv:2303.16971v3`):
  Eq. `\label{eq:genBayes}` and Section 3 absolute-continuity and conditional-expectation bridges.

## Formalization Notes

None for the results in this module.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Function

namespace Papers.arxiv_2303_16971

section TrimAndTransfer

variable {Ω : Type*}

/-- Trimming a probability measure to a sub-`σ`-algebra yields a probability measure. -/
lemma isProbabilityMeasure_trim {m m₀ : MeasurableSpace Ω}
    (hm : m ≤ m₀) (μ : Measure[m₀] Ω) [IsProbabilityMeasure μ] :
    @IsProbabilityMeasure Ω m (μ.trim hm) :=
  ⟨by rw [trim_measurableSet_eq hm (@MeasurableSet.univ Ω m), measure_univ]⟩

/-- Absolute continuity of trimmed measures transfers downward to smaller sub-`σ`-algebras. -/
lemma ac_trim_of_le {m₁ m₂ m₀ : MeasurableSpace Ω}
    (hm₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ m₀) {P Q : Measure[m₀] Ω}
    (hac : Q.trim hm₂ ≪ P.trim hm₂) :
    Q.trim (hm₁₂.trans hm₂) ≪ P.trim (hm₁₂.trans hm₂) := by
  intro s hPs
  obtain ⟨t, hst, htm, ht0⟩ :=
    @exists_measurable_superset_of_null Ω m₁ (P.trim (hm₁₂.trans hm₂)) s hPs
  have ht2 : MeasurableSet[m₂] t := hm₁₂ t htm
  rw [trim_measurableSet_eq (hm₁₂.trans hm₂) htm, ← trim_measurableSet_eq hm₂ ht2] at ht0
  have hQt0 := hac ht0
  rw [trim_measurableSet_eq hm₂ ht2, ← trim_measurableSet_eq (hm₁₂.trans hm₂) htm] at hQt0
  exact measure_mono_null hst hQt0

/-- Transport a.e. equality of `m`-measurable functions across `Q.trim hm ≪ P.trim hm`. -/
lemma ae_ac_transfer_of_measurable {m m₀ : MeasurableSpace Ω} {β : Type*}
    [MeasurableSpace β] [MeasurableEq β] (hm : m ≤ m₀) {P Q : Measure[m₀] Ω}
    (hac : Q.trim hm ≪ P.trim hm) {f g : Ω → β}
    (hf : Measurable[m] f) (hg : Measurable[m] g) (h : f =ᵐ[P] g) : f =ᵐ[Q] g :=
  ae_eq_of_ae_eq_trim (hac (ae_eq_trim_of_measurable hm hf hg h))

/-- Transport an a.e. property defined by an `m`-measurable predicate across
`Q.trim hm ≪ P.trim hm`. -/
lemma ae_prop_ac_transfer {m m₀ : MeasurableSpace Ω} (hm : m ≤ m₀) {P Q : Measure[m₀] Ω}
    (hac : Q.trim hm ≪ P.trim hm) {p : Ω → Prop}
    (hp : MeasurableSet[m] {ω | p ω}) (h : ∀ᵐ ω ∂P, p ω) : ∀ᵐ ω ∂Q, p ω := by
  have hp' : ∀ᵐ ω ∂P.trim hm, p ω := by
    change P.trim hm {ω | p ω}ᶜ = 0
    rw [trim_measurableSet_eq hm hp.compl]
    exact h
  have hq' := hac hp'
  change Q {ω | p ω}ᶜ = 0
  rw [← trim_measurableSet_eq hm hp.compl]
  exact hq'

/-- Two `m₀`-measures that are both absolutely continuous with respect to a `σ`-finite measure `μ`
satisfy `Q ≪ P` whenever `μ {ω | P.rnDeriv μ ω = 0 ∧ 0 < Q.rnDeriv μ ω} = 0`. -/
lemma ac_of_rnDeriv_pos_ae {m₀ : MeasurableSpace Ω} {P Q μ : Measure[m₀] Ω}
    [IsFiniteMeasure P] [IsFiniteMeasure Q] [SigmaFinite μ]
    (hP : P ≪ μ) (hQ : Q ≪ μ)
    (hzero : μ {ω | P.rnDeriv μ ω = 0 ∧ 0 < Q.rnDeriv μ ω} = 0) : Q ≪ P := by
  intro s hPs
  obtain ⟨t, hst, htm, ht0⟩ := exists_measurable_superset_of_null hPs
  have hs_null : ∫⁻ ω in t, P.rnDeriv μ ω ∂μ = 0 := by
    rw [Measure.setLIntegral_rnDeriv hP, ht0]
  have hP0 : ∀ᵐ ω ∂(μ.restrict t), P.rnDeriv μ ω = 0 :=
    (lintegral_eq_zero_iff (Measure.measurable_rnDeriv P μ)).1 hs_null
  have hzero' : ∀ᵐ ω ∂μ, ¬(P.rnDeriv μ ω = 0 ∧ 0 < Q.rnDeriv μ ω) := by
    rw [ae_iff]
    simpa [pos_iff_ne_zero, not_not] using hzero
  have hQ0 : ∀ᵐ ω ∂(μ.restrict t), Q.rnDeriv μ ω = 0 := by
    filter_upwards [hP0, ae_restrict_of_ae hzero'] with ω hPω hnot
    by_contra hQω
    exact hnot ⟨hPω, pos_iff_ne_zero.2 hQω⟩
  have hQt : ∫⁻ ω in t, Q.rnDeriv μ ω ∂μ = 0 :=
    (lintegral_eq_zero_iff (Measure.measurable_rnDeriv Q μ)).2 hQ0
  rw [Measure.setLIntegral_rnDeriv hQ] at hQt
  exact measure_mono_null hst hQt

/-- Trimming a finite measure to an intermediate `σ`-algebra `m₁` preserves conditional
expectations given `m ≤ m₁` for `m₁`-measurable integrable functions. -/
lemma condExp_trim_ae_eq {m m₁ m₀ : MeasurableSpace Ω}
    (hm : m ≤ m₁) (hm₁ : m₁ ≤ m₀) (μ : Measure[m₀] Ω) [IsFiniteMeasure μ]
    {f : Ω → ℝ} (hf : Measurable[m₁] f) (hint : Integrable f μ) :
    MeasureTheory.condExp (m₀ := m₁) m (μ.trim hm₁) f =ᵐ[μ] μ[f | m] := by
  have : @IsFiniteMeasure Ω m₁ (μ.trim hm₁) := isFiniteMeasure_trim hm₁
  have hf_trim : Integrable f (μ.trim hm₁) :=
    hint.trim hm₁ hf.stronglyMeasurable
  have hg_sm_m : StronglyMeasurable[m] (μ[f | m]) := stronglyMeasurable_condExp
  have hg_sm : StronglyMeasurable[m₁] (μ[f | m]) := hg_sm_m.mono hm
  have hg_int : Integrable (μ[f | m]) (μ.trim hm₁) :=
    integrable_condExp.trim hm₁ hg_sm
  have htrim : MeasureTheory.condExp (m₀ := m₁) m (μ.trim hm₁) f =ᵐ[μ.trim hm₁] μ[f | m] := by
    refine (ae_eq_condExp_of_forall_setIntegral_eq (m := m) (m₀ := m₁) (μ := μ.trim hm₁) hm
      hf_trim (fun _ _ _ ↦ hg_int.integrableOn) ?_ hg_sm_m.aestronglyMeasurable).symm
    intro s hs _
    rw [← setIntegral_trim (μ := μ) hm₁ hg_sm (hm s hs),
      ← setIntegral_trim (μ := μ) hm₁ hf.stronglyMeasurable (hm s hs)]
    exact setIntegral_condExp (hm.trans hm₁) hint hs
  exact ae_eq_of_ae_eq_trim htrim

/-- Under `Q.trim hm ≪ P.trim hm`, equality `Q[f | m] =ᵐ[Q] P[f | m]` is equivalent to existence
of an `m`-measurable function `Z` integrable under both `P` and `Q` satisfying the defining
set-integral identities for both measures. -/
lemma ae_eq_condExp_iff_common_version {m m₀ : MeasurableSpace Ω}
    (hm : m ≤ m₀) {P Q : Measure[m₀] Ω} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hac : Q.trim hm ≪ P.trim hm) {f : Ω → ℝ}
    (hfP : Integrable f P) (hfQ : Integrable f Q) :
    Q[f | m] =ᵐ[Q] P[f | m] ↔
      ∃ Z : Ω → ℝ, @Measurable Ω ℝ m _ Z ∧ Integrable Z P ∧ Integrable Z Q ∧
        ∀ t : Set Ω, MeasurableSet[m] t →
          ∫ ω in t, f ω ∂P = ∫ ω in t, Z ω ∂P ∧
          ∫ ω in t, f ω ∂Q = ∫ ω in t, Z ω ∂Q := by
  constructor
  · intro hQP
    refine ⟨P[f | m], stronglyMeasurable_condExp.measurable, integrable_condExp, ?_, ?_⟩
    · have h1 : Integrable (Q[f | m]) Q := integrable_condExp
      exact h1.congr hQP
    · intro t ht
      refine ⟨(setIntegral_condExp hm hfP ht).symm, ?_⟩
      rw [setIntegral_congr_ae (hm t ht) (hQP.mono fun ω h _ ↦ h.symm)]
      exact (setIntegral_condExp hm hfQ ht).symm
  · rintro ⟨Z, hZm, hZP, hZQ, hZeq⟩
    have hP_eq : P[f | m] =ᵐ[P] Z := by
      refine (ae_eq_condExp_of_forall_setIntegral_eq hm hfP ?_ ?_
        hZm.stronglyMeasurable.aestronglyMeasurable).symm
      · intro t _ _
        exact hZP.integrableOn
      · intro t ht _
        exact (hZeq t ht).1.symm
    have hQ_eq : Q[f | m] =ᵐ[Q] Z := by
      refine (ae_eq_condExp_of_forall_setIntegral_eq hm hfQ ?_ ?_
        hZm.stronglyMeasurable.aestronglyMeasurable).symm
      · intro t _ _
        exact hZQ.integrableOn
      · intro t ht _
        exact (hZeq t ht).2.symm
    have hP_Q : P[f | m] =ᵐ[Q] Z :=
      ae_ac_transfer_of_measurable hm hac stronglyMeasurable_condExp.measurable hZm hP_eq
    exact hQ_eq.trans hP_Q.symm

/-- Indicator specialization of `ae_eq_condExp_iff_common_version`: under `Q.trim hm ≪ P.trim hm`,
`Q[1_s | m] =ᵐ[Q] P[1_s | m]` iff `P[s | m]` and `Q[s | m]` admit a common `m`-measurable
version `Z`. -/
lemma ae_eq_condExp_indicator_iff_common_version {m m₀ : MeasurableSpace Ω}
    (hm : m ≤ m₀) {P Q : Measure[m₀] Ω} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hac : Q.trim hm ≪ P.trim hm) {s : Set Ω} (hs : MeasurableSet[m₀] s) :
    Q[s.indicator (fun _ ↦ (1 : ℝ)) | m] =ᵐ[Q] P[s.indicator (fun _ ↦ (1 : ℝ)) | m] ↔
      ∃ Z : Ω → ℝ, @Measurable Ω ℝ m _ Z ∧ Integrable Z P ∧ Integrable Z Q ∧
        ∀ t : Set Ω, MeasurableSet[m] t →
          P.real (t ∩ s) = ∫ ω in t, Z ω ∂P ∧
          Q.real (t ∩ s) = ∫ ω in t, Z ω ∂Q := by
  have hfP : Integrable (s.indicator (fun _ ↦ (1 : ℝ))) P := (integrable_const (1 : ℝ)).indicator hs
  have hfQ : Integrable (s.indicator (fun _ ↦ (1 : ℝ))) Q := (integrable_const (1 : ℝ)).indicator hs
  rw [ae_eq_condExp_iff_common_version hm hac hfP hfQ]
  refine exists_congr fun Z ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ forall_congr' fun t ↦ imp_congr_right fun ht ↦ ?_
  rw [setIntegral_indicator hs, setIntegral_indicator hs, setIntegral_const, setIntegral_const,
    smul_eq_mul, mul_one, smul_eq_mul, mul_one]

end TrimAndTransfer

section CondAndBayes

variable {Ω : Type*}

/-- Conditioning a measure `μ` on a measurable set `s` equals
`μ.withDensity (s.indicator (fun _ ↦ (μ s)⁻¹))`. -/
lemma cond_eq_withDensity_inv {m₀ : MeasurableSpace Ω} (μ : Measure[m₀] Ω)
    {s : Set Ω} (hs : MeasurableSet[m₀] s) :
    μ[|s] = μ.withDensity (s.indicator (fun _ ↦ (μ s)⁻¹)) := by
  refine Measure.ext fun t ht ↦ ?_
  rw [cond_apply hs μ t, withDensity_indicator hs, withDensity_apply _ ht,
    setLIntegral_const, Measure.restrict_apply ht, Set.inter_comm t s, mul_comm]

/-- Conditional Lebesgue expectation under `μ[|s]` expressed as a ratio of `μ`-conditional
Lebesgue expectations (`μ⁻[1_s * X | m] / μ⁻[1_s | m]`). -/
lemma cond_condLExp_ae_eq_div {m m₀ : MeasurableSpace Ω} (hm : m ≤ m₀)
    (μ : Measure[m₀] Ω) [IsFiniteMeasure μ] {s : Set Ω} (hs : MeasurableSet[m₀] s)
    (hs0 : μ s ≠ 0) {X : Ω → ℝ≥0∞} (hX : Measurable[m₀] X) :
    (μ[|s])⁻[X | m] =ᵐ[μ[|s]]
      fun ω ↦ μ⁻[s.indicator X | m] ω / μ⁻[s.indicator (fun _ ↦ (1 : ℝ≥0∞)) | m] ω := by
  let w : Ω → ℝ≥0∞ := s.indicator (fun _ ↦ (μ s)⁻¹)
  have hw_meas : Measurable[m₀] w := measurable_const.indicator hs
  have hcond_eq : μ[|s] = μ.withDensity w := cond_eq_withDensity_inv μ hs
  have : @SigmaFinite Ω m (μ.trim hm) :=
    @IsFiniteMeasure.toSigmaFinite Ω m _ (isFiniteMeasure_trim hm)
  have h_fin_w : @IsFiniteMeasure Ω m₀ (μ.withDensity w) := hcond_eq ▸ inferInstance
  have h_trim_w : @IsFiniteMeasure Ω m ((μ.withDensity w).trim hm) := isFiniteMeasure_trim hm
  have : @SigmaFinite Ω m ((μ.withDensity w).trim hm) :=
    @IsFiniteMeasure.toSigmaFinite Ω m _ h_trim_w
  have hwd := TauCeti.MeasureTheory.condLExp_withDensity (P := μ) (Z := w)
    hm hw_meas.aemeasurable hX.aemeasurable
  have hw_mul : w * X = (fun _ ↦ (μ s)⁻¹) * s.indicator X := by
    ext ω
    by_cases hω : ω ∈ s <;> simp [w, hω]
  have hw_one : w = (fun _ ↦ (μ s)⁻¹) * s.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
    ext ω
    by_cases hω : ω ∈ s <;> simp [w, hω]
  have hc0 : (μ s)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (measure_ne_top μ s)
  have hctop : (μ s)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 hs0
  have hnum : μ⁻[w * X | m] =ᵐ[μ] fun ω ↦ (μ s)⁻¹ * μ⁻[s.indicator X | m] ω := by
    rw [hw_mul]
    exact TauCeti.MeasureTheory.condLExp_mul_of_measurable_left hm measurable_const
      (hX.indicator hs).aemeasurable
  have hden : μ⁻[w | m] =ᵐ[μ]
      fun ω ↦ (μ s)⁻¹ * μ⁻[s.indicator (fun _ ↦ (1 : ℝ≥0∞)) | m] ω := by
    conv_lhs => rw [hw_one]
    exact TauCeti.MeasureTheory.condLExp_mul_of_measurable_left hm measurable_const
      (measurable_const.indicator hs).aemeasurable
  have hnum_cond : μ⁻[w * X | m] =ᵐ[μ[|s]] fun ω ↦ (μ s)⁻¹ * μ⁻[s.indicator X | m] ω :=
    cond_absolutelyContinuous hnum
  have hden_cond : μ⁻[w | m] =ᵐ[μ[|s]]
      fun ω ↦ (μ s)⁻¹ * μ⁻[s.indicator (fun _ ↦ (1 : ℝ≥0∞)) | m] ω :=
    cond_absolutelyContinuous hden
  rw [← hcond_eq] at hwd
  filter_upwards [hwd, hnum_cond, hden_cond] with ω hω h1 h2
  rw [hω, Pi.div_apply, h1, h2, ENNReal.mul_div_mul_left _ _ hc0 hctop]

/-- Conditional expectation under `μ[|s]` expressed as a ratio `μ[1_s * X | m] / μ[1_s | m]`
(`μ[|s]`-almost surely). -/
lemma cond_condExp_ae_eq_div {m m₀ : MeasurableSpace Ω} (hm : m ≤ m₀)
    (μ : Measure[m₀] Ω) [IsFiniteMeasure μ] {s : Set Ω} (hs : MeasurableSet[m₀] s)
    (hs0 : μ s ≠ 0) {X : Ω → ℝ} (hX : Integrable X μ) :
    (μ[|s])[X | m] =ᵐ[μ[|s]]
      fun ω ↦ μ[s.indicator X | m] ω / μ[s.indicator (fun _ ↦ (1 : ℝ)) | m] ω := by
  let w : Ω → ℝ≥0∞ := s.indicator (fun _ ↦ (μ s)⁻¹)
  have hw_meas : Measurable[m₀] w := measurable_const.indicator hs
  have hcond_eq : μ[|s] = μ.withDensity w := cond_eq_withDensity_inv μ hs
  have : @SigmaFinite Ω m (μ.trim hm) :=
    @IsFiniteMeasure.toSigmaFinite Ω m _ (isFiniteMeasure_trim hm)
  have : @IsFiniteMeasure Ω m₀ (μ.withDensity w) := hcond_eq ▸ inferInstance
  have hX_cond : Integrable X (μ.withDensity w) := by
    rw [← hcond_eq]
    change Integrable X ((μ s)⁻¹ • μ.restrict s)
    exact (hX.integrableOn).integrable.smul_measure (ENNReal.inv_ne_top.2 hs0)
  have hwd := MeasureTheory.condExp_withDensity_eq_div (f := X) hm hw_meas.aemeasurable hX_cond
  have hw_toReal_eq :
      (fun y ↦ (w y).toReal) = ((μ s).toReal)⁻¹ • s.indicator (fun _ ↦ (1 : ℝ)) := by
    ext y
    by_cases hy : y ∈ s
    · simp [w, hy, ENNReal.toReal_inv]
    · simp [w, hy]
  have hw_mul_eq : (fun y ↦ (w y).toReal * X y) = ((μ s).toReal)⁻¹ • s.indicator X := by
    ext y
    by_cases hy : y ∈ s
    · simp [w, hy, ENNReal.toReal_inv]
    · simp [w, hy]
  have hnum : μ[fun y ↦ (w y).toReal * X y | m] =ᵐ[μ]
      fun ω ↦ ((μ s).toReal)⁻¹ * μ[s.indicator X | m] ω := by
    rw [hw_mul_eq]
    exact condExp_smul ((μ s).toReal)⁻¹ (s.indicator X) m
  have hden : μ[fun y ↦ (w y).toReal | m] =ᵐ[μ]
      fun ω ↦ ((μ s).toReal)⁻¹ * μ[s.indicator (fun _ ↦ (1 : ℝ)) | m] ω := by
    rw [hw_toReal_eq]
    exact condExp_smul ((μ s).toReal)⁻¹ (s.indicator (fun _ ↦ (1 : ℝ))) m
  have hc_ne : ((μ s).toReal)⁻¹ ≠ 0 :=
    inv_ne_zero (ENNReal.toReal_pos hs0 (measure_ne_top μ s)).ne'
  have hnum_cond : μ[fun y ↦ (w y).toReal * X y | m] =ᵐ[μ[|s]]
      fun ω ↦ ((μ s).toReal)⁻¹ * μ[s.indicator X | m] ω :=
    cond_absolutelyContinuous hnum
  have hden_cond : μ[fun y ↦ (w y).toReal | m] =ᵐ[μ[|s]]
      fun ω ↦ ((μ s).toReal)⁻¹ * μ[s.indicator (fun _ ↦ (1 : ℝ)) | m] ω :=
    cond_absolutelyContinuous hden
  rw [← hcond_eq] at hwd
  filter_upwards [hwd, hnum_cond, hden_cond] with ω hω h1 h2
  rw [hω, h1, h2, mul_div_mul_left _ _ hc_ne]

/-- An `m`-measurable property holding `μ[|s]`-almost surely also holds `μ`-almost surely on
`{ω | 0 < μ[1_s | m] ω}`. -/
lemma ae_restrict_pos_condExp_of_ae_cond {m m₀ : MeasurableSpace Ω} (hm : m ≤ m₀)
    (μ : Measure[m₀] Ω) [IsFiniteMeasure μ] {s : Set Ω} (hs : MeasurableSet[m₀] s)
    {p : Ω → Prop} (hp : MeasurableSet[m] {ω | p ω}) (h : ∀ᵐ ω ∂μ[|s], p ω) :
    ∀ᵐ ω ∂(μ.restrict {ω | 0 < μ[s.indicator (fun _ ↦ (1 : ℝ)) | m] ω}), p ω := by
  let E : Set Ω := {ω | 0 < μ[s.indicator (fun _ ↦ (1 : ℝ)) | m] ω}
  have hE : MeasurableSet[m] E :=
    measurableSet_lt measurable_const stronglyMeasurable_condExp.measurable
  rw [ae_restrict_iff' (hm E hE)]
  have hN_meas : MeasurableSet[m] (E ∩ {ω | p ω}ᶜ) := hE.inter hp.compl
  have hN_cond : μ[|s] (E ∩ {ω | p ω}ᶜ) = 0 :=
    measure_mono_null Set.inter_subset_right h
  have hN_inter : μ (s ∩ (E ∩ {ω | p ω}ᶜ)) = 0 := by
    rw [← cond_mul_eq_inter hs _ μ, hN_cond, zero_mul]
  have h_int : ∫ ω in E ∩ {ω | p ω}ᶜ, μ[s.indicator (fun _ ↦ (1 : ℝ)) | m] ω ∂μ = 0 := by
    rw [setIntegral_condExp hm ((integrable_const (1 : ℝ)).indicator hs) hN_meas,
      setIntegral_indicator hs, setIntegral_const, smul_eq_mul, mul_one,
      Set.inter_comm (E ∩ {ω | p ω}ᶜ) s, measureReal_def, hN_inter, ENNReal.toReal_zero]
  have h_nonneg : 0 ≤ᵐ[μ] μ[s.indicator (fun _ ↦ (1 : ℝ)) | m] :=
    condExp_nonneg (Filter.Eventually.of_forall fun ω ↦
      Set.indicator_nonneg (fun _ _ ↦ (zero_le_one : (0 : ℝ) ≤ 1)) ω)
  have h_ae0 : ∀ᵐ ω ∂μ.restrict (E ∩ {ω | p ω}ᶜ),
      μ[s.indicator (fun _ ↦ (1 : ℝ)) | m] ω = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_restrict_of_ae h_nonneg)
      integrable_condExp.integrableOn).1 h_int
  have h_ae0' : ∀ᵐ ω ∂μ, ω ∈ E ∩ {ω | p ω}ᶜ →
      μ[s.indicator (fun _ ↦ (1 : ℝ)) | m] ω = 0 :=
    (ae_restrict_iff' (hm _ hN_meas)).1 h_ae0
  filter_upwards [h_ae0'] with ω hω hωE
  by_contra hnotp
  have hpos : 0 < μ[s.indicator (fun _ ↦ (1 : ℝ)) | m] ω := hωE
  have h0 : μ[s.indicator (fun _ ↦ (1 : ℝ)) | m] ω = 0 := hω ⟨hωE, hnotp⟩
  exact hpos.ne' h0

/-- Generalized Bayes formula for conditional Lebesgue expectations:
for a measurable partition `A : Fin ℓ → Set Ω`,
`μ⁻[X | F ⊔ labelSigma A] =ᵐ[μ] ∑ i, 1_{A i} * (μ[|A i])⁻[X | F]`. -/
theorem generalized_bayes_condLExp {m₀ : MeasurableSpace Ω}
    (μ : Measure[m₀] Ω) [IsFiniteMeasure μ] (F : MeasurableSpace Ω) (hF : F ≤ m₀)
    {ℓ : ℕ} {A : Fin ℓ → Set Ω} (hAm : ∀ i, MeasurableSet[m₀] (A i))
    (hdisj : Pairwise (Disjoint on A)) (huniv : (⋃ i, A i) = Set.univ)
    {X : Ω → ℝ≥0∞} :
    μ⁻[X | F ⊔ labelSigma A] =ᵐ[μ]
      fun ω ↦ ∑ i, (A i).indicator (fun ω' ↦ (μ[|A i])⁻[X | F] ω') ω := by
  let g : Ω → ℝ≥0∞ := fun ω ↦ ∑ i, (A i).indicator (fun ω' ↦ (μ[|A i])⁻[X | F] ω') ω
  have hm_le : F ⊔ labelSigma A ≤ m₀ := sup_le hF (labelSigma_le hAm)
  have hg_meas : Measurable[F ⊔ labelSigma A] g := by
    refine Finset.measurable_sum (Finset.univ : Finset (Fin ℓ)) fun i _ ↦ ?_
    refine ((measurable_condLExp F (μ[|A i]) X).mono le_sup_left le_rfl).indicator ?_
    exact (le_sup_right : labelSigma A ≤ F ⊔ labelSigma A) _ (measurableSet_labelSigma_of_mem i)
  have : @SigmaFinite Ω (F ⊔ labelSigma A) (μ.trim hm_le) :=
    @IsFiniteMeasure.toSigmaFinite Ω (F ⊔ labelSigma A) _ (isFiniteMeasure_trim hm_le)
  have : @SigmaFinite Ω F (μ.trim hF) :=
    @IsFiniteMeasure.toSigmaFinite Ω F _ (isFiniteMeasure_trim hF)
  refine (ae_eq_condLExp hm_le μ X hg_meas ?_).symm
  intro s hs
  obtain ⟨G, hG, rfl⟩ := (sup_labelSigma_measurableSet_iff F hdisj huniv s).1 hs
  have h_disj_AG : Pairwise (Disjoint on fun i ↦ A i ∩ G i) :=
    fun i j hij ↦ (hdisj hij).mono Set.inter_subset_left Set.inter_subset_left
  have h_meas_AG : ∀ i, MeasurableSet[m₀] (A i ∩ G i) :=
    fun i ↦ (hAm i).inter (hF _ (hG i))
  rw [lintegral_iUnion h_meas_AG h_disj_AG, lintegral_iUnion h_meas_AG h_disj_AG]
  refine tsum_congr fun i ↦ ?_
  have h_g_eq : ∀ ω ∈ A i ∩ G i, g ω = (μ[|A i])⁻[X | F] ω := by
    intro ω ⟨hωAi, _⟩
    dsimp only [g]
    refine (Finset.sum_eq_single i (fun j _ hji ↦ ?_)
      (fun hi ↦ absurd (Finset.mem_univ i) hi)).trans (Set.indicator_of_mem hωAi _)
    have hnot : ω ∉ A j := fun hωAj ↦ (hdisj hji).le_bot ⟨hωAj, hωAi⟩
    simp [Set.indicator_of_notMem hnot]
  rw [setLIntegral_congr_fun (h_meas_AG i) h_g_eq]
  by_cases hAi0 : μ (A i) = 0
  · have h_null : μ (A i ∩ G i) = 0 := measure_mono_null Set.inter_subset_left hAi0
    rw [setLIntegral_measure_zero _ _ h_null, setLIntegral_measure_zero _ _ h_null]
  · have h_fin_cond : @IsFiniteMeasure Ω F ((μ[|A i]).trim hF) := isFiniteMeasure_trim hF
    have : @SigmaFinite Ω F ((μ[|A i]).trim hF) :=
      @IsFiniteMeasure.toSigmaFinite Ω F _ h_fin_cond
    have h_step := setLIntegral_condLExp hF (μ[|A i]) X (hG i)
    have h_cond_eq : ∀ f : Ω → ℝ≥0∞,
        ∫⁻ ω in G i, f ω ∂(μ[|A i]) = (μ (A i))⁻¹ * ∫⁻ ω in A i ∩ G i, f ω ∂μ := by
      intro f
      change ∫⁻ ω in G i, f ω ∂((μ (A i))⁻¹ • μ.restrict (A i)) = _
      rw [setLIntegral_smul_measure, Measure.restrict_restrict (hF _ (hG i)),
        Set.inter_comm (G i) (A i), smul_eq_mul]
    rw [h_cond_eq, h_cond_eq] at h_step
    have h_ne0 : (μ (A i))⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (measure_ne_top μ (A i))
    have h_netop : (μ (A i))⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 hAi0
    exact (ENNReal.mul_right_inj h_ne0 h_netop).1 (by simpa only [mul_comm] using h_step)

/-- Generalized Bayes formula for integrable Bochner conditional
expectations: `μ[X | F ⊔ labelSigma A] =ᵐ[μ] ∑ i, 1_{A i} * (μ[|A i])[X | F]`. -/
theorem generalized_bayes_condExp {m₀ : MeasurableSpace Ω}
    (μ : Measure[m₀] Ω) [IsFiniteMeasure μ] (F : MeasurableSpace Ω) (hF : F ≤ m₀)
    {ℓ : ℕ} {A : Fin ℓ → Set Ω} (hAm : ∀ i, MeasurableSet[m₀] (A i))
    (hdisj : Pairwise (Disjoint on A)) (huniv : (⋃ i, A i) = Set.univ)
    {X : Ω → ℝ} (hX : Integrable X μ) :
    μ[X | F ⊔ labelSigma A] =ᵐ[μ]
      fun ω ↦ ∑ i, (A i).indicator (fun ω' ↦ (μ[|A i])[X | F] ω') ω := by
  let g : Ω → ℝ := fun ω ↦ ∑ i, (A i).indicator (fun ω' ↦ (μ[|A i])[X | F] ω') ω
  have hm_le : F ⊔ labelSigma A ≤ m₀ := sup_le hF (labelSigma_le hAm)
  have hg_term_sm : ∀ i : Fin ℓ,
      StronglyMeasurable[F ⊔ labelSigma A]
        ((A i).indicator (fun ω' ↦ (μ[|A i])[X | F] ω')) := fun i ↦
    (stronglyMeasurable_condExp.mono le_sup_left).indicator
      ((le_sup_right : labelSigma A ≤ F ⊔ labelSigma A) _ (measurableSet_labelSigma_of_mem i))
  have hg_sm : StronglyMeasurable[F ⊔ labelSigma A] g := by
    change StronglyMeasurable[F ⊔ labelSigma A] (fun ω ↦ ∑ i ∈ (Finset.univ : Finset (Fin ℓ)),
      (A i).indicator (fun ω' ↦ (μ[|A i])[X | F] ω') ω)
    induction (Finset.univ : Finset (Fin ℓ)) using Finset.induction_on with
    | empty => simp [stronglyMeasurable_const]
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hg_term_sm a).add ih
  have hg_term_int : ∀ i : Fin ℓ,
      Integrable ((A i).indicator (fun ω' ↦ (μ[|A i])[X | F] ω')) μ := by
    intro i
    rw [integrable_indicator_iff (hAm i)]
    by_cases hAi0 : μ (A i) = 0
    · change Integrable _ (μ.restrict (A i))
      rw [Measure.restrict_eq_zero.2 hAi0]
      exact integrable_zero_measure
    · have h1 : Integrable ((μ[|A i])[X | F]) (μ[|A i]) := integrable_condExp
      have h2 := h1.smul_measure (measure_ne_top μ (A i))
      have h_eq : (μ (A i)) • (μ[|A i]) = μ.restrict (A i) := by
        change (μ (A i)) • ((μ (A i))⁻¹ • μ.restrict (A i)) = μ.restrict (A i)
        rw [smul_smul, ENNReal.mul_inv_cancel hAi0 (measure_ne_top μ (A i)), one_smul]
      rwa [h_eq] at h2
  have hg_int : Integrable g μ := by
    change Integrable (fun ω ↦ ∑ i ∈ (Finset.univ : Finset (Fin ℓ)),
      (A i).indicator (fun ω' ↦ (μ[|A i])[X | F] ω') ω) μ
    induction (Finset.univ : Finset (Fin ℓ)) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hg_term_int a).add ih
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm_le hX (fun s _ _ ↦ hg_int.integrableOn) ?_
    hg_sm.aestronglyMeasurable).symm
  intro s hs _
  obtain ⟨G, hG, rfl⟩ := (sup_labelSigma_measurableSet_iff F hdisj huniv s).1 hs
  have h_disj_AG : Set.Pairwise (↑(Finset.univ : Finset (Fin ℓ))) (Disjoint on fun i ↦ A i ∩ G i) :=
    fun i _ j _ hij ↦ (hdisj hij).mono Set.inter_subset_left Set.inter_subset_left
  have h_meas_AG : ∀ i ∈ (Finset.univ : Finset (Fin ℓ)), MeasurableSet[m₀] (A i ∩ G i) :=
    fun i _ ↦ (hAm i).inter (hF _ (hG i))
  have h_iUnion : (⋃ i, A i ∩ G i) = ⋃ i ∈ (Finset.univ : Finset (Fin ℓ)), A i ∩ G i := by
    simp
  rw [h_iUnion, integral_biUnion_finset Finset.univ h_meas_AG h_disj_AG
      (fun i _ ↦ hg_int.integrableOn),
    integral_biUnion_finset Finset.univ h_meas_AG h_disj_AG (fun i _ ↦ hX.integrableOn)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h_g_eq : EqOn g (fun ω' ↦ (μ[|A i])[X | F] ω') (A i ∩ G i) := by
    intro ω ⟨hωAi, _⟩
    dsimp only [g]
    refine (Finset.sum_eq_single i (fun j _ hji ↦ ?_)
      (fun hi ↦ absurd (Finset.mem_univ i) hi)).trans (Set.indicator_of_mem hωAi _)
    have hnot : ω ∉ A j := fun hωAj ↦ (hdisj hji).le_bot ⟨hωAj, hωAi⟩
    simp [Set.indicator_of_notMem hnot]
  rw [setIntegral_congr_fun (h_meas_AG i (Finset.mem_univ i)) h_g_eq]
  by_cases hAi0 : μ (A i) = 0
  · have h_null : μ (A i ∩ G i) = 0 := measure_mono_null Set.inter_subset_left hAi0
    rw [setIntegral_measure_zero _ h_null, setIntegral_measure_zero _ h_null]
  · have hX_cond : Integrable X (μ[|A i]) := by
      change Integrable X ((μ (A i))⁻¹ • μ.restrict (A i))
      exact (hX.integrableOn).integrable.smul_measure (ENNReal.inv_ne_top.2 hAi0)
    have h_step := setIntegral_condExp hF hX_cond (hG i)
    have h_cond_eq : ∀ f : Ω → ℝ,
        ∫ ω in G i, f ω ∂(μ[|A i]) = (μ (A i)).toReal⁻¹ * ∫ ω in A i ∩ G i, f ω ∂μ := by
      intro f
      change ∫ ω in G i, f ω ∂((μ (A i))⁻¹ • μ.restrict (A i)) = _
      rw [Measure.restrict_smul, integral_smul_measure,
        Measure.restrict_restrict (hF _ (hG i)), Set.inter_comm (G i) (A i),
        smul_eq_mul, ENNReal.toReal_inv]
    rw [h_cond_eq, h_cond_eq] at h_step
    have h_ne0 : ((μ (A i)).toReal)⁻¹ ≠ 0 :=
      inv_ne_zero (ENNReal.toReal_pos hAi0 (measure_ne_top μ (A i))).ne'
    exact mul_left_cancel₀ h_ne0 h_step

/-- Generalized Bayes formula specialized to a feature event `s`. -/
theorem generalized_bayes_condExp_indicator {m₀ : MeasurableSpace Ω}
    (μ : Measure[m₀] Ω) [IsFiniteMeasure μ] (F : MeasurableSpace Ω) (hF : F ≤ m₀)
    {ℓ : ℕ} {A : Fin ℓ → Set Ω} (hAm : ∀ i, MeasurableSet[m₀] (A i))
    (hdisj : Pairwise (Disjoint on A)) (huniv : (⋃ i, A i) = Set.univ)
    {s : Set Ω} (hs : MeasurableSet[m₀] s) :
    μ[s.indicator (fun _ ↦ (1 : ℝ)) | F ⊔ labelSigma A] =ᵐ[μ]
      fun ω ↦ ∑ i, (A i).indicator (fun ω' ↦ (μ[|A i])[s.indicator (fun _ ↦ (1 : ℝ)) | F] ω') ω :=
  generalized_bayes_condExp μ F hF hAm hdisj huniv ((integrable_const (1 : ℝ)).indicator hs)

end CondAndBayes

end Papers.arxiv_2303_16971
