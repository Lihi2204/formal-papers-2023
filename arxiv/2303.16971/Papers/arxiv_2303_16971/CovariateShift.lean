module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dirk Tasche, "Sparse joint shift in
   multinomial classification", arXiv:2303.16971 (v1), https://arxiv.org/abs/2303.16971, DOI:
   https://doi.org/10.3934/fods.2024012. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_16971.Identifiability

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.MeasureTheory.Function.ConditionalExpectation.LebesgueBochner
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.MeasureTheory.Function.ConditionalExpectation.WithDensity
import TauCeti.MeasureTheory.Function.ConditionalLExpectation

/-!
# Sparse Joint Shift vs. Covariate Shift and Conditional Distribution Invariance

Formalizes the triangular relationship among sparse joint shift, conditional distribution
invariance, and covariate shift from Dirk Tasche, *Sparse joint shift in multinomial
classification* (`arXiv:2303.16971v1`).

## Main declarations

* `Papers.arxiv_2303_16971.isCovariateShift_iff_condExp_eq` and
  `isCondDistInvariant_iff_exists_density`: conditional-expectation and `F`-measurable density
  characterizations of `IsCovariateShift` and `IsCondDistInvariant`.
* `Papers.arxiv_2303_16971.IsSparseJointShift.isCovariateShift_of_sub`: `F`-covariate shift
  implies `H`-covariate shift under `F`-SJS.
* `Papers.arxiv_2303_16971.condExp_indicator_eq_of_isSparseJointShift_of_isCovariateShift` and
  `isCovariateShift_sub_of_isSparseJointShift_of_isCovariateShift`: descent from `H`-covariate
  shift to `F`-covariate shift under `F`-SJS and positive `H`-posteriors.
* `Papers.arxiv_2303_16971.isCovariateShift_of_isSparseJointShift_of_isCondDistInvariant`,
  `isSparseJointShift_of_isCondDistInvariant_of_isCovariateShift`, and
  `isCondDistInvariant_of_isSparseJointShift_of_isCovariateShift`: the SJS–CDI–covariate-shift
  implications.
* `Papers.arxiv_2303_16971.isCovariateShift_not_isSparseJointShift_withDensity` and
  `exists_isCovariateShift_not_isSparseJointShift`: covariate shift without SJS.
* `Papers.arxiv_2303_16971.not_isSparseJointShift_of_sq_posterior_of_condVar_pos` and
  `not_isSparseJointShift_of_sq_posterior_of_rank_eq_two`: sharp positive formulations excluding SJS
  under squared-posterior CDI.

## Source correspondence

* `SparseJointShift.tex` (`arXiv:2303.16971v1`): Section 4.3
  and Appendix B.

## Formalization Notes

Example 4.17 (`\label{ex:CDInotSJS}`, `arXiv:2303.16971v1`) requires overlap between
`{0 < Var[P[A_1 | H] | F]}` and `{0 < P[A_1 | H] < 1}` (or `P[rank R = 2] = 1` with positive
`Q`-measure on `{0 < P[A_1 | H] < 1}`) to exclude `F`-SJS; see `Errata.lean` and
`README.md#formalization-notes`. -/

public section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Function Matrix ProbabilityTheory
namespace Papers.arxiv_2303_16971

local notation:max "indR" "(" s ")" => Set.indicator s (fun _ ↦ (1 : ℝ))
local notation:max "indE" "(" s ")" => Set.indicator s (fun _ ↦ (1 : ℝ≥0∞))

section Characterizations
variable {Ω : Type*}
private lemma sigmaFinite_trim {m m₀ : MeasurableSpace Ω} (hm : m ≤ m₀) (μ : Measure[m₀] Ω)
    [IsFiniteMeasure μ] : @SigmaFinite Ω m (μ.trim hm) :=
  @IsFiniteMeasure.toSigmaFinite Ω m _ (isFiniteMeasure_trim hm)
private lemma indE_eq_ofReal (s : Set Ω) : indE(s) = fun ω ↦ ENNReal.ofReal (indR(s) ω) := by
  ext ω; by_cases hω : ω ∈ s <;> simp [hω]
private lemma mul_indR (s : Set Ω) (f : Ω → ℝ) : f * indR(s) = s.indicator f := by
  ext ω; by_cases hω : ω ∈ s <;> simp [hω]
private lemma ae_eq_ac {m m₀ : MeasurableSpace Ω} {β : Type*} [MeasurableSpace β] [MeasurableEq β]
    (hm : m ≤ m₀) {P Q : Measure[m₀] Ω} (hac : Q.trim hm ≪ P.trim hm) {f g : Ω → β}
    (h : f =ᵐ[P] g) (hf : Measurable[m] f) (hg : Measurable[m] g) : f =ᵐ[Q] g :=
  ae_ac_transfer_of_measurable hm hac hf hg h
private lemma condExp_indicator_bounds {m m₀ : MeasurableSpace Ω} (hm : m ≤ m₀)
    (μ : Measure[m₀] Ω) [IsFiniteMeasure μ] {s : Set Ω} (hs : MeasurableSet[m₀] s) :
    (0 ≤ᵐ[μ] μ[indR(s) | m]) ∧ (μ[indR(s) | m] ≤ᵐ[μ] (fun _ ↦ (1 : ℝ))) :=
  ⟨condExp_nonneg (Filter.Eventually.of_forall fun ω ↦
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω),
    (condExp_mono ((integrable_const (1 : ℝ)).indicator hs) (integrable_const (1 : ℝ))
      (Filter.Eventually.of_forall fun ω ↦ by by_cases hω : ω ∈ s <;> simp [hω])).trans_eq
      (Filter.EventuallyEq.of_eq (condExp_const (μ := μ) hm (1 : ℝ)))⟩
private lemma memLp_condExp_indicator {m m₀ : MeasurableSpace Ω} (hm : m ≤ m₀)
    (μ : Measure[m₀] Ω) [IsFiniteMeasure μ] {s : Set Ω} (hs : MeasurableSet[m₀] s) (p : ℝ≥0∞) :
    MemLp (μ[indR(s) | m]) p μ := by
  obtain ⟨hnn, hle1⟩ := condExp_indicator_bounds hm μ hs
  refine MemLp.of_bound (stronglyMeasurable_condExp.mono hm).aestronglyMeasurable 1 ?_
  filter_upwards [hnn, hle1] with _ h0 h1; rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1
private lemma measure_inter_condExp_le_zero_eq_zero {m m₀ : MeasurableSpace Ω} (hm : m ≤ m₀)
    (μ : Measure[m₀] Ω) [IsFiniteMeasure μ] {s : Set Ω} (hs : MeasurableSet[m₀] s) :
    μ (s ∩ {ω | μ[indR(s) | m] ω ≤ 0}) = 0 := by
  let E0 : Set Ω := {ω | μ[indR(s) | m] ω ≤ 0}
  have hE0 : MeasurableSet[m] E0 := measurableSet_le stronglyMeasurable_condExp.measurable
    measurable_const
  have h_int : ∫ ω in E0, μ[indR(s) | m] ω ∂μ = 0 :=
    le_antisymm (setIntegral_nonpos (hm _ hE0) fun _ hω ↦ hω)
      (setIntegral_nonneg_of_ae_restrict (ae_restrict_of_ae (condExp_indicator_bounds hm μ hs).1))
  rw [setIntegral_condExp hm ((integrable_const (1 : ℝ)).indicator hs) hE0,
    setIntegral_indicator hs, setIntegral_const, smul_eq_mul, mul_one,
    Set.inter_comm E0 s, measureReal_def] at h_int
  exact (ENNReal.toReal_eq_zero_iff _).1 h_int |>.resolve_right (measure_ne_top μ _)
private lemma ae_imp_of_ae_cond {m m₀ : MeasurableSpace Ω} (hm : m ≤ m₀) (μ : Measure[m₀] Ω)
    [IsFiniteMeasure μ] {s : Set Ω} (hs : MeasurableSet[m₀] s) {p : Ω → Prop}
    (hp : MeasurableSet[m] {ω | p ω}) (h : ∀ᵐ ω ∂μ[|s], p ω) :
    ∀ᵐ ω ∂μ, 0 < μ[indR(s) | m] ω → p ω :=
  (ae_restrict_iff' (hm _ (measurableSet_lt measurable_const
    stronglyMeasurable_condExp.measurable))).1 (ae_restrict_pos_condExp_of_ae_cond hm μ hs hp h)
private lemma ae_imp_of_ae_cond_ac {m m₀ : MeasurableSpace Ω} (hm : m ≤ m₀)
    {P Q : Measure[m₀] Ω} [IsFiniteMeasure P] (hac : Q.trim hm ≪ P.trim hm) {s : Set Ω}
    (hs : MeasurableSet[m₀] s) {p : Ω → Prop} (hp : MeasurableSet[m] {ω | p ω})
    (h : ∀ᵐ ω ∂P[|s], p ω) : ∀ᵐ ω ∂Q, 0 < P[indR(s) | m] ω → p ω := by
  have hE : MeasurableSet[m] {ω | 0 < P[indR(s) | m] ω} :=
    measurableSet_lt measurable_const stronglyMeasurable_condExp.measurable
  exact (ae_prop_ac_transfer hm hac (hE.compl.union hp) ((ae_imp_of_ae_cond hm P hs hp h).mono
    fun _ hω ↦ Classical.or_iff_not_imp_left.2 fun hnp ↦ hω (not_not.1 hnp))).mono
    fun _ hω hpos ↦ hω.resolve_left (not_not.2 hpos)
private lemma partition_indicator_sum_eq_one {ℓ : ℕ} {A : Fin ℓ → Set Ω}
    (hdisj : Pairwise (Disjoint on A)) (huniv : (⋃ i, A i) = Set.univ) :
    (∑ i ∈ (Finset.univ : Finset (Fin ℓ)), indR(A i)) = fun _ ↦ (1 : ℝ) := by
  ext ω; simp only [Finset.sum_apply]; obtain ⟨i, hi⟩ := mem_iUnion.1 (huniv ▸ mem_univ ω)
  exact (Finset.sum_eq_single i
    (fun j _ hji ↦ Set.indicator_of_notMem (fun hj ↦ (hdisj hji).le_bot ⟨hj, hi⟩) _)
    (fun h ↦ absurd (Finset.mem_univ i) h)).trans (Set.indicator_of_mem hi _)
private lemma condExp_partition_sum_ae_eq_one {m m₀ : MeasurableSpace Ω} (hm : m ≤ m₀)
    (μ : Measure[m₀] Ω) [IsFiniteMeasure μ] {ℓ : ℕ} {A : Fin ℓ → Set Ω}
    (hAm : ∀ i, MeasurableSet[m₀] (A i)) (hdisj : Pairwise (Disjoint on A))
    (huniv : (⋃ i, A i) = Set.univ) :
    (fun ω ↦ ∑ i : Fin ℓ, μ[indR(A i) | m] ω) =ᵐ[μ] fun _ ↦ (1 : ℝ) := by
  have h_sum := (condExp_finsetSum (μ := μ) (s := (Finset.univ : Finset (Fin ℓ)))
    (fun i _ ↦ (integrable_const (1 : ℝ)).indicator (hAm i)) m).symm
  rw [partition_indicator_sum_eq_one hdisj huniv, condExp_const (μ := μ) hm (1 : ℝ)] at h_sum
  exact h_sum.mono fun ω hω ↦ by simpa only [Finset.sum_apply] using hω
private lemma condExp_trim_indicator_ae_eq_iff {m m₁ m₀ : MeasurableSpace Ω} (hm : m ≤ m₁)
    (hm₁ : m₁ ≤ m₀) {P Q : Measure[m₀] Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hac : Q.trim hm₁ ≪ P.trim hm₁) {s : Set Ω} (hs : MeasurableSet[m₁] s) :
    MeasureTheory.condExp (m₀ := m₁) m (Q.trim hm₁) indR(s) =ᵐ[Q.trim hm₁]
        MeasureTheory.condExp (m₀ := m₁) m (P.trim hm₁) indR(s) ↔
      Q[indR(s) | m] =ᵐ[Q] P[indR(s) | m] := by
  have hQ := condExp_trim_ae_eq hm hm₁ Q (measurable_const.indicator hs)
    ((integrable_const (1 : ℝ)).indicator (hm₁ s hs))
  have hP := condExp_trim_ae_eq hm hm₁ P (measurable_const.indicator hs)
    ((integrable_const (1 : ℝ)).indicator (hm₁ s hs))
  have hsm_P := (stronglyMeasurable_condExp (m := m) (m₀ := m₁) (μ := P.trim hm₁)
    (f := indR(s))).mono hm
  have hsm_Q := (stronglyMeasurable_condExp (m := m) (m₀ := m₁) (μ := Q.trim hm₁)
    (f := indR(s))).mono hm
  have hP_Q := ae_eq_ac hm₁ hac hP hsm_P.measurable
    ((stronglyMeasurable_condExp (m := m) (m₀ := m₀) (μ := P)).mono hm).measurable
  exact ⟨fun hce ↦ (hQ.and ((ae_eq_of_ae_eq_trim hce).and hP_Q)).mono
      fun _ ⟨h1, h2, h3⟩ ↦ h1.symm.trans (h2.trans h3),
    fun hce ↦ ae_eq_trim_of_measurable hm₁ hsm_Q.measurable hsm_P.measurable
      ((hQ.and (hce.and hP_Q)).mono fun _ ⟨h1, h2, h3⟩ ↦ h1.trans (h2.trans h3.symm))⟩
private lemma condLExp_eq_of_trim_withDensity {m₀ G H : MeasurableSpace Ω} (hGH : G ≤ H)
    (hH : H ≤ m₀) {μ₁ μ₂ : Measure[m₀] Ω} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {f : Ω → ℝ≥0∞} (hfm : Measurable[G] f) (hfd : μ₂.trim hH = (μ₁.trim hH).withDensity f)
    {Y : Ω → ℝ≥0∞} (hYm : Measurable[H] Y) : μ₂⁻[Y | G] =ᵐ[μ₂] μ₁⁻[Y | G] := by
  have hG : G ≤ m₀ := hGH.trans hH; have := sigmaFinite_trim hG μ₁; have := sigmaFinite_trim hG μ₂
  let Z : Ω → ℝ≥0∞ := μ₁⁻[Y | G]; have hZm_G : Measurable[G] Z := measurable_condLExp G μ₁ Y
  have hZm_H : Measurable[H] Z := hZm_G.mono hGH le_rfl; have hfm_H := hfm.mono hGH le_rfl
  refine (ae_eq_condLExp hG μ₂ Y hZm_G fun s hs ↦ ?_).symm; have hsH := hGH s hs
  have h_wd (W : Ω → ℝ≥0∞) (hWm : Measurable[H] W) :
      ∫⁻ ω in s, W ω ∂μ₂ = ∫⁻ ω in s, (f * W) ω ∂μ₁ := by
    rw [← setLIntegral_trim hH hWm hsH, hfd, @setLIntegral_withDensity_eq_lintegral_mul₀ Ω H
      (μ₁.trim hH) f hfm_H.aemeasurable W hWm.aemeasurable s hsH,
      setLIntegral_trim hH (hfm_H.mul hWm) hsH]
  rw [h_wd Z hZm_H, h_wd Y hYm]
  exact TauCeti.MeasureTheory.setLIntegral_mul_condLExp hG (hYm.mono hH le_rfl).aemeasurable hfm hs

/-- Under `IsAbsContSetting`, `F`-covariate shift
holds iff `Q[A_i | F] =ᵐ[Q] P[A_i | F]` for all `i`. -/
theorem isCovariateShift_iff_condExp_eq {m₀ : MeasurableSpace Ω}
    {P Q : Measure[m₀] Ω} [IsFiniteMeasure P] [IsFiniteMeasure Q] {F H : MeasurableSpace Ω}
    (hFH : F ≤ H) {ℓ : ℕ} {A : Fin ℓ → Set Ω} (h : IsAbsContSetting m₀ P Q H A) :
    IsCovariateShift P Q F H A ↔ ∀ i : Fin ℓ,
      Q[(A i).indicator (fun _ ↦ (1 : ℝ)) | F] =ᵐ[Q] P[(A i).indicator (fun _ ↦ (1 : ℝ)) | F] := by
  rw [isCovariateShift_def, and_iff_right hFH]; exact forall_congr' fun i ↦
    (ae_eq_condExp_indicator_iff_common_version (hFH.trans h.sub_sigma)
      (ac_trim_of_le hFH h.sub_sigma h.ac_H) (h.measurable_class i)).symm

/-- Under `Q.trim hF ≪ P.trim hF`, `F`-conditional distribution invariance
holds iff `Q[s | F] =ᵐ[Q] P[s | F]` for every `s ∈ H`. -/
theorem isCondDistInvariant_iff_condExp_eq {m₀ : MeasurableSpace Ω}
    {P Q : Measure[m₀] Ω} [IsFiniteMeasure P] [IsFiniteMeasure Q] {F H : MeasurableSpace Ω}
    (hFH : F ≤ H) (hH : H ≤ m₀) (hac_F : Q.trim (hFH.trans hH) ≪ P.trim (hFH.trans hH)) :
    IsCondDistInvariant P Q F H ↔ ∀ s : Set Ω, MeasurableSet[H] s →
      Q[s.indicator (fun _ ↦ (1 : ℝ)) | F] =ᵐ[Q] P[s.indicator (fun _ ↦ (1 : ℝ)) | F] := by
  rw [isCondDistInvariant_def, and_iff_right hFH]; exact forall_congr' fun s ↦ imp_congr_right
    fun hs ↦ (ae_eq_condExp_indicator_iff_common_version (hFH.trans hH) hac_F (hH s hs)).symm

/-- Density characterization of `F`-conditional distribution invariance:
under `Q|_H ≪ P|_H`, `IsCondDistInvariant P Q F H` holds iff `Q|_H` admits an `F`-measurable
density with respect to `P|_H`. -/
theorem isCondDistInvariant_iff_exists_density {m₀ : MeasurableSpace Ω}
    {P Q : Measure[m₀] Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {F H : MeasurableSpace Ω} (hFH : F ≤ H) (hH : H ≤ m₀) (hac_H : Q.trim hH ≪ P.trim hH) :
    IsCondDistInvariant P Q F H ↔
      ∃ f : Ω → ℝ≥0∞, Measurable[F] f ∧ Q.trim hH = (P.trim hH).withDensity f := by
  have := isProbabilityMeasure_trim hH P; have := isProbabilityMeasure_trim hH Q
  rw [isCondDistInvariant_iff_condExp_eq hFH hH (ac_trim_of_le hFH hH hac_H),
    exists_condExp_density_iff_condExp_eq hFH hac_H]
  exact forall₂_congr fun s hs ↦ (condExp_trim_indicator_ae_eq_iff hFH hH hac_H hs).symm

private lemma condLExp_eq_of_isCondDistInvariant {m₀ F H : MeasurableSpace Ω} (hH : H ≤ m₀)
    {P Q : Measure[m₀] Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hac_H : Q.trim hH ≪ P.trim hH) (hCDI : IsCondDistInvariant P Q F H)
    {Y : Ω → ℝ≥0∞} (hYm : Measurable[H] Y) : Q⁻[Y | F] =ᵐ[Q] P⁻[Y | F] := by
  obtain ⟨f, hfm, hfd⟩ := (isCondDistInvariant_iff_exists_density
    (((isCondDistInvariant_def P Q F H).1 hCDI).1) hH hac_H).1 hCDI
  exact condLExp_eq_of_trim_withDensity (((isCondDistInvariant_def P Q F H).1 hCDI).1) hH hfm hfd
    hYm
private lemma condExp_nonneg_eq_of_isCondDistInvariant {m₀ F H : MeasurableSpace Ω} (hH : H ≤ m₀)
    {P Q : Measure[m₀] Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hac_H : Q.trim hH ≪ P.trim hH) (hCDI : IsCondDistInvariant P Q F H)
    {Z : Ω → ℝ} (hZm : Measurable[H] Z) (hZnn : 0 ≤ᵐ[P] Z)
    (hZP : Integrable Z P) (hZQ : Integrable Z Q) : Q[Z | F] =ᵐ[Q] P[Z | F] := by
  have hFH : F ≤ H := ((isCondDistInvariant_def P Q F H).1 hCDI).1
  have hFm₀ : F ≤ m₀ := hFH.trans hH; have hac_F := ac_trim_of_le hFH hH hac_H
  have hZnn_Q : 0 ≤ᵐ[Q] Z := ae_prop_ac_transfer hH hac_H
    ((@stronglyMeasurable_const Ω ℝ H _ 0).measurableSet_le hZm.stronglyMeasurable) hZnn
  have hP_ofReal_Q := ae_eq_ac hFm₀ hac_F (condLExp_ofReal (μ := P) F hZP hZnn)
    (measurable_condLExp F P _) stronglyMeasurable_condExp.measurable.ennreal_ofReal
  have hP_nn_Q : 0 ≤ᵐ[Q] P[Z | F] := ae_prop_ac_transfer hFm₀ hac_F
    ((@stronglyMeasurable_const Ω ℝ F _ 0).measurableSet_le stronglyMeasurable_condExp)
    (condExp_nonneg hZnn)
  filter_upwards [condLExp_eq_of_isCondDistInvariant hH hac_H hCDI hZm.ennreal_ofReal,
    condLExp_ofReal (μ := Q) F hZQ hZnn_Q, hP_ofReal_Q, condExp_nonneg hZnn_Q, hP_nn_Q] with
    _ he hq hp nq np using (ENNReal.ofReal_eq_ofReal_iff nq np).1 (hq.symm.trans (he.trans hp))
end Characterizations

section CovariateShiftLemma
variable {Ω : Type*}
private lemma ae_null_F_zero_H_pos {m₀ F H : MeasurableSpace Ω} (hFH : F ≤ H)
    {P Q : Measure[m₀] Ω} [IsFiniteMeasure P] {ℓ : ℕ} {A : Fin ℓ → Set Ω}
    (h : IsAbsContSetting m₀ P Q H A) (j : Fin ℓ) :
    ∀ᵐ ω ∂Q, ¬(P[indR(A j) | F] ω = 0 ∧ 0 < P[indR(A j) | H] ω) := by
  have hFm₀ : F ≤ m₀ := hFH.trans h.sub_sigma
  let E_j : Set Ω := {ω | P[indR(A j) | F] ω = 0}
  have hE_F : MeasurableSet[F] E_j :=
    stronglyMeasurable_condExp.measurable (measurableSet_singleton 0)
  have h_int0 : ∫ ω in E_j, P[indR(A j) | H] ω ∂P = 0 := by
    rw [setIntegral_condExp h.sub_sigma ((integrable_const (1 : ℝ)).indicator
      (h.measurable_class j)) (hFH E_j hE_F), ← setIntegral_condExp hFm₀
        ((integrable_const (1 : ℝ)).indicator (h.measurable_class j)) hE_F]
    exact setIntegral_eq_zero_of_forall_eq_zero fun _ hω ↦ hω
  have h_ae0_P := (integral_eq_zero_iff_of_nonneg_ae
    (ae_restrict_of_ae (condExp_indicator_bounds h.sub_sigma P (h.measurable_class j)).1)
    integrable_condExp.integrableOn).1 h_int0
  exact ae_prop_ac_transfer h.sub_sigma h.ac_H
    ((hFH E_j hE_F).inter ((@stronglyMeasurable_const Ω ℝ H _ 0).measurableSet_lt
      stronglyMeasurable_condExp)).compl
    (((ae_restrict_iff' (hFm₀ E_j hE_F)).1 h_ae0_P).mono fun _ hω ⟨hF0, hHpos⟩ ↦ hHpos.ne' (hω hF0))
private lemma ae_posterior_eq_of_sub_posterior_eq {m₀ : MeasurableSpace Ω}
    {P Q : Measure[m₀] Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {F H : MeasurableSpace Ω} {ℓ : ℕ} {A : Fin ℓ → Set Ω}
    (h : IsAbsContSetting m₀ P Q H A) (hSJS : IsSparseJointShift P Q F H A) :
    ∀ᵐ ω ∂Q, (∀ j : Fin ℓ, Q[indR(A j) | F] ω = P[indR(A j) | F] ω) →
      ∀ i : Fin ℓ, Q[indR(A i) | H] ω = P[indR(A i) | H] ω := by
  have hFH : F ≤ H := ((isSparseJointShift_def P Q F H A).1 hSJS).1
  have hsum_P_Q := ae_eq_ac h.sub_sigma h.ac_H
    (condExp_partition_sum_ae_eq_one h.sub_sigma P h.measurable_class
      h.pairwise_disjoint h.iUnion_eq_univ)
    (Finset.measurable_sum Finset.univ fun _ _ ↦ stronglyMeasurable_condExp.measurable)
    measurable_const
  have hP_nn_Q : ∀ j : Fin ℓ, 0 ≤ᵐ[Q] P[indR(A j) | H] := fun j ↦ ae_prop_ac_transfer h.sub_sigma
    h.ac_H ((@stronglyMeasurable_const Ω ℝ H _ 0).measurableSet_le stronglyMeasurable_condExp)
    (condExp_indicator_bounds h.sub_sigma P (h.measurable_class j)).1
  filter_upwards [ae_all_iff.2 fun i ↦ hSJS.condExp_posterior_eq h i,
    ae_all_iff.2 fun j ↦ ae_null_F_zero_H_pos hFH h j, ae_all_iff.2 hP_nn_Q,
    hsum_P_Q] with ω hcorr hnull hnn hsum heqF i
  have hterm : ∀ j : Fin ℓ,
      (Q[indR(A j) | F] ω / P[indR(A j) | F] ω) * P[indR(A j) | H] ω = P[indR(A j) | H] ω := by
    intro j; by_cases hp0 : P[indR(A j) | F] ω = 0
    · simp [le_antisymm (not_lt.1 fun hpos ↦ hnull j ⟨hp0, hpos⟩) (hnn j)]
    · rw [heqF j, div_self hp0, one_mul]
  rw [hcorr i, hterm i, Finset.sum_congr rfl fun j _ ↦ hterm j, hsum, div_one]

/-- Under `F`-SJS, `F`-covariate shift implies `H`-covariate shift via `\label{pr:corrH}`. -/
theorem IsSparseJointShift.isCovariateShift_of_sub {m₀ : MeasurableSpace Ω}
    {P Q : Measure[m₀] Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {F H : MeasurableSpace Ω} {ℓ : ℕ} {A : Fin ℓ → Set Ω} (hSJS : IsSparseJointShift P Q F H A)
    (h : IsAbsContSetting m₀ P Q H A) (hCSF : IsCovariateShift P Q F H A) :
    IsCovariateShift P Q H H A := by
  have hF_eq := (isCovariateShift_iff_condExp_eq (((isSparseJointShift_def P Q F H A).1 hSJS).1)
    h).1 hCSF
  refine (isCovariateShift_iff_condExp_eq le_rfl h).2 fun i ↦ ?_
  filter_upwards [ae_posterior_eq_of_sub_posterior_eq h hSJS, ae_all_iff.2 hF_eq] with _ himp hall
  exact himp hall i

/-- Under `F`-SJS, `H`-covariate shift, and `P`-a.s. positive `H`-posteriors, `Q[A_i | F] =ᵐ[Q]
P[A_i | F]`. -/
theorem condExp_indicator_eq_of_isSparseJointShift_of_isCovariateShift {m₀ : MeasurableSpace Ω}
    {P Q : Measure[m₀] Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {F H : MeasurableSpace Ω} {ℓ : ℕ} {A : Fin ℓ → Set Ω} (h : IsAbsContSetting m₀ P Q H A)
    (hSJS : IsSparseJointShift P Q F H A) (hCSH : IsCovariateShift P Q H H A)
    (hpos : ∀ i : Fin ℓ, ∀ᵐ ω ∂P, 0 < P[(A i).indicator (fun _ ↦ (1 : ℝ)) | H] ω) (i : Fin ℓ) :
    Q[(A i).indicator (fun _ ↦ (1 : ℝ)) | F] =ᵐ[Q] P[(A i).indicator (fun _ ↦ (1 : ℝ)) | F] := by
  have hFH : F ≤ H := ((isSparseJointShift_def P Q F H A).1 hSJS).1
  have hFm₀ : F ≤ m₀ := hFH.trans h.sub_sigma; have hac_F := ac_trim_of_le hFH h.sub_sigma h.ac_H
  have hpos_Q : ∀ j : Fin ℓ, ∀ᵐ ω ∂Q, 0 < P[indR(A j) | H] ω := fun j ↦
    ae_prop_ac_transfer h.sub_sigma h.ac_H
      ((@stronglyMeasurable_const Ω ℝ H _ 0).measurableSet_lt stronglyMeasurable_condExp) (hpos j)
  have hPF_nn_Q : ∀ j : Fin ℓ, 0 ≤ᵐ[Q] P[indR(A j) | F] := fun j ↦ ae_prop_ac_transfer hFm₀ hac_F
    ((@stronglyMeasurable_const Ω ℝ F _ 0).measurableSet_le stronglyMeasurable_condExp)
    (condExp_indicator_bounds hFm₀ P (h.measurable_class j)).1
  have hpos_PF_Q : ∀ j : Fin ℓ, ∀ᵐ ω ∂Q, 0 < P[indR(A j) | F] ω := fun j ↦
    ((hPF_nn_Q j).and ((ae_null_F_zero_H_pos hFH h j).and (hpos_Q j))).mono fun _ ⟨hnn, hn, hpH⟩ ↦
      lt_of_le_of_ne hnn fun h0 ↦ hn ⟨h0.symm, hpH⟩
  have hsum_P_Q := ae_eq_ac hFm₀ hac_F
    (condExp_partition_sum_ae_eq_one hFm₀ P h.measurable_class h.pairwise_disjoint h.iUnion_eq_univ)
    (Finset.measurable_sum Finset.univ fun _ _ ↦ stronglyMeasurable_condExp.measurable)
    measurable_const
  filter_upwards [hSJS.condExp_posterior_pos_ae h,
    ae_all_iff.2 fun j ↦ hSJS.condExp_posterior_eq h j,
    ae_all_iff.2 ((isCovariateShift_iff_condExp_eq le_rfl h).1 hCSH), ae_all_iff.2 hpos_Q,
    ae_all_iff.2 hpos_PF_Q, condExp_partition_sum_ae_eq_one hFm₀ Q h.measurable_class
      h.pairwise_disjoint h.iUnion_eq_univ, hsum_P_Q] with ω hZpos hcorr hcs hpH hpF hsQ hsP
  let Z : ℝ := ∑ j : Fin ℓ, (Q[indR(A j) | F] ω / P[indR(A j) | F] ω) * P[indR(A j) | H] ω
  have hZpos' : 0 < Z := hZpos
  have hmul : ∀ j : Fin ℓ, Z * P[indR(A j) | F] ω = Q[indR(A j) | F] ω := fun j ↦ by
    have h2 : Z * P[indR(A j) | H] ω =
        (Q[indR(A j) | F] ω / P[indR(A j) | F] ω) * P[indR(A j) | H] ω :=
      (congrArg (Z * ·) ((hcs j).symm.trans (hcorr j))).trans (mul_div_cancel₀ _ hZpos'.ne')
    rw [mul_right_cancel₀ (hpH j).ne' h2, div_mul_cancel₀ _ (hpF j).ne']
  have hsum_eq : Z * ∑ j : Fin ℓ, P[indR(A j) | F] ω = ∑ j : Fin ℓ, Q[indR(A j) | F] ω :=
    (Finset.mul_sum _ _ _).trans (Finset.sum_congr rfl fun j _ ↦ hmul j)
  have hsP' : ∑ j : Fin ℓ, P[indR(A j) | F] ω = 1 := hsP
  have hsQ' : ∑ j : Fin ℓ, Q[indR(A j) | F] ω = 1 := hsQ
  rw [hsP', mul_one, hsQ'] at hsum_eq
  have hi := hmul i; rw [hsum_eq, one_mul] at hi; exact hi.symm

/-- `IsCovariateShift` formulation of `\label{le:covariateShift}`: under `F`-SJS, `H`-covariate
shift, and `P`-a.s. positive `H`-posteriors, `F`-covariate shift holds. -/
theorem isCovariateShift_sub_of_isSparseJointShift_of_isCovariateShift {m₀ : MeasurableSpace Ω}
    {P Q : Measure[m₀] Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {F H : MeasurableSpace Ω} {ℓ : ℕ} {A : Fin ℓ → Set Ω} (h : IsAbsContSetting m₀ P Q H A)
    (hSJS : IsSparseJointShift P Q F H A) (hCSH : IsCovariateShift P Q H H A)
    (hpos : ∀ i : Fin ℓ, ∀ᵐ ω ∂P, 0 < P[(A i).indicator (fun _ ↦ (1 : ℝ)) | H] ω) :
    IsCovariateShift P Q F H A :=
  (isCovariateShift_iff_condExp_eq (((isSparseJointShift_def P Q F H A).1 hSJS).1) h).2
    (condExp_indicator_eq_of_isSparseJointShift_of_isCovariateShift h hSJS hCSH hpos)
end CovariateShiftLemma

section TriangleTheorem
variable {Ω : Type*}
private lemma measurable_matrix_rank {n ℓ : ℕ} :
    Measurable (Matrix.rank : Matrix (Fin n) (Fin ℓ) ℝ → ℕ) := by
  have hle : ∀ p : ℕ, MeasurableSet {M : Matrix (Fin n) (Fin ℓ) ℝ | p ≤ M.rank} := fun p ↦ by
    have h_eq : {M : Matrix (Fin n) (Fin ℓ) ℝ | p ≤ M.rank} =
        ⋃ (r : Fin p ↪ Fin n) (c : Fin p ↪ Fin ℓ), {M | (M.submatrix r c).det ≠ 0} := by
      ext M; simp [Matrix.le_rank_iff_exists_det_submatrix_ne_zero]
    rw [h_eq]; exact MeasurableSet.iUnion fun r ↦ MeasurableSet.iUnion fun c ↦
      (((Continuous.matrix_det continuous_id).measurable.comp (Matrix.measurable_iff.2 fun _ _ ↦
        Matrix.measurable_apply)) (measurableSet_singleton 0)).compl
  intro s _; have hs : Matrix.rank ⁻¹' s = ⋃ k ∈ s, ({M : Matrix (Fin n) (Fin ℓ) ℝ | k ≤ M.rank} \
      {M : Matrix (Fin n) (Fin ℓ) ℝ | k + 1 ≤ M.rank}) := by
    ext M; simp only [mem_preimage, mem_iUnion, mem_sdiff, mem_ofPred_eq, not_le,
      Nat.lt_add_one_iff]
    exact ⟨fun h ↦ ⟨M.rank, h, le_rfl, le_rfl⟩, fun ⟨k, hk, h1, h2⟩ ↦ le_antisymm h2 h1 ▸ hk⟩
  rw [hs]; exact MeasurableSet.biUnion (Set.to_countable s) fun k _ ↦ (hle k).diff (hle (k + 1))
private lemma condExpMatrix_mulVec_ae_eq_of_sjs_cdi {m₀ : MeasurableSpace Ω}
    {P Q : Measure[m₀] Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {F H : MeasurableSpace Ω} {n ℓ : ℕ} {A : Fin ℓ → Set Ω}
    (h : IsAbsContSetting m₀ P Q H A) (hSJS : IsSparseJointShift P Q F H A)
    (hCDI : IsCondDistInvariant P Q F H) {X : Fin n → Ω → ℝ}
    (hXm : ∀ i, Measurable[H] (X i)) (hXnn : ∀ i, 0 ≤ᵐ[P] X i) (hXint : ∀ i, Integrable (X i) P) :
    (∀ᵐ ω ∂Q, condExpMatrix P F A X ω *ᵥ (fun j ↦ Q[indR(A j) | F] ω) =
        condExpMatrix P F A X ω *ᵥ (fun j ↦ P[indR(A j) | F] ω)) ∧
      (∀ᵐ ω ∂Q, condExpBayesMatrix P F A X ω *ᵥ (fun j ↦ Q[indR(A j) | F] ω) =
        condExpBayesMatrix P F A X ω *ᵥ (fun j ↦ P[indR(A j) | F] ω)) := by
  have hFH : F ≤ H := ((isSparseJointShift_def P Q F H A).1 hSJS).1
  have hFm₀ : F ≤ m₀ := hFH.trans h.sub_sigma; have hac_F := ac_trim_of_le hFH h.sub_sigma h.ac_H
  have h_bayes_entry : ∀ (i : Fin n) (j : Fin ℓ), ∀ᵐ ω ∂Q, 0 < P[indR(A j) | F] ω →
      condExpBayesMatrix P F A X ω i j = condExpMatrix P F A X ω i j := fun i j ↦
    (ae_imp_of_ae_cond_ac hFm₀ hac_F (h.measurable_class j)
      ((stronglyMeasurable_condExp.div stronglyMeasurable_condExp).measurableSet_eq_fun
        stronglyMeasurable_condExp) ((cond_condExp_ae_eq_div hFm₀ P (h.measurable_class j)
          (h.pos_source_ne_zero j) (hXint i)).symm)).mono fun _ hω hp ↦ by
      rw [condExpBayesMatrix_apply, condExpMatrix_apply]; exact hω hp
  have h_zero_Q_on_P0 : ∀ j : Fin ℓ, ∀ᵐ ω ∂Q,
      P[indR(A j) | F] ω ≤ 0 → Q[indR(A j) | F] ω = 0 ∧ P[indR(A j) | F] ω = 0 := fun j ↦ by
    let E0 : Set Ω := {ω | P[indR(A j) | F] ω ≤ 0}
    have hE0_F : MeasurableSet[F] E0 :=
      measurableSet_le stronglyMeasurable_condExp.measurable measurable_const
    have hP_E0 := measure_inter_condExp_le_zero_eq_zero hFm₀ P (h.measurable_class j)
    have hAE0_sup : MeasurableSet[H ⊔ labelSigma A] (A j ∩ E0) :=
      ((le_sup_right : labelSigma A ≤ H ⊔ labelSigma A) _ (measurableSet_labelSigma_of_mem j)).inter
        ((le_sup_left : H ≤ H ⊔ labelSigma A) _ (hFH _ hE0_F))
    have hQ_E0 : Q (A j ∩ E0) = 0 := by
      rw [← trim_measurableSet_eq h.toIsClassificationSetting.sup_le hAE0_sup] at hP_E0 ⊢
      exact h.ac_sup hP_E0
    have hQ_int0 : ∫ ω in E0, Q[indR(A j) | F] ω ∂Q = 0 := by
      rw [setIntegral_condExp hFm₀ ((integrable_const (1 : ℝ)).indicator (h.measurable_class j))
        hE0_F, setIntegral_indicator (h.measurable_class j), setIntegral_const, smul_eq_mul,
        mul_one, Set.inter_comm E0 (A j), measureReal_def, hQ_E0, ENNReal.toReal_zero]
    have hP_nn_Q : 0 ≤ᵐ[Q] P[indR(A j) | F] := ae_prop_ac_transfer hFm₀ hac_F
      ((@stronglyMeasurable_const Ω ℝ F _ 0).measurableSet_le stronglyMeasurable_condExp)
      (condExp_indicator_bounds hFm₀ P (h.measurable_class j)).1
    filter_upwards [(ae_restrict_iff' (hFm₀ _ hE0_F)).1 ((integral_eq_zero_iff_of_nonneg_ae
        (ae_restrict_of_ae (condExp_indicator_bounds hFm₀ Q (h.measurable_class j)).1)
        integrable_condExp.integrableOn).1 hQ_int0), hP_nn_Q]
      with _ hq0 hpnn hle using ⟨hq0 hle, le_antisymm hle hpnn⟩
  have h_row_eq : ∀ i : Fin n, ∀ᵐ ω ∂Q,
      ∑ j : Fin ℓ, condExpMatrix P F A X ω i j * Q[indR(A j) | F] ω =
        ∑ j : Fin ℓ, condExpMatrix P F A X ω i j * P[indR(A j) | F] ω := fun i ↦ by
    let Y : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (X i ω)
    have hYm : Measurable[H] Y := (hXm i).ennreal_ofReal
    have h_q_term : ∀ j : Fin ℓ,
        (fun ω ↦ (Q[|A j])⁻[Y | F] ω * Q⁻[indE(A j) | F] ω) =ᵐ[Q]
          fun ω ↦ ENNReal.ofReal (condExpMatrix P F A X ω i j * Q[indR(A j) | F] ω) := fun j ↦ by
      have := h.isProbabilityMeasure_cond_source j; have := h.isProbabilityMeasure_cond_target j
      have hac_cond := ac_trim_of_le hFH h.sub_sigma (cond_trim_ac_of_sup_ac h j)
      have hX_cond_int : Integrable (X i) P[|A j] := (hXint i).integrableOn.integrable.smul_measure
        (ENNReal.inv_ne_top.2 (h.pos_source_ne_zero j))
      have hX_cond_nn : 0 ≤ᵐ[P[|A j]] X i := cond_absolutelyContinuous (hXnn i)
      have hP_cond_Q := ae_eq_ac hFm₀ hac_cond
        (condLExp_ofReal (μ := P[|A j]) F hX_cond_int hX_cond_nn)
        (measurable_condLExp F P[|A j] Y) stronglyMeasurable_condExp.measurable.ennreal_ofReal
      have hR_nn_cond : 0 ≤ᵐ[Q[|A j]] (P[|A j])[X i | F] := ae_prop_ac_transfer hFm₀ hac_cond
        ((@stronglyMeasurable_const Ω ℝ F _ 0).measurableSet_le stronglyMeasurable_condExp)
        (condExp_nonneg hX_cond_nn)
      have h_on_pos := ae_imp_of_ae_cond hFm₀ Q (h.measurable_class j)
        ((measurableSet_eq_fun (measurable_condLExp F Q[|A j] Y)
          stronglyMeasurable_condExp.measurable.ennreal_ofReal).inter
          ((@stronglyMeasurable_const Ω ℝ F _ 0).measurableSet_le stronglyMeasurable_condExp))
        ((((isSparseJointShift_iff_condLExp_eq hFH h).1 hSJS j Y hYm).trans hP_cond_Q).and
          hR_nn_cond)
      have hQ_ind_enn : Q⁻[indE(A j) | F] =ᵐ[Q] fun ω ↦ ENNReal.ofReal (Q[indR(A j) | F] ω) := by
        rw [indE_eq_ofReal]; exact condLExp_ofReal (μ := Q) F
          ((integrable_const (1 : ℝ)).indicator (h.measurable_class j))
          (Filter.Eventually.of_forall fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
      filter_upwards [hQ_ind_enn, (condExp_indicator_bounds hFm₀ Q (h.measurable_class j)).1,
        h_on_pos] with ω henn hnn hpos_imp
      by_cases hpos : 0 < Q[indR(A j) | F] ω
      · obtain ⟨heq, hRnn⟩ := hpos_imp hpos
        rw [heq, henn, ← ENNReal.ofReal_mul hRnn, condExpMatrix_apply]
      · simp [henn, le_antisymm (not_lt.1 hpos) hnn]
    have h_q_nn : ∀ j : Fin ℓ, ∀ᵐ ω ∂Q,
        0 ≤ condExpMatrix P F A X ω i j * Q[indR(A j) | F] ω := fun j ↦ by
      have hR_imp_Q : ∀ᵐ ω ∂Q, 0 < P[indR(A j) | F] ω → 0 ≤ condExpMatrix P F A X ω i j :=
        (ae_imp_of_ae_cond_ac hFm₀ hac_F (h.measurable_class j)
          ((@stronglyMeasurable_const Ω ℝ F _ 0).measurableSet_le stronglyMeasurable_condExp)
          (condExp_nonneg (cond_absolutelyContinuous (hXnn i)))).mono fun _ hω hp ↦ by
            rw [condExpMatrix_apply]; exact hω hp
      filter_upwards [hR_imp_Q, (condExp_indicator_bounds hFm₀ Q (h.measurable_class j)).1,
        h_zero_Q_on_P0 j] with ω hRω hqnn hz
      by_cases hp : 0 < P[indR(A j) | F] ω
      · exact mul_nonneg (hRω hp) hqnn
      · simp [(hz (not_lt.1 hp)).1]
    have hP_tot_Q := ae_eq_ac hFm₀ hac_F
      (condExp_total_law hFm₀ P h.measurable_class h.pairwise_disjoint h.iUnion_eq_univ (hXint i))
      stronglyMeasurable_condExp.measurable (Finset.measurable_sum Finset.univ fun _ _ ↦
        stronglyMeasurable_condExp.measurable.mul stronglyMeasurable_condExp.measurable)
    have hP_nn_Q : ∀ᵐ ω ∂Q, 0 ≤ P[X i | F] ω := ae_prop_ac_transfer hFm₀ hac_F
      ((@stronglyMeasurable_const Ω ℝ F _ 0).measurableSet_le stronglyMeasurable_condExp)
      (condExp_nonneg (hXnn i))
    filter_upwards [condLExp_eq_of_isCondDistInvariant h.sub_sigma h.ac_H hCDI hYm,
      condLExp_total_law hFm₀ Q h.measurable_class h.pairwise_disjoint h.iUnion_eq_univ Y,
      ae_all_iff.2 h_q_term, ae_all_iff.2 h_q_nn,
      ae_eq_ac hFm₀ hac_F (condLExp_ofReal (μ := P) F (hXint i) (hXnn i))
        (measurable_condLExp F P Y) stronglyMeasurable_condExp.measurable.ennreal_ofReal,
      hP_tot_Q, hP_nn_Q] with ω hcdi hqtot hqterm hqnn hpenn hptot hpnn
    have hLHS : Q⁻[Y | F] ω =
        ENNReal.ofReal (∑ j : Fin ℓ, condExpMatrix P F A X ω i j * Q[indR(A j) | F] ω) := by
      rw [hqtot, Finset.sum_congr rfl fun j _ ↦ hqterm j,
        ← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hqnn j]
    have hptot' : P[X i | F] ω =
        ∑ j : Fin ℓ, condExpMatrix P F A X ω i j * P[indR(A j) | F] ω := by
      simpa only [condExpMatrix_apply] using hptot
    exact (ENNReal.ofReal_eq_ofReal_iff (Finset.sum_nonneg fun j _ ↦ hqnn j) (hptot' ▸ hpnn)).1
      (hLHS.symm.trans (hcdi.trans (by rw [hpenn, hptot'])))
  have h_mat_vec : ∀ᵐ ω ∂Q, condExpMatrix P F A X ω *ᵥ (fun j ↦ Q[indR(A j) | F] ω) =
      condExpMatrix P F A X ω *ᵥ (fun j ↦ P[indR(A j) | F] ω) :=
    (ae_all_iff.2 h_row_eq).mono fun _ hω ↦ funext fun i ↦ by
      simpa [Matrix.mulVec, dotProduct] using hω i
  refine ⟨h_mat_vec, ?_⟩
  filter_upwards [h_mat_vec, ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦ h_bayes_entry i j,
    ae_all_iff.2 h_zero_Q_on_P0] with ω hmv hb hz
  ext i
  have h_side : ∀ v : Fin ℓ → ℝ, (∀ j, P[indR(A j) | F] ω ≤ 0 → v j = 0) →
      (condExpBayesMatrix P F A X ω *ᵥ v) i = (condExpMatrix P F A X ω *ᵥ v) i := fun v hv ↦ by
    simp only [Matrix.mulVec, dotProduct]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hp : 0 < P[indR(A j) | F] ω
    · rw [hb i j hp]
    · simp [hv j (not_lt.1 hp)]
  rw [h_side _ fun j hle ↦ (hz j hle).1, h_side _ fun j hle ↦ (hz j hle).2, hmv]
private lemma isCovariateShift_of_mulVec_rank {m₀ : MeasurableSpace Ω}
    {P Q : Measure[m₀] Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {F H : MeasurableSpace Ω} {ℓ : ℕ} {A : Fin ℓ → Set Ω}
    (h : IsAbsContSetting m₀ P Q H A) (hSJS : IsSparseJointShift P Q F H A)
    {R : Ω → Matrix (Fin ℓ) (Fin ℓ) ℝ} (hRm : Measurable[F] R)
    (hrank : P {ω | (R ω).rank = ℓ} = 1)
    (hmv : ∀ᵐ ω ∂Q, R ω *ᵥ (fun j ↦ Q[indR(A j) | F] ω) = R ω *ᵥ (fun j ↦ P[indR(A j) | F] ω)) :
    IsCovariateShift P Q H H A := by
  have hFH : F ≤ H := ((isSparseJointShift_def P Q F H A).1 hSJS).1
  have hFm₀ : F ≤ m₀ := hFH.trans h.sub_sigma
  have hrank_meas : MeasurableSet[F] {ω | (R ω).rank = ℓ} :=
    (measurable_matrix_rank.comp hRm) (measurableSet_singleton ℓ)
  refine hSJS.isCovariateShift_of_sub h ((isCovariateShift_iff_condExp_eq hFH h).2 fun j ↦ ?_)
  filter_upwards [ae_prop_ac_transfer hFm₀ (ac_trim_of_le hFH h.sub_sigma h.ac_H) hrank_meas
    (ae_iff.2 ((prob_compl_eq_zero_iff (hFm₀ _ hrank_meas)).2 hrank)), hmv] with ω hrk heq
  exact congr_fun (((Matrix.rank_eq_card_iff_mulVec_injective (R ω)).1 (by simpa using hrk)) heq) j
private lemma isCovariateShift_of_sjs_cdi_ae_nn {m₀ : MeasurableSpace Ω}
    {P Q : Measure[m₀] Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {F H : MeasurableSpace Ω} {ℓ : ℕ} {A : Fin ℓ → Set Ω}
    (h : IsAbsContSetting m₀ P Q H A) (hSJS : IsSparseJointShift P Q F H A)
    (hCDI : IsCondDistInvariant P Q F H) {X : Fin ℓ → Ω → ℝ}
    (hXm : ∀ i, Measurable[H] (X i)) (hXnn : ∀ i, 0 ≤ᵐ[P] X i) (hXint : ∀ i, Integrable (X i) P)
    (hrank : P {ω | (condExpMatrix P F A X ω).rank = ℓ} = 1) : IsCovariateShift P Q H H A :=
  isCovariateShift_of_mulVec_rank h hSJS (measurable_condExpMatrix P F A X) hrank
    (condExpMatrix_mulVec_ae_eq_of_sjs_cdi h hSJS hCDI hXm hXnn hXint).1

/-- Under full rank of `condExpMatrix P F A X`, `F`-SJS and `F`-conditional distribution
invariance imply `H`-covariate shift. -/
theorem isCovariateShift_of_isSparseJointShift_of_isCondDistInvariant {m₀ : MeasurableSpace Ω}
    {P Q : Measure[m₀] Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {F H : MeasurableSpace Ω} {ℓ : ℕ} {A : Fin ℓ → Set Ω}
    (h : IsAbsContSetting m₀ P Q H A) (hSJS : IsSparseJointShift P Q F H A)
    (hCDI : IsCondDistInvariant P Q F H) {X : Fin ℓ → Ω → ℝ}
    (hXm : ∀ i, Measurable[H] (X i)) (hXnn : ∀ i ω, 0 ≤ X i ω) (hXint : ∀ i, Integrable (X i) P)
    (hrank : P {ω | (condExpMatrix P F A X ω).rank = ℓ} = 1) : IsCovariateShift P Q H H A :=
  isCovariateShift_of_sjs_cdi_ae_nn h hSJS hCDI hXm
    (fun i ↦ Filter.Eventually.of_forall (hXnn i)) hXint hrank

/-- `condExpBayesMatrix` variant of `F`-SJS and `F`-CDI implying `H`-covariate shift under full
rank. -/
theorem isCovariateShift_of_isSparseJointShift_of_isCondDistInvariant_of_condExpBayesMatrix
    {m₀ : MeasurableSpace Ω} {P Q : Measure[m₀] Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {F H : MeasurableSpace Ω} {ℓ : ℕ} {A : Fin ℓ → Set Ω} (h : IsAbsContSetting m₀ P Q H A)
    (hSJS : IsSparseJointShift P Q F H A) (hCDI : IsCondDistInvariant P Q F H) {X : Fin ℓ → Ω → ℝ}
    (hXm : ∀ i, Measurable[H] (X i)) (hXnn : ∀ i ω, 0 ≤ X i ω) (hXint : ∀ i, Integrable (X i) P)
    (hrank : P {ω | (condExpBayesMatrix P F A X ω).rank = ℓ} = 1) : IsCovariateShift P Q H H A :=
  isCovariateShift_of_mulVec_rank h hSJS (measurable_condExpBayesMatrix P F A X) hrank
    (condExpMatrix_mulVec_ae_eq_of_sjs_cdi h hSJS hCDI hXm
      (fun i ↦ Filter.Eventually.of_forall (hXnn i)) hXint).2

/-- Joint feature-class conditional invariance: under `F`-CDI and
`H`-covariate shift, `Q[A_i ∩ s | F] =ᵐ[Q] P[A_i ∩ s | F]` for all `i` and `s ∈ H`. -/
theorem condExp_inter_eq_of_isCondDistInvariant_of_isCovariateShift {m₀ : MeasurableSpace Ω}
    {P Q : Measure[m₀] Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {F H : MeasurableSpace Ω} {ℓ : ℕ} {A : Fin ℓ → Set Ω}
    (h : IsAbsContSetting m₀ P Q H A) (hCDI : IsCondDistInvariant P Q F H)
    (hCSH : IsCovariateShift P Q H H A) (i : Fin ℓ) {s : Set Ω} (hs : MeasurableSet[H] s) :
    Q[(A i ∩ s).indicator (fun _ ↦ (1 : ℝ)) | F] =ᵐ[Q]
      P[(A i ∩ s).indicator (fun _ ↦ (1 : ℝ)) | F] := by
  have hFH : F ≤ H := ((isCondDistInvariant_def P Q F H).1 hCDI).1
  have hHm₀ : H ≤ m₀ := h.sub_sigma; have hFm₀ : F ≤ m₀ := hFH.trans hHm₀
  have hac_F : Q.trim hFm₀ ≪ P.trim hFm₀ := ac_trim_of_le hFH hHm₀ h.ac_H
  have hs₀ : MeasurableSet[m₀] s := hHm₀ s hs
  have hind_mul : indR(A i ∩ s) = indR(s) * indR(A i) := by
    ext ω; by_cases hA : ω ∈ A i <;> by_cases hS : ω ∈ s <;> simp [hA, hS]
  let Z : Ω → ℝ := fun ω ↦ indR(s) ω * P[indR(A i) | H] ω
  have hZm : Measurable[H] Z :=
    (measurable_const.indicator hs).mul stronglyMeasurable_condExp.measurable
  obtain ⟨hP_nn, hP_le1⟩ := condExp_indicator_bounds hHm₀ P (h.measurable_class i)
  have hZ_bds_P : ∀ᵐ ω ∂P, 0 ≤ Z ω ∧ Z ω ≤ 1 := (hP_nn.and hP_le1).mono fun ω ⟨hp0, hp1⟩ ↦
    ⟨mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω) hp0,
      by dsimp only [Z]; by_cases hω : ω ∈ s <;> simp [hω, hp1]⟩
  have hZ_bds_Q := ae_prop_ac_transfer hHm₀ h.ac_H
    (((@stronglyMeasurable_const Ω ℝ H _ 0).measurableSet_le hZm.stronglyMeasurable).inter
      (hZm.stronglyMeasurable.measurableSet_le (@stronglyMeasurable_const Ω ℝ H _ 1))) hZ_bds_P
  have hZ_int : ∀ (μ : Measure[m₀] Ω) [IsFiniteMeasure μ],
      (∀ᵐ ω ∂μ, 0 ≤ Z ω ∧ Z ω ≤ 1) → Integrable Z μ := fun μ _ hb ↦
    (MemLp.of_bound (p := 1) (hZm.mono hHm₀ le_rfl).stronglyMeasurable.aestronglyMeasurable 1
      (hb.mono fun _ ⟨h0, h1⟩ ↦ by rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1)).integrable
      le_rfl
  have h_pull : ∀ (μ : Measure[m₀] Ω) [IsFiniteMeasure μ],
      μ[indR(A i ∩ s) | H] =ᵐ[μ] fun ω ↦ indR(s) ω * μ[indR(A i) | H] ω := fun μ _ ↦
    hind_mul ▸ condExp_mul_of_stronglyMeasurable_left (stronglyMeasurable_const.indicator hs)
      (hind_mul ▸ ((integrable_const (1 : ℝ)).indicator ((h.measurable_class i).inter hs₀)))
      ((integrable_const (1 : ℝ)).indicator (h.measurable_class i))
  have hQ_H : Q[indR(A i ∩ s) | H] =ᵐ[Q] Z :=
    ((h_pull Q).and ((isCovariateShift_iff_condExp_eq le_rfl h).1 hCSH i)).mono
      fun ω ⟨hq, hcs⟩ ↦ hq.trans (congrArg (indR(s) ω * ·) hcs)
  exact ((condExp_condExp_of_le (μ := Q) hFH hHm₀).symm.trans (condExp_congr_ae hQ_H)).trans
    ((condExp_nonneg_eq_of_isCondDistInvariant hHm₀ h.ac_H hCDI hZm
      (hZ_bds_P.mono fun _ hω ↦ hω.1) (hZ_int P hZ_bds_P) (hZ_int Q hZ_bds_Q)).trans
      (ae_eq_ac hFm₀ hac_F ((condExp_congr_ae (h_pull P).symm).trans
        (condExp_condExp_of_le (μ := P) hFH hHm₀))
        stronglyMeasurable_condExp.measurable stronglyMeasurable_condExp.measurable))

/-- `F`-CDI and `H`-covariate shift imply `F`-SJS. -/
theorem isSparseJointShift_of_isCondDistInvariant_of_isCovariateShift {m₀ : MeasurableSpace Ω}
    {P Q : Measure[m₀] Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {F H : MeasurableSpace Ω} {ℓ : ℕ} {A : Fin ℓ → Set Ω} (h : IsAbsContSetting m₀ P Q H A)
    (hCDI : IsCondDistInvariant P Q F H) (hCSH : IsCovariateShift P Q H H A) :
    IsSparseJointShift P Q F H A := by
  have hFH : F ≤ H := ((isCondDistInvariant_def P Q F H).1 hCDI).1
  have hFm₀ : F ≤ m₀ := hFH.trans h.sub_sigma
  refine (isSparseJointShift_iff_cond_condExp_eq hFH h).2 fun i s hs ↦ ?_
  have hs₀ : MeasurableSet[m₀] s := h.sub_sigma s hs
  have h_univ_eq := condExp_inter_eq_of_isCondDistInvariant_of_isCovariateShift h hCDI hCSH i
    (@MeasurableSet.univ Ω H)
  rw [Set.inter_univ] at h_univ_eq
  have hP_div_Q := ae_eq_ac hFm₀ (ac_trim_of_le hFH h.sub_sigma (cond_trim_ac_of_sup_ac h i))
    (cond_condExp_ae_eq_div hFm₀ P (h.measurable_class i) (h.pos_source_ne_zero i)
      ((integrable_const (1 : ℝ)).indicator hs₀)) stronglyMeasurable_condExp.measurable
    (stronglyMeasurable_condExp.measurable.div stronglyMeasurable_condExp.measurable)
  filter_upwards [cond_condExp_ae_eq_div hFm₀ Q (h.measurable_class i) (h.pos_target_ne_zero i)
      ((integrable_const (1 : ℝ)).indicator hs₀), hP_div_Q,
    cond_absolutelyContinuous (s := A i)
      (condExp_inter_eq_of_isCondDistInvariant_of_isCovariateShift h hCDI hCSH i hs),
    cond_absolutelyContinuous (s := A i) h_univ_eq] with _ hqd hpd hi hu
  rw [hqd, hpd, Set.indicator_indicator (A i) s _, hi, hu]

/-- Under `P`-a.s. positive `H`-posteriors, `F`-SJS and `H`-covariate
shift imply `F`-CDI. -/
theorem isCondDistInvariant_of_isSparseJointShift_of_isCovariateShift {m₀ : MeasurableSpace Ω}
    {P Q : Measure[m₀] Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {F H : MeasurableSpace Ω} {ℓ : ℕ} {A : Fin ℓ → Set Ω} (h : IsAbsContSetting m₀ P Q H A)
    (hSJS : IsSparseJointShift P Q F H A) (hCSH : IsCovariateShift P Q H H A)
    (hpos : ∀ i : Fin ℓ, ∀ᵐ ω ∂P, 0 < P[(A i).indicator (fun _ ↦ (1 : ℝ)) | H] ω) :
    IsCondDistInvariant P Q F H := by
  have hFH : F ≤ H := ((isSparseJointShift_def P Q F H A).1 hSJS).1
  have hFm₀ : F ≤ m₀ := hFH.trans h.sub_sigma; have hac_F := ac_trim_of_le hFH h.sub_sigma h.ac_H
  have h_hence := condExp_indicator_eq_of_isSparseJointShift_of_isCovariateShift h hSJS hCSH hpos
  have hSJS_cond := (isSparseJointShift_iff_cond_condExp_eq hFH h).1 hSJS
  refine (isCondDistInvariant_iff_condExp_eq hFH h.sub_sigma hac_F).2 fun s hs ↦ ?_
  have hs₀ : MeasurableSet[m₀] s := h.sub_sigma s hs
  have hP_tot_Q := ae_eq_ac hFm₀ hac_F
    (condExp_total_law hFm₀ P h.measurable_class h.pairwise_disjoint h.iUnion_eq_univ
      ((integrable_const (1 : ℝ)).indicator hs₀))
    stronglyMeasurable_condExp.measurable (Finset.measurable_sum Finset.univ fun _ _ ↦
      stronglyMeasurable_condExp.measurable.mul stronglyMeasurable_condExp.measurable)
  have h_term : ∀ i : Fin ℓ,
      (fun ω ↦ (Q[|A i])[indR(s) | F] ω * Q[indR(A i) | F] ω) =ᵐ[Q]
        fun ω ↦ (P[|A i])[indR(s) | F] ω * P[indR(A i) | F] ω := fun i ↦ by
    filter_upwards [ae_imp_of_ae_cond hFm₀ Q (h.measurable_class i)
        (stronglyMeasurable_condExp.measurableSet_eq_fun stronglyMeasurable_condExp)
        (hSJS_cond i s hs),
      (condExp_indicator_bounds hFm₀ Q (h.measurable_class i)).1, h_hence i] with ω hpos_imp hnn hh
    by_cases hqpos : 0 < Q[indR(A i) | F] ω
    · rw [hpos_imp hqpos, hh]
    · rw [← hh, le_antisymm (not_lt.1 hqpos) hnn, mul_zero, mul_zero]
  filter_upwards [condExp_total_law hFm₀ Q h.measurable_class h.pairwise_disjoint h.iUnion_eq_univ
    ((integrable_const (1 : ℝ)).indicator hs₀), hP_tot_Q, ae_all_iff.2 h_term] with _ hqt hpt ht
  rw [hqt, hpt]; exact Finset.sum_congr rfl fun i _ ↦ ht i
end TriangleTheorem

section CounterexampleCovariateShiftNotSJS
variable {Ω : Type*}
/-- Constructive realization of covariate shift without SJS: for
`0 < P[A_0 | H] < 1` `P`-a.s. and `F ≤ H` not sufficient for `H` wrt `labelSigma A`,
`Qstar = P.withDensity (ofReal ∘ g)` with `g = 1 + (1 / 2) * (P[A_0 | H] - P[A_0 | F])`
satisfies `H`-covariate shift, fails `F`-covariate shift
(`Qstar[A_0 | F] =ᵐ[Qstar] P[A_0 | F] + (1 / 2) • Var[P[A_0 | H]; P | F]`), and fails `F`-SJS.
-/
theorem isCovariateShift_not_isSparseJointShift_withDensity {m₀ : MeasurableSpace Ω}
    {P Q₀ : Measure[m₀] Ω} [IsProbabilityMeasure P] {F H : MeasurableSpace Ω} (hFH : F ≤ H)
    {A : Fin 2 → Set Ω} (h : IsClassificationSetting m₀ P Q₀ H A)
    (hpos : ∀ᵐ ω ∂P, 0 < P[(A 0).indicator (fun _ ↦ (1 : ℝ)) | H] ω ∧
      P[(A 0).indicator (fun _ ↦ (1 : ℝ)) | H] ω < 1)
    (hnotsuff : ¬ IsStatSufficient P F H (labelSigma A)) :
    let g : Ω → ℝ := fun ω ↦ 1 + (1 / 2 : ℝ) *
      (P[(A 0).indicator (fun _ ↦ (1 : ℝ)) | H] ω - P[(A 0).indicator (fun _ ↦ (1 : ℝ)) | F] ω)
    let Qstar : Measure[m₀] Ω := P.withDensity (fun ω ↦ ENNReal.ofReal (g ω))
    IsProbabilityMeasure Qstar ∧ Qstar ≪ P ∧ IsAbsContSetting m₀ P Qstar H A ∧
      (Qstar[(A 0).indicator (fun _ ↦ (1 : ℝ)) | F] =ᵐ[Qstar]
        P[(A 0).indicator (fun _ ↦ (1 : ℝ)) | F] +
          (1 / 2 : ℝ) • Var[P[(A 0).indicator (fun _ ↦ (1 : ℝ)) | H]; P | F]) ∧
      IsCovariateShift P Qstar H H A ∧ ¬ IsCovariateShift P Qstar F H A ∧
      ¬ IsSparseJointShift P Qstar F H A := by
  intro g Qstar
  have hHm₀ : H ≤ m₀ := h.sub_sigma; have hFm₀ : F ≤ m₀ := hFH.trans hHm₀
  have := sigmaFinite_trim hFm₀ P; have := sigmaFinite_trim hHm₀ P
  let X0 : Ω → ℝ := P[indR(A 0) | H]; let p0 : Ω → ℝ := P[indR(A 0) | F]
  have hg_meas_H : Measurable[H] g := measurable_const.add (measurable_const.mul
    (stronglyMeasurable_condExp.measurable.sub (stronglyMeasurable_condExp.mono hFH).measurable))
  have hg_meas : Measurable[m₀] g := hg_meas_H.mono hHm₀ le_rfl
  obtain ⟨hX0_nn, hX0_le1⟩ := condExp_indicator_bounds hHm₀ P (h.measurable_class 0)
  obtain ⟨hp0_nn, hp0_le1⟩ := condExp_indicator_bounds hFm₀ P (h.measurable_class 0)
  have hg_bounds : ∀ᵐ ω ∂P, (1 / 2 : ℝ) ≤ g ω ∧ g ω ≤ 3 / 2 := by
    filter_upwards [hX0_nn, hX0_le1, hp0_nn, hp0_le1] with ω hx0 hx1 hp0 hp1
    have hx0' : 0 ≤ X0 ω := hx0; have hx1' : X0 ω ≤ 1 := hx1
    have hp0' : 0 ≤ p0 ω := hp0; have hp1' : p0 ω ≤ 1 := hp1
    change (1 / 2 : ℝ) ≤ 1 + (1 / 2 : ℝ) * (X0 ω - p0 ω) ∧
      1 + (1 / 2 : ℝ) * (X0 ω - p0 ω) ≤ 3 / 2; constructor <;> linarith
  have hg_nn : 0 ≤ᵐ[P] g := hg_bounds.mono fun ω ⟨h1, _⟩ ↦ by change 0 ≤ g ω; linarith
  have hdiff_int : Integrable (fun ω ↦ X0 ω - p0 ω) P := integrable_condExp.sub integrable_condExp
  have hg_int : Integrable g P := (integrable_const (1 : ℝ)).add (hdiff_int.const_mul (1 / 2 : ℝ))
  have hp0_tower : P[X0 | F] =ᵐ[P] p0 := condExp_condExp_of_le hFH hHm₀
  have h_int_g : ∫ ω, g ω ∂P = 1 := by
    have h_diff0 : ∫ ω, (X0 ω - p0 ω) ∂P = 0 := by
      rw [integral_sub integrable_condExp integrable_condExp,
        integral_condExp hHm₀, integral_condExp hFm₀, sub_self]
    change ∫ ω, (1 + (1 / 2 : ℝ) * (X0 ω - p0 ω)) ∂P = 1
    rw [integral_add (integrable_const (1 : ℝ)) (hdiff_int.const_mul (1 / 2 : ℝ)),
      integral_const, probReal_univ, one_smul, integral_const_mul, h_diff0, mul_zero, add_zero]
  have hProbQstar : IsProbabilityMeasure Qstar := ⟨by
    change P.withDensity (fun ω ↦ ENNReal.ofReal (g ω)) Set.univ = 1
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hg_int hg_nn, h_int_g, ENNReal.ofReal_one]⟩
  have hac_QP : Qstar ≪ P := withDensity_absolutelyContinuous P _
  have hac_PQ : P ≪ Qstar := fun s hQs ↦ by
    obtain ⟨t, hst, htm, ht0⟩ := @exists_measurable_superset_of_null Ω m₀ Qstar s hQs
    rw [withDensity_apply _ htm] at ht0
    have h_bound : ENNReal.ofReal (1 / 2 : ℝ) * P t ≤ 0 := (setLIntegral_const t _).symm.trans_le
      ((lintegral_mono_ae ((ae_restrict_of_ae hg_bounds).mono fun _ ⟨h1, _⟩ ↦
        ENNReal.ofReal_le_ofReal h1)).trans_eq ht0)
    exact measure_mono_null hst ((mul_eq_zero.1 (le_antisymm h_bound bot_le)).resolve_left
      (ENNReal.ofReal_pos.2 (by norm_num : (0 : ℝ) < 1 / 2)).ne')
  have hAbs : IsAbsContSetting m₀ P Qstar H A :=
    { h with pos_target := fun i ↦ pos_iff_ne_zero.2 fun h0 ↦ h.pos_source_ne_zero i (hac_PQ h0)
             ac_sup := hac_QP.trim h.sup_le }
  have hCSH : IsCovariateShift P Qstar H H A :=
    (isCovariateShift_iff_condExp_eq le_rfl hAbs).2 fun i ↦
      (exists_condExp_density_iff_condExp_eq hHm₀ hac_QP).1
        ⟨fun ω ↦ ENNReal.ofReal (g ω), hg_meas_H.ennreal_ofReal, rfl⟩ (A i) (h.measurable_class i)
  have hX0_L2 : MemLp X0 2 P := memLp_condExp_indicator hHm₀ P (h.measurable_class 0) 2
  have hp0_L2 : MemLp p0 2 P := memLp_condExp_indicator hFm₀ P (h.measurable_class 0) 2
  have htoReal_g : (fun y ↦ (ENNReal.ofReal (g y)).toReal) =ᵐ[P] g :=
    hg_nn.mono fun _ hnn ↦ ENNReal.toReal_ofReal hnn
  have hg_condF : P[g | F] =ᵐ[P] fun _ ↦ (1 : ℝ) := by
    have h4 : P[p0 | F] = p0 := condExp_of_stronglyMeasurable hFm₀ stronglyMeasurable_condExp
      integrable_condExp
    filter_upwards [condExp_add (μ := P) (integrable_const (1 : ℝ))
        (hdiff_int.const_mul (1 / 2 : ℝ)) F, condExp_smul (μ := P) (1 / 2 : ℝ) (X0 - p0) F,
      condExp_sub (μ := P) (f := X0) (g := p0) integrable_condExp integrable_condExp F,
      hp0_tower] with ω ha hsm hsb htw
    have h1' : P[g | F] ω = P[fun _ ↦ (1 : ℝ) | F] ω + P[(1 / 2 : ℝ) • (X0 - p0) | F] ω := ha
    rw [h1', condExp_const (μ := P) hFm₀ (1 : ℝ), hsm]
    simp only [Pi.smul_apply, smul_eq_mul, hsb, Pi.sub_apply, h4, htw, sub_self, mul_zero, add_zero]
  have h_num_F : P[fun y ↦ g y * indR(A 0) y | F] =ᵐ[P] p0 + (1 / 2 : ℝ) • Var[X0; P | F] := by
    have hg_ind_int : Integrable (fun y ↦ g y * indR(A 0) y) P :=
      (hg_int.indicator (h.measurable_class 0)).congr
        (Filter.Eventually.of_forall fun y ↦ (congr_fun (mul_indR (A 0) g) y).symm)
    have h_stepH := condExp_mul_of_stronglyMeasurable_left (m := H) (μ := P)
      hg_meas_H.stronglyMeasurable hg_ind_int ((integrable_const (1 : ℝ)).indicator
        (h.measurable_class 0))
    have hX0_sq_int : Integrable (X0 ^ 2) P := hX0_L2.integrable_sq
    have hp0X0_int : Integrable (p0 * X0) P := hp0_L2.integrable_mul hX0_L2
    have h_alg : (fun y ↦ g y * X0 y) = X0 + (1 / 2 : ℝ) • (X0 ^ 2 - p0 * X0) := by
      ext y; simp only [g, X0, p0, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.pow_apply,
        Pi.mul_apply, smul_eq_mul]; ring
    have hp0X0_ce : P[p0 * X0 | F] =ᵐ[P] p0 ^ 2 := by
      filter_upwards [condExp_mul_of_stronglyMeasurable_left
        (stronglyMeasurable_condExp (m := F) (μ := P)) hp0X0_int integrable_condExp,
        hp0_tower] with y hmul htw
      rw [hmul]; dsimp only [Pi.mul_apply, Pi.pow_apply, p0]; rw [htw, sq]
    filter_upwards [(condExp_condExp_of_le (μ := P) (f := fun y ↦ g y * indR(A 0) y)
        hFH hHm₀).symm, condExp_congr_ae (m := F) (h_stepH.trans (Filter.EventuallyEq.of_eq h_alg)),
      condExp_add (μ := P) (f := X0) (g := (1 / 2 : ℝ) • (X0 ^ 2 - p0 * X0))
        integrable_condExp ((hX0_sq_int.sub hp0X0_int).smul (1 / 2 : ℝ)) F,
      condExp_smul (μ := P) (1 / 2 : ℝ) (X0 ^ 2 - p0 * X0) F,
      condExp_sub (μ := P) hX0_sq_int hp0X0_int F, hp0_tower, hp0X0_ce,
      condVar_ae_eq_condExp_sq_sub_sq_condExp hFm₀ hX0_L2] with y htw1 hcg ha hsm hsub htw hp2 hv
    calc P[fun y ↦ g y * indR(A 0) y | F] y
      _ = P[X0 + (1 / 2 : ℝ) • (X0 ^ 2 - p0 * X0) | F] y := htw1.trans hcg
      _ = P[X0 | F] y + (1 / 2 : ℝ) * (P[X0 ^ 2 | F] y - P[p0 * X0 | F] y) := by
          rw [ha, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul, hsub, Pi.sub_apply]
      _ = (p0 + (1 / 2 : ℝ) • Var[X0; P | F]) y := by
          dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          have hv' : Var[X0; P | F] y = P[X0 ^ 2 | F] y - (P[X0 | F] y) ^ 2 := hv
          have hp2' : P[p0 * X0 | F] y = (p0 y) ^ 2 := hp2
          rw [htw] at hv' ⊢; rw [hp2', hv']
  have hQstar_condF : Qstar[indR(A 0) | F] =ᵐ[Qstar] p0 + (1 / 2 : ℝ) • Var[X0; P | F] := by
    filter_upwards [MeasureTheory.condExp_withDensity_eq_div (μ := P)
        (w := fun ω ↦ ENNReal.ofReal (g ω)) (f := indR(A 0)) hFm₀
        hg_meas.ennreal_ofReal.aemeasurable
        ((integrable_const (1 : ℝ)).indicator (h.measurable_class 0)),
      hac_QP.ae_eq ((condExp_congr_ae (htoReal_g.mono fun y hy ↦
        congrArg (· * indR(A 0) y) hy)).trans h_num_F),
      hac_QP.ae_eq ((condExp_congr_ae htoReal_g).trans hg_condF)] with ω hdiv hn hd
    change Qstar[indR(A 0) | F] ω = (p0 + (1 / 2 : ℝ) • Var[X0; P | F]) ω
    rw [hdiv, hn, hd, div_one]
  have hsumH : (fun ω ↦ X0 ω + P[indR(A 1) | H] ω) =ᵐ[P] fun _ ↦ (1 : ℝ) := by
    simpa [Fin.sum_univ_two, X0] using condExp_partition_sum_ae_eq_one hHm₀ P
      h.measurable_class h.pairwise_disjoint h.iUnion_eq_univ
  have hnotCSF : ¬ IsCovariateShift P Qstar F H A := fun hCSF ↦ by
    have hvar0_P : Var[X0; P | F] =ᵐ[P] 0 := hac_PQ.ae_eq
      ((((isCovariateShift_iff_condExp_eq hFH hAbs).1 hCSF 0).and hQstar_condF).mono
        fun ω ⟨heq, hvf⟩ ↦ by
          simp only [p0, X0, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at heq hvf ⊢
          linarith)
    have hprob_lt1 : P {ω | X0 ω = p0 ω} < 1 := lt_of_le_of_ne prob_le_one fun h1 ↦ hnotsuff <| by
      have hae0 : X0 =ᵐ[P] p0 := ae_iff.2 ((prob_compl_eq_zero_iff (hHm₀ _
        (stronglyMeasurable_condExp.measurableSet_eq_fun
          (stronglyMeasurable_condExp.mono hFH)))).2 h1)
      have hsumF : (fun ω ↦ p0 ω + P[indR(A 1) | F] ω) =ᵐ[P] fun _ ↦ (1 : ℝ) := by
        simpa [Fin.sum_univ_two, p0] using condExp_partition_sum_ae_eq_one hFm₀ P
          h.measurable_class h.pairwise_disjoint h.iUnion_eq_univ
      refine (isStatSufficient_labelSigma_iff P h.measurable_class
        h.pairwise_disjoint h.iUnion_eq_univ).2 ⟨hFH, fun i ↦ ?_⟩
      fin_cases i
      · exact hae0
      · change P[indR(A 1) | H] =ᵐ[P] P[indR(A 1) | F]
        filter_upwards [hae0, hsumH, hsumF] with _ h0 hsH hsF; linarith
    have hrk_pos := (prob_condExpBayesMatrix_rank_eq_two_pos_iff hFH hHm₀ P h.measurable_class
      h.pairwise_disjoint h.iUnion_eq_univ).2 hprob_lt1
    have hrk_eq_var : P {ω | (condExpBayesMatrix P F A (fun i ↦ P[indR(A i) | H]) ω).rank = 2} =
        P {ω | 0 < Var[X0; P | F] ω} := measure_congr
      (condExpBayesMatrix_rank_eq_two_ae_iff_condVar_pos hFH hHm₀ P h.measurable_class
        h.pairwise_disjoint h.iUnion_eq_univ)
    rw [hrk_eq_var] at hrk_pos
    exact hrk_pos.ne' (measure_mono_null (fun _ hlt ↦ hlt.ne') hvar0_P)
  have hpos_all : ∀ i : Fin 2, ∀ᵐ ω ∂P, 0 < P[indR(A i) | H] ω := fun i ↦ by
    fin_cases i
    · exact hpos.mono fun _ hω ↦ hω.1
    · change ∀ᵐ ω ∂P, 0 < P[indR(A 1) | H] ω
      filter_upwards [hpos, hsumH] with ω ⟨_, hlt1⟩ hs; have : X0 ω < 1 := hlt1; linarith
  exact ⟨hProbQstar, hac_QP, hAbs, hQstar_condF, hCSH, hnotCSF, fun hSJS ↦ hnotCSF
    (isCovariateShift_sub_of_isSparseJointShift_of_isCovariateShift hAbs hSJS hCSH hpos_all)⟩

/-- Existential realization of covariate shift without SJS: covariate
shift does not imply sparse joint shift when `F ≤ H` is not sufficient for `H` with respect to
`labelSigma A`. -/
theorem exists_isCovariateShift_not_isSparseJointShift {m₀ : MeasurableSpace Ω}
    {P Q₀ : Measure[m₀] Ω} [IsProbabilityMeasure P] {F H : MeasurableSpace Ω} (hFH : F ≤ H)
    {A : Fin 2 → Set Ω} (h : IsClassificationSetting m₀ P Q₀ H A)
    (hpos : ∀ᵐ ω ∂P, 0 < P[(A 0).indicator (fun _ ↦ (1 : ℝ)) | H] ω ∧
      P[(A 0).indicator (fun _ ↦ (1 : ℝ)) | H] ω < 1)
    (hnotsuff : ¬ IsStatSufficient P F H (labelSigma A)) :
    ∃ Qstar : Measure[m₀] Ω, IsProbabilityMeasure Qstar ∧ Qstar ≪ P ∧
      IsAbsContSetting m₀ P Qstar H A ∧ IsCovariateShift P Qstar H H A ∧
      ¬ IsCovariateShift P Qstar F H A ∧ ¬ IsSparseJointShift P Qstar F H A := by
  obtain ⟨h1, h2, h3, _, h5, h6, h7⟩ :=
    isCovariateShift_not_isSparseJointShift_withDensity hFH h hpos hnotsuff
  exact ⟨_, h1, h2, h3, h5, h6, h7⟩
end CounterexampleCovariateShiftNotSJS

section CounterexampleCDINotSJS
variable {Ω : Type*}
private lemma not_isCovariateShift_of_sq_posterior {m₀ : MeasurableSpace Ω}
    {P Q : Measure[m₀] Ω} [IsFiniteMeasure P] [IsFiniteMeasure Q] {H : MeasurableSpace Ω}
    {A : Fin 2 → Set Ω} (h : IsAbsContSetting m₀ P Q H A)
    (hsq : Q[indR(A 0) | H] =ᵐ[Q] fun ω ↦ (P[indR(A 0) | H] ω) ^ 2)
    (hQpos : 0 < Q {ω | 0 < P[indR(A 0) | H] ω ∧ P[indR(A 0) | H] ω < 1}) :
    ¬ IsCovariateShift P Q H H A := fun hCSH ↦ by
  have heq : (fun ω ↦ (P[indR(A 0) | H] ω) ^ 2) =ᵐ[Q] P[indR(A 0) | H] :=
    hsq.symm.trans ((isCovariateShift_iff_condExp_eq le_rfl h).1 hCSH 0)
  have hsub : {ω | 0 < P[indR(A 0) | H] ω ∧ P[indR(A 0) | H] ω < 1} ⊆
      {ω | ¬ (P[indR(A 0) | H] ω) ^ 2 = P[indR(A 0) | H] ω} := fun ω ⟨h0, h1⟩ hsq_eq ↦ by
    have hlt : (P[indR(A 0) | H] ω) ^ 2 < P[indR(A 0) | H] ω := by nlinarith
    exact hlt.ne hsq_eq
  exact hQpos.ne' (measure_mono_null hsub (ae_iff.1 heq))

/-- Sharp positive variant of conditional distribution invariance without SJS: if `P` and `Q`
satisfy `F`-CDI, `Q[A_0 | H] =ᵐ[Q] (P[A_0 | H])^2`, and
`{0 < Var[P[A_0 | H]; P | F] ∧ 0 < P[A_0 | H] < 1}` has positive `Q`-measure, then neither
`H`-covariate shift nor `F`-SJS holds. -/
theorem not_isSparseJointShift_of_sq_posterior_of_condVar_pos {m₀ : MeasurableSpace Ω}
    {P Q : Measure[m₀] Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {F H : MeasurableSpace Ω} {A : Fin 2 → Set Ω} (h : IsAbsContSetting m₀ P Q H A)
    (hCDI : IsCondDistInvariant P Q F H) (hsq : Q[(A 0).indicator (fun _ ↦ (1 : ℝ)) | H] =ᵐ[Q]
      fun ω ↦ (P[(A 0).indicator (fun _ ↦ (1 : ℝ)) | H] ω) ^ 2)
    (hQpos : 0 < Q {ω | 0 < Var[P[(A 0).indicator (fun _ ↦ (1 : ℝ)) | H]; P | F] ω ∧
      0 < P[(A 0).indicator (fun _ ↦ (1 : ℝ)) | H] ω ∧
      P[(A 0).indicator (fun _ ↦ (1 : ℝ)) | H] ω < 1}) :
    ¬ IsCovariateShift P Q H H A ∧ ¬ IsSparseJointShift P Q F H A := by
  refine ⟨not_isCovariateShift_of_sq_posterior h hsq
    (hQpos.trans_le (measure_mono fun _ hω ↦ hω.2)), fun hSJS ↦ ?_⟩
  have hFH : F ≤ H := ((isCondDistInvariant_def P Q F H).1 hCDI).1
  have hFm₀ : F ≤ m₀ := hFH.trans h.sub_sigma; have hac_F := ac_trim_of_le hFH h.sub_sigma h.ac_H
  let X : Fin 2 → Ω → ℝ := fun i ↦ P[indR(A i) | H]
  have hXm : ∀ i, Measurable[H] (X i) := fun _ ↦ stronglyMeasurable_condExp.measurable
  have hXint : ∀ i, Integrable (X i) P := fun _ ↦ integrable_condExp
  have hmv := (condExpMatrix_mulVec_ae_eq_of_sjs_cdi h hSJS hCDI hXm
    (fun i ↦ (condExp_indicator_bounds h.sub_sigma P (h.measurable_class i)).1) hXint).2
  have hA1_m : MeasurableSet[F] {ω | (condExpBayesMatrix P F A X ω).rank = 2} :=
    (measurable_matrix_rank.comp (measurable_condExpBayesMatrix P F A X))
      (measurableSet_singleton 2)
  have hA2_m : MeasurableSet[F] {ω | 0 < Var[X 0; P | F] ω} :=
    measurableSet_lt measurable_const stronglyMeasurable_condVar.measurable
  have hrk_imp_Q : ∀ᵐ ω ∂Q, 0 < Var[X 0; P | F] ω → (condExpBayesMatrix P F A X ω).rank = 2 :=
    (ae_prop_ac_transfer hFm₀ hac_F (hA2_m.compl.union hA1_m)
      ((condExpBayesMatrix_rank_eq_two_ae_iff_condVar_pos hFH h.sub_sigma P h.measurable_class
        h.pairwise_disjoint h.iUnion_eq_univ).mono fun _ hω ↦
          Classical.or_iff_not_imp_left.2 fun hnv ↦ hω.2 (not_not.1 hnv))).mono
      fun _ hω hv ↦ hω.resolve_left (not_not.2 hv)
  have hbad : ∀ᵐ ω ∂Q, ¬(0 < Var[X 0; P | F] ω ∧ 0 < X 0 ω ∧ X 0 ω < 1) := by
    filter_upwards [hrk_imp_Q, hmv, ae_posterior_eq_of_sub_posterior_eq h hSJS, hsq] with
      ω hrk hvec hpost hsqω ⟨hv, hp0, hp1⟩
    have hinj := (Matrix.rank_eq_card_iff_mulVec_injective (condExpBayesMatrix P F A X ω)).1
      (by simpa using hrk hv)
    have hlt : (X 0 ω) ^ 2 < X 0 ω := by nlinarith
    exact hlt.ne (hsqω.symm.trans (hpost (fun j ↦ congr_fun (hinj hvec) j) 0))
  exact hQpos.ne' (measure_mono_null (fun _ hω ↦ not_not.2 hω) (ae_iff.1 hbad))

/-- Full-rank corollary excluding covariate shift and SJS under squared-posterior CDI. -/
theorem not_isSparseJointShift_of_sq_posterior_of_rank_eq_two {m₀ : MeasurableSpace Ω}
    {P Q : Measure[m₀] Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {F H : MeasurableSpace Ω} {A : Fin 2 → Set Ω} (h : IsAbsContSetting m₀ P Q H A)
    (hCDI : IsCondDistInvariant P Q F H) (hsq : Q[(A 0).indicator (fun _ ↦ (1 : ℝ)) | H] =ᵐ[Q]
      fun ω ↦ (P[(A 0).indicator (fun _ ↦ (1 : ℝ)) | H] ω) ^ 2)
    {X : Fin 2 → Ω → ℝ} (hXm : ∀ i, Measurable[H] (X i)) (hXnn : ∀ i ω, 0 ≤ X i ω)
    (hXint : ∀ i, Integrable (X i) P) (hrank : P {ω | (condExpMatrix P F A X ω).rank = 2} = 1)
    (hQpos : 0 < Q {ω | 0 < P[(A 0).indicator (fun _ ↦ (1 : ℝ)) | H] ω ∧
      P[(A 0).indicator (fun _ ↦ (1 : ℝ)) | H] ω < 1}) :
    ¬ IsCovariateShift P Q H H A ∧ ¬ IsSparseJointShift P Q F H A := by
  have hnotCSH := not_isCovariateShift_of_sq_posterior h hsq hQpos
  exact ⟨hnotCSH, fun hSJS ↦ hnotCSH
    (isCovariateShift_of_isSparseJointShift_of_isCondDistInvariant h hSJS hCDI
      hXm hXnn hXint hrank)⟩

/-- Posterior-matrix specialization excluding covariate shift and SJS under squared-posterior
CDI. -/
theorem not_isSparseJointShift_of_sq_posterior_of_posterior_rank_eq_two {m₀ : MeasurableSpace Ω}
    {P Q : Measure[m₀] Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {F H : MeasurableSpace Ω} {A : Fin 2 → Set Ω} (h : IsAbsContSetting m₀ P Q H A)
    (hCDI : IsCondDistInvariant P Q F H) (hsq : Q[(A 0).indicator (fun _ ↦ (1 : ℝ)) | H] =ᵐ[Q]
      fun ω ↦ (P[(A 0).indicator (fun _ ↦ (1 : ℝ)) | H] ω) ^ 2)
    (hrank : P {ω | (condExpMatrix P F A
      (fun i ↦ P[(A i).indicator (fun _ ↦ (1 : ℝ)) | H]) ω).rank = 2} = 1)
    (hQpos : 0 < Q {ω | 0 < P[(A 0).indicator (fun _ ↦ (1 : ℝ)) | H] ω ∧
      P[(A 0).indicator (fun _ ↦ (1 : ℝ)) | H] ω < 1}) :
    ¬ IsCovariateShift P Q H H A ∧ ¬ IsSparseJointShift P Q F H A := by
  have hnotCSH := not_isCovariateShift_of_sq_posterior h hsq hQpos
  let X : Fin 2 → Ω → ℝ := fun i ↦ P[indR(A i) | H]
  have hXm : ∀ i, Measurable[H] (X i) := fun _ ↦ stronglyMeasurable_condExp.measurable
  have hXint : ∀ i, Integrable (X i) P := fun _ ↦ integrable_condExp
  exact ⟨hnotCSH, fun hSJS ↦ hnotCSH (isCovariateShift_of_sjs_cdi_ae_nn h hSJS hCDI hXm
    (fun i ↦ (condExp_indicator_bounds h.sub_sigma P (h.measurable_class i)).1) hXint hrank)⟩
end CounterexampleCDINotSJS
end Papers.arxiv_2303_16971
