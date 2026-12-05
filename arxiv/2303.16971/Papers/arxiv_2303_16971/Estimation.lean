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

public import Papers.arxiv_2303_16971.Characterization
public import Mathlib.InformationTheory.KullbackLeibler.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.LebesgueBochner
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio
import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference
import TauCeti.MeasureTheory.Function.ConditionalLExpectation
import PaperLib.InformationTheory.KullbackLeibler.ConditionalPinsker
import PaperLib.InformationTheory.KullbackLeibler.SubSigma

/-!
# Density Families and KL-Divergence Estimation of Sparse Joint Shift

Formalizes the Section 5 estimation theory for sparse joint shift (SJS) from Dirk Tasche,
*Sparse joint shift in multinomial classification* (`arXiv:2303.16971v1`): the marginal feature
density families `S(F)` and `S(F, H')`, conditional-expectation marginalization of trimmed
densities, the common-dominating-measure Kullback–Leibler divergence formulas, the constrained
log-likelihood maximization objective (SEES-c), exact recovery on `H` and coarse feature
sub-`σ`-algebras `H'` when the target satisfies `F`-SJS, and the SEES-d coarsening pitfall
under `H' = Φ(F)` when `hhat ∉ S(F)` (Remark 5.2).

## Main declarations

* `Papers.arxiv_2303_16971.sjsDensityFamily`, `sjsSubalgebraDensityFamily`, and
  `sjsDensityFamily_subalgebra_eq`: feature-density families `S(F)` and
  `S(F, H')`.
* `Papers.arxiv_2303_16971.rnDeriv_trim_toReal_eq_sum_condExp`,
  `eq_sum_condExp_of_mem_sjsDensityFamily`, `eq_sum_condExp_of_mem_sjsSubalgebraDensityFamily`,
  and `condExp_rnDeriv_trim_eq`: marginal densities.
* `Papers.arxiv_2303_16971.not_absolutelyContinuous_iff_exists_measurableSet_zero_pos`,
  `klDiv_eq_top_of_exists_measurableSet_zero_pos`, `integral_mul_log_div_eq_integral_withDensity`,
  `llr_eq_log_div_of_withDensity`, `klDiv_of_withDensity_eq`, and
  `klDiv_eq_zero_iff_ae_eq_of_withDensity`: Definition 5.1 bridge theorems.
* `Papers.arxiv_2303_16971.klDiv_sjs_eq_sub_integral_log`, `sjsMixtureDensity`,
  `integral_phi_cond_eq`, `integral_sum_phi_cond_eq_integral_sjsMixture`,
  `integral_sum_phi_mul_condExp_eq_one`, `isProbabilityMeasure_withDensity_sjsMixtureDensity`,
  `integral_log_sjsMixture_le`, and `klDiv_min_zero_of_isSparseJointShift`: KL objective
  (`\label{eq:KLopt}`, Section 5.3).
* `Papers.arxiv_2303_16971.klDiv_trim_subalgebra_le`,
  `klDiv_sjsSubalgebraDensityFamily_eq_zero_of_isSparseJointShift`,
  `klDiv_sjsSubalgebraDensityFamily_self_eq_zero`, `pos_klDiv_sjsDensityFamily_of_trim_ne`,
  `pos_klDiv_sjsDensityFamily_of_not_ae_eq`, and `le_klDiv_trim_of_sum_abs_measureReal_sub`:
  KL contraction under sub-`σ`-algebra coarsening, zero-KL collapse in `S(F, F)` when
  `hhat ∉ S(F)`, and partition Pinsker lower bound (Section 5.3, Remark 5.2).

## Source correspondence

* `SparseJointShift.tex` (`arXiv:2303.16971v1`): Section 5
  (`\label{se:how}`, Remark 5.2,
  lines 1037–1283).

## Typographical and notation notes

Equations `\label{eq:SF}` (line 1061) and `\label{eq:SFH}` (line 1211) of `arXiv:2303.16971v1`
print `d P|H / d Q|H` and `d P|H' / d Q|H'` respectively, whereas Eq. `\label{eq:Hdens}`, Eq.
`\label{eq:hprime}`, and the rest of Section 5 use `d Q|H / d P|H` and `d Q|H' / d P|H'`;
`sjsDensityFamily` and `sjsSubalgebraDensityFamily` formalize the intended target-over-source
Radon–Nikodym derivatives `(Q.trim _).rnDeriv (P.trim _)`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal Function

namespace Papers.arxiv_2303_16971

section DensityFamilies

variable {Ω : Type*}

private lemma trim_withDensity_of_measurable' {m m₀ : MeasurableSpace Ω}
    (hm : m ≤ m₀) (μ : Measure[m₀] Ω) {g : Ω → ℝ≥0∞} (hg : Measurable[m] g) :
    (μ.withDensity g).trim hm = (μ.trim hm).withDensity g := by
  refine @Measure.ext Ω m _ _ fun s hs ↦ ?_
  rw [trim_measurableSet_eq hm hs, @withDensity_apply Ω m₀ μ g s (hm s hs),
    @withDensity_apply Ω m (μ.trim hm) g s hs, setLIntegral_trim hm hg hs]

private lemma condExp_indicator_one_nonneg {m m₀ : MeasurableSpace Ω}
    (μ : Measure[m₀] Ω) (s : Set Ω) : 0 ≤ᵐ[μ] μ[s.indicator (fun _ ↦ (1 : ℝ)) | m] :=
  condExp_nonneg (Filter.Eventually.of_forall fun ω ↦
    Set.indicator_nonneg (fun _ _ ↦ (zero_le_one : (0 : ℝ) ≤ 1)) ω)

private lemma condLExp_indicator_one_eq_ofReal {m m₀ : MeasurableSpace Ω}
    (hm : m ≤ m₀) (μ : Measure[m₀] Ω) [IsFiniteMeasure μ] {s : Set Ω} (hs : MeasurableSet[m₀] s) :
    μ⁻[s.indicator (fun _ ↦ (1 : ℝ≥0∞)) | m] =ᵐ[μ]
      fun ω ↦ ENNReal.ofReal (μ[s.indicator (fun _ ↦ (1 : ℝ)) | m] ω) := by
  have : @SigmaFinite Ω m (μ.trim hm) :=
    @IsFiniteMeasure.toSigmaFinite Ω m _ (isFiniteMeasure_trim hm)
  rw [show s.indicator (fun _ ↦ (1 : ℝ≥0∞)) =
      fun ω ↦ ENNReal.ofReal (s.indicator (fun _ ↦ (1 : ℝ)) ω) by
    ext ω; by_cases hω : ω ∈ s <;> simp [hω]]
  exact condLExp_ofReal m ((integrable_const (1 : ℝ)).indicator hs)
    (Filter.Eventually.of_forall fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)

/-- Monotonicity of `IsAbsContSetting` under coarsening the feature `σ`-algebra `H' ≤ H`. -/
lemma IsAbsContSetting.mono_subalgebra {m₀ : MeasurableSpace Ω}
    {P Q : Measure[m₀] Ω} {H' H : MeasurableSpace Ω} {ℓ : ℕ} {A : Fin ℓ → Set Ω}
    (h : IsAbsContSetting m₀ P Q H A) (hH'H : H' ≤ H) : IsAbsContSetting m₀ P Q H' A :=
  { two_le := h.two_le, sub_sigma := hH'H.trans h.sub_sigma, measurable_class := h.measurable_class,
    iUnion_eq_univ := h.iUnion_eq_univ, pairwise_disjoint := h.pairwise_disjoint,
    pos_source := h.pos_source, pos_target := h.pos_target,
    not_measurable_class := fun i hm' ↦ h.not_measurable_class i (hH'H _ hm'),
    ac_sup := ac_trim_of_le (sup_le_sup_right hH'H (labelSigma A))
      h.toIsClassificationSetting.sup_le h.ac_sup }

/-- Family `S(F)` of `H`-trimmed Radon–Nikodym densities `d(Q|_H) / d(P|_H)`
for target distributions `Q` related to `P` through `(F, H)`-SJS under `IsAbsContSetting`. -/
noncomputable def sjsDensityFamily {m₀ : MeasurableSpace Ω} (P : Measure[m₀] Ω)
    (F H : MeasurableSpace Ω) (hH : H ≤ m₀) {ℓ : ℕ} (A : Fin ℓ → Set Ω) : Set (Ω → ℝ≥0∞) :=
  {hQ | ∃ Q : Measure[m₀] Ω, IsProbabilityMeasure Q ∧ IsAbsContSetting m₀ P Q H A ∧
    IsSparseJointShift P Q F H A ∧ hQ = (Q.trim hH).rnDeriv (P.trim hH)}

lemma sjsDensityFamily_def {m₀ : MeasurableSpace Ω} (P : Measure[m₀] Ω)
    (F H : MeasurableSpace Ω) (hH : H ≤ m₀) {ℓ : ℕ} (A : Fin ℓ → Set Ω) :
    sjsDensityFamily P F H hH A = {hQ | ∃ Q : Measure[m₀] Ω, IsProbabilityMeasure Q ∧
      IsAbsContSetting m₀ P Q H A ∧ IsSparseJointShift P Q F H A ∧
      hQ = (Q.trim hH).rnDeriv (P.trim hH)} := by rfl

@[simp] lemma mem_sjsDensityFamily_iff {m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω}
    {F H : MeasurableSpace Ω} {hH : H ≤ m₀} {ℓ : ℕ} {A : Fin ℓ → Set Ω} {hQ : Ω → ℝ≥0∞} :
    hQ ∈ sjsDensityFamily P F H hH A ↔ ∃ Q : Measure[m₀] Ω, IsProbabilityMeasure Q ∧
      IsAbsContSetting m₀ P Q H A ∧ IsSparseJointShift P Q F H A ∧
      hQ = (Q.trim hH).rnDeriv (P.trim hH) := by rfl

/-- Sub-`σ`-algebra density family `S(F, H')` of `H'`-trimmed Radon–Nikodym
densities `d(Q|_H') / d(P|_H')` under `IsAbsContSetting m₀ P Q H A` and `(F, H')`-SJS. -/
noncomputable def sjsSubalgebraDensityFamily {m₀ : MeasurableSpace Ω} (P : Measure[m₀] Ω)
    (F H' H : MeasurableSpace Ω) (hH' : H' ≤ m₀) {ℓ : ℕ} (A : Fin ℓ → Set Ω) : Set (Ω → ℝ≥0∞) :=
  {hQ | ∃ Q : Measure[m₀] Ω, IsProbabilityMeasure Q ∧ IsAbsContSetting m₀ P Q H A ∧
    IsSparseJointShift P Q F H' A ∧ hQ = (Q.trim hH').rnDeriv (P.trim hH')}

lemma sjsSubalgebraDensityFamily_def {m₀ : MeasurableSpace Ω} (P : Measure[m₀] Ω)
    (F H' H : MeasurableSpace Ω) (hH' : H' ≤ m₀) {ℓ : ℕ} (A : Fin ℓ → Set Ω) :
    sjsSubalgebraDensityFamily P F H' H hH' A = {hQ | ∃ Q : Measure[m₀] Ω,
      IsProbabilityMeasure Q ∧ IsAbsContSetting m₀ P Q H A ∧ IsSparseJointShift P Q F H' A ∧
      hQ = (Q.trim hH').rnDeriv (P.trim hH')} := by rfl

@[simp] lemma mem_sjsSubalgebraDensityFamily_iff {m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω}
    {F H' H : MeasurableSpace Ω} {hH' : H' ≤ m₀} {ℓ : ℕ} {A : Fin ℓ → Set Ω} {hQ : Ω → ℝ≥0∞} :
    hQ ∈ sjsSubalgebraDensityFamily P F H' H hH' A ↔ ∃ Q : Measure[m₀] Ω,
      IsProbabilityMeasure Q ∧ IsAbsContSetting m₀ P Q H A ∧ IsSparseJointShift P Q F H' A ∧
      hQ = (Q.trim hH').rnDeriv (P.trim hH') := by rfl

@[simp] lemma sjsSubalgebraDensityFamily_self {m₀ : MeasurableSpace Ω} (P : Measure[m₀] Ω)
    (F H : MeasurableSpace Ω) (hH : H ≤ m₀) {ℓ : ℕ} (A : Fin ℓ → Set Ω) :
    sjsSubalgebraDensityFamily P F H H hH A = sjsDensityFamily P F H hH A := by rfl

/-- When `F ≤ H' ≤ H ≤ m₀` and class events are not observable in `H`, `S(F, H')` coincides with
`sjsDensityFamily P F H' (hH'H.trans hH) A`. -/
theorem sjsDensityFamily_subalgebra_eq {m₀ : MeasurableSpace Ω}
    {P : Measure[m₀] Ω} [IsProbabilityMeasure P]
    {F H' H : MeasurableSpace Ω} (hFH' : F ≤ H') (hH'H : H' ≤ H) (hH : H ≤ m₀)
    {ℓ : ℕ} {A : Fin ℓ → Set Ω} (hnot : ∀ i, ¬ MeasurableSet[H] (A i)) :
    sjsSubalgebraDensityFamily P F H' H (hH'H.trans hH) A =
      sjsDensityFamily P F H' (hH'H.trans hH) A := by
  let hH' : H' ≤ m₀ := hH'H.trans hH
  ext hQ; simp only [mem_sjsSubalgebraDensityFamily_iff, mem_sjsDensityFamily_iff]
  refine ⟨fun ⟨Q, hQp, hac, hSJS, hhQ⟩ ↦ ⟨Q, hQp, hac.mono_subalgebra hH'H, hSJS, hhQ⟩, ?_⟩
  rintro ⟨Q', hQ'prob, hac', hSJS', rfl⟩
  choose f hfm hfd' using (isSparseJointShift_iff_exists_cond_density hFH' hac').1 hSJS'
  let fbar : Ω → ℝ≥0∞ :=
    fun ω ↦ ∑ i, (A i).indicator (fun ω' ↦ f i ω' * (Q' (A i) / P (A i))) ω
  have hfbar_mFA : Measurable[F ⊔ labelSigma A] fbar := Finset.measurable_sum Finset.univ fun i _ ↦
    ((hfm i).mul_const _ |>.mono le_sup_left le_rfl).indicator
      ((le_sup_right : labelSigma A ≤ F ⊔ labelSigma A) _ (measurableSet_labelSigma_of_mem i))
  have hHA_m₀ : H ⊔ labelSigma A ≤ m₀ := sup_le hH (labelSigma_le hac'.measurable_class)
  have hH'A_m₀ : H' ⊔ labelSigma A ≤ m₀ := hac'.toIsClassificationSetting.sup_le
  let Q : Measure[m₀] Ω := P.withDensity fbar
  have hQ_trim_H'A : Q.trim hH'A_m₀ = Q'.trim hH'A_m₀ := by
    rw [trim_withDensity_of_measurable' hH'A_m₀ P
        (hfbar_mFA.mono (sup_le_sup_right hFH' (labelSigma A)) le_rfl),
      withDensity_sup_labelSigma_of_isSparseJointShift hFH' hac'.toIsClassificationSetting hfm hfd']
  have hQprob : IsProbabilityMeasure Q := ⟨by
    rw [← trim_measurableSet_eq hH'A_m₀ (@MeasurableSet.univ Ω (H' ⊔ labelSigma A)), hQ_trim_H'A,
      trim_measurableSet_eq hH'A_m₀ (@MeasurableSet.univ Ω (H' ⊔ labelSigma A)), measure_univ]⟩
  have hQ_Ai : ∀ i, Q (A i) = Q' (A i) := fun i ↦ by
    have hAi : MeasurableSet[H' ⊔ labelSigma A] (A i) :=
      (le_sup_right : labelSigma A ≤ H' ⊔ labelSigma A) _ (measurableSet_labelSigma_of_mem i)
    rw [← trim_measurableSet_eq hH'A_m₀ hAi, hQ_trim_H'A, trim_measurableSet_eq hH'A_m₀ hAi]
  have hQ_dens_HA : Q.trim hHA_m₀ = (P.trim hHA_m₀).withDensity fbar :=
    trim_withDensity_of_measurable' hHA_m₀ P
      (hfbar_mFA.mono (sup_le_sup_right (hFH'.trans hH'H) (labelSigma A)) le_rfl)
  have hac_H : IsAbsContSetting m₀ P Q H A :=
    { two_le := hac'.two_le, sub_sigma := hH, measurable_class := hac'.measurable_class,
      iUnion_eq_univ := hac'.iUnion_eq_univ, pairwise_disjoint := hac'.pairwise_disjoint,
      pos_source := hac'.pos_source, pos_target := fun i ↦ (hQ_Ai i).symm ▸ hac'.pos_target i,
      not_measurable_class := hnot, ac_sup := hQ_dens_HA ▸ withDensity_absolutelyContinuous _ _ }
  have hSJS_H : IsSparseJointShift P Q F H A :=
    (isSparseJointShift_iff_exists_sup_density (hFH'.trans hH'H) hac_H).2
      ⟨fbar, hfbar_mFA, hQ_dens_HA⟩
  have hQ_trim_H' : Q.trim hH' = Q'.trim hH' := by
    rw [← trim_trim (μ := Q) (hm₁₂ := (le_sup_left : H' ≤ H' ⊔ labelSigma A)) (hm₂ := hH'A_m₀),
      hQ_trim_H'A, trim_trim]
  exact ⟨Q, hQprob, hac_H, hSJS_H.mono_subalgebra hFH' hH'H,
    congrArg (fun ν ↦ ν.rnDeriv (P.trim hH')) hQ_trim_H'.symm⟩

/-- Marginal feature density representation on any intermediate `σ`-algebra
`F ≤ G ≤ H`. -/
theorem rnDeriv_trim_toReal_eq_sum_condExp {m₀ : MeasurableSpace Ω}
    {P Q : Measure[m₀] Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {F G H : MeasurableSpace Ω} (hFG : F ≤ G) (hGH : G ≤ H)
    {ℓ : ℕ} {A : Fin ℓ → Set Ω} (h : IsAbsContSetting m₀ P Q H A)
    {f : Fin ℓ → Ω → ℝ≥0∞} (hfm : ∀ i, Measurable[F] (f i))
    (hfd : ∀ i, (Q[|A i]).trim h.sub_sigma = ((P[|A i]).trim h.sub_sigma).withDensity (f i)) :
    let hG : G ≤ m₀ := hGH.trans h.sub_sigma
    (fun ω ↦ ((Q.trim hG).rnDeriv (P.trim hG) ω).toReal) =ᵐ[P]
      fun ω ↦ ∑ i, (f i ω).toReal * ((Q (A i)).toReal / (P (A i)).toReal) *
        P[(A i).indicator (fun _ ↦ (1 : ℝ)) | G] ω := by
  intro hG
  have hfd_G : ∀ i, (Q[|A i]).trim hG = ((P[|A i]).trim hG).withDensity (f i) := fun i ↦ by
    rw [← trim_trim (hm₁₂ := hGH) (hm₂ := h.sub_sigma), hfd i,
      trim_withDensity_of_measurable' hGH ((P[|A i]).trim h.sub_sigma) ((hfm i).mono hFG le_rfl),
      trim_trim (hm₁₂ := hGH) (hm₂ := h.sub_sigma)]
  let g_enn : Ω → ℝ≥0∞ :=
    fun ω ↦ ∑ i, f i ω * (Q (A i) / P (A i)) * P⁻[(A i).indicator (fun _ ↦ (1 : ℝ≥0∞)) | G] ω
  have hg_meas : Measurable[G] g_enn := Finset.measurable_sum Finset.univ fun i _ ↦
    (((hfm i).mono hFG le_rfl).mul_const _).mul (measurable_condLExp G P _)
  have : @SigmaFinite Ω G (P.trim hG) :=
    @IsFiniteMeasure.toSigmaFinite Ω G _ (isFiniteMeasure_trim hG)
  have hrn_trim : (Q.trim hG).rnDeriv (P.trim hG) =ᵐ[P.trim hG] g_enn := by
    rw [withDensity_subSigma_of_cond hGH h.toIsClassificationSetting
      (fun i ↦ (hfm i).mono hFG le_rfl) hfd_G]
    exact @Measure.rnDeriv_withDensity Ω G (P.trim hG) _ _ hg_meas
  have htop_P : ∀ᵐ ω ∂P, g_enn ω ≠ ∞ := ae_of_ae_trim hG <| by
    filter_upwards [hrn_trim, Measure.rnDeriv_ne_top (Q.trim hG) (P.trim hG)] with ω heq hnt
    rwa [heq] at hnt
  filter_upwards [ae_eq_of_ae_eq_trim hrn_trim, htop_P,
    ae_all_iff.2 fun i ↦ condLExp_indicator_one_eq_ofReal hG P (h.measurable_class i),
    ae_all_iff.2 fun i ↦ condExp_indicator_one_nonneg P (A i)] with ω hrn htop hind hnn
  rw [hrn]
  have h_term_nt : ∀ i ∈ (Finset.univ : Finset (Fin ℓ)),
      f i ω * (Q (A i) / P (A i)) * P⁻[(A i).indicator (fun _ ↦ (1 : ℝ≥0∞)) | G] ω ≠ ∞ :=
    fun i _ ↦ ne_top_of_le_ne_top htop (Finset.single_le_sum
      (f := fun j ↦ f j ω * (Q (A j) / P (A j)) *
        P⁻[(A j).indicator (fun _ ↦ (1 : ℝ≥0∞)) | G] ω)
      (fun _ _ ↦ bot_le) (Finset.mem_univ i))
  rw [ENNReal.toReal_sum h_term_nt]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hc_pos : Q (A i) / P (A i) ≠ 0 := ENNReal.div_eq_inv_mul.symm ▸
    mul_ne_zero (ENNReal.inv_ne_zero.2 (measure_ne_top P (A i))) (h.pos_target_ne_zero i)
  by_cases hf_top : f i ω = ∞
  · have hp0 : P⁻[(A i).indicator (fun _ ↦ (1 : ℝ≥0∞)) | G] ω = 0 := by
      by_contra hpne
      exact h_term_nt i (Finset.mem_univ i)
        (by rw [hf_top, ENNReal.top_mul hc_pos, ENNReal.top_mul hpne])
    simp [hf_top, hp0, le_antisymm (ENNReal.ofReal_eq_zero.1 (by rw [← hind i, hp0])) (hnn i)]
  · rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_div, hind i,
      ENNReal.toReal_ofReal (hnn i)]

/-- Representation `\label{eq:Hdens}` for any density `hQ ∈ S(F)`. -/
theorem eq_sum_condExp_of_mem_sjsDensityFamily {m₀ : MeasurableSpace Ω}
    {P : Measure[m₀] Ω} [IsProbabilityMeasure P]
    {F H : MeasurableSpace Ω} {hH : H ≤ m₀} {ℓ : ℕ} {A : Fin ℓ → Set Ω}
    {hQ : Ω → ℝ≥0∞} (hhQ : hQ ∈ sjsDensityFamily P F H hH A) :
    ∃ (Q : Measure[m₀] Ω) (_ : IsProbabilityMeasure Q) (_ : IsAbsContSetting m₀ P Q H A)
      (f : Fin ℓ → Ω → ℝ≥0∞), (∀ i, Measurable[F] (f i)) ∧
      (∀ i, (Q[|A i]).trim hH = ((P[|A i]).trim hH).withDensity (f i)) ∧
      (fun ω ↦ (hQ ω).toReal) =ᵐ[P]
        fun ω ↦ ∑ i, (f i ω).toReal * ((Q (A i)).toReal / (P (A i)).toReal) *
          P[(A i).indicator (fun _ ↦ (1 : ℝ)) | H] ω := by
  rcases hhQ with ⟨Q, hQprob, hac, hSJS, rfl⟩
  have hFH : F ≤ H := (isSparseJointShift_def P Q F H A).1 hSJS |>.1
  choose f hfm hfd using (isSparseJointShift_iff_exists_cond_density hFH hac).1 hSJS
  exact ⟨Q, hQprob, hac, f, hfm, hfd, rnDeriv_trim_toReal_eq_sum_condExp hFH le_rfl hac hfm hfd⟩

/-- Sub-`σ`-algebra counterpart of `\label{eq:Hdens}` for any `hQ ∈ S(F, H')` with `H' ≤ H`. -/
theorem eq_sum_condExp_of_mem_sjsSubalgebraDensityFamily {m₀ : MeasurableSpace Ω}
    {P : Measure[m₀] Ω} [IsProbabilityMeasure P]
    {F H' H : MeasurableSpace Ω} (hH'H : H' ≤ H) {hH' : H' ≤ m₀}
    {ℓ : ℕ} {A : Fin ℓ → Set Ω} {hQ : Ω → ℝ≥0∞}
    (hhQ : hQ ∈ sjsSubalgebraDensityFamily P F H' H hH' A) :
    ∃ (Q : Measure[m₀] Ω) (_ : IsProbabilityMeasure Q) (_ : IsAbsContSetting m₀ P Q H A)
      (f : Fin ℓ → Ω → ℝ≥0∞), (∀ i, Measurable[F] (f i)) ∧
      (∀ i, (Q[|A i]).trim hH' = ((P[|A i]).trim hH').withDensity (f i)) ∧
      (fun ω ↦ (hQ ω).toReal) =ᵐ[P]
        fun ω ↦ ∑ i, (f i ω).toReal * ((Q (A i)).toReal / (P (A i)).toReal) *
          P[(A i).indicator (fun _ ↦ (1 : ℝ)) | H'] ω := by
  rcases hhQ with ⟨Q, hQprob, hac, hSJS, rfl⟩
  have hFH' : F ≤ H' := (isSparseJointShift_def P Q F H' A).1 hSJS |>.1
  have hac' : IsAbsContSetting m₀ P Q H' A := hac.mono_subalgebra hH'H
  choose f hfm hfd using (isSparseJointShift_iff_exists_cond_density hFH' hac').1 hSJS
  exact ⟨Q, hQprob, hac, f, hfm, hfd, rnDeriv_trim_toReal_eq_sum_condExp hFH' le_rfl hac' hfm hfd⟩

/-- Sub-`σ`-algebra density conditional-expectation formula. -/
theorem condExp_rnDeriv_trim_eq {m₀ : MeasurableSpace Ω}
    {P Qhat : Measure[m₀] Ω} [IsFiniteMeasure P] [IsFiniteMeasure Qhat]
    {H' H : MeasurableSpace Ω} (hH'H : H' ≤ H) (hH : H ≤ m₀) (hac : Qhat.trim hH ≪ P.trim hH) :
    P[fun ω ↦ ((Qhat.trim hH).rnDeriv (P.trim hH) ω).toReal | H'] =ᵐ[P]
      fun ω ↦ ((Qhat.trim (hH'H.trans hH)).rnDeriv (P.trim (hH'H.trans hH)) ω).toReal := by
  simpa only [InformationTheory.trimDensity_def] using
    InformationTheory.condExp_trimDensity hH'H hH hac

end DensityFamilies

section KLDivergenceBridge

variable {Ω : Type*}

private lemma ae_withDensity_lt_top {mM : MeasurableSpace Ω} {μ π : Measure[mM] Ω}
    [IsFiniteMeasure π] {p : Ω → ℝ≥0∞} (hp : Measurable[mM] p) (hπ : π = μ.withDensity p) :
    ∀ᵐ ω ∂μ, p ω < ∞ :=
  ae_lt_top hp <| by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hπ]
    exact measure_ne_top π Set.univ

/-- Failure of absolute continuity `¬ π ≪ κ` iff `∃ M, MeasurableSet M ∧ κ M = 0 ∧ 0 < π M`. -/
theorem not_absolutelyContinuous_iff_exists_measurableSet_zero_pos {mM : MeasurableSpace Ω}
    {π κ : Measure[mM] Ω} :
    ¬ π ≪ κ ↔ ∃ M : Set Ω, MeasurableSet[mM] M ∧ κ M = 0 ∧ 0 < π M := by
  refine ⟨fun hnot ↦ ?_, fun ⟨M, _, hκM, hπM⟩ hac ↦ hπM.ne' (hac hκM)⟩
  rw [Measure.AbsolutelyContinuous] at hnot; push Not at hnot
  obtain ⟨s, hκs, hπs⟩ := hnot
  obtain ⟨M, hsM, hMm, hκM⟩ := exists_measurable_superset_of_null hκs
  exact ⟨M, hMm, hκM, (pos_iff_ne_zero.2 hπs).trans_le (measure_mono hsM)⟩

/-- When `κ M = 0 < π M` for some measurable event `M`, `klDiv π κ = ∞`. -/
theorem klDiv_eq_top_of_exists_measurableSet_zero_pos {mM : MeasurableSpace Ω}
    {π κ : Measure[mM] Ω} (h : ∃ M : Set Ω, MeasurableSet[mM] M ∧ κ M = 0 ∧ 0 < π M) :
    klDiv π κ = ∞ :=
  klDiv_of_not_ac (not_absolutelyContinuous_iff_exists_measurableSet_zero_pos.2 h)

/-- Dominating-measure change-of-variables formula `∫ p log(p/q) dμ = E_π[log(p/q)]` for KL
divergence, with `0 * log(0 / x) = 0`. -/
theorem integral_mul_log_div_eq_integral_withDensity {mM : MeasurableSpace Ω}
    {μ π : Measure[mM] Ω} [IsFiniteMeasure π] {p : Ω → ℝ≥0∞} (hp : Measurable[mM] p)
    (hπ : π = μ.withDensity p) (q : Ω → ℝ≥0∞) :
    (∀ x : ℝ, (0 : ℝ) * Real.log (0 / x) = 0) ∧
      ∫ ω, (p ω).toReal * Real.log ((p ω).toReal / (q ω).toReal) ∂μ =
        ∫ ω, Real.log ((p ω).toReal / (q ω).toReal) ∂π := by
  refine ⟨fun _ ↦ by simp, ?_⟩
  rw [hπ, integral_withDensity_eq_integral_toReal_smul hp (ae_withDensity_lt_top hp hπ)]
  simp only [smul_eq_mul]

/-- Under `π = μ.withDensity p`, `κ = μ.withDensity q`, and `π ≪ κ`, `llr π κ` agrees `π`-a.s.
with `log(p.toReal / q.toReal)`. -/
theorem llr_eq_log_div_of_withDensity {mM : MeasurableSpace Ω}
    {μ π κ : Measure[mM] Ω} [SigmaFinite μ] [IsFiniteMeasure π] [IsFiniteMeasure κ]
    {p q : Ω → ℝ≥0∞} (hp : Measurable[mM] p) (hq : Measurable[mM] q)
    (hπ : π = μ.withDensity p) (hκ : κ = μ.withDensity q) (hπκ : π ≪ κ) :
    llr π κ =ᵐ[π] fun ω ↦ Real.log ((p ω).toReal / (q ω).toReal) := by
  have hπμ : π ≪ μ := hπ ▸ withDensity_absolutelyContinuous μ p
  have ae_ne : ∀ {r : Ω → ℝ≥0∞} (hr : Measurable[mM] r), ∀ᵐ ω ∂μ.withDensity r, r ω ≠ 0 :=
    fun {r} hr ↦ by
      rw [ae_iff, show {a | ¬r a ≠ 0} = r ⁻¹' {0} by ext; simp,
        withDensity_apply _ (hr (measurableSet_singleton 0))]
      exact (setLIntegral_congr_fun (hr (measurableSet_singleton 0)) fun _ hω ↦ hω).trans
        lintegral_zero
  filter_upwards [TauCeti.llr_add_llr hπκ hπμ,
    hπμ.ae_le (hπ ▸ Measure.rnDeriv_withDensity μ hp),
    hπμ.ae_le (hκ ▸ Measure.rnDeriv_withDensity μ hq),
    hπμ.ae_le (ae_withDensity_lt_top hp hπ), hπμ.ae_le (ae_withDensity_lt_top hq hκ),
    hπ ▸ ae_ne hp, hπκ.ae_le (hκ ▸ ae_ne hq)] with ω hchain hpω hqω hpt hqt hp0 hq0
  rw [eq_sub_of_add_eq hchain]; simp only [llr_def, hpω, hqω]
  exact (Real.log_div (ENNReal.toReal_ne_zero.2 ⟨hp0, hpt.ne⟩)
    (ENNReal.toReal_ne_zero.2 ⟨hq0, hqt.ne⟩)).symm

/-- Bridge theorem connecting `InformationTheory.klDiv` to KL divergence for
probability measures `π = μ.withDensity p` and `κ = μ.withDensity q`. -/
theorem klDiv_of_withDensity_eq {mM : MeasurableSpace Ω}
    {μ π κ : Measure[mM] Ω} [SigmaFinite μ] [IsProbabilityMeasure π] [IsProbabilityMeasure κ]
    {p q : Ω → ℝ≥0∞} (hp : Measurable[mM] p) (hq : Measurable[mM] q)
    (hπ : π = μ.withDensity p) (hκ : κ = μ.withDensity q) (hπκ : π ≪ κ)
    (hint : Integrable (fun ω ↦ Real.log ((p ω).toReal / (q ω).toReal)) π) :
    klDiv π κ ≠ ∞ ∧ 0 ≤ (klDiv π κ).toReal ∧
      klDiv π κ = ENNReal.ofReal (∫ ω, Real.log ((p ω).toReal / (q ω).toReal) ∂π) ∧
      (klDiv π κ).toReal = ∫ ω, (p ω).toReal * Real.log ((p ω).toReal / (q ω).toReal) ∂μ ∧
      (klDiv π κ).toReal = ∫ ω, Real.log ((p ω).toReal / (q ω).toReal) ∂π := by
  have hllr_eq := llr_eq_log_div_of_withDensity hp hq hπ hκ hπκ
  have hint_llr : Integrable (llr π κ) π := (integrable_congr hllr_eq).2 hint
  have h_int_eq : ∫ ω, llr π κ ω ∂π = ∫ ω, Real.log ((p ω).toReal / (q ω).toReal) ∂π :=
    integral_congr_ae hllr_eq
  have hkl_eq : klDiv π κ = ENNReal.ofReal (∫ ω, Real.log ((p ω).toReal / (q ω).toReal) ∂π) := by
    rw [klDiv_of_ac_of_integrable hπκ hint_llr, probReal_univ, probReal_univ, add_sub_cancel_right,
      h_int_eq]
  have htoReal : (klDiv π κ).toReal = ∫ ω, Real.log ((p ω).toReal / (q ω).toReal) ∂π := by
    rw [toReal_klDiv hπκ hint_llr, probReal_univ, probReal_univ, add_sub_cancel_right, h_int_eq]
  exact ⟨klDiv_ne_top hπκ hint_llr, ENNReal.toReal_nonneg, hkl_eq,
    htoReal.trans (integral_mul_log_div_eq_integral_withDensity hp hπ q).2.symm, htoReal⟩

/-- Zero-divergence characterization for KL divergence: for probability measures
`π = μ.withDensity p` and `κ = μ.withDensity q`, `klDiv π κ = 0` iff `π = κ`, iff `p =ᵐ[π] q`, iff
`p.toReal =ᵐ[π] q.toReal`. -/
theorem klDiv_eq_zero_iff_ae_eq_of_withDensity {mM : MeasurableSpace Ω}
    {μ π κ : Measure[mM] Ω} [SigmaFinite μ] [IsProbabilityMeasure π] [IsProbabilityMeasure κ]
    {p q : Ω → ℝ≥0∞} (hp : Measurable[mM] p) (hq : Measurable[mM] q)
    (hπ : π = μ.withDensity p) (hκ : κ = μ.withDensity q) :
    (klDiv π κ = 0 ↔ π = κ) ∧ (klDiv π κ = 0 ↔ p =ᵐ[π] q) ∧
      (klDiv π κ = 0 ↔ (fun ω ↦ (p ω).toReal) =ᵐ[π] (fun ω ↦ (q ω).toReal)) := by
  have hπμ : π ≪ μ := hπ ▸ withDensity_absolutelyContinuous μ p
  have hp_univ : ∫⁻ ω, p ω ∂μ = 1 := by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hπ, measure_univ]
  have hq_univ : ∫⁻ ω, q ω ∂μ = 1 := by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hκ, measure_univ]
  have hpq_iff_eq : π = κ ↔ p =ᵐ[π] q := by
    refine ⟨fun h_eq ↦ hπμ.ae_le ((withDensity_eq_iff_of_sigmaFinite hp.aemeasurable
      hq.aemeasurable).1 (hπ.symm.trans (h_eq.trans hκ))), fun hae_π ↦ ?_⟩
    let E : Set Ω := {ω | p ω < q ω} ∪ {ω | q ω < p ω}
    have hEm : MeasurableSet[mM] E := (measurableSet_lt hp hq).union (measurableSet_lt hq hp)
    have hE_eq : E = {ω | p ω ≠ q ω} := by
      ext ω; exact (@ne_iff_lt_or_gt ℝ≥0∞ _ (p ω) (q ω)).symm
    have hπE : ∫⁻ ω in E, p ω ∂μ = 0 := by rw [← withDensity_apply _ hEm, ← hπ, hE_eq]; exact hae_π
    have hp_le_q : p ≤ᵐ[μ] q := by
      filter_upwards [(ae_restrict_iff' hEm).1 ((lintegral_eq_zero_iff hp).1 hπE)] with ω hω
      by_cases heq : p ω = q ω
      · exact heq.le
      · rw [hω (hE_eq.symm ▸ heq)]; exact bot_le
    rw [hπ, hκ]
    exact withDensity_congr_ae (ae_eq_of_ae_le_of_lintegral_le hp_le_q (by simp [hp_univ])
      hq.aemeasurable (by simp [hp_univ, hq_univ]))
  have hpq_toReal_iff : p =ᵐ[π] q ↔ (fun ω ↦ (p ω).toReal) =ᵐ[π] (fun ω ↦ (q ω).toReal) :=
    ⟨fun h ↦ h.mono fun _ hω ↦ congrArg ENNReal.toReal hω, fun h ↦ by
      filter_upwards [h, hπμ.ae_le (ae_withDensity_lt_top hp hπ),
        hπμ.ae_le (ae_withDensity_lt_top hq hκ)] with _ hω hpt hqt
      exact (ENNReal.toReal_eq_toReal_iff' hpt.ne hqt.ne).1 hω⟩
  exact ⟨klDiv_eq_zero_iff, klDiv_eq_zero_iff.trans hpq_iff_eq,
    klDiv_eq_zero_iff.trans (hpq_iff_eq.trans hpq_toReal_iff)⟩

end KLDivergenceBridge

section KLMinimization

variable {Ω : Type*}

private lemma ae_nonneg_trim_of_measurable {m m₀ : MeasurableSpace Ω}
    (hm : m ≤ m₀) {μ : Measure[m₀] Ω} {g : Ω → ℝ} (hg : Measurable[m] g)
    (hnn : ∀ᵐ ω ∂μ, 0 ≤ g ω) : ∀ᵐ ω ∂μ.trim hm, 0 ≤ g ω := by
  have hm_set : MeasurableSet[m] {ω | ¬ 0 ≤ g ω} :=
    ((@stronglyMeasurable_const Ω ℝ m _ 0).measurableSet_le hg.stronglyMeasurable).compl
  rw [ae_iff, trim_measurableSet_eq hm hm_set]; exact ae_iff.1 hnn

private lemma klDiv_trim_log_sub_aux {m₀ : MeasurableSpace Ω}
    {P Qhat : Measure[m₀] Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Qhat]
    {H : MeasurableSpace Ω} (hH : H ≤ m₀) {π : Measure[H] Ω}
    (hπ_prob : @IsProbabilityMeasure Ω H π) (hπR : π ≪ P.trim hH)
    (hac : Qhat.trim hH ≪ π) {g : Ω → ℝ} (hg_m : Measurable[H] g)
    (hπ_rn : ∀ᵐ ω ∂Qhat.trim hH, (π.rnDeriv (P.trim hH) ω).toReal = g ω)
    (hint_hhat : Integrable
      (fun ω ↦ Real.log (((Qhat.trim hH).rnDeriv (P.trim hH) ω).toReal)) Qhat)
    (hint_g : Integrable (fun ω ↦ Real.log (g ω)) Qhat) :
    klDiv (Qhat.trim hH) π ≠ ∞ ∧
      (klDiv (Qhat.trim hH) π).toReal =
        ∫ ω, Real.log (((Qhat.trim hH).rnDeriv (P.trim hH) ω).toReal) ∂Qhat -
          ∫ ω, Real.log (g ω) ∂Qhat := by
  have : @IsProbabilityMeasure Ω H (Qhat.trim hH) := isProbabilityMeasure_trim hH Qhat
  have : @IsProbabilityMeasure Ω H (P.trim hH) := isProbabilityMeasure_trim hH P
  have hhhat_m : Measurable[H] (fun ω ↦ ((Qhat.trim hH).rnDeriv (P.trim hH) ω).toReal) :=
    (@Measure.measurable_rnDeriv Ω H (Qhat.trim hH) (P.trim hH)).ennreal_toReal
  have hchain : llr (Qhat.trim hH) π =ᵐ[Qhat.trim hH]
      fun ω ↦ Real.log (((Qhat.trim hH).rnDeriv (P.trim hH) ω).toReal) - Real.log (g ω) := by
    filter_upwards [TauCeti.llr_add_llr hac (hac.trans hπR), hπ_rn] with ω hadd hω
    rw [eq_sub_of_add_eq hadd]; simp only [llr_def, hω]
  have hint_hhat_γ := hint_hhat.trim hH hhhat_m.log.stronglyMeasurable
  have hint_g_γ := hint_g.trim hH hg_m.log.stronglyMeasurable
  have hint_llr : Integrable (llr (Qhat.trim hH) π) (Qhat.trim hH) :=
    (integrable_congr hchain).2 (hint_hhat_γ.sub hint_g_γ)
  refine ⟨klDiv_ne_top hac hint_llr, ?_⟩
  rw [toReal_klDiv hac hint_llr, probReal_univ, probReal_univ, add_sub_cancel_right,
    integral_congr_ae hchain, integral_sub hint_hhat_γ hint_g_γ,
    integral_trim hH hhhat_m.log.stronglyMeasurable, integral_trim hH hg_m.log.stronglyMeasurable]

/-- Decomposition `\label{eq:KLopt}` of the `H`-marginal KL divergence between an observed target
distribution `Qhat` and an `F`-SJS distribution `Q`. -/
theorem klDiv_sjs_eq_sub_integral_log {m₀ : MeasurableSpace Ω}
    {P Q Qhat : Measure[m₀] Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure Qhat]
    {F H : MeasurableSpace Ω} (hFH : F ≤ H) {ℓ : ℕ} {A : Fin ℓ → Set Ω}
    (h : IsAbsContSetting m₀ P Q H A)
    {f : Fin ℓ → Ω → ℝ≥0∞} (hfm : ∀ i, Measurable[F] (f i))
    (hfd : ∀ i, (Q[|A i]).trim h.sub_sigma = ((P[|A i]).trim h.sub_sigma).withDensity (f i))
    (hac_Qhat : Qhat.trim h.sub_sigma ≪ Q.trim h.sub_sigma)
    (hint_hhat : Integrable
      (fun ω ↦ Real.log (((Qhat.trim h.sub_sigma).rnDeriv (P.trim h.sub_sigma) ω).toReal)) Qhat)
    (hint_hQ : Integrable (fun ω ↦ Real.log (∑ i, (f i ω).toReal *
      ((Q (A i)).toReal / (P (A i)).toReal) *
      P[(A i).indicator (fun _ ↦ (1 : ℝ)) | H] ω)) Qhat) :
    let hhat : Ω → ℝ := fun ω ↦ ((Qhat.trim h.sub_sigma).rnDeriv (P.trim h.sub_sigma) ω).toReal
    let hQ_sum : Ω → ℝ := fun ω ↦ ∑ i, (f i ω).toReal * ((Q (A i)).toReal / (P (A i)).toReal) *
      P[(A i).indicator (fun _ ↦ (1 : ℝ)) | H] ω
    klDiv (Qhat.trim h.sub_sigma) (Q.trim h.sub_sigma) ≠ ∞ ∧
      (klDiv (Qhat.trim h.sub_sigma) (Q.trim h.sub_sigma)).toReal =
        ∫ ω, Real.log (hhat ω / hQ_sum ω) ∂Qhat ∧
      (klDiv (Qhat.trim h.sub_sigma) (Q.trim h.sub_sigma)).toReal =
        ∫ ω, Real.log (hhat ω) ∂Qhat - ∫ ω, Real.log (hQ_sum ω) ∂Qhat := by
  intro hhat hQ_sum
  let hH := h.sub_sigma; let γ := Qhat.trim hH; let π := Q.trim hH; let R := P.trim hH
  have : @IsProbabilityMeasure Ω H γ := isProbabilityMeasure_trim hH Qhat
  have hπ_prob : @IsProbabilityMeasure Ω H π := isProbabilityMeasure_trim hH Q
  have : @IsProbabilityMeasure Ω H R := isProbabilityMeasure_trim hH P
  have hγR : γ ≪ R := hac_Qhat.trans h.ac_H
  have hhQ_m : Measurable[H] hQ_sum := Finset.measurable_sum Finset.univ fun i _ ↦
    (((hfm i).mono hFH le_rfl).ennreal_toReal.mul_const _).mul stronglyMeasurable_condExp.measurable
  have hπR_γ : (fun ω ↦ (π.rnDeriv R ω).toReal) =ᵐ[γ] hQ_sum :=
    ae_eq_trim_of_measurable hH (@Measure.measurable_rnDeriv Ω H π R).ennreal_toReal hhQ_m
      (ae_ac_transfer_of_measurable hH hγR (@Measure.measurable_rnDeriv Ω H π R).ennreal_toReal
        hhQ_m (rnDeriv_trim_toReal_eq_sum_condExp hFH le_rfl h hfm hfd))
  obtain ⟨hne, hsub⟩ :=
    klDiv_trim_log_sub_aux hH hπ_prob h.ac_H hac_Qhat hhQ_m hπR_γ hint_hhat hint_hQ
  have hhat_pos_γ : ∀ᵐ ω ∂γ, 0 < hhat ω := by
    filter_upwards [Measure.rnDeriv_pos hγR, hγR.ae_le (Measure.rnDeriv_lt_top γ R)] with _ hp ht
    exact ENNReal.toReal_pos hp.ne' ht.ne
  have hQ_pos_γ : ∀ᵐ ω ∂γ, 0 < hQ_sum ω := by
    filter_upwards [hac_Qhat.ae_le (Measure.rnDeriv_pos h.ac_H),
      hγR.ae_le (Measure.rnDeriv_lt_top π R), hπR_γ] with _ hp ht heq
    exact heq ▸ ENNReal.toReal_pos hp.ne' ht.ne
  have hdiv_Qhat : (fun ω ↦ Real.log (hhat ω) - Real.log (hQ_sum ω)) =ᵐ[Qhat]
      fun ω ↦ Real.log (hhat ω / hQ_sum ω) := by
    filter_upwards [ae_of_ae_trim hH hhat_pos_γ, ae_of_ae_trim hH hQ_pos_γ] with _ h1 h2
    exact (Real.log_div h1.ne' h2.ne').symm
  exact ⟨hne, by rw [hsub, ← integral_sub hint_hhat hint_hQ, integral_congr_ae hdiv_Qhat], hsub⟩

/-- Mixture feature density `∑ i, φ i ω * (P[A_i | H] ω / P(A_i))` in `\label{eq:optKL}`. -/
@[expose] noncomputable def sjsMixtureDensity {m₀ : MeasurableSpace Ω} (P : Measure[m₀] Ω)
    (H : MeasurableSpace Ω) {ℓ : ℕ} (A : Fin ℓ → Set Ω) (φ : Fin ℓ → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ i, φ i ω * (P[(A i).indicator (fun _ ↦ (1 : ℝ)) | H] ω / (P (A i)).toReal)

lemma sjsMixtureDensity_def {m₀ : MeasurableSpace Ω} (P : Measure[m₀] Ω)
    (H : MeasurableSpace Ω) {ℓ : ℕ} (A : Fin ℓ → Set Ω) (φ : Fin ℓ → Ω → ℝ) :
    sjsMixtureDensity P H A φ = fun ω ↦
      ∑ i, φ i ω * (P[(A i).indicator (fun _ ↦ (1 : ℝ)) | H] ω / (P (A i)).toReal) := rfl

@[simp] lemma sjsMixtureDensity_apply {m₀ : MeasurableSpace Ω} (P : Measure[m₀] Ω)
    (H : MeasurableSpace Ω) {ℓ : ℕ} (A : Fin ℓ → Set Ω) (φ : Fin ℓ → Ω → ℝ) (ω : Ω) :
    sjsMixtureDensity P H A φ ω =
      ∑ i, φ i ω * (P[(A i).indicator (fun _ ↦ (1 : ℝ)) | H] ω / (P (A i)).toReal) := rfl

private lemma measurable_sjsMixtureDensity {m₀ : MeasurableSpace Ω} (P : Measure[m₀] Ω)
    {F H : MeasurableSpace Ω} (hFH : F ≤ H) {ℓ : ℕ} (A : Fin ℓ → Set Ω)
    {φ : Fin ℓ → Ω → ℝ} (hφm : ∀ i, Measurable[F] (φ i)) :
    Measurable[H] (sjsMixtureDensity P H A φ) :=
  Finset.measurable_sum Finset.univ fun i _ ↦
    ((hφm i).mono hFH le_rfl).mul (stronglyMeasurable_condExp.measurable.div_const _)

private lemma ae_sjsMixtureDensity_nonneg {m₀ : MeasurableSpace Ω} (P : Measure[m₀] Ω)
    (H : MeasurableSpace Ω) {ℓ : ℕ} (A : Fin ℓ → Set Ω)
    {φ : Fin ℓ → Ω → ℝ} (hφ_nn : ∀ i ω, 0 ≤ φ i ω) :
    ∀ᵐ ω ∂P, 0 ≤ sjsMixtureDensity P H A φ ω := by
  filter_upwards [ae_all_iff.2 fun i ↦ condExp_indicator_one_nonneg (m := H) P (A i)] with ω hω
  exact Finset.sum_nonneg fun i _ ↦
    mul_nonneg (hφ_nn i ω) (div_nonneg (hω i) ENNReal.toReal_nonneg)

private lemma lintegral_ofReal_phi_mul_condExp_eq {m₀ : MeasurableSpace Ω}
    {P : Measure[m₀] Ω} [IsProbabilityMeasure P] {H : MeasurableSpace Ω} (hH : H ≤ m₀)
    {s : Set Ω} (hs : MeasurableSet[m₀] s) (hs0 : 0 < P s)
    {φ_i : Ω → ℝ} (hφm : Measurable[H] φ_i) (hφ_nn : ∀ ω, 0 ≤ φ_i ω) :
    ∫⁻ ω, ENNReal.ofReal (φ_i ω * (P[s.indicator (fun _ ↦ (1 : ℝ)) | H] ω / (P s).toReal)) ∂P =
      ∫⁻ ω, ENNReal.ofReal (φ_i ω) ∂P[|s] := by
  have : @SigmaFinite Ω H (P.trim hH) :=
    @IsFiniteMeasure.toSigmaFinite Ω H _ (isFiniteMeasure_trim hH)
  have hPs_pos : 0 < (P s).toReal := ENNReal.toReal_pos hs0.ne' (measure_ne_top P s)
  have h_ae : (fun ω ↦ ENNReal.ofReal
      (φ_i ω * (P[s.indicator (fun _ ↦ (1 : ℝ)) | H] ω / (P s).toReal))) =ᵐ[P]
      fun ω ↦ (P s)⁻¹ * (ENNReal.ofReal (φ_i ω) *
        P⁻[s.indicator (fun _ ↦ (1 : ℝ≥0∞)) | H] ω) := by
    filter_upwards [condLExp_indicator_one_eq_ofReal hH P hs] with ω hind
    rw [ENNReal.ofReal_mul (hφ_nn ω), ENNReal.ofReal_div_of_pos hPs_pos, ← hind,
      ENNReal.ofReal_toReal (measure_ne_top P s), ENNReal.div_eq_inv_mul]; ring
  rw [lintegral_congr_ae h_ae, lintegral_const_mul _ (show Measurable[m₀] fun a ↦
    ENNReal.ofReal (φ_i a) * P⁻[s.indicator (fun _ ↦ (1 : ℝ≥0∞)) | H] a from
    (hφm.ennreal_ofReal.mono hH le_rfl).mul ((measurable_condLExp H P _).mono hH le_rfl))]
  have h_pull := TauCeti.MeasureTheory.setLIntegral_mul_condLExp (P := P)
    (Z := s.indicator (fun _ ↦ (1 : ℝ≥0∞))) hH
    (measurable_const.indicator hs).aemeasurable hφm.ennreal_ofReal (@MeasurableSet.univ Ω H)
  rw [Measure.restrict_univ] at h_pull
  rw [h_pull, show ∫⁻ ω, ENNReal.ofReal (φ_i ω) * s.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω ∂P =
      ∫⁻ ω in s, ENNReal.ofReal (φ_i ω) ∂P by
    rw [← lintegral_indicator hs]; refine lintegral_congr fun ω ↦ ?_
    by_cases hω : ω ∈ s <;> simp [hω]]
  change (P s)⁻¹ * ∫⁻ ω in s, ENNReal.ofReal (φ_i ω) ∂P =
    ∫⁻ ω, ENNReal.ofReal (φ_i ω) ∂((P s)⁻¹ • P.restrict s)
  rw [lintegral_smul_measure, smul_eq_mul]

/-- Class-conditional moment constraint `\label{eq:QiA}`: for `φ i = f_i.toReal * (Q A_i).toReal`,
`φ i` is `P_i`-integrable and `E_{P_i}[φ i] = (Q A_i).toReal`. -/
theorem integral_phi_cond_eq {m₀ : MeasurableSpace Ω}
    {P Q : Measure[m₀] Ω} [IsProbabilityMeasure Q]
    {F H : MeasurableSpace Ω} (hFH : F ≤ H) {ℓ : ℕ} {A : Fin ℓ → Set Ω}
    (h : IsClassificationSetting m₀ P Q H A) {f : Fin ℓ → Ω → ℝ≥0∞}
    (hfm : ∀ i, Measurable[F] (f i))
    (hfd : ∀ i, (Q[|A i]).trim h.sub_sigma = ((P[|A i]).trim h.sub_sigma).withDensity (f i))
    (i : Fin ℓ) :
    Integrable (fun ω ↦ (f i ω).toReal * (Q (A i)).toReal) P[|A i] ∧
      ∫ ω, (f i ω).toReal * (Q (A i)).toReal ∂P[|A i] = (Q (A i)).toReal := by
  have := h.isProbabilityMeasure_cond_target i
  have hf_H : Measurable[H] (f i) := (hfm i).mono hFH le_rfl
  have hf_m₀ : Measurable[m₀] (f i) := hf_H.mono h.sub_sigma le_rfl
  have h_lint : ∫⁻ ω, f i ω ∂P[|A i] = 1 := by
    rw [← setLIntegral_univ, ← setLIntegral_trim h.sub_sigma hf_H (@MeasurableSet.univ Ω H),
      ← @withDensity_apply Ω H ((P[|A i]).trim h.sub_sigma) (f i) Set.univ MeasurableSet.univ,
      ← hfd i, trim_measurableSet_eq h.sub_sigma (@MeasurableSet.univ Ω H), measure_univ]
  have hf_int : Integrable (fun ω ↦ (f i ω).toReal) P[|A i] :=
    integrable_toReal_of_lintegral_ne_top hf_m₀.aemeasurable (by simp [h_lint])
  have hf_int_one : ∫ ω, (f i ω).toReal ∂P[|A i] = 1 := by
    rw [integral_toReal hf_m₀.aemeasurable (ae_lt_top hf_m₀ (by simp [h_lint])), h_lint,
      ENNReal.toReal_one]
  exact ⟨hf_int.mul_const _, by rw [integral_mul_const, hf_int_one, one_mul]⟩

/-- General expectation identity in `\label{eq:cond}`: for nonnegative `F`-measurable `φ i`
integrable under `P_i`, `∑ i, E_{P_i}[φ i] = E_P[∑ i, φ i * (P[A_i | H] / P(A_i))]`. -/
theorem integral_sum_phi_cond_eq_integral_sjsMixture {m₀ : MeasurableSpace Ω}
    {P : Measure[m₀] Ω} [IsProbabilityMeasure P]
    {F H : MeasurableSpace Ω} (hFH : F ≤ H) (hH : H ≤ m₀)
    {ℓ : ℕ} {A : Fin ℓ → Set Ω} (hAm : ∀ i, MeasurableSet[m₀] (A i))
    (hPpos : ∀ i, 0 < P (A i)) {φ : Fin ℓ → Ω → ℝ}
    (hφm : ∀ i, Measurable[F] (φ i)) (hφ_nn : ∀ i ω, 0 ≤ φ i ω)
    (hφ_int : ∀ i, Integrable (φ i) P[|A i]) :
    Integrable (sjsMixtureDensity P H A φ) P ∧
      (∑ i, ∫ ω, φ i ω ∂P[|A i]) = ∫ ω, sjsMixtureDensity P H A φ ω ∂P := by
  let g (i : Fin ℓ) (ω : Ω) : ℝ :=
    φ i ω * (P[(A i).indicator (fun _ ↦ (1 : ℝ)) | H] ω / (P (A i)).toReal)
  have hg_nn : ∀ i, 0 ≤ᵐ[P] g i := fun i ↦ (condExp_indicator_one_nonneg P (A i)).mono fun ω hω ↦
    mul_nonneg (hφ_nn i ω) (div_nonneg hω ENNReal.toReal_nonneg)
  have hg_m : ∀ i, Measurable[m₀] (g i) := fun i ↦ (((hφm i).mono (hFH.trans hH) le_rfl).mul
    ((stronglyMeasurable_condExp.measurable.mono hH le_rfl).div_const _))
  have hg_int : ∀ i, Integrable (g i) P := fun i ↦ ⟨(hg_m i).aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_ofReal (hg_nn i), lintegral_ofReal_phi_mul_condExp_eq hH (hAm i)
      (hPpos i) ((hφm i).mono hFH le_rfl) (hφ_nn i),
      ← ofReal_integral_eq_lintegral_ofReal (hφ_int i) (Filter.Eventually.of_forall (hφ_nn i))]
    exact ENNReal.ofReal_lt_top⟩
  have hg_eq : ∀ i, ∫ ω, φ i ω ∂P[|A i] = ∫ ω, g i ω ∂P := fun i ↦ by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (hφ_nn i))
        (((hφm i).mono (hFH.trans hH) le_rfl).aestronglyMeasurable),
      integral_eq_lintegral_of_nonneg_ae (hg_nn i) (hg_m i).aestronglyMeasurable,
      lintegral_ofReal_phi_mul_condExp_eq hH (hAm i) (hPpos i) ((hφm i).mono hFH le_rfl) (hφ_nn i)]
  refine ⟨by rw [sjsMixtureDensity_def]; exact integrable_finsetSum Finset.univ fun i _ ↦ hg_int i,
    ?_⟩
  rw [sjsMixtureDensity_def, integral_finsetSum Finset.univ fun i _ ↦ hg_int i]
  exact Finset.sum_congr rfl fun i _ ↦ hg_eq i

/-- Normalization constraint `\label{eq:cond}`: for `φ i = f_i.toReal * (Q A_i).toReal`,
`1 = ∑ i, E_{P_i}[φ i] = E_P[∑ i, φ i * (P[A_i | H] / P(A_i))]`. -/
theorem integral_sum_phi_mul_condExp_eq_one {m₀ : MeasurableSpace Ω}
    {P Q : Measure[m₀] Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {F H : MeasurableSpace Ω} (hFH : F ≤ H) {ℓ : ℕ} {A : Fin ℓ → Set Ω}
    (h : IsClassificationSetting m₀ P Q H A) {f : Fin ℓ → Ω → ℝ≥0∞}
    (hfm : ∀ i, Measurable[F] (f i))
    (hfd : ∀ i, (Q[|A i]).trim h.sub_sigma = ((P[|A i]).trim h.sub_sigma).withDensity (f i)) :
    let φ : Fin ℓ → Ω → ℝ := fun i ω ↦ (f i ω).toReal * (Q (A i)).toReal
    (∑ i, ∫ ω, φ i ω ∂P[|A i]) = 1 ∧
      ∫ ω, (∑ i, φ i ω *
        (P[(A i).indicator (fun _ ↦ (1 : ℝ)) | H] ω / (P (A i)).toReal)) ∂P = 1 := by
  intro φ
  have hφ_prop := fun i ↦ integral_phi_cond_eq hFH h hfm hfd i
  have hsum_Q_enn : ∑ i : Fin ℓ, Q (A i) = 1 :=
    (tsum_fintype _).symm.trans ((measure_iUnion h.pairwise_disjoint h.measurable_class).symm.trans
      (by rw [h.iUnion_eq_univ, measure_univ]))
  have hsum_one : (∑ i, ∫ ω, φ i ω ∂P[|A i]) = 1 :=
    (Finset.sum_congr rfl fun i _ ↦ (hφ_prop i).2).trans
      (by rw [← ENNReal.toReal_sum (fun i _ ↦ measure_ne_top Q (A i)), hsum_Q_enn,
        ENNReal.toReal_one])
  have ⟨_, h_eq⟩ := integral_sum_phi_cond_eq_integral_sjsMixture hFH h.sub_sigma
    h.measurable_class h.pos_source (fun i ↦ (hfm i).ennreal_toReal.mul_const _)
    (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (fun i ↦ (hφ_prop i).1)
  exact ⟨hsum_one, h_eq.symm.trans hsum_one⟩

/-- Any nonnegative `F`-measurable `φ` satisfying `∫ ω, sjsMixtureDensity P H A φ ω ∂P = 1`
defines a probability measure on `(Ω, H)`. -/
theorem isProbabilityMeasure_withDensity_sjsMixtureDensity {m₀ : MeasurableSpace Ω}
    {P : Measure[m₀] Ω}
    {F H : MeasurableSpace Ω} (hFH : F ≤ H) (hH : H ≤ m₀)
    {ℓ : ℕ} {A : Fin ℓ → Set Ω} {φ : Fin ℓ → Ω → ℝ}
    (hφm : ∀ i, Measurable[F] (φ i)) (hφ_nn : ∀ i ω, 0 ≤ φ i ω)
    (h_norm : ∫ ω, sjsMixtureDensity P H A φ ω ∂P = 1) :
    @IsProbabilityMeasure Ω H
      ((P.trim hH).withDensity (fun ω ↦ ENNReal.ofReal (sjsMixtureDensity P H A φ ω))) := by
  have hhφ_m := measurable_sjsMixtureDensity P hFH A hφm
  refine ⟨?_⟩
  rw [@withDensity_apply Ω H (P.trim hH) _ Set.univ (@MeasurableSet.univ Ω H), setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal
      ((integrable_of_integral_eq_one h_norm).trim hH hhφ_m.stronglyMeasurable)
      (ae_nonneg_trim_of_measurable hH hhφ_m (ae_sjsMixtureDensity_nonneg P H A hφ_nn)),
    ← integral_trim hH hhφ_m.stronglyMeasurable, h_norm, ENNReal.ofReal_one]

/-- Optimality bound for the SEES-c KL maximization objective. -/
theorem integral_log_sjsMixture_le {m₀ : MeasurableSpace Ω}
    {P Qhat : Measure[m₀] Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Qhat]
    {F H : MeasurableSpace Ω} (hFH : F ≤ H) (hH : H ≤ m₀)
    {ℓ : ℕ} {A : Fin ℓ → Set Ω} (hAm : ∀ i, MeasurableSet[m₀] (A i)) (hPpos : ∀ i, 0 < P (A i))
    {φ : Fin ℓ → Ω → ℝ} (hφm : ∀ i, Measurable[F] (φ i)) (hφ_nn : ∀ i ω, 0 ≤ φ i ω)
    (h_norm : ∫ ω, sjsMixtureDensity P H A φ ω ∂P = 1)
    (hac : Qhat.trim hH ≪
      (P.trim hH).withDensity (fun ω ↦ ENNReal.ofReal (sjsMixtureDensity P H A φ ω)))
    (hint_hhat : Integrable
      (fun ω ↦ Real.log (((Qhat.trim hH).rnDeriv (P.trim hH) ω).toReal)) Qhat)
    (hint_hφ : Integrable (fun ω ↦ Real.log (sjsMixtureDensity P H A φ ω)) Qhat) :
    let hhat : Ω → ℝ := fun ω ↦ ((Qhat.trim hH).rnDeriv (P.trim hH) ω).toReal
    let hφ : Ω → ℝ := sjsMixtureDensity P H A φ
    let Qφ : Measure[H] Ω := (P.trim hH).withDensity (fun ω ↦ ENNReal.ofReal (hφ ω))
    (∑ i, ∫ ω, φ i ω ∂P[|A i]) = 1 ∧
      klDiv (Qhat.trim hH) Qφ ≠ ∞ ∧
      (klDiv (Qhat.trim hH) Qφ).toReal =
        ∫ ω, Real.log (hhat ω) ∂Qhat - ∫ ω, Real.log (hφ ω) ∂Qhat ∧
      ∫ ω, Real.log (hφ ω) ∂Qhat ≤ ∫ ω, Real.log (hhat ω) ∂Qhat ∧
      (∫ ω, Real.log (hφ ω) ∂Qhat = ∫ ω, Real.log (hhat ω) ∂Qhat ↔ hφ =ᵐ[Qhat] hhat) ∧
      (∫ ω, Real.log (hφ ω) ∂Qhat = ∫ ω, Real.log (hhat ω) ∂Qhat ↔ Qhat.trim hH = Qφ) := by
  intro hhat hφ Qφ
  let γ := Qhat.trim hH; let R := P.trim hH
  have : @IsProbabilityMeasure Ω H γ := isProbabilityMeasure_trim hH Qhat
  have : @IsProbabilityMeasure Ω H R := isProbabilityMeasure_trim hH P
  have hQφ_prob := isProbabilityMeasure_withDensity_sjsMixtureDensity hFH hH hφm hφ_nn h_norm
  have hQφR : Qφ ≪ R := withDensity_absolutelyContinuous _ _
  have hγR : γ ≪ R := hac.trans hQφR
  have hhhat_m : Measurable[H] hhat := (@Measure.measurable_rnDeriv Ω H γ R).ennreal_toReal
  have hhφ_m : Measurable[H] hφ := measurable_sjsMixtureDensity P hFH A hφm
  have h_nn_P : ∀ᵐ ω ∂P, 0 ≤ hφ ω := ae_sjsMixtureDensity_nonneg P H A hφ_nn
  have hφ_int_cond : ∀ i, Integrable (φ i) P[|A i] := fun i ↦ by
    have h_le : ∀ᵐ ω ∂P, ENNReal.ofReal (φ i ω *
        (P[(A i).indicator (fun _ ↦ (1 : ℝ)) | H] ω / (P (A i)).toReal)) ≤
        ENNReal.ofReal (hφ ω) := by
      filter_upwards [ae_all_iff.2 fun j ↦ condExp_indicator_one_nonneg (m := H) P (A j)] with ω hω
      exact ENNReal.ofReal_le_ofReal (Finset.single_le_sum
        (f := fun j ↦ φ j ω * (P[(A j).indicator (fun _ ↦ (1 : ℝ)) | H] ω / (P (A j)).toReal))
        (fun j _ ↦ mul_nonneg (hφ_nn j ω) (div_nonneg (hω j) ENNReal.toReal_nonneg))
        (Finset.mem_univ i))
    refine ⟨((hφm i).mono (hFH.trans hH) le_rfl).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (hφ_nn i)),
      ← lintegral_ofReal_phi_mul_condExp_eq hH (hAm i) (hPpos i) ((hφm i).mono hFH le_rfl)
        (hφ_nn i)]
    exact (lintegral_mono_ae h_le).trans_lt
      (ofReal_integral_eq_lintegral_ofReal (integrable_of_integral_eq_one h_norm) h_nn_P ▸
        ENNReal.ofReal_lt_top)
  have hsum_cond : (∑ i, ∫ ω, φ i ω ∂P[|A i]) = 1 :=
    (integral_sum_phi_cond_eq_integral_sjsMixture hFH hH hAm hPpos hφm hφ_nn hφ_int_cond).2.trans
      h_norm
  have h_nn_γ : ∀ᵐ ω ∂γ, 0 ≤ hφ ω :=
    Filter.Eventually.filter_mono hγR.ae_le (ae_nonneg_trim_of_measurable hH hhφ_m h_nn_P)
  have hrn_Qφ_γ : ∀ᵐ ω ∂γ, (Qφ.rnDeriv R ω).toReal = hφ ω := by
    filter_upwards [Filter.Eventually.filter_mono hγR.ae_le
      (@Measure.rnDeriv_withDensity Ω H R _ _ hhφ_m.ennreal_ofReal), h_nn_γ] with ω hrn hnn
    rw [hrn, ENNReal.toReal_ofReal hnn]
  obtain ⟨hne, hgap⟩ :=
    klDiv_trim_log_sub_aux hH hQφ_prob hQφR hac hhφ_m hrn_Qφ_γ hint_hhat hint_hφ
  have hzero_bridge := klDiv_eq_zero_iff_ae_eq_of_withDensity (μ := R) (π := γ) (κ := Qφ)
    (@Measure.measurable_rnDeriv Ω H γ R) hhφ_m.ennreal_ofReal
    (Measure.withDensity_rnDeriv_eq γ R hγR).symm rfl
  have heq_iff_kl0 :
      ∫ ω, Real.log (hφ ω) ∂Qhat = ∫ ω, Real.log (hhat ω) ∂Qhat ↔ klDiv γ Qφ = 0 :=
    ⟨fun h_eq ↦ ((ENNReal.toReal_eq_zero_iff _).1 (by rw [hgap, h_eq, sub_self])).resolve_right hne,
      fun hkl0 ↦ (sub_eq_zero.1 (by rw [← hgap, hkl0, ENNReal.toReal_zero])).symm⟩
  have hkl0_iff_ae : klDiv γ Qφ = 0 ↔ hφ =ᵐ[Qhat] hhat := by
    rw [hzero_bridge.2.2]
    have h_ofReal_γ : (fun ω ↦ (ENNReal.ofReal (hφ ω)).toReal) =ᵐ[γ] hφ :=
      h_nn_γ.mono fun _ hnn ↦ ENNReal.toReal_ofReal hnn
    exact ⟨fun h_ae_γ ↦ (ae_eq_of_ae_eq_trim (h_ae_γ.trans h_ofReal_γ)).symm, fun h_ae_Qhat ↦
      (ae_eq_trim_of_measurable hH hhφ_m hhhat_m h_ae_Qhat).symm.trans h_ofReal_γ.symm⟩
  exact ⟨hsum_cond, hne, hgap, sub_nonneg.1 (hgap ▸ ENNReal.toReal_nonneg),
    heq_iff_kl0.trans hkl0_iff_ae, heq_iff_kl0.trans hzero_bridge.1⟩

/-- Exact zero-minimum KL recovery on `H` and any intermediate `F ≤ H' ≤ H` when `Qhat` itself
satisfies `(F, H)`-SJS. -/
theorem klDiv_min_zero_of_isSparseJointShift {m₀ : MeasurableSpace Ω}
    {P Qhat : Measure[m₀] Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Qhat]
    {F H' H : MeasurableSpace Ω} (hFH' : F ≤ H') (hH'H : H' ≤ H)
    {ℓ : ℕ} {A : Fin ℓ → Set Ω} (h : IsAbsContSetting m₀ P Qhat H A)
    (hSJS : IsSparseJointShift P Qhat F H A) :
    let hH : H ≤ m₀ := h.sub_sigma; let hH' : H' ≤ m₀ := hH'H.trans hH
    (Qhat.trim hH).rnDeriv (P.trim hH) ∈ sjsDensityFamily P F H hH A ∧
      (Qhat.trim hH').rnDeriv (P.trim hH') ∈ sjsSubalgebraDensityFamily P F H' H hH' A ∧
      klDiv (Qhat.trim hH) (Qhat.trim hH) = 0 ∧ klDiv (Qhat.trim hH') (Qhat.trim hH') = 0 ∧
      ∃ fhat : Fin ℓ → Ω → ℝ≥0∞, (∀ i, Measurable[F] (fhat i)) ∧
        (∀ i, (Qhat[|A i]).trim hH = ((P[|A i]).trim hH).withDensity (fhat i)) ∧
        ((fun ω ↦ ((Qhat.trim hH).rnDeriv (P.trim hH) ω).toReal) =ᵐ[P]
          fun ω ↦ ∑ i, (fhat i ω).toReal * ((Qhat (A i)).toReal / (P (A i)).toReal) *
            P[(A i).indicator (fun _ ↦ (1 : ℝ)) | H] ω) ∧
        ((fun ω ↦ ((Qhat.trim hH').rnDeriv (P.trim hH') ω).toReal) =ᵐ[P]
          fun ω ↦ ∑ i, (fhat i ω).toReal * ((Qhat (A i)).toReal / (P (A i)).toReal) *
            P[(A i).indicator (fun _ ↦ (1 : ℝ)) | H'] ω) ∧
        ∫ ω, sjsMixtureDensity P H A
          (fun i ω' ↦ (fhat i ω').toReal * (Qhat (A i)).toReal) ω ∂P = 1 ∧
        ∫ ω, sjsMixtureDensity P H' A
          (fun i ω' ↦ (fhat i ω').toReal * (Qhat (A i)).toReal) ω ∂P = 1 := by
  intro hH hH'; have hFH : F ≤ H := hFH'.trans hH'H
  have : @SigmaFinite Ω H (Qhat.trim hH) :=
    @IsFiniteMeasure.toSigmaFinite Ω H _ (isFiniteMeasure_trim hH)
  have : @SigmaFinite Ω H' (Qhat.trim hH') :=
    @IsFiniteMeasure.toSigmaFinite Ω H' _ (isFiniteMeasure_trim hH')
  choose fhat hfm hfd using (isSparseJointShift_iff_exists_cond_density hFH h).1 hSJS
  have hfd' : ∀ i, (Qhat[|A i]).trim hH' = ((P[|A i]).trim hH').withDensity (fhat i) := fun i ↦ by
    rw [← trim_trim (hm₁₂ := hH'H) (hm₂ := hH), hfd i,
      trim_withDensity_of_measurable' hH'H ((P[|A i]).trim hH) ((hfm i).mono hFH' le_rfl),
      trim_trim (hm₁₂ := hH'H) (hm₂ := hH)]
  exact ⟨⟨Qhat, inferInstance, h, hSJS, rfl⟩,
    ⟨Qhat, inferInstance, h, hSJS.mono_subalgebra hFH' hH'H, rfl⟩,
    klDiv_self _, klDiv_self _, fhat, hfm, hfd,
    rnDeriv_trim_toReal_eq_sum_condExp hFH le_rfl h hfm hfd,
    rnDeriv_trim_toReal_eq_sum_condExp hFH' hH'H h hfm hfd,
    (integral_sum_phi_mul_condExp_eq_one hFH h.toIsClassificationSetting hfm hfd).2,
    (integral_sum_phi_mul_condExp_eq_one hFH'
      (h.mono_subalgebra hH'H).toIsClassificationSetting hfm hfd').2⟩

/-- Data-processing contraction for trimmed KL divergence under sub-`σ`-algebra coarsening
`H' ≤ H ≤ m₀` (Section 5.3, Remark 5.2). -/
theorem klDiv_trim_subalgebra_le {m₀ : MeasurableSpace Ω}
    {P Q : Measure[m₀] Ω} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {H' H : MeasurableSpace Ω} (hH'H : H' ≤ H) (hH : H ≤ m₀) :
    klDiv (P.trim (hH'H.trans hH)) (Q.trim (hH'H.trans hH)) ≤
      klDiv (P.trim hH) (Q.trim hH) :=
  InformationTheory.klDiv_trim_mono hH'H hH P Q

/-- Every `(F, H')`-SJS target distribution `Qhat` achieves `0` KL divergence on `H'` in
`S(F, H')` (Section 5.3, Remark 5.2). -/
theorem klDiv_sjsSubalgebraDensityFamily_eq_zero_of_isSparseJointShift
    {m₀ : MeasurableSpace Ω} {P Qhat : Measure[m₀] Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Qhat]
    {F H' H : MeasurableSpace Ω} (hH'H : H' ≤ H) {ℓ : ℕ} {A : Fin ℓ → Set Ω}
    (h : IsAbsContSetting m₀ P Qhat H A) (hSJS : IsSparseJointShift P Qhat F H' A) :
    let hH' : H' ≤ m₀ := hH'H.trans h.sub_sigma
    let hhat' : Ω → ℝ≥0∞ := (Qhat.trim hH').rnDeriv (P.trim hH')
    hhat' ∈ sjsSubalgebraDensityFamily P F H' H hH' A ∧
      (P.trim hH').withDensity hhat' = Qhat.trim hH' ∧
      klDiv (Qhat.trim hH') ((P.trim hH').withDensity hhat') = 0 := by
  intro hH' hhat'
  have : @SigmaFinite Ω H' (P.trim hH') :=
    @IsFiniteMeasure.toSigmaFinite Ω H' _ (isFiniteMeasure_trim hH')
  have hwd : (P.trim hH').withDensity hhat' = Qhat.trim hH' :=
    Measure.withDensity_rnDeriv_eq _ _ (ac_trim_of_le hH'H h.sub_sigma h.ac_H)
  exact ⟨⟨Qhat, inferInstance, h, hSJS, rfl⟩, hwd, hwd ▸ klDiv_self _⟩

/-- Coarsening to `H' = F` always attains `0` KL divergence in `S(F, F)` for any `Qhat` satisfying
`IsAbsContSetting`, even when `¬ IsSparseJointShift P Qhat F H A` (Section 5.3, Remark 5.2). -/
theorem klDiv_sjsSubalgebraDensityFamily_self_eq_zero {m₀ : MeasurableSpace Ω}
    {P Qhat : Measure[m₀] Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Qhat]
    {F H : MeasurableSpace Ω} (hFH : F ≤ H) {ℓ : ℕ} {A : Fin ℓ → Set Ω}
    (h : IsAbsContSetting m₀ P Qhat H A) :
    let hF : F ≤ m₀ := hFH.trans h.sub_sigma
    let hhat' : Ω → ℝ≥0∞ := (Qhat.trim hF).rnDeriv (P.trim hF)
    hhat' ∈ sjsSubalgebraDensityFamily P F F H hF A ∧
      (P.trim hF).withDensity hhat' = Qhat.trim hF ∧
      klDiv (Qhat.trim hF) ((P.trim hF).withDensity hhat') = 0 :=
  klDiv_sjsSubalgebraDensityFamily_eq_zero_of_isSparseJointShift hFH h
    (isSparseJointShift_self (h.mono_subalgebra hFH).toIsClassificationSetting)

/-- Any `(F, H')`-SJS measure `Q'` agreeing with `Qhat` on `H'` realizes `0` KL divergence in
`S(F, H')` via `sjsDensityFamily_subalgebra_eq` (Section 5.3, Remark 5.2). -/
theorem klDiv_sjsSubalgebraDensityFamily_eq_zero_of_exists_trim_eq {m₀ : MeasurableSpace Ω}
    {P Qhat Q' : Measure[m₀] Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Qhat] [IsProbabilityMeasure Q']
    {F H' H : MeasurableSpace Ω} (hFH' : F ≤ H') (hH'H : H' ≤ H) (hH : H ≤ m₀)
    {ℓ : ℕ} {A : Fin ℓ → Set Ω} (hnot : ∀ i, ¬ MeasurableSet[H] (A i))
    (hQ' : IsAbsContSetting m₀ P Q' H' A) (hSJS' : IsSparseJointShift P Q' F H' A)
    (htrim : Q'.trim (hH'H.trans hH) = Qhat.trim (hH'H.trans hH)) :
    let hH' : H' ≤ m₀ := hH'H.trans hH
    let hhat' : Ω → ℝ≥0∞ := (Qhat.trim hH').rnDeriv (P.trim hH')
    hhat' ∈ sjsSubalgebraDensityFamily P F H' H hH' A ∧
      (P.trim hH').withDensity hhat' = Qhat.trim hH' ∧
      klDiv (Qhat.trim hH') ((P.trim hH').withDensity hhat') = 0 := by
  intro hH' hhat'
  have hmem : hhat' ∈ sjsDensityFamily P F H' hH' A :=
    ⟨Q', inferInstance, hQ', hSJS', by simp only [hhat', htrim]⟩
  rw [← sjsDensityFamily_subalgebra_eq hFH' hH'H hH hnot] at hmem
  have : @SigmaFinite Ω H' (P.trim hH') :=
    @IsFiniteMeasure.toSigmaFinite Ω H' _ (isFiniteMeasure_trim hH')
  have hac' : Qhat.trim hH' ≪ P.trim hH' := by simpa only [htrim] using hQ'.ac_H
  have hwd : (P.trim hH').withDensity hhat' = Qhat.trim hH' :=
    Measure.withDensity_rnDeriv_eq _ _ hac'
  exact ⟨hmem, hwd, hwd ▸ klDiv_self _⟩

/-- Whenever `Qhat|_H` is not matched by any `(F, H)`-SJS target measure, every `hQ ∈ S(F)` has
strictly positive KL divergence from `Qhat|_H` (Section 5.3, Remark 5.2). -/
theorem pos_klDiv_sjsDensityFamily_of_trim_ne {m₀ : MeasurableSpace Ω}
    {P Qhat : Measure[m₀] Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Qhat]
    {F H : MeasurableSpace Ω} (hH : H ≤ m₀) {ℓ : ℕ} {A : Fin ℓ → Set Ω}
    (h_not : ∀ hQ ∈ sjsDensityFamily P F H hH A, Qhat.trim hH ≠ (P.trim hH).withDensity hQ) :
    ∀ hQ ∈ sjsDensityFamily P F H hH A,
      0 < klDiv (Qhat.trim hH) ((P.trim hH).withDensity hQ) := by
  intro hQ hhQ
  rcases hhQ with ⟨Q, _, hac, hSJS, rfl⟩
  have : @IsProbabilityMeasure Ω H (Qhat.trim hH) := isProbabilityMeasure_trim hH Qhat
  have : @IsProbabilityMeasure Ω H (Q.trim hH) := isProbabilityMeasure_trim hH Q
  have : @SigmaFinite Ω H (P.trim hH) :=
    @IsFiniteMeasure.toSigmaFinite Ω H _ (isFiniteMeasure_trim hH)
  have hwd : (P.trim hH).withDensity ((Q.trim hH).rnDeriv (P.trim hH)) = Q.trim hH :=
    Measure.withDensity_rnDeriv_eq _ _ hac.ac_H
  refine pos_iff_ne_zero.2 fun h0 ↦
    h_not _ ⟨Q, inferInstance, hac, hSJS, rfl⟩ ((klDiv_eq_zero_iff.1 (hwd ▸ h0)).trans hwd.symm)

/-- Apples-to-pears phenomenon (`Remark 5.2`, lines 1269–1277): when `hhat ∉ S(F)` (even
`P|_H`-a.e.), every `hQ ∈ S(F)` has `0 < D_KL(hhat ‖ hQ)` on `H`, yet coarsening `H' = F` still
attains `0` KL divergence in `S(F, F)`. -/
theorem pos_klDiv_sjsDensityFamily_of_not_ae_eq {m₀ : MeasurableSpace Ω}
    {P Qhat : Measure[m₀] Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Qhat]
    {F H : MeasurableSpace Ω} (hFH : F ≤ H) {ℓ : ℕ} {A : Fin ℓ → Set Ω}
    (h : IsAbsContSetting m₀ P Qhat H A)
    (h_not : ∀ hQ ∈ sjsDensityFamily P F H h.sub_sigma A,
      ¬ ((Qhat.trim h.sub_sigma).rnDeriv (P.trim h.sub_sigma) =ᵐ[P.trim h.sub_sigma] hQ)) :
    (∀ hQ ∈ sjsDensityFamily P F H h.sub_sigma A,
        0 < klDiv (Qhat.trim h.sub_sigma) ((P.trim h.sub_sigma).withDensity hQ)) ∧
      ∃ hhat' ∈ sjsSubalgebraDensityFamily P F F H (hFH.trans h.sub_sigma) A,
        (P.trim (hFH.trans h.sub_sigma)).withDensity hhat' =
          Qhat.trim (hFH.trans h.sub_sigma) ∧
        klDiv (Qhat.trim (hFH.trans h.sub_sigma))
          ((P.trim (hFH.trans h.sub_sigma)).withDensity hhat') = 0 := by
  refine ⟨pos_klDiv_sjsDensityFamily_of_trim_ne h.sub_sigma fun hQ hhQ h_eq ↦ ?_,
    _, klDiv_sjsSubalgebraDensityFamily_self_eq_zero hFH h⟩
  rcases hhQ with ⟨Q, _, hac, hSJS, rfl⟩
  have : @SigmaFinite Ω H (P.trim h.sub_sigma) :=
    @IsFiniteMeasure.toSigmaFinite Ω H _ (isFiniteMeasure_trim h.sub_sigma)
  have htrim_eq : Qhat.trim h.sub_sigma = Q.trim h.sub_sigma :=
    h_eq.trans (Measure.withDensity_rnDeriv_eq _ _ hac.ac_H)
  exact h_not _ ⟨Q, inferInstance, hac, hSJS, rfl⟩
    (Filter.EventuallyEq.of_eq (congrArg (fun ν ↦ ν.rnDeriv (P.trim h.sub_sigma)) htrim_eq))

/-- Partition Pinsker lower bound on trimmed KL divergence: for pairwise disjoint `H`-measurable
events `E : Fin k → Set Ω`, `ENNReal.ofReal (c ^ 2 / 2) ≤ klDiv (Qhat.trim hH) (Q.trim hH)`
whenever `0 ≤ c ≤ ∑ j, |Qhat.real (E j) - Q.real (E j)|`. -/
theorem le_klDiv_trim_of_sum_abs_measureReal_sub {m₀ : MeasurableSpace Ω}
    {Qhat Q : Measure[m₀] Ω} [IsProbabilityMeasure Qhat] [IsProbabilityMeasure Q]
    {H : MeasurableSpace Ω} (hH : H ≤ m₀) {k : ℕ} {E : Fin k → Set Ω}
    (hEm : ∀ j, MeasurableSet[H] (E j)) (hE_disj : Pairwise (Disjoint on E))
    {c : ℝ} (hc_nn : 0 ≤ c) (hc : c ≤ ∑ j, |Qhat.real (E j) - Q.real (E j)|) :
    ENNReal.ofReal (c ^ 2 / 2) ≤ klDiv (Qhat.trim hH) (Q.trim hH) := by
  by_cases htop : klDiv (Qhat.trim hH) (Q.trim hH) = ∞
  · rw [htop]; exact le_top
  obtain ⟨hac, _⟩ := klDiv_ne_top_iff.1 htop
  have hbot_le : (⊥ : MeasurableSpace Ω) ≤ H := bot_le
  have hbot_m₀ : (⊥ : MeasurableSpace Ω) ≤ m₀ := hbot_le.trans hH
  have htrim_bot : Qhat.trim hbot_m₀ = Q.trim hbot_m₀ := by
    refine @Measure.ext Ω ⊥ _ _ fun s hs ↦ ?_
    rw [trim_measurableSet_eq hbot_m₀ hs, trim_measurableSet_eq hbot_m₀ hs]
    rcases MeasurableSpace.measurableSet_bot_iff.1 hs with rfl | rfl <;> simp [measure_univ]
  have hbot_ae : InformationTheory.trimDensity (hbot_le.trans hH) Qhat Q =ᵐ[Q]
      fun _ ↦ (1 : ℝ) := by
    have hself := InformationTheory.trimDensity_self (hbot_le.trans hH) Q
    filter_upwards [hself] with ω hω
    simpa [InformationTheory.trimDensity_def, htrim_bot] using hω
  have hg_int : Integrable (fun x ↦ |InformationTheory.trimDensity hH Qhat Q x - 1|) Q :=
    ((InformationTheory.integrable_trimDensity hH Qhat Q).sub (integrable_const (1 : ℝ))).abs
  have hcell : ∀ j, |Qhat.real (E j) - Q.real (E j)| ≤
      ∫ x in E j, |InformationTheory.trimDensity hH Qhat Q x - 1| ∂Q := fun j ↦ by
    have hdiff : Qhat.real (E j) - Q.real (E j) =
        ∫ x in E j, (InformationTheory.trimDensity hH Qhat Q x - 1) ∂Q := by
      rw [integral_sub (InformationTheory.integrable_trimDensity hH Qhat Q).integrableOn
          (integrable_const (1 : ℝ)).integrableOn,
        InformationTheory.setIntegral_trimDensity hH hac (hEm j),
        setIntegral_const, smul_eq_mul, mul_one]
    rw [hdiff]
    exact abs_integral_le_integral_abs
  have hsum_le : ∑ j, |Qhat.real (E j) - Q.real (E j)| ≤
      ∫ x, |InformationTheory.trimDensity hH Qhat Q x - 1| ∂Q := by
    refine (Finset.sum_le_sum fun j _ ↦ hcell j).trans ?_
    rw [← integral_biUnion_finset (Finset.univ : Finset (Fin k))
      (fun j _ ↦ hH _ (hEm j)) (fun j₁ _ j₂ _ hij ↦ hE_disj hij)
      (fun _ _ ↦ hg_int.integrableOn)]
    exact setIntegral_le_integral hg_int (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
  have hint_eq : ∫ x, |InformationTheory.trimDensity hH Qhat Q x - 1| ∂Q =
      ∫ x, |InformationTheory.trimDensity hH Qhat Q x -
        InformationTheory.trimDensity (hbot_le.trans hH) Qhat Q x| ∂Q :=
    integral_congr_ae (hbot_ae.mono fun _ hω ↦ by dsimp only at hω ⊢; rw [hω])
  have hpinsker := InformationTheory.sq_integral_abs_trimDensity_sub_le hbot_le hH htop
  have hsq : c ^ 2 ≤ 2 * (klDiv (Qhat.trim hH) (Q.trim hH)).toReal := by
    have hc_le : c ≤ ∫ x, |InformationTheory.trimDensity hH Qhat Q x -
        InformationTheory.trimDensity (hbot_le.trans hH) Qhat Q x| ∂Q :=
      hint_eq ▸ hc.trans hsum_le
    calc c ^ 2 ≤ (∫ x, |InformationTheory.trimDensity hH Qhat Q x -
          InformationTheory.trimDensity (hbot_le.trans hH) Qhat Q x| ∂Q) ^ 2 :=
        pow_le_pow_left₀ hc_nn hc_le 2
      _ ≤ 2 * ((klDiv (Qhat.trim hH) (Q.trim hH)).toReal -
          (klDiv (Qhat.trim (hbot_le.trans hH)) (Q.trim (hbot_le.trans hH))).toReal) :=
        hpinsker
      _ ≤ 2 * (klDiv (Qhat.trim hH) (Q.trim hH)).toReal := by
        linarith [ENNReal.toReal_nonneg (a :=
          klDiv (Qhat.trim (hbot_le.trans hH)) (Q.trim (hbot_le.trans hH)))]
  rw [← ENNReal.ofReal_toReal htop]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end KLMinimization

end Papers.arxiv_2303_16971
