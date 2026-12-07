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

public import Papers.arxiv_2303_16971.Factorizable

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.MeasureTheory.Function.ConditionalExpectation.LebesgueBochner
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.SimpleFunc
import Mathlib.MeasureTheory.PiSystem
import TauCeti.MeasureTheory.Function.ConditionalExpectation.WithDensity
import TauCeti.MeasureTheory.Function.ConditionalLExpectation
import TauCeti.MeasureTheory.MeasurableSpace.Sup

/-!
# Structural and Density Characterizations of Sparse Joint Shift

Formalizes the structural properties, density characterizations, nested feature monotonicity, and
conditional posterior correction formula for sparse joint shift (SJS) from Dirk Tasche,
*Sparse joint shift in multinomial classification* (`arXiv:2303.16971v3`).

## Main declarations

* `Papers.arxiv_2303_16971.IsSparseJointShift.mono_subalgebra`, `isSparseJointShift_self`,
  and `isSparseJointShift_bot_iff_isPriorProbShift`: monotonicity and extreme `σ`-algebra cases.
* `Papers.arxiv_2303_16971.isSparseJointShift_iff_common_version_sup_labelSigma` and
  `IsAbsContSetting.isSparseJointShift_iff_condExp_sup_labelSigma`: equivalence with joint
  conditional invariance on `σ(F ∪ A)`.
* `Papers.arxiv_2303_16971.comap_features_eq_sup_partition`: feature-partition reconciliation.
* `Papers.arxiv_2303_16971.exists_condExp_density_iff_condExp_eq`: density measurability lemma.
* `Papers.arxiv_2303_16971.isSparseJointShift_iff_condLExp_eq` and
  `isSparseJointShift_iff_restricted`: nonnegative functional and π-system characterizations.
* `Papers.arxiv_2303_16971.isSparseJointShift_iff_exists_density` and
  `IsSparseJointShift.mono_features`: density equivalence and feature
  monotonicity.
* `Papers.arxiv_2303_16971.IsSparseJointShift.condExp_posterior_pos_ae` and
  `IsSparseJointShift.condExp_posterior_eq`: conditional posterior correction formula.

## Source correspondence

* `SparseJointShift.tex` (`arXiv:2303.16971v3`):
  Section 3 and Section 4.1.

## Formalization Notes

None for the results in this module.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Function

namespace Papers.arxiv_2303_16971

section Helpers

variable {Ω : Type*}

private lemma condLExp_ofReal_ae_eq_iff_condExp_ae_eq {m m₀ : MeasurableSpace Ω}
    (hm : m ≤ m₀) {P Q : Measure[m₀] Ω}
    (hac : Q.trim hm ≪ P.trim hm) {f : Ω → ℝ}
    (hfP : Integrable f P) (hfQ : Integrable f Q) (hf_nn : ∀ᵐ ω ∂P, 0 ≤ f ω)
    (hf_nnQ : ∀ᵐ ω ∂Q, 0 ≤ f ω) :
    Q⁻[fun ω ↦ ENNReal.ofReal (f ω) | m] =ᵐ[Q] P⁻[fun ω ↦ ENNReal.ofReal (f ω) | m] ↔
      Q[f | m] =ᵐ[Q] P[f | m] := by
  have hQ_ofReal := condLExp_ofReal m hfQ hf_nnQ
  have hP_ofReal := ae_ac_transfer_of_measurable hm hac (measurable_condLExp m P _)
    (ENNReal.measurable_ofReal.comp stronglyMeasurable_condExp.measurable)
    (condLExp_ofReal m hfP hf_nn)
  have hQ_nonneg : 0 ≤ᵐ[Q] Q[f | m] := condExp_nonneg hf_nnQ
  have hP_nonneg_Q : 0 ≤ᵐ[Q] P[f | m] := by
    have hm_set : MeasurableSet[m] {ω | 0 ≤ P[f | m] ω} :=
      (@stronglyMeasurable_const Ω ℝ m _ 0).measurableSet_le
        (stronglyMeasurable_condExp (m := m) (μ := P))
    exact ae_prop_ac_transfer hm hac hm_set (condExp_nonneg hf_nn)
  constructor
  · intro h_enn
    filter_upwards [hQ_ofReal, hP_ofReal, h_enn, hQ_nonneg, hP_nonneg_Q] with
        ω hQω hPω heq hQn hPn
    have h_eq : ENNReal.ofReal (Q[f | m] ω) = ENNReal.ofReal (P[f | m] ω) := by
      simpa only [Function.comp_apply] using hQω.symm.trans (heq.trans hPω)
    exact (ENNReal.ofReal_eq_ofReal_iff hQn hPn).1 h_eq
  · intro h_real
    filter_upwards [hQ_ofReal, hP_ofReal, h_real] with ω hQω hPω heq
    simp only [hQω, hPω, Function.comp_apply, heq]

private lemma condLExp_iSup {m m₀ : MeasurableSpace Ω} (hm : m ≤ m₀) (μ : Measure[m₀] Ω)
    [SigmaFinite (μ.trim hm)] {f : ℕ → Ω → ℝ≥0∞} (hf : ∀ n, Measurable[m₀] (f n))
    (hmono : Monotone f) :
    μ⁻[fun ω ↦ ⨆ n, f n ω | m] =ᵐ[μ] fun ω ↦ ⨆ n, μ⁻[f n | m] ω := by
  refine (ae_eq_condLExp hm μ (fun ω ↦ ⨆ n, f n ω)
    (Measurable.iSup fun n ↦ measurable_condLExp m μ (f n)) fun s hs ↦ ?_).symm
  have hce_mono : ∀ n, ∀ᵐ ω ∂μ.restrict s, μ⁻[f n | m] ω ≤ μ⁻[f (n + 1) | m] ω := fun n ↦
    ae_restrict_of_ae (condLExp_mono (Filter.Eventually.of_forall fun ω ↦ hmono (Nat.le_succ n) ω))
  rw [lintegral_iSup_ae (fun n ↦ measurable_condLExp' m μ (f n)) hce_mono, lintegral_iSup hf hmono]
  exact iSup_congr fun n ↦ setLIntegral_condLExp hm μ (f n) hs

private lemma trim_withDensity_of_measurable {m m₀ : MeasurableSpace Ω}
    (hm : m ≤ m₀) (μ : Measure[m₀] Ω) {g : Ω → ℝ≥0∞} (hg : Measurable[m] g) :
    (μ.withDensity g).trim hm = (μ.trim hm).withDensity g := by
  refine @Measure.ext Ω m _ _ fun s hs ↦ ?_
  rw [trim_measurableSet_eq hm hs, @withDensity_apply Ω m₀ μ g s (hm s hs),
    @withDensity_apply Ω m (μ.trim hm) g s hs, setLIntegral_trim hm hg hs]

private lemma ae_mem_cond {m₀ : MeasurableSpace Ω} (μ : Measure[m₀] Ω)
    {s : Set Ω} (hs : MeasurableSet[m₀] s) :
    ∀ᵐ ω ∂μ[|s], ω ∈ s := by
  have h_empty : s ∩ {a | a ∉ s} = ∅ := by
    ext a
    simp
  rw [ae_iff, cond_apply hs, h_empty, measure_empty, mul_zero]

private lemma integrable_cond_of_integrable {m₀ : MeasurableSpace Ω} (μ : Measure[m₀] Ω)
    {s : Set Ω} (hs0 : μ s ≠ 0) {Z : Ω → ℝ} (hZ : Integrable Z μ) :
    Integrable Z μ[|s] := by
  change Integrable Z ((μ s)⁻¹ • μ.restrict s)
  exact hZ.integrableOn.integrable.smul_measure (ENNReal.inv_ne_top.2 hs0)

private lemma integrable_restrict_of_integrable_cond {m₀ : MeasurableSpace Ω}
    (μ : Measure[m₀] Ω) [IsFiniteMeasure μ] {s : Set Ω} (hs0 : μ s ≠ 0)
    {Z : Ω → ℝ} (hZ : Integrable Z μ[|s]) :
    Integrable Z (μ.restrict s) := by
  have h_eq : (μ s) • μ[|s] = μ.restrict s := by
    change (μ s) • ((μ s)⁻¹ • μ.restrict s) = μ.restrict s
    rw [smul_smul, ENNReal.mul_inv_cancel hs0 (measure_ne_top μ s), one_smul]
  rw [← h_eq]
  exact hZ.smul_measure (measure_ne_top μ s)

private lemma integrable_finset_sum_univ {m₀ : MeasurableSpace Ω} (μ : Measure[m₀] Ω)
    {ℓ : ℕ} {f : Fin ℓ → Ω → ℝ} (hf : ∀ i, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ (Finset.univ : Finset (Fin ℓ)), f i ω) μ := by
  induction (Finset.univ : Finset (Fin ℓ)) using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a).add ih

private lemma condExp_trim_indicator_ae_eq_iff {m m₁ m₀ : MeasurableSpace Ω}
    (hm : m ≤ m₁) (hm₁ : m₁ ≤ m₀) {P Q : Measure[m₀] Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hac : Q.trim hm₁ ≪ P.trim hm₁) {s : Set Ω} (hs : MeasurableSet[m₁] s) :
    MeasureTheory.condExp (m₀ := m₁) m (Q.trim hm₁)
        (s.indicator (fun _ ↦ (1 : ℝ))) =ᵐ[Q.trim hm₁]
      MeasureTheory.condExp (m₀ := m₁) m (P.trim hm₁)
        (s.indicator (fun _ ↦ (1 : ℝ))) ↔
      Q[s.indicator (fun _ ↦ (1 : ℝ)) | m] =ᵐ[Q]
        P[s.indicator (fun _ ↦ (1 : ℝ)) | m] := by
  have hs₀ : MeasurableSet[m₀] s := hm₁ s hs
  have hint : Integrable (s.indicator (fun _ ↦ (1 : ℝ))) P :=
    (integrable_const (1 : ℝ)).indicator hs₀
  have hintQ : Integrable (s.indicator (fun _ ↦ (1 : ℝ))) Q :=
    (integrable_const (1 : ℝ)).indicator hs₀
  have hQ := condExp_trim_ae_eq hm hm₁ Q (measurable_const.indicator hs) hintQ
  have hP := condExp_trim_ae_eq hm hm₁ P (measurable_const.indicator hs) hint
  have hsm_P : StronglyMeasurable[m₁]
      (MeasureTheory.condExp (m₀ := m₁) m (P.trim hm₁) (s.indicator (fun _ ↦ (1 : ℝ)))) :=
    (stronglyMeasurable_condExp (m := m) (m₀ := m₁) (μ := P.trim hm₁)).mono hm
  have hsm_Q : StronglyMeasurable[m₁]
      (MeasureTheory.condExp (m₀ := m₁) m (Q.trim hm₁) (s.indicator (fun _ ↦ (1 : ℝ)))) :=
    (stronglyMeasurable_condExp (m := m) (m₀ := m₁) (μ := Q.trim hm₁)).mono hm
  have hP_Q : MeasureTheory.condExp (m₀ := m₁) m (P.trim hm₁)
      (s.indicator (fun _ ↦ (1 : ℝ))) =ᵐ[Q]
      P[s.indicator (fun _ ↦ (1 : ℝ)) | m] :=
    ae_ac_transfer_of_measurable hm₁ hac hsm_P.measurable
      ((stronglyMeasurable_condExp (m := m) (m₀ := m₀) (μ := P)).mono hm).measurable hP
  constructor
  · intro hce
    filter_upwards [hQ, ae_eq_of_ae_eq_trim hce, hP_Q] with ω h1 h2 h3
    exact h1.symm.trans (h2.trans h3)
  · intro hce
    refine ae_eq_trim_of_measurable hm₁ hsm_Q.measurable hsm_P.measurable ?_
    filter_upwards [hQ, hce, hP_Q] with ω h1 h2 h3
    exact h1.trans (h2.trans h3.symm)

private lemma setIntegral_sum_indicator_cond {m₀ : MeasurableSpace Ω} (μ : Measure[m₀] Ω)
    [IsFiniteMeasure μ] {ℓ : ℕ} {A : Fin ℓ → Set Ω} (hAm : ∀ i, MeasurableSet[m₀] (A i))
    (hdisj : Pairwise (Disjoint on A)) (hA0 : ∀ i, μ (A i) ≠ 0)
    {F : MeasurableSpace Ω} (hFm₀ : F ≤ m₀) {G : Fin ℓ → Set Ω}
    (hG : ∀ i, MeasurableSet[F] (G i)) {Z_fam : Fin ℓ → Ω → ℝ}
    (hZ_int : ∀ i, Integrable (Z_fam i) μ[|A i]) {s : Set Ω} (hs₀ : MeasurableSet[m₀] s)
    (hZ_eq : ∀ i, (μ[|A i]).real (G i ∩ s) = ∫ ω in G i, Z_fam i ω ∂μ[|A i]) :
    μ.real ((⋃ i, A i ∩ G i) ∩ s) =
      ∫ ω in ⋃ i, A i ∩ G i, (∑ i : Fin ℓ, (A i).indicator (Z_fam i) ω) ∂μ := by
  let Z : Ω → ℝ := fun ω ↦ ∑ i : Fin ℓ, (A i).indicator (Z_fam i) ω
  have hZ_all : Integrable Z μ := integrable_finset_sum_univ μ fun i ↦ by
    rw [integrable_indicator_iff (hAm i)]
    exact integrable_restrict_of_integrable_cond μ (hA0 i) (hZ_int i)
  have h_meas_AG : ∀ i ∈ (Finset.univ : Finset (Fin ℓ)), MeasurableSet[m₀] (A i ∩ G i) :=
    fun i _ ↦ (hAm i).inter (hFm₀ _ (hG i))
  have h_disj_AG :
      Set.Pairwise (↑(Finset.univ : Finset (Fin ℓ))) (Disjoint on fun i ↦ A i ∩ G i) :=
    fun i _ j _ hij ↦ (hdisj hij).mono Set.inter_subset_left Set.inter_subset_left
  have h_iUnion : (⋃ i, A i ∩ G i) = ⋃ i ∈ (Finset.univ : Finset (Fin ℓ)), A i ∩ G i := by simp
  rw [h_iUnion, integral_biUnion_finset Finset.univ h_meas_AG h_disj_AG
    (fun i _ ↦ hZ_all.integrableOn)]
  have h_lhs_union : ((⋃ i, A i ∩ G i) ∩ s) = ⋃ i, A i ∩ (G i ∩ s) := by
    ext ω
    simp only [mem_inter_iff, mem_iUnion]
    exact ⟨fun ⟨⟨i, hAi, hGi⟩, hsi⟩ ↦ ⟨i, hAi, hGi, hsi⟩,
      fun ⟨i, hAi, hGi, hsi⟩ ↦ ⟨⟨i, hAi, hGi⟩, hsi⟩⟩
  rw [← h_iUnion, h_lhs_union, measureReal_def,
    measure_iUnion (fun i j hij ↦ (hdisj hij).mono Set.inter_subset_left Set.inter_subset_left)
      (fun i ↦ (hAm i).inter ((hFm₀ _ (hG i)).inter hs₀)),
    tsum_fintype, ENNReal.toReal_sum (fun i _ ↦ measure_ne_top μ _)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h_term_eq : EqOn Z (Z_fam i) (A i ∩ G i) := by
    intro ω ⟨hωAi, _⟩
    dsimp only [Z]
    refine (Finset.sum_eq_single i (fun j _ hji ↦ ?_)
      (fun hi ↦ absurd (Finset.mem_univ i) hi)).trans (Set.indicator_of_mem hωAi _)
    simp [Set.indicator_of_notMem (fun hωAj ↦ (hdisj hji).le_bot ⟨hωAj, hωAi⟩)]
  rw [setIntegral_congr_fun (h_meas_AG i (Finset.mem_univ i)) h_term_eq]
  have h_eq : (μ (A i)) • μ[|A i] = μ.restrict (A i) := by
    change (μ (A i)) • ((μ (A i))⁻¹ • μ.restrict (A i)) = μ.restrict (A i)
    rw [smul_smul, ENNReal.mul_inv_cancel (hA0 i) (measure_ne_top μ (A i)), one_smul]
  rw [Set.inter_comm (A i) (G i), ← Measure.restrict_restrict (hFm₀ _ (hG i)), ← h_eq,
    Measure.restrict_smul, integral_smul_measure, smul_eq_mul,
    ← cond_mul_eq_inter (hAm i), ENNReal.toReal_mul, mul_comm]
  congr 1
  exact hZ_eq i

private lemma cond_setIntegral_of_sup_setIntegral {m₀ : MeasurableSpace Ω} (μ : Measure[m₀] Ω)
    [IsFiniteMeasure μ] {ℓ : ℕ} {A : Fin ℓ → Set Ω} (hAm : ∀ i, MeasurableSet[m₀] (A i))
    (hA0 : ∀ i, μ (A i) ≠ 0) {F : MeasurableSpace Ω} (hFm₀ : F ≤ m₀)
    {s : Set Ω} {Z Z_i : Ω → ℝ} (i : Fin ℓ) (hEq : EqOn Z_i Z (A i))
    (hZ_eq : ∀ t, MeasurableSet[F ⊔ labelSigma A] t → μ.real (t ∩ s) = ∫ ω in t, Z ω ∂μ)
    {t : Set Ω} (ht : MeasurableSet[F] t) :
    (μ[|A i]).real (t ∩ s) = ∫ ω in t, Z_i ω ∂μ[|A i] := by
  have ht_sup : MeasurableSet[F ⊔ labelSigma A] (A i ∩ t) :=
    ((le_sup_right : labelSigma A ≤ F ⊔ labelSigma A) _
      (measurableSet_labelSigma_of_mem i)).inter ((le_sup_left : F ≤ F ⊔ labelSigma A) _ ht)
  rw [setIntegral_congr_ae (hFm₀ _ ht)
    ((ae_mem_cond μ (hAm i)).mono fun ω hω _ ↦ hEq hω)]
  conv_rhs => change ∫ ω in t, Z ω ∂((μ (A i))⁻¹ • μ.restrict (A i))
  rw [Measure.restrict_smul, integral_smul_measure, Measure.restrict_restrict (hFm₀ _ ht),
    Set.inter_comm t (A i), smul_eq_mul, ENNReal.toReal_inv, ← hZ_eq (A i ∩ t) ht_sup,
    Set.inter_assoc, measureReal_def, measureReal_def, ← cond_mul_eq_inter (hAm i),
    ENNReal.toReal_mul, mul_comm,
    mul_inv_cancel_right₀ (ENNReal.toReal_pos (hA0 i) (measure_ne_top μ (A i))).ne']

end Helpers

section SpecialCasesAndSup

variable {Ω : Type*}

/-- Monotonicity in the ambient feature `σ`-algebra: `(F, H)`-SJS implies `(F, H')`-SJS
for any intermediate `σ`-algebra `F ≤ H' ≤ H`. -/
theorem IsSparseJointShift.mono_subalgebra {m₀ : MeasurableSpace Ω}
    {P Q : Measure[m₀] Ω} {F H H' : MeasurableSpace Ω} {ℓ : ℕ} {A : Fin ℓ → Set Ω}
    (hSJS : IsSparseJointShift P Q F H A) (hFH' : F ≤ H') (hH'H : H' ≤ H) :
    IsSparseJointShift P Q F H' A := by
  rw [isSparseJointShift_def] at hSJS ⊢
  exact ⟨hFH', fun i s hs ↦ hSJS.2 i s (hH'H s hs)⟩

/-- Any pair of source and target distributions under the classification setting satisfies
`(H, H)`-SJS. -/
theorem isSparseJointShift_self {m₀ : MeasurableSpace Ω}
    {P Q : Measure[m₀] Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {H : MeasurableSpace Ω} {ℓ : ℕ} {A : Fin ℓ → Set Ω}
    (h : IsClassificationSetting m₀ P Q H A) :
    IsSparseJointShift P Q H H A := by
  rw [isSparseJointShift_def]
  refine ⟨le_rfl, fun i s hs ↦ ?_⟩
  have := h.isProbabilityMeasure_cond_source i
  have := h.isProbabilityMeasure_cond_target i
  have hs₀ : MeasurableSet[m₀] s := h.sub_sigma s hs
  refine ⟨s.indicator (fun _ ↦ (1 : ℝ)), measurable_const.indicator hs,
    (integrable_const (1 : ℝ)).indicator hs₀, (integrable_const (1 : ℝ)).indicator hs₀,
    fun t _ ↦ ?_⟩
  constructor <;>
  · rw [setIntegral_indicator hs₀, setIntegral_const, smul_eq_mul, mul_one]

/-- Sparse joint shift with respect to the trivial `σ`-algebra `⊥` coincides with prior
probability shift (label shift). -/
theorem isSparseJointShift_bot_iff_isPriorProbShift {m₀ : MeasurableSpace Ω}
    {P Q : Measure[m₀] Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {H : MeasurableSpace Ω} {ℓ : ℕ} {A : Fin ℓ → Set Ω}
    (h : IsClassificationSetting m₀ P Q H A) :
    IsSparseJointShift P Q ⊥ H A ↔ IsPriorProbShift P Q H A := by
  rw [isSparseJointShift_def, isPriorProbShift_def]
  constructor
  · rintro ⟨_, hSJS⟩ i s hs
    have := h.isProbabilityMeasure_cond_source i
    have := h.isProbabilityMeasure_cond_target i
    obtain ⟨Z, hZm, _, _, hZeq⟩ := hSJS i s hs
    obtain ⟨c, rfl⟩ := eq_const_of_measurable_bot hZm
    have hPQ := hZeq Set.univ (@MeasurableSet.univ Ω ⊥)
    have hP_real : (P[|A i]).real s = c := by simpa [setIntegral_const] using hPQ.1
    have hQ_real : (Q[|A i]).real s = c := by simpa [setIntegral_const] using hPQ.2
    have h_eq := hQ_real.trans hP_real.symm
    rw [measureReal_def, measureReal_def,
      ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)] at h_eq
    exact h_eq
  · intro hPPS
    refine ⟨bot_le, fun i s hs ↦ ?_⟩
    have := h.isProbabilityMeasure_cond_source i
    have := h.isProbabilityMeasure_cond_target i
    refine ⟨fun _ ↦ (P[|A i]).real s, measurable_const, integrable_const _, integrable_const _,
      fun t ht ↦ ?_⟩
    rcases MeasurableSpace.measurableSet_bot_iff.mp ht with rfl | rfl
    · simp
    · have hQP_real : (Q[|A i]).real s = (P[|A i]).real s := by
        rw [measureReal_def, measureReal_def, hPPS i s hs]
      simp [hQP_real]

/-- Any real-valued function measurable with respect to `F ⊔ labelSigma A` agrees on each atom
`A i` of a countable measurable partition `A` with an `F`-measurable function. -/
theorem exists_measurable_eqOn_of_measurable_sup_labelSigma {ι : Type*} [Countable ι]
    (F : MeasurableSpace Ω) {A : ι → Set Ω}
    (hdisj : Pairwise (Disjoint on A)) (huniv : (⋃ i, A i) = Set.univ)
    {Z : Ω → ℝ} (hZ : Measurable[F ⊔ labelSigma A] Z) (i : ι) :
    ∃ Z_i : Ω → ℝ, @Measurable Ω ℝ F _ Z_i ∧ Set.EqOn Z_i Z (A i) := by
  classical
  have hS : ∀ q : ℚ, MeasurableSet[F ⊔ labelSigma A] {ω | Z ω ≤ (q : ℝ)} := fun q ↦
    hZ (measurableSet_Iic : MeasurableSet (Set.Iic (q : ℝ)))
  choose G hGm hGeq using fun q : ℚ ↦ (sup_labelSigma_measurableSet_iff F hdisj huniv _).1 (hS q)
  let H : ℚ → Set Ω := fun q ↦ ⋂ r : ℚ, ⋂ (_ : q ≤ r), G r i
  have hHm : ∀ q : ℚ, MeasurableSet[F] (H q) := fun q ↦
    MeasurableSet.iInter fun r ↦ MeasurableSet.iInter fun _ ↦ hGm r i
  have hHmono : Monotone H := by
    intro q₁ q₂ hq ω hω
    simp only [H, mem_iInter] at hω ⊢
    exact fun r hqr ↦ hω r (hq.trans hqr)
  have hH_iff : ∀ ω ∈ A i, ∀ q : ℚ, ω ∈ H q ↔ Z ω ≤ (q : ℝ) := by
    intro ω hωAi q
    constructor
    · intro hωH
      have hωGq : ω ∈ G q i := mem_iInter.1 (mem_iInter.1 hωH q) le_rfl
      have hωS : ω ∈ ⋃ j, A j ∩ G q j := mem_iUnion.2 ⟨i, hωAi, hωGq⟩
      rwa [← hGeq q] at hωS
    · intro hZq
      refine mem_iInter.2 fun r ↦ mem_iInter.2 fun hqr ↦ ?_
      have hZr : ω ∈ {ω | Z ω ≤ (r : ℝ)} := hZq.trans (Rat.cast_mono hqr)
      rw [hGeq r] at hZr
      obtain ⟨j, hωAj, hωGj⟩ := mem_iUnion.1 hZr
      have hji : j = i := by
        by_contra hne
        exact (hdisj hne).le_bot ⟨hωAj, hωAi⟩
      exact hji ▸ hωGj
  let U : Set Ω := ⋃ q : ℚ, H q
  let L : Set Ω := ⋂ q : ℚ, H q
  have hULm : MeasurableSet[F] (U \ L) := (MeasurableSet.iUnion hHm).diff (MeasurableSet.iInter hHm)
  let Z_i : Ω → ℝ :=
    fun ω ↦ if ω ∈ U \ L then sInf ((fun q : ℚ ↦ (q : ℝ)) '' {q : ℚ | ω ∈ H q}) else 0
  have h_le_iff : ∀ ω ∈ U \ L, ∀ c : ℝ, Z_i ω ≤ c ↔ ∀ q : ℚ, c < (q : ℝ) → ω ∈ H q := by
    intro ω ⟨hωU, hωL⟩ c
    let S_ω : Set ℝ := (fun q : ℚ ↦ (q : ℝ)) '' {q : ℚ | ω ∈ H q}
    have hS_ne : S_ω.Nonempty := by
      obtain ⟨q, hq⟩ := mem_iUnion.1 hωU
      exact ⟨(q : ℝ), q, hq, rfl⟩
    have hS_bdd : BddBelow S_ω := by
      obtain ⟨q₀, hq₀⟩ : ∃ q₀ : ℚ, ω ∉ H q₀ := by
        by_contra! hall
        exact hωL (mem_iInter.2 hall)
      refine ⟨(q₀ : ℝ), ?_⟩
      rintro _ ⟨q, hq, rfl⟩
      by_contra! hlt
      exact hq₀ (hHmono (Rat.cast_le.1 hlt.le) hq)
    have hZ_eq : Z_i ω = sInf S_ω := by
      simp only [Z_i, S_ω, mem_sdiff, hωU, hωL, not_false_eq_true, and_self, ↓reduceIte]
    rw [hZ_eq]
    constructor
    · intro hsInf q hcq
      obtain ⟨_, ⟨q₁, hq₁, rfl⟩, hq₁q⟩ := (csInf_lt_iff hS_bdd hS_ne).1 (hsInf.trans_lt hcq)
      exact hHmono (Rat.cast_le.1 hq₁q.le) hq₁
    · intro hforall
      refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      obtain ⟨q, hcq, hqce⟩ := exists_rat_btwn (lt_add_of_pos_right c hε)
      exact (csInf_le hS_bdd ⟨q, hforall q hcq, rfl⟩).trans_lt hqce
  have hZ_meas : @Measurable Ω ℝ F _ Z_i := by
    refine measurable_of_Iic fun c ↦ ?_
    have h_eq : Z_i ⁻¹' Set.Iic c =
        ((U \ L) ∩ ⋂ q : ℚ, ⋂ (_ : c < (q : ℝ)), H q) ∪
          (if 0 ≤ c then (U \ L)ᶜ else ∅) := by
      ext ω
      simp only [mem_preimage, mem_Iic, mem_union, mem_inter_iff, mem_iInter]
      by_cases hω : ω ∈ U \ L
      · simp only [hω, true_and]
        refine ⟨fun hle ↦ Or.inl fun q hcq ↦ (h_le_iff ω hω c).1 hle q hcq, ?_⟩
        rintro (h | h)
        · exact (h_le_iff ω hω c).2 h
        · split_ifs at h <;> simp_all
      · have hZ0 : Z_i ω = 0 := by simp only [Z_i, hω, ↓reduceIte]
        simp only [hω, false_and, false_or, hZ0]
        split_ifs with h0 <;> simp [h0, hω]
    rw [h_eq]
    refine (hULm.inter (MeasurableSet.iInter fun q ↦
      MeasurableSet.iInter fun _ ↦ hHm q)).union ?_
    split_ifs
    · exact hULm.compl
    · exact @MeasurableSet.empty Ω F
  refine ⟨Z_i, hZ_meas, fun ω hωAi ↦ ?_⟩
  have hωU : ω ∈ U := by
    obtain ⟨q, hq⟩ := exists_rat_gt (Z ω)
    exact mem_iUnion.2 ⟨q, (hH_iff ω hωAi q).2 hq.le⟩
  have hωL : ω ∉ L := fun hL ↦ by
    obtain ⟨q, hq⟩ := exists_rat_lt (Z ω)
    exact hq.not_ge ((hH_iff ω hωAi q).1 (mem_iInter.1 hL q))
  have hωUL : ω ∈ U \ L := ⟨hωU, hωL⟩
  refine le_antisymm ((h_le_iff ω hωUL (Z ω)).2 fun q hZq ↦ (hH_iff ω hωAi q).2 hZq.le) ?_
  have h_ne : ((fun q : ℚ ↦ (q : ℝ)) '' {q : ℚ | ω ∈ H q}).Nonempty := by
    obtain ⟨q, hq⟩ := mem_iUnion.1 hωU
    exact ⟨(q : ℝ), q, hq, rfl⟩
  simp only [Z_i, hωUL, ↓reduceIte]
  refine le_csInf h_ne ?_
  rintro _ ⟨q, hq, rfl⟩
  exact (hH_iff ω hωAi q).1 hq

/-- Sparse joint shift is equivalent to existence of a common `σ(F ∪ A)`-measurable version of
`P[s | σ(F ∪ A)]` and `Q[s | σ(F ∪ A)]` for every feature event `s ∈ H`. -/
theorem isSparseJointShift_iff_common_version_sup_labelSigma {m₀ : MeasurableSpace Ω}
    {P Q : Measure[m₀] Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {F H : MeasurableSpace Ω} (hFH : F ≤ H) {ℓ : ℕ} {A : Fin ℓ → Set Ω}
    (h : IsClassificationSetting m₀ P Q H A) :
    IsSparseJointShift P Q F H A ↔
      ∀ s : Set Ω, MeasurableSet[H] s →
        ∃ Z : Ω → ℝ, @Measurable Ω ℝ (F ⊔ labelSigma A) _ Z ∧
          Integrable Z P ∧ Integrable Z Q ∧
          ∀ t : Set Ω, MeasurableSet[F ⊔ labelSigma A] t →
            P.real (t ∩ s) = ∫ ω in t, Z ω ∂P ∧
            Q.real (t ∩ s) = ∫ ω in t, Z ω ∂Q := by
  have hFm₀ : F ≤ m₀ := hFH.trans h.sub_sigma
  rw [isSparseJointShift_def]
  constructor
  · rintro ⟨_, hSJS⟩ s hs
    have hs₀ : MeasurableSet[m₀] s := h.sub_sigma s hs
    choose Z_fam hZ_meas hZ_intP hZ_intQ hZ_eq using fun i ↦ hSJS i s hs
    refine ⟨fun ω ↦ ∑ i : Fin ℓ, (A i).indicator (Z_fam i) ω,
      Finset.measurable_sum Finset.univ fun i _ ↦ ((hZ_meas i).mono le_sup_left le_rfl).indicator
        ((le_sup_right : labelSigma A ≤ F ⊔ labelSigma A) _ (measurableSet_labelSigma_of_mem i)),
      integrable_finset_sum_univ P (fun i ↦ (integrable_indicator_iff (h.measurable_class i)).2
        (integrable_restrict_of_integrable_cond P (h.pos_source_ne_zero i) (hZ_intP i))),
      integrable_finset_sum_univ Q (fun i ↦ (integrable_indicator_iff (h.measurable_class i)).2
        (integrable_restrict_of_integrable_cond Q (h.pos_target_ne_zero i) (hZ_intQ i))),
      fun t ht ↦ ?_⟩
    obtain ⟨G, hG, rfl⟩ :=
      (sup_labelSigma_measurableSet_iff F h.pairwise_disjoint h.iUnion_eq_univ t).1 ht
    exact ⟨setIntegral_sum_indicator_cond P h.measurable_class h.pairwise_disjoint
        h.pos_source_ne_zero hFm₀ hG hZ_intP hs₀ (fun i ↦ (hZ_eq i (G i) (hG i)).1),
      setIntegral_sum_indicator_cond Q h.measurable_class h.pairwise_disjoint
        h.pos_target_ne_zero hFm₀ hG hZ_intQ hs₀ (fun i ↦ (hZ_eq i (G i) (hG i)).2)⟩
  · intro h_sup
    refine ⟨hFH, fun i s hs ↦ ?_⟩
    obtain ⟨Z, hZ_meas, hZ_intP, hZ_intQ, hZ_eq⟩ := h_sup s hs
    obtain ⟨Z_i, hZim, hEq⟩ := exists_measurable_eqOn_of_measurable_sup_labelSigma F
      h.pairwise_disjoint h.iUnion_eq_univ hZ_meas i
    refine ⟨Z_i, hZim,
      (integrable_cond_of_integrable P (h.pos_source_ne_zero i) hZ_intP).congr
        ((ae_mem_cond P (h.measurable_class i)).mono fun ω hω ↦ (hEq hω).symm),
      (integrable_cond_of_integrable Q (h.pos_target_ne_zero i) hZ_intQ).congr
        ((ae_mem_cond Q (h.measurable_class i)).mono fun ω hω ↦ (hEq hω).symm),
      fun t ht ↦ ⟨cond_setIntegral_of_sup_setIntegral P h.measurable_class h.pos_source_ne_zero hFm₀
          i hEq (fun u hu ↦ (hZ_eq u hu).1) ht,
        cond_setIntegral_of_sup_setIntegral Q h.measurable_class h.pos_target_ne_zero hFm₀
          i hEq (fun u hu ↦ (hZ_eq u hu).2) ht⟩⟩

/-- Under `Q|_{σ(H ∪ A)} ≪ P|_{σ(H ∪ A)}`, `(F, H)`-SJS holds iff
`Q[H | σ(F ∪ A)] =ᵐ[Q] P[H | σ(F ∪ A)]` for all `H`-measurable events. -/
theorem IsAbsContSetting.isSparseJointShift_iff_condExp_sup_labelSigma
    {m₀ : MeasurableSpace Ω} {P Q : Measure[m₀] Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {F H : MeasurableSpace Ω} (hFH : F ≤ H) {ℓ : ℕ} {A : Fin ℓ → Set Ω}
    (h : IsAbsContSetting m₀ P Q H A) :
    IsSparseJointShift P Q F H A ↔
      ∀ s : Set Ω, MeasurableSet[H] s →
        Q[s.indicator (fun _ ↦ (1 : ℝ)) | F ⊔ labelSigma A] =ᵐ[Q]
          P[s.indicator (fun _ ↦ (1 : ℝ)) | F ⊔ labelSigma A] := by
  have hFL_le : F ⊔ labelSigma A ≤ m₀ :=
    (sup_le_sup_right hFH (labelSigma A)).trans h.toIsClassificationSetting.sup_le
  have hac_FL : Q.trim hFL_le ≪ P.trim hFL_le :=
    ac_trim_of_le (sup_le_sup_right hFH (labelSigma A)) h.toIsClassificationSetting.sup_le h.ac_sup
  rw [isSparseJointShift_iff_common_version_sup_labelSigma hFH h.toIsClassificationSetting]
  exact forall_congr' fun s ↦ imp_congr_right fun hs ↦
    (ae_eq_condExp_indicator_iff_common_version hFL_le hac_FL (h.sub_sigma s hs)).symm

/-- Sub-`σ`-algebra generated by a subset `I` of coordinates is contained in `σ(X)`. -/
theorem comap_subFeatures_le {ι α : Type*} [MeasurableSpace α]
    (X : Ω → ι → α) (I : Set ι) :
    MeasurableSpace.comap (fun ω (i : I) ↦ X ω i) inferInstance ≤
      MeasurableSpace.comap X inferInstance := by
  change MeasurableSpace.comap ((fun (x : ι → α) (i : I) ↦ x i) ∘ X) inferInstance ≤ _
  rw [← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (measurable_pi_iff.2 fun i ↦ measurable_pi_apply i.1).comap_le

/-- Monotonicity of coordinate sub-`σ`-algebras under index inclusion `I ⊆ J`. -/
theorem comap_subFeatures_mono {ι α : Type*} [MeasurableSpace α]
    (X : Ω → ι → α) {I J : Set ι} (hIJ : I ⊆ J) :
    MeasurableSpace.comap (fun ω (i : I) ↦ X ω i) inferInstance ≤
      MeasurableSpace.comap (fun ω (j : J) ↦ X ω j) inferInstance := by
  change MeasurableSpace.comap
    ((fun (x : J → α) (i : I) ↦ x ⟨i.1, hIJ i.2⟩) ∘ fun ω (j : J) ↦ X ω j) inferInstance ≤ _
  rw [← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono
    (measurable_pi_iff.2 fun i ↦ measurable_pi_apply (⟨i.1, hIJ i.2⟩ : J)).comap_le

/-- Partitioning the index set into `I` and `Iᶜ` splits `σ(X)` as the join
`σ(X_i, i ∈ I) ⊔ σ(X_i, i ∉ I)`. -/
theorem comap_features_eq_sup_partition {ι α : Type*} [MeasurableSpace α]
    (X : Ω → ι → α) (I : Set ι) :
    MeasurableSpace.comap X inferInstance =
      MeasurableSpace.comap (fun ω (i : I) ↦ X ω i) inferInstance ⊔
        MeasurableSpace.comap (fun ω (i : ↥(Iᶜ)) ↦ X ω i) inferInstance := by
  refine le_antisymm ?_ (sup_le (comap_subFeatures_le X I) (comap_subFeatures_le X Iᶜ))
  rw [MeasurableSpace.comap_process_pi (fun i ω ↦ X ω i)]
  refine iSup_le fun i ↦ ?_
  by_cases hi : i ∈ I
  · have h_eq : (fun ω ↦ X ω i) = (fun (x : I → α) ↦ x ⟨i, hi⟩) ∘ fun ω (j : I) ↦ X ω j := rfl
    rw [h_eq, ← MeasurableSpace.comap_comp]
    exact (MeasurableSpace.comap_mono (measurable_pi_apply (⟨i, hi⟩ : I)).comap_le).trans
      le_sup_left
  · have h_eq :
        (fun ω ↦ X ω i) = (fun (x : ↥(Iᶜ) → α) ↦ x ⟨i, hi⟩) ∘ fun ω (j : ↥(Iᶜ)) ↦ X ω j := rfl
    rw [h_eq, ← MeasurableSpace.comap_comp]
    exact (MeasurableSpace.comap_mono (measurable_pi_apply (⟨i, hi⟩ : ↥(Iᶜ))).comap_le).trans
      le_sup_right

/-- The `σ`-algebra generated by the norm `‖X‖` is contained in `σ(X)`. -/
theorem comap_norm_features_le {ι : Type*} [Fintype ι] (X : Ω → ι → ℝ) :
    MeasurableSpace.comap (fun ω ↦ ‖X ω‖) inferInstance ≤
      MeasurableSpace.comap X inferInstance :=
  (measurable_norm.comp (measurable_iff_comap_le.2 le_rfl)).comap_le

/-- The `σ`-algebra generated by the Euclidean norm `√(∑ i, (X i)^2)` is contained in
`σ(X)`. -/
theorem comap_euclideanNorm_features_le {ι : Type*} [Fintype ι] (X : Ω → ι → ℝ) :
    MeasurableSpace.comap (fun ω ↦ Real.sqrt (∑ i : ι, (X ω i) ^ 2)) inferInstance ≤
      MeasurableSpace.comap X inferInstance :=
  ((Finset.measurable_sum Finset.univ fun i _ ↦
    ((measurable_pi_apply i).comp (measurable_iff_comap_le.2 le_rfl)).pow_const 2).sqrt).comap_le

end SpecialCasesAndSup

section DensityCharacterization

variable {Ω : Type*}

/-- If `Q = P.withDensity φ` and `Q[M | G] =ᵐ[Q] P[M | G]` for all `m₀`-measurable `M`, then
`P⁻[φ | G]` is a `G`-measurable density of `Q` with respect to `P`. -/
theorem withDensity_condLExp_eq_of_condExp_eq {m₀ G : MeasurableSpace Ω} (hm : G ≤ m₀)
    {P Q : Measure[m₀] Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {φ : Ω → ℝ≥0∞} (hφm : Measurable[m₀] φ) (hφ : Q = P.withDensity φ)
    (hce : ∀ M : Set Ω, MeasurableSet[m₀] M →
      Q[M.indicator (fun _ ↦ (1 : ℝ)) | G] =ᵐ[Q]
        P[M.indicator (fun _ ↦ (1 : ℝ)) | G]) :
    Q = P.withDensity P⁻[φ | G] := by
  have : @SigmaFinite Ω G (P.trim hm) :=
    @IsFiniteMeasure.toSigmaFinite Ω G _ (isFiniteMeasure_trim hm)
  have : @SigmaFinite Ω G (Q.trim hm) :=
    @IsFiniteMeasure.toSigmaFinite Ω G _ (isFiniteMeasure_trim hm)
  have hac : Q.trim hm ≪ P.trim hm := hφ ▸ (withDensity_absolutelyContinuous P φ).trim hm
  refine @Measure.ext Ω m₀ _ _ fun M hM ↦ ?_
  have h_enn_eq : Q⁻[M.indicator (fun _ ↦ (1 : ℝ≥0∞)) | G] =ᵐ[Q]
      P⁻[M.indicator (fun _ ↦ (1 : ℝ≥0∞)) | G] := by
    have h_ind_ofReal : (M.indicator (fun _ ↦ (1 : ℝ≥0∞))) =
        fun ω ↦ ENNReal.ofReal (M.indicator (fun _ ↦ (1 : ℝ)) ω) := by
      ext ω; by_cases hω : ω ∈ M <;> simp [hω]
    rw [h_ind_ofReal]
    exact (condLExp_ofReal_ae_eq_iff_condExp_ae_eq hm hac
      ((integrable_const (1 : ℝ)).indicator hM) ((integrable_const (1 : ℝ)).indicator hM)
      (Filter.Eventually.of_forall fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
      (Filter.Eventually.of_forall fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)).2
      (hce M hM)
  have h_chain : Q M = ∫⁻ ω in M, P⁻[φ | G] ω ∂P := by
    calc Q M
      _ = ∫⁻ ω, M.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω ∂Q := (lintegral_indicator_one hM).symm
      _ = ∫⁻ ω, Q⁻[M.indicator (fun _ ↦ (1 : ℝ≥0∞)) | G] ω ∂Q := (lintegral_condLExp hm Q _).symm
      _ = ∫⁻ ω, P⁻[M.indicator (fun _ ↦ (1 : ℝ≥0∞)) | G] ω ∂Q := lintegral_congr_ae h_enn_eq
      _ = ∫⁻ ω, P⁻[M.indicator (fun _ ↦ (1 : ℝ≥0∞)) | G] ω * φ ω ∂P := by
          rw [hφ, lintegral_withDensity_eq_lintegral_mul₀ hφm.aemeasurable
            (measurable_condLExp' G P _).aemeasurable]
          exact lintegral_congr fun ω ↦ mul_comm _ _
      _ = ∫⁻ ω, P⁻[φ | G] ω * P⁻[M.indicator (fun _ ↦ (1 : ℝ≥0∞)) | G] ω ∂P := by
          rw [← TauCeti.MeasureTheory.lintegral_mul_condLExp hm hφm.aemeasurable
            (measurable_condLExp G P _)]
          exact lintegral_congr fun ω ↦ mul_comm _ _
      _ = ∫⁻ ω, P⁻[φ | G] ω * M.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω ∂P :=
          TauCeti.MeasureTheory.lintegral_mul_condLExp hm
            (measurable_const.indicator hM).aemeasurable (measurable_condLExp G P φ)
      _ = ∫⁻ ω in M, P⁻[φ | G] ω ∂P := by
          rw [← lintegral_indicator hM]
          refine lintegral_congr fun ω ↦ ?_
          by_cases hω : ω ∈ M <;> simp [hω]
  rw [h_chain, @withDensity_apply Ω m₀ P P⁻[φ | G] M hM]

/-- Under `Q ≪ P`, `Q` admits a `G`-measurable density with respect to `P` iff
`Q[M | G] =ᵐ[Q] P[M | G]` for every `m₀`-measurable event `M`. -/
theorem exists_condExp_density_iff_condExp_eq {m₀ G : MeasurableSpace Ω} (hm : G ≤ m₀)
    {P Q : Measure[m₀] Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hac : Q ≪ P) :
    (∃ g : Ω → ℝ≥0∞, Measurable[G] g ∧ Q = P.withDensity g) ↔
      ∀ M : Set Ω, MeasurableSet[m₀] M →
        Q[M.indicator (fun _ ↦ (1 : ℝ)) | G] =ᵐ[Q]
          P[M.indicator (fun _ ↦ (1 : ℝ)) | G] := by
  have : @SigmaFinite Ω G (P.trim hm) :=
    @IsFiniteMeasure.toSigmaFinite Ω G _ (isFiniteMeasure_trim hm)
  constructor
  · rintro ⟨g, hg, hQ⟩ M hM
    have hgm : Measurable[m₀] g := hg.mono hm le_rfl
    have hfin : @IsFiniteMeasure Ω m₀ (P.withDensity g) := hQ ▸ inferInstance
    have h_mass : ∫⁻ ω, g ω ∂P ≠ ∞ := by
      rw [← setLIntegral_univ, ← @withDensity_apply Ω m₀ P g Set.univ MeasurableSet.univ, ← hQ]
      exact measure_ne_top Q Set.univ
    have hg_int : Integrable (fun ω ↦ (g ω).toReal) P :=
      integrable_toReal_of_lintegral_ne_top hgm.aemeasurable h_mass
    have h_pos : ∀ᵐ ω ∂Q, 0 < P[fun y ↦ (g y).toReal | G] ω := by
      rw [hQ]
      exact condExp_toReal_pos_withDensity hm hgm.aemeasurable
    have h_den_P : P[fun y ↦ (g y).toReal | G] =ᵐ[P] fun y ↦ (g y).toReal :=
      (condExp_of_stronglyMeasurable hm (ENNReal.measurable_toReal.comp hg).stronglyMeasurable
        hg_int).eventuallyEq
    have h_prod_int : Integrable (fun y ↦ (g y).toReal * M.indicator (fun _ ↦ (1 : ℝ)) y) P := by
      refine hg_int.mono' ((ENNReal.measurable_toReal.comp hgm).mul
        (measurable_const.indicator hM)).stronglyMeasurable.aestronglyMeasurable ?_
      filter_upwards with y
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      by_cases hy : y ∈ M <;> simp [hy, ENNReal.toReal_nonneg]
    have h_num_P : P[fun y ↦ (g y).toReal * M.indicator (fun _ ↦ (1 : ℝ)) y | G] =ᵐ[P]
        fun y ↦ (g y).toReal * P[M.indicator (fun _ ↦ (1 : ℝ)) | G] y :=
      condExp_mul_of_stronglyMeasurable_left (f := fun y ↦ (g y).toReal)
        (ENNReal.measurable_toReal.comp hg).stronglyMeasurable h_prod_int
        ((integrable_const (1 : ℝ)).indicator hM)
    have h_wd : Q[M.indicator (fun _ ↦ (1 : ℝ)) | G] =ᵐ[Q]
        fun ω ↦ P[fun y ↦ (g y).toReal * M.indicator (fun _ ↦ (1 : ℝ)) y | G] ω /
          P[fun y ↦ (g y).toReal | G] ω := by
      have hM_int_wd : Integrable (M.indicator (fun _ ↦ (1 : ℝ))) (P.withDensity g) := by
        rw [← hQ]; exact (integrable_const (1 : ℝ)).indicator hM
      have h1 := MeasureTheory.condExp_withDensity_eq_div (μ := P) (w := g)
        (f := M.indicator (fun _ ↦ (1 : ℝ))) hm hgm.aemeasurable hM_int_wd
      rwa [← hQ] at h1
    filter_upwards [h_wd, h_pos, hac.ae_eq h_den_P, hac.ae_eq h_num_P] with ω hwd hpos hden hnum
    have hg_ne0 : (g ω).toReal ≠ 0 := hden ▸ hpos.ne'
    rw [hwd, hnum, hden, mul_div_cancel_left₀ _ hg_ne0]
  · intro hce
    exact ⟨P⁻[Q.rnDeriv P | G], measurable_condLExp G P _,
      withDensity_condLExp_eq_of_condExp_eq hm (Measure.measurable_rnDeriv Q P)
        (Measure.withDensity_rnDeriv_eq Q P hac).symm hce⟩

/-- Real-valued version of `\label{le:measurable}` for an explicit nonnegative density `φ`:
`P[φ | G]` is a `G`-measurable real density of `Q` with respect to `P`. -/
theorem withDensity_ofReal_condExp_eq_of_condExp_eq {m₀ G : MeasurableSpace Ω} (hm : G ≤ m₀)
    {P Q : Measure[m₀] Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {φ : Ω → ℝ} (hφm : Measurable[m₀] φ) (hφnn : ∀ ω, 0 ≤ φ ω)
    (hφ : Q = P.withDensity (fun ω ↦ ENNReal.ofReal (φ ω)))
    (hce : ∀ M : Set Ω, MeasurableSet[m₀] M →
      Q[M.indicator (fun _ ↦ (1 : ℝ)) | G] =ᵐ[Q]
        P[M.indicator (fun _ ↦ (1 : ℝ)) | G]) :
    Q = P.withDensity (fun ω ↦ ENNReal.ofReal (P[φ | G] ω)) := by
  have hφ_int : Integrable φ P := by
    refine ⟨hφm.stronglyMeasurable.aestronglyMeasurable, ?_⟩
    have h_eq : (∫⁻ ω, ‖φ ω‖ₑ ∂P) = ∫⁻ ω, ENNReal.ofReal (φ ω) ∂P :=
      lintegral_congr fun ω ↦ Real.eNorm_of_nonneg (hφnn ω)
    rw [HasFiniteIntegral, h_eq, ← setLIntegral_univ,
      ← @withDensity_apply Ω m₀ P (fun ω ↦ ENNReal.ofReal (φ ω)) Set.univ MeasurableSet.univ,
      ← hφ]
    exact measure_lt_top Q Set.univ
  exact (withDensity_condLExp_eq_of_condExp_eq hm (ENNReal.measurable_ofReal.comp hφm) hφ hce).trans
    (withDensity_congr_ae (condLExp_ofReal G hφ_int (Filter.Eventually.of_forall hφnn)))

/-- Real-valued characterization of `\label{le:measurable}`: under `Q ≪ P`, `Q` admits a
nonnegative `G`-measurable real density with respect to `P` iff
`Q[M | G] =ᵐ[Q] P[M | G]` for all `m₀`-measurable `M`. -/
theorem exists_real_condExp_density_iff_condExp_eq {m₀ G : MeasurableSpace Ω} (hm : G ≤ m₀)
    {P Q : Measure[m₀] Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hac : Q ≪ P) :
    (∃ g : Ω → ℝ, Measurable[G] g ∧ (∀ ω, 0 ≤ g ω) ∧
      Q = P.withDensity (fun ω ↦ ENNReal.ofReal (g ω))) ↔
      ∀ M : Set Ω, MeasurableSet[m₀] M →
        Q[M.indicator (fun _ ↦ (1 : ℝ)) | G] =ᵐ[Q]
          P[M.indicator (fun _ ↦ (1 : ℝ)) | G] := by
  constructor
  · rintro ⟨g, hg, _, hQ⟩
    exact (exists_condExp_density_iff_condExp_eq hm hac).1
      ⟨fun ω ↦ ENNReal.ofReal (g ω), ENNReal.measurable_ofReal.comp hg, hQ⟩
  · intro hce
    obtain ⟨g, hg, hQ⟩ := (exists_condExp_density_iff_condExp_eq hm hac).2 hce
    have h_mass : ∫⁻ ω, g ω ∂P ≠ ∞ := by
      rw [← setLIntegral_univ, ← @withDensity_apply Ω m₀ P g Set.univ MeasurableSet.univ, ← hQ]
      exact measure_ne_top Q Set.univ
    refine ⟨fun ω ↦ (g ω).toReal, ENNReal.measurable_toReal.comp hg,
      fun _ ↦ ENNReal.toReal_nonneg, hQ.trans (withDensity_congr_ae ?_)⟩
    filter_upwards [ae_lt_top (hg.mono hm le_rfl) h_mass] with ω hω
    exact (ENNReal.ofReal_toReal hω.ne).symm

end DensityCharacterization

section SJSCharacterizations

variable {Ω : Type*}

/-- Under `Q|_{σ(H ∪ A)} ≪ P|_{σ(H ∪ A)}`, `(F, H)`-SJS is equivalent to
`Q_i[s | F] =ᵐ[Q_i] P_i[s | F]` for all classes `i` and feature events `s ∈ H`. -/
theorem isSparseJointShift_iff_cond_condExp_eq {m₀ : MeasurableSpace Ω}
    {P Q : Measure[m₀] Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {F H : MeasurableSpace Ω} (hFH : F ≤ H) {ℓ : ℕ} {A : Fin ℓ → Set Ω}
    (h : IsAbsContSetting m₀ P Q H A) :
    IsSparseJointShift P Q F H A ↔
      ∀ (i : Fin ℓ) (s : Set Ω), MeasurableSet[H] s →
        (Q[|A i])[s.indicator (fun _ ↦ (1 : ℝ)) | F] =ᵐ[Q[|A i]]
          (P[|A i])[s.indicator (fun _ ↦ (1 : ℝ)) | F] := by
  have hFm₀ : F ≤ m₀ := hFH.trans h.sub_sigma
  rw [isSparseJointShift_def]
  constructor
  · rintro ⟨_, hSJS⟩ i s hs
    have := h.isProbabilityMeasure_cond_source i
    have := h.isProbabilityMeasure_cond_target i
    have hac_i := ac_trim_of_le hFH h.sub_sigma (cond_trim_ac_of_sup_ac h i)
    exact (ae_eq_condExp_indicator_iff_common_version hFm₀ hac_i (h.sub_sigma s hs)).2 (hSJS i s hs)
  · intro hce
    refine ⟨hFH, fun i s hs ↦ ?_⟩
    have := h.isProbabilityMeasure_cond_source i
    have := h.isProbabilityMeasure_cond_target i
    have hac_i := ac_trim_of_le hFH h.sub_sigma (cond_trim_ac_of_sup_ac h i)
    exact (ae_eq_condExp_indicator_iff_common_version hFm₀ hac_i (h.sub_sigma s hs)).1 (hce i s hs)

/-- Equivalence `(i) ↔ (ii)` of `\label{pr:properties}`: `(F, H)`-SJS holds iff
`E_{Q_i}[X | F] =ᵐ[Q_i] E_{P_i}[X | F]` for every `H`-measurable nonnegative `X : Ω → ℝ≥0∞`. -/
theorem isSparseJointShift_iff_condLExp_eq {m₀ : MeasurableSpace Ω}
    {P Q : Measure[m₀] Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {F H : MeasurableSpace Ω} (hFH : F ≤ H) {ℓ : ℕ} {A : Fin ℓ → Set Ω}
    (h : IsAbsContSetting m₀ P Q H A) :
    IsSparseJointShift P Q F H A ↔
      ∀ (i : Fin ℓ) (X : Ω → ℝ≥0∞), Measurable[H] X →
        (Q[|A i])⁻[X | F] =ᵐ[Q[|A i]] (P[|A i])⁻[X | F] := by
  have hFm₀ : F ≤ m₀ := hFH.trans h.sub_sigma
  rw [isSparseJointShift_iff_cond_condExp_eq hFH h]
  constructor
  · intro h_ind i X hXm
    have := h.isProbabilityMeasure_cond_source i
    have := h.isProbabilityMeasure_cond_target i
    have hac_i := ac_trim_of_le hFH h.sub_sigma (cond_trim_ac_of_sup_ac h i)
    have : @SigmaFinite Ω F ((P[|A i]).trim hFm₀) :=
      @IsFiniteMeasure.toSigmaFinite Ω F _ (isFiniteMeasure_trim hFm₀)
    have : @SigmaFinite Ω F ((Q[|A i]).trim hFm₀) :=
      @IsFiniteMeasure.toSigmaFinite Ω F _ (isFiniteMeasure_trim hFm₀)
    have h_ind_enn : ∀ s : Set Ω, MeasurableSet[H] s →
        (Q[|A i])⁻[s.indicator (fun _ ↦ (1 : ℝ≥0∞)) | F] =ᵐ[Q[|A i]]
          (P[|A i])⁻[s.indicator (fun _ ↦ (1 : ℝ≥0∞)) | F] := by
      intro s hs
      have hs₀ : MeasurableSet[m₀] s := h.sub_sigma s hs
      have h_eq : (s.indicator (fun _ ↦ (1 : ℝ≥0∞))) =
          fun ω ↦ ENNReal.ofReal (s.indicator (fun _ ↦ (1 : ℝ)) ω) := by
        ext ω; by_cases hω : ω ∈ s <;> simp [hω]
      rw [h_eq]
      exact (condLExp_ofReal_ae_eq_iff_condExp_ae_eq hFm₀ hac_i
        ((integrable_const (1 : ℝ)).indicator hs₀) ((integrable_const (1 : ℝ)).indicator hs₀)
        (Filter.Eventually.of_forall fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
        (Filter.Eventually.of_forall fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)).2
        (h_ind i s hs)
    have h_sf : ∀ φ : @SimpleFunc Ω H ℝ≥0∞,
        (Q[|A i])⁻[φ | F] =ᵐ[Q[|A i]] (P[|A i])⁻[φ | F] := by
      intro φ
      induction φ using SimpleFunc.induction with
      | @const c s hs =>
        have h_pw : (⇑(@SimpleFunc.piecewise Ω ℝ≥0∞ H s hs
            (@SimpleFunc.const Ω ℝ≥0∞ H c) (@SimpleFunc.const Ω ℝ≥0∞ H 0))) =
            c • s.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
          ext ω; by_cases hω : ω ∈ s <;> simp [hω]
        rw [h_pw]
        have hs₀ : MeasurableSet[m₀] s := h.sub_sigma s hs
        have hQ_sm := condLExp_smul (P := Q[|A i]) (mΩ := F)
          (s.indicator (fun _ ↦ (1 : ℝ≥0∞)))
          (measurable_const.indicator hs₀).aemeasurable c
        have hP_sm_Q := ae_ac_transfer_of_measurable hFm₀ hac_i
          (measurable_condLExp F (P[|A i]) _)
          (measurable_const.smul (measurable_condLExp F (P[|A i]) _))
          (condLExp_smul (P := P[|A i]) (mΩ := F) (s.indicator (fun _ ↦ (1 : ℝ≥0∞)))
            (measurable_const.indicator hs₀).aemeasurable c)
        filter_upwards [hQ_sm, hP_sm_Q, h_ind_enn s hs] with ω hQω hPω hind
        rw [hQω, hPω]; simp [hind]
      | @add f g _ ihf ihg =>
        have hfm : Measurable[m₀] (fun ω ↦ f ω) :=
          (@SimpleFunc.measurable Ω ℝ≥0∞ H _ f).mono h.sub_sigma le_rfl
        have hQ_add := condLExp_add_left (P := Q[|A i]) (mΩ := F) (fun ω ↦ g ω) hfm.aemeasurable
        have hP_add_Q := ae_ac_transfer_of_measurable hFm₀ hac_i
          (measurable_condLExp F (P[|A i]) _)
          ((measurable_condLExp F (P[|A i]) _).add (measurable_condLExp F (P[|A i]) _))
          (condLExp_add_left (P := P[|A i]) (mΩ := F) (fun ω ↦ g ω) hfm.aemeasurable)
        filter_upwards [hQ_add, hP_add_Q, ihf, ihg] with ω hQω hPω hfω hgω
        change (Q[|A i])⁻[(f : Ω → ℝ≥0∞) + (g : Ω → ℝ≥0∞) | F] ω =
          (P[|A i])⁻[(f : Ω → ℝ≥0∞) + (g : Ω → ℝ≥0∞) | F] ω
        rw [hQω, hPω]; simp [hfω, hgω]
    let S : ℕ → @SimpleFunc Ω H ℝ≥0∞ := @SimpleFunc.eapprox Ω H X
    have hS_meas : ∀ n, Measurable[m₀] (fun ω ↦ S n ω) := fun n ↦
      (@SimpleFunc.measurable Ω ℝ≥0∞ H _ (S n)).mono h.sub_sigma le_rfl
    have hS_mono : Monotone (fun n ω ↦ (S n ω : ℝ≥0∞)) := fun m n hmn ω ↦
      SimpleFunc.monotone_eapprox X hmn ω
    have hS_sup : (fun ω ↦ ⨆ n, (S n ω : ℝ≥0∞)) = X :=
      funext fun ω ↦ SimpleFunc.iSup_eapprox_apply hXm ω
    have hQ_lim := condLExp_iSup hFm₀ Q[|A i] hS_meas hS_mono
    have hP_lim_Q := ae_ac_transfer_of_measurable hFm₀ hac_i (measurable_condLExp F (P[|A i]) _)
      (Measurable.iSup fun n ↦ measurable_condLExp F (P[|A i]) _)
      (condLExp_iSup hFm₀ P[|A i] hS_meas hS_mono)
    rw [← hS_sup]
    filter_upwards [hQ_lim, hP_lim_Q, ae_all_iff.2 fun n ↦ h_sf (S n)] with ω hQω hPω hall
    rw [hQω, hPω]
    exact iSup_congr hall
  · intro h_enn i s hs
    have := h.isProbabilityMeasure_cond_source i
    have := h.isProbabilityMeasure_cond_target i
    have hac_i := ac_trim_of_le hFH h.sub_sigma (cond_trim_ac_of_sup_ac h i)
    have hs₀ : MeasurableSet[m₀] s := h.sub_sigma s hs
    have h_eq : (s.indicator (fun _ ↦ (1 : ℝ≥0∞))) =
        fun ω ↦ ENNReal.ofReal (s.indicator (fun _ ↦ (1 : ℝ)) ω) := by
      ext ω; by_cases hω : ω ∈ s <;> simp [hω]
    have h_ce_enn := h_enn i (s.indicator (fun _ ↦ (1 : ℝ≥0∞))) (measurable_const.indicator hs)
    rw [h_eq] at h_ce_enn
    exact (condLExp_ofReal_ae_eq_iff_condExp_ae_eq hFm₀ hac_i
      ((integrable_const (1 : ℝ)).indicator hs₀) ((integrable_const (1 : ℝ)).indicator hs₀)
      (Filter.Eventually.of_forall fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
      (Filter.Eventually.of_forall fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)).1
      h_ce_enn

/-- Integrable nonnegative real-valued corollary of `\label{pr:properties}` (ii):
`(F, H)`-SJS holds iff `E_{Q_i}[X | F] =ᵐ[Q_i] E_{P_i}[X | F]` for all `H`-measurable
nonnegative `X` integrable under both `P_i` and `Q_i`. -/
theorem isSparseJointShift_iff_condExp_eq_of_nonneg {m₀ : MeasurableSpace Ω}
    {P Q : Measure[m₀] Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {F H : MeasurableSpace Ω} (hFH : F ≤ H) {ℓ : ℕ} {A : Fin ℓ → Set Ω}
    (h : IsAbsContSetting m₀ P Q H A) :
    IsSparseJointShift P Q F H A ↔
      ∀ (i : Fin ℓ) (X : Ω → ℝ), Measurable[H] X → (∀ ω, 0 ≤ X ω) →
        Integrable X P[|A i] → Integrable X Q[|A i] →
        (Q[|A i])[X | F] =ᵐ[Q[|A i]] (P[|A i])[X | F] := by
  have hFm₀ : F ≤ m₀ := hFH.trans h.sub_sigma
  constructor
  · intro hSJS i X hXm hXnn hXP hXQ
    have := h.isProbabilityMeasure_cond_source i
    have := h.isProbabilityMeasure_cond_target i
    have hac_i := ac_trim_of_le hFH h.sub_sigma (cond_trim_ac_of_sup_ac h i)
    exact (condLExp_ofReal_ae_eq_iff_condExp_ae_eq hFm₀ hac_i hXP hXQ
      (Filter.Eventually.of_forall hXnn) (Filter.Eventually.of_forall hXnn)).1
      ((isSparseJointShift_iff_condLExp_eq hFH h).1 hSJS i
        (fun ω ↦ ENNReal.ofReal (X ω)) (ENNReal.measurable_ofReal.comp hXm))
  · intro hreal
    rw [isSparseJointShift_iff_cond_condExp_eq hFH h]
    intro i s hs
    have := h.isProbabilityMeasure_cond_source i
    have := h.isProbabilityMeasure_cond_target i
    have hs₀ : MeasurableSet[m₀] s := h.sub_sigma s hs
    exact hreal i (s.indicator (fun _ ↦ (1 : ℝ))) (measurable_const.indicator hs)
      (fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
      ((integrable_const (1 : ℝ)).indicator hs₀) ((integrable_const (1 : ℝ)).indicator hs₀)

/-- Equivalence `(i) ↔ (iii)` of `\label{pr:properties}`: `(F, H)`-SJS holds iff there exists
a sub-`σ`-algebra `G ≤ H` with `H = F ⊔ G` on which `Q_i[G | F] =ᵐ[Q_i] P_i[G | F]` for all
`G ∈ G`. -/
theorem isSparseJointShift_iff_restricted {m₀ : MeasurableSpace Ω}
    {P Q : Measure[m₀] Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {F H : MeasurableSpace Ω} (hFH : F ≤ H) {ℓ : ℕ} {A : Fin ℓ → Set Ω}
    (h : IsAbsContSetting m₀ P Q H A) :
    IsSparseJointShift P Q F H A ↔
      ∃ G : MeasurableSpace Ω, G ≤ H ∧ H = F ⊔ G ∧
        ∀ (i : Fin ℓ) (s : Set Ω), MeasurableSet[G] s →
          (Q[|A i])[s.indicator (fun _ ↦ (1 : ℝ)) | F] =ᵐ[Q[|A i]]
            (P[|A i])[s.indicator (fun _ ↦ (1 : ℝ)) | F] := by
  have hFm₀ : F ≤ m₀ := hFH.trans h.sub_sigma
  rw [isSparseJointShift_iff_cond_condExp_eq hFH h]
  refine ⟨fun h_all ↦ ⟨H, le_rfl, (sup_of_le_right hFH).symm, h_all⟩, ?_⟩
  rintro ⟨G, hGH, hFG, hG⟩ i s hs
  have := h.isProbabilityMeasure_cond_source i
  have := h.isProbabilityMeasure_cond_target i
  have hac_i := ac_trim_of_le hFH h.sub_sigma (cond_trim_ac_of_sup_ac h i)
  have : @SigmaFinite Ω F ((P[|A i]).trim hFm₀) :=
    @IsFiniteMeasure.toSigmaFinite Ω F _ (isFiniteMeasure_trim hFm₀)
  have : @SigmaFinite Ω F ((Q[|A i]).trim hFm₀) :=
    @IsFiniteMeasure.toSigmaFinite Ω F _ (isFiniteMeasure_trim hFm₀)
  refine MeasurableSpace.induction_on_inter (m := H)
    (C := fun t _ ↦ (Q[|A i])[t.indicator (fun _ ↦ (1 : ℝ)) | F] =ᵐ[Q[|A i]]
      (P[|A i])[t.indicator (fun _ ↦ (1 : ℝ)) | F])
    (hFG.trans (MeasurableSpace.sup_eq_generateFrom_inter_measurableSet F G))
    (MeasurableSpace.isPiSystem_inter_measurableSet F G)
    (by simp only [indicator_empty', condExp_zero]; rfl) ?_ ?_ ?_ s hs
  · rintro _ ⟨tF, tG, htF, htG, rfl⟩
    have htG₀ : MeasurableSet[m₀] tG := h.sub_sigma tG (hGH tG htG)
    have hQ_ind : (Q[|A i])[(tF ∩ tG).indicator (fun _ ↦ (1 : ℝ)) | F] =ᵐ[Q[|A i]]
        tF.indicator ((Q[|A i])[tG.indicator (fun _ ↦ (1 : ℝ)) | F]) := by
      rw [← Set.indicator_indicator]
      exact condExp_indicator ((integrable_const (1 : ℝ)).indicator htG₀) htF
    have hP_ind_P : (P[|A i])[(tF ∩ tG).indicator (fun _ ↦ (1 : ℝ)) | F] =ᵐ[P[|A i]]
        tF.indicator ((P[|A i])[tG.indicator (fun _ ↦ (1 : ℝ)) | F]) := by
      rw [← Set.indicator_indicator]
      exact condExp_indicator ((integrable_const (1 : ℝ)).indicator htG₀) htF
    have hP_ind_Q := ae_ac_transfer_of_measurable hFm₀ hac_i stronglyMeasurable_condExp.measurable
      (stronglyMeasurable_condExp.measurable.indicator htF) hP_ind_P
    filter_upwards [hQ_ind, hP_ind_Q, hG i tG htG] with ω hQω hPω hGω
    rw [hQω, hPω]; by_cases hω : ω ∈ tF <;> simp [hω, hGω]
  · intro t htm iht
    have ht₀ : MeasurableSet[m₀] t := h.sub_sigma t htm
    have h_compl_eq : tᶜ.indicator (fun _ ↦ (1 : ℝ)) =
        (fun _ ↦ (1 : ℝ)) - t.indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω; by_cases hω : ω ∈ t <;> simp [hω]
    have hQ_sub : (Q[|A i])[tᶜ.indicator (fun _ ↦ (1 : ℝ)) | F] =ᵐ[Q[|A i]]
        (fun _ ↦ (1 : ℝ)) - (Q[|A i])[t.indicator (fun _ ↦ (1 : ℝ)) | F] := by
      rw [h_compl_eq]
      refine (condExp_sub (μ := Q[|A i]) (integrable_const (1 : ℝ))
        ((integrable_const (1 : ℝ)).indicator ht₀) F).trans ?_
      rw [condExp_const hFm₀ (1 : ℝ)]
    have hP_sub_P : (P[|A i])[tᶜ.indicator (fun _ ↦ (1 : ℝ)) | F] =ᵐ[P[|A i]]
        (fun _ ↦ (1 : ℝ)) - (P[|A i])[t.indicator (fun _ ↦ (1 : ℝ)) | F] := by
      rw [h_compl_eq]
      refine (condExp_sub (μ := P[|A i]) (integrable_const (1 : ℝ))
        ((integrable_const (1 : ℝ)).indicator ht₀) F).trans ?_
      rw [condExp_const hFm₀ (1 : ℝ)]
    have hP_sub_Q := ae_ac_transfer_of_measurable hFm₀ hac_i stronglyMeasurable_condExp.measurable
      (measurable_const.sub stronglyMeasurable_condExp.measurable) hP_sub_P
    filter_upwards [hQ_sub, hP_sub_Q, iht] with ω hQω hPω htω
    rw [hQω, hPω]; simp [htω]
  · intro f hfd hfm ihf
    have h_disj_ind : (⋃ n, f n).indicator (fun _ ↦ (1 : ℝ≥0∞)) =
        ∑' n, (f n).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
      ext ω
      rw [ENNReal.tsum_apply]
      by_cases hω : ω ∈ ⋃ n, f n
      · obtain ⟨k, hk⟩ := mem_iUnion.1 hω
        rw [Set.indicator_of_mem hω, tsum_eq_single k]
        · simp [hk]
        · intro n hnk
          simp [Set.indicator_of_notMem (fun hn ↦ (hfd hnk).le_bot ⟨hn, hk⟩)]
      · rw [Set.indicator_of_notMem hω]
        have h0 : ∀ n, (f n).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω = 0 := fun n ↦
          Set.indicator_of_notMem (fun hn ↦ hω (mem_iUnion.2 ⟨n, hn⟩)) (fun _ ↦ (1 : ℝ≥0∞))
        simp [h0]
    have h_tsum_Q : (Q[|A i])⁻[(⋃ n, f n).indicator (fun _ ↦ (1 : ℝ≥0∞)) | F] =ᵐ[Q[|A i]]
        ∑' n, (Q[|A i])⁻[(f n).indicator (fun _ ↦ (1 : ℝ≥0∞)) | F] := by
      rw [h_disj_ind]
      exact condLExp_tsum (P := Q[|A i]) F fun n ↦
        (measurable_const.indicator (h.sub_sigma _ (hfm n))).aemeasurable
    have h_tsum_P_P : (P[|A i])⁻[(⋃ n, f n).indicator (fun _ ↦ (1 : ℝ≥0∞)) | F] =ᵐ[P[|A i]]
        ∑' n, (P[|A i])⁻[(f n).indicator (fun _ ↦ (1 : ℝ≥0∞)) | F] := by
      rw [h_disj_ind]
      exact condLExp_tsum (P := P[|A i]) F fun n ↦
        (measurable_const.indicator (h.sub_sigma _ (hfm n))).aemeasurable
    have h_tsum_meas :
        Measurable[F] (∑' n, (P[|A i])⁻[(f n).indicator (fun _ ↦ (1 : ℝ≥0∞)) | F]) := by
      have h_eq_sup : (∑' n, (P[|A i])⁻[(f n).indicator (fun _ ↦ (1 : ℝ≥0∞)) | F]) =
          fun ω ↦ ⨆ k, ∑ n ∈ Finset.range k,
            (P[|A i])⁻[(f n).indicator (fun _ ↦ (1 : ℝ≥0∞)) | F] ω :=
        funext fun ω ↦ (ENNReal.tsum_apply).trans ENNReal.tsum_eq_iSup_nat
      rw [h_eq_sup]
      exact Measurable.iSup fun k ↦
        Finset.measurable_sum _ fun n _ ↦ measurable_condLExp F (P[|A i]) _
    have h_tsum_P_Q := ae_ac_transfer_of_measurable hFm₀ hac_i (measurable_condLExp F (P[|A i]) _)
      h_tsum_meas h_tsum_P_P
    have h_n_enn : ∀ n, (Q[|A i])⁻[(f n).indicator (fun _ ↦ (1 : ℝ≥0∞)) | F] =ᵐ[Q[|A i]]
        (P[|A i])⁻[(f n).indicator (fun _ ↦ (1 : ℝ≥0∞)) | F] := by
      intro n
      have hn₀ : MeasurableSet[m₀] (f n) := h.sub_sigma _ (hfm n)
      have h_eq : ((f n).indicator (fun _ ↦ (1 : ℝ≥0∞))) =
          fun ω ↦ ENNReal.ofReal ((f n).indicator (fun _ ↦ (1 : ℝ)) ω) := by
        ext ω; by_cases hω : ω ∈ f n <;> simp [hω]
      rw [h_eq]
      exact (condLExp_ofReal_ae_eq_iff_condExp_ae_eq hFm₀ hac_i
        ((integrable_const (1 : ℝ)).indicator hn₀) ((integrable_const (1 : ℝ)).indicator hn₀)
        (Filter.Eventually.of_forall fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
        (Filter.Eventually.of_forall fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)).2
        (ihf n)
    have h_union_enn : (Q[|A i])⁻[(⋃ n, f n).indicator (fun _ ↦ (1 : ℝ≥0∞)) | F] =ᵐ[Q[|A i]]
        (P[|A i])⁻[(⋃ n, f n).indicator (fun _ ↦ (1 : ℝ≥0∞)) | F] := by
      filter_upwards [h_tsum_Q, h_tsum_P_Q, ae_all_iff.2 h_n_enn] with ω hQω hPω hall
      rw [hQω, hPω]; simp only [ENNReal.tsum_apply]; exact tsum_congr hall
    have hU₀ : MeasurableSet[m₀] (⋃ n, f n) := h.sub_sigma _ (MeasurableSet.iUnion hfm)
    have h_eq : ((⋃ n, f n).indicator (fun _ ↦ (1 : ℝ≥0∞))) =
        fun ω ↦ ENNReal.ofReal ((⋃ n, f n).indicator (fun _ ↦ (1 : ℝ)) ω) := by
      ext ω; by_cases hω : ω ∈ ⋃ n, f n <;> simp [hω]
    rw [h_eq] at h_union_enn
    exact (condLExp_ofReal_ae_eq_iff_condExp_ae_eq hFm₀ hac_i
      ((integrable_const (1 : ℝ)).indicator hU₀) ((integrable_const (1 : ℝ)).indicator hU₀)
      (Filter.Eventually.of_forall fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
      (Filter.Eventually.of_forall fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)).1
      h_union_enn

/-- Equivalence `(i) ↔ (ii)` of `\label{th:eqSJS}`: `(F, H)`-SJS holds iff each class-conditional
distribution `Q_i|_H` admits an `F`-measurable density with respect to `P_i|_H`. -/
theorem isSparseJointShift_iff_exists_cond_density {m₀ : MeasurableSpace Ω}
    {P Q : Measure[m₀] Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {F H : MeasurableSpace Ω} (hFH : F ≤ H) {ℓ : ℕ} {A : Fin ℓ → Set Ω}
    (h : IsAbsContSetting m₀ P Q H A) :
    IsSparseJointShift P Q F H A ↔
      ∀ i : Fin ℓ, ∃ f : Ω → ℝ≥0∞, Measurable[F] f ∧
        (Q[|A i]).trim h.sub_sigma = ((P[|A i]).trim h.sub_sigma).withDensity f := by
  rw [isSparseJointShift_iff_cond_condExp_eq hFH h]
  refine forall_congr' fun i ↦ ?_
  have := h.isProbabilityMeasure_cond_source i
  have := h.isProbabilityMeasure_cond_target i
  have : @IsProbabilityMeasure Ω H ((P[|A i]).trim h.sub_sigma) :=
    isProbabilityMeasure_trim h.sub_sigma P[|A i]
  have : @IsProbabilityMeasure Ω H ((Q[|A i]).trim h.sub_sigma) :=
    isProbabilityMeasure_trim h.sub_sigma Q[|A i]
  rw [exists_condExp_density_iff_condExp_eq hFH (cond_trim_ac_of_sup_ac h i)]
  exact forall₂_congr fun s hs ↦
    (condExp_trim_indicator_ae_eq_iff hFH h.sub_sigma (cond_trim_ac_of_sup_ac h i) hs).symm

/-- Explicit `\label{eq:SJSdens}` joint density representation on `σ(H ∪ A)` from `F`-measurable
class-conditional densities `f i`. -/
theorem withDensity_sup_labelSigma_of_isSparseJointShift {m₀ : MeasurableSpace Ω}
    {P Q : Measure[m₀] Ω} [IsProbabilityMeasure Q]
    {F H : MeasurableSpace Ω} (hFH : F ≤ H) {ℓ : ℕ} {A : Fin ℓ → Set Ω}
    (h : IsClassificationSetting m₀ P Q H A) {f : Fin ℓ → Ω → ℝ≥0∞}
    (hfm : ∀ i, Measurable[F] (f i))
    (hfd : ∀ i, (Q[|A i]).trim h.sub_sigma = ((P[|A i]).trim h.sub_sigma).withDensity (f i)) :
    Q.trim h.sup_le =
      (P.trim h.sup_le).withDensity
        (fun ω ↦ ∑ i, (A i).indicator (fun ω' ↦ f i ω' * (Q (A i) / P (A i))) ω) :=
  withDensity_sup_labelSigma_of_cond h (fun i ↦ (hfm i).mono hFH le_rfl) hfd

/-- Radon–Nikodym form of `\label{eq:SJSdens}` on `σ(H ∪ A)` under absolute continuity. -/
theorem rnDeriv_sup_labelSigma_eq_of_isSparseJointShift {m₀ : MeasurableSpace Ω}
    {P Q : Measure[m₀] Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {F H : MeasurableSpace Ω} (hFH : F ≤ H) {ℓ : ℕ} {A : Fin ℓ → Set Ω}
    (h : IsAbsContSetting m₀ P Q H A) {f : Fin ℓ → Ω → ℝ≥0∞}
    (hfm : ∀ i, Measurable[F] (f i))
    (hfd : ∀ i, (Q[|A i]).trim h.sub_sigma = ((P[|A i]).trim h.sub_sigma).withDensity (f i)) :
    (Q.trim h.toIsClassificationSetting.sup_le).rnDeriv
        (P.trim h.toIsClassificationSetting.sup_le) =ᵐ[P]
      fun ω ↦ ∑ i, (A i).indicator (fun ω' ↦ f i ω' * (Q (A i) / P (A i))) ω := by
  have h_sup := h.toIsClassificationSetting.sup_le
  have hDm : Measurable[H ⊔ labelSigma A]
      (fun ω ↦ ∑ i, (A i).indicator (fun ω' ↦ f i ω' * (Q (A i) / P (A i))) ω) :=
    Finset.measurable_sum Finset.univ fun i _ ↦
      (((hfm i).mono hFH le_rfl).mul_const _ |>.mono le_sup_left le_rfl).indicator
        ((le_sup_right : labelSigma A ≤ H ⊔ labelSigma A) _ (measurableSet_labelSigma_of_mem i))
  have : @SigmaFinite Ω (H ⊔ labelSigma A) (P.trim h_sup) :=
    @IsFiniteMeasure.toSigmaFinite Ω (H ⊔ labelSigma A) _ (isFiniteMeasure_trim h_sup)
  refine @ae_eq_of_ae_eq_trim Ω (H ⊔ labelSigma A) m₀ P ℝ≥0∞ h_sup _ _ ?_
  rw [withDensity_sup_labelSigma_of_isSparseJointShift hFH h.toIsClassificationSetting hfm hfd]
  exact @Measure.rnDeriv_withDensity Ω (H ⊔ labelSigma A) (P.trim h_sup) _ _ hDm

/-- Equivalence `(i) ↔ (iii)` of `\label{th:eqSJS}`: `(F, H)`-SJS holds iff `Q|_{σ(H ∪ A)}`
admits a `σ(F ∪ A)`-measurable density with respect to `P|_{σ(H ∪ A)}`. -/
theorem isSparseJointShift_iff_exists_sup_density {m₀ : MeasurableSpace Ω}
    {P Q : Measure[m₀] Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {F H : MeasurableSpace Ω} (hFH : F ≤ H) {ℓ : ℕ} {A : Fin ℓ → Set Ω}
    (h : IsAbsContSetting m₀ P Q H A) :
    IsSparseJointShift P Q F H A ↔
      ∃ fbar : Ω → ℝ≥0∞, Measurable[F ⊔ labelSigma A] fbar ∧
        Q.trim h.toIsClassificationSetting.sup_le =
          (P.trim h.toIsClassificationSetting.sup_le).withDensity fbar := by
  have h_sup := h.toIsClassificationSetting.sup_le
  have hFL_HA : F ⊔ labelSigma A ≤ H ⊔ labelSigma A := sup_le_sup_right hFH (labelSigma A)
  constructor
  · intro hSJS
    choose f hfm hfd using (isSparseJointShift_iff_exists_cond_density hFH h).1 hSJS
    refine ⟨fun ω ↦ ∑ i, (A i).indicator (fun ω' ↦ f i ω' * (Q (A i) / P (A i))) ω,
      Finset.measurable_sum Finset.univ fun i _ ↦
        ((hfm i).mul_const _ |>.mono le_sup_left le_rfl).indicator
          ((le_sup_right : labelSigma A ≤ F ⊔ labelSigma A) _ (measurableSet_labelSigma_of_mem i)),
      withDensity_sup_labelSigma_of_isSparseJointShift hFH h.toIsClassificationSetting hfm hfd⟩
  · rintro ⟨fbar, hfbm, hfb_eq⟩
    have : @IsProbabilityMeasure Ω (H ⊔ labelSigma A) (P.trim h_sup) :=
      isProbabilityMeasure_trim h_sup P
    have : @IsProbabilityMeasure Ω (H ⊔ labelSigma A) (Q.trim h_sup) :=
      isProbabilityMeasure_trim h_sup Q
    have hce_sup := (exists_condExp_density_iff_condExp_eq hFL_HA h.ac_sup).1 ⟨fbar, hfbm, hfb_eq⟩
    refine (h.isSparseJointShift_iff_condExp_sup_labelSigma hFH).2 fun s hs ↦ ?_
    have hs_sup : MeasurableSet[H ⊔ labelSigma A] s := (le_sup_left : H ≤ H ⊔ labelSigma A) s hs
    exact (condExp_trim_indicator_ae_eq_iff hFL_HA h_sup h.ac_sup hs_sup).1 (hce_sup s hs_sup)

/-- Full characterization `\label{th:eqSJS}` combining (i) ↔ (ii) and (i) ↔ (iii). -/
theorem isSparseJointShift_iff_exists_density {m₀ : MeasurableSpace Ω}
    {P Q : Measure[m₀] Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {F H : MeasurableSpace Ω} (hFH : F ≤ H) {ℓ : ℕ} {A : Fin ℓ → Set Ω}
    (h : IsAbsContSetting m₀ P Q H A) :
    (IsSparseJointShift P Q F H A ↔
      ∀ i : Fin ℓ, ∃ f : Ω → ℝ≥0∞, Measurable[F] f ∧
        (Q[|A i]).trim h.sub_sigma = ((P[|A i]).trim h.sub_sigma).withDensity f) ∧
    (IsSparseJointShift P Q F H A ↔
      ∃ fbar : Ω → ℝ≥0∞, Measurable[F ⊔ labelSigma A] fbar ∧
        Q.trim h.toIsClassificationSetting.sup_le =
          (P.trim h.toIsClassificationSetting.sup_le).withDensity fbar) :=
  ⟨isSparseJointShift_iff_exists_cond_density hFH h,
    isSparseJointShift_iff_exists_sup_density hFH h⟩

/-- Canonical `F`-trimmed Radon–Nikodym derivative corollary of `\label{th:eqSJS}`: under
`(F, H)`-SJS, `d(Q_i|_F) / d(P_i|_F)` is itself an `F`-measurable density of `Q_i|_H` with respect
to `P_i|_H`. -/
theorem cond_trim_rnDeriv_density_of_isSparseJointShift {m₀ : MeasurableSpace Ω}
    {P Q : Measure[m₀] Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {F H : MeasurableSpace Ω} (hFH : F ≤ H) {ℓ : ℕ} {A : Fin ℓ → Set Ω}
    (h : IsAbsContSetting m₀ P Q H A) (hSJS : IsSparseJointShift P Q F H A) (i : Fin ℓ) :
    let hFm₀ : F ≤ m₀ := hFH.trans h.sub_sigma
    (Q[|A i]).trim h.sub_sigma = ((P[|A i]).trim h.sub_sigma).withDensity
      (((Q[|A i]).trim hFm₀).rnDeriv ((P[|A i]).trim hFm₀)) := by
  intro hFm₀
  obtain ⟨f, hfm, hfd⟩ := (isSparseJointShift_iff_exists_cond_density hFH h).1 hSJS i
  have := h.isProbabilityMeasure_cond_source i
  have : @SigmaFinite Ω F ((P[|A i]).trim hFm₀) :=
    @IsFiniteMeasure.toSigmaFinite Ω F _ (isFiniteMeasure_trim hFm₀)
  have h_trim_eq : (Q[|A i]).trim hFm₀ = ((P[|A i]).trim hFm₀).withDensity f := by
    rw [← trim_trim (hm₁₂ := hFH) (hm₂ := h.sub_sigma), hfd,
      trim_withDensity_of_measurable hFH ((P[|A i]).trim h.sub_sigma) hfm,
      trim_trim (hm₁₂ := hFH) (hm₂ := h.sub_sigma)]
  have h_ae_F : ((Q[|A i]).trim hFm₀).rnDeriv ((P[|A i]).trim hFm₀) =ᵐ[(P[|A i]).trim hFm₀] f := by
    rw [h_trim_eq]
    exact @Measure.rnDeriv_withDensity Ω F ((P[|A i]).trim hFm₀) _ _ hfm
  have h_ae_H := ae_eq_trim_of_measurable h.sub_sigma
    ((@Measure.measurable_rnDeriv Ω F _ _).mono hFH le_rfl) (hfm.mono hFH le_rfl)
    (ae_eq_of_ae_eq_trim h_ae_F)
  exact hfd.trans (withDensity_congr_ae h_ae_H.symm)

/-- Real-valued density corollary of `\label{th:eqSJS}` using nonnegative `F`-measurable and
`σ(F ∪ A)`-measurable real densities. -/
theorem isSparseJointShift_iff_exists_real_density {m₀ : MeasurableSpace Ω}
    {P Q : Measure[m₀] Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {F H : MeasurableSpace Ω} (hFH : F ≤ H) {ℓ : ℕ} {A : Fin ℓ → Set Ω}
    (h : IsAbsContSetting m₀ P Q H A) :
    (IsSparseJointShift P Q F H A ↔
      ∀ i : Fin ℓ, ∃ f : Ω → ℝ, Measurable[F] f ∧ (∀ ω, 0 ≤ f ω) ∧
        (Q[|A i]).trim h.sub_sigma =
          ((P[|A i]).trim h.sub_sigma).withDensity (fun ω ↦ ENNReal.ofReal (f ω))) ∧
    (IsSparseJointShift P Q F H A ↔
      ∃ fbar : Ω → ℝ, Measurable[F ⊔ labelSigma A] fbar ∧ (∀ ω, 0 ≤ fbar ω) ∧
        Q.trim h.toIsClassificationSetting.sup_le =
          (P.trim h.toIsClassificationSetting.sup_le).withDensity
            (fun ω ↦ ENNReal.ofReal (fbar ω))) := by
  constructor
  · rw [isSparseJointShift_iff_exists_cond_density hFH h]
    refine forall_congr' fun i ↦ ?_
    constructor
    · rintro ⟨f, hfm, hfd⟩
      have := h.isProbabilityMeasure_cond_source i
      have := h.isProbabilityMeasure_cond_target i
      have h_mass : ∫⁻ ω, f ω ∂((P[|A i]).trim h.sub_sigma) ≠ ∞ := by
        rw [← setLIntegral_univ,
          ← @withDensity_apply Ω H ((P[|A i]).trim h.sub_sigma) f Set.univ MeasurableSet.univ,
          ← hfd, trim_measurableSet_eq h.sub_sigma MeasurableSet.univ]
        exact measure_ne_top Q[|A i] Set.univ
      refine ⟨fun ω ↦ (f ω).toReal, ENNReal.measurable_toReal.comp hfm,
        fun _ ↦ ENNReal.toReal_nonneg, hfd.trans (withDensity_congr_ae ?_)⟩
      filter_upwards [ae_lt_top (hfm.mono hFH le_rfl) h_mass] with ω hω
      exact (ENNReal.ofReal_toReal hω.ne).symm
    · rintro ⟨f, hfm, _, hfd⟩
      exact ⟨fun ω ↦ ENNReal.ofReal (f ω), ENNReal.measurable_ofReal.comp hfm, hfd⟩
  · rw [isSparseJointShift_iff_exists_sup_density hFH h]
    constructor
    · rintro ⟨fbar, hfbm, hfd⟩
      have h_sup := h.toIsClassificationSetting.sup_le
      have h_mass : ∫⁻ ω, fbar ω ∂(P.trim h_sup) ≠ ∞ := by
        rw [← setLIntegral_univ, ← @withDensity_apply Ω (H ⊔ labelSigma A) (P.trim h_sup) fbar
          Set.univ MeasurableSet.univ, ← hfd, trim_measurableSet_eq h_sup MeasurableSet.univ]
        exact measure_ne_top Q Set.univ
      refine ⟨fun ω ↦ (fbar ω).toReal, ENNReal.measurable_toReal.comp hfbm,
        fun _ ↦ ENNReal.toReal_nonneg, hfd.trans (withDensity_congr_ae ?_)⟩
      filter_upwards [ae_lt_top (hfbm.mono (sup_le_sup_right hFH (labelSigma A)) le_rfl) h_mass]
        with ω hω
      exact (ENNReal.ofReal_toReal hω.ne).symm
    · rintro ⟨fbar, hfbm, _, hfd⟩
      exact ⟨fun ω ↦ ENNReal.ofReal (fbar ω), ENNReal.measurable_ofReal.comp hfbm, hfd⟩

/-- Feature-monotonicity of SJS: under `Q|_{σ(H ∪ A)} ≪ P|_{σ(H ∪ A)}`,
`(F, H)`-SJS implies `(F', H)`-SJS whenever `F ≤ F' ≤ H`. -/
theorem IsSparseJointShift.mono_features {m₀ : MeasurableSpace Ω}
    {P Q : Measure[m₀] Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {F F' H : MeasurableSpace Ω} {ℓ : ℕ} {A : Fin ℓ → Set Ω}
    (hSJS : IsSparseJointShift P Q F H A) (h : IsAbsContSetting m₀ P Q H A)
    (hFF' : F ≤ F') (hF'H : F' ≤ H) :
    IsSparseJointShift P Q F' H A := by
  have hFH : F ≤ H := (isSparseJointShift_def P Q F H A).1 hSJS |>.1
  obtain f_ex := (isSparseJointShift_iff_exists_cond_density hFH h).1 hSJS
  refine (isSparseJointShift_iff_exists_cond_density hF'H h).2 fun i ↦ ?_
  obtain ⟨f, hfm, hfd⟩ := f_ex i
  exact ⟨f, hfm.mono hFF' le_rfl, hfd⟩

/-- Leave-one-out reduction: for feature map `X : Ω → ι → α` with
`σ(X) ≤ H`, `I`-SJS for any proper subset `I ≠ Set.univ` implies SJS for `({j}ᶜ)` for some
`j ∉ I`. -/
theorem IsSparseJointShift.leaveOneOut_of_subset_ne_univ {ι α : Type*} [MeasurableSpace α]
    {m₀ : MeasurableSpace Ω} {P Q : Measure[m₀] Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {H : MeasurableSpace Ω} {ℓ : ℕ} {A : Fin ℓ → Set Ω}
    (h : IsAbsContSetting m₀ P Q H A) (X : Ω → ι → α)
    (hH : MeasurableSpace.comap X inferInstance ≤ H) {I : Set ι} (hI : I ≠ Set.univ)
    (hSJS : IsSparseJointShift P Q
      (MeasurableSpace.comap (fun ω (i : I) ↦ X ω i) inferInstance) H A) :
    ∃ j : ι, j ∉ I ∧ IsSparseJointShift P Q
      (MeasurableSpace.comap (fun ω (i : ↥(({j} : Set ι)ᶜ)) ↦ X ω i) inferInstance) H A := by
  obtain ⟨j, hj⟩ := (Set.ne_univ_iff_exists_notMem I).1 hI
  have hIJ : I ⊆ ({j} : Set ι)ᶜ := fun i hi hij ↦ hj (hij ▸ hi)
  exact ⟨j, hj, hSJS.mono_features h (comap_subFeatures_mono X hIJ)
    ((comap_subFeatures_le X ({j} : Set ι)ᶜ).trans hH)⟩

end SJSCharacterizations

section PosteriorCorrection

variable {Ω : Type*}

private lemma condExp_posterior_aux {m₀ : MeasurableSpace Ω}
    {P Q : Measure[m₀] Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {F H : MeasurableSpace Ω} {ℓ : ℕ} {A : Fin ℓ → Set Ω}
    (hSJS : IsSparseJointShift P Q F H A) (h : IsAbsContSetting m₀ P Q H A) :
    (∀ᵐ ω ∂Q,
      0 < ∑ j : Fin ℓ,
        (Q[(A j).indicator (fun _ ↦ (1 : ℝ)) | F] ω /
          P[(A j).indicator (fun _ ↦ (1 : ℝ)) | F] ω) *
        P[(A j).indicator (fun _ ↦ (1 : ℝ)) | H] ω) ∧
    ∀ i : Fin ℓ,
      Q[(A i).indicator (fun _ ↦ (1 : ℝ)) | H] =ᵐ[Q]
        fun ω ↦
          ((Q[(A i).indicator (fun _ ↦ (1 : ℝ)) | F] ω /
              P[(A i).indicator (fun _ ↦ (1 : ℝ)) | F] ω) *
            P[(A i).indicator (fun _ ↦ (1 : ℝ)) | H] ω) /
          ∑ j : Fin ℓ,
            (Q[(A j).indicator (fun _ ↦ (1 : ℝ)) | F] ω /
              P[(A j).indicator (fun _ ↦ (1 : ℝ)) | F] ω) *
            P[(A j).indicator (fun _ ↦ (1 : ℝ)) | H] ω := by
  have hFH : F ≤ H := (isSparseJointShift_def P Q F H A).1 hSJS |>.1
  have hFm₀ : F ≤ m₀ := hFH.trans h.sub_sigma
  choose fd hfd_m hfd_H using (isSparseJointShift_iff_exists_cond_density hFH h).1 hSJS
  have hfd_F : ∀ j : Fin ℓ,
      (Q[|A j]).trim hFm₀ = ((P[|A j]).trim hFm₀).withDensity (fd j) := fun j ↦ by
    rw [← trim_trim (hm₁₂ := hFH) (hm₂ := h.sub_sigma), hfd_H j,
      trim_withDensity_of_measurable hFH ((P[|A j]).trim h.sub_sigma) (hfd_m j),
      trim_trim (hm₁₂ := hFH) (hm₂ := h.sub_sigma)]
  have ⟨hf_pos, h_fi⟩ := condExp_indicator_eq_ratio_of_density hFH h hfd_m hfd_F
  have ⟨hh_pos, h_hi⟩ := condExp_indicator_eq_ratio_of_density le_rfl h
    (fun j ↦ (hfd_m j).mono hFH le_rfl) hfd_H
  let f : Ω → ℝ≥0∞ := fun ω ↦ ∑ j, fd j ω * (Q (A j) / P (A j)) *
    P⁻[(A j).indicator (fun _ ↦ (1 : ℝ≥0∞)) | F] ω
  let h_enn : Ω → ℝ≥0∞ := fun ω ↦ ∑ j, fd j ω * (Q (A j) / P (A j)) *
    P⁻[(A j).indicator (fun _ ↦ (1 : ℝ≥0∞)) | H] ω
  have h_h_ne_top : ∀ᵐ ω ∂Q, h_enn ω ≠ ∞ := by
    filter_upwards [hh_pos] with ω hpos htop
    dsimp only [h_enn] at htop
    rw [htop, ENNReal.toReal_top] at hpos
    exact lt_irrefl 0 hpos
  have h_P_ind_H : ∀ j : Fin ℓ,
      P⁻[(A j).indicator (fun _ ↦ (1 : ℝ≥0∞)) | H] =ᵐ[Q]
        fun ω ↦ ENNReal.ofReal (P[(A j).indicator (fun _ ↦ (1 : ℝ)) | H] ω) := by
    intro j
    have h_eq : (A j).indicator (fun _ ↦ (1 : ℝ≥0∞)) =
        fun ω ↦ ENNReal.ofReal ((A j).indicator (fun _ ↦ (1 : ℝ)) ω) := by
      ext ω; by_cases hω : ω ∈ A j <;> simp [hω]
    have hP_ofReal : P⁻[(A j).indicator (fun _ ↦ (1 : ℝ≥0∞)) | H] =ᵐ[P]
        fun ω ↦ ENNReal.ofReal (P[(A j).indicator (fun _ ↦ (1 : ℝ)) | H] ω) := by
      rw [h_eq]
      exact condLExp_ofReal H ((integrable_const (1 : ℝ)).indicator (h.measurable_class j))
        (Filter.Eventually.of_forall fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
    exact ae_ac_transfer_of_measurable h.sub_sigma h.ac_H (measurable_condLExp H P _)
      (ENNReal.measurable_ofReal.comp stronglyMeasurable_condExp.measurable) hP_ofReal
  have h_P_nonneg_H : ∀ j : Fin ℓ, 0 ≤ᵐ[Q] P[(A j).indicator (fun _ ↦ (1 : ℝ)) | H] := by
    intro j
    have hm_set : MeasurableSet[H] {ω | 0 ≤ P[(A j).indicator (fun _ ↦ (1 : ℝ)) | H] ω} :=
      (@stronglyMeasurable_const Ω ℝ H _ 0).measurableSet_le
        (stronglyMeasurable_condExp (m := H) (μ := P))
    exact ae_prop_ac_transfer h.sub_sigma h.ac_H hm_set
      (condExp_nonneg (Filter.Eventually.of_forall fun ω ↦
        Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω))
  have h_null_N : ∀ j : Fin ℓ, ∀ᵐ ω ∂Q,
      ¬(P[(A j).indicator (fun _ ↦ (1 : ℝ)) | F] ω = 0 ∧
        0 < P[(A j).indicator (fun _ ↦ (1 : ℝ)) | H] ω) := by
    intro j
    let E_j : Set Ω := {ω | P[(A j).indicator (fun _ ↦ (1 : ℝ)) | F] ω = 0}
    have hE_F : MeasurableSet[F] E_j :=
      stronglyMeasurable_condExp.measurable (measurableSet_singleton 0)
    have hE_H : MeasurableSet[H] E_j := hFH E_j hE_F
    have h_int0 : ∫ ω in E_j, P[(A j).indicator (fun _ ↦ (1 : ℝ)) | H] ω ∂P = 0 := by
      rw [setIntegral_condExp h.sub_sigma ((integrable_const (1 : ℝ)).indicator
        (h.measurable_class j)) hE_H,
        ← setIntegral_condExp hFm₀ ((integrable_const (1 : ℝ)).indicator
          (h.measurable_class j)) hE_F]
      exact setIntegral_eq_zero_of_forall_eq_zero fun _ hω ↦ hω
    have h_ae0_P : ∀ᵐ ω ∂P.restrict E_j, P[(A j).indicator (fun _ ↦ (1 : ℝ)) | H] ω = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        (ae_restrict_of_ae (condExp_nonneg (Filter.Eventually.of_forall fun ω ↦
          Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)))
        integrable_condExp.integrableOn).1 h_int0
    have h_ae_imp_P : ∀ᵐ ω ∂P,
        ¬(P[(A j).indicator (fun _ ↦ (1 : ℝ)) | F] ω = 0 ∧
          0 < P[(A j).indicator (fun _ ↦ (1 : ℝ)) | H] ω) := by
      filter_upwards [(ae_restrict_iff' (hFm₀ E_j hE_F)).1 h_ae0_P] with ω hω ⟨hF0, hHpos⟩
      exact hHpos.ne' (hω hF0)
    have hm_set : MeasurableSet[H]
        {ω | ¬(P[(A j).indicator (fun _ ↦ (1 : ℝ)) | F] ω = 0 ∧
          0 < P[(A j).indicator (fun _ ↦ (1 : ℝ)) | H] ω)} :=
      (hE_H.inter ((@stronglyMeasurable_const Ω ℝ H _ 0).measurableSet_lt
        (stronglyMeasurable_condExp (m := H) (μ := P)))).compl
    exact ae_prop_ac_transfer h.sub_sigma h.ac_H hm_set h_ae_imp_P
  have h_h_toReal : ∀ᵐ ω ∂Q, (h_enn ω).toReal =
      ∑ j : Fin ℓ, (fd j ω).toReal * ((Q (A j)).toReal / (P (A j)).toReal) *
        P[(A j).indicator (fun _ ↦ (1 : ℝ)) | H] ω := by
    filter_upwards [h_h_ne_top, ae_all_iff.2 h_P_ind_H, ae_all_iff.2 h_P_nonneg_H] with
        ω htop hind hnn
    have h_term_nt : ∀ j ∈ (Finset.univ : Finset (Fin ℓ)),
        fd j ω * (Q (A j) / P (A j)) * P⁻[(A j).indicator (fun _ ↦ (1 : ℝ≥0∞)) | H] ω ≠ ∞ :=
      fun j _ ↦ ne_top_of_le_ne_top htop (Finset.single_le_sum
        (f := fun k ↦ fd k ω * (Q (A k) / P (A k)) *
          P⁻[(A k).indicator (fun _ ↦ (1 : ℝ≥0∞)) | H] ω)
        (fun _ _ ↦ bot_le) (Finset.mem_univ j))
    rw [ENNReal.toReal_sum h_term_nt]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hc_pos : Q (A j) / P (A j) ≠ 0 := by
      rw [ENNReal.div_eq_inv_mul]
      exact mul_ne_zero (ENNReal.inv_ne_zero.2 (measure_ne_top P (A j))) (h.pos_target_ne_zero j)
    by_cases hfd_top : fd j ω = ∞
    · have hp0 : P⁻[(A j).indicator (fun _ ↦ (1 : ℝ≥0∞)) | H] ω = 0 := by
        by_contra hpne
        exact h_term_nt j (Finset.mem_univ j)
          (by rw [hfd_top, ENNReal.top_mul hc_pos, ENNReal.top_mul hpne])
      have hP0 : P[(A j).indicator (fun _ ↦ (1 : ℝ)) | H] ω = 0 :=
        le_antisymm (ENNReal.ofReal_eq_zero.1 (by rw [← hind j, hp0])) (hnn j)
      simp [hfd_top, hp0, hP0]
    · rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_div, hind j,
        ENNReal.toReal_ofReal (hnn j)]
  have h_replace : ∀ j : Fin ℓ, ∀ᵐ ω ∂Q,
      (f ω).toReal * ((Q[(A j).indicator (fun _ ↦ (1 : ℝ)) | F] ω /
          P[(A j).indicator (fun _ ↦ (1 : ℝ)) | F] ω) *
        P[(A j).indicator (fun _ ↦ (1 : ℝ)) | H] ω) =
      (fd j ω).toReal * ((Q (A j)).toReal / (P (A j)).toReal) *
        P[(A j).indicator (fun _ ↦ (1 : ℝ)) | H] ω := by
    intro j
    filter_upwards [hf_pos, h_fi j, h_null_N j, h_P_nonneg_H j] with ω hfp hfi hN hnn
    by_cases hPF0 : P[(A j).indicator (fun _ ↦ (1 : ℝ)) | F] ω = 0
    · have hPH0 : P[(A j).indicator (fun _ ↦ (1 : ℝ)) | H] ω = 0 :=
        le_antisymm (not_lt.1 fun hlt ↦ hN ⟨hPF0, hlt⟩) hnn
      simp [hPH0]
    · have hfq : (f ω).toReal * Q[(A j).indicator (fun _ ↦ (1 : ℝ)) | F] ω =
          (fd j ω).toReal * ((Q (A j)).toReal / (P (A j)).toReal) *
            P[(A j).indicator (fun _ ↦ (1 : ℝ)) | F] ω := by
        rw [hfi, mul_div_cancel₀ _ hfp.ne']
      calc (f ω).toReal * ((Q[(A j).indicator (fun _ ↦ (1 : ℝ)) | F] ω /
            P[(A j).indicator (fun _ ↦ (1 : ℝ)) | F] ω) *
          P[(A j).indicator (fun _ ↦ (1 : ℝ)) | H] ω)
        _ = ((f ω).toReal * Q[(A j).indicator (fun _ ↦ (1 : ℝ)) | F] ω) /
              P[(A j).indicator (fun _ ↦ (1 : ℝ)) | F] ω *
            P[(A j).indicator (fun _ ↦ (1 : ℝ)) | H] ω := by ring
        _ = (fd j ω).toReal * ((Q (A j)).toReal / (P (A j)).toReal) *
            P[(A j).indicator (fun _ ↦ (1 : ℝ)) | H] ω := by
            rw [hfq, mul_div_cancel_right₀ _ hPF0]
  have h_sum_eq : ∀ᵐ ω ∂Q,
      (h_enn ω).toReal = (f ω).toReal * ∑ j : Fin ℓ,
        (Q[(A j).indicator (fun _ ↦ (1 : ℝ)) | F] ω /
          P[(A j).indicator (fun _ ↦ (1 : ℝ)) | F] ω) *
        P[(A j).indicator (fun _ ↦ (1 : ℝ)) | H] ω := by
    filter_upwards [h_h_toReal, ae_all_iff.2 h_replace] with ω hhω hrep
    rw [hhω, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ (hrep j).symm
  refine ⟨?_, fun i ↦ ?_⟩
  · filter_upwards [hf_pos, hh_pos, h_sum_eq] with ω hfp hhp heq
    exact (mul_pos_iff_of_pos_left hfp).1 (heq ▸ hhp)
  · filter_upwards [hf_pos, h_hi i, h_replace i, h_sum_eq] with ω hfp hhi hrep hsum
    rw [hhi, ← hrep, hsum, mul_div_mul_left _ _ hfp.ne']

/-- Under `Q|_{σ(H ∪ A)} ≪ P|_{σ(H ∪ A)}` and `F`-SJS, the normalizing denominator in the
conditional posterior correction formula is `Q`-almost surely strictly positive
(`\label{eq:greater0}` of `\label{pr:corrH}`). -/
theorem IsSparseJointShift.condExp_posterior_pos_ae {m₀ : MeasurableSpace Ω}
    {P Q : Measure[m₀] Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {F H : MeasurableSpace Ω} {ℓ : ℕ} {A : Fin ℓ → Set Ω}
    (hSJS : IsSparseJointShift P Q F H A) (h : IsAbsContSetting m₀ P Q H A) :
    ∀ᵐ ω ∂Q,
      0 < ∑ j : Fin ℓ,
        (Q[(A j).indicator (fun _ ↦ (1 : ℝ)) | F] ω /
          P[(A j).indicator (fun _ ↦ (1 : ℝ)) | F] ω) *
        P[(A j).indicator (fun _ ↦ (1 : ℝ)) | H] ω :=
  (condExp_posterior_aux hSJS h).1

/-- Conditional posterior correction formula (`\label{eq:corrH}` of `\label{pr:corrH}`):
under `Q|_{σ(H ∪ A)} ≪ P|_{σ(H ∪ A)}` and `F`-SJS, `Q[A_i | H]` equals the normalized ratio of
`F`-posteriors weighted by `P[A_i | H]` `Q`-almost surely. -/
theorem IsSparseJointShift.condExp_posterior_eq {m₀ : MeasurableSpace Ω}
    {P Q : Measure[m₀] Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {F H : MeasurableSpace Ω} {ℓ : ℕ} {A : Fin ℓ → Set Ω}
    (hSJS : IsSparseJointShift P Q F H A) (h : IsAbsContSetting m₀ P Q H A) (i : Fin ℓ) :
    Q[(A i).indicator (fun _ ↦ (1 : ℝ)) | H] =ᵐ[Q]
      fun ω ↦
        ((Q[(A i).indicator (fun _ ↦ (1 : ℝ)) | F] ω /
            P[(A i).indicator (fun _ ↦ (1 : ℝ)) | F] ω) *
          P[(A i).indicator (fun _ ↦ (1 : ℝ)) | H] ω) /
        ∑ j : Fin ℓ,
          (Q[(A j).indicator (fun _ ↦ (1 : ℝ)) | F] ω /
            P[(A j).indicator (fun _ ↦ (1 : ℝ)) | F] ω) *
          P[(A j).indicator (fun _ ↦ (1 : ℝ)) | H] ω :=
  (condExp_posterior_aux hSJS h).2 i

end PosteriorCorrection

end Papers.arxiv_2303_16971
