module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dirk Tasche, "Sparse joint shift in
   multinomial classification", arXiv:2303.16971 (v3), https://arxiv.org/abs/2303.16971, DOI:
   https://doi.org/10.3934/fods.2024012. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2303_16971.CovariateShift
public import Papers.arxiv_2303_16971.Errata
public import Papers.arxiv_2303_16971.DiscreteEstimation
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Concrete Examples and Joint Non-Vacuity Witnesses for `arXiv:2303.16971v3`

Constructs finite probability models on `Bool × Bool × Bool` (`(Y, X₁, X₂)`) via `PMF.ofFintype`
and `PMF.toMeasure` for Dirk Tasche, *Sparse joint shift in multinomial classification*
(`arXiv:2303.16971v3`).

## Main declarations

* `Papers.arxiv_2303_16971.sjsCovShiftRepairedQ`, `isProbabilityMeasure_sjsCovShiftRepairedQ`, and
  `repaired_example_sjs_covshift`: repaired Example 4.14 (Section 4.3) and Section 5 zero-KL check.
* `Papers.arxiv_2303_16971.exists_identifiable_sparseJointShift_witness`: non-vacuity witness for
  identifiability.
* `Papers.arxiv_2303_16971.exists_sharp_example_cdi_not_sjs_witness` and
  `exists_covariateShift_not_sjs_witness`: witnesses for `\label{ex:CDInotSJS}` (Example 4.17)
  and `\label{ex:notSJS}` (Example 4.15).
* `Papers.arxiv_2303_16971.exists_statSufficient_sparseJointShift_witness`: witness for
  statistical sufficiency and CDI inheritance.
* `Papers.arxiv_2303_16971.exists_remark_seesd_minimum_reversal`: concrete `Bool × Bool × Bool`
  witness for Remark 5.2 (`H' = Φ(F)` apples-to-pears minimum reversal when `hhat ∉ S(F)`).

## Source correspondence

* `SparseJointShift.tex` (`arXiv:2303.16971v3`): Sections 4.2–4.3
  and Section 5 (`\label{th:ident}`, Example 4.14 L896–940, Remark 5.2 L1269–1277).

## Formalization Notes

Repairs Example 4.14 (Section 4.3) worked target parameters from `Errata.lean`
(`README.md#formalization-notes` Item 3).
-/

public section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Function Matrix
namespace Papers.arxiv_2303_16971

local notation:max "indR" "(" s ")" => Set.indicator s (fun _ ↦ (1 : ℝ))
private abbrev Ω₃ := Bool × Bool × Bool

section BoolTripleHelpers

private lemma boolSigmaX1_le_boolSigmaX12 : boolSigmaX1 ≤ boolSigmaX12 := by
  rw [boolSigmaX1_def, boolSigmaX12_def]
  change MeasurableSpace.comap (Prod.fst ∘ fun ω : Ω₃ ↦ ω.2) inferInstance ≤ _
  rw [← MeasurableSpace.comap_comp]; exact MeasurableSpace.comap_mono measurable_fst.comap_le
private lemma boolSigmaX12_le : boolSigmaX12 ≤ (inferInstance : MeasurableSpace Ω₃) :=
  boolSigmaX12_def ▸ measurable_snd.comap_le
private lemma measurableSet_bool3 (s : Set Ω₃) : MeasurableSet s := s.to_countable.measurableSet
private lemma iUnion_boolClassEvents : (⋃ i, boolClassEvents i) = Set.univ := by
  ext ⟨y, _, _⟩; cases y <;> simp [Fin.exists_fin_two]
private lemma pairwise_disjoint_boolClassEvents : Pairwise (Disjoint on boolClassEvents) :=
  fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [Set.disjoint_left]
private lemma eq_of_measurable_comap {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass β] {π : Ω₃ → α} {h : Ω₃ → β}
    (hm : Measurable[MeasurableSpace.comap π inferInstance] h) {ω₁ ω₂ : Ω₃} (hπ : π ω₁ = π ω₂) :
    h ω₁ = h ω₂ := by
  obtain ⟨S, _, hS⟩ := hm (measurableSet_singleton (h ω₂))
  exact (by rw [← hS]; simpa [hπ] using (by rw [hS]; rfl : ω₂ ∈ π ⁻¹' S) : ω₁ ∈ h ⁻¹' {h ω₂})
private lemma not_measurableSet_boolSigmaX12_class (i : Fin 2) :
    ¬ MeasurableSet[boolSigmaX12] (boolClassEvents i) := fun hm ↦ by
  rw [boolSigmaX12_def] at hm
  have heq := eq_of_measurable_comap (measurable_const.indicator hm :
      Measurable[MeasurableSpace.comap (fun ω : Ω₃ ↦ ω.2) inferInstance] indR(boolClassEvents i))
    (ω₁ := (true, false, false)) (ω₂ := (false, false, false)) rfl
  fin_cases i <;> simp at heq
private lemma sum_bool3 (g : Ω₃ → ℝ) : (∑ ω : Ω₃, g ω) =
    g (false, false, false) + g (false, false, true) + g (false, true, false) +
    g (false, true, true) + g (true, false, false) + g (true, false, true) +
    g (true, true, false) + g (true, true, true) := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]; ring
private lemma forall_bool3 {P : Ω₃ → Prop} : (∀ ω, P ω) ↔
    P (false, false, false) ∧ P (false, false, true) ∧ P (false, true, false) ∧
    P (false, true, true) ∧ P (true, false, false) ∧ P (true, false, true) ∧
    P (true, true, false) ∧ P (true, true, true) :=
  ⟨fun h ↦ ⟨h _, h _, h _, h _, h _, h _, h _, h _⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ ⟨y, x₁, x₂⟩ ↦ by
      cases y <;> cases x₁ <;> cases x₂ <;> assumption⟩
private lemma sum_ind_nonneg {w : Ω₃ → ℝ} (hnn : ∀ ω, 0 ≤ w ω) (s : Set Ω₃) :
    0 ≤ ∑ ω, s.indicator w ω := Finset.sum_nonneg fun ω _ ↦ Set.indicator_nonneg (fun z _ ↦ hnn z) ω
private lemma sum_ind_class (w : Ω₃ → ℝ) (i : Fin 2) : (∑ ω, (boolClassEvents i).indicator w ω) =
    let y := decide (i = 0)
    w (y, false, false) + w (y, false, true) + w (y, true, false) + w (y, true, true) := by
  rw [sum_bool3]; fin_cases i <;> simp
private lemma sum_ind_class_x1 (w : Ω₃ → ℝ) (i : Fin 2) (b₁ : Bool) :
    (∑ ω, (boolClassEvents i ∩ {ω | ω.2.1 = b₁}).indicator w ω) =
      w (decide (i = 0), b₁, false) + w (decide (i = 0), b₁, true) := by
  rw [sum_bool3]; fin_cases i <;> cases b₁ <;> simp
private lemma sum_ind_class_x2 (w : Ω₃ → ℝ) (i : Fin 2) (b₂ : Bool) :
    (∑ ω, (boolClassEvents i ∩ {ω | ω.2.2 = b₂}).indicator w ω) =
      w (decide (i = 0), false, b₂) + w (decide (i = 0), true, b₂) := by
  rw [sum_bool3]; fin_cases i <;> cases b₂ <;> simp
private lemma sum_ind_class_pair (w : Ω₃ → ℝ) (i : Fin 2) (b₁ b₂ : Bool) :
    (∑ ω, (boolClassEvents i ∩ {ω | ω.2 = (b₁, b₂)}).indicator w ω) =
      w (decide (i = 0), b₁, b₂) := by
  rw [sum_bool3]; fin_cases i <;> cases b₁ <;> cases b₂ <;> simp
private lemma sum_ind_x1 (w : Ω₃ → ℝ) (b₁ : Bool) : (∑ ω, ({ω : Ω₃ | ω.2.1 = b₁}).indicator w ω) =
    w (false, b₁, false) + w (false, b₁, true) + w (true, b₁, false) + w (true, b₁, true) := by
  rw [sum_bool3]; cases b₁ <;> simp
private lemma sum_ind_pair (w : Ω₃ → ℝ) (b₁ b₂ : Bool) :
    (∑ ω, ({ω : Ω₃ | ω.2 = (b₁, b₂)}).indicator w ω) = w (false, b₁, b₂) + w (true, b₁, b₂) := by
  rw [sum_bool3]; cases b₁ <;> cases b₂ <;> simp
private lemma preimage_biUnion {α : Type*} [Fintype α] (π : Ω₃ → α) (S : Set α)
    [DecidablePred (· ∈ S)] : π ⁻¹' S = ⋃ a ∈ Finset.univ.filter (· ∈ S), π ⁻¹' {a} := by
  ext ω; simp
private lemma preimage_disjoint {α : Type*} (π : Ω₃ → α) (J : Finset α) :
    Set.Pairwise (↑J) (Disjoint on fun a : α ↦ π ⁻¹' ({a} : Set α)) := fun _ _ _ _ hab ↦ by
  simp only [Function.onFun, Set.disjoint_left, mem_preimage, mem_singleton_iff]
  exact fun _ h1 h2 ↦ hab (h1.symm.trans h2)
private noncomputable def mkBoolMeasure (w : Ω₃ → ℝ) (hnn : ∀ ω, 0 ≤ w ω) (hsum : ∑ ω, w ω = 1) :
    Measure Ω₃ := (PMF.ofFintype (fun ω ↦ ENNReal.ofReal (w ω)) (by
  rw [← ENNReal.ofReal_sum_of_nonneg (fun ω _ ↦ hnn ω), hsum, ENNReal.ofReal_one])).toMeasure
private lemma isProb_mkBoolMeasure (w : Ω₃ → ℝ) (hnn : ∀ ω, 0 ≤ w ω) (hsum : ∑ ω, w ω = 1) :
    IsProbabilityMeasure (mkBoolMeasure w hnn hsum) := PMF.toMeasure.isProbabilityMeasure _
private lemma mkBoolMeasure_singleton {w : Ω₃ → ℝ} (hnn : ∀ ω, 0 ≤ w ω) (hsum : ∑ ω, w ω = 1)
    (ω : Ω₃) : mkBoolMeasure w hnn hsum {ω} = ENNReal.ofReal (w ω) :=
  PMF.toMeasure_apply_singleton _ ω (measurableSet_singleton ω)
private lemma mkBoolMeasure_apply {w : Ω₃ → ℝ} (hnn : ∀ ω, 0 ≤ w ω) (hsum : ∑ ω, w ω = 1)
    (s : Set Ω₃) : mkBoolMeasure w hnn hsum s = ENNReal.ofReal (∑ ω, s.indicator w ω) := by
  rw [mkBoolMeasure, PMF.toMeasure_apply_fintype,
    ENNReal.ofReal_sum_of_nonneg fun ω _ ↦ Set.indicator_nonneg (fun x _ ↦ hnn x) ω]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_; by_cases hω : ω ∈ s <;> simp [hω, PMF.ofFintype_apply]
private lemma eq_mkBoolMeasure_of_singleton {μ : Measure Ω₃} {w : Ω₃ → ℝ}
    (hnn : ∀ ω, 0 ≤ w ω) (hsum : ∑ ω, w ω = 1)
    (hsingle : ∀ ω, μ {ω} = ENNReal.ofReal (w ω)) : μ = mkBoolMeasure w hnn hsum := by
  classical
  refine Measure.ext fun s _ ↦ ?_
  have hdisj : Set.Pairwise (↑(Finset.univ.filter (· ∈ s)))
      (Disjoint on fun ω : Ω₃ ↦ ({ω} : Set Ω₃)) := fun _ _ _ _ h ↦ by simp [Function.onFun, h]
  rw [show s = ⋃ ω ∈ Finset.univ.filter (· ∈ s), ({ω} : Set Ω₃) by ext ω; simp,
    measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_singleton _),
    measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_singleton _)]
  exact Finset.sum_congr rfl fun ω _ ↦ (hsingle ω).trans (mkBoolMeasure_singleton hnn hsum ω).symm
private lemma mkBoolMeasure_cond_apply {w : Ω₃ → ℝ} (hnn : ∀ ω, 0 ≤ w ω) (hsum : ∑ ω, w ω = 1)
    (a s : Set Ω₃) (ha : 0 < ∑ ω, a.indicator w ω) : (mkBoolMeasure w hnn hsum)[|a] s =
      ENNReal.ofReal ((∑ ω, (a ∩ s).indicator w ω) / (∑ ω, a.indicator w ω)) := by
  rw [cond_apply (measurableSet_bool3 a), mkBoolMeasure_apply, mkBoolMeasure_apply,
    ENNReal.ofReal_div_of_pos ha, div_eq_mul_inv, mul_comm]
private lemma mkBoolMeasure_cond_real_apply {w : Ω₃ → ℝ} (hnn : ∀ ω, 0 ≤ w ω)
    (hsum : ∑ ω, w ω = 1) (a s : Set Ω₃) (ha : 0 < ∑ ω, a.indicator w ω) :
    ((mkBoolMeasure w hnn hsum)[|a]).real s =
      (∑ ω, (a ∩ s).indicator w ω) / (∑ ω, a.indicator w ω) := by
  rw [measureReal_def, mkBoolMeasure_cond_apply hnn hsum a s ha,
    ENNReal.toReal_ofReal (div_nonneg (sum_ind_nonneg hnn _) ha.le)]
private lemma mkBoolMeasure_cond_eq_rat {w : Ω₃ → ℝ} (hnn : ∀ ω, 0 ≤ w ω) (hsum : ∑ ω, w ω = 1)
    (a s : Set Ω₃) (ha : 0 < ∑ ω, a.indicator w ω) {p q : ℕ} (hq : 0 < q)
    (hval : (∑ ω, (a ∩ s).indicator w ω) / (∑ ω, a.indicator w ω) = (p : ℝ) / (q : ℝ)) :
    (mkBoolMeasure w hnn hsum)[|a] s = (p : ℝ≥0∞) / (q : ℝ≥0∞) := by
  rw [mkBoolMeasure_cond_apply hnn hsum a s ha, hval, ENNReal.ofReal_div_of_pos (Nat.cast_pos.2 hq),
    ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
private lemma condExp_comap_eq {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure Ω₃) [IsFiniteMeasure μ] (π : Ω₃ → α) (f : Ω₃ → ℝ)
    (g : α → ℝ) (hpos : ∀ a, μ (π ⁻¹' {a}) ≠ 0)
    (hint : ∀ a, ∫ ω in π ⁻¹' {a}, f ω ∂μ = μ.real (π ⁻¹' {a}) * g a) :
    ∀ ω, μ[f | MeasurableSpace.comap π inferInstance] ω = g (π ω) := by
  classical
  let _ : Fintype α := Fintype.ofFinite α; have : Countable α := Finite.to_countable
  have hae : μ[f | MeasurableSpace.comap π inferInstance] =ᵐ[μ] fun ω ↦ g (π ω) := by
    refine (ae_eq_condExp_of_forall_setIntegral_eq (measurable_of_countable π).comap_le
      Integrable.of_finite (fun _ _ _ ↦ Integrable.of_finite.integrableOn) (fun _ ht _ ↦ ?_)
      ((measurable_of_countable g).comp
        (measurable_iff_comap_le.2 le_rfl)).stronglyMeasurable.aestronglyMeasurable).symm
    obtain ⟨S, _, rfl⟩ := ht
    rw [preimage_biUnion π S, integral_biUnion_finset _ (fun _ _ ↦ measurableSet_bool3 _)
        (preimage_disjoint π _) (fun _ _ ↦ Integrable.of_finite.integrableOn),
      integral_biUnion_finset _ (fun _ _ ↦ measurableSet_bool3 _) (preimage_disjoint π _)
        (fun _ _ ↦ Integrable.of_finite.integrableOn)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hcongr : EqOn (g ∘ π) (fun _ ↦ g a) (π ⁻¹' {a}) := fun _ hω ↦ congrArg g hω
    rw [setIntegral_congr_fun (measurableSet_bool3 _) hcongr,
      setIntegral_const, smul_eq_mul, hint a]
  intro ω; by_contra hne
  exact hpos (π ω) (measure_mono_null (fun ω' hω' ↦ by
    have hce := eq_of_measurable_comap (stronglyMeasurable_condExp
      (m := MeasurableSpace.comap π inferInstance) (μ := μ) (f := f)).measurable hω'
    change μ[f | MeasurableSpace.comap π inferInstance] ω' ≠ g (π ω')
    rw [hce, hω']; exact hne) (ae_iff.1 hae))
private lemma condExp_comap_ind {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {w : Ω₃ → ℝ} (hnn : ∀ ω, 0 ≤ w ω) (hsum : ∑ ω, w ω = 1)
    (π : Ω₃ → α) (s : Set Ω₃) (g : α → ℝ) (hpos : ∀ a, 0 < ∑ ω, (π ⁻¹' {a}).indicator w ω)
    (hg : ∀ a, ∑ ω, (π ⁻¹' {a} ∩ s).indicator w ω = (∑ ω, (π ⁻¹' {a}).indicator w ω) * g a)
    (ω : Ω₃) :
    (mkBoolMeasure w hnn hsum)[indR(s) | MeasurableSpace.comap π inferInstance] ω = g (π ω) := by
  have := isProb_mkBoolMeasure w hnn hsum
  refine condExp_comap_eq (mkBoolMeasure w hnn hsum) π indR(s) g
    (fun a ↦ by rw [mkBoolMeasure_apply]; exact (ENNReal.ofReal_pos.2 (hpos a)).ne') (fun a ↦ ?_) ω
  rw [setIntegral_indicator (measurableSet_bool3 s), setIntegral_const, smul_eq_mul, mul_one,
    measureReal_def, measureReal_def, mkBoolMeasure_apply, mkBoolMeasure_apply,
    ENNReal.toReal_ofReal (sum_ind_nonneg hnn _),
    ENNReal.toReal_ofReal (sum_ind_nonneg hnn _), hg a]
private lemma condExp_X1_class {w : Ω₃ → ℝ} (hnn : ∀ ω, 0 ≤ w ω) (hsum : ∑ ω, w ω = 1)
    (i : Fin 2) (g : Bool → ℝ) (hpos : ∀ b₁, 0 < w (false, b₁, false) + w (false, b₁, true) +
      w (true, b₁, false) + w (true, b₁, true))
    (hg : ∀ b₁, w (decide (i = 0), b₁, false) + w (decide (i = 0), b₁, true) = (w (false, b₁,
      false) + w (false, b₁, true) + w (true, b₁, false) + w (true, b₁, true)) * g b₁)
    (ω : Ω₃) : (mkBoolMeasure w hnn hsum)[indR(boolClassEvents i) | boolSigmaX1] ω = g ω.2.1 := by
  have hp : ∀ b₁, ((fun x : Ω₃ ↦ x.2.1) ⁻¹' {b₁}) = {x | x.2.1 = b₁} := fun _ ↦ rfl
  rw [boolSigmaX1_def]; exact condExp_comap_ind hnn hsum (·.2.1) (boolClassEvents i) g
    (fun b₁ ↦ by simpa [hp, sum_ind_x1] using hpos b₁) (fun b₁ ↦ by
      simpa [hp, Set.inter_comm _ (boolClassEvents i), sum_ind_class_x1, sum_ind_x1] using hg b₁) ω
private lemma condExp_X12_class {w : Ω₃ → ℝ} (hnn : ∀ ω, 0 ≤ w ω) (hsum : ∑ ω, w ω = 1)
    (i : Fin 2) (g : Bool × Bool → ℝ) (hpos : ∀ b₁ b₂, 0 < w (false, b₁, b₂) + w (true, b₁, b₂))
    (hg : ∀ b₁ b₂, w (decide (i = 0), b₁, b₂) = (w (false, b₁, b₂) + w (true, b₁, b₂)) *
      g (b₁, b₂)) (ω : Ω₃) :
    (mkBoolMeasure w hnn hsum)[indR(boolClassEvents i) | boolSigmaX12] ω = g ω.2 := by
  have hp : ∀ b₁ b₂, ((fun x : Ω₃ ↦ x.2) ⁻¹' {(b₁, b₂)}) = {x | x.2 = (b₁, b₂)} := fun _ _ ↦ rfl
  rw [boolSigmaX12_def]; exact condExp_comap_ind hnn hsum (·.2) (boolClassEvents i) g
    (fun ⟨b₁, b₂⟩ ↦ by simpa [hp, sum_ind_pair] using hpos b₁ b₂) (fun ⟨b₁, b₂⟩ ↦ by
      simpa [hp, Set.inter_comm _ (boolClassEvents i), sum_ind_class_pair,
        sum_ind_pair] using hg b₁ b₂) ω
private lemma mkBoolMeasure_rank_eq_two {w : Ω₃ → ℝ} (hnn : ∀ ω, 0 ≤ w ω) (hsum : ∑ ω, w ω = 1)
    (X : Fin 2 → Ω₃ → ℝ) (M : Fin 2 → Fin 2 → Bool → ℝ)
    (hA : ∀ j : Fin 2, 0 < ∑ x, (boolClassEvents j).indicator w x)
    (hAB : ∀ (j : Fin 2) (b₁ : Bool),
      0 < w (decide (j = 0), b₁, false) + w (decide (j = 0), b₁, true))
    (hval : ∀ (i j : Fin 2) (b₁ : Bool), let y := decide (j = 0)
      w (y, b₁, false) * X i (y, b₁, false) + w (y, b₁, true) * X i (y, b₁, true) =
        (w (y, b₁, false) + w (y, b₁, true)) * M i j b₁)
    (hdet : ∀ b₁ : Bool, M 0 0 b₁ * M 1 1 b₁ - M 0 1 b₁ * M 1 0 b₁ ≠ 0) :
    mkBoolMeasure w hnn hsum {ω | (condExpMatrix (mkBoolMeasure w hnn hsum)
      (boolSigmaX1 ⊔ boolSigmaX1) boolClassEvents X ω).rank = 2} = 1 := by
  have := isProb_mkBoolMeasure w hnn hsum
  have hmat : ∀ i j ω, condExpMatrix (mkBoolMeasure w hnn hsum) boolSigmaX1 boolClassEvents X ω
      i j = M i j ω.2.1 := fun i j ω ↦ by
    have := cond_isProbabilityMeasure (μ := mkBoolMeasure w hnn hsum) (by
      rw [mkBoolMeasure_apply]; exact (ENNReal.ofReal_pos.2 (hA j)).ne')
    have hsing (x : Ω₃) : ((mkBoolMeasure w hnn hsum)[|boolClassEvents j]).real {x} =
        (boolClassEvents j).indicator w x / ∑ z, (boolClassEvents j).indicator w z := by
      rw [mkBoolMeasure_cond_real_apply hnn hsum _ _ (hA j)]
      congr 1; rw [Finset.sum_eq_single x (fun _ _ hz ↦ by simp [hz]) (by simp)]
      by_cases hx : x ∈ boolClassEvents j <;> simp [hx]
    rw [condExpMatrix_apply, boolSigmaX1_def]
    refine condExp_comap_eq ((mkBoolMeasure w hnn hsum)[|boolClassEvents j]) (·.2.1) (X i)
      (M i j) (fun b₁ ↦ by
        rw [mkBoolMeasure_cond_apply hnn hsum _ _ (hA j),
          show ((fun x : Ω₃ ↦ x.2.1) ⁻¹' {b₁}) = {x : Ω₃ | x.2.1 = b₁} from rfl,
          sum_ind_class_x1]; exact (ENNReal.ofReal_pos.2 (div_pos (hAB j b₁) (hA j))).ne')
      (fun b₁ ↦ by
        let s : Set Ω₃ := {x : Ω₃ | x.2.1 = b₁}
        change ∫ x in s, X i x ∂(mkBoolMeasure w hnn hsum)[|boolClassEvents j] =
          ((mkBoolMeasure w hnn hsum)[|boolClassEvents j]).real s * M i j b₁
        rw [← integral_indicator (measurableSet_bool3 s), integral_fintype Integrable.of_finite,
          show (∑ x, ((mkBoolMeasure w hnn hsum)[|boolClassEvents j]).real {x} •
              s.indicator (X i) x) = (∑ x, (boolClassEvents j ∩ s).indicator
                (fun z ↦ w z * X i z) x) / ∑ x, (boolClassEvents j).indicator w x from by
            rw [Finset.sum_div]; refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [hsing x, smul_eq_mul, div_mul_eq_mul_div]
            congr 1; by_cases ha : x ∈ boolClassEvents j <;> by_cases hs : x ∈ s <;> simp [ha, hs],
          mkBoolMeasure_cond_real_apply hnn hsum _ _ (hA j),
          sum_ind_class_x1 (fun z ↦ w z * X i z), sum_ind_class_x1 w, hval i j b₁,
          mul_div_right_comm]) ω
  rw [show {ω | (condExpMatrix (mkBoolMeasure w hnn hsum) (boolSigmaX1 ⊔ boolSigmaX1)
      boolClassEvents X ω).rank = 2} = Set.univ from by
    ext ω; simp only [mem_ofPred_eq, mem_univ, iff_true, sup_idem]
    rw [show ((condExpMatrix (mkBoolMeasure w hnn hsum) boolSigmaX1 boolClassEvents X ω).rank = 2)
      ↔ (condExpMatrix (mkBoolMeasure w hnn hsum) boolSigmaX1 boolClassEvents X ω).det ≠ 0 from by
        simpa [Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det] using
          Matrix.rank_eq_card_iff_mulVec_injective
            (condExpMatrix (mkBoolMeasure w hnn hsum) boolSigmaX1 boolClassEvents X ω),
      Matrix.det_fin_two, hmat 0 0 ω, hmat 1 1 ω, hmat 0 1 ω, hmat 1 0 ω]
    exact hdet ω.2.1, measure_univ]
private lemma mkBoolAbsContSetting {wP wQ : Ω₃ → ℝ} (hP_nn : ∀ ω, 0 ≤ wP ω)
    (hP_sum : ∑ ω, wP ω = 1) (hQ_nn : ∀ ω, 0 ≤ wQ ω) (hQ_sum : ∑ ω, wQ ω = 1)
    (hP_pos : ∀ i, 0 < ∑ x, (boolClassEvents i).indicator wP x)
    (hQ_pos : ∀ i, 0 < ∑ x, (boolClassEvents i).indicator wQ x) (hac : ∀ ω, wP ω = 0 → wQ ω = 0) :
    IsAbsContSetting inferInstance (mkBoolMeasure wP hP_nn hP_sum)
      (mkBoolMeasure wQ hQ_nn hQ_sum) boolSigmaX12 boolClassEvents where
  two_le := le_rfl; sub_sigma := boolSigmaX12_le
  measurable_class i := measurableSet_bool3 (boolClassEvents i)
  iUnion_eq_univ := iUnion_boolClassEvents; pairwise_disjoint := pairwise_disjoint_boolClassEvents
  pos_source i := by rw [mkBoolMeasure_apply]; exact ENNReal.ofReal_pos.2 (hP_pos i)
  pos_target i := by rw [mkBoolMeasure_apply]; exact ENNReal.ofReal_pos.2 (hQ_pos i)
  not_measurable_class := not_measurableSet_boolSigmaX12_class
  ac_sup := by
    classical
    let hm := sup_le boolSigmaX12_le (labelSigma_le fun i ↦ measurableSet_bool3 (boolClassEvents i))
    intro s hPs
    obtain ⟨t, hst, htm, ht0⟩ := @exists_measurable_superset_of_null Ω₃
      (boolSigmaX12 ⊔ labelSigma boolClassEvents) ((mkBoolMeasure wP hP_nn hP_sum).trim hm) s hPs
    refine measure_mono_null hst (by
      rw [trim_measurableSet_eq hm htm] at ht0 ⊢
      rw [show t = ⋃ ω ∈ Finset.univ.filter (· ∈ t), ({ω} : Set Ω₃) by ext ω; simp]
      refine (measure_biUnion_null_iff (Finset.countable_toSet _)).2 fun ω hω ↦ ?_
      have hPω : mkBoolMeasure wP hP_nn hP_sum {ω} = 0 := le_antisymm
        (ht0 ▸ measure_mono (Set.singleton_subset_iff.2 (Finset.mem_filter.1 hω).2)) bot_le
      rw [mkBoolMeasure_singleton] at hPω
      rw [mkBoolMeasure_singleton, hac ω (le_antisymm (ENNReal.ofReal_eq_zero.1 hPω) (hP_nn ω)),
        ENNReal.ofReal_zero])
private lemma measure_preimage_snd (μ : Measure Ω₃) (S : Set (Bool × Bool))
    [DecidablePred (· ∈ S)] : μ ((fun ω : Ω₃ ↦ ω.2) ⁻¹' S) =
      ∑ p ∈ Finset.univ.filter (· ∈ S), μ {ω : Ω₃ | ω.2 = p} := by
  rw [preimage_biUnion (fun ω : Ω₃ ↦ ω.2) S,
    measure_biUnion_finset (preimage_disjoint _ _) (fun _ _ ↦ measurableSet_bool3 _)]
  rfl
private lemma mkIsSparseJointShift {wP wQ : Ω₃ → ℝ} (hP_nn : ∀ ω, 0 ≤ wP ω)
    (hP_sum : ∑ ω, wP ω = 1) (hQ_nn : ∀ ω, 0 ≤ wQ ω) (hQ_sum : ∑ ω, wQ ω = 1)
    (h : IsAbsContSetting inferInstance (mkBoolMeasure wP hP_nn hP_sum)
      (mkBoolMeasure wQ hQ_nn hQ_sum) boolSigmaX12 boolClassEvents)
    (hP_pos : ∀ i, 0 < ∑ x, (boolClassEvents i).indicator wP x)
    (hQ_pos : ∀ i, 0 < ∑ x, (boolClassEvents i).indicator wQ x)
    (d : Fin 2 → Bool → ℝ) (hd_nn : ∀ i b, 0 ≤ d i b)
    (hd_eq : ∀ (i : Fin 2) (b₁ b₂ : Bool),
      wQ (decide (i = 0), b₁, b₂) / (∑ x, (boolClassEvents i).indicator wQ x) =
        d i b₁ * (wP (decide (i = 0), b₁, b₂) / (∑ x, (boolClassEvents i).indicator wP x))) :
    IsSparseJointShift (mkBoolMeasure wP hP_nn hP_sum) (mkBoolMeasure wQ hQ_nn hQ_sum)
      boolSigmaX1 boolSigmaX12 boolClassEvents := by
  classical
  have := isProb_mkBoolMeasure wP hP_nn hP_sum; have := isProb_mkBoolMeasure wQ hQ_nn hQ_sum
  refine (isSparseJointShift_iff_exists_cond_density boolSigmaX1_le_boolSigmaX12 h).2 fun i ↦ ?_
  have := h.isProbabilityMeasure_cond_source i; have := h.isProbabilityMeasure_cond_target i
  let f : Ω₃ → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (d i ω.2.1)
  have hfm : Measurable[boolSigmaX1] f := boolSigmaX1_def ▸
    (measurable_of_countable fun b ↦ ENNReal.ofReal (d i b)).comp
      (measurable_iff_comap_le.2 le_rfl)
  refine ⟨f, hfm, @Measure.ext _ boolSigmaX12 _ _ fun s hs ↦ ?_⟩
  rw [trim_measurableSet_eq h.sub_sigma hs, @withDensity_apply _ boolSigmaX12 _ f s hs,
    setLIntegral_trim h.sub_sigma (hfm.mono boolSigmaX1_le_boolSigmaX12 le_rfl) hs]
  rw [boolSigmaX12_def] at hs; obtain ⟨S, _, rfl⟩ := hs
  rw [measure_preimage_snd, preimage_biUnion (fun ω : Ω₃ ↦ ω.2) S,
    lintegral_biUnion_finset (preimage_disjoint _ _) (fun _ _ ↦ measurableSet_bool3 _)]
  refine Finset.sum_congr rfl fun ⟨b₁, b₂⟩ _ ↦ ?_
  rw [setLIntegral_congr_fun (measurableSet_bool3 _) (fun _ hω ↦
      congrArg (fun b ↦ ENNReal.ofReal (d i b)) (congrArg Prod.fst hω)), setLIntegral_const,
    ← ENNReal.ofReal_toReal
      (measure_ne_top ((mkBoolMeasure wQ hQ_nn hQ_sum)[|boolClassEvents i]) _),
    ← ENNReal.ofReal_toReal
      (measure_ne_top ((mkBoolMeasure wP hP_nn hP_sum)[|boolClassEvents i]) _)]
  change ENNReal.ofReal (((mkBoolMeasure wQ hQ_nn hQ_sum)[|boolClassEvents i]).real
      {ω | ω.2 = (b₁, b₂)}) =
    ENNReal.ofReal (d i b₁) *
      ENNReal.ofReal (((mkBoolMeasure wP hP_nn hP_sum)[|boolClassEvents i]).real
        {ω | ω.2 = (b₁, b₂)})
  rw [mkBoolMeasure_cond_real_apply hQ_nn hQ_sum _ _ (hQ_pos i),
    mkBoolMeasure_cond_real_apply hP_nn hP_sum _ _ (hP_pos i), sum_ind_class_pair,
    sum_ind_class_pair, hd_eq i b₁ b₂, ENNReal.ofReal_mul (hd_nn i b₁)]
private lemma trim_boolSigmaX12_eq_of_sum_eq {w₁ w₂ : Ω₃ → ℝ} (h₁_nn : ∀ ω, 0 ≤ w₁ ω)
    (h₁_sum : ∑ ω, w₁ ω = 1) (h₂_nn : ∀ ω, 0 ≤ w₂ ω) (h₂_sum : ∑ ω, w₂ ω = 1)
    (hmarg : ∀ b₁ b₂, w₁ (false, b₁, b₂) + w₁ (true, b₁, b₂) =
      w₂ (false, b₁, b₂) + w₂ (true, b₁, b₂)) :
    (mkBoolMeasure w₁ h₁_nn h₁_sum).trim boolSigmaX12_le =
      (mkBoolMeasure w₂ h₂_nn h₂_sum).trim boolSigmaX12_le := by
  classical
  refine @Measure.ext _ boolSigmaX12 _ _ fun s hs ↦ ?_
  rw [trim_measurableSet_eq boolSigmaX12_le hs, trim_measurableSet_eq boolSigmaX12_le hs]
  rw [boolSigmaX12_def] at hs; obtain ⟨S, _, rfl⟩ := hs
  rw [measure_preimage_snd, measure_preimage_snd]
  exact Finset.sum_congr rfl fun ⟨b₁, b₂⟩ _ ↦ by
    rw [mkBoolMeasure_apply, mkBoolMeasure_apply, sum_ind_pair, sum_ind_pair, hmarg b₁ b₂]
private lemma not_isPriorProbShift_of_cond_X1_ne {P Q : Measure Ω₃} (i : Fin 2)
    (hne : (Q[|boolClassEvents i] {ω | ω.2.1 = true}).toReal ≠
      (P[|boolClassEvents i] {ω | ω.2.1 = true}).toReal) :
    ¬ IsPriorProbShift P Q boolSigmaX12 boolClassEvents := fun hPPS ↦
  hne (congrArg ENNReal.toReal ((isPriorProbShift_def P Q boolSigmaX12 boolClassEvents).1 hPPS i
    {ω | ω.2.1 = true} (boolSigmaX1_le_boolSigmaX12 _
      (boolSigmaX1_def ▸ ⟨{true}, measurableSet_singleton true, rfl⟩))))
private lemma not_isStatSufficient_of_atoms {P : Measure Ω₃} {ω₁ ω₂ : Ω₃} (h₁ : P {ω₁} ≠ 0)
    (h₂ : P {ω₂} ≠ 0) (hx : ω₁.2.1 = ω₂.2.1)
    (hne : P[indR(boolClassEvents 0) | boolSigmaX12] ω₁ ≠
      P[indR(boolClassEvents 0) | boolSigmaX12] ω₂) :
    ¬ IsStatSufficient P boolSigmaX1 boolSigmaX12 (labelSigma boolClassEvents) := fun hSuff ↦ by
  have hae := ((isStatSufficient_def P boolSigmaX1 boolSigmaX12
    (labelSigma boolClassEvents)).1 hSuff).2 (boolClassEvents 0)
    (measurableSet_labelSigma_of_mem 0)
  have hat : ∀ ω, P {ω} ≠ 0 → P[indR(boolClassEvents 0) | boolSigmaX12] ω =
      P[indR(boolClassEvents 0) | boolSigmaX1] ω := fun ω h0 ↦ by
    by_contra hc; exact h0 (measure_mono_null (Set.singleton_subset_iff.2 hc) (ae_iff.1 hae))
  rw [boolSigmaX1_def] at hat
  exact hne ((hat ω₁ h₁).trans
    ((eq_of_measurable_comap stronglyMeasurable_condExp.measurable hx).trans (hat ω₂ h₂).symm))
private lemma trim_withDensity_of_measurable_boolSigmaX12 (P : Measure Ω₃)
    (hH : boolSigmaX12 ≤ (inferInstance : MeasurableSpace Ω₃)) {d : Ω₃ → ℝ≥0∞}
    (hd : Measurable[boolSigmaX12] d) :
    (P.withDensity d).trim hH = (P.trim hH).withDensity d := by
  refine @Measure.ext _ boolSigmaX12 _ _ fun s hs ↦ ?_
  rw [trim_measurableSet_eq hH hs, @withDensity_apply _ inferInstance P d s (hH s hs),
    @withDensity_apply _ boolSigmaX12 (P.trim hH) d s hs, setLIntegral_trim hH hd hs]

end BoolTripleHelpers

section RepairedExampleSec43

private noncomputable def repSourceWeight (ω : Ω₃) : ℝ := (1 / 2) *
  (if ω.1 then (if ω.2.1 then 3 / 5 else 2 / 5) else (if ω.2.1 then 2 / 5 else 3 / 5)) *
  (if ω.1 then (if ω.2.2 then 1 / 5 else 4 / 5) else (if ω.2.2 then 3 / 5 else 2 / 5))
private noncomputable def repTargetWeight (ω : Ω₃) : ℝ := (if ω.1 then 11 / 20 else 9 / 20) *
  (if ω.1 then (if ω.2.1 then 9 / 11 else 2 / 11) else (if ω.2.1 then 2 / 3 else 1 / 3)) *
  (if ω.1 then (if ω.2.2 then 1 / 5 else 4 / 5) else (if ω.2.2 then 3 / 5 else 2 / 5))
private lemma repSourceW_nn : ∀ ω, 0 ≤ repSourceWeight ω := by
  rw [forall_bool3]; norm_num [repSourceWeight]
private lemma repSourceW_sum : ∑ ω, repSourceWeight ω = 1 := by
  rw [sum_bool3]; norm_num [repSourceWeight]
private lemma repTargetW_nn : ∀ ω, 0 ≤ repTargetWeight ω := by
  rw [forall_bool3]; norm_num [repTargetWeight]
private lemma repTargetW_sum : ∑ ω, repTargetWeight ω = 1 := by
  rw [sum_bool3]; norm_num [repTargetWeight]

private lemma sjsCovShiftExampleP_eq_mk :
    sjsCovShiftExampleP = mkBoolMeasure repSourceWeight repSourceW_nn repSourceW_sum := by
  rcases counterexample_example_sjs_covshift_params with
    ⟨hPA0, -, hPX1_0, hPX1_1, -, -, hPX2_0, hPX2_1, -, -, hIndep, hSetErr, -⟩
  have := hSetErr.isProbabilityMeasure_cond_source 0
  have := hSetErr.isProbabilityMeasure_cond_source 1
  have pair_r (μ : Measure Ω₃) [IsProbabilityMeasure μ] {s t : Set Ω₃} (hc : sᶜ = t)
      (a b : ℝ≥0∞) (r : ℝ) (h : μ s = a / b) (hr : a.toReal / b.toReal = r) :
      μ.real s = r ∧ μ.real t = 1 - r := by
    have hs : μ.real s = r := by rw [measureReal_def, h, ENNReal.toReal_div, hr]
    exact ⟨hs, by rw [← hc, measureReal_compl (measurableSet_bool3 _), probReal_univ, hs]⟩
  obtain ⟨hPA0_r, hPA1_r⟩ := pair_r _
    (by ext ⟨y, _, _⟩; cases y <;> simp : (boolClassEvents 0)ᶜ = boolClassEvents 1)
    1 2 (1 / 2) hPA0 (by norm_num)
  have hx1 : ({ω : Ω₃ | ω.2.1 = true}ᶜ) = {ω | ω.2.1 = false} := by ext ⟨_, x, _⟩; cases x <;> simp
  have hx2 : ({ω : Ω₃ | ω.2.2 = true}ᶜ) = {ω | ω.2.2 = false} := by ext ⟨_, _, x⟩; cases x <;> simp
  obtain ⟨hX1_0t, hX1_0f⟩ := pair_r _ hx1 3 5 (3 / 5) hPX1_0 (by norm_num)
  obtain ⟨hX1_1t, hX1_1f⟩ := pair_r _ hx1 2 5 (2 / 5) hPX1_1 (by norm_num)
  obtain ⟨hX2_0t, hX2_0f⟩ := pair_r _ hx2 1 5 (1 / 5) hPX2_0 (by norm_num)
  obtain ⟨hX2_1t, hX2_1f⟩ := pair_r _ hx2 3 5 (3 / 5) hPX2_1 (by norm_num)
  refine eq_mkBoolMeasure_of_singleton repSourceW_nn repSourceW_sum fun ⟨y, x₁, x₂⟩ ↦ ?_
  let i : Fin 2 := if y then 0 else 1
  have hsing : ({(y, x₁, x₂)} : Set Ω₃) =
      boolClassEvents i ∩ ({ω | ω.2.1 = x₁} ∩ {ω | ω.2.2 = x₂}) := by
    ext ⟨y', _, _⟩; cases y <;> cases y' <;> simp [i, Prod.ext_iff]
  have hreal : sjsCovShiftExampleP.real {(y, x₁, x₂)} = repSourceWeight (y, x₁, x₂) := by
    rw [hsing, measureReal_def, ← cond_mul_eq_inter (measurableSet_bool3 _), (hIndep i x₁ x₂).1,
      ENNReal.toReal_mul, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
      ← measureReal_def]
    cases y <;> cases x₁ <;> cases x₂ <;> simp only [i, ↓reduceIte, Bool.false_eq_true, hPA0_r,
      hPA1_r, hX1_0t, hX1_1t, hX1_0f, hX1_1f, hX2_0t, hX2_1t, hX2_0f, hX2_1f, repSourceWeight] <;>
      norm_num
  rw [← ENNReal.ofReal_toReal (measure_ne_top sjsCovShiftExampleP {(y, x₁, x₂)}),
    ← measureReal_def, hreal]

/-- Repaired target probability measure `Q` on `Bool × Bool × Bool` (`(Y, X₁, X₂)`) for the
worked covariate-shift and SJS example, with `Q(Y=1) = 11/20`, `Q(Y=0) = 9/20`,
`Q(X₁=1|Y=1) = 9/11`, `Q(X₁=1|Y=0) = 2/3`, `Q(X₂=1|Y=1) = 1/5`, `Q(X₂=1|Y=0) = 3/5`, and
`X₁ ⊥ X₂ | Y`. -/
noncomputable def sjsCovShiftRepairedQ : Measure (Bool × Bool × Bool) :=
  (PMF.ofFintype (fun ω : Bool × Bool × Bool ↦ ENNReal.ofReal
      ((if ω.1 then (11 / 20 : ℝ) else 9 / 20) *
        (if ω.1 then (if ω.2.1 then 9 / 11 else 2 / 11) else (if ω.2.1 then 2 / 3 else 1 / 3)) *
        (if ω.1 then (if ω.2.2 then 1 / 5 else 4 / 5) else (if ω.2.2 then 3 / 5 else 2 / 5))))
    (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun ⟨y, x₁, x₂⟩ _ ↦ by
        cases y <;> cases x₁ <;> cases x₂ <;> norm_num]
      simp only [Fintype.sum_prod_type, Fintype.sum_bool]; norm_num)).toMeasure

/-- `sjsCovShiftRepairedQ` is a probability measure on `Bool × Bool × Bool`. -/
instance isProbabilityMeasure_sjsCovShiftRepairedQ :
    IsProbabilityMeasure sjsCovShiftRepairedQ := PMF.toMeasure.isProbabilityMeasure _

private lemma sjsCovShiftRepairedQ_eq_mk :
    sjsCovShiftRepairedQ = mkBoolMeasure repTargetWeight repTargetW_nn repTargetW_sum := rfl

/-- Repaired worked example showing that covariate shift and SJS are not mutually exclusive:
`sjsCovShiftExampleP` and `sjsCovShiftRepairedQ` satisfy the repaired marginals, class-conditional
distributions, conditional independence `X₁ ⊥ X₂ | Y`, `IsAbsContSetting`,
`(boolSigmaX1, boolSigmaX12)`-SJS, `¬ IsPriorProbShift`, both `boolSigmaX1`-covariate shift (with
matching posteriors `3/5` on `{X₁ = true}` and `2/5` on `{X₁ = false}`) and `boolSigmaX12`-covariate
shift, `boolSigmaX1`-conditional distribution invariance, and exact zero-KL recovery in
`sjsDensityFamily`. -/
theorem repaired_example_sjs_covshift :
    sjsCovShiftRepairedQ (boolClassEvents 0) = 11 / 20 ∧
    sjsCovShiftRepairedQ (boolClassEvents 1) = 9 / 20 ∧
    (sjsCovShiftRepairedQ[|boolClassEvents 0]) {ω | ω.2.1 = true} = 9 / 11 ∧
    (sjsCovShiftRepairedQ[|boolClassEvents 1]) {ω | ω.2.1 = true} = 2 / 3 ∧
    (sjsCovShiftRepairedQ[|boolClassEvents 0]) {ω | ω.2.2 = true} = 1 / 5 ∧
    (sjsCovShiftRepairedQ[|boolClassEvents 1]) {ω | ω.2.2 = true} = 3 / 5 ∧
    (∀ (i : Fin 2) (b₁ b₂ : Bool),
      (sjsCovShiftRepairedQ[|boolClassEvents i]) ({ω | ω.2.1 = b₁} ∩ {ω | ω.2.2 = b₂}) =
        (sjsCovShiftRepairedQ[|boolClassEvents i]) {ω | ω.2.1 = b₁} *
          (sjsCovShiftRepairedQ[|boolClassEvents i]) {ω | ω.2.2 = b₂}) ∧
    IsAbsContSetting inferInstance sjsCovShiftExampleP sjsCovShiftRepairedQ
      boolSigmaX12 boolClassEvents ∧
    IsSparseJointShift sjsCovShiftExampleP sjsCovShiftRepairedQ
      boolSigmaX1 boolSigmaX12 boolClassEvents ∧
    ¬ IsPriorProbShift sjsCovShiftExampleP sjsCovShiftRepairedQ boolSigmaX12 boolClassEvents ∧
    IsCovariateShift sjsCovShiftExampleP sjsCovShiftRepairedQ
      boolSigmaX1 boolSigmaX12 boolClassEvents ∧
    (∀ ω,
      (ω.2.1 = true →
        sjsCovShiftExampleP[(boolClassEvents 0).indicator (fun _ ↦ (1 : ℝ)) | boolSigmaX1] ω =
          3 / 5 ∧
        sjsCovShiftRepairedQ[(boolClassEvents 0).indicator (fun _ ↦ (1 : ℝ)) | boolSigmaX1] ω =
          3 / 5) ∧
      (ω.2.1 = false →
        sjsCovShiftExampleP[(boolClassEvents 0).indicator (fun _ ↦ (1 : ℝ)) | boolSigmaX1] ω =
          2 / 5 ∧
        sjsCovShiftRepairedQ[(boolClassEvents 0).indicator (fun _ ↦ (1 : ℝ)) | boolSigmaX1] ω =
          2 / 5)) ∧
    IsCovariateShift sjsCovShiftExampleP sjsCovShiftRepairedQ
      boolSigmaX12 boolSigmaX12 boolClassEvents ∧
    IsCondDistInvariant sjsCovShiftExampleP sjsCovShiftRepairedQ boolSigmaX1 boolSigmaX12 ∧
    (let hH : boolSigmaX12 ≤ (inferInstance : MeasurableSpace (Bool × Bool × Bool)) :=
        boolSigmaX12_def ▸ measurable_snd.comap_le
      ∃ d ∈ sjsDensityFamily sjsCovShiftExampleP boolSigmaX1 boolSigmaX12 hH boolClassEvents,
        InformationTheory.klDiv (sjsCovShiftRepairedQ.trim hH)
          ((sjsCovShiftExampleP.withDensity d).trim hH) = 0) := by
  have hP_pos : ∀ i : Fin 2, 0 < ∑ x, (boolClassEvents i).indicator repSourceWeight x := fun i ↦ by
    rw [sum_ind_class]; fin_cases i <;> norm_num [repSourceWeight]
  have hQ_pos : ∀ i : Fin 2, 0 < ∑ x, (boolClassEvents i).indicator repTargetWeight x := fun i ↦ by
    rw [sum_ind_class]; fin_cases i <;> norm_num [repTargetWeight]
  have hQX1_0 : (sjsCovShiftRepairedQ[|boolClassEvents 0]) {ω | ω.2.1 = true} = 9 / 11 := by
    rw [sjsCovShiftRepairedQ_eq_mk, mkBoolMeasure_cond_eq_rat repTargetW_nn repTargetW_sum _ _
      (hQ_pos 0) (p := 9) (q := 11) (by norm_num) (by
        rw [sum_ind_class_x1, sum_ind_class]; norm_num [repTargetWeight])]; norm_num
  have hSetting : IsAbsContSetting inferInstance sjsCovShiftExampleP sjsCovShiftRepairedQ
      boolSigmaX12 boolClassEvents := by
    rw [sjsCovShiftExampleP_eq_mk, sjsCovShiftRepairedQ_eq_mk]
    exact mkBoolAbsContSetting repSourceW_nn repSourceW_sum repTargetW_nn repTargetW_sum hP_pos
      hQ_pos (by rw [forall_bool3]; norm_num [repSourceWeight])
  have hSJS : IsSparseJointShift sjsCovShiftExampleP sjsCovShiftRepairedQ
      boolSigmaX1 boolSigmaX12 boolClassEvents := by
    let d : Fin 2 → Bool → ℝ := fun i b ↦
      if i = 0 then (if b then 15 / 11 else 5 / 11) else (if b then 5 / 3 else 5 / 9)
    rw [sjsCovShiftExampleP_eq_mk, sjsCovShiftRepairedQ_eq_mk]
    refine mkIsSparseJointShift repSourceW_nn repSourceW_sum repTargetW_nn repTargetW_sum
      (sjsCovShiftExampleP_eq_mk ▸ sjsCovShiftRepairedQ_eq_mk ▸ hSetting) hP_pos hQ_pos d
      (fun i b ↦ by fin_cases i <;> cases b <;> norm_num [d]) fun i b₁ b₂ ↦ ?_
    rw [sum_ind_class, sum_ind_class]
    fin_cases i <;> cases b₁ <;> cases b₂ <;> norm_num [repSourceWeight, repTargetWeight, d]
  have hPostF_eq : ∀ (i : Fin 2) (ω : Ω₃),
      sjsCovShiftExampleP[indR(boolClassEvents i) | boolSigmaX1] ω =
        (if i = 0 then (if ω.2.1 then 3 / 5 else 2 / 5) else (if ω.2.1 then 2 / 5 else 3 / 5)) ∧
      sjsCovShiftRepairedQ[indR(boolClassEvents i) | boolSigmaX1] ω =
        (if i = 0 then (if ω.2.1 then 3 / 5 else 2 / 5)
          else (if ω.2.1 then 2 / 5 else 3 / 5)) := fun i ω ↦ by
    let g : Bool → ℝ := fun b ↦
      if i = 0 then (if b then 3 / 5 else 2 / 5) else (if b then 2 / 5 else 3 / 5)
    rw [sjsCovShiftExampleP_eq_mk, sjsCovShiftRepairedQ_eq_mk]
    exact ⟨condExp_X1_class repSourceW_nn repSourceW_sum i g
        (fun b₁ ↦ by cases b₁ <;> norm_num [repSourceWeight])
        (fun b₁ ↦ by fin_cases i <;> cases b₁ <;> norm_num [repSourceWeight, g]) ω,
      condExp_X1_class repTargetW_nn repTargetW_sum i g
        (fun b₁ ↦ by cases b₁ <;> norm_num [repTargetWeight])
        (fun b₁ ↦ by fin_cases i <;> cases b₁ <;> norm_num [repTargetWeight, g]) ω⟩
  have hCSF : IsCovariateShift sjsCovShiftExampleP sjsCovShiftRepairedQ
      boolSigmaX1 boolSigmaX12 boolClassEvents :=
    (isCovariateShift_iff_condExp_eq boolSigmaX1_le_boolSigmaX12 hSetting).2 fun i ↦
      Filter.Eventually.of_forall fun ω ↦ (hPostF_eq i ω).2.trans (hPostF_eq i ω).1.symm
  have hCSH : IsCovariateShift sjsCovShiftExampleP sjsCovShiftRepairedQ
      boolSigmaX12 boolSigmaX12 boolClassEvents := hSJS.isCovariateShift_of_sub hSetting hCSF
  refine ⟨?_, ?_, hQX1_0, ?_, ?_, ?_, ?_, hSetting, hSJS, ?_, hCSF, ?_, hCSH, ?_, ?_⟩
  · rw [sjsCovShiftRepairedQ_eq_mk, mkBoolMeasure_apply, sum_ind_class]; norm_num [repTargetWeight]
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  · rw [sjsCovShiftRepairedQ_eq_mk, mkBoolMeasure_apply, sum_ind_class]; norm_num [repTargetWeight]
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  · rw [sjsCovShiftRepairedQ_eq_mk, mkBoolMeasure_cond_eq_rat repTargetW_nn repTargetW_sum _ _
      (hQ_pos 1) (p := 2) (q := 3) (by norm_num) (by
        rw [sum_ind_class_x1, sum_ind_class]; norm_num [repTargetWeight])]; norm_num
  · rw [sjsCovShiftRepairedQ_eq_mk, mkBoolMeasure_cond_eq_rat repTargetW_nn repTargetW_sum _ _
      (hQ_pos 0) (p := 1) (q := 5) (by norm_num) (by
        rw [sum_ind_class_x2, sum_ind_class]; norm_num [repTargetWeight])]; norm_num
  · rw [sjsCovShiftRepairedQ_eq_mk, mkBoolMeasure_cond_eq_rat repTargetW_nn repTargetW_sum _ _
      (hQ_pos 1) (p := 3) (q := 5) (by norm_num) (by
        rw [sum_ind_class_x2, sum_ind_class]; norm_num [repTargetWeight])]; norm_num
  · intro i b₁ b₂
    rw [sjsCovShiftRepairedQ_eq_mk,
      show ({ω : Ω₃ | ω.2.1 = b₁} ∩ {ω | ω.2.2 = b₂}) = {ω | ω.2 = (b₁, b₂)} by
        ext ⟨_, _, _⟩; simp [Prod.ext_iff],
      mkBoolMeasure_cond_apply repTargetW_nn repTargetW_sum _ _ (hQ_pos i),
      mkBoolMeasure_cond_apply repTargetW_nn repTargetW_sum _ _ (hQ_pos i),
      mkBoolMeasure_cond_apply repTargetW_nn repTargetW_sum _ _ (hQ_pos i),
      ← ENNReal.ofReal_mul (div_nonneg (sum_ind_nonneg repTargetW_nn _) (hQ_pos i).le)]
    congr 1; rw [sum_ind_class_pair, sum_ind_class_x1, sum_ind_class_x2, sum_ind_class]
    fin_cases i <;> cases b₁ <;> cases b₂ <;> norm_num [repTargetWeight]
  · exact not_isPriorProbShift_of_cond_X1_ne 0 (by
      rw [hQX1_0, (counterexample_example_sjs_covshift_params).2.2.1,
        ENNReal.toReal_div, ENNReal.toReal_div]; norm_num)
  · intro ω; obtain ⟨hp, hq⟩ := hPostF_eq 0 ω
    exact ⟨fun h ↦ by simp only [hp, hq, h]; norm_num, fun h ↦ by simp only [hp, hq, h]; norm_num⟩
  · refine isCondDistInvariant_of_isSparseJointShift_of_isCovariateShift hSetting hSJS hCSH fun i ↦
      Filter.Eventually.of_forall fun ω ↦ ?_
    let g : Bool × Bool → ℝ := fun p ↦ repSourceWeight (decide (i = 0), p.1, p.2) /
      (repSourceWeight (false, p.1, p.2) + repSourceWeight (true, p.1, p.2))
    have hce := condExp_X12_class repSourceW_nn repSourceW_sum i g
      (fun b₁ b₂ ↦ by cases b₁ <;> cases b₂ <;> norm_num [repSourceWeight])
      (fun b₁ b₂ ↦ (mul_div_cancel₀ _ (by
        cases b₁ <;> cases b₂ <;> norm_num [repSourceWeight])).symm) ω
    rw [sjsCovShiftExampleP_eq_mk, hce]; obtain ⟨b₁, b₂⟩ := ω.2
    fin_cases i <;> cases b₁ <;> cases b₂ <;> norm_num [g, repSourceWeight]
  · have := isProbabilityMeasure_trim boolSigmaX12_le sjsCovShiftExampleP
    have := isProbabilityMeasure_trim boolSigmaX12_le sjsCovShiftRepairedQ
    have hmin := klDiv_min_zero_of_isSparseJointShift (le_refl boolSigmaX1)
      boolSigmaX1_le_boolSigmaX12 hSetting hSJS
    refine ⟨_, hmin.1, ?_⟩
    rw [trim_withDensity_of_measurable_boolSigmaX12 sjsCovShiftExampleP boolSigmaX12_le
        (@Measure.measurable_rnDeriv Ω₃ boolSigmaX12 _ _),
      Measure.withDensity_rnDeriv_eq _ _ hSetting.ac_H]
    exact hmin.2.2.1

end RepairedExampleSec43

section IdentifiabilityAndCounterexampleWitnesses

private noncomputable def identWeightP (ω : Ω₃) : ℝ :=
  (1 / 4) * (if ω.1 == ω.2.2 then 3 / 4 else 1 / 4)
private noncomputable def identWeightQ (ω : Ω₃) : ℝ :=
  identWeightP ω *
    (if ω.1 then (if ω.2.1 then 9 / 5 else 3 / 5) else (if ω.2.1 then 2 / 5 else 6 / 5))
private noncomputable def identWeightQsq (ω : Ω₃) : ℝ :=
  (1 / 4) * (if ω.1 then (if ω.2.2 then 9 / 16 else 1 / 16)
    else (if ω.2.2 then 7 / 16 else 15 / 16))
private lemma identP_nn : ∀ ω, 0 ≤ identWeightP ω := by rw [forall_bool3]; norm_num [identWeightP]
private lemma identP_sum : ∑ ω, identWeightP ω = 1 := by rw [sum_bool3]; norm_num [identWeightP]
private noncomputable def identP : Measure Ω₃ := mkBoolMeasure identWeightP identP_nn identP_sum
private lemma identP_eq : identP = mkBoolMeasure identWeightP identP_nn identP_sum := rfl
private instance instIsProbIdentP : IsProbabilityMeasure identP :=
  isProb_mkBoolMeasure identWeightP identP_nn identP_sum
private lemma identP_pos : ∀ i : Fin 2, 0 < ∑ x, (boolClassEvents i).indicator identWeightP x :=
  fun i ↦ by rw [sum_ind_class]; fin_cases i <;> norm_num [identWeightP]
private noncomputable def identPostH (i : Fin 2) (p : Bool × Bool) : ℝ :=
  if i = 0 then (if p.2 then 3 / 4 else 1 / 4) else (if p.2 then 1 / 4 else 3 / 4)
private lemma identP_postH_eq (i : Fin 2) (ω : Ω₃) :
    identP[indR(boolClassEvents i) | boolSigmaX12] ω = identPostH i ω.2 :=
  condExp_X12_class identP_nn identP_sum i (identPostH i)
    (fun b₁ b₂ ↦ by cases b₁ <;> cases b₂ <;> norm_num [identWeightP])
    (fun b₁ b₂ ↦ by fin_cases i <;> cases b₁ <;> cases b₂ <;> norm_num [identWeightP, identPostH]) ω
private lemma identP_postF_eq (ω : Ω₃) :
    identP[indR(boolClassEvents 0) | boolSigmaX1] ω = 1 / 2 :=
  condExp_X1_class identP_nn identP_sum 0 (fun _ ↦ 1 / 2)
    (fun b₁ ↦ by cases b₁ <;> norm_num [identWeightP])
    (fun b₁ ↦ by cases b₁ <;> norm_num [identWeightP]) ω
private lemma identP_postH0_bds (ω : Ω₃) :
    0 < identP[indR(boolClassEvents 0) | boolSigmaX12] ω ∧
      identP[indR(boolClassEvents 0) | boolSigmaX12] ω < 1 := by
  rw [identP_postH_eq]; cases hx : ω.2.2 <;> simp [identPostH, hx] <;> norm_num
private lemma identP_post_rank_eq_two :
    identP {ω | (condExpMatrix identP (boolSigmaX1 ⊔ boolSigmaX1) boolClassEvents
      (fun i ↦ identP[indR(boolClassEvents i) | boolSigmaX12]) ω).rank = 2} = 1 :=
  mkBoolMeasure_rank_eq_two identP_nn identP_sum
    (fun i ↦ identP[indR(boolClassEvents i) | boolSigmaX12])
    (fun i j _ ↦ if i = j then 5 / 8 else 3 / 8) identP_pos
    (fun j b₁ ↦ by fin_cases j <;> cases b₁ <;> norm_num [identWeightP])
    (fun i j b₁ ↦ by
      simp only [identP_postH_eq]
      fin_cases i <;> fin_cases j <;> cases b₁ <;> norm_num [identWeightP, identPostH])
    (fun _ ↦ by norm_num)

/-- Joint non-vacuity witness for identifiability and
`IsCrispClassifier` on `Bool × Bool × Bool`: `P[A₀ | H]` varies strictly
with `X₂` on both `{X₁ = true}` and `{X₁ = false}` (`0 < P[A₀ | H] < 1`), both the posterior
matrix and the crisp-classifier matrix have `boolSigmaX1`-rank `2` almost surely, and `Q` is
uniquely identified on `σ(boolSigmaX12 ∪ labelSigma boolClassEvents)`. -/
theorem exists_identifiable_sparseJointShift_witness :
    ∃ P Q : Measure (Bool × Bool × Bool),
      ∃ (_ : IsProbabilityMeasure P) (_ : IsProbabilityMeasure Q),
        let C : Fin 2 → Set (Bool × Bool × Bool) :=
          fun i ↦ if i = 0 then {ω | ω.2.2 = true} else {ω | ω.2.2 = false}
        let X : Fin 2 → (Bool × Bool × Bool) → ℝ :=
          fun i ↦ P[(boolClassEvents i).indicator (fun _ ↦ (1 : ℝ)) | boolSigmaX12]
        ∃ hPQ : IsAbsContSetting inferInstance P Q boolSigmaX12 boolClassEvents,
          IsSparseJointShift P Q boolSigmaX1 boolSigmaX12 boolClassEvents ∧
          ¬ IsPriorProbShift P Q boolSigmaX12 boolClassEvents ∧
          (∀ ω, 0 < X 0 ω ∧ X 0 ω < 1) ∧
          P {ω | X 0 ω = P[(boolClassEvents 0).indicator (fun _ ↦ (1 : ℝ)) |
            boolSigmaX1 ⊔ boolSigmaX1] ω} < 1 ∧
          IsCrispClassifier boolSigmaX12 C ∧
          P {ω | (condExpMatrix P (boolSigmaX1 ⊔ boolSigmaX1) boolClassEvents X ω).rank = 2} = 1 ∧
          P {ω | (condExpMatrix P (boolSigmaX1 ⊔ boolSigmaX1) boolClassEvents
            (fun i ↦ (C i).indicator (fun _ ↦ (1 : ℝ))) ω).rank = 2} = 1 ∧
          (∀ (Q' : Measure (Bool × Bool × Bool)) [IsProbabilityMeasure Q'],
            Q'.trim hPQ.sub_sigma = Q.trim hPQ.sub_sigma →
            Q'.trim hPQ.toIsClassificationSetting.sup_le ≪
              P.trim hPQ.toIsClassificationSetting.sup_le →
            IsSparseJointShift P Q' boolSigmaX1 boolSigmaX12 boolClassEvents →
            ∀ M, MeasurableSet[boolSigmaX12 ⊔ labelSigma boolClassEvents] M → Q' M = Q M) := by
  have hQ_nn : ∀ ω, 0 ≤ identWeightQ ω := by
    rw [forall_bool3]; norm_num [identWeightQ, identWeightP]
  have hQ_sum : ∑ ω, identWeightQ ω = 1 := by rw [sum_bool3]; norm_num [identWeightQ, identWeightP]
  let Q := mkBoolMeasure identWeightQ hQ_nn hQ_sum
  have : IsProbabilityMeasure Q := isProb_mkBoolMeasure identWeightQ hQ_nn hQ_sum
  have hQ_pos : ∀ i : Fin 2, 0 < ∑ x, (boolClassEvents i).indicator identWeightQ x := fun i ↦ by
    rw [sum_ind_class]; fin_cases i <;> norm_num [identWeightQ, identWeightP]
  have hSetting : IsAbsContSetting inferInstance identP Q boolSigmaX12 boolClassEvents :=
    mkBoolAbsContSetting identP_nn identP_sum hQ_nn hQ_sum identP_pos hQ_pos
      (by rw [forall_bool3]; norm_num [identWeightP])
  have hSJS : IsSparseJointShift identP Q boolSigmaX1 boolSigmaX12 boolClassEvents := by
    let d : Fin 2 → Bool → ℝ := fun i b ↦
      if i = 0 then (if b then 3 / 2 else 1 / 2) else (if b then 1 / 2 else 3 / 2)
    refine mkIsSparseJointShift identP_nn identP_sum hQ_nn hQ_sum hSetting identP_pos hQ_pos d
      (fun i b ↦ by fin_cases i <;> cases b <;> norm_num [d]) fun i b₁ b₂ ↦ ?_
    rw [sum_ind_class, sum_ind_class]
    fin_cases i <;> cases b₁ <;> cases b₂ <;> norm_num [identWeightP, identWeightQ, d]
  let C : Fin 2 → Set Ω₃ := fun i ↦ if i = 0 then {ω | ω.2.2 = true} else {ω | ω.2.2 = false}
  refine ⟨identP, Q, inferInstance, inferInstance, hSetting, hSJS, ?_, identP_postH0_bds, ?_, ?_,
    identP_post_rank_eq_two, ?_, ?_⟩
  · refine not_isPriorProbShift_of_cond_X1_ne 0 (by
      rw [identP_eq,
        mkBoolMeasure_cond_eq_rat hQ_nn hQ_sum _ _ (hQ_pos 0) (p := 3) (q := 4) (by norm_num) (by
          rw [sum_ind_class_x1, sum_ind_class]; norm_num [identWeightQ, identWeightP]),
        mkBoolMeasure_cond_eq_rat identP_nn identP_sum _ _ (identP_pos 0) (p := 1) (q := 2)
          (by norm_num) (by rw [sum_ind_class_x1, sum_ind_class]; norm_num [identWeightP]),
        ENNReal.toReal_div, ENNReal.toReal_div]; norm_num)
  · have hempty : {ω | identP[indR(boolClassEvents 0) | boolSigmaX12] ω =
        identP[indR(boolClassEvents 0) | boolSigmaX1 ⊔ boolSigmaX1] ω} = ∅ := by
      ext ⟨_, _, x₂⟩; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, sup_idem]
      rw [identP_postH_eq, identP_postF_eq]; cases x₂ <;> norm_num [identPostH]
    rw [hempty, measure_empty]; exact zero_lt_one
  · refine ⟨fun i ↦ ?_,
      fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [disjoint_left],
      by ext ⟨_, _, x₂⟩; cases x₂ <;> simp [Fin.exists_fin_two]⟩
    rw [boolSigmaX12_def]; fin_cases i
    · exact ⟨{p : Bool × Bool | p.2 = true}, (Set.to_countable _).measurableSet, rfl⟩
    · exact ⟨{p : Bool × Bool | p.2 = false}, (Set.to_countable _).measurableSet, rfl⟩
  · exact mkBoolMeasure_rank_eq_two identP_nn identP_sum (fun i ↦ indR(C i))
      (fun i j _ ↦ if i = j then 3 / 4 else 1 / 4) identP_pos
      (fun j b₁ ↦ by fin_cases j <;> cases b₁ <;> norm_num [identWeightP])
      (fun i j b₁ ↦ by
        fin_cases i <;> fin_cases j <;> cases b₁ <;> simp [C] <;> norm_num [identWeightP])
      (fun _ ↦ by norm_num)
  · exact fun Q' _ hQQ' hQ'ac hSJS' M hM ↦ identifiability hSetting hQQ' hQ'ac hSJS hSJS'
      (fun _ ↦ stronglyMeasurable_condExp.measurable)
      (fun i ⟨y, x₁, x₂⟩ ↦ by
        change 0 ≤ identP[indR(boolClassEvents i) | boolSigmaX12] (y, x₁, x₂)
        rw [identP_postH_eq]; fin_cases i <;> cases x₂ <;> norm_num [identPostH])
      (fun _ ↦ Integrable.of_finite) identP_post_rank_eq_two M hM

/-- Joint non-vacuity witness for the sharp conditional-variance rank exclusion: instantiating
`not_isSparseJointShift_of_sq_posterior_of_posterior_rank_eq_two` on `identP` and `identQsq`
(with `Q_sq|_H = P|_H` and `Q_sq[A₀ | H] = (P[A₀ | H])^2`), together with a
covariate-shift-without-SJS witness on the same source distribution `P`. -/
theorem exists_sharp_example_cdi_not_sjs_witness :
    ∃ P Q_sq : Measure (Bool × Bool × Bool),
      ∃ (_ : IsProbabilityMeasure P) (_ : IsProbabilityMeasure Q_sq),
        ∃ h : IsAbsContSetting inferInstance P Q_sq boolSigmaX12 boolClassEvents,
          Q_sq.trim h.sub_sigma = P.trim h.sub_sigma ∧
          IsCondDistInvariant P Q_sq boolSigmaX1 boolSigmaX12 ∧
          (Q_sq[(boolClassEvents 0).indicator (fun _ ↦ (1 : ℝ)) | boolSigmaX12] =ᵐ[Q_sq]
            fun ω ↦ (P[(boolClassEvents 0).indicator (fun _ ↦ (1 : ℝ)) |
              boolSigmaX12] ω) ^ 2) ∧
          P {ω | (condExpMatrix P boolSigmaX1 boolClassEvents
            (fun i ↦ P[(boolClassEvents i).indicator (fun _ ↦ (1 : ℝ)) | boolSigmaX12])
            ω).rank = 2} = 1 ∧
          ¬ IsCovariateShift P Q_sq boolSigmaX12 boolSigmaX12 boolClassEvents ∧
          ¬ IsSparseJointShift P Q_sq boolSigmaX1 boolSigmaX12 boolClassEvents ∧
          (∃ Qstar : Measure (Bool × Bool × Bool), IsProbabilityMeasure Qstar ∧ Qstar ≪ P ∧
            IsAbsContSetting inferInstance P Qstar boolSigmaX12 boolClassEvents ∧
            IsCovariateShift P Qstar boolSigmaX12 boolSigmaX12 boolClassEvents ∧
            ¬ IsCovariateShift P Qstar boolSigmaX1 boolSigmaX12 boolClassEvents ∧
            ¬ IsSparseJointShift P Qstar boolSigmaX1 boolSigmaX12 boolClassEvents) := by
  have hQ_nn : ∀ ω, 0 ≤ identWeightQsq ω := by rw [forall_bool3]; norm_num [identWeightQsq]
  have hQ_sum : ∑ ω, identWeightQsq ω = 1 := by rw [sum_bool3]; norm_num [identWeightQsq]
  let Q_sq := mkBoolMeasure identWeightQsq hQ_nn hQ_sum
  have : IsProbabilityMeasure Q_sq := isProb_mkBoolMeasure identWeightQsq hQ_nn hQ_sum
  have hQ_pos : ∀ i : Fin 2, 0 < ∑ x, (boolClassEvents i).indicator identWeightQsq x := fun i ↦ by
    rw [sum_ind_class]; fin_cases i <;> norm_num [identWeightQsq]
  have hSetting : IsAbsContSetting inferInstance identP Q_sq boolSigmaX12 boolClassEvents :=
    mkBoolAbsContSetting identP_nn identP_sum hQ_nn hQ_sum identP_pos hQ_pos
      (by rw [forall_bool3]; norm_num [identWeightP])
  have htrim_eq : Q_sq.trim hSetting.sub_sigma = identP.trim hSetting.sub_sigma :=
    trim_boolSigmaX12_eq_of_sum_eq hQ_nn hQ_sum identP_nn identP_sum fun b₁ b₂ ↦ by
      cases b₁ <;> cases b₂ <;> norm_num [identWeightQsq, identWeightP]
  have hCDI : IsCondDistInvariant identP Q_sq boolSigmaX1 boolSigmaX12 :=
    (isCondDistInvariant_iff_exists_density boolSigmaX1_le_boolSigmaX12
      hSetting.sub_sigma hSetting.ac_H).2 ⟨1, measurable_const, by rw [htrim_eq, withDensity_one]⟩
  have hQsq_post : ∀ ω, Q_sq[indR(boolClassEvents 0) | boolSigmaX12] ω =
      if ω.2.2 then 9 / 16 else 1 / 16 :=
    condExp_X12_class hQ_nn hQ_sum 0 (fun p ↦ if p.2 then 9 / 16 else 1 / 16)
      (fun b₁ b₂ ↦ by cases b₁ <;> cases b₂ <;> norm_num [identWeightQsq])
      (fun b₁ b₂ ↦ by cases b₁ <;> cases b₂ <;> norm_num [identWeightQsq])
  have hSq : Q_sq[indR(boolClassEvents 0) | boolSigmaX12] =ᵐ[Q_sq]
      fun ω ↦ (identP[indR(boolClassEvents 0) | boolSigmaX12] ω) ^ 2 :=
    Filter.Eventually.of_forall fun ⟨_, _, x₂⟩ ↦ by
      dsimp only; rw [hQsq_post, identP_postH_eq]; cases x₂ <;> norm_num [identPostH]
  have hQ_bds : 0 < Q_sq {ω | 0 < identP[indR(boolClassEvents 0) | boolSigmaX12] ω ∧
      identP[indR(boolClassEvents 0) | boolSigmaX12] ω < 1} := by
    rw [show {ω | 0 < identP[indR(boolClassEvents 0) | boolSigmaX12] ω ∧
        identP[indR(boolClassEvents 0) | boolSigmaX12] ω < 1} = Set.univ from
      Set.eq_univ_of_forall identP_postH0_bds, measure_univ]
    exact zero_lt_one
  have hrank : identP {ω | (condExpMatrix identP boolSigmaX1 boolClassEvents
      (fun i ↦ identP[indR(boolClassEvents i) | boolSigmaX12]) ω).rank = 2} = 1 := by
    simpa only [sup_idem] using identP_post_rank_eq_two
  obtain ⟨hNotCS, hNotSJS⟩ := not_isSparseJointShift_of_sq_posterior_of_posterior_rank_eq_two
    hSetting hCDI hSq hrank hQ_bds
  have hNotSuff := not_isStatSufficient_of_atoms (P := identP)
    (ω₁ := (true, true, true)) (ω₂ := (false, true, false))
    (by rw [identP_eq, mkBoolMeasure_singleton]; norm_num [identWeightP])
    (by rw [identP_eq, mkBoolMeasure_singleton]; norm_num [identWeightP]) rfl
    (by rw [identP_postH_eq, identP_postH_eq]; norm_num [identPostH])
  exact ⟨identP, Q_sq, inferInstance, inferInstance, hSetting, htrim_eq, hCDI, hSq, hrank,
    hNotCS, hNotSJS, exists_isCovariateShift_not_isSparseJointShift boolSigmaX1_le_boolSigmaX12
      hSetting.toIsClassificationSetting (Filter.Eventually.of_forall identP_postH0_bds) hNotSuff⟩

/-- Standalone non-vacuity witness instantiating covariate shift without SJS (`\label{ex:notSJS}`
via `exists_isCovariateShift_not_isSparseJointShift`): `Qstar ≪ P` satisfies
`boolSigmaX12`-covariate shift while failing both `boolSigmaX1`-covariate shift and
`(boolSigmaX1, boolSigmaX12)`-SJS. -/
theorem exists_covariateShift_not_sjs_witness :
    ∃ P Qstar : Measure (Bool × Bool × Bool),
      IsProbabilityMeasure P ∧ IsProbabilityMeasure Qstar ∧ Qstar ≪ P ∧
      IsAbsContSetting inferInstance P Qstar boolSigmaX12 boolClassEvents ∧
      IsCovariateShift P Qstar boolSigmaX12 boolSigmaX12 boolClassEvents ∧
      ¬ IsCovariateShift P Qstar boolSigmaX1 boolSigmaX12 boolClassEvents ∧
      ¬ IsSparseJointShift P Qstar boolSigmaX1 boolSigmaX12 boolClassEvents := by
  obtain ⟨P, _, hP, _, _, _, _, _, _, _, _, ⟨Qstar, hQ, hac, hAbs, hCSH, hNotCSF, hNotSJS⟩⟩ :=
    exists_sharp_example_cdi_not_sjs_witness
  exact ⟨P, Qstar, hP, hQ, hac, hAbs, hCSH, hNotCSF, hNotSJS⟩

end IdentifiabilityAndCounterexampleWitnesses

section StatisticalSufficiencyWitness

private noncomputable def suffWeightP (ω : Ω₃) : ℝ :=
  (1 / 2) * (if ω.1 == ω.2.1 then 3 / 4 else 1 / 4) * (if ω.2.1 == ω.2.2 then 2 / 3 else 1 / 3)
private noncomputable def suffWeightQ (ω : Ω₃) : ℝ :=
  suffWeightP ω *
    (if ω.1 then (if ω.2.1 then 10 / 9 else 5 / 3) else (if ω.2.1 then 1 else 2 / 3))

/-- Joint non-vacuity witness for statistical sufficiency: `boolSigmaX1` is sufficient for
`boolSigmaX12` with
respect to `labelSigma boolClassEvents` under `P` (with `P[A_i | H] = P[A_i | F]` depending
strictly on `X₁` and `X₂` correlated with `X₁`), `(P, Q)` satisfies `(F, H)`-SJS with
`¬ IsPriorProbShift P Q H A`, and hence `boolSigmaX12` is `boolSigmaX1`-conditionally invariant
between `P` and `Q` and `boolSigmaX1` remains sufficient under `Q`. -/
theorem exists_statSufficient_sparseJointShift_witness :
    ∃ P Q : Measure (Bool × Bool × Bool),
      ∃ (_ : IsProbabilityMeasure P) (_ : IsProbabilityMeasure Q),
        IsAbsContSetting inferInstance P Q boolSigmaX12 boolClassEvents ∧
        IsStatSufficient P boolSigmaX1 boolSigmaX12 (labelSigma boolClassEvents) ∧
        IsSparseJointShift P Q boolSigmaX1 boolSigmaX12 boolClassEvents ∧
        ¬ IsPriorProbShift P Q boolSigmaX12 boolClassEvents ∧
        IsCondDistInvariant P Q boolSigmaX1 boolSigmaX12 ∧
        IsStatSufficient Q boolSigmaX1 boolSigmaX12 (labelSigma boolClassEvents) := by
  have hP_nn : ∀ ω, 0 ≤ suffWeightP ω := by rw [forall_bool3]; norm_num [suffWeightP]
  have hP_sum : ∑ ω, suffWeightP ω = 1 := by rw [sum_bool3]; norm_num [suffWeightP]
  have hQ_nn : ∀ ω, 0 ≤ suffWeightQ ω := by
    rw [forall_bool3]; norm_num [suffWeightQ, suffWeightP]
  have hQ_sum : ∑ ω, suffWeightQ ω = 1 := by
    rw [sum_bool3]; norm_num [suffWeightQ, suffWeightP]
  let P := mkBoolMeasure suffWeightP hP_nn hP_sum
  let Q := mkBoolMeasure suffWeightQ hQ_nn hQ_sum
  have : IsProbabilityMeasure P := isProb_mkBoolMeasure suffWeightP hP_nn hP_sum
  have : IsProbabilityMeasure Q := isProb_mkBoolMeasure suffWeightQ hQ_nn hQ_sum
  have hP_pos : ∀ i : Fin 2, 0 < ∑ x, (boolClassEvents i).indicator suffWeightP x := fun i ↦ by
    rw [sum_ind_class]; fin_cases i <;> norm_num [suffWeightP]
  have hQ_pos : ∀ i : Fin 2, 0 < ∑ x, (boolClassEvents i).indicator suffWeightQ x := fun i ↦ by
    rw [sum_ind_class]; fin_cases i <;> norm_num [suffWeightQ, suffWeightP]
  have hSetting := mkBoolAbsContSetting hP_nn hP_sum hQ_nn hQ_sum hP_pos hQ_pos
    (by rw [forall_bool3]; norm_num [suffWeightP])
  have hSuffP : IsStatSufficient P boolSigmaX1 boolSigmaX12 (labelSigma boolClassEvents) := by
    refine (isStatSufficient_labelSigma_iff P hSetting.measurable_class
      hSetting.pairwise_disjoint hSetting.iUnion_eq_univ).2
      ⟨boolSigmaX1_le_boolSigmaX12, fun i ↦ ?_⟩
    let g : Bool → ℝ := fun b ↦
      if i = 0 then (if b then 3 / 4 else 1 / 4) else (if b then 1 / 4 else 3 / 4)
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    rw [condExp_X12_class hP_nn hP_sum i (fun p ↦ g p.1)
        (fun b₁ b₂ ↦ by cases b₁ <;> cases b₂ <;> norm_num [suffWeightP])
        (fun b₁ b₂ ↦ by fin_cases i <;> cases b₁ <;> cases b₂ <;> norm_num [suffWeightP, g]),
      condExp_X1_class hP_nn hP_sum i g
        (fun b₁ ↦ by cases b₁ <;> norm_num [suffWeightP])
        (fun b₁ ↦ by fin_cases i <;> cases b₁ <;> norm_num [suffWeightP, g])]
  have hSJS : IsSparseJointShift P Q boolSigmaX1 boolSigmaX12 boolClassEvents := by
    let d : Fin 2 → Bool → ℝ := fun i b ↦
      if i = 0 then (if b then 8 / 9 else 4 / 3) else (if b then 4 / 3 else 8 / 9)
    refine mkIsSparseJointShift hP_nn hP_sum hQ_nn hQ_sum hSetting hP_pos hQ_pos d
      (fun i b ↦ by fin_cases i <;> cases b <;> norm_num [d]) fun i b₁ b₂ ↦ ?_
    rw [sum_ind_class, sum_ind_class]
    fin_cases i <;> cases b₁ <;> cases b₂ <;> norm_num [suffWeightP, suffWeightQ, d]
  have hNotPPS : ¬ IsPriorProbShift P Q boolSigmaX12 boolClassEvents :=
    not_isPriorProbShift_of_cond_X1_ne 0 (by
      rw [mkBoolMeasure_cond_eq_rat hQ_nn hQ_sum _ _ (hQ_pos 0) (p := 2) (q := 3) (by norm_num) (by
          rw [sum_ind_class_x1, sum_ind_class]; norm_num [suffWeightQ, suffWeightP]),
        mkBoolMeasure_cond_eq_rat hP_nn hP_sum _ _ (hP_pos 0) (p := 3) (q := 4) (by norm_num) (by
          rw [sum_ind_class_x1, sum_ind_class]; norm_num [suffWeightP]),
        ENNReal.toReal_div, ENNReal.toReal_div]; norm_num)
  obtain ⟨hCDI, hSuffQ⟩ := hSuffP.condDistInvariant_and_target_sufficient hSetting hSJS
  exact ⟨P, Q, inferInstance, inferInstance, hSetting, hSuffP, hSJS, hNotPPS, hCDI, hSuffQ⟩

end StatisticalSufficiencyWitness

section Remark52SEESD

private noncomputable def rem52WeightP (ω : Ω₃) : ℝ :=
  (1 / 2) * (if ω.1 == ω.2.2 then 3 / 8 else 1 / 8)
private noncomputable def rem52WeightQ2 (ω : Ω₃) : ℝ :=
  rem52WeightP ω * (if ω.2.2 then 9 / 5 else 1 / 5)
private noncomputable def rem52WeightQhat (ω : Ω₃) : ℝ :=
  rem52WeightQ2 ω * (if ω.2.2 then (if ω.2.1 then 101 / 100 else 99 / 100) else 1)
private lemma rem52P_nn : ∀ ω, 0 ≤ rem52WeightP ω := by
  rw [forall_bool3]; norm_num [rem52WeightP]
private lemma rem52P_sum : ∑ ω, rem52WeightP ω = 1 := by
  rw [sum_bool3]; norm_num [rem52WeightP]
private lemma rem52Q2_nn : ∀ ω, 0 ≤ rem52WeightQ2 ω := by
  rw [forall_bool3]; norm_num [rem52WeightQ2, rem52WeightP]
private lemma rem52Q2_sum : ∑ ω, rem52WeightQ2 ω = 1 := by
  rw [sum_bool3]; norm_num [rem52WeightQ2, rem52WeightP]
private lemma rem52Qhat_nn : ∀ ω, 0 ≤ rem52WeightQhat ω := by
  rw [forall_bool3]; norm_num [rem52WeightQhat, rem52WeightQ2, rem52WeightP]
private lemma rem52Qhat_sum : ∑ ω, rem52WeightQhat ω = 1 := by
  rw [sum_bool3]; norm_num [rem52WeightQhat, rem52WeightQ2, rem52WeightP]
private noncomputable def rem52P : Measure Ω₃ := mkBoolMeasure rem52WeightP rem52P_nn rem52P_sum
private noncomputable def rem52Q2 : Measure Ω₃ :=
  mkBoolMeasure rem52WeightQ2 rem52Q2_nn rem52Q2_sum
private noncomputable def rem52Qhat : Measure Ω₃ :=
  mkBoolMeasure rem52WeightQhat rem52Qhat_nn rem52Qhat_sum
private instance instIsProbRem52P : IsProbabilityMeasure rem52P :=
  isProb_mkBoolMeasure rem52WeightP rem52P_nn rem52P_sum
private instance instIsProbRem52Q2 : IsProbabilityMeasure rem52Q2 :=
  isProb_mkBoolMeasure rem52WeightQ2 rem52Q2_nn rem52Q2_sum
private instance instIsProbRem52Qhat : IsProbabilityMeasure rem52Qhat :=
  isProb_mkBoolMeasure rem52WeightQhat rem52Qhat_nn rem52Qhat_sum
private lemma rem52P_pos : ∀ i : Fin 2, 0 < ∑ x, (boolClassEvents i).indicator rem52WeightP x :=
  fun i ↦ by rw [sum_ind_class]; fin_cases i <;> norm_num [rem52WeightP]
private lemma rem52Q2_pos : ∀ i : Fin 2, 0 < ∑ x, (boolClassEvents i).indicator rem52WeightQ2 x :=
  fun i ↦ by rw [sum_ind_class]; fin_cases i <;> norm_num [rem52WeightQ2, rem52WeightP]
private lemma rem52Qhat_pos :
    ∀ i : Fin 2, 0 < ∑ x, (boolClassEvents i).indicator rem52WeightQhat x := fun i ↦ by
  rw [sum_ind_class]; fin_cases i <;> norm_num [rem52WeightQhat, rem52WeightQ2, rem52WeightP]
private lemma mkBoolMeasure_real_apply {w : Ω₃ → ℝ} (hnn : ∀ ω, 0 ≤ w ω) (hsum : ∑ ω, w ω = 1)
    (s : Set Ω₃) : (mkBoolMeasure w hnn hsum).real s = ∑ ω, s.indicator w ω := by
  rw [measureReal_def, mkBoolMeasure_apply, ENNReal.toReal_ofReal (sum_ind_nonneg hnn _)]
private lemma boolSigmaX2_le_boolSigmaX12 :
    MeasurableSpace.comap (fun ω : Ω₃ ↦ ω.2.2) inferInstance ≤ boolSigmaX12 := by
  rw [boolSigmaX12_def]
  change MeasurableSpace.comap (Prod.snd ∘ fun ω : Ω₃ ↦ ω.2) inferInstance ≤ _
  rw [← MeasurableSpace.comap_comp]; exact MeasurableSpace.comap_mono measurable_snd.comap_le

private lemma rem52Q2_isSparseJointShift_F2 :
    IsSparseJointShift rem52P rem52Q2
      (MeasurableSpace.comap (fun ω : Ω₃ ↦ ω.2.2) (inferInstance : MeasurableSpace Bool))
      boolSigmaX12 boolClassEvents := by
  classical
  have hSetting : IsAbsContSetting inferInstance rem52P rem52Q2 boolSigmaX12 boolClassEvents :=
    mkBoolAbsContSetting rem52P_nn rem52P_sum rem52Q2_nn rem52Q2_sum rem52P_pos rem52Q2_pos
      (by rw [forall_bool3]; norm_num [rem52WeightP])
  let d : Fin 2 → Bool → ℝ := fun i b₂ ↦
    if i = 0 then (if b₂ then 9 / 7 else 1 / 7) else (if b₂ then 3 else 1 / 3)
  have hd_nn : ∀ i b₂, 0 ≤ d i b₂ := fun i b₂ ↦ by fin_cases i <;> cases b₂ <;> norm_num [d]
  refine (isSparseJointShift_iff_exists_cond_density boolSigmaX2_le_boolSigmaX12 hSetting).2
    fun i ↦ ?_
  have := hSetting.isProbabilityMeasure_cond_source i
  have := hSetting.isProbabilityMeasure_cond_target i
  let f : Ω₃ → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (d i ω.2.2)
  have hfm : Measurable[MeasurableSpace.comap (fun ω : Ω₃ ↦ ω.2.2) inferInstance] f :=
    (measurable_of_countable fun b ↦ ENNReal.ofReal (d i b)).comp
      (@measurable_iff_comap_le Ω₃ Bool (MeasurableSpace.comap (fun ω : Ω₃ ↦ ω.2.2) inferInstance)
        inferInstance (fun ω : Ω₃ ↦ ω.2.2) |>.2 le_rfl)
  refine ⟨f, hfm, @Measure.ext _ boolSigmaX12 _ _ fun s hs ↦ ?_⟩
  rw [trim_measurableSet_eq hSetting.sub_sigma hs, @withDensity_apply _ boolSigmaX12 _ f s hs,
    setLIntegral_trim hSetting.sub_sigma (hfm.mono boolSigmaX2_le_boolSigmaX12 le_rfl) hs]
  rw [boolSigmaX12_def] at hs; obtain ⟨S, _, rfl⟩ := hs
  rw [measure_preimage_snd, preimage_biUnion (fun ω : Ω₃ ↦ ω.2) S,
    lintegral_biUnion_finset (preimage_disjoint _ _) (fun _ _ ↦ measurableSet_bool3 _)]
  refine Finset.sum_congr rfl fun ⟨b₁, b₂⟩ _ ↦ ?_
  rw [setLIntegral_congr_fun (measurableSet_bool3 _) (fun _ hω ↦
      congrArg (fun b ↦ ENNReal.ofReal (d i b)) (congrArg Prod.snd hω)), setLIntegral_const,
    ← ENNReal.ofReal_toReal (measure_ne_top (rem52Q2[|boolClassEvents i]) _),
    ← ENNReal.ofReal_toReal (measure_ne_top (rem52P[|boolClassEvents i]) _)]
  change ENNReal.ofReal ((rem52Q2[|boolClassEvents i]).real {ω | ω.2 = (b₁, b₂)}) =
    ENNReal.ofReal (d i b₂) *
      ENNReal.ofReal ((rem52P[|boolClassEvents i]).real {ω | ω.2 = (b₁, b₂)})
  rw [rem52Q2, rem52P, mkBoolMeasure_cond_real_apply rem52Q2_nn rem52Q2_sum _ _ (rem52Q2_pos i),
    mkBoolMeasure_cond_real_apply rem52P_nn rem52P_sum _ _ (rem52P_pos i), sum_ind_class_pair,
    sum_ind_class_pair, sum_ind_class, sum_ind_class, ← ENNReal.ofReal_mul (hd_nn i b₂)]
  congr 1; fin_cases i <;> cases b₁ <;> cases b₂ <;>
    norm_num [rem52WeightP, rem52WeightQ2, d]

private lemma rem52_F1_lower_bound {Qhat Q₁ : Measure Ω₃}
    [IsProbabilityMeasure Qhat] [IsProbabilityMeasure Q₁]
    (hac₁ : IsAbsContSetting inferInstance rem52P Q₁ boolSigmaX12 boolClassEvents)
    (hSJS₁ : IsSparseJointShift rem52P Q₁ boolSigmaX1 boolSigmaX12 boolClassEvents)
    (hQhat_E : Qhat.real {ω : Ω₃ | ω.2 = (true, false)} = 1 / 20)
    (hQhat_Sc : Qhat.real ({ω : Ω₃ | ω.2.1 = true}ᶜ) ≤ 1 / 2) :
    ENNReal.ofReal (1 / 800) ≤
      InformationTheory.klDiv (Qhat.trim boolSigmaX12_le) (Q₁.trim boolSigmaX12_le) := by
  let E : Set Ω₃ := {ω | ω.2 = (true, false)}
  let S : Set Ω₃ := {ω | ω.2.1 = true}
  have hEm : MeasurableSet[boolSigmaX12] E :=
    boolSigmaX12_def ▸ ⟨{(true, false)}, measurableSet_singleton _, rfl⟩
  have hSm : MeasurableSet[boolSigmaX1] S :=
    boolSigmaX1_def ▸ ⟨{true}, measurableSet_singleton _, rfl⟩
  have hSc_m : MeasurableSet[boolSigmaX12] Sᶜ := (boolSigmaX1_le_boolSigmaX12 _ hSm).compl
  have hESc_disj : Disjoint E Sᶜ :=
    Set.disjoint_left.2 fun ω hE hSc ↦ hSc (by simp [S, congrArg Prod.fst hE])
  have hSE : S ∩ E = E :=
    Set.inter_eq_right.2 fun ω hE ↦ by simp [S, congrArg Prod.fst hE]
  have hP_S : ∀ i : Fin 2, (rem52P[|boolClassEvents i]).real S = 1 / 2 := fun i ↦ by
    rw [rem52P, mkBoolMeasure_cond_real_apply rem52P_nn rem52P_sum _ _ (rem52P_pos i),
      sum_ind_class_x1, sum_ind_class]
    fin_cases i <;> norm_num [rem52WeightP]
  have hQ₁_split : ∀ t : Set Ω₃, Q₁.real t =
      Q₁.real (boolClassEvents 0 ∩ t) + Q₁.real (boolClassEvents 1 ∩ t) := fun t ↦ by
    have ht_eq : t = (boolClassEvents 0 ∩ t) ∪ (boolClassEvents 1 ∩ t) := by
      ext ⟨y, _, _⟩; cases y <;> simp [boolClassEvents_zero, boolClassEvents_one]
    have hdisj : Disjoint (boolClassEvents 0 ∩ t) (boolClassEvents 1 ∩ t) :=
      Set.disjoint_left.2 fun ω h0 h1 ↦ by
        simp only [Set.mem_inter_iff, boolClassEvents_zero, boolClassEvents_one,
          Set.mem_ofPred_eq] at h0 h1
        exact Bool.false_ne_true (h1.1.symm.trans h0.1)
    rw [← measureReal_union hdisj (measurableSet_bool3 _), ← ht_eq]
  have hcoeff : ∀ i : Fin 2,
      Q₁.real (boolClassEvents i ∩ E) =
        (if i = 0 then (1 / 4 : ℝ) else 3 / 4) * Q₁.real (boolClassEvents i ∩ S) := fun i ↦ by
    obtain ⟨Z, hZm, _, _, hZeq⟩ :=
      ((isSparseJointShift_def rem52P Q₁ boolSigmaX1 boolSigmaX12 boolClassEvents).1 hSJS₁).2 i E
        hEm
    have hZ_const : ∀ ω ∈ S, Z ω = Z (false, true, false) := fun ω hω ↦
      eq_of_measurable_comap (boolSigmaX1_def ▸ hZm) hω
    obtain ⟨hPZ, hQZ⟩ := hZeq S hSm
    rw [hSE, setIntegral_congr_fun (measurableSet_bool3 S) hZ_const, setIntegral_const,
      smul_eq_mul] at hPZ hQZ
    have hPE : (rem52P[|boolClassEvents i]).real E =
        (if i = 0 then (1 / 8 : ℝ) else 3 / 8) := by
      rw [rem52P, mkBoolMeasure_cond_real_apply rem52P_nn rem52P_sum _ _ (rem52P_pos i),
        sum_ind_class_pair, sum_ind_class]
      fin_cases i <;> norm_num [rem52WeightP]
    have hZval : Z (false, true, false) = if i = 0 then (1 / 4 : ℝ) else 3 / 4 := by
      rw [hPE, hP_S i] at hPZ
      fin_cases i
      · simp only [Fin.isValue, Fin.zero_eta, ↓reduceIte] at hPZ ⊢; linarith
      · simp only [Fin.isValue, Fin.mk_one, one_ne_zero, ↓reduceIte] at hPZ ⊢; linarith
    have hQi_pos : 0 < Q₁.real (boolClassEvents i) := ENNReal.toReal_pos
      (hac₁.pos_target i).ne' (measure_ne_top Q₁ _)
    have hQE_eq : (Q₁[|boolClassEvents i]).real E =
        Q₁.real (boolClassEvents i ∩ E) / Q₁.real (boolClassEvents i) := by
      rw [measureReal_def, cond_apply (measurableSet_bool3 _), ENNReal.toReal_mul,
        ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def, inv_mul_eq_div]
    have hQS_eq : (Q₁[|boolClassEvents i]).real S =
        Q₁.real (boolClassEvents i ∩ S) / Q₁.real (boolClassEvents i) := by
      rw [measureReal_def, cond_apply (measurableSet_bool3 _), ENNReal.toReal_mul,
        ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def, inv_mul_eq_div]
    rw [hZval, hQE_eq, hQS_eq] at hQZ
    field_simp [hQi_pos.ne'] at hQZ
    linarith
  have hQ₁_E_ge : (1 / 4 : ℝ) * Q₁.real S ≤ Q₁.real E := by
    rw [hQ₁_split E, hQ₁_split S, hcoeff 0, hcoeff 1]
    simp only [Fin.isValue, ↓reduceIte, one_ne_zero]
    linarith [measureReal_nonneg (μ := Q₁) (s := boolClassEvents 0 ∩ S),
      measureReal_nonneg (μ := Q₁) (s := boolClassEvents 1 ∩ S)]
  have hQ₁_Sc : Q₁.real Sᶜ = 1 - Q₁.real S := by
    rw [measureReal_compl (measurableSet_bool3 S), probReal_univ]
  let E2 : Fin 2 → Set Ω₃ := ![E, Sᶜ]
  have hE2_m : ∀ j, MeasurableSet[boolSigmaX12] (E2 j) := fun j ↦ by
    fin_cases j <;> assumption
  have hE2_disj : Pairwise (Disjoint on E2) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hij | exact hESc_disj | exact hESc_disj.symm
  have hc_le : (1 / 20 : ℝ) ≤ ∑ j, |Qhat.real (E2 j) - Q₁.real (E2 j)| := by
    have hQhat_E' : Qhat.real E = 1 / 20 := hQhat_E
    have hQhat_Sc' : Qhat.real Sᶜ ≤ 1 / 2 := hQhat_Sc
    simp only [Fin.sum_univ_two, E2, Matrix.cons_val_zero, Matrix.cons_val_one,
      hQhat_E', hQ₁_Sc]
    rcases le_or_gt (2 / 5 : ℝ) (Q₁.real S) with hge | hlt
    · have h_abs : (1 / 20 : ℝ) ≤ |1 / 20 - Q₁.real E| := by
        rw [abs_sub_comm]; exact le_trans (by linarith) (le_abs_self _)
      linarith [abs_nonneg (Qhat.real Sᶜ - (1 - Q₁.real S))]
    · have h_abs : (1 / 20 : ℝ) ≤ |Qhat.real Sᶜ - (1 - Q₁.real S)| := by
        rw [abs_sub_comm]; exact le_trans (by linarith) (le_abs_self _)
      linarith [abs_nonneg (1 / 20 - Q₁.real E)]
  have hkl := le_klDiv_trim_of_sum_abs_measureReal_sub boolSigmaX12_le hE2_m hE2_disj
    (by norm_num) hc_le
  simpa only [show ((1 / 20 : ℝ) ^ 2 / 2) = 1 / 800 by norm_num] using hkl

private lemma rem52_F2_lower_bound {Q₂' : Measure Ω₃} [IsProbabilityMeasure Q₂']
    (hac₂ : IsAbsContSetting inferInstance rem52P Q₂' boolSigmaX12 boolClassEvents)
    (hSJS₂ : IsSparseJointShift rem52P Q₂'
      (MeasurableSpace.comap (fun ω : Ω₃ ↦ ω.2.2) (inferInstance : MeasurableSpace Bool))
      boolSigmaX12 boolClassEvents) :
    ENNReal.ofReal (81 / 2000000) ≤
      InformationTheory.klDiv (rem52Qhat.trim boolSigmaX12_le) (Q₂'.trim boolSigmaX12_le) := by
  let Et : Set Ω₃ := {ω | ω.2 = (true, true)}
  let Ef : Set Ω₃ := {ω | ω.2 = (false, true)}
  let S₂ : Set Ω₃ := {ω | ω.2.2 = true}
  have hEt_m : MeasurableSet[boolSigmaX12] Et :=
    boolSigmaX12_def ▸ ⟨{(true, true)}, measurableSet_singleton _, rfl⟩
  have hEf_m : MeasurableSet[boolSigmaX12] Ef :=
    boolSigmaX12_def ▸ ⟨{(false, true)}, measurableSet_singleton _, rfl⟩
  have hS₂_m :
      MeasurableSet[MeasurableSpace.comap (fun ω : Ω₃ ↦ ω.2.2) inferInstance] S₂ :=
    ⟨{true}, measurableSet_singleton _, rfl⟩
  have hS₂_Et : S₂ ∩ Et = Et :=
    Set.inter_eq_right.2 fun ω hω ↦ by simp [S₂, congrArg Prod.snd hω]
  have hS₂_Ef : S₂ ∩ Ef = Ef :=
    Set.inter_eq_right.2 fun ω hω ↦ by simp [S₂, congrArg Prod.snd hω]
  have hQ₂_split : ∀ t : Set Ω₃, Q₂'.real t =
      Q₂'.real (boolClassEvents 0 ∩ t) + Q₂'.real (boolClassEvents 1 ∩ t) := fun t ↦ by
    have ht_eq : t = (boolClassEvents 0 ∩ t) ∪ (boolClassEvents 1 ∩ t) := by
      ext ⟨y, _, _⟩; cases y <;> simp [boolClassEvents_zero, boolClassEvents_one]
    have hdisj : Disjoint (boolClassEvents 0 ∩ t) (boolClassEvents 1 ∩ t) :=
      Set.disjoint_left.2 fun ω h0 h1 ↦ by
        simp only [Set.mem_inter_iff, boolClassEvents_zero, boolClassEvents_one,
          Set.mem_ofPred_eq] at h0 h1
        exact Bool.false_ne_true (h1.1.symm.trans h0.1)
    rw [← measureReal_union hdisj (measurableSet_bool3 _), ← ht_eq]
  have hcell_eq : ∀ (i : Fin 2) (E' : Set Ω₃), MeasurableSet[boolSigmaX12] E' → S₂ ∩ E' = E' →
      (rem52P[|boolClassEvents i]).real E' = (1 / 2 : ℝ) * (rem52P[|boolClassEvents i]).real S₂ →
      Q₂'.real (boolClassEvents i ∩ E') = (1 / 2 : ℝ) * Q₂'.real (boolClassEvents i ∩ S₂) :=
    fun i E' hE'm hSE' hP_half ↦ by
      obtain ⟨Z, hZm, _, _, hZeq⟩ :=
        ((isSparseJointShift_def rem52P Q₂'
          (MeasurableSpace.comap (fun ω : Ω₃ ↦ ω.2.2) inferInstance)
          boolSigmaX12 boolClassEvents).1 hSJS₂).2 i E' hE'm
      have hZ_const : ∀ ω ∈ S₂, Z ω = Z (false, false, true) := fun ω hω ↦
        eq_of_measurable_comap hZm hω
      obtain ⟨hPZ, hQZ⟩ := hZeq S₂ hS₂_m
      rw [hSE', setIntegral_congr_fun (measurableSet_bool3 S₂) hZ_const, setIntegral_const,
        smul_eq_mul] at hPZ hQZ
      have hP_pos : 0 < (rem52P[|boolClassEvents i]).real S₂ := by
        rw [rem52P, mkBoolMeasure_cond_real_apply rem52P_nn rem52P_sum _ _ (rem52P_pos i),
          sum_ind_class_x2, sum_ind_class]
        fin_cases i <;> norm_num [rem52WeightP]
      have hZval : Z (false, false, true) = 1 / 2 := by
        rw [hP_half] at hPZ
        exact mul_left_cancel₀ hP_pos.ne' (by linarith)
      have hQi_pos : 0 < Q₂'.real (boolClassEvents i) := ENNReal.toReal_pos
        (hac₂.pos_target i).ne' (measure_ne_top Q₂' _)
      have hQE_eq : (Q₂'[|boolClassEvents i]).real E' =
          Q₂'.real (boolClassEvents i ∩ E') / Q₂'.real (boolClassEvents i) := by
        rw [measureReal_def, cond_apply (measurableSet_bool3 _), ENNReal.toReal_mul,
          ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def, inv_mul_eq_div]
      have hQS_eq : (Q₂'[|boolClassEvents i]).real S₂ =
          Q₂'.real (boolClassEvents i ∩ S₂) / Q₂'.real (boolClassEvents i) := by
        rw [measureReal_def, cond_apply (measurableSet_bool3 _), ENNReal.toReal_mul,
          ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def, inv_mul_eq_div]
      rw [hZval, hQE_eq, hQS_eq] at hQZ
      field_simp [hQi_pos.ne'] at hQZ
      linarith
  have hEt_eq_Ef : Q₂'.real Et = Q₂'.real Ef := by
    rw [hQ₂_split Et, hQ₂_split Ef]
    congr 1 <;>
      refine (hcell_eq _ Et hEt_m hS₂_Et ?_).trans (hcell_eq _ Ef hEf_m hS₂_Ef ?_).symm <;>
      · rw [rem52P, mkBoolMeasure_cond_real_apply rem52P_nn rem52P_sum _ _ (rem52P_pos _),
          mkBoolMeasure_cond_real_apply rem52P_nn rem52P_sum _ _ (rem52P_pos _),
          sum_ind_class_pair, sum_ind_class_x2, sum_ind_class]
        first | norm_num [rem52WeightP]
  have hQhat_Et : rem52Qhat.real Et = 909 / 2000 := by
    rw [rem52Qhat, mkBoolMeasure_real_apply rem52Qhat_nn rem52Qhat_sum, sum_ind_pair]
    norm_num [rem52WeightQhat, rem52WeightQ2, rem52WeightP]
  have hQhat_Ef : rem52Qhat.real Ef = 891 / 2000 := by
    rw [rem52Qhat, mkBoolMeasure_real_apply rem52Qhat_nn rem52Qhat_sum, sum_ind_pair]
    norm_num [rem52WeightQhat, rem52WeightQ2, rem52WeightP]
  let E2 : Fin 2 → Set Ω₃ := ![Et, Ef]
  have hE2_m : ∀ j, MeasurableSet[boolSigmaX12] (E2 j) := fun j ↦ by
    fin_cases j <;> assumption
  have hE2_disj : Pairwise (Disjoint on E2) := fun i j hij ↦ by
    have hEtEf : Disjoint Et Ef := Set.disjoint_left.2 fun ω h1 h2 ↦ by
      have h12 : (true, true) = (false, true) := h1.symm.trans h2
      cases h12
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hEtEf
    · exact hEtEf.symm
    · exact absurd rfl hij
  have hc_le : (9 / 1000 : ℝ) ≤ ∑ j, |rem52Qhat.real (E2 j) - Q₂'.real (E2 j)| := by
    have hQhat_Et' : rem52Qhat.real Et = 909 / 2000 := hQhat_Et
    have hQhat_Ef' : rem52Qhat.real Ef = 891 / 2000 := hQhat_Ef
    simp only [Fin.sum_univ_two, E2, Matrix.cons_val_zero, Matrix.cons_val_one,
      hQhat_Et', hQhat_Ef', hEt_eq_Ef]
    linarith [le_abs_self (909 / 2000 - Q₂'.real Ef), neg_le_abs (891 / 2000 - Q₂'.real Ef)]
  have hkl := le_klDiv_trim_of_sum_abs_measureReal_sub boolSigmaX12_le hE2_m hE2_disj
    (by norm_num) hc_le
  simpa only [show ((9 / 1000 : ℝ) ^ 2 / 2) = 81 / 2000000 by norm_num] using hkl

private lemma rem52_Qhat_Q2_klDiv_le :
    InformationTheory.klDiv (rem52Qhat.trim boolSigmaX12_le) (rem52Q2.trim boolSigmaX12_le) ≤
      ENNReal.ofReal (9 / 100000) := by
  let g : Ω₃ → ℝ := fun ω ↦ if ω.2.2 then (if ω.2.1 then 101 / 100 else 99 / 100) else 1
  have hg_m : Measurable[boolSigmaX12] g := boolSigmaX12_def ▸
    (measurable_of_countable fun p : Bool × Bool ↦
      if p.2 then (if p.1 then (101 / 100 : ℝ) else 99 / 100) else 1).comp
      (measurable_iff_comap_le.2 le_rfl)
  have hg_pos : ∀ ω, 0 < g ω := by rw [forall_bool3]; norm_num [g]
  have hQhat_wd : rem52Qhat = rem52Q2.withDensity (fun ω ↦ ENNReal.ofReal (g ω)) := by
    refine (eq_mkBoolMeasure_of_singleton rem52Qhat_nn rem52Qhat_sum fun ω ↦ ?_).symm
    rw [withDensity_apply _ (measurableSet_singleton ω), lintegral_singleton,
      rem52Q2, mkBoolMeasure_singleton, ← ENNReal.ofReal_mul (hg_pos ω).le, mul_comm (g ω)]
    rfl
  have htrim_wd : rem52Qhat.trim boolSigmaX12_le =
      (rem52Q2.trim boolSigmaX12_le).withDensity (fun ω ↦ ENNReal.ofReal (g ω)) := by
    rw [hQhat_wd]; exact trim_withDensity_of_measurable_boolSigmaX12 rem52Q2 boolSigmaX12_le
      hg_m.ennreal_ofReal
  have hQ2_wd : rem52Q2.trim boolSigmaX12_le =
      (rem52Q2.trim boolSigmaX12_le).withDensity (fun _ ↦ 1) :=
    (@withDensity_one Ω₃ boolSigmaX12 (rem52Q2.trim boolSigmaX12_le)).symm
  have h_sf : @SigmaFinite Ω₃ boolSigmaX12 (rem52Q2.trim boolSigmaX12_le) :=
    @IsFiniteMeasure.toSigmaFinite Ω₃ boolSigmaX12 _ (isFiniteMeasure_trim boolSigmaX12_le)
  have h_p1 : @IsProbabilityMeasure Ω₃ boolSigmaX12 (rem52Qhat.trim boolSigmaX12_le) :=
    isProbabilityMeasure_trim boolSigmaX12_le rem52Qhat
  have h_p2 : @IsProbabilityMeasure Ω₃ boolSigmaX12 (rem52Q2.trim boolSigmaX12_le) :=
    isProbabilityMeasure_trim boolSigmaX12_le rem52Q2
  have hac : rem52Qhat.trim boolSigmaX12_le ≪ rem52Q2.trim boolSigmaX12_le := by
    rw [htrim_wd]; exact withDensity_absolutelyContinuous _ _
  have hint_orig : Integrable (fun ω ↦
      Real.log ((ENNReal.ofReal (g ω)).toReal / ((1 : ℝ≥0∞)).toReal)) rem52Qhat :=
    Integrable.of_finite
  have hint : Integrable (fun ω ↦
      Real.log ((ENNReal.ofReal (g ω)).toReal / ((1 : ℝ≥0∞)).toReal))
      (rem52Qhat.trim boolSigmaX12_le) :=
    hint_orig.trim boolSigmaX12_le
      (hg_m.ennreal_ofReal.ennreal_toReal.div_const _).log.stronglyMeasurable
  have hkl_eq := (@klDiv_of_withDensity_eq Ω₃ boolSigmaX12 (rem52Q2.trim boolSigmaX12_le)
    (rem52Qhat.trim boolSigmaX12_le) (rem52Q2.trim boolSigmaX12_le) h_sf h_p1 h_p2
    (fun ω ↦ ENNReal.ofReal (g ω)) (fun _ ↦ 1)
    hg_m.ennreal_ofReal measurable_const htrim_wd hQ2_wd hac hint).2.2.1
  rw [hkl_eq]
  refine ENNReal.ofReal_le_ofReal ?_
  have hint_eq : (∫ ω, Real.log ((ENNReal.ofReal (g ω)).toReal / ((1 : ℝ≥0∞)).toReal)
      ∂rem52Qhat.trim boolSigmaX12_le) = ∫ ω, Real.log (g ω) ∂rem52Qhat := by
    rw [integral_trim boolSigmaX12_le hg_m.log.stronglyMeasurable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp [ENNReal.toReal_ofReal (hg_pos ω).le]
  rw [hint_eq, integral_fintype Integrable.of_finite]
  have hsing : ∀ ω : Ω₃, rem52Qhat.real {ω} = rem52WeightQhat ω := fun ω ↦ by
    rw [measureReal_def, rem52Qhat, mkBoolMeasure_singleton,
      ENNReal.toReal_ofReal (rem52Qhat_nn ω)]
  simp_rw [smul_eq_mul, hsing, sum_bool3]
  have hlog1 : Real.log (101 / 100 : ℝ) ≤ 101 / 100 - 1 :=
    Real.log_le_sub_one_of_pos (by norm_num)
  have hlog2 : Real.log (99 / 100 : ℝ) ≤ 99 / 100 - 1 :=
    Real.log_le_sub_one_of_pos (by norm_num)
  norm_num [rem52WeightQhat, rem52WeightQ2, rem52WeightP, g, Real.log_one] at *
  linarith

private abbrev rem52SigmaX2 : MeasurableSpace Ω₃ :=
  MeasurableSpace.comap (fun ω : Ω₃ ↦ ω.2.2) (inferInstance : MeasurableSpace Bool)

/-- Concrete `Bool × Bool × Bool` witness for Remark 5.2 (`SparseJointShift.tex`, lines
1269–1277): with `F₁ = σ(X₁)`, `F₂ = σ(X₂)`, and `H = σ(X₁, X₂)`, the target `Qhat` has
`hhat ∉ S(F₁)` and `hhat ∉ S(F₂)` (`¬ IsSparseJointShift` and strictly positive `H`-KL in both
families), with `F₂` strictly outperforming `F₁` on `\eqref{eq:optim}` (`H`), yet choosing
`H'₁ = F₁` and `H'₂ = H` gives `0` KL in `S(F₁, H'₁)` strictly below every KL in `S(F₂, H'₂)`.
Moreover, for the unperturbed `(F₂, H)`-SJS distribution `Q₂`, `S(F₂)` attains `0` KL on `H` while
every `hQ₁ ∈ S(F₁)` has strictly positive `H`-KL, yet `S(F₁, F₁)` collapses to `0` KL. -/
theorem exists_remark_seesd_minimum_reversal :
    ∃ P Q₂ Qhat : Measure (Bool × Bool × Bool),
      ∃ (_ : IsProbabilityMeasure P) (_ : IsProbabilityMeasure Q₂) (_ : IsProbabilityMeasure Qhat),
        ∃ (hH : boolSigmaX12 ≤ (inferInstance : MeasurableSpace (Bool × Bool × Bool)))
          (hF₁ : boolSigmaX1 ≤ (inferInstance : MeasurableSpace (Bool × Bool × Bool))),
          IsAbsContSetting inferInstance P Q₂ boolSigmaX12 boolClassEvents ∧
          IsAbsContSetting inferInstance P Qhat boolSigmaX12 boolClassEvents ∧
          IsSparseJointShift P Q₂
            (MeasurableSpace.comap (fun ω : Bool × Bool × Bool ↦ ω.2.2) inferInstance)
            boolSigmaX12 boolClassEvents ∧
          ¬ IsSparseJointShift P Qhat boolSigmaX1 boolSigmaX12 boolClassEvents ∧
          ¬ IsSparseJointShift P Qhat
            (MeasurableSpace.comap (fun ω : Bool × Bool × Bool ↦ ω.2.2) inferInstance)
            boolSigmaX12 boolClassEvents ∧
          (∃ hQ₂ ∈ sjsDensityFamily P
              (MeasurableSpace.comap (fun ω : Bool × Bool × Bool ↦ ω.2.2) inferInstance)
              boolSigmaX12 hH boolClassEvents,
            InformationTheory.klDiv (Qhat.trim hH) ((P.trim hH).withDensity hQ₂) ≤
              ENNReal.ofReal (9 / 100000) ∧
            (∀ hQ₁ ∈ sjsDensityFamily P boolSigmaX1 boolSigmaX12 hH boolClassEvents,
              ENNReal.ofReal (1 / 800) ≤
                InformationTheory.klDiv (Qhat.trim hH) ((P.trim hH).withDensity hQ₁) ∧
              InformationTheory.klDiv (Qhat.trim hH) ((P.trim hH).withDensity hQ₂) <
                InformationTheory.klDiv (Qhat.trim hH) ((P.trim hH).withDensity hQ₁))) ∧
          (∀ hQ₂ ∈ sjsDensityFamily P
              (MeasurableSpace.comap (fun ω : Bool × Bool × Bool ↦ ω.2.2) inferInstance)
              boolSigmaX12 hH boolClassEvents,
            0 < InformationTheory.klDiv (Qhat.trim hH) ((P.trim hH).withDensity hQ₂)) ∧
          (∃ hhat'₁ ∈ sjsSubalgebraDensityFamily P boolSigmaX1 boolSigmaX1 boolSigmaX12
              hF₁ boolClassEvents,
            InformationTheory.klDiv (Qhat.trim hF₁) ((P.trim hF₁).withDensity hhat'₁) = 0 ∧
            ∀ hQ₂ ∈ sjsSubalgebraDensityFamily P
                (MeasurableSpace.comap (fun ω : Bool × Bool × Bool ↦ ω.2.2) inferInstance)
                boolSigmaX12 boolSigmaX12 hH boolClassEvents,
              ENNReal.ofReal (81 / 2000000) ≤
                InformationTheory.klDiv (Qhat.trim hH) ((P.trim hH).withDensity hQ₂) ∧
              InformationTheory.klDiv (Qhat.trim hF₁) ((P.trim hF₁).withDensity hhat'₁) <
                InformationTheory.klDiv (Qhat.trim hH) ((P.trim hH).withDensity hQ₂)) ∧
          (∃ hQ₂ ∈ sjsDensityFamily P
              (MeasurableSpace.comap (fun ω : Bool × Bool × Bool ↦ ω.2.2) inferInstance)
              boolSigmaX12 hH boolClassEvents,
            InformationTheory.klDiv (Q₂.trim hH) ((P.trim hH).withDensity hQ₂) = 0) ∧
          (∀ hQ₁ ∈ sjsDensityFamily P boolSigmaX1 boolSigmaX12 hH boolClassEvents,
            ENNReal.ofReal (1 / 800) ≤
              InformationTheory.klDiv (Q₂.trim hH) ((P.trim hH).withDensity hQ₁)) ∧
          (∃ hhat'₁ ∈ sjsSubalgebraDensityFamily P boolSigmaX1 boolSigmaX1 boolSigmaX12
              hF₁ boolClassEvents,
            InformationTheory.klDiv (Q₂.trim hF₁) ((P.trim hF₁).withDensity hhat'₁) = 0) := by
  have hSetQ2 : IsAbsContSetting inferInstance rem52P rem52Q2 boolSigmaX12 boolClassEvents :=
    mkBoolAbsContSetting rem52P_nn rem52P_sum rem52Q2_nn rem52Q2_sum rem52P_pos rem52Q2_pos
      (by rw [forall_bool3]; norm_num [rem52WeightP])
  have hSetQhat : IsAbsContSetting inferInstance rem52P rem52Qhat boolSigmaX12 boolClassEvents :=
    mkBoolAbsContSetting rem52P_nn rem52P_sum rem52Qhat_nn rem52Qhat_sum rem52P_pos rem52Qhat_pos
      (by rw [forall_bool3]; norm_num [rem52WeightP])
  have hQ2_SJS := rem52Q2_isSparseJointShift_F2
  have hQhat_E : rem52Qhat.real {ω : Ω₃ | ω.2 = (true, false)} = 1 / 20 := by
    rw [rem52Qhat, mkBoolMeasure_real_apply rem52Qhat_nn rem52Qhat_sum, sum_ind_pair]
    norm_num [rem52WeightQhat, rem52WeightQ2, rem52WeightP]
  have hQhat_Sc_le : rem52Qhat.real ({ω : Ω₃ | ω.2.1 = true}ᶜ) ≤ 1 / 2 := by
    rw [show ({ω : Ω₃ | ω.2.1 = true}ᶜ) = {ω : Ω₃ | ω.2.1 = false} by
        ext ⟨_, x, _⟩; cases x <;> simp,
      rem52Qhat, mkBoolMeasure_real_apply rem52Qhat_nn rem52Qhat_sum, sum_ind_x1]
    norm_num [rem52WeightQhat, rem52WeightQ2, rem52WeightP]
  have hQ2_E : rem52Q2.real {ω : Ω₃ | ω.2 = (true, false)} = 1 / 20 := by
    rw [rem52Q2, mkBoolMeasure_real_apply rem52Q2_nn rem52Q2_sum, sum_ind_pair]
    norm_num [rem52WeightQ2, rem52WeightP]
  have hQ2_Sc_le : rem52Q2.real ({ω : Ω₃ | ω.2.1 = true}ᶜ) ≤ 1 / 2 := by
    rw [show ({ω : Ω₃ | ω.2.1 = true}ᶜ) = {ω : Ω₃ | ω.2.1 = false} by
        ext ⟨_, x, _⟩; cases x <;> simp,
      rem52Q2, mkBoolMeasure_real_apply rem52Q2_nn rem52Q2_sum, sum_ind_x1]
    norm_num [rem52WeightQ2, rem52WeightP]
  have hLB_Qhat_F1 : ∀ hQ₁ ∈ sjsDensityFamily rem52P boolSigmaX1 boolSigmaX12
      boolSigmaX12_le boolClassEvents, ENNReal.ofReal (1 / 800) ≤
      InformationTheory.klDiv (rem52Qhat.trim boolSigmaX12_le)
        ((rem52P.trim boolSigmaX12_le).withDensity hQ₁) := by
    intro hQ₁ hhQ₁
    rcases mem_sjsDensityFamily_iff.1 hhQ₁ with ⟨Q₁, _, hac₁, hSJS₁, rfl⟩
    have : @SigmaFinite Ω₃ boolSigmaX12 (rem52P.trim boolSigmaX12_le) :=
      @IsFiniteMeasure.toSigmaFinite Ω₃ boolSigmaX12 _ (isFiniteMeasure_trim boolSigmaX12_le)
    rw [Measure.withDensity_rnDeriv_eq _ _ hac₁.ac_H]
    exact rem52_F1_lower_bound hac₁ hSJS₁ hQhat_E hQhat_Sc_le
  have hLB_Q2_F1 : ∀ hQ₁ ∈ sjsDensityFamily rem52P boolSigmaX1 boolSigmaX12
      boolSigmaX12_le boolClassEvents, ENNReal.ofReal (1 / 800) ≤
      InformationTheory.klDiv (rem52Q2.trim boolSigmaX12_le)
        ((rem52P.trim boolSigmaX12_le).withDensity hQ₁) := by
    intro hQ₁ hhQ₁
    rcases mem_sjsDensityFamily_iff.1 hhQ₁ with ⟨Q₁, _, hac₁, hSJS₁, rfl⟩
    have : @SigmaFinite Ω₃ boolSigmaX12 (rem52P.trim boolSigmaX12_le) :=
      @IsFiniteMeasure.toSigmaFinite Ω₃ boolSigmaX12 _ (isFiniteMeasure_trim boolSigmaX12_le)
    rw [Measure.withDensity_rnDeriv_eq _ _ hac₁.ac_H]
    exact rem52_F1_lower_bound hac₁ hSJS₁ hQ2_E hQ2_Sc_le
  have hLB_Qhat_F2 : ∀ hQ₂' ∈ sjsDensityFamily rem52P rem52SigmaX2 boolSigmaX12
      boolSigmaX12_le boolClassEvents, ENNReal.ofReal (81 / 2000000) ≤
      InformationTheory.klDiv (rem52Qhat.trim boolSigmaX12_le)
        ((rem52P.trim boolSigmaX12_le).withDensity hQ₂') := by
    intro hQ₂' hhQ₂'
    rcases mem_sjsDensityFamily_iff.1 hhQ₂' with ⟨Q₂', _, hac₂, hSJS₂, rfl⟩
    have : @SigmaFinite Ω₃ boolSigmaX12 (rem52P.trim boolSigmaX12_le) :=
      @IsFiniteMeasure.toSigmaFinite Ω₃ boolSigmaX12 _ (isFiniteMeasure_trim boolSigmaX12_le)
    rw [Measure.withDensity_rnDeriv_eq _ _ hac₂.ac_H]
    exact rem52_F2_lower_bound hac₂ hSJS₂
  have hQhat_not_SJS₁ : ¬ IsSparseJointShift rem52P rem52Qhat boolSigmaX1 boolSigmaX12
      boolClassEvents := fun hSJS ↦ by
    have hle := hLB_Qhat_F1 _
      (mem_sjsDensityFamily_iff.2 ⟨rem52Qhat, inferInstance, hSetQhat, hSJS, rfl⟩)
    have : @SigmaFinite Ω₃ boolSigmaX12 (rem52P.trim boolSigmaX12_le) :=
      @IsFiniteMeasure.toSigmaFinite Ω₃ boolSigmaX12 _ (isFiniteMeasure_trim boolSigmaX12_le)
    rw [Measure.withDensity_rnDeriv_eq _ _ hSetQhat.ac_H, InformationTheory.klDiv_self] at hle
    norm_num at hle
  have hQhat_not_SJS₂ : ¬ IsSparseJointShift rem52P rem52Qhat rem52SigmaX2 boolSigmaX12
      boolClassEvents := fun hSJS ↦ by
    have hle := hLB_Qhat_F2 _
      (mem_sjsDensityFamily_iff.2 ⟨rem52Qhat, inferInstance, hSetQhat, hSJS, rfl⟩)
    have : @SigmaFinite Ω₃ boolSigmaX12 (rem52P.trim boolSigmaX12_le) :=
      @IsFiniteMeasure.toSigmaFinite Ω₃ boolSigmaX12 _ (isFiniteMeasure_trim boolSigmaX12_le)
    rw [Measure.withDensity_rnDeriv_eq _ _ hSetQhat.ac_H, InformationTheory.klDiv_self] at hle
    norm_num at hle
  have hQhat_mem_Q2 : (rem52Q2.trim boolSigmaX12_le).rnDeriv (rem52P.trim boolSigmaX12_le) ∈
      sjsDensityFamily rem52P rem52SigmaX2 boolSigmaX12 boolSigmaX12_le boolClassEvents :=
    mem_sjsDensityFamily_iff.2 ⟨rem52Q2, inferInstance, hSetQ2, hQ2_SJS, rfl⟩
  have hQhat_Q2_wd : (rem52P.trim boolSigmaX12_le).withDensity
      ((rem52Q2.trim boolSigmaX12_le).rnDeriv (rem52P.trim boolSigmaX12_le)) =
      rem52Q2.trim boolSigmaX12_le := by
    have : @SigmaFinite Ω₃ boolSigmaX12 (rem52P.trim boolSigmaX12_le) :=
      @IsFiniteMeasure.toSigmaFinite Ω₃ boolSigmaX12 _ (isFiniteMeasure_trim boolSigmaX12_le)
    exact Measure.withDensity_rnDeriv_eq _ _ hSetQ2.ac_H
  have hgap_H : ENNReal.ofReal (9 / 100000 : ℝ) < ENNReal.ofReal (1 / 800 : ℝ) :=
    (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)
  have hQhat_collapse := klDiv_sjsSubalgebraDensityFamily_self_eq_zero
    boolSigmaX1_le_boolSigmaX12 hSetQhat
  have hQ2_collapse := klDiv_sjsSubalgebraDensityFamily_self_eq_zero
    boolSigmaX1_le_boolSigmaX12 hSetQ2
  refine ⟨rem52P, rem52Q2, rem52Qhat, inferInstance, inferInstance, inferInstance,
    boolSigmaX12_le, boolSigmaX1_le_boolSigmaX12.trans boolSigmaX12_le,
    hSetQ2, hSetQhat, hQ2_SJS, hQhat_not_SJS₁, hQhat_not_SJS₂, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨(rem52Q2.trim boolSigmaX12_le).rnDeriv (rem52P.trim boolSigmaX12_le),
      hQhat_mem_Q2, ?_, fun hQ₁ hhQ₁ ↦ ⟨hLB_Qhat_F1 hQ₁ hhQ₁, ?_⟩⟩
    · rw [hQhat_Q2_wd]; exact rem52_Qhat_Q2_klDiv_le
    · calc InformationTheory.klDiv (rem52Qhat.trim boolSigmaX12_le)
            ((rem52P.trim boolSigmaX12_le).withDensity
              ((rem52Q2.trim boolSigmaX12_le).rnDeriv (rem52P.trim boolSigmaX12_le)))
          ≤ ENNReal.ofReal (9 / 100000) := by rw [hQhat_Q2_wd]; exact rem52_Qhat_Q2_klDiv_le
        _ < ENNReal.ofReal (1 / 800) := hgap_H
        _ ≤ InformationTheory.klDiv (rem52Qhat.trim boolSigmaX12_le)
            ((rem52P.trim boolSigmaX12_le).withDensity hQ₁) := hLB_Qhat_F1 hQ₁ hhQ₁
  · intro hQ₂' hhQ₂'
    exact lt_of_lt_of_le (ENNReal.ofReal_pos.2 (by norm_num)) (hLB_Qhat_F2 hQ₂' hhQ₂')
  · refine ⟨_, hQhat_collapse.1, hQhat_collapse.2.2, fun hQ₂' hhQ₂' ↦ ?_⟩
    rw [sjsSubalgebraDensityFamily_self] at hhQ₂'
    have hlb := hLB_Qhat_F2 hQ₂' hhQ₂'
    refine ⟨hlb, ?_⟩
    rw [hQhat_collapse.2.2]
    exact lt_of_lt_of_le (ENNReal.ofReal_pos.2 (by norm_num)) hlb
  · exact ⟨_, hQhat_mem_Q2, by rw [hQhat_Q2_wd, InformationTheory.klDiv_self]⟩
  · exact hLB_Q2_F1
  · exact ⟨_, hQ2_collapse.1, hQ2_collapse.2.2⟩

end Remark52SEESD

end Papers.arxiv_2303_16971
