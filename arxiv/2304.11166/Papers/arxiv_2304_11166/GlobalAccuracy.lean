module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Molinari, "A global accuracy
   characterisation of trust", arXiv:2304.11166 (v1), https://arxiv.org/abs/2304.11166. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_11166.AlmostEverywhereTrust

import TauCeti.MeasureTheory.Measure.PiWithDensity
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Global Accuracy Characterisation of Trust (Proposition 2)

This module formalizes the global accuracy characterisation of Total Trust (Proposition 2 of
`globalAccTrust.tex`, `arXiv:2304.11166v1`), together with the
non-vacuity verification of Konek's global inaccuracy measure axioms on the canonical standard
product Gaussian measure, the integral decomposition of expected global inaccuracy difference, and
the symmetric density-concentrated global inaccuracy measure construction.

## Main declarations

* `Papers.arxiv_2304_11166.isGlobalInaccuracyMeasure_stdGaussianProduct`: verifies that
  `stdGaussianProductMeasure W` satisfies all four admissibility conditions of
  `IsGlobalInaccuracyMeasure`.
* `Papers.arxiv_2304_11166.expected_globalInaccuracy_diff_eq`: expresses the expected global
  inaccuracy difference `π (fun w ↦ globalInaccuracy μ (P w) w - globalInaccuracy μ π w)` as the
  difference of integrals of `π(X [P(X) ≥ 0])` over `{X ∉ D_π | π([P(X) ≥ 0]) ≠ 0}` and
  `π(X [P(X) < 0])` over `{X ∈ D_π | π([P(X) < 0]) ≠ 0}`.
* `Papers.arxiv_2304_11166.exists_globalInaccuracyMeasure_concentrated`: constructs an admissible
  symmetric global inaccuracy measure `μ` making `∫ X, g X ∂μ > 0` whenever `g` is linearly
  dominated and strictly positive on `Y ∪ (-Y)` for a nonempty open set `Y`.
* `Papers.arxiv_2304_11166.global_accuracy_characterisation` (Proposition 2): proves that for
  coherent previsions `π` and `P = (P_w)_{w ∈ W}`, `π` totally trusts `P` if and only if
  `π (fun w ↦ globalInaccuracy μ (P w) w - globalInaccuracy μ π w) ≤ 0` for every admissible
  global inaccuracy measure `μ`.

## Source correspondence

* Section 3, Proposition 2 (`globalAccTrust.tex:342-349`):
  `global_accuracy_characterisation`.
* Section 3, integral decomposition (`globalAccTrust.tex:356-414`):
  `expected_globalInaccuracy_diff_eq`.
* Section 3, symmetric concentrated measure (`globalAccTrust.tex:444-448`, `458-459`):
  `exists_globalInaccuracyMeasure_concentrated`.
-/

public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_2304_11166

/-! ### 1. Gaussian product baseline witness -/

section GaussianBaseline

private lemma isOpenPosMeasure_gaussianReal_std :
    Measure.IsOpenPosMeasure (gaussianReal 0 1) := by
  refine ⟨fun U hU hne ↦ ?_⟩
  intro h0
  have hac : (volume : Measure ℝ) ≪ gaussianReal 0 1 :=
    gaussianReal_absolutelyContinuous' 0 (by norm_num : (1 : ℝ≥0) ≠ 0)
  have hvol : (volume : Measure ℝ) U = 0 := hac h0
  exact (hU.measure_pos volume hne).ne' hvol

/-- The standard product Gaussian measure `stdGaussianProductMeasure W` is a valid global
inaccuracy measure on every finite world space `W`. -/
theorem isGlobalInaccuracyMeasure_stdGaussianProduct (W : Type*) [Fintype W] :
    IsGlobalInaccuracyMeasure (stdGaussianProductMeasure W) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hac : gaussianReal 0 1 ≪ (volume : Measure ℝ) :=
      gaussianReal_absolutelyContinuous 0 (by norm_num : (1 : ℝ≥0) ≠ 0)
    exact Measure.AbsolutelyContinuous.pi fun _ : W ↦ hac
  · have hpos : Measure.IsOpenPosMeasure (gaussianReal 0 1) := isOpenPosMeasure_gaussianReal_std
    have hpi : Measure.IsOpenPosMeasure (Measure.pi fun _ : W ↦ gaussianReal 0 1) :=
      Measure.pi.isOpenPosMeasure _
    exact fun U hU hne ↦ @IsOpen.measure_pos _ _ _ (stdGaussianProductMeasure W) hpi U hU hne
  · symm
    refine Measure.pi_eq fun s hs ↦ ?_
    rw [Measure.map_apply measurable_neg (MeasurableSet.univ_pi hs)]
    have hpre : (Neg.neg : (W → ℝ) → (W → ℝ)) ⁻¹' Set.pi Set.univ s =
        Set.pi Set.univ fun w : W ↦ (Neg.neg : ℝ → ℝ) ⁻¹' s w := by
      ext X
      simp [Set.mem_pi]
    rw [hpre]
    change Measure.pi (fun _ : W ↦ gaussianReal 0 1)
      (Set.pi Set.univ fun w : W ↦ (Neg.neg : ℝ → ℝ) ⁻¹' s w) = ∏ i, (gaussianReal 0 1) (s i)
    rw [Measure.pi_pi]
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    have hneg := congrArg (fun m : Measure ℝ ↦ m (s w))
      (gaussianReal_map_neg (μ := 0) (v := 1))
    rw [Measure.map_apply measurable_neg (hs w), neg_zero] at hneg
    exact hneg
  · intro w
    have hid : Integrable (fun x : ℝ ↦ x) (gaussianReal 0 1) :=
      (memLp_id_gaussianReal 1 (μ := 0) (v := 1)).integrable le_rfl
    exact ((measurePreserving_eval (fun _ : W ↦ gaussianReal 0 1) w).integrable_comp
      stronglyMeasurable_id.aestronglyMeasurable).mpr hid

end GaussianBaseline

/-! ### 2. Integral decomposition of expected global inaccuracy difference -/

section IntegralDecomposition

private lemma measurableSet_worldDesirableSet {W : Type*} [Finite W] (w : W) :
    MeasurableSet (worldDesirableSet w) :=
  (isClosed_le continuous_const (continuous_apply w)).measurableSet

private lemma measurableSet_desirableSet {W : Type*} [Fintype W]
    {p : Prevision W} (hp : IsCoherentPrevision p) :
    MeasurableSet (desirableSet p) :=
  (isClosed_le continuous_const hp.continuous).measurableSet

private lemma integrableOn_eval_of_isGlobalInaccuracyMeasure {W : Type*} [Fintype W]
    {μ : Measure (W → ℝ)} (hμ : IsGlobalInaccuracyMeasure μ) (w : W) (S : Set (W → ℝ)) :
    IntegrableOn (fun X : W → ℝ ↦ X w) S μ :=
  (hμ.2.2.2 w).integrableOn

private lemma integrable_finset_sum_real {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset ι) {f : ι → α → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x : α ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_real {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset ι) {f : ι → α → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x : α, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x : α, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_real s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma globalInaccuracy_eq_signed_integrals {W : Type*} [Fintype W]
    {μ : Measure (W → ℝ)} {p : Prevision W} (hp : IsCoherentPrevision p) (w : W) :
    globalInaccuracy μ p w =
      -(∫ X in desirableSet p \ worldDesirableSet w, X w ∂μ) +
        ∫ X in worldDesirableSet w \ desirableSet p, X w ∂μ := by
  rw [globalInaccuracy_apply]
  have h1 : ∫ X in typeOneErrorSet p w, |X w| ∂μ =
      -(∫ X in desirableSet p \ worldDesirableSet w, X w ∂μ) := by
    have hmeas : MeasurableSet (typeOneErrorSet p w) :=
      (measurableSet_desirableSet hp).diff (measurableSet_worldDesirableSet w)
    have hcongr : Set.EqOn (fun X : W → ℝ ↦ |X w|) (fun X : W → ℝ ↦ -X w)
        (typeOneErrorSet p w) := fun X hX ↦ abs_of_neg (mem_typeOneErrorSet.mp hX).2
    rw [setIntegral_congr_fun hmeas hcongr, integral_neg]
    rfl
  have h2 : ∫ X in typeTwoErrorSet p w, |X w| ∂μ =
      ∫ X in worldDesirableSet w \ desirableSet p, X w ∂μ := by
    have hmeas : MeasurableSet (typeTwoErrorSet p w) :=
      (measurableSet_worldDesirableSet w).diff (measurableSet_desirableSet hp)
    have hcongr : Set.EqOn (fun X : W → ℝ ↦ |X w|) (fun X : W → ℝ ↦ X w)
        (typeTwoErrorSet p w) := fun X hX ↦ abs_of_nonneg (mem_typeTwoErrorSet.mp hX).1
    rw [setIntegral_congr_fun hmeas hcongr]
    rfl
  rw [h1, h2]

private lemma globalInaccuracy_diff_world {W : Type*} [Fintype W]
    {π : Prevision W} {P : W → Prevision W}
    (hπ : IsCoherentPrevision π) (hP : ∀ w, IsCoherentPrevision (P w))
    {μ : Measure (W → ℝ)} (hμ : IsGlobalInaccuracyMeasure μ) (w : W) :
    globalInaccuracy μ (P w) w - globalInaccuracy μ π w =
      -(∫ X in desirableSet (P w) \ desirableSet π, X w ∂μ) +
        ∫ X in desirableSet π \ desirableSet (P w), X w ∂μ := by
  rw [globalInaccuracy_eq_signed_integrals (hP w) w, globalInaccuracy_eq_signed_integrals hπ w]
  let DP := desirableSet (P w)
  let Dπ := desirableSet π
  let Dw := worldDesirableSet w
  have hDP : MeasurableSet DP := measurableSet_desirableSet (hP w)
  have hDπ : MeasurableSet Dπ := measurableSet_desirableSet hπ
  have hDw : MeasurableSet Dw := measurableSet_worldDesirableSet w
  have h_s1 : DP \ Dw = ((DP ∩ Dπ) \ Dw) ∪ ((DP \ Dπ) \ Dw) := by
    ext X; simp only [mem_union, mem_sdiff, mem_inter_iff]; tauto
  have h_s2 : Dπ \ Dw = ((DP ∩ Dπ) \ Dw) ∪ ((Dπ \ DP) \ Dw) := by
    ext X; simp only [mem_union, mem_sdiff, mem_inter_iff]; tauto
  have h_s3 : Dw \ DP = ((Dw ∩ Dπ) \ DP) ∪ ((Dw \ Dπ) \ DP) := by
    ext X; simp only [mem_union, mem_sdiff, mem_inter_iff]; tauto
  have h_s4 : Dw \ Dπ = ((Dw ∩ DP) \ Dπ) ∪ ((Dw \ DP) \ Dπ) := by
    ext X; simp only [mem_union, mem_sdiff, mem_inter_iff]; tauto
  have h_r1 : ((DP \ Dπ) \ Dw) ∪ ((Dw ∩ DP) \ Dπ) = DP \ Dπ := by
    ext X; simp only [mem_union, mem_sdiff, mem_inter_iff]; tauto
  have h_r2 : ((Dπ \ DP) \ Dw) ∪ ((Dw ∩ Dπ) \ DP) = Dπ \ DP := by
    ext X; simp only [mem_union, mem_sdiff, mem_inter_iff]; tauto
  have h_eq34 : (Dw \ Dπ) \ DP = (Dw \ DP) \ Dπ := by
    ext X; simp only [mem_sdiff]; tauto
  have hi1 : ∫ X in DP \ Dw, X w ∂μ =
      (∫ X in (DP ∩ Dπ) \ Dw, X w ∂μ) + ∫ X in (DP \ Dπ) \ Dw, X w ∂μ := by
    rw [h_s1]
    exact setIntegral_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.1.2 h1.1.2)
      ((hDP.diff hDπ).diff hDw) (integrableOn_eval_of_isGlobalInaccuracyMeasure hμ w _)
      (integrableOn_eval_of_isGlobalInaccuracyMeasure hμ w _)
  have hi2 : ∫ X in Dπ \ Dw, X w ∂μ =
      (∫ X in (DP ∩ Dπ) \ Dw, X w ∂μ) + ∫ X in (Dπ \ DP) \ Dw, X w ∂μ := by
    rw [h_s2]
    exact setIntegral_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.1.2 h1.1.1)
      ((hDπ.diff hDP).diff hDw) (integrableOn_eval_of_isGlobalInaccuracyMeasure hμ w _)
      (integrableOn_eval_of_isGlobalInaccuracyMeasure hμ w _)
  have hi3 : ∫ X in Dw \ DP, X w ∂μ =
      (∫ X in (Dw ∩ Dπ) \ DP, X w ∂μ) + ∫ X in (Dw \ Dπ) \ DP, X w ∂μ := by
    rw [h_s3]
    exact setIntegral_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.1.2 h1.1.2)
      ((hDw.diff hDπ).diff hDP) (integrableOn_eval_of_isGlobalInaccuracyMeasure hμ w _)
      (integrableOn_eval_of_isGlobalInaccuracyMeasure hμ w _)
  rw [h_eq34] at hi3
  have hi4 : ∫ X in Dw \ Dπ, X w ∂μ =
      (∫ X in (Dw ∩ DP) \ Dπ, X w ∂μ) + ∫ X in (Dw \ DP) \ Dπ, X w ∂μ := by
    rw [h_s4]
    exact setIntegral_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.1.2 h1.1.2)
      ((hDw.diff hDP).diff hDπ) (integrableOn_eval_of_isGlobalInaccuracyMeasure hμ w _)
      (integrableOn_eval_of_isGlobalInaccuracyMeasure hμ w _)
  have hr1 : ∫ X in DP \ Dπ, X w ∂μ =
      (∫ X in (DP \ Dπ) \ Dw, X w ∂μ) + ∫ X in (Dw ∩ DP) \ Dπ, X w ∂μ := by
    conv_lhs => rw [← h_r1]
    exact setIntegral_union
      (Set.disjoint_left.mpr fun _ h1 h2 ↦ by simp only [mem_sdiff, mem_inter_iff] at h1 h2; tauto)
      ((hDw.inter hDP).diff hDπ) (integrableOn_eval_of_isGlobalInaccuracyMeasure hμ w _)
      (integrableOn_eval_of_isGlobalInaccuracyMeasure hμ w _)
  have hr2 : ∫ X in Dπ \ DP, X w ∂μ =
      (∫ X in (Dπ \ DP) \ Dw, X w ∂μ) + ∫ X in (Dw ∩ Dπ) \ DP, X w ∂μ := by
    conv_lhs => rw [← h_r2]
    exact setIntegral_union
      (Set.disjoint_left.mpr fun _ h1 h2 ↦ by simp only [mem_sdiff, mem_inter_iff] at h1 h2; tauto)
      ((hDw.inter hDπ).diff hDP) (integrableOn_eval_of_isGlobalInaccuracyMeasure hμ w _)
      (integrableOn_eval_of_isGlobalInaccuracyMeasure hμ w _)
  change -(∫ X in DP \ Dw, X w ∂μ) + (∫ X in Dw \ DP, X w ∂μ) -
      (-(∫ X in Dπ \ Dw, X w ∂μ) + (∫ X in Dw \ Dπ, X w ∂μ)) =
    -(∫ X in DP \ Dπ, X w ∂μ) + ∫ X in Dπ \ DP, X w ∂μ
  linarith

private lemma measurable_prevision_expertGe_indicator {W : Type*} [Fintype W]
    {π : Prevision W} {P : W → Prevision W}
    (hπ : IsCoherentPrevision π) (hP : ∀ w, IsCoherentPrevision (P w))
    (f : W → (W → ℝ) → ℝ) (hf : ∀ w, Measurable (f w)) :
    Measurable (fun X : W → ℝ ↦ π ((expertGeEvent P X 0).indicator fun w ↦ f w X)) := by
  classical
  rcases hπ with ⟨μ_π, hμ_π⟩
  have heq : (fun X : W → ℝ ↦ π ((expertGeEvent P X 0).indicator fun w ↦ f w X)) =
      fun X : W → ℝ ↦ ∑ w : W, (μ_π w).toReal *
        (desirableSet (P w)).indicator (fun X' : W → ℝ ↦ f w X') X := by
    ext X
    rw [hμ_π, expOfPMF_apply]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases hw : 0 ≤ P w X
    · have h1 : w ∈ expertGeEvent P X 0 := hw
      have h2 : X ∈ desirableSet (P w) := hw
      simp [h1, h2]
    · have h1 : w ∉ expertGeEvent P X 0 := hw
      have h2 : X ∉ desirableSet (P w) := hw
      simp [h1, h2]
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun w _ ↦
    measurable_const.mul ((hf w).indicator (measurableSet_desirableSet (hP w)))

private lemma measurable_prevision_expertLt_indicator {W : Type*} [Fintype W]
    {π : Prevision W} {P : W → Prevision W}
    (hπ : IsCoherentPrevision π) (hP : ∀ w, IsCoherentPrevision (P w))
    (f : W → (W → ℝ) → ℝ) (hf : ∀ w, Measurable (f w)) :
    Measurable (fun X : W → ℝ ↦ π ((expertLtEvent P X 0).indicator fun w ↦ f w X)) := by
  classical
  rcases hπ with ⟨μ_π, hμ_π⟩
  have heq : (fun X : W → ℝ ↦ π ((expertLtEvent P X 0).indicator fun w ↦ f w X)) =
      fun X : W → ℝ ↦ ∑ w : W, (μ_π w).toReal *
        (desirableSet (P w))ᶜ.indicator (fun X' : W → ℝ ↦ f w X') X := by
    ext X
    rw [hμ_π, expOfPMF_apply]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases hw : P w X < 0
    · have h1 : w ∈ expertLtEvent P X 0 := hw
      have h2 : X ∈ (desirableSet (P w))ᶜ := not_le.mpr hw
      simp [h1, h2]
    · have h1 : w ∉ expertLtEvent P X 0 := hw
      have h2 : X ∉ (desirableSet (P w))ᶜ := not_not.mpr (not_lt.mp hw)
      simp [h1, h2]
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun w _ ↦
    measurable_const.mul ((hf w).indicator (measurableSet_desirableSet (hP w)).compl)

private lemma measurableSet_geViolationDomain {W : Type*} [Fintype W]
    {π : Prevision W} {P : W → Prevision W}
    (hπ : IsCoherentPrevision π) (hP : ∀ w, IsCoherentPrevision (P w)) :
    MeasurableSet {X : W → ℝ |
      π ((expertGeEvent P X 0).indicator 1) ≠ 0 ∧ X ∉ desirableSet π} :=
  ((measurableSet_singleton (0 : ℝ)).preimage
    (measurable_prevision_expertGe_indicator hπ hP
      (fun _ _ ↦ 1) (fun _ ↦ measurable_const))).compl.inter
    (measurableSet_desirableSet hπ).compl

private lemma measurableSet_ltViolationDomain {W : Type*} [Fintype W]
    {π : Prevision W} {P : W → Prevision W}
    (hπ : IsCoherentPrevision π) (hP : ∀ w, IsCoherentPrevision (P w)) :
    MeasurableSet {X : W → ℝ |
      π ((expertLtEvent P X 0).indicator 1) ≠ 0 ∧ X ∈ desirableSet π} :=
  ((measurableSet_singleton (0 : ℝ)).preimage
    (measurable_prevision_expertLt_indicator hπ hP
      (fun _ _ ↦ 1) (fun _ ↦ measurable_const))).compl.inter
    (measurableSet_desirableSet hπ)

private lemma abs_prevision_indicator_le_sum {W : Type*} [Fintype W]
    {π : Prevision W} (hπ : IsCoherentPrevision π) (E : Set W) (X : W → ℝ) :
    |π (E.indicator X)| ≤ ∑ w : W, |X w| := by
  classical
  rcases hπ with ⟨μ_π, hμ_π⟩
  rw [hμ_π, expOfPMF_apply]
  calc
    |∑ w : W, (μ_π w).toReal * E.indicator X w|
      ≤ ∑ w : W, |(μ_π w).toReal * E.indicator X w| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ w : W, |X w| := by
      refine Finset.sum_le_sum fun w _ ↦ ?_
      rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      have hp_le_one : (μ_π w).toReal ≤ 1 := by
        have hsum := μ_π.isProbDist_toProbDist.sum_eq_one
        exact (Finset.single_le_sum (fun w' _ ↦ ENNReal.toReal_nonneg)
          (Finset.mem_univ w)).trans_eq hsum
      have hind_le : |E.indicator X w| ≤ |X w| := by
        by_cases hw : w ∈ E <;> simp [hw]
      calc
        (μ_π w).toReal * |E.indicator X w| ≤ 1 * |X w| :=
          mul_le_mul hp_le_one hind_le (abs_nonneg _) zero_le_one
        _ = |X w| := one_mul _

private noncomputable def expectedInaccuracyDiffIntegrand {W : Type*}
    (π : Prevision W) (P : W → Prevision W) (X : W → ℝ) : ℝ := by
  classical
  exact -(if π ((expertGeEvent P X 0).indicator 1) ≠ 0 ∧ X ∉ desirableSet π then
      π ((expertGeEvent P X 0).indicator X)
    else 0) +
    (if π ((expertLtEvent P X 0).indicator 1) ≠ 0 ∧ X ∈ desirableSet π then
      π ((expertLtEvent P X 0).indicator X)
    else 0)

private lemma expectedInaccuracyDiffIntegrand_measurable {W : Type*} [Fintype W]
    {π : Prevision W} {P : W → Prevision W}
    (hπ : IsCoherentPrevision π) (hP : ∀ w, IsCoherentPrevision (P w)) :
    Measurable (expectedInaccuracyDiffIntegrand π P) := by
  classical
  have h2 : Measurable (fun X : W → ℝ ↦ π ((expertGeEvent P X 0).indicator X)) :=
    measurable_prevision_expertGe_indicator hπ hP (fun w X ↦ X w) (fun w ↦ measurable_pi_apply w)
  have h4 : Measurable (fun X : W → ℝ ↦ π ((expertLtEvent P X 0).indicator X)) :=
    measurable_prevision_expertLt_indicator hπ hP (fun w X ↦ X w) (fun w ↦ measurable_pi_apply w)
  unfold expectedInaccuracyDiffIntegrand
  exact (Measurable.ite (measurableSet_geViolationDomain hπ hP) h2 measurable_const).neg.add
    (Measurable.ite (measurableSet_ltViolationDomain hπ hP) h4 measurable_const)

private lemma expectedInaccuracyDiffIntegrand_bound {W : Type*} [Fintype W]
    {π : Prevision W} {P : W → Prevision W} (hπ : IsCoherentPrevision π) (X : W → ℝ) :
    |expectedInaccuracyDiffIntegrand π P X| ≤ 2 * (1 + ∑ w : W, |X w|) := by
  classical
  have hsum_nonneg : 0 ≤ ∑ w : W, |X w| := Finset.sum_nonneg fun w _ ↦ abs_nonneg _
  dsimp [expectedInaccuracyDiffIntegrand]
  have hterm1 : |if π ((expertGeEvent P X 0).indicator 1) ≠ 0 ∧ X ∉ desirableSet π then
      π ((expertGeEvent P X 0).indicator X) else 0| ≤ ∑ w : W, |X w| := by
    split_ifs
    · exact abs_prevision_indicator_le_sum hπ _ X
    · simpa using hsum_nonneg
  have hterm2 : |if π ((expertLtEvent P X 0).indicator 1) ≠ 0 ∧ X ∈ desirableSet π then
      π ((expertLtEvent P X 0).indicator X) else 0| ≤ ∑ w : W, |X w| := by
    split_ifs
    · exact abs_prevision_indicator_le_sum hπ _ X
    · simpa using hsum_nonneg
  calc
    |-(if π ((expertGeEvent P X 0).indicator 1) ≠ 0 ∧ X ∉ desirableSet π then
          π ((expertGeEvent P X 0).indicator X) else 0) +
        (if π ((expertLtEvent P X 0).indicator 1) ≠ 0 ∧ X ∈ desirableSet π then
          π ((expertLtEvent P X 0).indicator X) else 0)|
      ≤ |-(if π ((expertGeEvent P X 0).indicator 1) ≠ 0 ∧ X ∉ desirableSet π then
            π ((expertGeEvent P X 0).indicator X) else 0)| +
          |if π ((expertLtEvent P X 0).indicator 1) ≠ 0 ∧ X ∈ desirableSet π then
            π ((expertLtEvent P X 0).indicator X) else 0| := abs_add_le _ _
    _ ≤ (∑ w : W, |X w|) + (∑ w : W, |X w|) := by rw [abs_neg]; exact add_le_add hterm1 hterm2
    _ ≤ 2 * (1 + ∑ w : W, |X w|) := by linarith

/-- **Integral decomposition identity** (`globalAccTrust.tex`, equation `\eqref{finalEq}`):
for coherent previsions `π` and `P = (P_w)_{w ∈ W}` and any admissible global inaccuracy
measure `μ`, the expected difference in global inaccuracy `π(I(P, ·) - I(π, ·))` equals the
difference between the integral of `π(X [P(X) < 0])` on `{X ∈ D_π | π([P(X) < 0]) ≠ 0}` and the
integral of `π(X [P(X) ≥ 0])` on `{X ∉ D_π | π([P(X) ≥ 0]) ≠ 0}`. -/
theorem expected_globalInaccuracy_diff_eq {W : Type*} [Fintype W]
    {π : Prevision W} {P : W → Prevision W}
    (hπ : IsCoherentPrevision π) (hP : ∀ w, IsCoherentPrevision (P w))
    {μ : Measure (W → ℝ)} (hμ : IsGlobalInaccuracyMeasure μ) :
    π (fun w ↦ globalInaccuracy μ (P w) w - globalInaccuracy μ π w) =
      -(∫ X in {X : W → ℝ | π ((expertGeEvent P X 0).indicator 1) ≠ 0 ∧ X ∉ desirableSet π},
          π ((expertGeEvent P X 0).indicator X) ∂μ) +
        ∫ X in {X : W → ℝ | π ((expertLtEvent P X 0).indicator 1) ≠ 0 ∧ X ∈ desirableSet π},
          π ((expertLtEvent P X 0).indicator X) ∂μ := by
  classical
  have hπ_copy := hπ
  rcases hπ with ⟨μ_π, hμ_π⟩
  have hDπ : MeasurableSet (desirableSet π) := measurableSet_desirableSet hπ_copy
  have hsum_step : π (fun w ↦ globalInaccuracy μ (P w) w - globalInaccuracy μ π w) =
      -(∑ w : W, (μ_π w).toReal * ∫ X in desirableSet (P w) \ desirableSet π, X w ∂μ) +
        ∑ w : W, (μ_π w).toReal * ∫ X in desirableSet π \ desirableSet (P w), X w ∂μ := by
    rw [hμ_π, expOfPMF_apply]
    simp only [globalInaccuracy_diff_world hπ_copy hP hμ, mul_add, Finset.sum_add_distrib, mul_neg,
      Finset.sum_neg_distrib]
  have hfirst_sum :
      ∑ w : W, (μ_π w).toReal * ∫ X in desirableSet (P w) \ desirableSet π, X w ∂μ =
        ∫ X in (desirableSet π)ᶜ, π ((expertGeEvent P X 0).indicator X) ∂μ := by
    have hterm : ∀ w : W,
        (μ_π w).toReal * ∫ X in desirableSet (P w) \ desirableSet π, X w ∂μ =
          ∫ X in (desirableSet π)ᶜ,
            (μ_π w).toReal * (desirableSet (P w)).indicator (fun X' : W → ℝ ↦ X' w) X ∂μ := by
      intro w
      have hset : desirableSet (P w) \ desirableSet π =
          (desirableSet π)ᶜ ∩ desirableSet (P w) := by
        ext X; simp [Set.inter_comm]
      rw [hset, ← setIntegral_indicator (measurableSet_desirableSet (hP w)), ← integral_const_mul]
    simp_rw [hterm]
    rw [← integral_finset_sum_real]
    · refine setIntegral_congr_fun hDπ.compl fun X _ ↦ ?_
      rw [hμ_π, expOfPMF_apply]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      by_cases hw : 0 ≤ P w X
      · have h1 : X ∈ desirableSet (P w) := hw
        have h2 : w ∈ expertGeEvent P X 0 := hw
        simp [h1, h2]
      · have h1 : X ∉ desirableSet (P w) := hw
        have h2 : w ∉ expertGeEvent P X 0 := hw
        simp [h1, h2]
    · intro w _
      exact ((integrableOn_eval_of_isGlobalInaccuracyMeasure hμ w _).indicator
        (measurableSet_desirableSet (hP w))).const_mul (μ_π w).toReal
  have hsecond_sum :
      ∑ w : W, (μ_π w).toReal * ∫ X in desirableSet π \ desirableSet (P w), X w ∂μ =
        ∫ X in desirableSet π, π ((expertLtEvent P X 0).indicator X) ∂μ := by
    have hterm : ∀ w : W,
        (μ_π w).toReal * ∫ X in desirableSet π \ desirableSet (P w), X w ∂μ =
          ∫ X in desirableSet π,
            (μ_π w).toReal * (desirableSet (P w))ᶜ.indicator (fun X' : W → ℝ ↦ X' w) X ∂μ := by
      intro w
      have hset : desirableSet π \ desirableSet (P w) =
          desirableSet π ∩ (desirableSet (P w))ᶜ := Set.sdiff_eq _ _
      rw [hset, ← setIntegral_indicator (measurableSet_desirableSet (hP w)).compl,
        ← integral_const_mul]
    simp_rw [hterm]
    rw [← integral_finset_sum_real]
    · refine setIntegral_congr_fun hDπ fun X _ ↦ ?_
      rw [hμ_π, expOfPMF_apply]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      by_cases hw : P w X < 0
      · have h1 : X ∈ (desirableSet (P w))ᶜ := not_le.mpr hw
        have h2 : w ∈ expertLtEvent P X 0 := hw
        simp [h1, h2]
      · have h1 : X ∉ (desirableSet (P w))ᶜ := not_not.mpr (not_lt.mp hw)
        have h2 : w ∉ expertLtEvent P X 0 := hw
        simp [h1, h2]
    · intro w _
      exact ((integrableOn_eval_of_isGlobalInaccuracyMeasure hμ w _).indicator
        (measurableSet_desirableSet (hP w)).compl).const_mul (μ_π w).toReal
  have hrestrict1 :
      ∫ X in (desirableSet π)ᶜ, π ((expertGeEvent P X 0).indicator X) ∂μ =
        ∫ X in {X : W → ℝ | π ((expertGeEvent P X 0).indicator 1) ≠ 0 ∧ X ∉ desirableSet π},
          π ((expertGeEvent P X 0).indicator X) ∂μ := by
    rw [← integral_indicator hDπ.compl,
      ← integral_indicator (measurableSet_geViolationDomain hπ_copy hP)]
    congr 1
    ext X
    simp only [Set.indicator_apply, Set.mem_compl_iff, Set.mem_ofPred_eq]
    by_cases hX : X ∈ desirableSet π
    · simp [hX]
    · by_cases hdef : π ((expertGeEvent P X 0).indicator 1) = 0
      · simp only [hX, not_false_eq_true, ↓reduceIte, hdef, ne_eq, not_true_eq_false]
        rw [hμ_π, expOfPMF_apply] at hdef ⊢
        have hall := (Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦
          mul_nonneg ENNReal.toReal_nonneg
            (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) w)).mp hdef
        refine Finset.sum_eq_zero fun w hw ↦ ?_
        have hw0 := hall w hw
        by_cases hmem : w ∈ expertGeEvent P X 0
        · simp only [hmem, Set.indicator_of_mem, mul_one] at hw0
          simp [hw0]
        · simp [hmem]
      · simp [hX, hdef]
  have hrestrict2 :
      ∫ X in desirableSet π, π ((expertLtEvent P X 0).indicator X) ∂μ =
        ∫ X in {X : W → ℝ | π ((expertLtEvent P X 0).indicator 1) ≠ 0 ∧ X ∈ desirableSet π},
          π ((expertLtEvent P X 0).indicator X) ∂μ := by
    rw [← integral_indicator hDπ,
      ← integral_indicator (measurableSet_ltViolationDomain hπ_copy hP)]
    congr 1
    ext X
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    by_cases hX : X ∈ desirableSet π
    · by_cases hdef : π ((expertLtEvent P X 0).indicator 1) = 0
      · simp only [hX, ↓reduceIte, hdef, ne_eq, not_true_eq_false]
        rw [hμ_π, expOfPMF_apply] at hdef ⊢
        have hall := (Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦
          mul_nonneg ENNReal.toReal_nonneg
            (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) w)).mp hdef
        refine Finset.sum_eq_zero fun w hw ↦ ?_
        have hw0 := hall w hw
        by_cases hmem : w ∈ expertLtEvent P X 0
        · simp only [hmem, Set.indicator_of_mem, mul_one] at hw0
          simp [hw0]
        · simp [hmem]
      · simp [hX, hdef]
    · simp [hX]
  rw [hsum_step, hfirst_sum, hsecond_sum, hrestrict1, hrestrict2]

private lemma integral_expectedInaccuracyDiffIntegrand_eq {W : Type*} [Fintype W]
    {π : Prevision W} {P : W → Prevision W}
    (hπ : IsCoherentPrevision π) (hP : ∀ w, IsCoherentPrevision (P w))
    {μ : Measure (W → ℝ)} (hμ : IsGlobalInaccuracyMeasure μ) :
    π (fun w ↦ globalInaccuracy μ (P w) w - globalInaccuracy μ π w) =
      ∫ X, expectedInaccuracyDiffIntegrand π P X ∂μ := by
  classical
  have hset1 := measurableSet_geViolationDomain hπ hP
  have hset2 := measurableSet_ltViolationDomain hπ hP
  have hmeas_ge : Measurable (fun X : W → ℝ ↦ π ((expertGeEvent P X 0).indicator X)) :=
    measurable_prevision_expertGe_indicator hπ hP (fun w X ↦ X w) (fun w ↦ measurable_pi_apply w)
  have hmeas_lt : Measurable (fun X : W → ℝ ↦ π ((expertLtEvent P X 0).indicator X)) :=
    measurable_prevision_expertLt_indicator hπ hP (fun w X ↦ X w) (fun w ↦ measurable_pi_apply w)
  have hdom : Integrable (fun X : W → ℝ ↦ ∑ w : W, |X w|) μ :=
    integrable_finset_sum_real Finset.univ fun w _ ↦ (hμ.2.2.2 w).abs
  have hint1 : Integrable (fun X : W → ℝ ↦
      {X : W → ℝ | π ((expertGeEvent P X 0).indicator 1) ≠ 0 ∧ X ∉ desirableSet π}.indicator
        (fun X' ↦ π ((expertGeEvent P X' 0).indicator X')) X) μ := by
    refine hdom.mono' ((hmeas_ge.indicator hset1).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun X ↦ ?_)
    rw [Real.norm_eq_abs]
    by_cases hX : X ∈ {X : W → ℝ | π ((expertGeEvent P X 0).indicator 1) ≠ 0 ∧
        X ∉ desirableSet π}
    · rw [Set.indicator_of_mem hX]
      exact abs_prevision_indicator_le_sum hπ _ X
    · rw [Set.indicator_of_notMem hX, abs_zero]
      exact Finset.sum_nonneg fun w _ ↦ abs_nonneg _
  have hint2 : Integrable (fun X : W → ℝ ↦
      {X : W → ℝ | π ((expertLtEvent P X 0).indicator 1) ≠ 0 ∧ X ∈ desirableSet π}.indicator
        (fun X' ↦ π ((expertLtEvent P X' 0).indicator X')) X) μ := by
    refine hdom.mono' ((hmeas_lt.indicator hset2).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun X ↦ ?_)
    rw [Real.norm_eq_abs]
    by_cases hX : X ∈ {X : W → ℝ | π ((expertLtEvent P X 0).indicator 1) ≠ 0 ∧
        X ∈ desirableSet π}
    · rw [Set.indicator_of_mem hX]
      exact abs_prevision_indicator_le_sum hπ _ X
    · rw [Set.indicator_of_notMem hX, abs_zero]
      exact Finset.sum_nonneg fun w _ ↦ abs_nonneg _
  rw [expected_globalInaccuracy_diff_eq hπ hP hμ,
    ← integral_indicator hset1, ← integral_indicator hset2,
    neg_add_eq_sub, ← integral_sub hint2 hint1]
  refine integral_congr_ae (Filter.Eventually.of_forall fun X ↦ ?_)
  simp [expectedInaccuracyDiffIntegrand, Set.indicator_apply, sub_eq_neg_add]

end IntegralDecomposition

/-! ### 3. Symmetric concentrated global inaccuracy measure -/

section ConcentratedMeasure

/-- Given a nonempty open set `Y : Set (W → ℝ)` and a measurable function `g : (W → ℝ) → ℝ`
dominated by `C * (1 + ∑ w, |X w|)` that is strictly positive on `Y ∪ (-Y)`, there exists an
admissible global inaccuracy measure `μ` on `W → ℝ` with `0 < ∫ X, g X ∂μ`. -/
theorem exists_globalInaccuracyMeasure_concentrated {W : Type*} [Fintype W]
    {Y : Set (W → ℝ)} (hY_open : IsOpen Y) (hY_ne : Y.Nonempty)
    {g : (W → ℝ) → ℝ} (hg_meas : Measurable g)
    (hg_bound : ∃ C > 0, ∀ X : W → ℝ, |g X| ≤ C * (1 + ∑ w : W, |X w|))
    (hg_pos : ∀ X ∈ Y ∪ -Y, 0 < g X) :
    ∃ μ : Measure (W → ℝ), IsGlobalInaccuracyMeasure μ ∧ 0 < ∫ X, g X ∂μ := by
  let γ : Measure (W → ℝ) := stdGaussianProductMeasure W
  have hγ : IsGlobalInaccuracyMeasure γ := isGlobalInaccuracyMeasure_stdGaussianProduct W
  have hprob : IsProbabilityMeasure γ := Measure.pi.instIsProbabilityMeasure _
  let S : Set (W → ℝ) := Y ∪ -Y
  have hS_open : IsOpen S := hY_open.union (hY_open.preimage continuous_neg)
  have hS_meas : MeasurableSet S := hS_open.measurableSet
  have hS_ne : S.Nonempty := hY_ne.inl
  have hS_symm : -S = S := by
    ext X
    simp [S, or_comm]
  have hS_pos : 0 < γ S := hγ.2.1 S hS_open hS_ne
  obtain ⟨C, _, hC⟩ := hg_bound
  have hg_int : Integrable g γ := by
    have hdom : Integrable (fun X : W → ℝ ↦ C * (1 + ∑ w : W, |X w|)) γ :=
      ((integrable_const (1 : ℝ)).add
        (integrable_finset_sum_real Finset.univ fun w _ ↦ (hγ.2.2.2 w).abs)).const_mul C
    refine hdom.mono' hg_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun X ↦ ?_)
    rw [Real.norm_eq_abs]
    exact hC X
  have hI_in_pos : 0 < ∫ X in S, g X ∂γ := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem hS_meas fun X hX ↦ (hg_pos X hX).le) hg_int.integrableOn]
    refine hS_pos.trans_le (measure_mono fun X hX ↦ ?_)
    exact ⟨(hg_pos X hX).ne', hX⟩
  let I_in : ℝ := ∫ X in S, g X ∂γ
  let I_all : ℝ := ∫ X, g X ∂γ
  let M : ℝ := max 1 ((|I_all| + 1) / I_in)
  have hM_pos : 0 < M := zero_lt_one.trans_le (le_max_left 1 _)
  have hM_ge : (|I_all| + 1) / I_in ≤ M := le_max_right 1 _
  let w : (W → ℝ) → ℝ := fun X ↦ 1 + M * S.indicator 1 X
  have hw_meas : Measurable w :=
    measurable_const.add (measurable_const.mul (measurable_const.indicator hS_meas))
  have hw_ge_one : ∀ X : W → ℝ, 1 ≤ w X := by
    intro X
    dsimp [w]
    have hnn : 0 ≤ M * S.indicator 1 X :=
      mul_nonneg hM_pos.le (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) X)
    linarith
  have hw_nonneg : ∀ X : W → ℝ, 0 ≤ w X := fun X ↦ zero_le_one.trans (hw_ge_one X)
  have hw_le : ∀ X : W → ℝ, w X ≤ 1 + M := by
    intro X
    dsimp [w]
    by_cases hX : X ∈ S <;> simp [hX, hM_pos.le]
  have hw_neg : ∀ X : W → ℝ, w (-X) = w X := by
    intro X
    dsimp [w]
    congr 2
    by_cases hX : X ∈ S
    · have hnegX : -X ∈ S := by
        rw [← hS_symm]
        simpa using hX
      simp [hX, hnegX]
    · have hnegX : -X ∉ S := by
        intro h
        apply hX
        rw [← hS_symm] at h
        simpa using h
      simp [hX, hnegX]
  let ρ : (W → ℝ) → ℝ≥0∞ := fun X ↦ ENNReal.ofReal (w X)
  have hρ_meas : Measurable ρ := ENNReal.measurable_ofReal.comp hw_meas
  have hρ_lt_top : ∀ᵐ X ∂γ, ρ X < ∞ := Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have hρ_toReal : ∀ X : W → ℝ, (ρ X).toReal = w X := fun X ↦ ENNReal.toReal_ofReal (hw_nonneg X)
  refine ⟨γ.withDensity ρ, ?_, ?_⟩
  · refine ⟨(withDensity_absolutelyContinuous γ ρ).trans hγ.1, ?_, ?_, ?_⟩
    · intro U hU hne
      rw [withDensity_apply ρ hU.measurableSet]
      refine (hγ.2.1 U hU hne).trans_le ?_
      calc
        γ U = ∫⁻ _ in U, 1 ∂γ := (setLIntegral_one U).symm
        _ ≤ ∫⁻ X in U, ρ X ∂γ := setLIntegral_mono' hU.measurableSet fun X _ ↦ by
          simpa [ρ] using ENNReal.ofReal_le_ofReal (hw_ge_one X)
    · refine Measure.ext fun A hA ↦ ?_
      rw [Measure.map_apply measurable_neg hA,
        withDensity_apply ρ (measurable_neg hA),
        withDensity_apply ρ hA]
      have hmap_eq : γ = γ.map Neg.neg := hγ.2.2.1.symm
      conv_rhs => rw [hmap_eq]
      rw [setLIntegral_map hA hρ_meas measurable_neg]
      refine setLIntegral_congr_fun (measurable_neg hA) fun X _ ↦ ?_
      simp [ρ, hw_neg X]
    · intro w₀
      rw [integrable_withDensity_iff hρ_meas hρ_lt_top]
      have hdom : Integrable (fun X : W → ℝ ↦ (1 + M) * |X w₀|) γ :=
        (hγ.2.2.2 w₀).abs.const_mul (1 + M)
      refine hdom.mono'
        ((measurable_pi_apply w₀).mul (ENNReal.measurable_toReal.comp hρ_meas)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun X ↦ ?_)
      rw [hρ_toReal X, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nonneg X), mul_comm]
      exact mul_le_mul_of_nonneg_right (hw_le X) (abs_nonneg _)
  · rw [integral_withDensity_eq_integral_toReal_smul hρ_meas hρ_lt_top]
    have hrewrite : (fun X : W → ℝ ↦ (ρ X).toReal • g X) =
        fun X : W → ℝ ↦ g X + M * S.indicator g X := by
      ext X
      rw [hρ_toReal X, smul_eq_mul]
      dsimp [w]
      by_cases hX : X ∈ S <;> simp [hX]
      ring
    rw [hrewrite, integral_add hg_int ((hg_int.indicator hS_meas).const_mul M),
      integral_const_mul, integral_indicator hS_meas]
    change 0 < I_all + M * I_in
    have hprod : |I_all| + 1 ≤ M * I_in := by
      have hdiv := mul_le_mul_of_nonneg_right hM_ge hI_in_pos.le
      rwa [div_mul_cancel₀ _ hI_in_pos.ne'] at hdiv
    have habs := neg_abs_le I_all
    linarith

end ConcentratedMeasure

/-! ### 4. Proposition 2: Global accuracy characterisation of Total Trust -/

section PropositionTwo

private lemma exists_zero_threshold_violation {W : Type*} [Fintype W]
    {π : Prevision W} {P : W → Prevision W}
    (hπ : IsCoherentPrevision π) (hP : ∀ w, IsCoherentPrevision (P w))
    (hnot : ¬ TotallyTrusts π P) :
    ∃ X : W → ℝ, π ((expertGeEvent P X 0).indicator 1) ≠ 0 ∧
      condPrevision π (expertGeEvent P X 0) X < 0 := by
  classical
  simp only [totallyTrusts_iff, totallyTrustsWRT_iff, not_forall, not_and_or, not_le] at hnot
  obtain ⟨X₀, hcase | hcase⟩ := hnot
  · obtain ⟨t, hdef, hlt⟩ := hcase
    let X : W → ℝ := X₀ - fun _ : W ↦ t
    have hev : expertGeEvent P X 0 = expertGeEvent P X₀ t := by
      ext w
      simp only [mem_expertGeEvent, X, (hP w).map_sub, (hP w).apply_const]
      constructor <;> intro h <;> linarith
    refine ⟨X, by simpa only [hev] using hdef, ?_⟩
    rw [hev]
    have hcond : condPrevision π (expertGeEvent P X₀ t) X =
        condPrevision π (expertGeEvent P X₀ t) X₀ - t := by
      have hX_eq : X = X₀ + -(fun _ : W ↦ t) := sub_eq_add_neg X₀ (fun _ : W ↦ t)
      rw [hX_eq, condPrevision_add hπ]
      have hneg : condPrevision π (expertGeEvent P X₀ t) (-(fun _ : W ↦ t)) = -t := by
        have h1 : (-(fun _ : W ↦ t)) = (-1 : ℝ) • (fun _ : W ↦ t) := by ext; simp
        rw [h1, condPrevision_smul hπ, condPrevision_const hπ hdef]
        ring
      rw [hneg, sub_eq_add_neg]
    linarith
  · obtain ⟨t, hdef, hlt⟩ := hcase
    let X : W → ℝ := (fun _ : W ↦ t) - X₀
    have hev : expertGeEvent P X 0 = expertLeEvent P X₀ t := by
      ext w
      simp only [mem_expertGeEvent, mem_expertLeEvent, X, (hP w).map_sub, (hP w).apply_const]
      constructor <;> intro h <;> linarith
    refine ⟨X, by simpa only [hev] using hdef, ?_⟩
    rw [hev]
    have hcond : condPrevision π (expertLeEvent P X₀ t) X =
        t - condPrevision π (expertLeEvent P X₀ t) X₀ := by
      have hX_eq : X = (fun _ : W ↦ t) + -X₀ := sub_eq_add_neg (fun _ : W ↦ t) X₀
      rw [hX_eq, condPrevision_add hπ, condPrevision_const hπ hdef]
      have hneg : condPrevision π (expertLeEvent P X₀ t) (-X₀) =
          -condPrevision π (expertLeEvent P X₀ t) X₀ := by
        have h1 : (-X₀) = (-1 : ℝ) • X₀ := by ext; simp
        rw [h1, condPrevision_smul hπ]
        ring
      rw [hneg, sub_eq_add_neg]
    linarith

/-- **Proposition 2** (`globalAccTrust.tex`, Proposition 2): for coherent
previsions `π` and `P = (P_w)_{w ∈ W}`, `π` totally trusts `P` if and only if for every admissible
global inaccuracy measure `μ`, `π` expects `P` to have no greater global inaccuracy than `π`
itself (`π(I(P, ·) - I(π, ·)) ≤ 0`). -/
theorem global_accuracy_characterisation {W : Type*} [Fintype W]
    {π : Prevision W} {P : W → Prevision W}
    (hπ : IsCoherentPrevision π) (hP : ∀ w, IsCoherentPrevision (P w)) :
    TotallyTrusts π P ↔
      ∀ μ : Measure (W → ℝ), IsGlobalInaccuracyMeasure μ →
        π (fun w ↦ globalInaccuracy μ (P w) w - globalInaccuracy μ π w) ≤ 0 := by
  classical
  have hπ' := hπ
  constructor
  · intro hTT μ hμ
    rw [expected_globalInaccuracy_diff_eq hπ' hP hμ]
    have hfirst_nonneg : 0 ≤ ∫ X in {X : W → ℝ |
        π ((expertGeEvent P X 0).indicator 1) ≠ 0 ∧ X ∉ desirableSet π},
        π ((expertGeEvent P X 0).indicator X) ∂μ := by
      refine setIntegral_nonneg (measurableSet_geViolationDomain hπ' hP) fun X hX ↦ ?_
      have hdef : π ((expertGeEvent P X 0).indicator 1) ≠ 0 := hX.1
      have hpos : 0 < π ((expertGeEvent P X 0).indicator 1) :=
        lt_of_le_of_ne
          (hπ'.map_nonneg fun w ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) w) hdef.symm
      have hcond : 0 ≤ condPrevision π (expertGeEvent P X 0) X := (hTT X).1 0 hdef
      rw [condPrevision_apply] at hcond
      have hmul := (le_div_iff₀ hpos).mp hcond
      linarith
    have hsecond_nonpos : ∫ X in {X : W → ℝ |
        π ((expertLtEvent P X 0).indicator 1) ≠ 0 ∧ X ∈ desirableSet π},
        π ((expertLtEvent P X 0).indicator X) ∂μ ≤ 0 := by
      have hneg_nonneg : 0 ≤ ∫ X in {X : W → ℝ |
          π ((expertLtEvent P X 0).indicator 1) ≠ 0 ∧ X ∈ desirableSet π},
          -π ((expertLtEvent P X 0).indicator X) ∂μ := by
        refine setIntegral_nonneg (measurableSet_ltViolationDomain hπ' hP) fun X hX ↦ ?_
        have hdef : π ((expertLtEvent P X 0).indicator 1) ≠ 0 := hX.1
        have hpos : 0 < π ((expertLtEvent P X 0).indicator 1) :=
          lt_of_le_of_ne
            (hπ'.map_nonneg fun w ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) w) hdef.symm
        let S : Finset W := Finset.univ.filter fun w : W ↦ P w X < 0
        by_cases hS : S.Nonempty
        · let ε : ℝ := S.inf' hS fun w : W ↦ -P w X
          have hε_pos : 0 < ε := (Finset.lt_inf'_iff hS).mpr fun w hw ↦ by
            have hlt : P w X < 0 := (Finset.mem_filter.mp hw).2
            linarith
          have hev : expertLtEvent P X 0 = expertLeEvent P X (-ε) := by
            ext w
            simp only [mem_expertLtEvent, mem_expertLeEvent]
            constructor
            · intro hlt
              have hwS : w ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hlt⟩
              have hle : ε ≤ -P w X := Finset.inf'_le (fun w' : W ↦ -P w' X) hwS
              linarith
            · intro hle
              linarith
          have hdef_le : π ((expertLeEvent P X (-ε)).indicator 1) ≠ 0 := by
            simpa only [← hev] using hdef
          have hcond : condPrevision π (expertLeEvent P X (-ε)) X ≤ -ε := (hTT X).2 (-ε) hdef_le
          rw [← hev, condPrevision_apply] at hcond
          have hle_prod : π ((expertLtEvent P X 0).indicator X) ≤
              (-ε) * π ((expertLtEvent P X 0).indicator 1) :=
            (div_le_iff₀ hpos).mp hcond
          have hprod_nonpos : (-ε) * π ((expertLtEvent P X 0).indicator 1) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (by linarith) hpos.le
          linarith
        · exfalso
          apply hdef
          have hemp : expertLtEvent P X 0 = ∅ := by
            ext w
            simp only [mem_expertLtEvent, mem_empty_iff_false, iff_false, not_lt]
            by_contra hlt
            push Not at hlt
            exact hS ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hlt⟩⟩
          rw [hemp, Set.indicator_empty]
          exact hπ'.map_zero
      rw [integral_neg] at hneg_nonneg
      linarith
    linarith
  · intro hacc
    by_contra hnot
    obtain ⟨X, hdef, hneg⟩ := exists_zero_threshold_violation hπ' hP hnot
    let g : (W → ℝ) → ℝ := expectedInaccuracyDiffIntegrand π P
    have hg_meas : Measurable g := expectedInaccuracyDiffIntegrand_measurable hπ' hP
    have hg_bound : ∃ C > 0, ∀ Z : W → ℝ, |g Z| ≤ C * (1 + ∑ w : W, |Z w|) :=
      ⟨2, by norm_num, expectedInaccuracyDiffIntegrand_bound hπ'⟩
    by_cases hX_des : X ∈ desirableSet π
    · have hdenom_ge_pos : 0 < π ((expertGeEvent P X 0).indicator 1) :=
        lt_of_le_of_ne
          (hπ'.map_nonneg fun w ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) w) hdef.symm
      have hnum_ge_neg : π ((expertGeEvent P X 0).indicator X) < 0 := by
        rw [condPrevision_apply] at hneg
        have hmul := (div_lt_iff₀ hdenom_ge_pos).mp hneg
        linarith
      have hsplit : X = (expertGeEvent P X 0).indicator X + (expertLtEvent P X 0).indicator X := by
        ext w
        by_cases hw : 0 ≤ P w X
        · have h1 : w ∈ expertGeEvent P X 0 := hw
          have h2 : w ∉ expertLtEvent P X 0 := not_lt.mpr hw
          simp [h1, h2]
        · have h1 : w ∉ expertGeEvent P X 0 := hw
          have h2 : w ∈ expertLtEvent P X 0 := not_le.mp hw
          simp [h1, h2]
      have hsum_X : π X = π ((expertGeEvent P X 0).indicator X) +
          π ((expertLtEvent P X 0).indicator X) := by
        conv_lhs => rw [hsplit]
        exact hπ'.map_add _ _
      have hnum_lt_pos : 0 < π ((expertLtEvent P X 0).indicator X) := by
        have hπX : 0 ≤ π X := hX_des
        linarith
      have hdef_lt : π ((expertLtEvent P X 0).indicator 1) ≠ 0 := by
        intro hzero
        rcases hπ' with ⟨μ_π, hμ_π⟩
        rw [hμ_π, expOfPMF_apply] at hzero
        have hall := (Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦
          mul_nonneg ENNReal.toReal_nonneg
            (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) w)).mp hzero
        have hnum_zero : π ((expertLtEvent P X 0).indicator X) = 0 := by
          rw [hμ_π, expOfPMF_apply]
          refine Finset.sum_eq_zero fun w hw ↦ ?_
          have hw0 := hall w hw
          by_cases hmem : w ∈ expertLtEvent P X 0
          · simp only [hmem, Set.indicator_of_mem, mul_one] at hw0
            simp [hw0]
          · simp [hmem]
        linarith
      have hdenom_lt_pos : 0 < π ((expertLtEvent P X 0).indicator 1) :=
        lt_of_le_of_ne
          (hπ'.map_nonneg fun w ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) w) hdef_lt.symm
      have hpos_lt : 0 < condPrevision π (expertLtEvent P X 0) X := by
        rw [condPrevision_apply]
        exact div_pos hnum_lt_pos hdenom_lt_pos
      obtain ⟨Y, hY_open, hY_ne, _, hY_des, hY_πpos, hY_viol, hY_Pne⟩ :=
        open_violation_set_inside_desirable hπ' hP hX_des hdef_lt hpos_lt
      have hg_pos : ∀ Z ∈ Y ∪ -Y, 0 < g Z := by
        intro Z hZ
        by_cases hy : Z ∈ Y
        · obtain ⟨hdef_y, hpos_y⟩ := hY_viol Z hy
          have hden : 0 < π ((expertLtEvent P Z 0).indicator 1) :=
            lt_of_le_of_ne
              (hπ'.map_nonneg fun w ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) w) hdef_y.symm
          have hnum : 0 < π ((expertLtEvent P Z 0).indicator Z) := by
            rw [condPrevision_apply] at hpos_y
            have hmul := (lt_div_iff₀ hden).mp hpos_y
            linarith
          have hZ_des : Z ∈ desirableSet π := hY_des hy
          dsimp [g, expectedInaccuracyDiffIntegrand]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd hZ_des h.2),
            ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hdef_y, hZ_des⟩ h)]
          linarith
        · have hnegy : Z ∈ -Y := hZ.resolve_left hy
          simp only [Set.mem_neg] at hnegy
          obtain ⟨hdef_y, hpos_y⟩ := hY_viol (-Z) hnegy
          have hden_y : 0 < π ((expertLtEvent P (-Z) 0).indicator 1) :=
            lt_of_le_of_ne
              (hπ'.map_nonneg fun w ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) w) hdef_y.symm
          have hnum_y : 0 < π ((expertLtEvent P (-Z) 0).indicator (-Z)) := by
            rw [condPrevision_apply] at hpos_y
            have hmul := (lt_div_iff₀ hden_y).mp hpos_y
            linarith
          have hZ_not_des : Z ∉ desirableSet π := by
            have hneg_pos : 0 < π (-Z) := hY_πpos (-Z) hnegy
            rw [hπ'.map_neg] at hneg_pos
            simp only [mem_desirableSet, not_le]
            linarith
          have hev_neg : expertGeEvent P Z 0 = expertLtEvent P (-Z) 0 := by
            ext w
            simp only [mem_expertGeEvent, mem_expertLtEvent, (hP w).map_neg]
            have hne : P w (-Z) ≠ 0 := hY_Pne (-Z) hnegy w
            rw [(hP w).map_neg] at hne
            rcases lt_or_gt_of_ne hne with hlt | hgt <;>
              (constructor <;> intro h <;> linarith)
          have hind_neg : (expertGeEvent P Z 0).indicator Z =
              -((expertLtEvent P (-Z) 0).indicator (-Z)) := by
            rw [hev_neg]
            ext w
            by_cases hw : w ∈ expertLtEvent P (-Z) 0 <;> simp [hw]
          have hdef_Z : π ((expertGeEvent P Z 0).indicator 1) ≠ 0 := by
            simpa only [hev_neg] using hdef_y
          have hnum_Z : π ((expertGeEvent P Z 0).indicator Z) < 0 := by
            rw [hind_neg, hπ'.map_neg]
            linarith
          dsimp [g, expectedInaccuracyDiffIntegrand]
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hdef_Z, hZ_not_des⟩ h),
            ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hZ_not_des)]
          linarith
      obtain ⟨μ, hμ, hpos_int⟩ :=
        exists_globalInaccuracyMeasure_concentrated hY_open hY_ne hg_meas hg_bound hg_pos
      have hle := hacc μ hμ
      rw [integral_expectedInaccuracyDiffIntegrand_eq hπ' hP hμ] at hle
      linarith
    · obtain ⟨Y, hY_open, hY_ne, _, hY_not_des, hY_viol, hY_Pne⟩ :=
        open_violation_set_outside_desirable hπ' hP hX_des hdef hneg
      have hg_pos : ∀ Z ∈ Y ∪ -Y, 0 < g Z := by
        intro Z hZ
        by_cases hy : Z ∈ Y
        · obtain ⟨hdef_y, hneg_y⟩ := hY_viol Z hy
          have hden : 0 < π ((expertGeEvent P Z 0).indicator 1) :=
            lt_of_le_of_ne
              (hπ'.map_nonneg fun w ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) w) hdef_y.symm
          have hnum : π ((expertGeEvent P Z 0).indicator Z) < 0 := by
            rw [condPrevision_apply] at hneg_y
            have hmul := (div_lt_iff₀ hden).mp hneg_y
            linarith
          have hZ_not_des : Z ∉ desirableSet π := hY_not_des hy
          dsimp [g, expectedInaccuracyDiffIntegrand]
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hdef_y, hZ_not_des⟩ h),
            ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hZ_not_des)]
          linarith
        · have hnegy : Z ∈ -Y := hZ.resolve_left hy
          simp only [Set.mem_neg] at hnegy
          obtain ⟨hdef_y, hneg_y⟩ := hY_viol (-Z) hnegy
          have hden_y : 0 < π ((expertGeEvent P (-Z) 0).indicator 1) :=
            lt_of_le_of_ne
              (hπ'.map_nonneg fun w ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) w) hdef_y.symm
          have hnum_y : π ((expertGeEvent P (-Z) 0).indicator (-Z)) < 0 := by
            rw [condPrevision_apply] at hneg_y
            have hmul := (div_lt_iff₀ hden_y).mp hneg_y
            linarith
          have hnegZ_not_des : -Z ∉ desirableSet π := hY_not_des hnegy
          have hZ_des : Z ∈ desirableSet π := by
            have hneg_lt : π (-Z) < 0 := not_le.mp hnegZ_not_des
            rw [hπ'.map_neg] at hneg_lt
            simp only [mem_desirableSet]
            linarith
          have hev_neg : expertLtEvent P Z 0 = expertGeEvent P (-Z) 0 := by
            ext w
            simp only [mem_expertLtEvent, mem_expertGeEvent, (hP w).map_neg]
            have hne : P w (-Z) ≠ 0 := hY_Pne (-Z) hnegy w
            rw [(hP w).map_neg] at hne
            rcases lt_or_gt_of_ne hne with hlt | hgt <;>
              (constructor <;> intro h <;> linarith)
          have hind_neg : (expertLtEvent P Z 0).indicator Z =
              -((expertGeEvent P (-Z) 0).indicator (-Z)) := by
            rw [hev_neg]
            ext w
            by_cases hw : w ∈ expertGeEvent P (-Z) 0 <;> simp [hw]
          have hdef_Z : π ((expertLtEvent P Z 0).indicator 1) ≠ 0 := by
            simpa only [hev_neg] using hdef_y
          have hnum_Z : 0 < π ((expertLtEvent P Z 0).indicator Z) := by
            rw [hind_neg, hπ'.map_neg]
            linarith
          dsimp [g, expectedInaccuracyDiffIntegrand]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd hZ_des h.2),
            ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hdef_Z, hZ_des⟩ h)]
          linarith
      obtain ⟨μ, hμ, hpos_int⟩ :=
        exists_globalInaccuracyMeasure_concentrated hY_open hY_ne hg_meas hg_bound hg_pos
      have hle := hacc μ hμ
      rw [integral_expectedInaccuracyDiffIntegrand_eq hπ' hP hμ] at hle
      linarith

end PropositionTwo

end Papers.arxiv_2304_11166
