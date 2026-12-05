module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michele Caprio, Teddy Seidenfeld,
   "Constriction for sets of probabilities", arXiv:2301.05655, https://arxiv.org/abs/2301.05655.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import PaperLib.Probability.SublinearExpectation.Capacity
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.MeasureTheory.Measure.AddContent
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.ConditionalProbability

/-!
# Credal Envelopes, Uniform Constriction/Dilation, Generalized Bayes' Envelopes, and Convex Hulls

This module formalizes the core definitions and credal envelope API from Section 1
(`arXiv:2301.05655`) inside `namespace Papers.arxiv_2301_05655` under standard
Lean axioms:

1. **Credal probability envelopes on `ProbabilityMeasure Ω`**: `measureSet`, `credalLowerProb`,
   `credalUpperProb`, `probValues`, monotonicity, `[0, 1]` bounds, complement conjugacy,
   nontriviality and singleton characterizations, and attainment on closed value sets.
2. **Uniform constriction and dilation**: `StrictConstricts`, `WeakConstricts`, `StrictDilates`,
   their credal (`StrictConstrictsCredal`, `WeakConstrictsCredal`, `StrictDilatesCredal`) and
   precise (`StrictConstrictsPrecise`, `WeakConstrictsPrecise`) specializations, and reversal
   equivalence with dilation (`strictConstricts_swap_iff_strictDilates`).
3. **Generalized Bayes' updating envelopes**: `bayesCondSet`, `bayesLowerProb`, `bayesUpperProb`,
   `bayesCondValues`, real-valued ratio formula `cond_measureReal_eq_div`, bounds, and complement
   conjugacy.
4. **Finite convex combinations and convex hulls of credal sets**: `convexCombProbMeasure`,
   `credalConvexHull`, and envelope invariance under convex hulls.
5. **Belief bodies**: `BeliefBody`, `BeliefBody.rulesOut`, `BeliefBody.rulesOut_def`,
   `BeliefBody.rulesOut_iff`, and `BeliefBody.not_rulesOut_iff`.

## Main declarations

* `Papers.arxiv_2301_05655.measureSet`,
  `Papers.arxiv_2301_05655.credalLowerProb`,
  `Papers.arxiv_2301_05655.credalUpperProb`,
  `Papers.arxiv_2301_05655.probValues`,
  `Papers.arxiv_2301_05655.credalUpperProb_eq_one_sub_credalLowerProb_compl`,
  `Papers.arxiv_2301_05655.credalLowerProb_eq_one_sub_credalUpperProb_compl`,
  `Papers.arxiv_2301_05655.credalLowerProb_lt_credalUpperProb_iff_nontrivial`,
  `Papers.arxiv_2301_05655.exists_eq_singleton_of_credalLowerProb_eq_credalUpperProb`,
  `Papers.arxiv_2301_05655.exists_mem_eq_credalLowerProb_of_isClosed`,
  `Papers.arxiv_2301_05655.exists_mem_eq_credalUpperProb_of_isClosed`.
* `Papers.arxiv_2301_05655.StrictConstricts`,
  `Papers.arxiv_2301_05655.WeakConstricts`,
  `Papers.arxiv_2301_05655.StrictDilates`,
  `Papers.arxiv_2301_05655.StrictConstrictsCredal`,
  `Papers.arxiv_2301_05655.WeakConstrictsCredal`,
  `Papers.arxiv_2301_05655.StrictDilatesCredal`,
  `Papers.arxiv_2301_05655.StrictConstrictsPrecise`,
  `Papers.arxiv_2301_05655.WeakConstrictsPrecise`,
  `Papers.arxiv_2301_05655.strictConstricts_swap_iff_strictDilates`.
* `Papers.arxiv_2301_05655.bayesCondSet`,
  `Papers.arxiv_2301_05655.bayesLowerProb`,
  `Papers.arxiv_2301_05655.bayesUpperProb`,
  `Papers.arxiv_2301_05655.bayesCondValues`,
  `Papers.arxiv_2301_05655.cond_measureReal_eq_div`.
* `Papers.arxiv_2301_05655.convexCombProbMeasure`,
  `Papers.arxiv_2301_05655.credalConvexHull`,
  `Papers.arxiv_2301_05655.probValues_credalConvexHull`,
  `Papers.arxiv_2301_05655.credalLowerProb_credalConvexHull`,
  `Papers.arxiv_2301_05655.credalUpperProb_credalConvexHull`.
* `Papers.arxiv_2301_05655.BeliefBody`,
  `Papers.arxiv_2301_05655.BeliefBody.rulesOut`,
  `Papers.arxiv_2301_05655.BeliefBody.rulesOut_def`,
  `Papers.arxiv_2301_05655.BeliefBody.rulesOut_iff`,
  `Papers.arxiv_2301_05655.BeliefBody.not_rulesOut_iff`.

## Source correspondence

Corresponds to Section 1 (`\label{intro}`, lines 148–186) and Section 4.2.1 (`\label{levi}`,
lines 649–655) of `main.tex` (`arXiv:2301.05655`):

* Credal lower and upper probabilities, conjugacy, and singleton characterization (lines 149–153):
  `measureSet`, `credalLowerProb`, `credalUpperProb`, `probValues`,
  `credalUpperProb_eq_one_sub_credalLowerProb_compl`,
  `credalLowerProb_eq_one_sub_credalUpperProb_compl`,
  `credalLowerProb_lt_credalUpperProb_iff_nontrivial`,
  `exists_eq_singleton_of_credalLowerProb_eq_credalUpperProb`,
  `exists_mem_eq_credalLowerProb_of_isClosed`, `exists_mem_eq_credalUpperProb_of_isClosed`.
* Definition 1 (`\label{contr_def}`, lines 161–164): `StrictConstricts`, `WeakConstricts`,
  `StrictDilates`, `StrictConstrictsCredal`, `WeakConstrictsCredal`, `StrictDilatesCredal`,
  `StrictConstrictsPrecise`, `WeakConstrictsPrecise`, `StrictConstricts.weakConstricts`,
  `StrictConstrictsCredal.weakConstrictsCredal`, `StrictConstrictsPrecise.weakConstrictsPrecise`,
  `strictConstricts_swap_iff_strictDilates`.
* Generalized Bayes' updating envelopes (lines 178–186):
  `bayesCondSet`, `bayesLowerProb`, `bayesUpperProb`, `bayesCondValues`, `cond_measureReal_eq_div`,
  `bayesUpperProb_eq_one_sub_bayesLowerProb_compl`,
  `bayesLowerProb_eq_one_sub_bayesUpperProb_compl`.
* Belief bodies (`\label{levi}`, lines 649–655):
  `BeliefBody`, `BeliefBody.rulesOut`, `BeliefBody.rulesOut_def`, `BeliefBody.rulesOut_iff`,
  `BeliefBody.not_rulesOut_iff`.

## Formalization Notes

None in this foundational definitions module.
-/

public section

namespace Papers.arxiv_2301_05655

open MeasureTheory Set
open scoped ENNReal Function NNReal ProbabilityTheory

/-! ### 1. Credal probability envelopes on `ProbabilityMeasure Ω` -/

section CredalEnvelopes
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Underlying set of countably additive measures `(P : Measure Ω)` associated with a set of
probability measures `𝓟 : Set (ProbabilityMeasure Ω)`. -/
def measureSet (𝓟 : Set (ProbabilityMeasure Ω)) : Set (Measure Ω) :=
  Subtype.val '' 𝓟
/-- Definitional unfolding of `measureSet`. -/
theorem measureSet_def (𝓟 : Set (ProbabilityMeasure Ω)) :
    measureSet 𝓟 = Subtype.val '' 𝓟 := by rfl
@[simp, grind =] theorem mem_measureSet_iff {𝓟 : Set (ProbabilityMeasure Ω)} {μ : Measure Ω} :
    μ ∈ measureSet 𝓟 ↔ ∃ P ∈ 𝓟, (P : Measure Ω) = μ := by
  rw [measureSet_def]; exact Set.mem_image Subtype.val 𝓟 μ
@[simp] theorem measureSet_nonempty {𝓟 : Set (ProbabilityMeasure Ω)} :
    (measureSet 𝓟).Nonempty ↔ 𝓟.Nonempty := by
  rw [measureSet_def]; exact Set.image_nonempty
/-- Every measure belonging to `measureSet 𝓟` is a probability measure. -/
theorem isProbabilityMeasure_of_mem_measureSet {𝓟 : Set (ProbabilityMeasure Ω)} {μ : Measure Ω}
    (hμ : μ ∈ measureSet 𝓟) : IsProbabilityMeasure μ := by
  rcases mem_measureSet_iff.mp hμ with ⟨P, _, rfl⟩; infer_instance
@[simp] theorem measureSet_singleton (P : ProbabilityMeasure Ω) :
    measureSet {P} = {(P : Measure Ω)} := by
  rw [measureSet_def]; exact Set.image_singleton
@[simp] theorem measureSet_empty :
    measureSet (∅ : Set (ProbabilityMeasure Ω)) = ∅ := by
  rw [measureSet_def]; exact Set.image_empty Subtype.val
/-- Inclusion monotonicity of `measureSet`. -/
theorem measureSet_mono {𝓟₁ 𝓟₂ : Set (ProbabilityMeasure Ω)} (h : 𝓟₁ ⊆ 𝓟₂) :
    measureSet 𝓟₁ ⊆ measureSet 𝓟₂ := by
  rw [measureSet_def, measureSet_def]; exact Set.image_mono h

/-- **Lower probability** `inf_{P ∈ 𝓟} P(A)` of an event `A` across `𝓟`. -/
noncomputable def credalLowerProb (𝓟 : Set (ProbabilityMeasure Ω)) (A : Set Ω) : ℝ :=
  ProbabilityTheory.lowerProb (measureSet 𝓟) A
/-- Definitional unfolding of `credalLowerProb`. -/
theorem credalLowerProb_def (𝓟 : Set (ProbabilityMeasure Ω)) (A : Set Ω) :
    credalLowerProb 𝓟 A = ProbabilityTheory.lowerProb (measureSet 𝓟) A := by rfl

/-- **Upper probability** `sup_{P ∈ 𝓟} P(A)` of an event `A` across `𝓟`. -/
noncomputable def credalUpperProb (𝓟 : Set (ProbabilityMeasure Ω)) (A : Set Ω) : ℝ :=
  ProbabilityTheory.upperProb (measureSet 𝓟) A
/-- Definitional unfolding of `credalUpperProb`. -/
theorem credalUpperProb_def (𝓟 : Set (ProbabilityMeasure Ω)) (A : Set Ω) :
    credalUpperProb 𝓟 A = ProbabilityTheory.upperProb (measureSet 𝓟) A := by rfl

/-- Set of real probabilities `{P.real A | P ∈ 𝓟}` assigned to event `A` across `𝓟`. -/
noncomputable def probValues (𝓟 : Set (ProbabilityMeasure Ω)) (A : Set Ω) : Set ℝ :=
  (fun P : ProbabilityMeasure Ω ↦ (P : Measure Ω).real A) '' 𝓟
/-- Definitional unfolding of `probValues`. -/
theorem probValues_def (𝓟 : Set (ProbabilityMeasure Ω)) (A : Set Ω) :
    probValues 𝓟 A = (fun P : ProbabilityMeasure Ω ↦ (P : Measure Ω).real A) '' 𝓟 := by rfl
@[simp, grind =] theorem mem_probValues_iff {𝓟 : Set (ProbabilityMeasure Ω)} {A : Set Ω} {r : ℝ} :
    r ∈ probValues 𝓟 A ↔ ∃ P ∈ 𝓟, (P : Measure Ω).real A = r := by
  simp [probValues_def]
@[simp] theorem probValues_nonempty {𝓟 : Set (ProbabilityMeasure Ω)} {A : Set Ω} :
    (probValues 𝓟 A).Nonempty ↔ 𝓟.Nonempty := by
  rw [probValues_def]; exact Set.image_nonempty
@[simp] theorem probValues_singleton (P : ProbabilityMeasure Ω) (A : Set Ω) :
    probValues {P} A = {(P : Measure Ω).real A} := by
  simp [probValues_def]
@[simp] theorem probValues_empty (A : Set Ω) :
    probValues (∅ : Set (ProbabilityMeasure Ω)) A = ∅ := by
  simp [probValues_def]

/-- `credalLowerProb 𝓟 A` equals the infimum of `probValues 𝓟 A`. -/
@[grind =] theorem credalLowerProb_eq_sInf_probValues (𝓟 : Set (ProbabilityMeasure Ω)) (A : Set Ω) :
    credalLowerProb 𝓟 A = sInf (probValues 𝓟 A) := by
  rw [credalLowerProb_def, ProbabilityTheory.lowerProb_apply]; congr 1; ext r
  simp [mem_measureSet_iff, mem_probValues_iff]
/-- `credalUpperProb 𝓟 A` equals the supremum of `probValues 𝓟 A`. -/
@[grind =] theorem credalUpperProb_eq_sSup_probValues (𝓟 : Set (ProbabilityMeasure Ω)) (A : Set Ω) :
    credalUpperProb 𝓟 A = sSup (probValues 𝓟 A) := by
  rw [credalUpperProb_def, ProbabilityTheory.upperProb_apply]; congr 1; ext r
  simp [mem_measureSet_iff, mem_probValues_iff]

@[simp] theorem credalLowerProb_singleton (P : ProbabilityMeasure Ω) (A : Set Ω) :
    credalLowerProb {P} A = (P : Measure Ω).real A := by
  rw [credalLowerProb_def, measureSet_singleton, ProbabilityTheory.lowerProb_singleton]
@[simp] theorem credalUpperProb_singleton (P : ProbabilityMeasure Ω) (A : Set Ω) :
    credalUpperProb {P} A = (P : Measure Ω).real A := by
  rw [credalUpperProb_def, measureSet_singleton, ProbabilityTheory.upperProb_singleton]
@[simp] theorem credalLowerProb_empty_event (𝓟 : Set (ProbabilityMeasure Ω)) :
    credalLowerProb 𝓟 ∅ = 0 := by
  rw [credalLowerProb_def, ProbabilityTheory.lowerProb_empty]
@[simp] theorem credalUpperProb_empty_event (𝓟 : Set (ProbabilityMeasure Ω)) :
    credalUpperProb 𝓟 ∅ = 0 := by
  rw [credalUpperProb_def, ProbabilityTheory.upperProb_empty]

/-- On a nonempty credal set `𝓟`, the lower probability of `Set.univ` is `1`. -/
theorem credalLowerProb_univ {𝓟 : Set (ProbabilityMeasure Ω)} (h𝓟 : 𝓟.Nonempty) :
    credalLowerProb 𝓟 Set.univ = 1 := by
  rw [credalLowerProb_def]
  exact ProbabilityTheory.lowerProb_univ (measureSet_nonempty.mpr h𝓟)
    fun _ ↦ isProbabilityMeasure_of_mem_measureSet
/-- On a nonempty credal set `𝓟`, the upper probability of `Set.univ` is `1`. -/
theorem credalUpperProb_univ {𝓟 : Set (ProbabilityMeasure Ω)} (h𝓟 : 𝓟.Nonempty) :
    credalUpperProb 𝓟 Set.univ = 1 := by
  rw [credalUpperProb_def]
  exact ProbabilityTheory.upperProb_univ (measureSet_nonempty.mpr h𝓟)
    fun _ ↦ isProbabilityMeasure_of_mem_measureSet

/-- All event probabilities in `probValues 𝓟 A` lie in `[0, 1]`. -/
theorem probValues_subset_Icc (𝓟 : Set (ProbabilityMeasure Ω)) (A : Set Ω) :
    probValues 𝓟 A ⊆ Set.Icc 0 1 := by
  rw [probValues_def]; rintro _ ⟨P, _, rfl⟩
  exact ⟨measureReal_nonneg, (measureReal_mono (Set.subset_univ A)).trans_eq probReal_univ⟩
/-- `probValues 𝓟 A` is bounded below. -/
theorem bddBelow_probValues (𝓟 : Set (ProbabilityMeasure Ω)) (A : Set Ω) :
    BddBelow (probValues 𝓟 A) :=
  bddBelow_Icc.mono (probValues_subset_Icc 𝓟 A)
/-- `probValues 𝓟 A` is bounded above. -/
theorem bddAbove_probValues (𝓟 : Set (ProbabilityMeasure Ω)) (A : Set Ω) :
    BddAbove (probValues 𝓟 A) :=
  bddAbove_Icc.mono (probValues_subset_Icc 𝓟 A)

/-- Lower probability is nonnegative for every `𝓟` and `A`. -/
theorem credalLowerProb_nonneg (𝓟 : Set (ProbabilityMeasure Ω)) (A : Set Ω) :
    0 ≤ credalLowerProb 𝓟 A := by
  rw [credalLowerProb_def]; exact ProbabilityTheory.lowerProb_nonneg (measureSet 𝓟) A
/-- Every `P ∈ 𝓟` satisfies `credalLowerProb 𝓟 A ≤ (P : Measure Ω).real A`. -/
theorem credalLowerProb_le_of_mem {𝓟 : Set (ProbabilityMeasure Ω)} {P : ProbabilityMeasure Ω}
    (hP : P ∈ 𝓟) (A : Set Ω) : credalLowerProb 𝓟 A ≤ (P : Measure Ω).real A := by
  rw [credalLowerProb_def]
  exact ProbabilityTheory.lowerProb_le_of_mem (mem_measureSet_iff.mpr ⟨P, hP, rfl⟩) A
/-- Every `P ∈ 𝓟` satisfies `(P : Measure Ω).real A ≤ credalUpperProb 𝓟 A`. -/
theorem le_credalUpperProb_of_mem {𝓟 : Set (ProbabilityMeasure Ω)} {P : ProbabilityMeasure Ω}
    (hP : P ∈ 𝓟) (A : Set Ω) : (P : Measure Ω).real A ≤ credalUpperProb 𝓟 A := by
  rw [credalUpperProb_def]
  exact ProbabilityTheory.le_upperProb_of_mem (fun _ ↦ isProbabilityMeasure_of_mem_measureSet)
    (mem_measureSet_iff.mpr ⟨P, hP, rfl⟩) A
/-- On a nonempty credal set `𝓟`, `credalLowerProb 𝓟 A ≤ credalUpperProb 𝓟 A`. -/
theorem credalLowerProb_le_credalUpperProb {𝓟 : Set (ProbabilityMeasure Ω)} (h𝓟 : 𝓟.Nonempty)
    (A : Set Ω) : credalLowerProb 𝓟 A ≤ credalUpperProb 𝓟 A := by
  rw [credalLowerProb_def, credalUpperProb_def]
  exact ProbabilityTheory.lowerProb_le_upperProb (measureSet_nonempty.mpr h𝓟)
    (fun _ ↦ isProbabilityMeasure_of_mem_measureSet) A
/-- On a nonempty credal set `𝓟`, `0 ≤ credalUpperProb 𝓟 A`. -/
theorem credalUpperProb_nonneg {𝓟 : Set (ProbabilityMeasure Ω)} (h𝓟 : 𝓟.Nonempty) (A : Set Ω) :
    0 ≤ credalUpperProb 𝓟 A :=
  (credalLowerProb_nonneg 𝓟 A).trans (credalLowerProb_le_credalUpperProb h𝓟 A)
/-- On a nonempty credal set `𝓟`, `credalUpperProb 𝓟 A ≤ 1`. -/
theorem credalUpperProb_le_one {𝓟 : Set (ProbabilityMeasure Ω)} (h𝓟 : 𝓟.Nonempty) (A : Set Ω) :
    credalUpperProb 𝓟 A ≤ 1 := by
  rw [credalUpperProb_def]
  exact ProbabilityTheory.upperProb_le_one (measureSet_nonempty.mpr h𝓟)
    (fun _ ↦ isProbabilityMeasure_of_mem_measureSet) A
/-- On a nonempty credal set `𝓟`, `credalLowerProb 𝓟 A ≤ 1`. -/
theorem credalLowerProb_le_one {𝓟 : Set (ProbabilityMeasure Ω)} (h𝓟 : 𝓟.Nonempty) (A : Set Ω) :
    credalLowerProb 𝓟 A ≤ 1 :=
  (credalLowerProb_le_credalUpperProb h𝓟 A).trans (credalUpperProb_le_one h𝓟 A)

/-- Enlarging `𝓟₁ ⊆ 𝓟₂` increases `credalUpperProb`. -/
theorem credalUpperProb_mono_credal {𝓟₁ 𝓟₂ : Set (ProbabilityMeasure Ω)} (h𝓟₁ : 𝓟₁.Nonempty)
    (hsub : 𝓟₁ ⊆ 𝓟₂) (A : Set Ω) : credalUpperProb 𝓟₁ A ≤ credalUpperProb 𝓟₂ A := by
  rw [credalUpperProb_def, credalUpperProb_def]
  exact ProbabilityTheory.upperProb_mono_credal (measureSet_nonempty.mpr h𝓟₁)
    (fun _ ↦ isProbabilityMeasure_of_mem_measureSet) (measureSet_mono hsub) A
/-- Enlarging `𝓟₁ ⊆ 𝓟₂` decreases `credalLowerProb`. -/
theorem credalLowerProb_anti_credal {𝓟₁ 𝓟₂ : Set (ProbabilityMeasure Ω)} (h𝓟₁ : 𝓟₁.Nonempty)
    (hsub : 𝓟₁ ⊆ 𝓟₂) (A : Set Ω) : credalLowerProb 𝓟₂ A ≤ credalLowerProb 𝓟₁ A := by
  rw [credalLowerProb_def, credalLowerProb_def]
  exact ProbabilityTheory.lowerProb_anti_credal (measureSet_nonempty.mpr h𝓟₁)
    (measureSet_mono hsub) A
/-- Event monotonicity of `credalLowerProb` on a nonempty credal set `𝓟`. -/
theorem credalLowerProb_mono_set {𝓟 : Set (ProbabilityMeasure Ω)} (h𝓟 : 𝓟.Nonempty)
    {A B : Set Ω} (hAB : A ⊆ B) : credalLowerProb 𝓟 A ≤ credalLowerProb 𝓟 B := by
  rw [credalLowerProb_def, credalLowerProb_def]
  exact ProbabilityTheory.lowerProb_mono_set (measureSet_nonempty.mpr h𝓟)
    (fun _ ↦ isProbabilityMeasure_of_mem_measureSet) hAB
/-- Event monotonicity of `credalUpperProb` on a nonempty credal set `𝓟`. -/
theorem credalUpperProb_mono_set {𝓟 : Set (ProbabilityMeasure Ω)} (h𝓟 : 𝓟.Nonempty)
    {A B : Set Ω} (hAB : A ⊆ B) : credalUpperProb 𝓟 A ≤ credalUpperProb 𝓟 B := by
  rw [credalUpperProb_def, credalUpperProb_def]
  exact ProbabilityTheory.upperProb_mono_set (measureSet_nonempty.mpr h𝓟)
    (fun _ ↦ isProbabilityMeasure_of_mem_measureSet) hAB

/-- **Complement conjugacy (`credalUpperProb` from `credalLowerProb`)**: for a nonempty credal set
`𝓟` and measurable event `A`, `credalUpperProb 𝓟 A = 1 - credalLowerProb 𝓟 Aᶜ`. -/
theorem credalUpperProb_eq_one_sub_credalLowerProb_compl {𝓟 : Set (ProbabilityMeasure Ω)}
    (h𝓟 : 𝓟.Nonempty) {A : Set Ω} (hA : MeasurableSet A) :
    credalUpperProb 𝓟 A = 1 - credalLowerProb 𝓟 Aᶜ := by
  rw [credalUpperProb_def, credalLowerProb_def]
  exact ProbabilityTheory.upperProb_eq_one_sub_lowerProb_compl (measureSet_nonempty.mpr h𝓟)
    (fun _ ↦ isProbabilityMeasure_of_mem_measureSet) hA
/-- **Complement conjugacy (`credalLowerProb` from `credalUpperProb`)**: for a nonempty credal set
`𝓟` and measurable event `A`, `credalLowerProb 𝓟 A = 1 - credalUpperProb 𝓟 Aᶜ`. -/
theorem credalLowerProb_eq_one_sub_credalUpperProb_compl {𝓟 : Set (ProbabilityMeasure Ω)}
    (h𝓟 : 𝓟.Nonempty) {A : Set Ω} (hA : MeasurableSet A) :
    credalLowerProb 𝓟 A = 1 - credalUpperProb 𝓟 Aᶜ := by
  rw [credalLowerProb_def, credalUpperProb_def]
  exact ProbabilityTheory.lowerProb_eq_one_sub_upperProb_compl (measureSet_nonempty.mpr h𝓟)
    (fun _ ↦ isProbabilityMeasure_of_mem_measureSet) hA

/-- On a nonempty credal set `𝓟`, strict separation `credalLowerProb 𝓟 A < credalUpperProb 𝓟 A`
holds iff the probability value set `probValues 𝓟 A` has at least two distinct elements. -/
theorem credalLowerProb_lt_credalUpperProb_iff_nontrivial {𝓟 : Set (ProbabilityMeasure Ω)}
    (h𝓟 : 𝓟.Nonempty) {A : Set Ω} :
    credalLowerProb 𝓟 A < credalUpperProb 𝓟 A ↔ (probValues 𝓟 A).Nontrivial := by
  constructor
  · intro hlt
    by_contra hnot
    rw [Set.not_nontrivial_iff] at hnot
    obtain ⟨r, hr⟩ := (probValues_nonempty.mpr h𝓟).exists_eq_singleton_or_nontrivial.resolve_right
      (fun hnt ↦ hnot.not_nontrivial hnt)
    rw [credalLowerProb_eq_sInf_probValues, credalUpperProb_eq_sSup_probValues, hr, csInf_singleton,
      csSup_singleton] at hlt
    exact lt_irrefl r hlt
  · rintro ⟨x, hx, y, hy, hxy⟩
    rw [credalLowerProb_eq_sInf_probValues, credalUpperProb_eq_sSup_probValues]
    rcases lt_trichotomy x y with hlt | rfl | hgt
    · exact (csInf_le (bddBelow_probValues 𝓟 A) hx).trans_lt
        (hlt.trans_le (le_csSup (bddAbove_probValues 𝓟 A) hy))
    · exact absurd rfl hxy
    · exact (csInf_le (bddBelow_probValues 𝓟 A) hy).trans_lt
        (hgt.trans_le (le_csSup (bddAbove_probValues 𝓟 A) hx))

/-- If `credalLowerProb 𝓟 A = credalUpperProb 𝓟 A` for every measurable event `A` on a nonempty
credal set `𝓟`, then `𝓟` is a singleton `{P}`. -/
theorem exists_eq_singleton_of_credalLowerProb_eq_credalUpperProb
    {𝓟 : Set (ProbabilityMeasure Ω)} (h𝓟 : 𝓟.Nonempty)
    (heq : ∀ A, MeasurableSet A → credalLowerProb 𝓟 A = credalUpperProb 𝓟 A) :
    ∃ P : ProbabilityMeasure Ω, 𝓟 = {P} := by
  obtain ⟨P, hP⟩ := h𝓟
  refine ⟨P, Set.eq_singleton_iff_unique_mem.mpr ⟨hP, fun Q hQ ↦ ?_⟩⟩
  apply ProbabilityMeasure.eq_of_forall_toMeasure_apply_eq
  intro A hA
  have hreal : (Q : Measure Ω).real A = (P : Measure Ω).real A := by
    linarith [credalLowerProb_le_of_mem hQ A, le_credalUpperProb_of_mem hQ A,
      credalLowerProb_le_of_mem hP A, le_credalUpperProb_of_mem hP A, heq A hA]
  rwa [measureReal_def, measureReal_def,
    ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)] at hreal

/-- If `𝓟` is nonempty and `probValues 𝓟 A` is closed in `ℝ`, some `P ∈ 𝓟` attains
`credalLowerProb 𝓟 A`. -/
theorem exists_mem_eq_credalLowerProb_of_isClosed {𝓟 : Set (ProbabilityMeasure Ω)}
    (h𝓟 : 𝓟.Nonempty) {A : Set Ω} (hcl : IsClosed (probValues 𝓟 A)) :
    ∃ P ∈ 𝓟, (P : Measure Ω).real A = credalLowerProb 𝓟 A := by
  rw [credalLowerProb_eq_sInf_probValues, ← mem_probValues_iff]
  exact hcl.csInf_mem (probValues_nonempty.mpr h𝓟) (bddBelow_probValues 𝓟 A)
/-- If `𝓟` is nonempty and `probValues 𝓟 A` is closed in `ℝ`, some `P ∈ 𝓟` attains
`credalUpperProb 𝓟 A`. -/
theorem exists_mem_eq_credalUpperProb_of_isClosed {𝓟 : Set (ProbabilityMeasure Ω)}
    (h𝓟 : 𝓟.Nonempty) {A : Set Ω} (hcl : IsClosed (probValues 𝓟 A)) :
    ∃ P ∈ 𝓟, (P : Measure Ω).real A = credalUpperProb 𝓟 A := by
  rw [credalUpperProb_eq_sSup_probValues, ← mem_probValues_iff]
  exact hcl.csSup_mem (probValues_nonempty.mpr h𝓟) (bddAbove_probValues 𝓟 A)

end CredalEnvelopes

/-! ### 2. Uniform constriction and dilation -/

section AbstractConstriction
variable {Ω : Type*}

/-- **Strict uniform constriction** of event `A` from prior lower/upper bounds `(L, U)` to revised
lower/upper bounds `(L', U')`: `L A < L' A` and `U' A < U A`. -/
def StrictConstricts (L U L' U' : Set Ω → ℝ) (A : Set Ω) : Prop :=
  L A < L' A ∧ U' A < U A
/-- Definitional unfolding of `StrictConstricts`. -/
theorem strictConstricts_def (L U L' U' : Set Ω → ℝ) (A : Set Ω) :
    StrictConstricts L U L' U' A = (L A < L' A ∧ U' A < U A) := by rfl
@[simp, grind =] theorem strictConstricts_iff {L U L' U' : Set Ω → ℝ} {A : Set Ω} :
    StrictConstricts L U L' U' A ↔ L A < L' A ∧ U' A < U A := by rfl

/-- **Weak uniform constriction** of event `A` from `(L, U)` to `(L', U')`: both bounds move
inward weakly and at least one moves strictly inward. -/
def WeakConstricts (L U L' U' : Set Ω → ℝ) (A : Set Ω) : Prop :=
  (L A < L' A ∧ U' A ≤ U A) ∨ (L A ≤ L' A ∧ U' A < U A)
/-- Definitional unfolding of `WeakConstricts`. -/
theorem weakConstricts_def (L U L' U' : Set Ω → ℝ) (A : Set Ω) :
    WeakConstricts L U L' U' A = ((L A < L' A ∧ U' A ≤ U A) ∨ (L A ≤ L' A ∧ U' A < U A)) := by
  rfl
@[simp, grind =] theorem weakConstricts_iff {L U L' U' : Set Ω → ℝ} {A : Set Ω} :
    WeakConstricts L U L' U' A ↔ (L A < L' A ∧ U' A ≤ U A) ∨ (L A ≤ L' A ∧ U' A < U A) := by rfl

/-- **Strict dilation** of event `A` from prior bounds `(L, U)` to revised bounds `(L', U')`:
`L' A < L A` and `U A < U' A`. -/
def StrictDilates (L U L' U' : Set Ω → ℝ) (A : Set Ω) : Prop :=
  L' A < L A ∧ U A < U' A
/-- Definitional unfolding of `StrictDilates`. -/
theorem strictDilates_def (L U L' U' : Set Ω → ℝ) (A : Set Ω) :
    StrictDilates L U L' U' A = (L' A < L A ∧ U A < U' A) := by rfl
@[simp, grind =] theorem strictDilates_iff {L U L' U' : Set Ω → ℝ} {A : Set Ω} :
    StrictDilates L U L' U' A ↔ L' A < L A ∧ U A < U' A := by rfl

/-- Strict uniform constriction implies weak uniform constriction. -/
theorem StrictConstricts.weakConstricts {L U L' U' : Set Ω → ℝ} {A : Set Ω}
    (h : StrictConstricts L U L' U' A) : WeakConstricts L U L' U' A := by
  rw [strictConstricts_iff] at h
  exact weakConstricts_iff.mpr (Or.inl ⟨h.1, h.2.le⟩)
/-- Reversing the transition from `(L', U')` back to `(L, U)` strictly constricts `A` if and only if
moving from `(L, U)` to `(L', U')` strictly dilates `A`. -/
theorem strictConstricts_swap_iff_strictDilates {L U L' U' : Set Ω → ℝ} {A : Set Ω} :
    StrictConstricts L' U' L U A ↔ StrictDilates L U L' U' A := by rfl

end AbstractConstriction

section CredalConstriction
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Strict uniform constriction of event `A` relative to the prior credal set `𝓟` and revised
lower/upper envelopes `(L', U')`. -/
def StrictConstrictsCredal (𝓟 : Set (ProbabilityMeasure Ω)) (L' U' : Set Ω → ℝ) (A : Set Ω) :
    Prop :=
  StrictConstricts (credalLowerProb 𝓟) (credalUpperProb 𝓟) L' U' A
/-- Definitional unfolding of `StrictConstrictsCredal`. -/
theorem strictConstrictsCredal_def (𝓟 : Set (ProbabilityMeasure Ω)) (L' U' : Set Ω → ℝ)
    (A : Set Ω) :
    StrictConstrictsCredal 𝓟 L' U' A =
      StrictConstricts (credalLowerProb 𝓟) (credalUpperProb 𝓟) L' U' A := by rfl
@[simp, grind =] theorem strictConstrictsCredal_iff {𝓟 : Set (ProbabilityMeasure Ω)}
    {L' U' : Set Ω → ℝ} {A : Set Ω} :
    StrictConstrictsCredal 𝓟 L' U' A ↔
      credalLowerProb 𝓟 A < L' A ∧ U' A < credalUpperProb 𝓟 A := by rfl

/-- Weak uniform constriction of event `A` relative to the prior credal set `𝓟` and revised
lower/upper envelopes `(L', U')`. -/
def WeakConstrictsCredal (𝓟 : Set (ProbabilityMeasure Ω)) (L' U' : Set Ω → ℝ) (A : Set Ω) : Prop :=
  WeakConstricts (credalLowerProb 𝓟) (credalUpperProb 𝓟) L' U' A
/-- Definitional unfolding of `WeakConstrictsCredal`. -/
theorem weakConstrictsCredal_def (𝓟 : Set (ProbabilityMeasure Ω)) (L' U' : Set Ω → ℝ)
    (A : Set Ω) :
    WeakConstrictsCredal 𝓟 L' U' A =
      WeakConstricts (credalLowerProb 𝓟) (credalUpperProb 𝓟) L' U' A := by rfl
@[simp, grind =] theorem weakConstrictsCredal_iff {𝓟 : Set (ProbabilityMeasure Ω)}
    {L' U' : Set Ω → ℝ} {A : Set Ω} :
    WeakConstrictsCredal 𝓟 L' U' A ↔
      (credalLowerProb 𝓟 A < L' A ∧ U' A ≤ credalUpperProb 𝓟 A) ∨
        (credalLowerProb 𝓟 A ≤ L' A ∧ U' A < credalUpperProb 𝓟 A) := by rfl

/-- Strict dilation of event `A` relative to the prior credal set `𝓟` and revised envelopes
`(L', U')`. -/
def StrictDilatesCredal (𝓟 : Set (ProbabilityMeasure Ω)) (L' U' : Set Ω → ℝ) (A : Set Ω) : Prop :=
  StrictDilates (credalLowerProb 𝓟) (credalUpperProb 𝓟) L' U' A
/-- Definitional unfolding of `StrictDilatesCredal`. -/
theorem strictDilatesCredal_def (𝓟 : Set (ProbabilityMeasure Ω)) (L' U' : Set Ω → ℝ)
    (A : Set Ω) :
    StrictDilatesCredal 𝓟 L' U' A =
      StrictDilates (credalLowerProb 𝓟) (credalUpperProb 𝓟) L' U' A := by rfl
@[simp, grind =] theorem strictDilatesCredal_iff {𝓟 : Set (ProbabilityMeasure Ω)}
    {L' U' : Set Ω → ℝ} {A : Set Ω} :
    StrictDilatesCredal 𝓟 L' U' A ↔
      L' A < credalLowerProb 𝓟 A ∧ credalUpperProb 𝓟 A < U' A := by rfl

/-- Strict uniform constriction of event `A` when selecting a precise probability measure `Pstar`
from a credal set `𝓟`. -/
def StrictConstrictsPrecise (𝓟 : Set (ProbabilityMeasure Ω)) (Pstar : ProbabilityMeasure Ω)
    (A : Set Ω) : Prop :=
  StrictConstrictsCredal 𝓟 (fun B ↦ (Pstar : Measure Ω).real B)
    (fun B ↦ (Pstar : Measure Ω).real B) A
/-- Definitional unfolding of `StrictConstrictsPrecise`. -/
theorem strictConstrictsPrecise_def (𝓟 : Set (ProbabilityMeasure Ω))
    (Pstar : ProbabilityMeasure Ω) (A : Set Ω) :
    StrictConstrictsPrecise 𝓟 Pstar A =
      StrictConstrictsCredal 𝓟 (fun B ↦ (Pstar : Measure Ω).real B)
        (fun B ↦ (Pstar : Measure Ω).real B) A := by rfl
@[simp, grind =] theorem strictConstrictsPrecise_iff {𝓟 : Set (ProbabilityMeasure Ω)}
    {Pstar : ProbabilityMeasure Ω} {A : Set Ω} :
    StrictConstrictsPrecise 𝓟 Pstar A ↔
      credalLowerProb 𝓟 A < (Pstar : Measure Ω).real A ∧
        (Pstar : Measure Ω).real A < credalUpperProb 𝓟 A := by rfl

/-- Weak uniform constriction of event `A` when selecting a precise probability measure `Pstar`
from a credal set `𝓟`. -/
def WeakConstrictsPrecise (𝓟 : Set (ProbabilityMeasure Ω)) (Pstar : ProbabilityMeasure Ω)
    (A : Set Ω) : Prop :=
  WeakConstrictsCredal 𝓟 (fun B ↦ (Pstar : Measure Ω).real B)
    (fun B ↦ (Pstar : Measure Ω).real B) A
/-- Definitional unfolding of `WeakConstrictsPrecise`. -/
theorem weakConstrictsPrecise_def (𝓟 : Set (ProbabilityMeasure Ω))
    (Pstar : ProbabilityMeasure Ω) (A : Set Ω) :
    WeakConstrictsPrecise 𝓟 Pstar A =
      WeakConstrictsCredal 𝓟 (fun B ↦ (Pstar : Measure Ω).real B)
        (fun B ↦ (Pstar : Measure Ω).real B) A := by rfl
@[simp, grind =] theorem weakConstrictsPrecise_iff {𝓟 : Set (ProbabilityMeasure Ω)}
    {Pstar : ProbabilityMeasure Ω} {A : Set Ω} :
    WeakConstrictsPrecise 𝓟 Pstar A ↔
      (credalLowerProb 𝓟 A < (Pstar : Measure Ω).real A ∧
          (Pstar : Measure Ω).real A ≤ credalUpperProb 𝓟 A) ∨
        (credalLowerProb 𝓟 A ≤ (Pstar : Measure Ω).real A ∧
          (Pstar : Measure Ω).real A < credalUpperProb 𝓟 A) := by rfl

/-- Credal strict uniform constriction implies credal weak uniform constriction. -/
theorem StrictConstrictsCredal.weakConstrictsCredal {𝓟 : Set (ProbabilityMeasure Ω)}
    {L' U' : Set Ω → ℝ} {A : Set Ω} (h : StrictConstrictsCredal 𝓟 L' U' A) :
    WeakConstrictsCredal 𝓟 L' U' A := by
  rw [strictConstrictsCredal_def] at h
  exact weakConstrictsCredal_def 𝓟 L' U' A ▸ h.weakConstricts
/-- Precise strict uniform constriction implies precise weak uniform constriction. -/
theorem StrictConstrictsPrecise.weakConstrictsPrecise {𝓟 : Set (ProbabilityMeasure Ω)}
    {Pstar : ProbabilityMeasure Ω} {A : Set Ω} (h : StrictConstrictsPrecise 𝓟 Pstar A) :
    WeakConstrictsPrecise 𝓟 Pstar A := by
  rw [strictConstrictsPrecise_def] at h
  exact weakConstrictsPrecise_def 𝓟 Pstar A ▸ h.weakConstrictsCredal

end CredalConstriction

/-! ### 3. Generalized Bayes' updating `(B, E)` envelopes -/

section BayesConditioning
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Set of elementwise Bayes-conditioned measures `{(P : Measure Ω)[|E] | P ∈ 𝓟}` given `E`. -/
noncomputable def bayesCondSet (𝓟 : Set (ProbabilityMeasure Ω)) (E : Set Ω) : Set (Measure Ω) :=
  (fun P : ProbabilityMeasure Ω ↦ (P : Measure Ω)[|E]) '' 𝓟
/-- Definitional unfolding of `bayesCondSet`. -/
theorem bayesCondSet_def (𝓟 : Set (ProbabilityMeasure Ω)) (E : Set Ω) :
    bayesCondSet 𝓟 E = (fun P : ProbabilityMeasure Ω ↦ (P : Measure Ω)[|E]) '' 𝓟 := by rfl
@[simp, grind =] theorem mem_bayesCondSet_iff {𝓟 : Set (ProbabilityMeasure Ω)} {E : Set Ω}
    {μ : Measure Ω} :
    μ ∈ bayesCondSet 𝓟 E ↔ ∃ P ∈ 𝓟, (P : Measure Ω)[|E] = μ := by
  simp [bayesCondSet_def]
@[simp] theorem bayesCondSet_nonempty {𝓟 : Set (ProbabilityMeasure Ω)} {E : Set Ω} :
    (bayesCondSet 𝓟 E).Nonempty ↔ 𝓟.Nonempty := by
  rw [bayesCondSet_def]; exact Set.image_nonempty
@[simp] theorem bayesCondSet_singleton (P : ProbabilityMeasure Ω) (E : Set Ω) :
    bayesCondSet {P} E = {(P : Measure Ω)[|E]} := by
  simp [bayesCondSet_def]
@[simp] theorem bayesCondSet_empty (E : Set Ω) :
    bayesCondSet (∅ : Set (ProbabilityMeasure Ω)) E = ∅ := by
  simp [bayesCondSet_def]
/-- When `(P : Measure Ω) E ≠ 0` for all `P ∈ 𝓟`, every element of `bayesCondSet 𝓟 E` is a
probability measure. -/
theorem isProbabilityMeasure_of_mem_bayesCondSet {𝓟 : Set (ProbabilityMeasure Ω)} {E : Set Ω}
    (hE : ∀ P ∈ 𝓟, (P : Measure Ω) E ≠ 0) {μ : Measure Ω} (hμ : μ ∈ bayesCondSet 𝓟 E) :
    IsProbabilityMeasure μ := by
  rcases mem_bayesCondSet_iff.mp hμ with ⟨P, hP, rfl⟩
  exact ProbabilityTheory.cond_isProbabilityMeasure (hE P hP)

/-- **Generalized Bayes' lower conditional probability** `inf_{P ∈ 𝓟} P(A | E)` of `A` given `E`. -/
noncomputable def bayesLowerProb (𝓟 : Set (ProbabilityMeasure Ω)) (A E : Set Ω) : ℝ :=
  ProbabilityTheory.lowerProb (bayesCondSet 𝓟 E) A
/-- Definitional unfolding of `bayesLowerProb`. -/
theorem bayesLowerProb_def (𝓟 : Set (ProbabilityMeasure Ω)) (A E : Set Ω) :
    bayesLowerProb 𝓟 A E = ProbabilityTheory.lowerProb (bayesCondSet 𝓟 E) A := by rfl

/-- **Generalized Bayes' upper conditional probability** `sup_{P ∈ 𝓟} P(A | E)` of `A` given `E`. -/
noncomputable def bayesUpperProb (𝓟 : Set (ProbabilityMeasure Ω)) (A E : Set Ω) : ℝ :=
  ProbabilityTheory.upperProb (bayesCondSet 𝓟 E) A
/-- Definitional unfolding of `bayesUpperProb`. -/
theorem bayesUpperProb_def (𝓟 : Set (ProbabilityMeasure Ω)) (A E : Set Ω) :
    bayesUpperProb 𝓟 A E = ProbabilityTheory.upperProb (bayesCondSet 𝓟 E) A := by rfl

/-- Set of real conditional probabilities `{((P : Measure Ω)[|E]).real A | P ∈ 𝓟}` across `𝓟`. -/
noncomputable def bayesCondValues (𝓟 : Set (ProbabilityMeasure Ω)) (A E : Set Ω) : Set ℝ :=
  (fun P : ProbabilityMeasure Ω ↦ ((P : Measure Ω)[|E]).real A) '' 𝓟
/-- Definitional unfolding of `bayesCondValues`. -/
theorem bayesCondValues_def (𝓟 : Set (ProbabilityMeasure Ω)) (A E : Set Ω) :
    bayesCondValues 𝓟 A E =
      (fun P : ProbabilityMeasure Ω ↦ ((P : Measure Ω)[|E]).real A) '' 𝓟 := by rfl
@[simp, grind =] theorem mem_bayesCondValues_iff {𝓟 : Set (ProbabilityMeasure Ω)} {A E : Set Ω}
    {r : ℝ} :
    r ∈ bayesCondValues 𝓟 A E ↔ ∃ P ∈ 𝓟, ((P : Measure Ω)[|E]).real A = r := by
  simp [bayesCondValues_def]
@[simp] theorem bayesCondValues_nonempty {𝓟 : Set (ProbabilityMeasure Ω)} {A E : Set Ω} :
    (bayesCondValues 𝓟 A E).Nonempty ↔ 𝓟.Nonempty := by
  rw [bayesCondValues_def]; exact Set.image_nonempty
@[simp] theorem bayesCondValues_singleton (P : ProbabilityMeasure Ω) (A E : Set Ω) :
    bayesCondValues {P} A E = {((P : Measure Ω)[|E]).real A} := by
  simp [bayesCondValues_def]

/-- `bayesLowerProb 𝓟 A E` equals the infimum of `bayesCondValues 𝓟 A E`. -/
@[grind =] theorem bayesLowerProb_eq_sInf_bayesCondValues (𝓟 : Set (ProbabilityMeasure Ω))
    (A E : Set Ω) : bayesLowerProb 𝓟 A E = sInf (bayesCondValues 𝓟 A E) := by
  rw [bayesLowerProb_def, ProbabilityTheory.lowerProb_apply, bayesCondSet_def, ← Set.image_comp,
    bayesCondValues_def]
  rfl
/-- `bayesUpperProb 𝓟 A E` equals the supremum of `bayesCondValues 𝓟 A E`. -/
@[grind =] theorem bayesUpperProb_eq_sSup_bayesCondValues (𝓟 : Set (ProbabilityMeasure Ω))
    (A E : Set Ω) : bayesUpperProb 𝓟 A E = sSup (bayesCondValues 𝓟 A E) := by
  rw [bayesUpperProb_def, ProbabilityTheory.upperProb_apply, bayesCondSet_def, ← Set.image_comp,
    bayesCondValues_def]
  rfl

@[simp] theorem bayesLowerProb_singleton (P : ProbabilityMeasure Ω) (A E : Set Ω) :
    bayesLowerProb {P} A E = ((P : Measure Ω)[|E]).real A := by
  rw [bayesLowerProb_def, bayesCondSet_singleton, ProbabilityTheory.lowerProb_singleton]
@[simp] theorem bayesUpperProb_singleton (P : ProbabilityMeasure Ω) (A E : Set Ω) :
    bayesUpperProb {P} A E = ((P : Measure Ω)[|E]).real A := by
  rw [bayesUpperProb_def, bayesCondSet_singleton, ProbabilityTheory.upperProb_singleton]
@[simp] theorem bayesLowerProb_empty_event (𝓟 : Set (ProbabilityMeasure Ω)) (E : Set Ω) :
    bayesLowerProb 𝓟 ∅ E = 0 := by
  rw [bayesLowerProb_def, ProbabilityTheory.lowerProb_empty]
@[simp] theorem bayesUpperProb_empty_event (𝓟 : Set (ProbabilityMeasure Ω)) (E : Set Ω) :
    bayesUpperProb 𝓟 ∅ E = 0 := by
  rw [bayesUpperProb_def, ProbabilityTheory.upperProb_empty]

/-- Ratio formula `P(A | E) = P(A ∩ E) / P(E)` in `ℝ` for any measurable conditioning event `E`. -/
theorem cond_measureReal_eq_div (P : ProbabilityMeasure Ω) {E : Set Ω} (hE : MeasurableSet E)
    (A : Set Ω) :
    ((P : Measure Ω)[|E]).real A = (P : Measure Ω).real (A ∩ E) / (P : Measure Ω).real E := by
  rw [measureReal_def, ProbabilityTheory.cond_apply hE, Set.inter_comm, ← ENNReal.div_eq_inv_mul,
    ENNReal.toReal_div, measureReal_def, measureReal_def]

private lemma cond_measureReal_le_one (P : ProbabilityMeasure Ω) (A E : Set Ω) :
    ((P : Measure Ω)[|E]).real A ≤ 1 := by
  rcases eq_zero_or_isProbabilityMeasure ((P : Measure Ω)[|E]) with h0 | hprob
  · rw [h0]; simp
  · exact (measureReal_mono (Set.subset_univ A)).trans_eq probReal_univ

/-- Every conditional probability value in `bayesCondValues 𝓟 A E` lies in `[0, 1]`. -/
theorem bayesCondValues_subset_Icc (𝓟 : Set (ProbabilityMeasure Ω)) (A E : Set Ω) :
    bayesCondValues 𝓟 A E ⊆ Set.Icc 0 1 := by
  rw [bayesCondValues_def]; rintro _ ⟨P, _, rfl⟩
  exact ⟨measureReal_nonneg, cond_measureReal_le_one P A E⟩
/-- `bayesCondValues 𝓟 A E` is bounded below. -/
theorem bddBelow_bayesCondValues (𝓟 : Set (ProbabilityMeasure Ω)) (A E : Set Ω) :
    BddBelow (bayesCondValues 𝓟 A E) :=
  bddBelow_Icc.mono (bayesCondValues_subset_Icc 𝓟 A E)
/-- `bayesCondValues 𝓟 A E` is bounded above. -/
theorem bddAbove_bayesCondValues (𝓟 : Set (ProbabilityMeasure Ω)) (A E : Set Ω) :
    BddAbove (bayesCondValues 𝓟 A E) :=
  bddAbove_Icc.mono (bayesCondValues_subset_Icc 𝓟 A E)

/-- Every `P ∈ 𝓟` satisfies `bayesLowerProb 𝓟 A E ≤ ((P : Measure Ω)[|E]).real A`. -/
theorem bayesLowerProb_le_cond_of_mem {𝓟 : Set (ProbabilityMeasure Ω)} {P : ProbabilityMeasure Ω}
    (hP : P ∈ 𝓟) (A E : Set Ω) : bayesLowerProb 𝓟 A E ≤ ((P : Measure Ω)[|E]).real A := by
  rw [bayesLowerProb_eq_sInf_bayesCondValues]
  exact csInf_le (bddBelow_bayesCondValues 𝓟 A E) (mem_bayesCondValues_iff.mpr ⟨P, hP, rfl⟩)
/-- Every `P ∈ 𝓟` satisfies `((P : Measure Ω)[|E]).real A ≤ bayesUpperProb 𝓟 A E`. -/
theorem cond_le_bayesUpperProb_of_mem {𝓟 : Set (ProbabilityMeasure Ω)} {P : ProbabilityMeasure Ω}
    (hP : P ∈ 𝓟) (A E : Set Ω) : ((P : Measure Ω)[|E]).real A ≤ bayesUpperProb 𝓟 A E := by
  rw [bayesUpperProb_eq_sSup_bayesCondValues]
  exact le_csSup (bddAbove_bayesCondValues 𝓟 A E) (mem_bayesCondValues_iff.mpr ⟨P, hP, rfl⟩)

/-- Generalized Bayes' lower probability is nonnegative for every `𝓟`, `A`, and `E`. -/
theorem bayesLowerProb_nonneg (𝓟 : Set (ProbabilityMeasure Ω)) (A E : Set Ω) :
    0 ≤ bayesLowerProb 𝓟 A E := by
  rw [bayesLowerProb_def]; exact ProbabilityTheory.lowerProb_nonneg (bayesCondSet 𝓟 E) A
/-- On a nonempty credal set `𝓟`, `bayesLowerProb 𝓟 A E ≤ bayesUpperProb 𝓟 A E`. -/
theorem bayesLowerProb_le_bayesUpperProb {𝓟 : Set (ProbabilityMeasure Ω)} (h𝓟 : 𝓟.Nonempty)
    (A E : Set Ω) : bayesLowerProb 𝓟 A E ≤ bayesUpperProb 𝓟 A E :=
  let ⟨_, hP⟩ := h𝓟
  (bayesLowerProb_le_cond_of_mem hP A E).trans (cond_le_bayesUpperProb_of_mem hP A E)
/-- On a nonempty credal set `𝓟`, `0 ≤ bayesUpperProb 𝓟 A E`. -/
theorem bayesUpperProb_nonneg {𝓟 : Set (ProbabilityMeasure Ω)} (h𝓟 : 𝓟.Nonempty) (A E : Set Ω) :
    0 ≤ bayesUpperProb 𝓟 A E :=
  (bayesLowerProb_nonneg 𝓟 A E).trans (bayesLowerProb_le_bayesUpperProb h𝓟 A E)
/-- Generalized Bayes' upper probability is at most `1` for every `𝓟`, `A`, and `E`. -/
theorem bayesUpperProb_le_one (𝓟 : Set (ProbabilityMeasure Ω)) (A E : Set Ω) :
    bayesUpperProb 𝓟 A E ≤ 1 := by
  rcases 𝓟.eq_empty_or_nonempty with rfl | h𝓟
  · rw [bayesUpperProb_def, bayesCondSet_empty, ProbabilityTheory.upperProb_apply,
      Set.image_empty, Real.sSup_empty]
    exact zero_le_one
  · rw [bayesUpperProb_eq_sSup_bayesCondValues]
    refine csSup_le (bayesCondValues_nonempty.mpr h𝓟) fun r hr ↦ ?_
    rcases mem_bayesCondValues_iff.mp hr with ⟨P, _, rfl⟩
    exact cond_measureReal_le_one P A E
/-- Generalized Bayes' lower probability is at most `1` for every `𝓟`, `A`, and `E`. -/
theorem bayesLowerProb_le_one (𝓟 : Set (ProbabilityMeasure Ω)) (A E : Set Ω) :
    bayesLowerProb 𝓟 A E ≤ 1 := by
  rcases 𝓟.eq_empty_or_nonempty with rfl | h𝓟
  · rw [bayesLowerProb_def, bayesCondSet_empty, ProbabilityTheory.lowerProb_apply,
      Set.image_empty, Real.sInf_empty]
    exact zero_le_one
  · exact (bayesLowerProb_le_bayesUpperProb h𝓟 A E).trans (bayesUpperProb_le_one 𝓟 A E)

/-- On a nonempty credal set `𝓟` with `(P : Measure Ω) E ≠ 0` for all `P ∈ 𝓟`,
`bayesLowerProb 𝓟 Set.univ E = 1`. -/
theorem bayesLowerProb_univ {𝓟 : Set (ProbabilityMeasure Ω)} (h𝓟 : 𝓟.Nonempty) {E : Set Ω}
    (hE : ∀ P ∈ 𝓟, (P : Measure Ω) E ≠ 0) : bayesLowerProb 𝓟 Set.univ E = 1 := by
  rw [bayesLowerProb_def]
  exact ProbabilityTheory.lowerProb_univ (bayesCondSet_nonempty.mpr h𝓟)
    fun _ ↦ isProbabilityMeasure_of_mem_bayesCondSet hE
/-- On a nonempty credal set `𝓟` with `(P : Measure Ω) E ≠ 0` for all `P ∈ 𝓟`,
`bayesUpperProb 𝓟 Set.univ E = 1`. -/
theorem bayesUpperProb_univ {𝓟 : Set (ProbabilityMeasure Ω)} (h𝓟 : 𝓟.Nonempty) {E : Set Ω}
    (hE : ∀ P ∈ 𝓟, (P : Measure Ω) E ≠ 0) : bayesUpperProb 𝓟 Set.univ E = 1 := by
  rw [bayesUpperProb_def]
  exact ProbabilityTheory.upperProb_univ (bayesCondSet_nonempty.mpr h𝓟)
    fun _ ↦ isProbabilityMeasure_of_mem_bayesCondSet hE

/-- **Complement conjugacy (`bayesUpperProb` from `bayesLowerProb`)** when `(P : Measure Ω) E ≠ 0`
for all `P ∈ 𝓟` and `A` is measurable. -/
theorem bayesUpperProb_eq_one_sub_bayesLowerProb_compl {𝓟 : Set (ProbabilityMeasure Ω)}
    (h𝓟 : 𝓟.Nonempty) {E : Set Ω} (hE : ∀ P ∈ 𝓟, (P : Measure Ω) E ≠ 0)
    {A : Set Ω} (hA : MeasurableSet A) :
    bayesUpperProb 𝓟 A E = 1 - bayesLowerProb 𝓟 Aᶜ E := by
  rw [bayesUpperProb_def, bayesLowerProb_def]
  exact ProbabilityTheory.upperProb_eq_one_sub_lowerProb_compl (bayesCondSet_nonempty.mpr h𝓟)
    (fun _ ↦ isProbabilityMeasure_of_mem_bayesCondSet hE) hA
/-- **Complement conjugacy (`bayesLowerProb` from `bayesUpperProb`)** when `(P : Measure Ω) E ≠ 0`
for all `P ∈ 𝓟` and `A` is measurable. -/
theorem bayesLowerProb_eq_one_sub_bayesUpperProb_compl {𝓟 : Set (ProbabilityMeasure Ω)}
    (h𝓟 : 𝓟.Nonempty) {E : Set Ω} (hE : ∀ P ∈ 𝓟, (P : Measure Ω) E ≠ 0)
    {A : Set Ω} (hA : MeasurableSet A) :
    bayesLowerProb 𝓟 A E = 1 - bayesUpperProb 𝓟 Aᶜ E := by
  rw [bayesLowerProb_def, bayesUpperProb_def]
  exact ProbabilityTheory.lowerProb_eq_one_sub_upperProb_compl (bayesCondSet_nonempty.mpr h𝓟)
    (fun _ ↦ isProbabilityMeasure_of_mem_bayesCondSet hE) hA

end BayesConditioning

/-! ### 4. Finite convex combinations and convex hulls of credal sets -/

section CredalConvexHull
variable {Ω ι : Type*} [MeasurableSpace Ω]

private lemma measure_finset_sum_apply {κ : Type*} (s : Finset κ) (f : κ → Measure Ω)
    (A : Set Ω) : (∑ i ∈ s, f i) A = ∑ i ∈ s, f i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [Finset.sum_insert hi, ih]

/-- Finite convex combination `∑ i ∈ s, w i • F i` of probability measures, packaged as a
`ProbabilityMeasure Ω`. -/
noncomputable def convexCombProbMeasure (s : Finset ι) (w : ι → ℝ) (hw₀ : ∀ i ∈ s, 0 ≤ w i)
    (hw₁ : ∑ i ∈ s, w i = 1) (F : ι → ProbabilityMeasure Ω) : ProbabilityMeasure Ω :=
  ⟨∑ i ∈ s, ENNReal.ofReal (w i) • (F i : Measure Ω), ⟨by
    rw [measure_finset_sum_apply]
    simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg hw₀, hw₁, ENNReal.ofReal_one]⟩⟩

/-- Evaluation of `convexCombProbMeasure` as a `Measure Ω` on any event `A`. -/
@[simp] theorem convexCombProbMeasure_apply (s : Finset ι) (w : ι → ℝ)
    (hw₀ : ∀ i ∈ s, 0 ≤ w i) (hw₁ : ∑ i ∈ s, w i = 1) (F : ι → ProbabilityMeasure Ω)
    (A : Set Ω) :
    (convexCombProbMeasure s w hw₀ hw₁ F : Measure Ω) A =
      ∑ i ∈ s, ENNReal.ofReal (w i) * (F i : Measure Ω) A := by
  rw [convexCombProbMeasure, ProbabilityMeasure.coe_mk, measure_finset_sum_apply]
  simp only [smul_apply, smul_eq_mul]

/-- Real probability evaluation of `convexCombProbMeasure` on any event `A`. -/
theorem convexCombProbMeasure_real_apply (s : Finset ι) (w : ι → ℝ)
    (hw₀ : ∀ i ∈ s, 0 ≤ w i) (hw₁ : ∑ i ∈ s, w i = 1) (F : ι → ProbabilityMeasure Ω)
    (A : Set Ω) :
    (convexCombProbMeasure s w hw₀ hw₁ F : Measure Ω).real A =
      ∑ i ∈ s, w i * (F i : Measure Ω).real A := by
  rw [measureReal_def, convexCombProbMeasure_apply]
  rw [ENNReal.toReal_sum (fun i _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hw₀ i hi), measureReal_def]

/-- Finite convex hull `Conv(𝓟)` of a credal set `𝓟 : Set (ProbabilityMeasure Ω)`. -/
def credalConvexHull (𝓟 : Set (ProbabilityMeasure Ω)) : Set (ProbabilityMeasure Ω) :=
  {Q : ProbabilityMeasure Ω |
    ∃ (s : Finset (ProbabilityMeasure Ω)) (w : ProbabilityMeasure Ω → ℝ)
      (hw₀ : ∀ P ∈ s, 0 ≤ w P) (hw₁ : ∑ P ∈ s, w P = 1),
      ↑s ⊆ 𝓟 ∧ Q = convexCombProbMeasure s w hw₀ hw₁ id}

/-- Definitional unfolding of `credalConvexHull`. -/
theorem credalConvexHull_def (𝓟 : Set (ProbabilityMeasure Ω)) :
    credalConvexHull 𝓟 =
      {Q : ProbabilityMeasure Ω |
        ∃ (s : Finset (ProbabilityMeasure Ω)) (w : ProbabilityMeasure Ω → ℝ)
          (hw₀ : ∀ P ∈ s, 0 ≤ w P) (hw₁ : ∑ P ∈ s, w P = 1),
          ↑s ⊆ 𝓟 ∧ Q = convexCombProbMeasure s w hw₀ hw₁ id} := by rfl

@[simp, grind =] theorem mem_credalConvexHull_iff {𝓟 : Set (ProbabilityMeasure Ω)}
    {Q : ProbabilityMeasure Ω} :
    Q ∈ credalConvexHull 𝓟 ↔
      ∃ (s : Finset (ProbabilityMeasure Ω)) (w : ProbabilityMeasure Ω → ℝ)
        (hw₀ : ∀ P ∈ s, 0 ≤ w P) (hw₁ : ∑ P ∈ s, w P = 1),
        ↑s ⊆ 𝓟 ∧ Q = convexCombProbMeasure s w hw₀ hw₁ id := by
  rw [credalConvexHull_def]; rfl

/-- Every `P ∈ 𝓟` belongs to `credalConvexHull 𝓟`. -/
theorem subset_credalConvexHull (𝓟 : Set (ProbabilityMeasure Ω)) : 𝓟 ⊆ credalConvexHull 𝓟 := by
  intro P hP
  have hw₁ : ∑ _Q ∈ ({P} : Finset (ProbabilityMeasure Ω)), (1 : ℝ) = 1 := by simp
  refine ⟨{P}, fun _ ↦ 1, fun _ _ ↦ zero_le_one, hw₁, by simpa using hP, ?_⟩
  apply ProbabilityMeasure.eq_of_forall_toMeasure_apply_eq
  intro A _
  have hmeas : (convexCombProbMeasure {P} (fun _ ↦ 1) (fun _ _ ↦ zero_le_one) hw₁ id :
      Measure Ω) A = (P : Measure Ω) A := by
    simp
  exact hmeas.symm

/-- A finite convex combination of elements of `𝓟` belongs to `credalConvexHull 𝓟`. -/
theorem convexCombProbMeasure_mem_credalConvexHull {𝓟 : Set (ProbabilityMeasure Ω)}
    {s : Finset ι} {w : ι → ℝ} (hw₀ : ∀ i ∈ s, 0 ≤ w i) (hw₁ : ∑ i ∈ s, w i = 1)
    {F : ι → ProbabilityMeasure Ω} (hF : ∀ i ∈ s, F i ∈ 𝓟) :
    convexCombProbMeasure s w hw₀ hw₁ F ∈ credalConvexHull 𝓟 := by
  classical
  let t : Finset (ProbabilityMeasure Ω) := s.image F
  let w' : ProbabilityMeasure Ω → ℝ := fun P ↦ ∑ i ∈ s with F i = P, w i
  have hw'₀ : ∀ P ∈ t, 0 ≤ w' P := fun P _ ↦
    Finset.sum_nonneg fun i hi ↦ hw₀ i (Finset.mem_filter.mp hi).1
  have hw'₁ : ∑ P ∈ t, w' P = 1 := by
    have hfib := Finset.sum_fiberwise_of_maps_to (s := s) (g := F)
      (fun i hi ↦ Finset.mem_image_of_mem F hi) w
    simpa [t, w', hw₁] using hfib
  refine ⟨t, w', hw'₀, hw'₁, ?_, ?_⟩
  · intro P hP
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hP) with ⟨i, hi, rfl⟩
    exact hF i hi
  · apply ProbabilityMeasure.eq_of_forall_toMeasure_apply_eq
    intro A _
    have hreal : (convexCombProbMeasure s w hw₀ hw₁ F : Measure Ω).real A =
        (convexCombProbMeasure t w' hw'₀ hw'₁ id : Measure Ω).real A := by
      rw [convexCombProbMeasure_real_apply, convexCombProbMeasure_real_apply]
      have hfib := Finset.sum_fiberwise_of_maps_to (s := s) (g := F)
        (fun i hi ↦ Finset.mem_image_of_mem F hi) (fun i ↦ w i * (F i : Measure Ω).real A)
      rw [← hfib]
      refine Finset.sum_congr rfl fun P _ ↦ ?_
      simp only [w', Finset.sum_mul, id_eq]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [(Finset.mem_filter.mp hi).2]
    have hmeas : (convexCombProbMeasure s w hw₀ hw₁ F : Measure Ω) A =
        (convexCombProbMeasure t w' hw'₀ hw'₁ id : Measure Ω) A := by
      rwa [measureReal_def, measureReal_def,
        ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)] at hreal
    exact hmeas

/-- On every event `A`, the probability values of `credalConvexHull 𝓟` coincide with the real
convex hull `convexHull ℝ (probValues 𝓟 A)`. -/
theorem probValues_credalConvexHull (𝓟 : Set (ProbabilityMeasure Ω)) (A : Set Ω) :
    probValues (credalConvexHull 𝓟) A = convexHull ℝ (probValues 𝓟 A) := by
  classical
  apply Set.Subset.antisymm
  · rintro r ⟨Q, ⟨s, w, hw₀, hw₁, hs, rfl⟩, rfl⟩
    dsimp only
    rw [convexCombProbMeasure_real_apply, mem_convexHull_iff_exists_fintype]
    let e : Fin (Fintype.card s) ≃ s := (Fintype.equivFin s).symm
    refine ⟨Fin (Fintype.card s), inferInstance, fun k ↦ w (e k).1,
      fun k ↦ ((e k).1 : Measure Ω).real A, fun k ↦ hw₀ (e k).1 (e k).2, ?_,
      fun k ↦ mem_probValues_iff.mpr ⟨(e k).1, hs (e k).2, rfl⟩, ?_⟩
    · calc ∑ k : Fin (Fintype.card s), w (e k).1
          = ∑ P : s, w P.1 := Fintype.sum_equiv e (fun k ↦ w (e k).1) (fun P ↦ w P.1) fun _ ↦ rfl
        _ = ∑ P ∈ s, w P := Finset.sum_attach s w
        _ = 1 := hw₁
    · calc ∑ k : Fin (Fintype.card s), w (e k).1 • ((e k).1 : Measure Ω).real A
          = ∑ P : s, w P.1 * (P.1 : Measure Ω).real A :=
            Fintype.sum_equiv e _ (fun P ↦ w P.1 * (P.1 : Measure Ω).real A) fun _ ↦ rfl
        _ = ∑ P ∈ s, w P * (P : Measure Ω).real A :=
            Finset.sum_attach s (fun P ↦ w P * (P : Measure Ω).real A)
        _ = ∑ P ∈ s, w P * (id P : Measure Ω).real A := rfl
  · intro r hr
    rw [mem_convexHull_iff_exists_fintype] at hr
    rcases hr with ⟨κ, _, w, z, hw₀, hw₁, hz, rfl⟩
    choose F hF hFz using hz
    refine ⟨convexCombProbMeasure Finset.univ w (fun i _ ↦ hw₀ i) hw₁ F,
      convexCombProbMeasure_mem_credalConvexHull _ hw₁ (fun i _ ↦ hF i), ?_⟩
    dsimp only
    rw [convexCombProbMeasure_real_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only at hFz
    rw [hFz i, smul_eq_mul]

private lemma csInf_le_of_mem_convexHull {S : Set ℝ} (hS : BddBelow S) {r : ℝ}
    (hr : r ∈ convexHull ℝ S) : sInf S ≤ r := by
  rw [mem_convexHull_iff_exists_fintype] at hr
  rcases hr with ⟨κ, _, w, z, hw₀, hw₁, hz, rfl⟩
  calc sInf S = ∑ i : κ, w i * sInf S := by rw [← Finset.sum_mul, hw₁, one_mul]
    _ ≤ ∑ i : κ, w i * z i :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (csInf_le hS (hz i)) (hw₀ i)
    _ = ∑ i : κ, w i • z i := Finset.sum_congr rfl fun _ _ ↦ rfl

private lemma le_csSup_of_mem_convexHull {S : Set ℝ} (hS : BddAbove S) {r : ℝ}
    (hr : r ∈ convexHull ℝ S) : r ≤ sSup S := by
  rw [mem_convexHull_iff_exists_fintype] at hr
  rcases hr with ⟨κ, _, w, z, hw₀, hw₁, hz, rfl⟩
  calc ∑ i : κ, w i • z i = ∑ i : κ, w i * z i := Finset.sum_congr rfl fun _ _ ↦ rfl
    _ ≤ ∑ i : κ, w i * sSup S :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (le_csSup hS (hz i)) (hw₀ i)
    _ = sSup S := by rw [← Finset.sum_mul, hw₁, one_mul]

/-- The lower probability of `credalConvexHull 𝓟` equals the lower probability of `𝓟`. -/
theorem credalLowerProb_credalConvexHull {𝓟 : Set (ProbabilityMeasure Ω)} (h𝓟 : 𝓟.Nonempty)
    (A : Set Ω) : credalLowerProb (credalConvexHull 𝓟) A = credalLowerProb 𝓟 A := by
  rw [credalLowerProb_eq_sInf_probValues, credalLowerProb_eq_sInf_probValues]
  apply le_antisymm
  · exact csInf_le_csInf (bddBelow_probValues (credalConvexHull 𝓟) A)
      (probValues_nonempty.mpr h𝓟)
      (by rw [probValues_credalConvexHull]; exact subset_convexHull ℝ _)
  · exact le_csInf (probValues_nonempty.mpr (h𝓟.mono (subset_credalConvexHull 𝓟))) fun r hr ↦ by
      rw [probValues_credalConvexHull] at hr
      exact csInf_le_of_mem_convexHull (bddBelow_probValues 𝓟 A) hr

/-- The upper probability of `credalConvexHull 𝓟` equals the upper probability of `𝓟`. -/
theorem credalUpperProb_credalConvexHull {𝓟 : Set (ProbabilityMeasure Ω)} (h𝓟 : 𝓟.Nonempty)
    (A : Set Ω) : credalUpperProb (credalConvexHull 𝓟) A = credalUpperProb 𝓟 A := by
  rw [credalUpperProb_eq_sSup_probValues, credalUpperProb_eq_sSup_probValues]
  apply le_antisymm
  · exact csSup_le (probValues_nonempty.mpr (h𝓟.mono (subset_credalConvexHull 𝓟))) fun r hr ↦ by
      rw [probValues_credalConvexHull] at hr
      exact le_csSup_of_mem_convexHull (bddAbove_probValues 𝓟 A) hr
  · exact csSup_le_csSup (bddAbove_probValues (credalConvexHull 𝓟) A)
      (probValues_nonempty.mpr h𝓟)
      (by rw [probValues_credalConvexHull]; exact subset_convexHull ℝ _)

end CredalConvexHull

/-! ### 5. Belief bodies -/

section BeliefBodies

/-- Agent's belief body combining the induced credal set `credal` with accepted full beliefs. -/
@[ext] structure BeliefBody (Ω : Type*) [MeasurableSpace Ω] where
  /-- Credal set `𝓟_𝒦` representing the agent's probabilistic assessments. -/
  credal : Set (ProbabilityMeasure Ω)
  /-- Logical corpus of events accepted as full beliefs in `𝒦`. -/
  fullBeliefs : Set (Set Ω)

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Predicate stating that belief body `K` rules out `H`. -/
def BeliefBody.rulesOut (K : BeliefBody Ω) (H : Set Ω) : Prop :=
  ∃ P ∈ K.credal, (P : Measure Ω) H = 0

/-- Definitional unfolding of `BeliefBody.rulesOut`. -/
theorem BeliefBody.rulesOut_def (K : BeliefBody Ω) (H : Set Ω) :
    BeliefBody.rulesOut K H = ∃ P ∈ K.credal, (P : Measure Ω) H = 0 := by rfl

@[simp, grind =] theorem BeliefBody.rulesOut_iff {K : BeliefBody Ω} {H : Set Ω} :
    K.rulesOut H ↔ ∃ P ∈ K.credal, (P : Measure Ω) H = 0 := by rfl

/-- Not ruling out `H` means every `P ∈ K.credal` assigns nonzero measure to `H`. -/
theorem BeliefBody.not_rulesOut_iff {K : BeliefBody Ω} {H : Set Ω} :
    ¬ K.rulesOut H ↔ ∀ P ∈ K.credal, (P : Measure Ω) H ≠ 0 := by
  simp [BeliefBody.rulesOut_iff]

end BeliefBodies

end Papers.arxiv_2301_05655

namespace MeasureTheory

open Set
open scoped ENNReal Function

/-- Countable additivity of an `ℝ≥0∞`-valued `AddContent` on a set family `C`. -/
@[expose] def AddContent.IsCountablyAdditive {α : Type*} {C : Set (Set α)}
    (m : AddContent ℝ≥0∞ C) : Prop :=
  ∀ f : ℕ → Set α, (∀ n, f n ∈ C) → Pairwise (Disjoint on f) → (⋃ n, f n) ∈ C →
    m (⋃ n, f n) = ∑' n, m (f n)

private lemma isSetRing_measurableSet_compat {α : Type*} [MeasurableSpace α] :
    IsSetRing {s : Set α | MeasurableSet s} where
  empty_mem := MeasurableSet.empty
  union_mem _ _ hs ht := hs.union ht
  sdiff_mem _ _ hs ht := hs.diff ht

/-- Restrict a measure `μ` to an `AddContent ℝ≥0∞` on measurable sets. -/
noncomputable def Measure.toAddContent {α : Type*} [MeasurableSpace α] (μ : Measure α) :
    AddContent ℝ≥0∞ {s : Set α | MeasurableSet s} :=
  isSetRing_measurableSet_compat.addContent_of_union
    (fun s ↦ by classical exact if MeasurableSet s then μ s else 0)
    (by simp) fun {s t} hs ht hdisj ↦ by
      have hs' : MeasurableSet s := hs
      have ht' : MeasurableSet t := ht
      classical
      simp [hs', ht', hs'.union ht', measure_union hdisj ht']

/-- Every measure induces a countably additive content on its measurable sets. -/
theorem isCountablyAdditive_toAddContent {α : Type*} [MeasurableSpace α] (μ : Measure α) :
    μ.toAddContent.IsCountablyAdditive := by
  intro f hf hdisj hU
  have hfm : ∀ n, MeasurableSet (f n) := hf
  have hUm : MeasurableSet (⋃ n, f n) := hU
  classical
  change (if MeasurableSet (⋃ n, f n) then μ (⋃ n, f n) else 0) =
    ∑' n, (if MeasurableSet (f n) then μ (f n) else 0)
  simp only [hUm, hfm, ↓reduceIte]
  exact measure_iUnion hdisj hfm

end MeasureTheory

namespace ProbabilityTheory

open scoped Finset

/-- Normalized monotone real-valued capacity on a finite state space `Ω`. -/
structure FiniteCapacity (Ω : Type*) [Fintype Ω] where
  /-- Underlying set function on finite subsets of `Ω`. -/
  toFun : Finset Ω → ℝ
  /-- Empty set has capacity `0`. -/
  map_empty' : toFun ∅ = 0
  /-- Whole space has capacity `1`. -/
  map_univ' : toFun Finset.univ = 1
  /-- Monotonicity with respect to set inclusion. -/
  mono' : ∀ A B : Finset Ω, A ⊆ B → toFun A ≤ toFun B

instance {Ω : Type*} [Fintype Ω] : FunLike (FiniteCapacity Ω) (Finset Ω) ℝ where
  coe ν := ν.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Core of a finite capacity `ν`: probability distributions dominating `ν` on all subsets. -/
@[expose] def capacityCore {Ω : Type*} [Fintype Ω] (ν : FiniteCapacity Ω) : Set (Ω → ℝ) :=
  {p | IsProbDist p ∧ ∀ K : Finset Ω, ν K ≤ ∑ x ∈ K, p x}

/-- Membership characterization for `capacityCore`. -/
theorem mem_capacityCore_iff {Ω : Type*} [Fintype Ω] {ν : FiniteCapacity Ω} {p : Ω → ℝ} :
    p ∈ capacityCore ν ↔ IsProbDist p ∧ ∀ K : Finset Ω, ν K ≤ ∑ x ∈ K, p x :=
  Iff.rfl

/-- Convexity (supermodularity) of a finite capacity. -/
@[expose] def IsConvexCapacity {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (ν : FiniteCapacity Ω) : Prop :=
  ∀ A B : Finset Ω, ν A + ν B ≤ ν (A ∪ B) + ν (A ∩ B)

/-- Unfolding characterization of `IsConvexCapacity`. -/
theorem isConvexCapacity_iff {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {ν : FiniteCapacity Ω} :
    IsConvexCapacity ν ↔ ∀ A B : Finset Ω, ν A + ν B ≤ ν (A ∪ B) + ν (A ∩ B) :=
  Iff.rfl

/-- Unanimity capacity associated with a nonempty focal set `B`. -/
@[expose] def FiniteCapacity.unanimity {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {B : Finset Ω}
    (hB : B.Nonempty) : FiniteCapacity Ω where
  toFun K := if B ⊆ K then 1 else 0
  map_empty' := by
    have h : ¬ B ⊆ ∅ := fun hsub ↦ by
      obtain ⟨x, hx⟩ := hB
      exact Finset.notMem_empty x (hsub hx)
    simp [h]
  map_univ' := by simp
  mono' A C hAC := by
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (h1.trans hAC) h2
    · norm_num
    · exact le_rfl

/-- Pointwise evaluation of `FiniteCapacity.unanimity`. -/
@[simp]
theorem FiniteCapacity.unanimity_apply {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {B : Finset Ω}
    (hB : B.Nonempty) (K : Finset Ω) :
    FiniteCapacity.unanimity hB K = if B ⊆ K then 1 else 0 :=
  rfl

/-- Convex mixture of finite capacities weighted by a finite probability distribution `q`. -/
@[expose] def FiniteCapacity.finsetMix {Ω ι : Type*} [Fintype Ω] [Fintype ι] {q : ι → ℝ}
    (hq : IsProbDist q) (c : ι → FiniteCapacity Ω) : FiniteCapacity Ω where
  toFun K := ∑ i, q i * c i K
  map_empty' := Finset.sum_eq_zero fun i _ ↦ by
    change q i * (c i).toFun ∅ = 0
    rw [(c i).map_empty', mul_zero]
  map_univ' := by
    have h : ∀ i : ι, q i * c i Finset.univ = q i := fun i ↦ by
      change q i * (c i).toFun Finset.univ = q i
      rw [(c i).map_univ', mul_one]
    simp_rw [h]
    exact hq.sum_eq_one
  mono' A C hAC :=
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ((c i).mono' A C hAC) (hq.nonneg i)

/-- Pointwise evaluation of `FiniteCapacity.finsetMix`. -/
@[simp]
theorem FiniteCapacity.finsetMix_apply {Ω ι : Type*} [Fintype Ω] [Fintype ι] {q : ι → ℝ}
    (hq : IsProbDist q) (c : ι → FiniteCapacity Ω) (K : Finset Ω) :
    FiniteCapacity.finsetMix hq c K = ∑ i, q i * c i K :=
  rfl

/-- Infinite-monotonicity predicate defining belief functions among finite capacities. -/
@[expose] def IsBeliefFunction {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (ν : FiniteCapacity Ω) : Prop :=
  ∀ (k : ℕ) (K : Fin k → Finset Ω),
    ∑ J ∈ (Finset.univ : Finset (Fin k)).powerset.filter (·.Nonempty),
      (-1 : ℝ) ^ (#J + 1) * ν (J.fold (· ∩ ·) Finset.univ K) ≤
        ν (Finset.univ.biUnion K)

private lemma sum_powerset_neg_one_pow_eq_zero {α : Type*} {I : Finset α} (hI : I.Nonempty) :
    ∑ J ∈ I.powerset, (-1 : ℝ) ^ #J = 0 := by
  classical
  obtain ⟨x, hx⟩ := hI
  let I' := I.erase x
  have hx' : x ∉ I' := Finset.notMem_erase x I
  have hI_eq : I = insert x I' := (Finset.insert_erase hx).symm
  rw [hI_eq, Finset.powerset_insert, Finset.sum_union]
  · rw [Finset.sum_image]
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun J hJ ↦ ?_
      have hxJ : x ∉ J := fun h ↦ hx' (Finset.mem_powerset.mp hJ h)
      rw [Finset.card_insert_of_notMem hxJ, pow_succ]
      ring
    · intro A hA B hB hab
      have hxA : x ∉ A := fun h ↦ hx' (Finset.mem_powerset.mp hA h)
      have hxB : x ∉ B := fun h ↦ hx' (Finset.mem_powerset.mp hB h)
      have h1 := congrArg (fun S ↦ S.erase x) hab
      simpa [Finset.erase_insert hxA, Finset.erase_insert hxB] using h1
  · refine Finset.disjoint_left.mpr fun S hS1 hS2 ↦ ?_
    obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hS2
    exact hx' (Finset.mem_powerset.mp hS1 (Finset.mem_insert_self x T))

private lemma sum_powerset_filter_nonempty_neg_one_pow_succ {α : Type*} {I : Finset α}
    (hI : I.Nonempty) :
    ∑ J ∈ I.powerset.filter (·.Nonempty), (-1 : ℝ) ^ (#J + 1) = 1 := by
  classical
  have hpow := sum_powerset_neg_one_pow_eq_zero hI
  have hsplit : ∑ J ∈ I.powerset, (-1 : ℝ) ^ #J =
      1 + ∑ J ∈ I.powerset.filter (·.Nonempty), (-1 : ℝ) ^ #J := by
    have hadd := Finset.add_sum_erase I.powerset (fun J ↦ (-1 : ℝ) ^ #J)
      (Finset.empty_mem_powerset I)
    rw [Finset.card_empty, pow_zero] at hadd
    rw [← hadd]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext J
    simp [Finset.nonempty_iff_ne_empty, and_comm]
  have hneg : ∑ J ∈ I.powerset.filter (·.Nonempty), (-1 : ℝ) ^ (#J + 1) =
      -(∑ J ∈ I.powerset.filter (·.Nonempty), (-1 : ℝ) ^ #J) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun J _ ↦ by rw [pow_succ]; ring
  linarith

/-- Every unanimity capacity is a belief function. -/
theorem isBeliefFunction_unanimity {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {B : Finset Ω}
    (hB : B.Nonempty) : IsBeliefFunction (FiniteCapacity.unanimity hB) := by
  intro k K
  let I : Finset (Fin k) := Finset.univ.filter fun i ↦ B ⊆ K i
  have hfold_iff : ∀ J : Finset (Fin k), B ⊆ J.fold (· ∩ ·) Finset.univ K ↔ J ⊆ I := by
    intro J
    induction J using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.fold_insert ha, Finset.subset_inter_iff, ih, Finset.insert_subset_iff]
      simp [I]
  have hlhs : ∑ J ∈ (Finset.univ : Finset (Fin k)).powerset.filter (·.Nonempty),
      (-1 : ℝ) ^ (#J + 1) * FiniteCapacity.unanimity hB (J.fold (· ∩ ·) Finset.univ K) =
      ∑ J ∈ I.powerset.filter (·.Nonempty), (-1 : ℝ) ^ (#J + 1) := by
    have hstep : ∀ J ∈ (Finset.univ : Finset (Fin k)).powerset.filter (·.Nonempty),
        (-1 : ℝ) ^ (#J + 1) * FiniteCapacity.unanimity hB (J.fold (· ∩ ·) Finset.univ K) =
        if J ⊆ I then (-1 : ℝ) ^ (#J + 1) else 0 := by
      intro J _
      rw [FiniteCapacity.unanimity_apply]
      by_cases hsub : J ⊆ I
      · simp [(hfold_iff J).mpr hsub, hsub]
      · simp [show ¬ B ⊆ J.fold (· ∩ ·) Finset.univ K from fun h ↦ hsub ((hfold_iff J).mp h), hsub]
    rw [Finset.sum_congr rfl hstep, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext J
    simp [Finset.subset_iff, and_comm]
  rw [hlhs, FiniteCapacity.unanimity_apply]
  rcases I.eq_empty_or_nonempty with hIe | hIne
  · rw [hIe]
    simp only [Finset.powerset_empty, Finset.filter_singleton, Finset.not_nonempty_empty,
      ↓reduceIte, Finset.sum_empty]
    split_ifs <;> norm_num
  · rw [sum_powerset_filter_nonempty_neg_one_pow_succ hIne]
    obtain ⟨i₀, hi₀⟩ := hIne
    have hBi : B ⊆ Finset.univ.biUnion K :=
      (Finset.mem_filter.mp hi₀).2.trans (Finset.subset_biUnion_of_mem K (Finset.mem_univ i₀))
    simp [hBi]

/-- Convex mixtures of belief functions are belief functions. -/
theorem isBeliefFunction_finsetMix {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype ι]
    {q : ι → ℝ} (hq : IsProbDist q) {c : ι → FiniteCapacity Ω}
    (hc : ∀ i, IsBeliefFunction (c i)) :
    IsBeliefFunction (FiniteCapacity.finsetMix hq c) := by
  intro k K
  simp only [FiniteCapacity.finsetMix_apply]
  calc
    ∑ J ∈ (Finset.univ : Finset (Fin k)).powerset.filter (·.Nonempty),
        (-1 : ℝ) ^ (#J + 1) * ∑ i : ι, q i * c i (J.fold (· ∩ ·) Finset.univ K)
      = ∑ i : ι, q i * ∑ J ∈ (Finset.univ : Finset (Fin k)).powerset.filter (·.Nonempty),
          (-1 : ℝ) ^ (#J + 1) * c i (J.fold (· ∩ ·) Finset.univ K) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun J _ ↦ by ring
    _ ≤ ∑ i : ι, q i * c i (Finset.univ.biUnion K) :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hc i k K) (hq.nonneg i)

/-- Dempster–Shafer basic probability assignment (mass function) on a finite state space `Ω`. -/
@[expose] def IsMassFunction {Ω : Type*} [Fintype Ω] (m : Finset Ω → ℝ) : Prop :=
  (∀ B : Finset Ω, 0 ≤ m B) ∧ m ∅ = 0 ∧ ∑ B : Finset Ω, m B = 1

/-- Nonnegativity of a mass function. -/
theorem IsMassFunction.nonneg {Ω : Type*} [Fintype Ω] {m : Finset Ω → ℝ}
    (hm : IsMassFunction m) (B : Finset Ω) : 0 ≤ m B :=
  hm.1 B

/-- A mass function assigns `0` to the empty set. -/
theorem IsMassFunction.map_empty {Ω : Type*} [Fintype Ω] {m : Finset Ω → ℝ}
    (hm : IsMassFunction m) : m ∅ = 0 :=
  hm.2.1

/-- A mass function sums to `1` over all subsets of `Ω`. -/
theorem IsMassFunction.sum_eq_one {Ω : Type*} [Fintype Ω] {m : Finset Ω → ℝ}
    (hm : IsMassFunction m) : ∑ B : Finset Ω, m B = 1 :=
  hm.2.2

/-- Belief function `A ↦ ∑_{B ⊆ A} m(B)` generated by a mass assignment `m`. -/
@[expose] def beliefFn {Ω : Type*} (m : Finset Ω → ℝ) (A : Finset Ω) : ℝ :=
  ∑ B ∈ A.powerset, m B

/-- Pointwise evaluation of `beliefFn`. -/
theorem beliefFn_apply {Ω : Type*} (m : Finset Ω → ℝ) (A : Finset Ω) :
    beliefFn m A = ∑ B ∈ A.powerset, m B :=
  rfl

/-- Monotonicity of `beliefFn` for nonnegative mass assignments. -/
theorem beliefFn_mono {Ω : Type*} {m : Finset Ω → ℝ} (hm : ∀ B : Finset Ω, 0 ≤ m B)
    {A B : Finset Ω} (hAB : A ⊆ B) : beliefFn m A ≤ beliefFn m B :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.powerset_mono.mpr hAB) fun C _ _ ↦ hm C

/-- Plausibility function `A ↦ 1 - beliefFn m Aᶜ` associated with a mass assignment `m`. -/
@[expose] def plausibilityFn {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (m : Finset Ω → ℝ)
    (A : Finset Ω) : ℝ :=
  1 - beliefFn m Aᶜ

/-- Pointwise evaluation of `plausibilityFn`. -/
theorem plausibilityFn_apply {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (m : Finset Ω → ℝ)
    (A : Finset Ω) : plausibilityFn m A = 1 - beliefFn m Aᶜ :=
  rfl

/-- Credal set of probability distributions dominating `beliefFn m` on all subsets. -/
@[expose] def beliefCredalSet {Ω : Type*} [Fintype Ω] (m : Finset Ω → ℝ) : Set (Ω → ℝ) :=
  {p | IsProbDist p ∧ ∀ K : Finset Ω, beliefFn m K ≤ ∑ x ∈ K, p x}

/-- Membership characterization for `beliefCredalSet`. -/
theorem mem_beliefCredalSet_iff {Ω : Type*} [Fintype Ω] {m : Finset Ω → ℝ} {p : Ω → ℝ} :
    p ∈ beliefCredalSet m ↔ IsProbDist p ∧ ∀ K : Finset Ω, beliefFn m K ≤ ∑ x ∈ K, p x :=
  Iff.rfl

end ProbabilityTheory
