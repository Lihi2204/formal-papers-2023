module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michele Caprio, Teddy Seidenfeld,
   "Constriction for sets of probabilities", arXiv:2301.05655, https://arxiv.org/abs/2301.05655.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Papers.arxiv_2301_05655.Defs
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Rat.Denumerable
import Mathlib.Probability.ProbabilityMassFunction.Basic

/-!
# Generalized Bayes' Updating Constriction and Dilation Examples

Formalizes Section 1 and Section 6 of `main.tex`
(`arXiv:2301.05655`) inside `namespace Papers.arxiv_2301_05655` under standard Lean axioms:

* Discrete Bayes experiments & pointwise/mere pointwise/uniform constriction
* Conditional deviation symmetry:
  `condExpPosEvent_measureReal_pos_iff`, `bayesPosEvent_measureReal_pos_iff`
* Proposition 1: `not_weakUniformConstrictsBayes_of_isClosed`,
  `not_strictUniformConstrictsBayes_of_isClosed`, `not_weakUniformConstricts_condExp_of_isClosed`
* Proposition 2: `not_strictPointwiseConstrictsBayes_of_finite`,
  `not_weakPointwiseConstrictsBayes_of_finite_of_attained`,
  `not_sameSide_weakPointwiseConstrictsBayes_of_finite`, and the open-interval counterexample
  `exists_simple_weakPointwiseConstrictsBayes_counterexample`
* Example 1 (`\label{ex_pw_constr}`, `\eqref{lik_rat}`): `exPwMeasures`,
  `exPwMeasures_strictMerelyPointwiseConstrictsBayes`
* Example 2 (coin-flip dilation): `coinDilationMeasures`, `coinDilation_strictDilates`

## Formalization Notes

* Proposition 2 (`\label{prop_bayes2}`, lines 214–216 and 795–798) asserts without closedness or
  endpoint-attainment assumptions that no simple experiment weakly pointwise constricts `A`.
  `exists_simple_weakPointwiseConstrictsBayes_counterexample` exhibits a 4-point (`Bool × Bool`)
  open-interval family with `probValues 𝓟 A = (0.4, 0.6)` where weak pointwise constriction holds
  from opposing sides across the two outcomes; the repaired forms hold under strict pointwise
  constriction (`not_strictPointwiseConstrictsBayes_of_finite`), endpoint attainment
  (`not_weakPointwiseConstrictsBayes_of_finite_of_attained`), or same-sided weak constriction
  (`not_sameSide_weakPointwiseConstrictsBayes_of_finite`).
-/

public section

namespace Papers.arxiv_2301_05655

open MeasureTheory Set
open scoped ENNReal Function NNReal ProbabilityTheory

/-! ### 1. Discrete Bayes experiments and pointwise/uniform constriction -/

section BayesExperiments
variable {Ω ι : Type*} [MeasurableSpace Ω]

/-- Discrete Bayes experiment `(X, x)` for `𝓟`: `X : Ω → ℝ` is measurable and `x : ι → ℝ`
injectively indexes non-null outcome fibers covering a `𝓟`-probability-1 set. -/
def IsBayesExperiment (𝓟 : Set (ProbabilityMeasure Ω)) (X : Ω → ℝ) (x : ι → ℝ) : Prop :=
  Measurable X ∧ Function.Injective x ∧
    (∀ P ∈ 𝓟, (P : Measure Ω) (X ⁻¹' Set.range x) = 1) ∧
    (∀ P ∈ 𝓟, ∀ i : ι, (P : Measure Ω) (X ⁻¹' {x i}) ≠ 0)
/-- Definitional unfolding of `IsBayesExperiment`. -/
theorem isBayesExperiment_def (𝓟 : Set (ProbabilityMeasure Ω)) (X : Ω → ℝ) (x : ι → ℝ) :
    IsBayesExperiment 𝓟 X x = (Measurable X ∧ Function.Injective x ∧
      (∀ P ∈ 𝓟, (P : Measure Ω) (X ⁻¹' Set.range x) = 1) ∧
      (∀ P ∈ 𝓟, ∀ i : ι, (P : Measure Ω) (X ⁻¹' {x i}) ≠ 0)) := by rfl
@[simp, grind =] theorem isBayesExperiment_iff {𝓟 : Set (ProbabilityMeasure Ω)} {X : Ω → ℝ}
    {x : ι → ℝ} : IsBayesExperiment 𝓟 X x ↔ Measurable X ∧ Function.Injective x ∧
      (∀ P ∈ 𝓟, (P : Measure Ω) (X ⁻¹' Set.range x) = 1) ∧
      (∀ P ∈ 𝓟, ∀ i : ι, (P : Measure Ω) (X ⁻¹' {x i}) ≠ 0) := by rfl

/-- Restricting a credal set `𝓟₁ ⊆ 𝓟₂` preserves `IsBayesExperiment`. -/
theorem IsBayesExperiment.mono {𝓟₁ 𝓟₂ : Set (ProbabilityMeasure Ω)} {X : Ω → ℝ} {x : ι → ℝ}
    (h : IsBayesExperiment 𝓟₂ X x) (hsub : 𝓟₁ ⊆ 𝓟₂) : IsBayesExperiment 𝓟₁ X x := by
  rw [isBayesExperiment_iff] at h ⊢
  exact ⟨h.1, h.2.1, fun P hP ↦ h.2.2.1 P (hsub hP), fun P hP ↦ h.2.2.2 P (hsub hP)⟩
/-- Any `P ∈ 𝓟` of an `IsBayesExperiment 𝓟 X x` satisfies `IsBayesExperiment {P} X x`. -/
theorem IsBayesExperiment.singleton {𝓟 : Set (ProbabilityMeasure Ω)} {X : Ω → ℝ} {x : ι → ℝ}
    (h : IsBayesExperiment 𝓟 X x) {P : ProbabilityMeasure Ω} (hP : P ∈ 𝓟) :
    IsBayesExperiment {P} X x := h.mono (Set.singleton_subset_iff.mpr hP)
/-- Every fiber `X ⁻¹' {x i}` of an `IsBayesExperiment` is measurable. -/
theorem IsBayesExperiment.measurableSet_fiber {𝓟 : Set (ProbabilityMeasure Ω)} {X : Ω → ℝ}
    {x : ι → ℝ} (h : IsBayesExperiment 𝓟 X x) (i : ι) : MeasurableSet (X ⁻¹' {x i}) :=
  (isBayesExperiment_iff.mp h).1 (measurableSet_singleton (x i))
/-- Every fiber `X ⁻¹' {x i}` has strictly positive real `P`-probability for `P ∈ 𝓟`. -/
theorem IsBayesExperiment.measureReal_fiber_pos {𝓟 : Set (ProbabilityMeasure Ω)} {X : Ω → ℝ}
    {x : ι → ℝ} (h : IsBayesExperiment 𝓟 X x) {P : ProbabilityMeasure Ω} (hP : P ∈ 𝓟) (i : ι) :
    0 < (P : Measure Ω).real (X ⁻¹' {x i}) :=
  ENNReal.toReal_pos ((isBayesExperiment_iff.mp h).2.2.2 P hP i) (measure_ne_top _ _)

/-- On a nonempty `𝓟`, the index type `ι` of an `IsBayesExperiment` is nonempty. -/
theorem IsBayesExperiment.nonempty {𝓟 : Set (ProbabilityMeasure Ω)} {X : Ω → ℝ} {x : ι → ℝ}
    (h : IsBayesExperiment 𝓟 X x) (h𝓟 : 𝓟.Nonempty) : Nonempty ι := by
  obtain ⟨P, hP⟩ := h𝓟; by_contra hemp; rw [not_nonempty_iff] at hemp
  have h1 := (isBayesExperiment_iff.mp h).2.2.1 P hP
  rw [Set.range_eq_empty x, Set.preimage_empty, measure_empty] at h1; exact zero_ne_one h1

/-- On a nonempty `𝓟`, the index type `ι` of an `IsBayesExperiment` is countable. -/
theorem IsBayesExperiment.countable {𝓟 : Set (ProbabilityMeasure Ω)} {X : Ω → ℝ} {x : ι → ℝ}
    (h : IsBayesExperiment 𝓟 X x) (h𝓟 : 𝓟.Nonempty) : Countable ι := by
  obtain ⟨P, hP⟩ := h𝓟; have hiff := isBayesExperiment_iff.mp h
  have hdisj : Pairwise (Disjoint on fun i : ι ↦ X ⁻¹' {x i}) := fun _ _ hij ↦
    Disjoint.preimage X (Set.disjoint_singleton.mpr (hiff.2.1.ne hij))
  have hcnt := Measure.countable_meas_pos_of_disjoint_iUnion (μ := (P : Measure Ω))
    (fun i ↦ h.measurableSet_fiber i) hdisj
  have heq : {i : ι | 0 < (P : Measure Ω) (X ⁻¹' {x i})} = Set.univ :=
    Set.eq_univ_of_forall fun i ↦ pos_iff_ne_zero.mpr (hiff.2.2.2 P hP i)
  rw [heq] at hcnt; exact Set.countable_univ_iff.mp hcnt

private lemma IsBayesExperiment.tsum_ennreal_inter_fiber {𝓟 : Set (ProbabilityMeasure Ω)}
    {X : Ω → ℝ} {x : ι → ℝ} (h : IsBayesExperiment 𝓟 X x) {P : ProbabilityMeasure Ω}
    (hP : P ∈ 𝓟) {A : Set Ω} (hA : MeasurableSet A) :
    ∑' i : ι, (P : Measure Ω) (A ∩ X ⁻¹' {x i}) = (P : Measure Ω) A := by
  have hcnt : Countable ι := h.countable ⟨P, hP⟩; have hiff := isBayesExperiment_iff.mp h
  have hdisj : Pairwise (Disjoint on fun i : ι ↦ A ∩ X ⁻¹' {x i}) := fun _ _ hij ↦
    (Disjoint.preimage X (Set.disjoint_singleton.mpr (hiff.2.1.ne hij))).mono
      Set.inter_subset_right Set.inter_subset_right
  have hunion : (⋃ i : ι, A ∩ X ⁻¹' {x i}) = A ∩ X ⁻¹' Set.range x := by
    ext ω; simp [Set.mem_iUnion, Set.mem_range, eq_comm]
  have hconull : (P : Measure Ω) (X ⁻¹' Set.range x)ᶜ = 0 :=
    (prob_compl_eq_zero_iff (hiff.1 (Set.countable_range x).measurableSet)).mpr (hiff.2.2.1 P hP)
  rw [← measure_iUnion hdisj (fun i ↦ hA.inter (h.measurableSet_fiber i)), hunion,
    measure_inter_conull hconull]

/-- Summability of `i ↦ P.real (A ∩ X ⁻¹' {x i})` for `P ∈ 𝓟` and measurable `A`. -/
theorem IsBayesExperiment.summable_inter_fiber {𝓟 : Set (ProbabilityMeasure Ω)} {X : Ω → ℝ}
    {x : ι → ℝ} (h : IsBayesExperiment 𝓟 X x) {P : ProbabilityMeasure Ω} (hP : P ∈ 𝓟)
    {A : Set Ω} (hA : MeasurableSet A) :
    Summable (fun i : ι ↦ (P : Measure Ω).real (A ∩ X ⁻¹' {x i})) := by
  have htop : ∑' i : ι, (P : Measure Ω) (A ∩ X ⁻¹' {x i}) ≠ ∞ := by
    rw [h.tsum_ennreal_inter_fiber hP hA]; exact measure_ne_top _ _
  exact NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp
    (by simpa [ENNReal.coe_toNNReal (measure_ne_top _ _)] using htop))
/-- Summability of `i ↦ P.real (X ⁻¹' {x i})` for `P ∈ 𝓟`. -/
theorem IsBayesExperiment.summable_fiber {𝓟 : Set (ProbabilityMeasure Ω)} {X : Ω → ℝ} {x : ι → ℝ}
    (h : IsBayesExperiment 𝓟 X x) {P : ProbabilityMeasure Ω} (hP : P ∈ 𝓟) :
    Summable (fun i : ι ↦ (P : Measure Ω).real (X ⁻¹' {x i})) := by
  simpa using h.summable_inter_fiber hP MeasurableSet.univ
/-- Real fiber probabilities `P.real (X ⁻¹' {x i})` of an `IsBayesExperiment` sum to `1`. -/
theorem IsBayesExperiment.tsum_fiber_eq_one {𝓟 : Set (ProbabilityMeasure Ω)} {X : Ω → ℝ}
    {x : ι → ℝ} (h : IsBayesExperiment 𝓟 X x) {P : ProbabilityMeasure Ω} (hP : P ∈ 𝓟) :
    ∑' i : ι, (P : Measure Ω).real (X ⁻¹' {x i}) = 1 := by
  have hsum := congrArg ENNReal.toReal (h.tsum_ennreal_inter_fiber hP MeasurableSet.univ)
  rw [ENNReal.tsum_toReal_eq (fun _ ↦ measure_ne_top _ _)] at hsum
  simpa [measureReal_def, probReal_univ] using hsum

private lemma cond_mul_fiber_eq_inter {𝓟 : Set (ProbabilityMeasure Ω)} {X : Ω → ℝ} {x : ι → ℝ}
    (h : IsBayesExperiment 𝓟 X x) {P : ProbabilityMeasure Ω} (hP : P ∈ 𝓟) (A : Set Ω) (i : ι) :
    ((P : Measure Ω)[|X ⁻¹' {x i}]).real A * (P : Measure Ω).real (X ⁻¹' {x i}) =
      (P : Measure Ω).real (A ∩ X ⁻¹' {x i}) := by
  rw [cond_measureReal_eq_div P (h.measurableSet_fiber i) A,
    div_mul_cancel₀ _ (h.measureReal_fiber_pos hP i).ne']

/-- Summability of `i ↦ P(A | X = x i) * P(X = x i)` for `P ∈ 𝓟` and measurable `A`. -/
theorem IsBayesExperiment.summable_cond_mul_fiber {𝓟 : Set (ProbabilityMeasure Ω)} {X : Ω → ℝ}
    {x : ι → ℝ} (h : IsBayesExperiment 𝓟 X x) {P : ProbabilityMeasure Ω} (hP : P ∈ 𝓟)
    {A : Set Ω} (hA : MeasurableSet A) : Summable (fun i : ι ↦
      ((P : Measure Ω)[|X ⁻¹' {x i}]).real A * (P : Measure Ω).real (X ⁻¹' {x i})) := by
  simpa only [cond_mul_fiber_eq_inter h hP A] using h.summable_inter_fiber hP hA
/-- **Countable law of total probability**: `∑' i, P(A | X = x i) * P(X = x i) = P(A)`. -/
theorem IsBayesExperiment.tsum_cond_mul_fiber_eq {𝓟 : Set (ProbabilityMeasure Ω)} {X : Ω → ℝ}
    {x : ι → ℝ} (h : IsBayesExperiment 𝓟 X x) {P : ProbabilityMeasure Ω} (hP : P ∈ 𝓟)
    {A : Set Ω} (hA : MeasurableSet A) :
    ∑' i : ι, ((P : Measure Ω)[|X ⁻¹' {x i}]).real A * (P : Measure Ω).real (X ⁻¹' {x i}) =
      (P : Measure Ω).real A := by
  simp_rw [cond_mul_fiber_eq_inter h hP A]
  have hsum := congrArg ENNReal.toReal (h.tsum_ennreal_inter_fiber hP hA)
  rw [ENNReal.tsum_toReal_eq (fun _ ↦ measure_ne_top _ _)] at hsum
  simpa only [measureReal_def] using hsum

/-- **Strict pointwise Bayes constriction**. -/
def StrictPointwiseConstrictsBayes (𝓟 : Set (ProbabilityMeasure Ω)) (A : Set Ω) (X : Ω → ℝ)
    (x : ι → ℝ) : Prop :=
  ∃ S : Set ℝ, MeasurableSet S ∧ (∀ P ∈ 𝓟, (P : Measure Ω) (X ⁻¹' S) = 1) ∧
    ∀ i : ι, x i ∈ S → StrictConstrictsCredal 𝓟
      (fun B ↦ bayesLowerProb 𝓟 B (X ⁻¹' {x i})) (fun B ↦ bayesUpperProb 𝓟 B (X ⁻¹' {x i})) A
/-- Definitional unfolding of `StrictPointwiseConstrictsBayes`. -/
theorem strictPointwiseConstrictsBayes_def (𝓟 : Set (ProbabilityMeasure Ω)) (A : Set Ω)
    (X : Ω → ℝ) (x : ι → ℝ) : StrictPointwiseConstrictsBayes 𝓟 A X x =
      (∃ S : Set ℝ, MeasurableSet S ∧ (∀ P ∈ 𝓟, (P : Measure Ω) (X ⁻¹' S) = 1) ∧
        ∀ i : ι, x i ∈ S → StrictConstrictsCredal 𝓟 (fun B ↦ bayesLowerProb 𝓟 B (X ⁻¹' {x i}))
          (fun B ↦ bayesUpperProb 𝓟 B (X ⁻¹' {x i})) A) := by rfl
@[simp, grind =] theorem strictPointwiseConstrictsBayes_iff {𝓟 : Set (ProbabilityMeasure Ω)}
    {A : Set Ω} {X : Ω → ℝ} {x : ι → ℝ} : StrictPointwiseConstrictsBayes 𝓟 A X x ↔
      ∃ S : Set ℝ, MeasurableSet S ∧ (∀ P ∈ 𝓟, (P : Measure Ω) (X ⁻¹' S) = 1) ∧
        ∀ i : ι, x i ∈ S → credalLowerProb 𝓟 A < bayesLowerProb 𝓟 A (X ⁻¹' {x i}) ∧
          bayesUpperProb 𝓟 A (X ⁻¹' {x i}) < credalUpperProb 𝓟 A := by
  simp [strictPointwiseConstrictsBayes_def]

/-- **Weak pointwise Bayes constriction**. -/
def WeakPointwiseConstrictsBayes (𝓟 : Set (ProbabilityMeasure Ω)) (A : Set Ω) (X : Ω → ℝ)
    (x : ι → ℝ) : Prop :=
  ∃ S : Set ℝ, MeasurableSet S ∧ (∀ P ∈ 𝓟, (P : Measure Ω) (X ⁻¹' S) = 1) ∧
    ∀ i : ι, x i ∈ S → WeakConstrictsCredal 𝓟
      (fun B ↦ bayesLowerProb 𝓟 B (X ⁻¹' {x i})) (fun B ↦ bayesUpperProb 𝓟 B (X ⁻¹' {x i})) A
/-- Definitional unfolding of `WeakPointwiseConstrictsBayes`. -/
theorem weakPointwiseConstrictsBayes_def (𝓟 : Set (ProbabilityMeasure Ω)) (A : Set Ω)
    (X : Ω → ℝ) (x : ι → ℝ) : WeakPointwiseConstrictsBayes 𝓟 A X x =
      (∃ S : Set ℝ, MeasurableSet S ∧ (∀ P ∈ 𝓟, (P : Measure Ω) (X ⁻¹' S) = 1) ∧
        ∀ i : ι, x i ∈ S → WeakConstrictsCredal 𝓟 (fun B ↦ bayesLowerProb 𝓟 B (X ⁻¹' {x i}))
          (fun B ↦ bayesUpperProb 𝓟 B (X ⁻¹' {x i})) A) := by rfl
@[simp, grind =] theorem weakPointwiseConstrictsBayes_iff {𝓟 : Set (ProbabilityMeasure Ω)}
    {A : Set Ω} {X : Ω → ℝ} {x : ι → ℝ} : WeakPointwiseConstrictsBayes 𝓟 A X x ↔
      ∃ S : Set ℝ, MeasurableSet S ∧ (∀ P ∈ 𝓟, (P : Measure Ω) (X ⁻¹' S) = 1) ∧
        ∀ i : ι, x i ∈ S → (credalLowerProb 𝓟 A < bayesLowerProb 𝓟 A (X ⁻¹' {x i}) ∧
            bayesUpperProb 𝓟 A (X ⁻¹' {x i}) ≤ credalUpperProb 𝓟 A) ∨
          (credalLowerProb 𝓟 A ≤ bayesLowerProb 𝓟 A (X ⁻¹' {x i}) ∧
            bayesUpperProb 𝓟 A (X ⁻¹' {x i}) < credalUpperProb 𝓟 A) := by
  simp [weakPointwiseConstrictsBayes_def]

/-- Strict pointwise Bayes constriction implies weak pointwise Bayes constriction. -/
theorem StrictPointwiseConstrictsBayes.weakPointwiseConstrictsBayes
    {𝓟 : Set (ProbabilityMeasure Ω)} {A : Set Ω} {X : Ω → ℝ} {x : ι → ℝ}
    (h : StrictPointwiseConstrictsBayes 𝓟 A X x) : WeakPointwiseConstrictsBayes 𝓟 A X x := by
  rw [strictPointwiseConstrictsBayes_def] at h; rcases h with ⟨S, hS, hprob, hcon⟩
  exact weakPointwiseConstrictsBayes_def 𝓟 A X x ▸
    ⟨S, hS, hprob, fun i hi ↦ (hcon i hi).weakConstrictsCredal⟩

/-- **Strict mere pointwise Bayes constriction**. -/
def StrictMerelyPointwiseConstrictsBayes (𝓟 : Set (ProbabilityMeasure Ω)) (A : Set Ω) (X : Ω → ℝ)
    (x : ι → ℝ) : Prop :=
  StrictPointwiseConstrictsBayes 𝓟 A X x ∧
    sInf (Set.range fun i : ι ↦ bayesLowerProb 𝓟 A (X ⁻¹' {x i})) = credalLowerProb 𝓟 A ∧
    sSup (Set.range fun i : ι ↦ bayesUpperProb 𝓟 A (X ⁻¹' {x i})) = credalUpperProb 𝓟 A
/-- Definitional unfolding of `StrictMerelyPointwiseConstrictsBayes`. -/
theorem strictMerelyPointwiseConstrictsBayes_def (𝓟 : Set (ProbabilityMeasure Ω)) (A : Set Ω)
    (X : Ω → ℝ) (x : ι → ℝ) : StrictMerelyPointwiseConstrictsBayes 𝓟 A X x =
      (StrictPointwiseConstrictsBayes 𝓟 A X x ∧
        sInf (Set.range fun i : ι ↦ bayesLowerProb 𝓟 A (X ⁻¹' {x i})) = credalLowerProb 𝓟 A ∧
        sSup (Set.range fun i : ι ↦ bayesUpperProb 𝓟 A (X ⁻¹' {x i})) = credalUpperProb 𝓟 A) := by
  rfl
@[simp, grind =] theorem strictMerelyPointwiseConstrictsBayes_iff {𝓟 : Set (ProbabilityMeasure Ω)}
    {A : Set Ω} {X : Ω → ℝ} {x : ι → ℝ} : StrictMerelyPointwiseConstrictsBayes 𝓟 A X x ↔
      (∃ S : Set ℝ, MeasurableSet S ∧ (∀ P ∈ 𝓟, (P : Measure Ω) (X ⁻¹' S) = 1) ∧
          ∀ i : ι, x i ∈ S → credalLowerProb 𝓟 A < bayesLowerProb 𝓟 A (X ⁻¹' {x i}) ∧
            bayesUpperProb 𝓟 A (X ⁻¹' {x i}) < credalUpperProb 𝓟 A) ∧
        sInf (Set.range fun i : ι ↦ bayesLowerProb 𝓟 A (X ⁻¹' {x i})) = credalLowerProb 𝓟 A ∧
        sSup (Set.range fun i : ι ↦ bayesUpperProb 𝓟 A (X ⁻¹' {x i})) = credalUpperProb 𝓟 A := by
  simp [strictMerelyPointwiseConstrictsBayes_def]

/-- **Weak mere pointwise Bayes constriction**. -/
def WeakMerelyPointwiseConstrictsBayes (𝓟 : Set (ProbabilityMeasure Ω)) (A : Set Ω) (X : Ω → ℝ)
    (x : ι → ℝ) : Prop :=
  WeakPointwiseConstrictsBayes 𝓟 A X x ∧
    sInf (Set.range fun i : ι ↦ bayesLowerProb 𝓟 A (X ⁻¹' {x i})) = credalLowerProb 𝓟 A ∧
    sSup (Set.range fun i : ι ↦ bayesUpperProb 𝓟 A (X ⁻¹' {x i})) = credalUpperProb 𝓟 A
/-- Definitional unfolding of `WeakMerelyPointwiseConstrictsBayes`. -/
theorem weakMerelyPointwiseConstrictsBayes_def (𝓟 : Set (ProbabilityMeasure Ω)) (A : Set Ω)
    (X : Ω → ℝ) (x : ι → ℝ) : WeakMerelyPointwiseConstrictsBayes 𝓟 A X x =
      (WeakPointwiseConstrictsBayes 𝓟 A X x ∧
        sInf (Set.range fun i : ι ↦ bayesLowerProb 𝓟 A (X ⁻¹' {x i})) = credalLowerProb 𝓟 A ∧
        sSup (Set.range fun i : ι ↦ bayesUpperProb 𝓟 A (X ⁻¹' {x i})) = credalUpperProb 𝓟 A) := by
  rfl
@[simp, grind =] theorem weakMerelyPointwiseConstrictsBayes_iff {𝓟 : Set (ProbabilityMeasure Ω)}
    {A : Set Ω} {X : Ω → ℝ} {x : ι → ℝ} : WeakMerelyPointwiseConstrictsBayes 𝓟 A X x ↔
      (∃ S : Set ℝ, MeasurableSet S ∧ (∀ P ∈ 𝓟, (P : Measure Ω) (X ⁻¹' S) = 1) ∧
          ∀ i : ι, x i ∈ S → (credalLowerProb 𝓟 A < bayesLowerProb 𝓟 A (X ⁻¹' {x i}) ∧
              bayesUpperProb 𝓟 A (X ⁻¹' {x i}) ≤ credalUpperProb 𝓟 A) ∨
            (credalLowerProb 𝓟 A ≤ bayesLowerProb 𝓟 A (X ⁻¹' {x i}) ∧
              bayesUpperProb 𝓟 A (X ⁻¹' {x i}) < credalUpperProb 𝓟 A)) ∧
        sInf (Set.range fun i : ι ↦ bayesLowerProb 𝓟 A (X ⁻¹' {x i})) = credalLowerProb 𝓟 A ∧
        sSup (Set.range fun i : ι ↦ bayesUpperProb 𝓟 A (X ⁻¹' {x i})) = credalUpperProb 𝓟 A := by
  simp [weakMerelyPointwiseConstrictsBayes_def]

/-- Strict mere pointwise Bayes constriction implies weak mere pointwise Bayes constriction. -/
theorem StrictMerelyPointwiseConstrictsBayes.weakMerelyPointwiseConstrictsBayes
    {𝓟 : Set (ProbabilityMeasure Ω)} {A : Set Ω} {X : Ω → ℝ} {x : ι → ℝ}
    (h : StrictMerelyPointwiseConstrictsBayes 𝓟 A X x) :
    WeakMerelyPointwiseConstrictsBayes 𝓟 A X x := by
  rw [strictMerelyPointwiseConstrictsBayes_def] at h
  exact weakMerelyPointwiseConstrictsBayes_def 𝓟 A X x ▸ ⟨h.1.weakPointwiseConstrictsBayes, h.2⟩

/-- **Strict uniform Bayes constriction** across experiment `(X, x)`. -/
def StrictUniformConstrictsBayes (𝓟 : Set (ProbabilityMeasure Ω)) (A : Set Ω) (X : Ω → ℝ)
    (x : ι → ℝ) : Prop :=
  StrictConstrictsCredal 𝓟
    (fun B ↦ sInf (Set.range fun i : ι ↦ bayesLowerProb 𝓟 B (X ⁻¹' {x i})))
    (fun B ↦ sSup (Set.range fun i : ι ↦ bayesUpperProb 𝓟 B (X ⁻¹' {x i}))) A
/-- Definitional unfolding of `StrictUniformConstrictsBayes`. -/
theorem strictUniformConstrictsBayes_def (𝓟 : Set (ProbabilityMeasure Ω)) (A : Set Ω)
    (X : Ω → ℝ) (x : ι → ℝ) : StrictUniformConstrictsBayes 𝓟 A X x = StrictConstrictsCredal 𝓟
      (fun B ↦ sInf (Set.range fun i : ι ↦ bayesLowerProb 𝓟 B (X ⁻¹' {x i})))
      (fun B ↦ sSup (Set.range fun i : ι ↦ bayesUpperProb 𝓟 B (X ⁻¹' {x i}))) A := by rfl
@[simp, grind =] theorem strictUniformConstrictsBayes_iff {𝓟 : Set (ProbabilityMeasure Ω)}
    {A : Set Ω} {X : Ω → ℝ} {x : ι → ℝ} : StrictUniformConstrictsBayes 𝓟 A X x ↔
      credalLowerProb 𝓟 A < sInf (Set.range fun i : ι ↦ bayesLowerProb 𝓟 A (X ⁻¹' {x i})) ∧
        sSup (Set.range fun i : ι ↦ bayesUpperProb 𝓟 A (X ⁻¹' {x i})) <
          credalUpperProb 𝓟 A := by
  simp [strictUniformConstrictsBayes_def]

/-- **Weak uniform Bayes constriction** across experiment `(X, x)`. -/
def WeakUniformConstrictsBayes (𝓟 : Set (ProbabilityMeasure Ω)) (A : Set Ω) (X : Ω → ℝ)
    (x : ι → ℝ) : Prop :=
  WeakConstrictsCredal 𝓟
    (fun B ↦ sInf (Set.range fun i : ι ↦ bayesLowerProb 𝓟 B (X ⁻¹' {x i})))
    (fun B ↦ sSup (Set.range fun i : ι ↦ bayesUpperProb 𝓟 B (X ⁻¹' {x i}))) A
/-- Definitional unfolding of `WeakUniformConstrictsBayes`. -/
theorem weakUniformConstrictsBayes_def (𝓟 : Set (ProbabilityMeasure Ω)) (A : Set Ω)
    (X : Ω → ℝ) (x : ι → ℝ) : WeakUniformConstrictsBayes 𝓟 A X x = WeakConstrictsCredal 𝓟
      (fun B ↦ sInf (Set.range fun i : ι ↦ bayesLowerProb 𝓟 B (X ⁻¹' {x i})))
      (fun B ↦ sSup (Set.range fun i : ι ↦ bayesUpperProb 𝓟 B (X ⁻¹' {x i}))) A := by rfl
@[simp, grind =] theorem weakUniformConstrictsBayes_iff {𝓟 : Set (ProbabilityMeasure Ω)}
    {A : Set Ω} {X : Ω → ℝ} {x : ι → ℝ} : WeakUniformConstrictsBayes 𝓟 A X x ↔
      (credalLowerProb 𝓟 A < sInf (Set.range fun i : ι ↦ bayesLowerProb 𝓟 A (X ⁻¹' {x i})) ∧
          sSup (Set.range fun i : ι ↦ bayesUpperProb 𝓟 A (X ⁻¹' {x i})) ≤ credalUpperProb 𝓟 A) ∨
        (credalLowerProb 𝓟 A ≤ sInf (Set.range fun i : ι ↦ bayesLowerProb 𝓟 A (X ⁻¹' {x i})) ∧
          sSup (Set.range fun i : ι ↦ bayesUpperProb 𝓟 A (X ⁻¹' {x i})) <
            credalUpperProb 𝓟 A) := by
  simp [weakUniformConstrictsBayes_def]

/-- Strict uniform Bayes constriction implies weak uniform Bayes constriction. -/
theorem StrictUniformConstrictsBayes.weakUniformConstrictsBayes
    {𝓟 : Set (ProbabilityMeasure Ω)} {A : Set Ω} {X : Ω → ℝ} {x : ι → ℝ}
    (h : StrictUniformConstrictsBayes 𝓟 A X x) : WeakUniformConstrictsBayes 𝓟 A X x := by
  rw [strictUniformConstrictsBayes_def] at h
  exact weakUniformConstrictsBayes_def 𝓟 A X x ▸ h.weakConstrictsCredal

private lemma mem_conull_of_isBayesExperiment {𝓟 : Set (ProbabilityMeasure Ω)} {X : Ω → ℝ}
    {x : ι → ℝ} (hexp : IsBayesExperiment 𝓟 X x) (h𝓟 : 𝓟.Nonempty) {S : Set ℝ}
    (hS : MeasurableSet S) (hprob : ∀ P ∈ 𝓟, (P : Measure Ω) (X ⁻¹' S) = 1) (i : ι) :
    x i ∈ S := by
  obtain ⟨P, hP⟩ := h𝓟; have hiff := isBayesExperiment_iff.mp hexp; by_contra hni
  have hsub : X ⁻¹' {x i} ⊆ (X ⁻¹' S)ᶜ := fun _ hω hωS ↦ hni (hω ▸ hωS)
  exact hiff.2.2.2 P hP i (measure_mono_null hsub
    ((prob_compl_eq_zero_iff (hiff.1 hS)).mpr (hprob P hP)))

/-- On a nonempty `𝓟`, an `IsBayesExperiment` strictly pointwise constricts `A` iff every fiber
`X ⁻¹' {x i}` strictly constricts `A`. -/
theorem IsBayesExperiment.strictPointwiseConstrictsBayes_iff_forall
    {𝓟 : Set (ProbabilityMeasure Ω)} {A : Set Ω} {X : Ω → ℝ} {x : ι → ℝ}
    (hexp : IsBayesExperiment 𝓟 X x) (h𝓟 : 𝓟.Nonempty) :
    StrictPointwiseConstrictsBayes 𝓟 A X x ↔
      ∀ i : ι, credalLowerProb 𝓟 A < bayesLowerProb 𝓟 A (X ⁻¹' {x i}) ∧
        bayesUpperProb 𝓟 A (X ⁻¹' {x i}) < credalUpperProb 𝓟 A := by
  rw [strictPointwiseConstrictsBayes_iff]
  exact ⟨fun ⟨S, hS, hprob, hcon⟩ i ↦ hcon i (mem_conull_of_isBayesExperiment hexp h𝓟 hS hprob i),
    fun hall ↦ ⟨Set.univ, MeasurableSet.univ, fun _ _ ↦ by simp, fun i _ ↦ hall i⟩⟩

/-- On a nonempty `𝓟`, an `IsBayesExperiment` weakly pointwise constricts `A` iff every fiber
`X ⁻¹' {x i}` weakly constricts `A`. -/
theorem IsBayesExperiment.weakPointwiseConstrictsBayes_iff_forall
    {𝓟 : Set (ProbabilityMeasure Ω)} {A : Set Ω} {X : Ω → ℝ} {x : ι → ℝ}
    (hexp : IsBayesExperiment 𝓟 X x) (h𝓟 : 𝓟.Nonempty) :
    WeakPointwiseConstrictsBayes 𝓟 A X x ↔ ∀ i : ι,
      (credalLowerProb 𝓟 A < bayesLowerProb 𝓟 A (X ⁻¹' {x i}) ∧
          bayesUpperProb 𝓟 A (X ⁻¹' {x i}) ≤ credalUpperProb 𝓟 A) ∨
        (credalLowerProb 𝓟 A ≤ bayesLowerProb 𝓟 A (X ⁻¹' {x i}) ∧
          bayesUpperProb 𝓟 A (X ⁻¹' {x i}) < credalUpperProb 𝓟 A) := by
  rw [weakPointwiseConstrictsBayes_iff]
  exact ⟨fun ⟨S, hS, hprob, hcon⟩ i ↦ hcon i (mem_conull_of_isBayesExperiment hexp h𝓟 hS hprob i),
    fun hall ↦ ⟨Set.univ, MeasurableSet.univ, fun _ _ ↦ by simp, fun i _ ↦ hall i⟩⟩

private lemma bddBelow_range_bayesLowerProb (𝓟 : Set (ProbabilityMeasure Ω)) (A : Set Ω)
    (X : Ω → ℝ) (x : ι → ℝ) :
    BddBelow (Set.range fun i : ι ↦ bayesLowerProb 𝓟 A (X ⁻¹' {x i})) :=
  ⟨0, by rintro _ ⟨i, rfl⟩; exact bayesLowerProb_nonneg 𝓟 A (X ⁻¹' {x i})⟩

private lemma bddAbove_range_bayesUpperProb (𝓟 : Set (ProbabilityMeasure Ω)) (A : Set Ω)
    (X : Ω → ℝ) (x : ι → ℝ) :
    BddAbove (Set.range fun i : ι ↦ bayesUpperProb 𝓟 A (X ⁻¹' {x i})) :=
  ⟨1, by rintro _ ⟨i, rfl⟩; exact bayesUpperProb_le_one 𝓟 A (X ⁻¹' {x i})⟩

/-- Strict uniform Bayes constriction implies strict pointwise Bayes constriction. -/
theorem StrictUniformConstrictsBayes.strictPointwiseConstrictsBayes
    {𝓟 : Set (ProbabilityMeasure Ω)} {A : Set Ω} {X : Ω → ℝ} {x : ι → ℝ}
    (h : StrictUniformConstrictsBayes 𝓟 A X x) (h𝓟 : 𝓟.Nonempty)
    (hexp : IsBayesExperiment 𝓟 X x) : StrictPointwiseConstrictsBayes 𝓟 A X x := by
  rw [strictUniformConstrictsBayes_iff] at h
  rw [hexp.strictPointwiseConstrictsBayes_iff_forall h𝓟]; intro i
  exact ⟨h.1.trans_le (csInf_le (bddBelow_range_bayesLowerProb 𝓟 A X x) ⟨i, rfl⟩),
    (le_csSup (bddAbove_range_bayesUpperProb 𝓟 A X x) ⟨i, rfl⟩).trans_lt h.2⟩

/-- Weak uniform Bayes constriction implies weak pointwise Bayes constriction. -/
theorem WeakUniformConstrictsBayes.weakPointwiseConstrictsBayes
    {𝓟 : Set (ProbabilityMeasure Ω)} {A : Set Ω} {X : Ω → ℝ} {x : ι → ℝ}
    (h : WeakUniformConstrictsBayes 𝓟 A X x) (h𝓟 : 𝓟.Nonempty)
    (hexp : IsBayesExperiment 𝓟 X x) : WeakPointwiseConstrictsBayes 𝓟 A X x := by
  rw [weakUniformConstrictsBayes_iff] at h
  rw [hexp.weakPointwiseConstrictsBayes_iff_forall h𝓟]; intro i
  have hlow := csInf_le (bddBelow_range_bayesLowerProb 𝓟 A X x) ⟨i, rfl⟩
  have hup := le_csSup (bddAbove_range_bayesUpperProb 𝓟 A X x) ⟨i, rfl⟩
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1.trans_le hlow, hup.trans h2⟩
  · exact Or.inr ⟨h1.trans hlow, hup.trans_lt h2⟩

end BayesExperiments

/-! ### 2. Conditional deviation symmetry -/

section ConditionalDeviation
variable {Ω ι : Type*} [MeasurableSpace Ω]

/-- Event where Kolmogorov's `σ(X)`-conditional probability of `A` strictly exceeds `P(A)`. -/
noncomputable def condExpPosEvent (P : ProbabilityMeasure Ω) (A : Set Ω) (X : Ω → ℝ) : Set Ω :=
  {ω : Ω | (P : Measure Ω).real A <
    ((P : Measure Ω)[A.indicator (1 : Ω → ℝ) | MeasurableSpace.comap X inferInstance]) ω}
/-- Definitional unfolding of `condExpPosEvent`. -/
theorem condExpPosEvent_def (P : ProbabilityMeasure Ω) (A : Set Ω) (X : Ω → ℝ) :
    condExpPosEvent P A X = {ω : Ω | (P : Measure Ω).real A < ((P : Measure Ω)[A.indicator
      (1 : Ω → ℝ) | MeasurableSpace.comap X inferInstance]) ω} := by rfl
@[simp, grind =] theorem mem_condExpPosEvent_iff {P : ProbabilityMeasure Ω} {A : Set Ω}
    {X : Ω → ℝ} {ω : Ω} : ω ∈ condExpPosEvent P A X ↔ (P : Measure Ω).real A <
      ((P : Measure Ω)[A.indicator (1 : Ω → ℝ) | MeasurableSpace.comap X inferInstance]) ω := by
  rfl

/-- Event where Kolmogorov's `σ(X)`-conditional probability of `A` is strictly below `P(A)`. -/
noncomputable def condExpNegEvent (P : ProbabilityMeasure Ω) (A : Set Ω) (X : Ω → ℝ) : Set Ω :=
  {ω : Ω | ((P : Measure Ω)[A.indicator (1 : Ω → ℝ) |
    MeasurableSpace.comap X inferInstance]) ω < (P : Measure Ω).real A}
/-- Definitional unfolding of `condExpNegEvent`. -/
theorem condExpNegEvent_def (P : ProbabilityMeasure Ω) (A : Set Ω) (X : Ω → ℝ) :
    condExpNegEvent P A X = {ω : Ω | ((P : Measure Ω)[A.indicator (1 : Ω → ℝ) |
      MeasurableSpace.comap X inferInstance]) ω < (P : Measure Ω).real A} := by rfl
@[simp, grind =] theorem mem_condExpNegEvent_iff {P : ProbabilityMeasure Ω} {A : Set Ω}
    {X : Ω → ℝ} {ω : Ω} : ω ∈ condExpNegEvent P A X ↔ ((P : Measure Ω)[A.indicator (1 : Ω → ℝ) |
      MeasurableSpace.comap X inferInstance]) ω < (P : Measure Ω).real A := by rfl

/-- Measurability of `condExpPosEvent P A X` when `X` is measurable. -/
theorem measurableSet_condExpPosEvent (P : ProbabilityMeasure Ω) (A : Set Ω) {X : Ω → ℝ}
    (hX : Measurable X) : MeasurableSet (condExpPosEvent P A X) := by
  rw [condExpPosEvent_def]
  have hm : StronglyMeasurable ((P : Measure Ω)[A.indicator (1 : Ω → ℝ) |
      MeasurableSpace.comap X inferInstance]) := stronglyMeasurable_condExp.mono hX.comap_le
  exact hm.measurable measurableSet_Ioi
/-- Measurability of `condExpNegEvent P A X` when `X` is measurable. -/
theorem measurableSet_condExpNegEvent (P : ProbabilityMeasure Ω) (A : Set Ω) {X : Ω → ℝ}
    (hX : Measurable X) : MeasurableSet (condExpNegEvent P A X) := by
  rw [condExpNegEvent_def]
  have hm : StronglyMeasurable ((P : Measure Ω)[A.indicator (1 : Ω → ℝ) |
      MeasurableSpace.comap X inferInstance]) := stronglyMeasurable_condExp.mono hX.comap_le
  exact hm.measurable measurableSet_Iio

private lemma measure_lt_zero_of_integral_eq {μ : Measure Ω} {f g : Ω → ℝ} (hf : Integrable f μ)
    (hg : Integrable g μ) (heq : ∫ ω, f ω ∂μ = ∫ ω, g ω ∂μ) (hgt : μ {ω : Ω | g ω < f ω} = 0) :
    μ {ω : Ω | f ω < g ω} = 0 := by
  have hae_le : f ≤ᵐ[μ] g := by rw [Filter.EventuallyLE, ae_iff]; simpa only [not_le] using hgt
  exact measure_mono_null (fun _ hω ↦ ne_of_lt hω)
    (ae_iff.mp ((integral_eq_iff_of_ae_le hf hg hae_le).mp heq))

private lemma measureReal_pos_iff_ne_zero (P : ProbabilityMeasure Ω) (s : Set Ω) :
    0 < (P : Measure Ω).real s ↔ (P : Measure Ω) s ≠ 0 := by
  rw [measureReal_nonneg.lt_iff_ne', Ne, measureReal_eq_zero_iff]

/-- **Kolmogorov conditional deviation symmetry**:
`P(condExpPosEvent P A X) > 0 ↔ P(condExpNegEvent P A X) > 0`. -/
theorem condExpPosEvent_measureReal_pos_iff (P : ProbabilityMeasure Ω) {A : Set Ω}
    (hA : MeasurableSet A) {X : Ω → ℝ} (hX : Measurable X) :
    0 < (P : Measure Ω).real (condExpPosEvent P A X) ↔
      0 < (P : Measure Ω).real (condExpNegEvent P A X) := by
  let μ : Measure Ω := (P : Measure Ω)
  let g : Ω → ℝ := μ[A.indicator (1 : Ω → ℝ) | MeasurableSpace.comap X inferInstance]
  have hint_eq : ∫ ω, g ω ∂μ = ∫ ω, μ.real A ∂μ := by
    dsimp only [g]; rw [integral_condExp hX.comap_le, integral_indicator_one hA, integral_const,
      smul_eq_mul, probReal_univ, one_mul]
  rw [measureReal_pos_iff_ne_zero, measureReal_pos_iff_ne_zero, condExpPosEvent_def,
    condExpNegEvent_def]
  exact ⟨fun hpos hneg ↦ hpos (measure_lt_zero_of_integral_eq (integrable_const _)
      integrable_condExp hint_eq.symm hneg),
    fun hneg hpos ↦ hneg (measure_lt_zero_of_integral_eq integrable_condExp
      (integrable_const _) hint_eq hpos)⟩

/-- Union of outcome fibers `X ⁻¹' {x i}` where `P(A | X = x i) > P(A)`. -/
noncomputable def bayesPosEvent (P : ProbabilityMeasure Ω) (A : Set Ω) (X : Ω → ℝ) (x : ι → ℝ) :
    Set Ω :=
  ⋃ (i : ι) (_ : (P : Measure Ω).real A < ((P : Measure Ω)[|X ⁻¹' {x i}]).real A), X ⁻¹' {x i}
/-- Definitional unfolding of `bayesPosEvent`. -/
theorem bayesPosEvent_def (P : ProbabilityMeasure Ω) (A : Set Ω) (X : Ω → ℝ) (x : ι → ℝ) :
    bayesPosEvent P A X x = ⋃ (i : ι) (_ : (P : Measure Ω).real A <
      ((P : Measure Ω)[|X ⁻¹' {x i}]).real A), X ⁻¹' {x i} := by rfl
@[simp, grind =] theorem mem_bayesPosEvent_iff {P : ProbabilityMeasure Ω} {A : Set Ω} {X : Ω → ℝ}
    {x : ι → ℝ} {ω : Ω} : ω ∈ bayesPosEvent P A X x ↔
      ∃ i : ι, (P : Measure Ω).real A < ((P : Measure Ω)[|X ⁻¹' {x i}]).real A ∧ X ω = x i := by
  simp [bayesPosEvent_def]

/-- Union of outcome fibers `X ⁻¹' {x i}` where `P(A | X = x i) < P(A)`. -/
noncomputable def bayesNegEvent (P : ProbabilityMeasure Ω) (A : Set Ω) (X : Ω → ℝ) (x : ι → ℝ) :
    Set Ω :=
  ⋃ (i : ι) (_ : ((P : Measure Ω)[|X ⁻¹' {x i}]).real A < (P : Measure Ω).real A), X ⁻¹' {x i}
/-- Definitional unfolding of `bayesNegEvent`. -/
theorem bayesNegEvent_def (P : ProbabilityMeasure Ω) (A : Set Ω) (X : Ω → ℝ) (x : ι → ℝ) :
    bayesNegEvent P A X x = ⋃ (i : ι) (_ : ((P : Measure Ω)[|X ⁻¹' {x i}]).real A <
      (P : Measure Ω).real A), X ⁻¹' {x i} := by rfl
@[simp, grind =] theorem mem_bayesNegEvent_iff {P : ProbabilityMeasure Ω} {A : Set Ω} {X : Ω → ℝ}
    {x : ι → ℝ} {ω : Ω} : ω ∈ bayesNegEvent P A X x ↔
      ∃ i : ι, ((P : Measure Ω)[|X ⁻¹' {x i}]).real A < (P : Measure Ω).real A ∧ X ω = x i := by
  simp [bayesNegEvent_def]

private lemma measureReal_biUnion_fiber_pos_iff {P : ProbabilityMeasure Ω} {X : Ω → ℝ} {x : ι → ℝ}
    (hexp : IsBayesExperiment {P} X x) (p : ι → Prop) :
    0 < (P : Measure Ω).real (⋃ (i : ι) (_ : p i), X ⁻¹' {x i}) ↔ ∃ i : ι, p i := by
  constructor
  · intro hpos; by_contra! hall
    have hemp : (⋃ (i : ι) (_ : p i), X ⁻¹' {x i}) = ∅ :=
      Set.iUnion_eq_empty.mpr fun i ↦ Set.iUnion_eq_empty.mpr fun hi ↦ absurd hi (hall i)
    rw [hemp, measureReal_empty] at hpos; exact lt_irrefl 0 hpos
  · rintro ⟨i, hi⟩
    exact (hexp.measureReal_fiber_pos rfl i).trans_le
      (measureReal_mono (Set.subset_iUnion₂ (s := fun j _ ↦ X ⁻¹' {x j}) i hi)
        (measure_ne_top (P : Measure Ω) _))

private lemma exists_lt_of_tsum_eq {w f g : ι → ℝ} (hw : ∀ i, 0 < w i)
    (hf : Summable fun i ↦ f i * w i) (hg : Summable fun i ↦ g i * w i)
    (heq : ∑' i, f i * w i = ∑' i, g i * w i) (hex : ∃ i, f i < g i) : ∃ i, g i < f i := by
  rcases hex with ⟨i₀, hi₀⟩; by_contra! hall
  have hle : ∀ i, f i * w i ≤ g i * w i := fun i ↦ mul_le_mul_of_nonneg_right (hall i) (hw i).le
  have hlt := hasSum_lt hle (mul_lt_mul_of_pos_right hi₀ (hw i₀)) hf.hasSum hg.hasSum
  rw [← hf.hasSum.tsum_eq, ← hg.hasSum.tsum_eq, heq] at hlt; exact lt_irrefl _ hlt

/-- **Discrete Bayes conditional deviation symmetry**:
`P(bayesPosEvent P A X x) > 0 ↔ P(bayesNegEvent P A X x) > 0`. -/
theorem bayesPosEvent_measureReal_pos_iff (P : ProbabilityMeasure Ω) {A : Set Ω}
    (hA : MeasurableSet A) {X : Ω → ℝ} {x : ι → ℝ} (hexp : IsBayesExperiment {P} X x) :
    0 < (P : Measure Ω).real (bayesPosEvent P A X x) ↔
      0 < (P : Measure Ω).real (bayesNegEvent P A X x) := by
  rw [bayesPosEvent_def, bayesNegEvent_def, measureReal_biUnion_fiber_pos_iff hexp,
    measureReal_biUnion_fiber_pos_iff hexp]
  have hw : ∀ i : ι, 0 < (P : Measure Ω).real (X ⁻¹' {x i}) := hexp.measureReal_fiber_pos rfl
  have htsum_eq : ∑' i : ι, (P : Measure Ω).real A * (P : Measure Ω).real (X ⁻¹' {x i}) =
      ∑' i : ι, ((P : Measure Ω)[|X ⁻¹' {x i}]).real A * (P : Measure Ω).real (X ⁻¹' {x i}) := by
    rw [tsum_mul_left, hexp.tsum_fiber_eq_one rfl, mul_one, hexp.tsum_cond_mul_fiber_eq rfl hA]
  exact ⟨exists_lt_of_tsum_eq hw ((hexp.summable_fiber rfl).mul_left _)
      (hexp.summable_cond_mul_fiber rfl hA) htsum_eq,
    exists_lt_of_tsum_eq hw (hexp.summable_cond_mul_fiber rfl hA)
      ((hexp.summable_fiber rfl).mul_left _) htsum_eq.symm⟩

end ConditionalDeviation

/-! ### 3. Proposition 1: Impossibility of uniform Bayes constriction -/

section Prop1
variable {Ω ι : Type*} [MeasurableSpace Ω]

private lemma not_forall_lower_lt_of_mem {𝓟 : Set (ProbabilityMeasure Ω)} {A : Set Ω}
    (hA : MeasurableSet A) {X : Ω → ℝ} {x : ι → ℝ} (hexp : IsBayesExperiment 𝓟 X x)
    {P : ProbabilityMeasure Ω} (hP : P ∈ 𝓟)
    (hlt : ∀ i : ι, (P : Measure Ω).real A < bayesLowerProb 𝓟 A (X ⁻¹' {x i})) : False := by
  obtain ⟨i₀⟩ := hexp.nonempty ⟨P, hP⟩
  have hiff := (bayesPosEvent_measureReal_pos_iff P hA (hexp.singleton hP)).mp
  rw [bayesPosEvent_def, bayesNegEvent_def, measureReal_biUnion_fiber_pos_iff (hexp.singleton hP),
    measureReal_biUnion_fiber_pos_iff (hexp.singleton hP)] at hiff
  obtain ⟨j, hj⟩ := hiff ⟨i₀, (hlt i₀).trans_le (bayesLowerProb_le_cond_of_mem hP A _)⟩
  exact hj.not_ge ((hlt j).le.trans (bayesLowerProb_le_cond_of_mem hP A _))

private lemma not_forall_lt_upper_of_mem {𝓟 : Set (ProbabilityMeasure Ω)} {A : Set Ω}
    (hA : MeasurableSet A) {X : Ω → ℝ} {x : ι → ℝ} (hexp : IsBayesExperiment 𝓟 X x)
    {P : ProbabilityMeasure Ω} (hP : P ∈ 𝓟)
    (hlt : ∀ i : ι, bayesUpperProb 𝓟 A (X ⁻¹' {x i}) < (P : Measure Ω).real A) : False := by
  obtain ⟨i₀⟩ := hexp.nonempty ⟨P, hP⟩
  have hiff := (bayesPosEvent_measureReal_pos_iff P hA (hexp.singleton hP)).mpr
  rw [bayesPosEvent_def, bayesNegEvent_def, measureReal_biUnion_fiber_pos_iff (hexp.singleton hP),
    measureReal_biUnion_fiber_pos_iff (hexp.singleton hP)] at hiff
  obtain ⟨j, hj⟩ := hiff ⟨i₀, (cond_le_bayesUpperProb_of_mem hP A _).trans_lt (hlt i₀)⟩
  exact hj.not_ge ((cond_le_bayesUpperProb_of_mem hP A _).trans (hlt j).le)

/-- **Proposition 1, discrete form**: if `probValues 𝓟 A` is closed, no
discrete Bayes experiment `(X, x)` weakly uniformly constricts `A`. -/
theorem not_weakUniformConstrictsBayes_of_isClosed {𝓟 : Set (ProbabilityMeasure Ω)} {A : Set Ω}
    (hcl : IsClosed (probValues 𝓟 A)) (hA : MeasurableSet A) {X : Ω → ℝ} {x : ι → ℝ}
    (hexp : IsBayesExperiment 𝓟 X x) : ¬ WeakUniformConstrictsBayes 𝓟 A X x := by
  rw [weakUniformConstrictsBayes_iff]
  rcases 𝓟.eq_empty_or_nonempty with rfl | h𝓟
  · have hemp : ∀ E, bayesCondValues (∅ : Set (ProbabilityMeasure Ω)) A E = ∅ := fun E ↦ by
      rw [bayesCondValues_def, Set.image_empty]
    simp only [credalLowerProb_eq_sInf_probValues, credalUpperProb_eq_sSup_probValues,
      bayesLowerProb_eq_sInf_bayesCondValues, bayesUpperProb_eq_sSup_bayesCondValues,
      probValues_empty, hemp, Real.sInf_empty, Real.sSup_empty]
    rcases isEmpty_or_nonempty ι with hι | hι
    · rw [Set.range_eq_empty]; simp
    · rw [Set.range_const]; simp
  · rintro (⟨hlow, _⟩ | ⟨_, hup⟩)
    · obtain ⟨P, hP, hPeq⟩ := exists_mem_eq_credalLowerProb_of_isClosed h𝓟 hcl
      exact not_forall_lower_lt_of_mem hA hexp hP fun i ↦
        hPeq.symm ▸ hlow.trans_le (csInf_le (bddBelow_range_bayesLowerProb 𝓟 A X x) ⟨i, rfl⟩)
    · obtain ⟨P, hP, hPeq⟩ := exists_mem_eq_credalUpperProb_of_isClosed h𝓟 hcl
      exact not_forall_lt_upper_of_mem hA hexp hP fun i ↦
        hPeq.symm ▸ (le_csSup (bddAbove_range_bayesUpperProb 𝓟 A X x) ⟨i, rfl⟩).trans_lt hup

/-- **Proposition 1, strict discrete form**: if `probValues 𝓟 A` is closed,
no discrete Bayes experiment `(X, x)` strictly uniformly constricts `A`. -/
theorem not_strictUniformConstrictsBayes_of_isClosed {𝓟 : Set (ProbabilityMeasure Ω)} {A : Set Ω}
    (hcl : IsClosed (probValues 𝓟 A)) (hA : MeasurableSet A) {X : Ω → ℝ} {x : ι → ℝ}
    (hexp : IsBayesExperiment 𝓟 X x) : ¬ StrictUniformConstrictsBayes 𝓟 A X x :=
  fun h ↦ not_weakUniformConstrictsBayes_of_isClosed hcl hA hexp h.weakUniformConstrictsBayes

/-- **Proposition 1, general `σ(X)` conditional-expectation form**: if
`probValues 𝓟 A` is closed and `(L', U')` sandwiches every `P ∈ 𝓟`'s conditional expectation
`P[A.indicator 1 | σ(X)]` `P`-a.e., then `(L', U')` cannot weakly constrict `A`. -/
theorem not_weakUniformConstricts_condExp_of_isClosed {𝓟 : Set (ProbabilityMeasure Ω)}
    (h𝓟 : 𝓟.Nonempty) {A : Set Ω} (hcl : IsClosed (probValues 𝓟 A)) (hA : MeasurableSet A)
    {X : Ω → ℝ} (hX : Measurable X) {L' U' : Set Ω → ℝ}
    (hsand : ∀ P ∈ 𝓟, ∀ᵐ ω ∂(P : Measure Ω), L' A ≤ ((P : Measure Ω)[A.indicator (1 : Ω → ℝ) |
      MeasurableSpace.comap X inferInstance]) ω ∧ ((P : Measure Ω)[A.indicator (1 : Ω → ℝ) |
      MeasurableSpace.comap X inferInstance]) ω ≤ U' A) :
    ¬ WeakConstrictsCredal 𝓟 L' U' A := by
  rw [weakConstrictsCredal_iff]
  rintro (⟨hlow, _⟩ | ⟨_, hup⟩)
  · obtain ⟨P, hP, hPeq⟩ := exists_mem_eq_credalLowerProb_of_isClosed h𝓟 hcl
    have hae : ∀ᵐ ω ∂(P : Measure Ω), ω ∈ condExpPosEvent P A X := (hsand P hP).mono fun ω hω ↦
      mem_condExpPosEvent_iff.mpr ((hPeq.trans_lt hlow).trans_le hω.1)
    have hpos : 0 < (P : Measure Ω).real (condExpPosEvent P A X) := by
      have hm := measurableSet_condExpPosEvent P A hX
      have h1 := (prob_compl_eq_zero_iff hm).mp (ae_iff.mp hae)
      rw [measureReal_def, h1, ENNReal.toReal_one]; exact one_pos
    have hneg : (P : Measure Ω).real (condExpNegEvent P A X) = 0 := by
      rw [measureReal_eq_zero_iff]; refine measure_mono_null (fun ω hneg ↦ ?_) (ae_iff.mp hae)
      exact fun hpos ↦ (mem_condExpPosEvent_iff.mp hpos).not_gt (mem_condExpNegEvent_iff.mp hneg)
    linarith [(condExpPosEvent_measureReal_pos_iff P hA hX).mp hpos]
  · obtain ⟨P, hP, hPeq⟩ := exists_mem_eq_credalUpperProb_of_isClosed h𝓟 hcl
    have hae : ∀ᵐ ω ∂(P : Measure Ω), ω ∈ condExpNegEvent P A X := (hsand P hP).mono fun ω hω ↦
      mem_condExpNegEvent_iff.mpr (hω.2.trans_lt (hup.trans_eq hPeq.symm))
    have hneg : 0 < (P : Measure Ω).real (condExpNegEvent P A X) := by
      have hm := measurableSet_condExpNegEvent P A hX
      have h1 := (prob_compl_eq_zero_iff hm).mp (ae_iff.mp hae)
      rw [measureReal_def, h1, ENNReal.toReal_one]; exact one_pos
    have hpos : (P : Measure Ω).real (condExpPosEvent P A X) = 0 := by
      rw [measureReal_eq_zero_iff]; refine measure_mono_null (fun ω hpos ↦ ?_) (ae_iff.mp hae)
      exact fun hneg ↦ (mem_condExpNegEvent_iff.mp hneg).not_gt (mem_condExpPosEvent_iff.mp hpos)
    linarith [(condExpPosEvent_measureReal_pos_iff P hA hX).mpr hneg]

end Prop1

/-! ### 4. Proposition 2: Finite experiments & counterexample -/

section Prop2
variable {Ω ι : Type*} [MeasurableSpace Ω]

private lemma not_forall_lower_lt_of_finite {𝓟 : Set (ProbabilityMeasure Ω)} (h𝓟 : 𝓟.Nonempty)
    [Finite ι] {A : Set Ω} (hA : MeasurableSet A) {X : Ω → ℝ} {x : ι → ℝ}
    (hexp : IsBayesExperiment 𝓟 X x)
    (hlt : ∀ i : ι, credalLowerProb 𝓟 A < bayesLowerProb 𝓟 A (X ⁻¹' {x i})) : False := by
  classical
  let := Fintype.ofFinite ι; have : Nonempty ι := hexp.nonempty h𝓟
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty fun i : ι ↦ bayesLowerProb 𝓟 A (X ⁻¹' {x i})
  have hm_gt : credalLowerProb 𝓟 A < m :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hlt i
  rw [credalLowerProb_eq_sInf_probValues] at hm_gt
  obtain ⟨r, hr, hrm⟩ := exists_lt_of_csInf_lt (probValues_nonempty.mpr h𝓟) hm_gt
  rcases mem_probValues_iff.mp hr with ⟨P, hP, hPeq⟩
  exact not_forall_lower_lt_of_mem hA hexp hP fun i ↦
    (hPeq ▸ hrm).trans_le (Finset.inf'_le _ (Finset.mem_univ i))

private lemma not_forall_lt_upper_of_finite {𝓟 : Set (ProbabilityMeasure Ω)} (h𝓟 : 𝓟.Nonempty)
    [Finite ι] {A : Set Ω} (hA : MeasurableSet A) {X : Ω → ℝ} {x : ι → ℝ}
    (hexp : IsBayesExperiment 𝓟 X x)
    (hlt : ∀ i : ι, bayesUpperProb 𝓟 A (X ⁻¹' {x i}) < credalUpperProb 𝓟 A) : False := by
  classical
  let := Fintype.ofFinite ι; have : Nonempty ι := hexp.nonempty h𝓟
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i : ι ↦ bayesUpperProb 𝓟 A (X ⁻¹' {x i})
  have hM_lt : M < credalUpperProb 𝓟 A :=
    (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun i _ ↦ hlt i
  rw [credalUpperProb_eq_sSup_probValues] at hM_lt
  obtain ⟨r, hr, hMr⟩ := exists_lt_of_lt_csSup (probValues_nonempty.mpr h𝓟) hM_lt
  rcases mem_probValues_iff.mp hr with ⟨P, hP, hPeq⟩
  exact not_forall_lt_upper_of_mem hA hexp hP fun i ↦
    (Finset.le_sup' (fun j : ι ↦ bayesUpperProb 𝓟 A (X ⁻¹' {x j}))
      (Finset.mem_univ i)).trans_lt (hPeq ▸ hMr)

/-- **Proposition 2, strict finite form**: no finite Bayes experiment
strictly pointwise constricts any measurable event `A`. -/
theorem not_strictPointwiseConstrictsBayes_of_finite {𝓟 : Set (ProbabilityMeasure Ω)}
    (h𝓟 : 𝓟.Nonempty) [Finite ι] {A : Set Ω} (hA : MeasurableSet A) {X : Ω → ℝ} {x : ι → ℝ}
    (hexp : IsBayesExperiment 𝓟 X x) : ¬ StrictPointwiseConstrictsBayes 𝓟 A X x := fun h ↦
  not_forall_lower_lt_of_finite h𝓟 hA hexp
    fun i ↦ ((hexp.strictPointwiseConstrictsBayes_iff_forall h𝓟).mp h i).1

/-- **Proposition 2, endpoint-attained weak finite form**: if either
`credalLowerProb 𝓟 A` or `credalUpperProb 𝓟 A` is attained in `probValues 𝓟 A`, no finite Bayes
experiment weakly pointwise constricts `A`. -/
theorem not_weakPointwiseConstrictsBayes_of_finite_of_attained {𝓟 : Set (ProbabilityMeasure Ω)}
    (h𝓟 : 𝓟.Nonempty) [Finite ι] {A : Set Ω} (hA : MeasurableSet A) {X : Ω → ℝ} {x : ι → ℝ}
    (hexp : IsBayesExperiment 𝓟 X x)
    (hatt : credalLowerProb 𝓟 A ∈ probValues 𝓟 A ∨ credalUpperProb 𝓟 A ∈ probValues 𝓟 A) :
    ¬ WeakPointwiseConstrictsBayes 𝓟 A X x := by
  intro hw; have hall := (hexp.weakPointwiseConstrictsBayes_iff_forall h𝓟).mp hw
  have : Nonempty ι := hexp.nonempty h𝓟
  rcases hatt with hlow | hup
  · rcases mem_probValues_iff.mp hlow with ⟨P₀, hP₀, hP₀eq⟩
    refine not_forall_lt_upper_of_finite h𝓟 hA hexp fun i ↦ ?_
    rcases hall i with ⟨hL, _⟩ | ⟨_, hU⟩
    · exfalso
      have hneg : (P₀ : Measure Ω).real (bayesNegEvent P₀ A X x) = 0 := by
        rw [measureReal_eq_zero_iff, bayesNegEvent_def]
        refine measure_iUnion_null fun j ↦ measure_iUnion_null fun hj ↦ ?_
        have hlowj : credalLowerProb 𝓟 A ≤ bayesLowerProb 𝓟 A (X ⁻¹' {x j}) := by
          rcases hall j with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
        exact absurd hj (hP₀eq.symm ▸ hlowj.trans (bayesLowerProb_le_cond_of_mem hP₀ A _)).not_gt
      have hpos : 0 < (P₀ : Measure Ω).real (bayesPosEvent P₀ A X x) := by
        rw [bayesPosEvent_def, measureReal_biUnion_fiber_pos_iff (hexp.singleton hP₀)]
        exact ⟨i, hP₀eq.symm ▸ hL.trans_le (bayesLowerProb_le_cond_of_mem hP₀ A _)⟩
      linarith [(bayesPosEvent_measureReal_pos_iff P₀ hA (hexp.singleton hP₀)).mp hpos]
    · exact hU
  · rcases mem_probValues_iff.mp hup with ⟨P₁, hP₁, hP₁eq⟩
    refine not_forall_lower_lt_of_finite h𝓟 hA hexp fun i ↦ ?_
    rcases hall i with ⟨hL, _⟩ | ⟨_, hU⟩
    · exact hL
    · exfalso
      have hpos : (P₁ : Measure Ω).real (bayesPosEvent P₁ A X x) = 0 := by
        rw [measureReal_eq_zero_iff, bayesPosEvent_def]
        refine measure_iUnion_null fun j ↦ measure_iUnion_null fun hj ↦ ?_
        have hupj : bayesUpperProb 𝓟 A (X ⁻¹' {x j}) ≤ credalUpperProb 𝓟 A := by
          rcases hall j with ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith
        exact absurd hj (hP₁eq.symm ▸ (cond_le_bayesUpperProb_of_mem hP₁ A _).trans hupj).not_gt
      have hneg : 0 < (P₁ : Measure Ω).real (bayesNegEvent P₁ A X x) := by
        rw [bayesNegEvent_def, measureReal_biUnion_fiber_pos_iff (hexp.singleton hP₁)]
        exact ⟨i, hP₁eq.symm ▸ (cond_le_bayesUpperProb_of_mem hP₁ A _).trans_lt hU⟩
      linarith [(bayesPosEvent_measureReal_pos_iff P₁ hA (hexp.singleton hP₁)).mpr hneg]

/-- **Proposition 2, same-side weak finite form**: even without endpoint
attainment, no finite Bayes experiment weakly pointwise constricts `A` on the same side. -/
theorem not_sameSide_weakPointwiseConstrictsBayes_of_finite {𝓟 : Set (ProbabilityMeasure Ω)}
    (h𝓟 : 𝓟.Nonempty) [Finite ι] {A : Set Ω} (hA : MeasurableSet A) {X : Ω → ℝ} {x : ι → ℝ}
    (hexp : IsBayesExperiment 𝓟 X x) :
    ¬ ((∃ S : Set ℝ, MeasurableSet S ∧ (∀ P ∈ 𝓟, (P : Measure Ω) (X ⁻¹' S) = 1) ∧
          ∀ i : ι, x i ∈ S → credalLowerProb 𝓟 A < bayesLowerProb 𝓟 A (X ⁻¹' {x i})) ∨
       (∃ S : Set ℝ, MeasurableSet S ∧ (∀ P ∈ 𝓟, (P : Measure Ω) (X ⁻¹' S) = 1) ∧
          ∀ i : ι, x i ∈ S → bayesUpperProb 𝓟 A (X ⁻¹' {x i}) < credalUpperProb 𝓟 A)) := by
  rintro (⟨S, hS, hprob, hlow⟩ | ⟨S, hS, hprob, hup⟩)
  · exact not_forall_lower_lt_of_finite h𝓟 hA hexp
      fun i ↦ hlow i (mem_conull_of_isBayesExperiment hexp h𝓟 hS hprob i)
  · exact not_forall_lt_upper_of_finite h𝓟 hA hexp
      fun i ↦ hup i (mem_conull_of_isBayesExperiment hexp h𝓟 hS hprob i)

private noncomputable def boolProdPMF (p : Bool × Bool → ℝ) (hp : ∀ x, 0 ≤ p x)
    (hsum : p (true, true) + p (true, false) + p (false, true) + p (false, false) = 1) :
    PMF (Bool × Bool) :=
  ⟨fun x ↦ ENNReal.ofReal (p x), by
    have h1 : ∑ b : Bool × Bool, ENNReal.ofReal (p b) = 1 := by
      rw [Fintype.sum_prod_type]; simp only [Fintype.sum_bool]
      rw [← ENNReal.ofReal_add (hp _) (hp _), ← ENNReal.ofReal_add (hp _) (hp _),
        ← ENNReal.ofReal_add (add_nonneg (hp _) (hp _)) (add_nonneg (hp _) (hp _))]
      rw [show p (true, true) + p (true, false) + (p (false, true) + p (false, false)) = 1 by
        linarith [hsum], ENNReal.ofReal_one]
    exact h1 ▸ hasSum_fintype _⟩

private lemma boolProdPMF_apply (p : Bool × Bool → ℝ) (hp : ∀ x, 0 ≤ p x)
    (hsum : p (true, true) + p (true, false) + p (false, true) + p (false, false) = 1)
    (x : Bool × Bool) : boolProdPMF p hp hsum x = ENNReal.ofReal (p x) := rfl

private noncomputable def boolProdProbMeasure (p : Bool × Bool → ℝ) (hp : ∀ x, 0 ≤ p x)
    (hsum : p (true, true) + p (true, false) + p (false, true) + p (false, false) = 1) :
    ProbabilityMeasure (Bool × Bool) :=
  ⟨(boolProdPMF p hp hsum).toMeasure, inferInstance⟩

private lemma boolProdProbMeasure_real (p : Bool × Bool → ℝ) (hp : ∀ x, 0 ≤ p x)
    (hsum : p (true, true) + p (true, false) + p (false, true) + p (false, false) = 1)
    (S : Set (Bool × Bool)) :
    (boolProdProbMeasure p hp hsum : Measure (Bool × Bool)).real S =
      S.indicator p (true, true) + S.indicator p (true, false) +
      S.indicator p (false, true) + S.indicator p (false, false) := by
  classical
  have hne : ∀ x ∈ (Finset.univ : Finset (Bool × Bool)),
      S.indicator (boolProdPMF p hp hsum) x ≠ ∞ := fun x _ ↦ by
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx, boolProdPMF_apply]; exact ENNReal.ofReal_ne_top
    · rw [Set.indicator_of_notMem hx]; exact ENNReal.zero_ne_top
  rw [measureReal_def, boolProdProbMeasure, ProbabilityMeasure.coe_mk,
    PMF.toMeasure_apply_fintype, ENNReal.toReal_sum hne, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  have h0 : ∀ x, (S.indicator (boolProdPMF p hp hsum) x).toReal = S.indicator p x := fun x ↦ by
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, boolProdPMF_apply,
        ENNReal.toReal_ofReal (hp x)]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, ENNReal.toReal_zero]
  simp only [h0]; ring

private noncomputable def simpleCEWeight (t : Set.Ioo (0 : ℝ) 1) : Bool × Bool → ℝ
  | (true, true) => t.1 * (1 / 2 + 1 / 10 * t.1)
  | (false, true) => t.1 * (1 / 2 - 1 / 10 * t.1)
  | (true, false) => (1 - t.1) * (4 / 10 + 1 / 10 * t.1)
  | (false, false) => (1 - t.1) * (6 / 10 - 1 / 10 * t.1)

private lemma simpleCEWeight_nonneg (t : Set.Ioo (0 : ℝ) 1) (x : Bool × Bool) :
    0 ≤ simpleCEWeight t x := by
  rcases x with ⟨_ | _, _ | _⟩ <;> simp only [simpleCEWeight] <;> nlinarith [t.2.1, t.2.2]

private lemma simpleCEWeight_sum (t : Set.Ioo (0 : ℝ) 1) :
    simpleCEWeight t (true, true) + simpleCEWeight t (true, false) +
      simpleCEWeight t (false, true) + simpleCEWeight t (false, false) = 1 := by
  simp only [simpleCEWeight]; ring

/-- Concrete 4-point (`Bool × Bool`) family indexed by `t ∈ (0, 1)` refuting the unguarded literal
statement of Proposition 2 when `probValues 𝓟 A = (0.4, 0.6)` is open at both ends. -/
noncomputable def simpleCounterexampleMeasure (t : Set.Ioo (0 : ℝ) 1) :
    ProbabilityMeasure (Bool × Bool) :=
  boolProdProbMeasure (simpleCEWeight t) (simpleCEWeight_nonneg t) (simpleCEWeight_sum t)

private lemma image_Ioo_linear {f : Set.Ioo (0 : ℝ) 1 → ℝ} {a b : ℝ} (hb : 0 < b)
    (hf : ∀ t : Set.Ioo (0 : ℝ) 1, f t = a + b * t.1) : Set.range f = Set.Ioo a (a + b) := by
  ext r; constructor
  · rintro ⟨t, rfl⟩; rw [hf]; exact ⟨by nlinarith [t.2.1], by nlinarith [t.2.2]⟩
  · rintro ⟨h1, h2⟩
    refine ⟨⟨(r - a) / b, div_pos (sub_pos.mpr h1) hb, (div_lt_one hb).mpr (by linarith)⟩, ?_⟩
    rw [hf]; dsimp only; field_simp [hb.ne']; ring

/-- **Counterexample to unguarded Proposition 2**: there exists a nonempty credal set `𝓟` on
`Bool × Bool` with `probValues 𝓟 A = Set.Ioo (4 / 10) (6 / 10)` and a finite Bayes experiment
`IsBayesExperiment 𝓟 X x` (`Bool`) that weakly pointwise constricts `A`. -/
theorem exists_simple_weakPointwiseConstrictsBayes_counterexample :
    ∃ (𝓟 : Set (ProbabilityMeasure (Bool × Bool))) (A : Set (Bool × Bool))
      (X : Bool × Bool → ℝ) (x : Bool → ℝ), 𝓟.Nonempty ∧ MeasurableSet A ∧
        IsBayesExperiment 𝓟 X x ∧ WeakPointwiseConstrictsBayes 𝓟 A X x ∧
        probValues 𝓟 A = Set.Ioo (4 / 10 : ℝ) (6 / 10) := by
  let 𝓟 : Set (ProbabilityMeasure (Bool × Bool)) := Set.range simpleCounterexampleMeasure
  let A : Set (Bool × Bool) := {ω | ω.1 = true}
  let X : Bool × Bool → ℝ := fun ω ↦ if ω.2 then 1 else 0
  let x : Bool → ℝ := fun b ↦ if b then 1 else 0
  have hPn : 𝓟.Nonempty := ⟨simpleCounterexampleMeasure ⟨1 / 2, by norm_num⟩, ⟨_, rfl⟩⟩
  have hPt_A : ∀ t : Set.Ioo (0 : ℝ) 1,
      (simpleCounterexampleMeasure t : Measure (Bool × Bool)).real A = 4 / 10 + 2 / 10 * t.1 := by
    intro t; rw [simpleCounterexampleMeasure, boolProdProbMeasure_real]
    simp [A, simpleCEWeight]; ring
  have hPt_X1 : ∀ t : Set.Ioo (0 : ℝ) 1,
      (simpleCounterexampleMeasure t : Measure (Bool × Bool)).real (X ⁻¹' {x true}) = t.1 := by
    intro t; rw [simpleCounterexampleMeasure, boolProdProbMeasure_real]
    simp [X, x, simpleCEWeight]; ring
  have hPt_X0 : ∀ t : Set.Ioo (0 : ℝ) 1,
      (simpleCounterexampleMeasure t : Measure (Bool × Bool)).real (X ⁻¹' {x false}) =
        1 - t.1 := by
    intro t; rw [simpleCounterexampleMeasure, boolProdProbMeasure_real]
    simp [X, x, simpleCEWeight]; ring
  have hPt_AX1 : ∀ t : Set.Ioo (0 : ℝ) 1,
      ((simpleCounterexampleMeasure t : Measure (Bool × Bool))[|X ⁻¹' {x true}]).real A =
        5 / 10 + 1 / 10 * t.1 := by
    intro t; rw [cond_measureReal_eq_div _ MeasurableSet.of_discrete A, hPt_X1 t]
    have hi : (simpleCounterexampleMeasure t : Measure (Bool × Bool)).real
        (A ∩ X ⁻¹' {x true}) = t.1 * (1 / 2 + 1 / 10 * t.1) := by
      rw [simpleCounterexampleMeasure, boolProdProbMeasure_real]; simp [A, X, x, simpleCEWeight]
    rw [hi]; field_simp [t.2.1.ne']; ring
  have hPt_AX0 : ∀ t : Set.Ioo (0 : ℝ) 1,
      ((simpleCounterexampleMeasure t : Measure (Bool × Bool))[|X ⁻¹' {x false}]).real A =
        4 / 10 + 1 / 10 * t.1 := by
    intro t; rw [cond_measureReal_eq_div _ MeasurableSet.of_discrete A, hPt_X0 t]
    have hi : (simpleCounterexampleMeasure t : Measure (Bool × Bool)).real
        (A ∩ X ⁻¹' {x false}) = (1 - t.1) * (4 / 10 + 1 / 10 * t.1) := by
      rw [simpleCounterexampleMeasure, boolProdProbMeasure_real]; simp [A, X, x, simpleCEWeight]
    rw [hi]; field_simp [(sub_pos.mpr t.2.2).ne']
  have hexp : IsBayesExperiment 𝓟 X x := by
    refine ⟨measurable_of_countable X, fun a b hab ↦ ?_, ?_, ?_⟩
    · cases a <;> cases b <;> simp [x] at hab ⊢
    · rintro _ ⟨t, rfl⟩
      have hsub : X ⁻¹' Set.range x = Set.univ := by ext ω; cases ω.2 <;> simp [X, x]
      rw [hsub]; simp
    · rintro _ ⟨t, rfl⟩ (_ | _) <;> rw [← measureReal_pos_iff_ne_zero]
      · rw [hPt_X0]; exact sub_pos.mpr t.2.2
      · rw [hPt_X1]; exact t.2.1
  have hvals : probValues 𝓟 A = Set.Ioo (4 / 10 : ℝ) (6 / 10) := by
    have hr : probValues 𝓟 A = Set.range fun t : Set.Ioo (0 : ℝ) 1 ↦
        (simpleCounterexampleMeasure t : Measure (Bool × Bool)).real A := by
      ext r; simp [mem_probValues_iff, 𝓟]
    rw [hr, image_Ioo_linear (by norm_num) hPt_A]; norm_num
  have hL : credalLowerProb 𝓟 A = 4 / 10 := by
    rw [credalLowerProb_eq_sInf_probValues, hvals, csInf_Ioo (by norm_num)]
  have hU : credalUpperProb 𝓟 A = 6 / 10 := by
    rw [credalUpperProb_eq_sSup_probValues, hvals, csSup_Ioo (by norm_num)]
  have hw : WeakPointwiseConstrictsBayes 𝓟 A X x := by
    rw [hexp.weakPointwiseConstrictsBayes_iff_forall hPn]; rintro (_ | _)
    · right
      have hbv : bayesCondValues 𝓟 A (X ⁻¹' {x false}) = Set.Ioo (4 / 10 : ℝ) (5 / 10) := by
        have hr : bayesCondValues 𝓟 A (X ⁻¹' {x false}) = Set.range fun t : Set.Ioo (0 : ℝ) 1 ↦
            ((simpleCounterexampleMeasure t :
              Measure (Bool × Bool))[|X ⁻¹' {x false}]).real A := by
          ext r; simp [mem_bayesCondValues_iff, 𝓟]
        rw [hr, image_Ioo_linear (by norm_num) hPt_AX0]; norm_num
      rw [bayesLowerProb_eq_sInf_bayesCondValues, bayesUpperProb_eq_sSup_bayesCondValues, hbv,
        csInf_Ioo (by norm_num), csSup_Ioo (by norm_num), hL, hU]; norm_num
    · left
      have hbv : bayesCondValues 𝓟 A (X ⁻¹' {x true}) = Set.Ioo (5 / 10 : ℝ) (6 / 10) := by
        have hr : bayesCondValues 𝓟 A (X ⁻¹' {x true}) = Set.range fun t : Set.Ioo (0 : ℝ) 1 ↦
            ((simpleCounterexampleMeasure t :
              Measure (Bool × Bool))[|X ⁻¹' {x true}]).real A := by
          ext r; simp [mem_bayesCondValues_iff, 𝓟]
        rw [hr, image_Ioo_linear (by norm_num) hPt_AX1]; norm_num
      rw [bayesLowerProb_eq_sInf_bayesCondValues, bayesUpperProb_eq_sSup_bayesCondValues, hbv,
        csInf_Ioo (by norm_num), csSup_Ioo (by norm_num), hL, hU]; norm_num
  exact ⟨𝓟, A, X, x, hPn, MeasurableSet.of_discrete, hexp, hw, hvals⟩

/-- Restricting a finite discrete random variable `(X, x)` whose null fibers agree across `𝓟`
to the non-null index subtype `{i : ι // ∀ P ∈ 𝓟, (P : Measure Ω) (X ⁻¹' {x i}) ≠ 0}` yields an
`IsBayesExperiment`. -/
theorem isBayesExperiment_restrict_agreedNull {𝓟 : Set (ProbabilityMeasure Ω)} [Finite ι]
    {X : Ω → ℝ} (hX : Measurable X) {x : ι → ℝ} (hx : Function.Injective x)
    (hrange : ∀ P ∈ 𝓟, (P : Measure Ω) (X ⁻¹' Set.range x) = 1)
    (hagree : ∀ i : ι,
      (∀ P ∈ 𝓟, (P : Measure Ω) (X ⁻¹' {x i}) = 0) ∨
        (∀ P ∈ 𝓟, (P : Measure Ω) (X ⁻¹' {x i}) ≠ 0)) :
    IsBayesExperiment 𝓟 X
      (fun j : {i : ι // ∀ P ∈ 𝓟, (P : Measure Ω) (X ⁻¹' {x i}) ≠ 0} ↦ x j.1) := by
  classical
  let ιpos := {i : ι // ∀ P ∈ 𝓟, (P : Measure Ω) (X ⁻¹' {x i}) ≠ 0}
  let x' : ιpos → ℝ := fun j ↦ x j.1
  have hinj' : Function.Injective x' := fun j k hjk ↦ Subtype.ext (hx hjk)
  refine (isBayesExperiment_iff).mpr ⟨hX, hinj', fun P hP ↦ ?_, fun P hP j ↦ j.2 P hP⟩
  let _ := Fintype.ofFinite ι
  let nulls : Finset ι := Finset.univ.filter fun i ↦ ∀ Q ∈ 𝓟, (Q : Measure Ω) (X ⁻¹' {x i}) = 0
  have hnull : (P : Measure Ω) (⋃ i ∈ nulls, X ⁻¹' {x i}) = 0 := by
    refine le_antisymm ?_ (zero_le)
    calc (P : Measure Ω) (⋃ i ∈ nulls, X ⁻¹' {x i})
        ≤ ∑ i ∈ nulls, (P : Measure Ω) (X ⁻¹' {x i}) := measure_biUnion_finset_le nulls _
      _ = 0 := Finset.sum_eq_zero fun i hi ↦ (Finset.mem_filter.mp hi).2 P hP
  have hsub : X ⁻¹' Set.range x ⊆ X ⁻¹' Set.range x' ∪ ⋃ i ∈ nulls, X ⁻¹' {x i} := by
    rintro ω ⟨i, hi⟩
    rcases hagree i with h0 | hpos
    · exact Or.inr (Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h0⟩) hi.symm)
    · exact Or.inl ⟨⟨i, hpos⟩, hi⟩
  have hle : (P : Measure Ω) (X ⁻¹' Set.range x) ≤ (P : Measure Ω) (X ⁻¹' Set.range x') :=
    (measure_mono hsub).trans ((measure_union_le _ _).trans (by rw [hnull, add_zero]))
  exact le_antisymm ((measure_mono (Set.subset_univ _)).trans_eq measure_univ) (hrange P hP ▸ hle)

private lemma strictPointwiseConstrictsBayes_restrict_agreedNull
    {𝓟 : Set (ProbabilityMeasure Ω)} {A : Set Ω} {X : Ω → ℝ} {x : ι → ℝ}
    (h : StrictPointwiseConstrictsBayes 𝓟 A X x) :
    StrictPointwiseConstrictsBayes 𝓟 A X
      (fun j : {i : ι // ∀ P ∈ 𝓟, (P : Measure Ω) (X ⁻¹' {x i}) ≠ 0} ↦ x j.1) := by
  rw [strictPointwiseConstrictsBayes_iff] at h ⊢
  rcases h with ⟨S, hS, hprob, hcon⟩
  exact ⟨S, hS, hprob, fun j hj ↦ hcon j.1 hj⟩

private lemma weakPointwiseConstrictsBayes_restrict_agreedNull
    {𝓟 : Set (ProbabilityMeasure Ω)} {A : Set Ω} {X : Ω → ℝ} {x : ι → ℝ}
    (h : WeakPointwiseConstrictsBayes 𝓟 A X x) :
    WeakPointwiseConstrictsBayes 𝓟 A X
      (fun j : {i : ι // ∀ P ∈ 𝓟, (P : Measure Ω) (X ⁻¹' {x i}) ≠ 0} ↦ x j.1) := by
  rw [weakPointwiseConstrictsBayes_iff] at h ⊢
  rcases h with ⟨S, hS, hprob, hcon⟩
  exact ⟨S, hS, hprob, fun j hj ↦ hcon j.1 hj⟩

/-- **Proposition 2, strict finite agreed-null form**: if `X` is
measurable, `x : ι → ℝ` is injective on a finite index type `ι`, `X ⁻¹' range x` has
`𝓟`-probability `1`, and all `P ∈ 𝓟` agree on which outcomes `{X = x i}` are null, then `(X, x)`
cannot strictly pointwise constrict any measurable event `A`. -/
theorem not_strictPointwiseConstrictsBayes_of_finite_agreedNull {𝓟 : Set (ProbabilityMeasure Ω)}
    (h𝓟 : 𝓟.Nonempty) [Finite ι] {A : Set Ω} (hA : MeasurableSet A) {X : Ω → ℝ}
    (hX : Measurable X) {x : ι → ℝ} (hx : Function.Injective x)
    (hrange : ∀ P ∈ 𝓟, (P : Measure Ω) (X ⁻¹' Set.range x) = 1)
    (hagree : ∀ i : ι,
      (∀ P ∈ 𝓟, (P : Measure Ω) (X ⁻¹' {x i}) = 0) ∨
        (∀ P ∈ 𝓟, (P : Measure Ω) (X ⁻¹' {x i}) ≠ 0)) :
    ¬ StrictPointwiseConstrictsBayes 𝓟 A X x := fun h ↦
  not_strictPointwiseConstrictsBayes_of_finite h𝓟 hA
    (isBayesExperiment_restrict_agreedNull hX hx hrange hagree)
    (strictPointwiseConstrictsBayes_restrict_agreedNull h)

/-- **Proposition 2, endpoint-attained weak finite agreed-null form**:
under agreed null outcomes on a finite index type `ι`, if either `credalLowerProb 𝓟 A` or
`credalUpperProb 𝓟 A` is attained in `probValues 𝓟 A`, `(X, x)` cannot weakly pointwise constrict
`A`. -/
theorem not_weakPointwiseConstrictsBayes_of_finite_of_attained_agreedNull
    {𝓟 : Set (ProbabilityMeasure Ω)} (h𝓟 : 𝓟.Nonempty) [Finite ι] {A : Set Ω}
    (hA : MeasurableSet A) {X : Ω → ℝ} (hX : Measurable X) {x : ι → ℝ}
    (hx : Function.Injective x) (hrange : ∀ P ∈ 𝓟, (P : Measure Ω) (X ⁻¹' Set.range x) = 1)
    (hagree : ∀ i : ι,
      (∀ P ∈ 𝓟, (P : Measure Ω) (X ⁻¹' {x i}) = 0) ∨
        (∀ P ∈ 𝓟, (P : Measure Ω) (X ⁻¹' {x i}) ≠ 0))
    (hatt : credalLowerProb 𝓟 A ∈ probValues 𝓟 A ∨ credalUpperProb 𝓟 A ∈ probValues 𝓟 A) :
    ¬ WeakPointwiseConstrictsBayes 𝓟 A X x := fun h ↦
  not_weakPointwiseConstrictsBayes_of_finite_of_attained h𝓟 hA
    (isBayesExperiment_restrict_agreedNull hX hx hrange hagree) hatt
    (weakPointwiseConstrictsBayes_restrict_agreedNull h)

/-- **Proposition 2, same-side weak finite agreed-null form**: under agreed
null outcomes on a finite index type `ι`, `(X, x)` cannot weakly pointwise constrict `A` from the
same side on a `𝓟`-probability-1 outcome set. -/
theorem not_sameSide_weakPointwiseConstrictsBayes_of_finite_agreedNull
    {𝓟 : Set (ProbabilityMeasure Ω)} (h𝓟 : 𝓟.Nonempty) [Finite ι] {A : Set Ω}
    (hA : MeasurableSet A) {X : Ω → ℝ} (hX : Measurable X) {x : ι → ℝ}
    (hx : Function.Injective x) (hrange : ∀ P ∈ 𝓟, (P : Measure Ω) (X ⁻¹' Set.range x) = 1)
    (hagree : ∀ i : ι,
      (∀ P ∈ 𝓟, (P : Measure Ω) (X ⁻¹' {x i}) = 0) ∨
        (∀ P ∈ 𝓟, (P : Measure Ω) (X ⁻¹' {x i}) ≠ 0)) :
    ¬ ((∃ S : Set ℝ, MeasurableSet S ∧ (∀ P ∈ 𝓟, (P : Measure Ω) (X ⁻¹' S) = 1) ∧
          ∀ i : ι, x i ∈ S → credalLowerProb 𝓟 A < bayesLowerProb 𝓟 A (X ⁻¹' {x i})) ∨
       (∃ S : Set ℝ, MeasurableSet S ∧ (∀ P ∈ 𝓟, (P : Measure Ω) (X ⁻¹' S) = 1) ∧
          ∀ i : ι, x i ∈ S → bayesUpperProb 𝓟 A (X ⁻¹' {x i}) < credalUpperProb 𝓟 A)) := by
  have hexp' := isBayesExperiment_restrict_agreedNull hX hx hrange hagree
  have hns := not_sameSide_weakPointwiseConstrictsBayes_of_finite h𝓟 hA hexp'
  rintro (⟨S, hS, hprob, hlow⟩ | ⟨S, hS, hprob, hup⟩)
  · exact hns (Or.inl ⟨S, hS, hprob, fun j hj ↦ hlow j.1 hj⟩)
  · exact hns (Or.inr ⟨S, hS, hprob, fun j hj ↦ hup j.1 hj⟩)

private noncomputable def closedWitnessWt0 : Bool × Bool → ℝ
  | (true, _) => 1 / 8
  | (false, _) => 3 / 8

private noncomputable def closedWitnessWt1 : Bool × Bool → ℝ
  | (true, _) => 3 / 8
  | (false, _) => 1 / 8

/-- **Positive non-vacuity witness for Propositions 1 and 2**: on `Bool × Bool`, the convex hull
`credalConvexHull {P₀, P₁}` of two symmetric positive product measures yields
`probValues 𝓟 A = Set.Icc (1 / 4) (3 / 4)` (closed and nontrivial) and an `IsBayesExperiment`
satisfying the impossibility conclusions of Propositions 1 and 2. -/
theorem prop1_prop2_closed_nonvacuity_witness :
    ∃ (𝓟 : Set (ProbabilityMeasure (Bool × Bool))) (A : Set (Bool × Bool))
      (X : Bool × Bool → ℝ) (x : Bool → ℝ),
      𝓟.Nonempty ∧ IsClosed (probValues 𝓟 A) ∧ (probValues 𝓟 A).Nontrivial ∧
        MeasurableSet A ∧ IsBayesExperiment 𝓟 X x ∧
        ¬ WeakUniformConstrictsBayes 𝓟 A X x ∧
        ¬ StrictPointwiseConstrictsBayes 𝓟 A X x ∧
        ¬ WeakPointwiseConstrictsBayes 𝓟 A X x := by
  let P₀ : ProbabilityMeasure (Bool × Bool) :=
    boolProdProbMeasure closedWitnessWt0 (fun ⟨a, _⟩ ↦ by cases a <;> norm_num [closedWitnessWt0])
      (by norm_num [closedWitnessWt0])
  let P₁ : ProbabilityMeasure (Bool × Bool) :=
    boolProdProbMeasure closedWitnessWt1 (fun ⟨a, _⟩ ↦ by cases a <;> norm_num [closedWitnessWt1])
      (by norm_num [closedWitnessWt1])
  let 𝓟 : Set (ProbabilityMeasure (Bool × Bool)) := credalConvexHull {P₀, P₁}
  let A : Set (Bool × Bool) := {ω | ω.1 = true}
  let X : Bool × Bool → ℝ := fun ω ↦ if ω.2 then 1 else 0
  let x : Bool → ℝ := fun b ↦ if b then 1 else 0
  have hP₀_mem : P₀ ∈ 𝓟 := subset_credalConvexHull _ (by simp)
  have hPn : 𝓟.Nonempty := ⟨P₀, hP₀_mem⟩
  have hP₀_A : (P₀ : Measure (Bool × Bool)).real A = 1 / 4 := by
    rw [boolProdProbMeasure_real]; simp [A, closedWitnessWt0]; norm_num
  have hP₁_A : (P₁ : Measure (Bool × Bool)).real A = 3 / 4 := by
    rw [boolProdProbMeasure_real]; simp [A, closedWitnessWt1]; norm_num
  have hvals : probValues 𝓟 A = Set.Icc (1 / 4 : ℝ) (3 / 4) := by
    rw [probValues_credalConvexHull, probValues_def, Set.image_pair, hP₀_A, hP₁_A,
      convexHull_pair, segment_eq_Icc (by norm_num)]
  have hcl : IsClosed (probValues 𝓟 A) := hvals ▸ isClosed_Icc
  have hnt : (probValues 𝓟 A).Nontrivial :=
    ⟨1 / 4, hvals ▸ ⟨le_rfl, by norm_num⟩, 3 / 4, hvals ▸ ⟨by norm_num, le_rfl⟩, by norm_num⟩
  have hP₀_fiber : ∀ b : Bool, (P₀ : Measure (Bool × Bool)).real (X ⁻¹' {x b}) = 1 / 2 := by
    rintro (_ | _) <;> rw [boolProdProbMeasure_real] <;> simp [X, x, closedWitnessWt0] <;> norm_num
  have hP₁_fiber : ∀ b : Bool, (P₁ : Measure (Bool × Bool)).real (X ⁻¹' {x b}) = 1 / 2 := by
    rintro (_ | _) <;> rw [boolProdProbMeasure_real] <;> simp [X, x, closedWitnessWt1] <;> norm_num
  have hexp : IsBayesExperiment 𝓟 X x := by
    refine ⟨measurable_of_countable X, fun a b hab ↦ ?_, ?_, ?_⟩
    · cases a <;> cases b <;> simp [x] at hab ⊢
    · intro P _
      have hsub : X ⁻¹' Set.range x = Set.univ := by ext ω; cases ω.2 <;> simp [X, x]
      rw [hsub]; simp
    · intro P hP b
      rw [← measureReal_pos_iff_ne_zero]
      rcases mem_credalConvexHull_iff.mp hP with ⟨s, w, hw₀, hw₁, hs, rfl⟩
      rw [convexCombProbMeasure_real_apply]
      have hconst : ∀ Q ∈ s, (Q : Measure (Bool × Bool)).real (X ⁻¹' {x b}) = 1 / 2 := by
        intro Q hQ
        rcases (by simpa using hs hQ : Q = P₀ ∨ Q = P₁) with rfl | rfl
        · exact hP₀_fiber b
        · exact hP₁_fiber b
      calc (0 : ℝ) < 1 / 2 := by norm_num
        _ = (∑ Q ∈ s, w Q) * (1 / 2) := by rw [hw₁, one_mul]
        _ = ∑ Q ∈ s, w Q * (1 / 2) := Finset.sum_mul s w (1 / 2)
        _ = ∑ Q ∈ s, w Q * (id Q : Measure (Bool × Bool)).real (X ⁻¹' {x b}) :=
          Finset.sum_congr rfl fun Q hQ ↦ by rw [id_eq, hconst Q hQ]
  have hatt : credalLowerProb 𝓟 A ∈ probValues 𝓟 A ∨ credalUpperProb 𝓟 A ∈ probValues 𝓟 A := by
    obtain ⟨P, hP, hPeq⟩ := exists_mem_eq_credalLowerProb_of_isClosed hPn hcl
    exact Or.inl (mem_probValues_iff.mpr ⟨P, hP, hPeq⟩)
  exact ⟨𝓟, A, X, x, hPn, hcl, hnt, MeasurableSet.of_discrete, hexp,
    not_weakUniformConstrictsBayes_of_isClosed hcl MeasurableSet.of_discrete hexp,
    not_strictPointwiseConstrictsBayes_of_finite hPn MeasurableSet.of_discrete hexp,
    not_weakPointwiseConstrictsBayes_of_finite_of_attained hPn MeasurableSet.of_discrete hexp hatt⟩

end Prop2

/-! ### 5. Example 1: Strict mere pointwise Bayes constriction -/

section Example1

private lemma infinite_rat_Ioo : Infinite {r : ℚ // (4 / 10 : ℝ) < r ∧ (r : ℝ) < 6 / 10} := by
  refine Infinite.of_injective
    (fun n : ℕ ↦ ⟨(4 / 10 : ℚ) + 1 / (10 * (n + 1 : ℚ)), ?_, ?_⟩) ?_
  · push_cast
    have hpos : (0 : ℝ) < 1 / (10 * ((n : ℝ) + 1)) := by positivity
    linarith
  · push_cast
    have hle : (1 : ℝ) / (10 * ((n : ℝ) + 1)) ≤ 1 / 10 :=
      one_div_le_one_div_of_le (by norm_num) (by nlinarith)
    linarith
  · intro m n hmn
    have heq : (4 / 10 : ℚ) + 1 / (10 * ((m : ℚ) + 1)) =
        (4 / 10 : ℚ) + 1 / (10 * ((n : ℚ) + 1)) := congrArg Subtype.val hmn
    have hinv : (10 * ((m : ℚ) + 1))⁻¹ = (10 * ((n : ℚ) + 1))⁻¹ := by simpa [one_div] using heq
    have hmul := inv_injective hinv
    exact Nat.cast_injective (show (m : ℚ) = (n : ℚ) by linarith)

/-- Bijection between `ℕ` and the rationals in `(0.4, 0.6)`. -/
noncomputable def ratIooEquiv : ℕ ≃ {r : ℚ // (4 / 10 : ℝ) < r ∧ (r : ℝ) < 6 / 10} :=
  have := infinite_rat_Ioo
  Classical.choice nonempty_equiv_of_countable

private noncomputable def exPwRat (n : ℕ) : ℝ := ((ratIooEquiv n : ℚ) : ℝ)
private lemma exPwRat_mem (n : ℕ) : (4 / 10 : ℝ) < exPwRat n ∧ exPwRat n < 6 / 10 :=
  (ratIooEquiv n).2
private noncomputable def exPwBase (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ (n + 1)
private lemma exPwBase_pos (n : ℕ) : 0 < exPwBase n := by unfold exPwBase; positivity

private lemma exPwBase_hasSum : HasSum exPwBase 1 := by
  have h : HasSum (fun n : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n) 1 := by
    simpa [mul_one] using hasSum_geometric_two.mul_left (1 / 2 : ℝ)
  exact h.congr_fun fun n ↦ by simp [exPwBase, pow_succ']

private lemma exPwRat_mul_base_summable : Summable (fun n ↦ exPwRat n * exPwBase n) :=
  Summable.of_nonneg_of_le
    (fun n ↦ mul_nonneg (by linarith [(exPwRat_mem n).1]) (exPwBase_pos n).le)
    (fun n ↦ mul_le_of_le_one_left (exPwBase_pos n).le (by linarith [(exPwRat_mem n).2]))
    exPwBase_hasSum.summable

private noncomputable def exPwMean₀ : ℝ := ∑' n, exPwRat n * exPwBase n

private lemma exPwParams (x : Set.Ioo (4 / 10 : ℝ) (6 / 10)) :
    ∃ p : ℝ × ℕ, 0 < p.1 ∧ p.1 ≤ 1 ∧ p.1 * exPwMean₀ + (1 - p.1) * exPwRat p.2 = x.1 := by
  have hL : HasSum (fun n ↦ (4 / 10 : ℝ) * exPwBase n) (4 / 10) := by
    simpa using exPwBase_hasSum.mul_left (4 / 10 : ℝ)
  have hU : HasSum (fun n ↦ (6 / 10 : ℝ) * exPwBase n) (6 / 10) := by
    simpa using exPwBase_hasSum.mul_left (6 / 10 : ℝ)
  have hm1 : 4 / 10 < exPwMean₀ := hasSum_lt (i := 0)
    (fun n ↦ mul_le_mul_of_nonneg_right (exPwRat_mem n).1.le (exPwBase_pos n).le)
    (mul_lt_mul_of_pos_right (exPwRat_mem 0).1 (exPwBase_pos 0))
    hL exPwRat_mul_base_summable.hasSum
  have hm2 : exPwMean₀ < 6 / 10 := hasSum_lt (i := 0)
    (fun n ↦ mul_le_mul_of_nonneg_right (exPwRat_mem n).2.le (exPwBase_pos n).le)
    (mul_lt_mul_of_pos_right (exPwRat_mem 0).2 (exPwBase_pos 0))
    exPwRat_mul_base_summable.hasSum hU
  by_cases hx : x.1 ≤ exPwMean₀
  · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn x.2.1
    let n := ratIooEquiv.symm ⟨q, hq1, hq2.trans x.2.2⟩
    have hqn : exPwRat n < x.1 := by simpa [exPwRat, n] using hq2
    let α := (x.1 - exPwRat n) / (exPwMean₀ - exPwRat n)
    have hden : 0 < exPwMean₀ - exPwRat n := sub_pos.mpr (hqn.trans_le hx)
    refine ⟨(α, n), div_pos (sub_pos.mpr hqn) hden,
      (div_le_one hden).mpr (sub_le_sub_right hx _), ?_⟩
    dsimp only [α]; field_simp [hden.ne']; ring
  · have hmx : exPwMean₀ < x.1 := lt_of_not_ge hx
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn x.2.2
    let n := ratIooEquiv.symm ⟨q, x.2.1.trans hq1, hq2⟩
    have hqn : x.1 < exPwRat n := by simpa [exPwRat, n] using hq1
    let α := (exPwRat n - x.1) / (exPwRat n - exPwMean₀)
    have hden : 0 < exPwRat n - exPwMean₀ := sub_pos.mpr (hmx.trans hqn)
    refine ⟨(α, n), div_pos (sub_pos.mpr hqn) hden,
      (div_le_one hden).mpr (sub_le_sub_left hmx.le _), ?_⟩
    dsimp only [α]; field_simp [hden.ne']; ring

private noncomputable def exPwWeight (x : Set.Ioo (4 / 10 : ℝ) (6 / 10)) (n : ℕ) : ℝ :=
  let p := Classical.choose (exPwParams x)
  p.1 * exPwBase n + (1 - p.1) * (if n = p.2 then 1 else 0)

private lemma exPwWeight_pos (x : Set.Ioo (4 / 10 : ℝ) (6 / 10)) (n : ℕ) :
    0 < exPwWeight x n := by
  have hp := Classical.choose_spec (exPwParams x)
  exact add_pos_of_pos_of_nonneg (mul_pos hp.1 (exPwBase_pos n))
    (mul_nonneg (sub_nonneg.mpr hp.2.1) (by split_ifs <;> norm_num))

private lemma exPwWeight_hasSum (x : Set.Ioo (4 / 10 : ℝ) (6 / 10)) :
    HasSum (exPwWeight x) 1 := by
  let p := Classical.choose (exPwParams x)
  have h1 : HasSum (fun n ↦ p.1 * exPwBase n) p.1 := by simpa using exPwBase_hasSum.mul_left p.1
  have h2 : HasSum (fun n ↦ (1 - p.1) * (if n = p.2 then 1 else 0 : ℝ)) (1 - p.1) := by
    simpa [mul_ite] using hasSum_ite_eq p.2 (1 - p.1)
  have h12 :
      HasSum (fun n ↦ p.1 * exPwBase n + (1 - p.1) * (if n = p.2 then 1 else 0 : ℝ)) 1 := by
    simpa [add_sub_cancel] using h1.add h2
  exact h12.congr_fun fun _ ↦ rfl

private lemma exPwWeight_mul_rat_hasSum (x : Set.Ioo (4 / 10 : ℝ) (6 / 10)) :
    HasSum (fun n ↦ exPwWeight x n * exPwRat n) x.1 := by
  let p := Classical.choose (exPwParams x)
  have hp := Classical.choose_spec (exPwParams x)
  have h1 : HasSum (fun n ↦ (p.1 * exPwBase n) * exPwRat n) (p.1 * exPwMean₀) :=
    (exPwRat_mul_base_summable.hasSum.mul_left p.1).congr_fun fun _ ↦ by ring
  have h2 : HasSum (fun n ↦ ((1 - p.1) * (if n = p.2 then 1 else 0 : ℝ)) * exPwRat n)
      ((1 - p.1) * exPwRat p.2) :=
    (hasSum_ite_eq p.2 ((1 - p.1) * exPwRat p.2)).congr_fun fun n ↦ by
      split_ifs with hnp
      · subst hnp; ring
      · simp
  have hadd := h1.add h2; rw [hp.2.2] at hadd
  exact hadd.congr_fun fun n ↦ by dsimp only [exPwWeight, p]; ring

private noncomputable def exPwMass (x : Set.Ioo (4 / 10 : ℝ) (6 / 10)) (p : Bool × ℕ) : ℝ :=
  if p.1 then exPwWeight x p.2 * exPwRat p.2 else exPwWeight x p.2 * (1 - exPwRat p.2)

private lemma exPwMass_nonneg (x : Set.Ioo (4 / 10 : ℝ) (6 / 10)) (p : Bool × ℕ) :
    0 ≤ exPwMass x p := by
  rcases p with ⟨_ | _, n⟩
  · exact mul_nonneg (exPwWeight_pos x n).le (by linarith [(exPwRat_mem n).2])
  · exact mul_nonneg (exPwWeight_pos x n).le (by linarith [(exPwRat_mem n).1])

private noncomputable def exPwPMF (x : Set.Ioo (4 / 10 : ℝ) (6 / 10)) : PMF (Bool × ℕ) :=
  ⟨fun p ↦ ENNReal.ofReal (exPwMass x p), CompleteLattice.summable.hasSum_iff.mpr (by
    rw [tsum_prod', tsum_comm]
    have hrow : ∀ n : ℕ, ∑' b : Bool, ENNReal.ofReal (exPwMass x (b, n)) =
        ENNReal.ofReal (exPwWeight x n) := fun n ↦ by
      rw [tsum_fintype, Fintype.sum_bool,
        ← ENNReal.ofReal_add (exPwMass_nonneg x (true, n)) (exPwMass_nonneg x (false, n))]
      congr 1; simp [exPwMass]; ring
    simp_rw [hrow]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ (exPwWeight_pos x n).le)
      (exPwWeight_hasSum x).summable, (exPwWeight_hasSum x).tsum_eq, ENNReal.ofReal_one])⟩

private lemma exPwPMF_apply (x : Set.Ioo (4 / 10 : ℝ) (6 / 10)) (p : Bool × ℕ) :
    exPwPMF x p = ENNReal.ofReal (exPwMass x p) := rfl

/-- Concrete countable family of probability measures on `Bool × ℕ`. -/
noncomputable def exPwMeasures (x : Set.Ioo (4 / 10 : ℝ) (6 / 10)) :
    ProbabilityMeasure (Bool × ℕ) :=
  (exPwPMF x).toMeasure.toProbabilityMeasure

/-- Target measurable event `A = {p : Bool × ℕ | p.1 = true}` in Example 1. -/
def exPwEvent : Set (Bool × ℕ) := {p | p.1 = true}
/-- Observable discrete random variable `N(b, n) = n` in Example 1. -/
def exPwRV : Bool × ℕ → ℝ := fun p ↦ (p.2 : ℝ)
/-- Outcome index map `n ↦ (n : ℝ)` in Example 1. -/
def exPwVal : ℕ → ℝ := fun n ↦ (n : ℝ)

private lemma exPwMeasures_coe (x : Set.Ioo (4 / 10 : ℝ) (6 / 10)) :
    (exPwMeasures x : Measure (Bool × ℕ)) = (exPwPMF x).toMeasure := rfl

private lemma exPwMeasures_real_singleton (x : Set.Ioo (4 / 10 : ℝ) (6 / 10)) (p : Bool × ℕ) :
    (exPwMeasures x : Measure (Bool × ℕ)).real {p} = exPwMass x p := by
  rw [measureReal_def, exPwMeasures_coe, (exPwPMF x).toMeasure_apply_singleton p
    (measurableSet_singleton p), exPwPMF_apply]
  exact ENNReal.toReal_ofReal (exPwMass_nonneg x p)

private lemma exPwMeasures_real_event (x : Set.Ioo (4 / 10 : ℝ) (6 / 10)) :
    (exPwMeasures x : Measure (Bool × ℕ)).real exPwEvent = x.1 := by
  rw [measureReal_def, exPwMeasures_coe, (exPwPMF x).toMeasure_apply_eq_tsum, tsum_prod',
    tsum_comm]
  have hrow : ∀ n : ℕ, ∑' b : Bool, exPwEvent.indicator (exPwPMF x) (b, n) =
      ENNReal.ofReal (exPwWeight x n * exPwRat n) := fun n ↦ by
    rw [tsum_fintype, Fintype.sum_bool,
      Set.indicator_of_mem (by simp [exPwEvent]),
      Set.indicator_of_notMem (by simp [exPwEvent]), exPwPMF_apply]
    simp [exPwMass]
  simp_rw [hrow]
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun n ↦ mul_nonneg (exPwWeight_pos x n).le (by linarith [(exPwRat_mem n).1]))
    (exPwWeight_mul_rat_hasSum x).summable, (exPwWeight_mul_rat_hasSum x).tsum_eq]
  exact ENNReal.toReal_ofReal (by linarith [x.2.1])

private lemma exPwMeasures_real_fiber (x : Set.Ioo (4 / 10 : ℝ) (6 / 10)) (n : ℕ) :
    (exPwMeasures x : Measure (Bool × ℕ)).real (exPwRV ⁻¹' {exPwVal n}) = exPwWeight x n := by
  have hset : exPwRV ⁻¹' {exPwVal n} = {(true, n)} ∪ {(false, n)} := by
    ext ⟨b, m⟩; cases b <;> simp [exPwRV, exPwVal, Nat.cast_inj]
  rw [hset, measureReal_union (by simp) (measurableSet_singleton _),
    exPwMeasures_real_singleton, exPwMeasures_real_singleton]
  simp [exPwMass]; ring

/-- The family `exPwMeasures` forms a discrete Bayes experiment for `(exPwRV, exPwVal)`. -/
theorem exPwMeasures_isBayesExperiment :
    IsBayesExperiment (Set.range exPwMeasures) exPwRV exPwVal := by
  refine ⟨measurable_of_countable exPwRV, fun _ _ h ↦ Nat.cast_injective h, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    have hsub : exPwRV ⁻¹' Set.range exPwVal = Set.univ := by
      ext ⟨_, n⟩; simp [exPwRV, exPwVal]
    rw [hsub]; simp
  · rintro _ ⟨x, rfl⟩ n
    rw [← measureReal_pos_iff_ne_zero, exPwMeasures_real_fiber]; exact exPwWeight_pos x n

/-- **Example 1**: `probValues (Set.range exPwMeasures) exPwEvent`
equals `(0.4, 0.6)`. -/
theorem exPwMeasures_probValues :
    probValues (Set.range exPwMeasures) exPwEvent = Set.Ioo (4 / 10 : ℝ) (6 / 10) := by
  ext r; rw [mem_probValues_iff]; constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; rw [exPwMeasures_real_event]; exact x.2
  · intro hr; exact ⟨exPwMeasures ⟨r, hr⟩, ⟨_, rfl⟩, exPwMeasures_real_event ⟨r, hr⟩⟩

/-- **Example 1 (`\eqref{lik_rat}`)**: the likelihood ratio satisfies
`P_x(N = n | A) / P_x(N = n | Aᶜ) = ((1 - x) * q_n) / (x * (1 - q_n))`. -/
theorem exPwMeasures_likelihood_ratio (x : Set.Ioo (4 / 10 : ℝ) (6 / 10)) (n : ℕ) :
    (((exPwMeasures x : Measure (Bool × ℕ))[|exPwEvent]).real (exPwRV ⁻¹' {exPwVal n})) /
      (((exPwMeasures x : Measure (Bool × ℕ))[|exPwEventᶜ]).real (exPwRV ⁻¹' {exPwVal n})) =
      ((1 - x.1) * ((ratIooEquiv n : ℚ) : ℝ)) /
        (x.1 * (1 - ((ratIooEquiv n : ℚ) : ℝ))) := by
  have hinterT : (exPwRV ⁻¹' {exPwVal n}) ∩ exPwEvent = {(true, n)} := by
    ext ⟨b, m⟩; cases b <;> simp [exPwRV, exPwVal, exPwEvent, Nat.cast_inj]
  have hinterF : (exPwRV ⁻¹' {exPwVal n}) ∩ exPwEventᶜ = {(false, n)} := by
    ext ⟨b, m⟩; cases b <;> simp [exPwRV, exPwVal, exPwEvent, Nat.cast_inj]
  rw [cond_measureReal_eq_div _ MeasurableSet.of_discrete _,
    cond_measureReal_eq_div _ MeasurableSet.of_discrete _, hinterT, hinterF,
    exPwMeasures_real_singleton, exPwMeasures_real_singleton,
    probReal_compl_eq_one_sub MeasurableSet.of_discrete, exPwMeasures_real_event]
  have hw0 : exPwWeight x n ≠ 0 := (exPwWeight_pos x n).ne'
  have hx0 : x.1 ≠ 0 := by linarith [x.2.1]
  have hx1 : 1 - x.1 ≠ 0 := by linarith [x.2.2]
  have hq1 : 1 - ((ratIooEquiv n : ℚ) : ℝ) ≠ 0 := by linarith [(ratIooEquiv n).2.2]
  dsimp only [exPwMass]
  simp only [↓reduceIte, Bool.false_eq_true]; rw [exPwRat]
  field_simp [hw0, hx0, hx1, hq1]

private lemma exPwMeasures_cond_event (x : Set.Ioo (4 / 10 : ℝ) (6 / 10)) (n : ℕ) :
    ((exPwMeasures x : Measure (Bool × ℕ))[|exPwRV ⁻¹' {exPwVal n}]).real exPwEvent =
      exPwRat n := by
  have hinter : exPwEvent ∩ (exPwRV ⁻¹' {exPwVal n}) = {(true, n)} := by
    ext ⟨b, m⟩; cases b <;> simp [exPwRV, exPwVal, exPwEvent, Nat.cast_inj]
  rw [cond_measureReal_eq_div _ MeasurableSet.of_discrete _, hinter,
    exPwMeasures_real_singleton, exPwMeasures_real_fiber]
  simp only [exPwMass, ↓reduceIte]; exact mul_div_cancel_left₀ _ (exPwWeight_pos x n).ne'

/-- **Example 1**: for every `n : ℕ`, `bayesLowerProb` and `bayesUpperProb` of `exPwEvent`
given `N = n` both equal `q_n`. -/
theorem exPwMeasures_bayesLower_eq_upper (n : ℕ) :
    bayesLowerProb (Set.range exPwMeasures) exPwEvent (exPwRV ⁻¹' {exPwVal n}) =
        ((ratIooEquiv n : ℚ) : ℝ) ∧
      bayesUpperProb (Set.range exPwMeasures) exPwEvent (exPwRV ⁻¹' {exPwVal n}) =
        ((ratIooEquiv n : ℚ) : ℝ) := by
  have hbv : bayesCondValues (Set.range exPwMeasures) exPwEvent (exPwRV ⁻¹' {exPwVal n}) =
      {exPwRat n} := by
    ext r; rw [mem_bayesCondValues_iff]; constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact exPwMeasures_cond_event x n
    · rintro rfl; exact ⟨exPwMeasures ⟨1 / 2, by norm_num⟩, ⟨_, rfl⟩, exPwMeasures_cond_event _ n⟩
  rw [bayesLowerProb_eq_sInf_bayesCondValues, bayesUpperProb_eq_sSup_bayesCondValues, hbv,
    csInf_singleton, csSup_singleton]
  exact ⟨rfl, rfl⟩

/-- **Example 1**: `exPwMeasures` exhibits strict mere pointwise Bayes
constriction of `exPwEvent` along `(exPwRV, exPwVal)`. -/
theorem exPwMeasures_strictMerelyPointwiseConstrictsBayes :
    StrictMerelyPointwiseConstrictsBayes (Set.range exPwMeasures) exPwEvent exPwRV exPwVal := by
  have hL : credalLowerProb (Set.range exPwMeasures) exPwEvent = 4 / 10 := by
    rw [credalLowerProb_eq_sInf_probValues, exPwMeasures_probValues, csInf_Ioo (by norm_num)]
  have hU : credalUpperProb (Set.range exPwMeasures) exPwEvent = 6 / 10 := by
    rw [credalUpperProb_eq_sSup_probValues, exPwMeasures_probValues, csSup_Ioo (by norm_num)]
  have hPn : (Set.range exPwMeasures).Nonempty := ⟨exPwMeasures ⟨1 / 2, by norm_num⟩, ⟨_, rfl⟩⟩
  rw [strictMerelyPointwiseConstrictsBayes_def]; refine ⟨?_, ?_, ?_⟩
  · rw [exPwMeasures_isBayesExperiment.strictPointwiseConstrictsBayes_iff_forall hPn]; intro n
    rw [(exPwMeasures_bayesLower_eq_upper n).1, (exPwMeasures_bayesLower_eq_upper n).2, hL, hU]
    exact exPwRat_mem n
  · rw [hL]; refine le_antisymm ?_ (le_csInf ⟨_, ⟨0, rfl⟩⟩ ?_)
    · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      have hmin : (4 / 10 : ℝ) < min (6 / 10) (4 / 10 + ε) :=
        lt_min (by norm_num) (by linarith)
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hmin
      let n := ratIooEquiv.symm ⟨q, hq1, hq2.trans_le (min_le_left _ _)⟩
      have hle := csInf_le (bddBelow_range_bayesLowerProb _ _ _ _)
        ⟨n, (exPwMeasures_bayesLower_eq_upper n).1⟩
      have hqn : ((ratIooEquiv n : ℚ) : ℝ) = q := by simp [n]
      exact hle.trans_lt (hqn ▸ hq2.trans_le (min_le_right _ _))
    · rintro _ ⟨n, rfl⟩; dsimp only
      rw [(exPwMeasures_bayesLower_eq_upper n).1]; exact (exPwRat_mem n).1.le
  · rw [hU]; refine le_antisymm (csSup_le ⟨_, ⟨0, rfl⟩⟩ ?_) ?_
    · rintro _ ⟨n, rfl⟩; dsimp only
      rw [(exPwMeasures_bayesLower_eq_upper n).2]; exact (exPwRat_mem n).2.le
    · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      have hmax : max (4 / 10 : ℝ) (6 / 10 - ε) < 6 / 10 :=
        max_lt (by norm_num) (by linarith)
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hmax
      let n := ratIooEquiv.symm ⟨q, (le_max_left _ _).trans_lt hq1, hq2⟩
      have hle := le_csSup (bddAbove_range_bayesUpperProb _ _ _ _)
        ⟨n, (exPwMeasures_bayesLower_eq_upper n).2⟩
      have hqn : ((ratIooEquiv n : ℚ) : ℝ) = q := by simp [n]
      linarith [(le_max_right (4 / 10 : ℝ) (6 / 10 - ε)).trans_lt hq1]

end Example1

/-! ### 6. Example 2: Coin-flip dilation (`\label{intro}`, lines 250–258) -/

section Example2

private noncomputable def coinWeight (p : Set.Icc (0 : ℝ) (1 / 2)) : Bool × Bool → ℝ
  | (true, true) => p.1
  | (true, false) => 1 / 2 - p.1
  | (false, true) => 1 / 2 - p.1
  | (false, false) => p.1

private lemma coinWeight_nonneg (p : Set.Icc (0 : ℝ) (1 / 2)) (x : Bool × Bool) :
    0 ≤ coinWeight p x := by
  rcases x with ⟨_ | _, _ | _⟩ <;> simp only [coinWeight] <;> linarith [p.2.1, p.2.2]

private lemma coinWeight_sum (p : Set.Icc (0 : ℝ) (1 / 2)) :
    coinWeight p (true, true) + coinWeight p (true, false) +
      coinWeight p (false, true) + coinWeight p (false, false) = 1 := by
  simp only [coinWeight]; ring

/-- Dependent fair-coin family `{P_p | p ∈ [0, 1/2]}` on `Bool × Bool` with `P_p(H₁ ∩ H₂) = p`. -/
noncomputable def coinDilationMeasures (p : Set.Icc (0 : ℝ) (1 / 2)) :
    ProbabilityMeasure (Bool × Bool) :=
  boolProdProbMeasure (coinWeight p) (coinWeight_nonneg p) (coinWeight_sum p)

/-- Heads on the first toss (`H₁`). -/
def coinH1 : Set (Bool × Bool) := {ω | ω.1 = true}
/-- Tails on the first toss (`T₁`). -/
def coinT1 : Set (Bool × Bool) := {ω | ω.1 = false}
/-- Heads on the second toss (`H₂`). -/
def coinH2 : Set (Bool × Bool) := {ω | ω.2 = true}

private lemma coinDilationMeasures_marginals (p : Set.Icc (0 : ℝ) (1 / 2)) :
    (coinDilationMeasures p : Measure (Bool × Bool)).real coinH1 = 1 / 2 ∧
      (coinDilationMeasures p : Measure (Bool × Bool)).real coinT1 = 1 / 2 ∧
      (coinDilationMeasures p : Measure (Bool × Bool)).real coinH2 = 1 / 2 ∧
      (coinDilationMeasures p : Measure (Bool × Bool)).real (coinH1 ∩ coinH2) = p.1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · rw [coinDilationMeasures, boolProdProbMeasure_real]
      simp [coinH1, coinT1, coinH2, coinWeight]

/-- Marginal lower and upper probabilities of `coinH2` both equal `1 / 2`. -/
theorem coinDilation_credal_H2 :
    credalLowerProb (Set.range coinDilationMeasures) coinH2 = 1 / 2 ∧
      credalUpperProb (Set.range coinDilationMeasures) coinH2 = 1 / 2 := by
  have hvals : probValues (Set.range coinDilationMeasures) coinH2 = {1 / 2} := by
    ext r; rw [mem_probValues_iff]; constructor
    · rintro ⟨_, ⟨p, rfl⟩, rfl⟩; exact (coinDilationMeasures_marginals p).2.2.1
    · rintro rfl; exact ⟨coinDilationMeasures ⟨0, by norm_num⟩, ⟨_, rfl⟩,
        (coinDilationMeasures_marginals ⟨0, by norm_num⟩).2.2.1⟩
  rw [credalLowerProb_eq_sInf_probValues, credalUpperProb_eq_sSup_probValues, hvals,
    csInf_singleton, csSup_singleton]
  exact ⟨rfl, rfl⟩

/-- Generalized Bayes conditional envelopes on `coinH2` given `coinH1` or `coinT1` dilate to
`[0, 1]`. -/
theorem coinDilation_bayes_envelopes :
    bayesLowerProb (Set.range coinDilationMeasures) coinH2 coinH1 = 0 ∧
      bayesUpperProb (Set.range coinDilationMeasures) coinH2 coinH1 = 1 ∧
      bayesLowerProb (Set.range coinDilationMeasures) coinH2 coinT1 = 0 ∧
      bayesUpperProb (Set.range coinDilationMeasures) coinH2 coinT1 = 1 := by
  have hcondH1 : ∀ p : Set.Icc (0 : ℝ) (1 / 2),
      ((coinDilationMeasures p : Measure (Bool × Bool))[|coinH1]).real coinH2 = 2 * p.1 := by
    intro p; rw [cond_measureReal_eq_div _ MeasurableSet.of_discrete _,
      (coinDilationMeasures_marginals p).1, Set.inter_comm,
      (coinDilationMeasures_marginals p).2.2.2]; ring
  have hcondT1 : ∀ p : Set.Icc (0 : ℝ) (1 / 2),
      ((coinDilationMeasures p : Measure (Bool × Bool))[|coinT1]).real coinH2 = 1 - 2 * p.1 := by
    intro p; rw [cond_measureReal_eq_div _ MeasurableSet.of_discrete _,
      (coinDilationMeasures_marginals p).2.1]
    have hi : (coinDilationMeasures p : Measure (Bool × Bool)).real (coinH2 ∩ coinT1) =
        1 / 2 - p.1 := by
      rw [coinDilationMeasures, boolProdProbMeasure_real]; simp [coinH2, coinT1, coinWeight]
    rw [hi]; ring
  have hbv1 : bayesCondValues (Set.range coinDilationMeasures) coinH2 coinH1 = Set.Icc 0 1 := by
    ext r; rw [mem_bayesCondValues_iff]; constructor
    · rintro ⟨_, ⟨p, rfl⟩, rfl⟩; rw [hcondH1]; exact ⟨by linarith [p.2.1], by linarith [p.2.2]⟩
    · rintro ⟨_, _⟩; exact ⟨coinDilationMeasures ⟨r / 2, by linarith, by linarith⟩, ⟨_, rfl⟩,
        by rw [hcondH1]; dsimp only; ring⟩
  have hbv2 : bayesCondValues (Set.range coinDilationMeasures) coinH2 coinT1 = Set.Icc 0 1 := by
    ext r; rw [mem_bayesCondValues_iff]; constructor
    · rintro ⟨_, ⟨p, rfl⟩, rfl⟩; rw [hcondT1]; exact ⟨by linarith [p.2.2], by linarith [p.2.1]⟩
    · rintro ⟨_, _⟩; exact ⟨coinDilationMeasures ⟨(1 - r) / 2, by linarith, by linarith⟩,
        ⟨_, rfl⟩, by rw [hcondT1]; dsimp only; ring⟩
  rw [bayesLowerProb_eq_sInf_bayesCondValues, bayesUpperProb_eq_sSup_bayesCondValues,
    bayesLowerProb_eq_sInf_bayesCondValues, bayesUpperProb_eq_sSup_bayesCondValues,
    hbv1, hbv2, csInf_Icc zero_le_one, csSup_Icc zero_le_one]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- **Example 2**: conditioning strictly dilates `coinH2` on both `coinH1` and `coinT1`. -/
theorem coinDilation_strictDilates :
    StrictDilatesCredal (Set.range coinDilationMeasures)
        (fun B ↦ bayesLowerProb (Set.range coinDilationMeasures) B coinH1)
        (fun B ↦ bayesUpperProb (Set.range coinDilationMeasures) B coinH1) coinH2 ∧
      StrictDilatesCredal (Set.range coinDilationMeasures)
        (fun B ↦ bayesLowerProb (Set.range coinDilationMeasures) B coinT1)
        (fun B ↦ bayesUpperProb (Set.range coinDilationMeasures) B coinT1) coinH2 := by
  simp only [strictDilatesCredal_iff, coinDilation_credal_H2.1, coinDilation_credal_H2.2,
    coinDilation_bayes_envelopes.1, coinDilation_bayes_envelopes.2.1,
    coinDilation_bayes_envelopes.2.2.1, coinDilation_bayes_envelopes.2.2.2]
  norm_num

end Example2

end Papers.arxiv_2301_05655
