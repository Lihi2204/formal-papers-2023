module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michele Caprio, Teddy Seidenfeld,
   "Constriction for sets of probabilities", arXiv:2301.05655, https://arxiv.org/abs/2301.05655.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Papers.arxiv_2301_05655.Defs
public import TauCeti.MeasureTheory.Measure.AddContent.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Dubins–de Finetti Conditioning, Complete Additivity, and Non-Conglomerability

Formalizes Appendix A (`\label{fin-add}`, lines 717–784) of `arXiv:2301.05655`
(`arXiv:2301.05655`) inside `namespace Papers.arxiv_2301_05655` under standard Lean axioms:
Definition 10 (`\label{congl}`: `IsConglomerableIn`, `IsConglomerableInProb`), Claims (1)–(2) &
discreteness (`IsCompletelyAdditive`, `completelyAdditive_discrete`,
`condProb_eq_div_of_isDeFinettiCondCoherent`, `isConglomerableIn_of_isCompletelyAdditive`,
`not_weakConstricts_of_isCompletelyAdditive`, `uncountableFam_*`), Example 3 (`\label{dubin_ex}`:
`hyperfilterContent`, `geomNatContent`, `dubinsContent`), and Illustrations 1–2 (`dubinsFamily1`,
`dubinsFamily2`, indexing `N : ℕ` with `2^{-(n+1)}`).

## Formalization notes
None.
-/

public section
namespace Papers.arxiv_2301_05655
open MeasureTheory Set
open scoped ENNReal Function NNReal ProbabilityTheory

/-! ### 1. Conglomerability and credal content envelopes -/
section Conglomerability
variable {Ω : Type*}

/-- Conditional probability `(P (A ∩ E)).toReal / (P E).toReal` for `AddContent ℝ≥0∞ univ`. -/
noncomputable def contentCondProb (P : AddContent ℝ≥0∞ (univ : Set (Set Ω))) (A E : Set Ω) : ℝ :=
  (P (A ∩ E)).toReal / (P E).toReal
theorem contentCondProb_def :
    @contentCondProb Ω = fun P A E ↦ (P (A ∩ E)).toReal / (P E).toReal := by rfl
@[simp, grind =] theorem contentCondProb_apply (P : AddContent ℝ≥0∞ (univ : Set (Set Ω)))
    (A E : Set Ω) : contentCondProb P A E = (P (A ∩ E)).toReal / (P E).toReal := by rfl
/-- Conglomerability of an `ℝ≥0∞`-valued additive content `P` in partition `ℰ`. -/
def IsConglomerableIn (P : AddContent ℝ≥0∞ (univ : Set (Set Ω))) (ℰ : Set (Set Ω)) : Prop :=
  ∀ (A : Set Ω) (k₁ k₂ : ℝ), (∀ E ∈ ℰ, 0 < (P E).toReal) → (∀ E ∈ ℰ,
    k₁ ≤ contentCondProb P A E ∧ contentCondProb P A E ≤ k₂) → k₁ ≤ (P A).toReal ∧ (P A).toReal ≤ k₂
theorem isConglomerableIn_def : @IsConglomerableIn Ω = fun P ℰ ↦ ∀ (A : Set Ω) (k₁ k₂ : ℝ),
    (∀ E ∈ ℰ, 0 < (P E).toReal) → (∀ E ∈ ℰ, k₁ ≤ contentCondProb P A E ∧
      contentCondProb P A E ≤ k₂) → k₁ ≤ (P A).toReal ∧ (P A).toReal ≤ k₂ := by rfl
@[simp, grind =] theorem isConglomerableIn_iff {P : AddContent ℝ≥0∞ (univ : Set (Set Ω))}
    {ℰ : Set (Set Ω)} : IsConglomerableIn P ℰ ↔ ∀ (A : Set Ω) (k₁ k₂ : ℝ),
      (∀ E ∈ ℰ, 0 < (P E).toReal) → (∀ E ∈ ℰ, k₁ ≤ contentCondProb P A E ∧
        contentCondProb P A E ≤ k₂) → k₁ ≤ (P A).toReal ∧ (P A).toReal ≤ k₂ := by exact Iff.rfl
/-- Conditional probability `P (A ∩ E) / P E` for a real-valued content on `univ`. -/
noncomputable def contentCondProbReal (P : AddContent ℝ (univ : Set (Set Ω))) (A E : Set Ω) : ℝ :=
  P (A ∩ E) / P E
theorem contentCondProbReal_def : @contentCondProbReal Ω = fun P A E ↦ P (A ∩ E) / P E := by rfl
@[simp, grind =] theorem contentCondProbReal_apply (P : AddContent ℝ (univ : Set (Set Ω)))
    (A E : Set Ω) : contentCondProbReal P A E = P (A ∩ E) / P E := by rfl
/-- Conglomerability in partition `ℰ` for a real-valued additive content on all subsets. -/
def IsConglomerableInReal (P : AddContent ℝ (univ : Set (Set Ω))) (ℰ : Set (Set Ω)) : Prop :=
  ∀ (A : Set Ω) (k₁ k₂ : ℝ), (∀ E ∈ ℰ, 0 < P E) → (∀ E ∈ ℰ, k₁ ≤ contentCondProbReal P A E ∧
    contentCondProbReal P A E ≤ k₂) → k₁ ≤ P A ∧ P A ≤ k₂
theorem isConglomerableInReal_def : @IsConglomerableInReal Ω = fun P ℰ ↦ ∀ (A : Set Ω)
    (k₁ k₂ : ℝ), (∀ E ∈ ℰ, 0 < P E) → (∀ E ∈ ℰ, k₁ ≤ contentCondProbReal P A E ∧
      contentCondProbReal P A E ≤ k₂) → k₁ ≤ P A ∧ P A ≤ k₂ := by rfl
@[simp, grind =] theorem isConglomerableInReal_iff {P : AddContent ℝ (univ : Set (Set Ω))}
    {ℰ : Set (Set Ω)} : IsConglomerableInReal P ℰ ↔ ∀ (A : Set Ω) (k₁ k₂ : ℝ),
      (∀ E ∈ ℰ, 0 < P E) → (∀ E ∈ ℰ, k₁ ≤ contentCondProbReal P A E ∧
        contentCondProbReal P A E ≤ k₂) → k₁ ≤ P A ∧ P A ≤ k₂ := by exact Iff.rfl
/-- Converting a finite `AddContent ℝ≥0∞` on `univ` to `AddContent ℝ` preserves
conglomerability. -/
theorem isConglomerableInReal_toReal_iff {P : AddContent ℝ≥0∞ (univ : Set (Set Ω))}
    (hP : ∀ u ∈ (univ : Set (Set Ω)), P u ≠ ∞) (ℰ : Set (Set Ω)) :
    IsConglomerableInReal (P.toReal hP) ℰ ↔ IsConglomerableIn P ℰ := by
  simp only [isConglomerableInReal_iff, isConglomerableIn_iff, contentCondProbReal_apply,
    contentCondProb_apply, AddContent.toReal_apply]
/-- Conglomerability in a measurable partition `ℰ` for a `ProbabilityMeasure Ω`. -/
def IsConglomerableInProb [MeasurableSpace Ω] (P : ProbabilityMeasure Ω) (ℰ : Set (Set Ω)) :
    Prop := ∀ (A : Set Ω), MeasurableSet A → ∀ (k₁ k₂ : ℝ), (∀ E ∈ ℰ,
  0 < (P : Measure Ω).real E) → (∀ E ∈ ℰ, k₁ ≤ ((P : Measure Ω)[|E]).real A ∧
    ((P : Measure Ω)[|E]).real A ≤ k₂) → k₁ ≤ (P : Measure Ω).real A ∧ (P : Measure Ω).real A ≤ k₂
theorem isConglomerableInProb_def [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
    (ℰ : Set (Set Ω)) : IsConglomerableInProb P ℰ = (∀ (A : Set Ω), MeasurableSet A →
      ∀ (k₁ k₂ : ℝ), (∀ E ∈ ℰ, 0 < (P : Measure Ω).real E) → (∀ E ∈ ℰ, k₁ ≤
        ((P : Measure Ω)[|E]).real A ∧ ((P : Measure Ω)[|E]).real A ≤ k₂) →
      k₁ ≤ (P : Measure Ω).real A ∧ (P : Measure Ω).real A ≤ k₂) := by rfl
@[simp, grind =] theorem isConglomerableInProb_iff [MeasurableSpace Ω]
    {P : ProbabilityMeasure Ω} {ℰ : Set (Set Ω)} : IsConglomerableInProb P ℰ ↔
      ∀ (A : Set Ω), MeasurableSet A → ∀ (k₁ k₂ : ℝ), (∀ E ∈ ℰ, 0 < (P : Measure Ω).real E) →
        (∀ E ∈ ℰ, k₁ ≤ ((P : Measure Ω)[|E]).real A ∧ ((P : Measure Ω)[|E]).real A ≤ k₂) →
        k₁ ≤ (P : Measure Ω).real A ∧ (P : Measure Ω).real A ≤ k₂ := by exact Iff.rfl

private lemma summable_tsum_partition [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
    {ℰ : Set (Set Ω)} (hcnt : ℰ.Countable) (hmeas : ∀ E ∈ ℰ, MeasurableSet E)
    (hdisj : ℰ.Pairwise Disjoint) {B : Set Ω} (hB : MeasurableSet B) :
    Summable (fun E : ℰ ↦ (P : Measure Ω).real (B ∩ E.1)) ∧
      ∑' E : ℰ, (P : Measure Ω).real (B ∩ E.1) = (P : Measure Ω).real (B ∩ ⋃₀ ℰ) := by
  have := hcnt.to_subtype
  have heq : (P : Measure Ω) (B ∩ ⋃₀ ℰ) = ∑' E : ℰ, (P : Measure Ω) (B ∩ E.1) := by
    rw [show B ∩ ⋃₀ ℰ = ⋃ E : ℰ, B ∩ E.1 from by ext x; simp]
    exact measure_iUnion (fun E₁ E₂ h ↦ (hdisj E₁.2 E₂.2 (Subtype.coe_ne_coe.mpr h)).mono
      inter_subset_right inter_subset_right) fun E ↦ hB.inter (hmeas E.1 E.2)
  exact ⟨ENNReal.summable_toReal (heq ▸ measure_ne_top _ _),
    by rw [measureReal_def, heq, ENNReal.tsum_toReal_eq fun _ ↦ measure_ne_top _ _]; rfl⟩
/-- Every countably additive `ProbabilityMeasure Ω` is conglomerable in every countable
measurable partition `ℰ` of `Ω`. -/
theorem isConglomerableIn_of_probabilityMeasure [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
    {ℰ : Set (Set Ω)} (hcnt : ℰ.Countable) (hmeas : ∀ E ∈ ℰ, MeasurableSet E)
    (hdisj : ℰ.Pairwise Disjoint) (huniv : ⋃₀ ℰ = univ) : IsConglomerableInProb P ℰ := by
  intro A hA k₁ k₂ hpos hbd; have hA' := summable_tsum_partition P hcnt hmeas hdisj hA
  have hU' := summable_tsum_partition P hcnt hmeas hdisj MeasurableSet.univ
  simp only [huniv, inter_univ, univ_inter, probReal_univ] at hU' hA'
  have hd : ∀ E : ℰ, k₁ * (P : Measure Ω).real E.1 ≤ (P : Measure Ω).real (A ∩ E.1) ∧
      (P : Measure Ω).real (A ∩ E.1) ≤ k₂ * (P : Measure Ω).real E.1 := fun E ↦ by
    have h := hbd E.1 E.2; rw [cond_measureReal_eq_div P (hmeas E.1 E.2) A] at h
    exact ⟨(le_div_iff₀ (hpos E.1 E.2)).mp h.1, (div_le_iff₀ (hpos E.1 E.2)).mp h.2⟩
  refine ⟨?_, ?_⟩
  · rw [← mul_one k₁, ← hU'.2, ← tsum_mul_left, ← hA'.2]
    exact Summable.tsum_le_tsum (fun E ↦ (hd E).1) (hU'.1.mul_left k₁) hA'.1
  · rw [← mul_one k₂, ← hU'.2, ← tsum_mul_left, ← hA'.2]
    exact Summable.tsum_le_tsum (fun E ↦ (hd E).2) hA'.1 (hU'.1.mul_left k₂)
/-- On a discrete measurable space, a `ProbabilityMeasure` induces a conglomerable content. -/
theorem isConglomerableIn_of_discrete [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) {ℰ : Set (Set Ω)} (hcnt : ℰ.Countable)
    (hdisj : ℰ.Pairwise Disjoint) (huniv : ⋃₀ ℰ = univ) :
    IsConglomerableIn (IsSetRing.addContent_of_union (fun s ↦ (P : Measure Ω) s) isSetRing_univ
      (by simp) (fun _ _ h ↦ measure_union h .of_discrete)) ℰ :=
  fun A k₁ k₂ hpos hbd ↦ isConglomerableIn_of_probabilityMeasure P hcnt (fun _ _ ↦ .of_discrete)
    hdisj huniv A .of_discrete k₁ k₂ hpos fun E hE ↦ by
      have h : k₁ ≤ (P : Measure Ω).real (A ∩ E) / (P : Measure Ω).real E ∧
          (P : Measure Ω).real (A ∩ E) / (P : Measure Ω).real E ≤ k₂ := hbd E hE
      rwa [← cond_measureReal_eq_div P .of_discrete A] at h

/-- Lower probability envelope `inf_{P ∈ 𝓒} (P A).toReal` for a set `𝓒` of contents. -/
noncomputable def contentLowerProb (𝓒 : Set (AddContent ℝ≥0∞ (univ : Set (Set Ω)))) (A : Set Ω) :
    ℝ := sInf ((fun P ↦ (P A).toReal) '' 𝓒)
theorem contentLowerProb_def :
    @contentLowerProb Ω = fun 𝓒 A ↦ sInf ((fun P ↦ (P A).toReal) '' 𝓒) := by rfl
@[simp, grind =] theorem contentLowerProb_apply (𝓒 : Set (AddContent ℝ≥0∞ (univ : Set (Set Ω))))
    (A : Set Ω) : contentLowerProb 𝓒 A = sInf ((fun P ↦ (P A).toReal) '' 𝓒) := by rfl
/-- Upper probability envelope `sup_{P ∈ 𝓒} (P A).toReal` for a set `𝓒` of contents. -/
noncomputable def contentUpperProb (𝓒 : Set (AddContent ℝ≥0∞ (univ : Set (Set Ω)))) (A : Set Ω) :
    ℝ := sSup ((fun P ↦ (P A).toReal) '' 𝓒)
theorem contentUpperProb_def :
    @contentUpperProb Ω = fun 𝓒 A ↦ sSup ((fun P ↦ (P A).toReal) '' 𝓒) := by rfl
@[simp, grind =] theorem contentUpperProb_apply (𝓒 : Set (AddContent ℝ≥0∞ (univ : Set (Set Ω))))
    (A : Set Ω) : contentUpperProb 𝓒 A = sSup ((fun P ↦ (P A).toReal) '' 𝓒) := by rfl
/-- Lower conditional probability envelope `inf_{P ∈ 𝓒} P(A | E)` for a set `𝓒` of contents. -/
noncomputable def contentBayesLowerProb (𝓒 : Set (AddContent ℝ≥0∞ (univ : Set (Set Ω))))
    (A E : Set Ω) : ℝ := sInf ((fun P ↦ contentCondProb P A E) '' 𝓒)
theorem contentBayesLowerProb_def :
    @contentBayesLowerProb Ω = fun 𝓒 A E ↦ sInf ((fun P ↦ contentCondProb P A E) '' 𝓒) := by rfl
@[simp, grind =] theorem contentBayesLowerProb_apply
    (𝓒 : Set (AddContent ℝ≥0∞ (univ : Set (Set Ω)))) (A E : Set Ω) :
    contentBayesLowerProb 𝓒 A E = sInf ((fun P ↦ contentCondProb P A E) '' 𝓒) := by rfl
/-- Upper conditional probability envelope `sup_{P ∈ 𝓒} P(A | E)` for a set `𝓒` of contents. -/
noncomputable def contentBayesUpperProb (𝓒 : Set (AddContent ℝ≥0∞ (univ : Set (Set Ω))))
    (A E : Set Ω) : ℝ := sSup ((fun P ↦ contentCondProb P A E) '' 𝓒)
theorem contentBayesUpperProb_def :
    @contentBayesUpperProb Ω = fun 𝓒 A E ↦ sSup ((fun P ↦ contentCondProb P A E) '' 𝓒) := by rfl
@[simp, grind =] theorem contentBayesUpperProb_apply
    (𝓒 : Set (AddContent ℝ≥0∞ (univ : Set (Set Ω)))) (A E : Set Ω) :
    contentBayesUpperProb 𝓒 A E = sSup ((fun P ↦ contentCondProb P A E) '' 𝓒) := by rfl
end Conglomerability

/-! ### 2. Complete additivity, discreteness, uniform `[0, 1]`, and uncountable constriction -/
section CompleteAdditivity

/-- Complete additivity: every measurable union of `P`-null measurable events is `P`-null. -/
def IsCompletelyAdditive {Ω : Type*} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω) : Prop :=
  ∀ U : Set (Set Ω), (∀ u ∈ U, MeasurableSet u ∧ (P : Measure Ω) u = 0) →
    MeasurableSet (⋃₀ U) → (P : Measure Ω) (⋃₀ U) = 0
theorem isCompletelyAdditive_def {Ω : Type*} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω) :
    IsCompletelyAdditive P = (∀ U : Set (Set Ω), (∀ u ∈ U, MeasurableSet u ∧
      (P : Measure Ω) u = 0) → MeasurableSet (⋃₀ U) → (P : Measure Ω) (⋃₀ U) = 0) := by rfl
@[simp, grind =] theorem isCompletelyAdditive_iff {Ω : Type*} [MeasurableSpace Ω]
    {P : ProbabilityMeasure Ω} : IsCompletelyAdditive P ↔ ∀ U : Set (Set Ω), (∀ u ∈ U,
      MeasurableSet u ∧ (P : Measure Ω) u = 0) → MeasurableSet (⋃₀ U) →
      (P : Measure Ω) (⋃₀ U) = 0 := by exact Iff.rfl

private lemma finite_level_singleton_pos {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (P : ProbabilityMeasure Ω) (n : ℕ) :
    {ω : Ω | (1 : ℝ≥0∞) / (n + 1) ≤ (P : Measure Ω) {ω}}.Finite := by
  by_contra hinf; obtain ⟨s, hs, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (n + 2)
  have hle : (n + 2 : ℝ≥0∞) * (n + 1 : ℝ≥0∞)⁻¹ ≤ 1 := calc
    _ ≤ ∑ ω ∈ s, (P : Measure Ω) {ω} := by
        simpa [hcard, one_div] using Finset.sum_le_sum fun ω hω ↦
          show (1 : ℝ≥0∞) / (n + 1) ≤ _ from hs hω
    _ = (P : Measure Ω) (s : Set Ω) := sum_measure_singleton
    _ ≤ 1 := by simpa using measure_mono (μ := (P : Measure Ω)) (subset_univ (s : Set Ω))
  have hlt : (1 : ℝ≥0∞) < (n + 2 : ℝ≥0∞) * (n + 1 : ℝ≥0∞)⁻¹ := by
    rw [← div_eq_mul_inv, ENNReal.lt_div_iff_mul_lt (Or.inr (by simp)) (Or.inr one_ne_zero),
      one_mul]; norm_cast; omega
  exact absurd (hlt.trans_le hle) (lt_irrefl _)
/-- For any probability measure with measurable singletons, `{ω | 0 < P {ω}}` is countable. -/
theorem countable_pos_singleton_of_probabilityMeasure {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (P : ProbabilityMeasure Ω) :
    {ω : Ω | 0 < (P : Measure Ω) {ω}}.Countable := by
  refine (countable_iUnion fun n ↦ (finite_level_singleton_pos P n).countable).mono
    fun ω (hp : 0 < (P : Measure Ω) {ω}) ↦ ?_
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (ENNReal.toReal_pos hp.ne' (measure_ne_top _ _))
  refine mem_iUnion.mpr ⟨n, ?_⟩
  rw [mem_ofPred_eq, ← ENNReal.ofReal_toReal (measure_ne_top (P : Measure Ω) {ω}),
    show (1 : ℝ≥0∞) / (n + 1) = ENNReal.ofReal (1 / (n + 1 : ℝ)) by
      rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one]; congr 1; norm_cast]
  exact ENNReal.ofReal_le_ofReal hn.le
/-- On a measurable space with measurable singletons, every completely additive
`ProbabilityMeasure Ω` is supported on `{ω | 0 < P {ω}}` with atom-sum representation. -/
theorem completelyAdditive_discrete {Ω : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (P : ProbabilityMeasure Ω) (hca : IsCompletelyAdditive P) :
    let S : Set Ω := {ω : Ω | 0 < (P : Measure Ω) {ω}}
    S.Countable ∧ (∑' ω : S, (P : Measure Ω) {ω.1} = 1) ∧ (∀ A : Set Ω,
      (P : Measure Ω) A = ∑' ω : S, indicator A (fun x ↦ (P : Measure Ω) {x}) ω.1) := by
  intro S; have hcnt := countable_pos_singleton_of_probabilityMeasure P; have := hcnt.to_subtype
  have hSm : MeasurableSet S := hcnt.measurableSet
  have hSc : (P : Measure Ω) Sᶜ = 0 := by
    have hUnion : ⋃₀ ((fun ω : Ω ↦ ({ω} : Set Ω)) '' Sᶜ) = Sᶜ := by ext ω; simp
    exact hUnion ▸ hca ((fun ω : Ω ↦ ({ω} : Set Ω)) '' Sᶜ)
      (by rintro _ ⟨ω, hω, rfl⟩; exact ⟨measurableSet_singleton ω, by simpa [S] using hω⟩)
      (by rw [hUnion]; exact hSm.compl)
  have hS1 : (P : Measure Ω) S = 1 := by
    simpa [hSc] using measure_add_measure_compl (μ := (P : Measure Ω)) (s := S) hSm
  have hdisj : Pairwise (Disjoint on fun ω : S ↦ ({ω.1} : Set Ω)) := fun _ _ h ↦
    disjoint_singleton.mpr (Subtype.coe_ne_coe.mpr h)
  refine ⟨hcnt, ?_, fun A ↦ ?_⟩
  · conv_rhs => rw [← hS1, show S = ⋃ ω : S, ({ω.1} : Set Ω) from by ext ω; simp]
    exact (measure_iUnion hdisj fun ω ↦ measurableSet_singleton ω.1).symm
  · have hA : (P : Measure Ω) A = (P : Measure Ω) (A ∩ S) := by
      have hdiff : (P : Measure Ω) (A ∩ S) + (P : Measure Ω) (A \ S) = (P : Measure Ω) A :=
        measure_inter_add_sdiff A hSm
      simpa [measure_mono_null (sdiff_subset_compl (s := A) (t := S)) hSc] using hdiff.symm
    have hAm : ∀ ω : S, MeasurableSet (A ∩ {ω.1}) := fun ω ↦ by
      by_cases hω : ω.1 ∈ A <;> simp [hω]
    rw [hA, show A ∩ S = ⋃ ω : S, A ∩ {ω.1} from by ext ω; simp,
      measure_iUnion (fun _ _ h ↦ (hdisj h).mono inter_subset_right inter_subset_right) hAm]
    exact tsum_congr fun ω ↦ by by_cases hω : ω.1 ∈ A <;> simp [hω]

/-- Uniform Lebesgue probability measure on `Icc (0 : ℝ) 1`. -/
noncomputable def uniformIccProbMeasure : ProbabilityMeasure (Icc (0 : ℝ) 1) :=
  ⟨((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)).comap Subtype.val, ⟨by
    rw [(MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply, image_univ,
      Subtype.range_coe_subtype, ofPred_mem_eq, Measure.restrict_apply_self, Real.volume_Icc]
    simp⟩⟩
theorem uniformIccProbMeasure_def : (uniformIccProbMeasure : Measure (Icc (0 : ℝ) 1)) =
    ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)).comap Subtype.val := by rfl
@[simp, grind =] theorem uniformIccProbMeasure_singleton (x : Icc (0 : ℝ) 1) :
    (uniformIccProbMeasure : Measure (Icc (0 : ℝ) 1)) {x} = 0 := by
  rw [uniformIccProbMeasure_def, (MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply,
    image_singleton, Measure.restrict_apply (measurableSet_singleton x.1)]
  exact measure_mono_null inter_subset_left (measure_singleton (μ := volume) x.1)
/-- `uniformIccProbMeasure` is countably additive yet NOT completely additive. -/
theorem exists_countablyAdditive_not_completelyAdditive :
    (uniformIccProbMeasure : Measure (Icc (0 : ℝ) 1)).toAddContent.IsCountablyAdditive ∧
      ¬ IsCompletelyAdditive uniformIccProbMeasure := by
  refine ⟨isCountablyAdditive_toAddContent _, fun hca ↦ ?_⟩
  let U : Set (Set (Icc (0 : ℝ) 1)) := range (fun x : Icc (0 : ℝ) 1 ↦ ({x} : Set _))
  have hun : ⋃₀ U = univ := by
    ext x; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨{x}, ⟨x, rfl⟩, rfl⟩⟩
  have h0 := hca U (by rintro _ ⟨x, rfl⟩; exact ⟨measurableSet_singleton x,
    uniformIccProbMeasure_singleton x⟩) (by rw [hun]; exact MeasurableSet.univ)
  rw [hun, measure_univ] at h0; exact one_ne_zero h0

private lemma ofReal_sub_add_of_mem {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    ENNReal.ofReal (1 - x) + ENNReal.ofReal x = 1 := by
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr h1) h0]; simp
private noncomputable def boolProbMeasure (α : Ioo (0 : ℝ) 1) : ProbabilityMeasure Bool :=
  ⟨ENNReal.ofReal α.1 • Measure.dirac true + ENNReal.ofReal (1 - α.1) • Measure.dirac false, ⟨by
    simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [add_comm, ofReal_sub_add_of_mem α.2.1.le α.2.2.le]⟩⟩
/-- Countably additive, non-completely-additive probability family `P_α` on `Bool × Icc 0 1`
exhibiting non-conglomerability and strict uniform constriction across an uncountable
partition. -/
noncomputable def uncountableFam (α : Ioo (0 : ℝ) 1) :
    ProbabilityMeasure (Bool × Icc (0 : ℝ) 1) := (boolProbMeasure α).prod uniformIccProbMeasure
theorem uncountableFam_def (α : Ioo (0 : ℝ) 1) :
    (uncountableFam α : Measure (Bool × Icc (0 : ℝ) 1)) =
      (ENNReal.ofReal α.1 • Measure.dirac true +
        ENNReal.ofReal (1 - α.1) • Measure.dirac false).prod uniformIccProbMeasure := by
  rw [uncountableFam, ProbabilityMeasure.toMeasure_prod]; rfl
/-- Target event `A = {true} × [0, 1]` in `Bool × [0, 1]`. -/
def uncountableEventTrue : Set (Bool × Icc (0 : ℝ) 1) := {p | p.1 = true}
theorem uncountableEventTrue_def :
    uncountableEventTrue = {p : Bool × Icc (0 : ℝ) 1 | p.1 = true} := by rfl
@[simp, grind =] theorem mem_uncountableEventTrue_iff {p : Bool × Icc (0 : ℝ) 1} :
    p ∈ uncountableEventTrue ↔ p.1 = true := by exact Iff.rfl
/-- Partition cell `E_x = {(true, x), (false, x)}` at `x ∈ [0, 1]`. -/
def uncountableFiber (x : Icc (0 : ℝ) 1) : Set (Bool × Icc (0 : ℝ) 1) := {(true, x), (false, x)}
theorem uncountableFiber_def (x : Icc (0 : ℝ) 1) :
    uncountableFiber x = {(true, x), (false, x)} := by rfl
@[simp, grind =] theorem mem_uncountableFiber_iff {x : Icc (0 : ℝ) 1}
    {p : Bool × Icc (0 : ℝ) 1} : p ∈ uncountableFiber x ↔ p.2 = x := by
  rcases p with ⟨b, y⟩; cases b <;> simp [uncountableFiber_def]
/-- Uncountable partition `{E_x | x ∈ [0, 1]}` of `Bool × [0, 1]`. -/
def uncountablePartition : Set (Set (Bool × Icc (0 : ℝ) 1)) := range uncountableFiber
theorem uncountablePartition_def : uncountablePartition = range uncountableFiber := by rfl
@[simp, grind =] theorem mem_uncountablePartition_iff {E : Set (Bool × Icc (0 : ℝ) 1)} :
    E ∈ uncountablePartition ↔ ∃ x, uncountableFiber x = E := by exact Iff.rfl
/-- Every fiber `E_x` is measurable and `P_α(E_x) = 0`. -/
theorem uncountableFam_fiber_zero (α : Ioo (0 : ℝ) 1) (x : Icc (0 : ℝ) 1) :
    MeasurableSet (uncountableFiber x) ∧
      (uncountableFam α : Measure (Bool × Icc (0 : ℝ) 1)) (uncountableFiber x) = 0 := by
  rw [show uncountableFiber x = univ ×ˢ {x} by ext ⟨b, y⟩; simp]
  exact ⟨MeasurableSet.univ.prod (measurableSet_singleton x),
    by rw [uncountableFam_def, Measure.prod_prod, uniformIccProbMeasure_singleton, mul_zero]⟩
/-- `uncountablePartition` is uncountable, pairwise disjoint, covers `univ`, with measurable
cells. -/
theorem uncountablePartition_spec :
    ¬ uncountablePartition.Countable ∧ uncountablePartition.Pairwise Disjoint ∧
      ⋃₀ uncountablePartition = univ ∧ ∀ E ∈ uncountablePartition, MeasurableSet E := by
  have hun : ⋃₀ uncountablePartition = univ := by
    ext ⟨b, x⟩; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨uncountableFiber x, ⟨x, rfl⟩, by simp⟩⟩
  let α₀ : Ioo (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  refine ⟨fun hcnt ↦ ?_, ?_, hun, fun _ ⟨x, hx⟩ ↦ hx ▸ (uncountableFam_fiber_zero α₀ x).1⟩
  · have h0 := (measure_sUnion_null_iff (μ := (uncountableFam α₀ : Measure _)) hcnt).mpr
      fun _ ⟨x, hx⟩ ↦ hx ▸ (uncountableFam_fiber_zero α₀ x).2
    rw [hun, measure_univ] at h0; exact one_ne_zero h0
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hne; rw [disjoint_left]; intro p hpx hpy
    exact hne (congrArg uncountableFiber ((mem_uncountableFiber_iff.mp hpx).symm.trans
      (mem_uncountableFiber_iff.mp hpy)))
/-- `uncountableFam α` is NOT completely additive. -/
theorem uncountableFam_not_isCompletelyAdditive (α : Ioo (0 : ℝ) 1) :
    ¬ IsCompletelyAdditive (uncountableFam α) := fun hca ↦ by
  have hun := uncountablePartition_spec.2.2.1
  have h0 := hca uncountablePartition (by rintro _ ⟨x, rfl⟩; exact uncountableFam_fiber_zero α x)
    (by rw [hun]; exact MeasurableSet.univ)
  rw [hun, measure_univ] at h0; exact one_ne_zero h0
/-- `(uncountableFam α).real uncountableEventTrue = α`. -/
theorem uncountableFam_eventTrue (α : Ioo (0 : ℝ) 1) :
    (uncountableFam α : Measure (Bool × Icc (0 : ℝ) 1)).real uncountableEventTrue = α.1 := by
  rw [show uncountableEventTrue = ({true} : Set Bool) ×ˢ univ by ext ⟨b, x⟩; simp,
    measureReal_def, uncountableFam_def, Measure.prod_prod]; simp [ENNReal.toReal_ofReal α.2.1.le]
/-- Conditional `q_x(· | E_x) = (1/2) δ_{(true, x)} + (1/2) δ_{(false, x)}` supported on `E_x`. -/
noncomputable def uncountableCondMeasure (x : Icc (0 : ℝ) 1) :
    ProbabilityMeasure (Bool × Icc (0 : ℝ) 1) :=
  ⟨(1 / 2 : ℝ≥0∞) • Measure.dirac (true, x) + (1 / 2 : ℝ≥0∞) • Measure.dirac (false, x), ⟨by
    simp [ENNReal.inv_two_add_inv_two]⟩⟩
theorem uncountableCondMeasure_def (x : Icc (0 : ℝ) 1) :
    (uncountableCondMeasure x : Measure (Bool × Icc (0 : ℝ) 1)) = (1 / 2 : ℝ≥0∞) •
      Measure.dirac (true, x) + (1 / 2 : ℝ≥0∞) • Measure.dirac (false, x) := by rfl
@[simp, grind =] theorem uncountableCondMeasure_fiber (x : Icc (0 : ℝ) 1) :
    (uncountableCondMeasure x : Measure (Bool × Icc (0 : ℝ) 1)) (uncountableFiber x) = 1 := by
  rw [uncountableCondMeasure_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.dirac_apply, Measure.dirac_apply]; simp [one_div, ENNReal.inv_two_add_inv_two]
theorem uncountableCondMeasure_real_apply (x : Icc (0 : ℝ) 1) (B : Set (Bool × Icc (0 : ℝ) 1)) :
    (uncountableCondMeasure x : Measure (Bool × Icc (0 : ℝ) 1)).real B =
      (1 / 2 : ℝ) * indicator B 1 (true, x) + (1 / 2 : ℝ) * indicator B 1 (false, x) := by
  rw [uncountableCondMeasure_def, measureReal_add_apply (ENNReal.mul_ne_top (by simp)
    (measure_ne_top _ _)) (ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)),
    measureReal_def, measureReal_def]
  simp only [smul_apply, smul_eq_mul, ENNReal.toReal_mul, one_div, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat, Measure.dirac_apply]
  congr 2 <;> [by_cases h : (true, x) ∈ B <;> simp [h]; by_cases h : (false, x) ∈ B <;> simp [h]]
theorem uncountableCondMeasure_eventTrue (x : Icc (0 : ℝ) 1) :
    (uncountableCondMeasure x : Measure (Bool × Icc (0 : ℝ) 1)).real uncountableEventTrue =
      1 / 2 := by rw [uncountableCondMeasure_real_apply]; norm_num [mem_uncountableEventTrue_iff]

/-- De Finetti conditional coherence for events `(B_i | H_i)` with prices `p_i`. -/
def IsDeFinettiCondCoherent {Ω : Type*} {n : ℕ} (H B : Fin n → Set Ω) (p : Fin n → ℝ) : Prop :=
  ∀ c : Fin n → ℝ, (∃ i : Fin n, c i ≠ 0 ∧ (H i).Nonempty) →
    ∃ ω ∈ {ω : Ω | ∃ i : Fin n, c i ≠ 0 ∧ ω ∈ H i}, 0 ≤ ∑ i : Fin n,
      c i * indicator (H i) (1 : Ω → ℝ) ω * (indicator (B i) (1 : Ω → ℝ) ω - p i)
theorem isDeFinettiCondCoherent_def {Ω : Type*} {n : ℕ} (H B : Fin n → Set Ω) (p : Fin n → ℝ) :
    IsDeFinettiCondCoherent H B p = (∀ c : Fin n → ℝ, (∃ i : Fin n, c i ≠ 0 ∧ (H i).Nonempty) →
      ∃ ω ∈ {ω : Ω | ∃ i : Fin n, c i ≠ 0 ∧ ω ∈ H i}, 0 ≤ ∑ i : Fin n,
        c i * indicator (H i) (1 : Ω → ℝ) ω * (indicator (B i) (1 : Ω → ℝ) ω - p i)) := by rfl
@[simp, grind =] theorem isDeFinettiCondCoherent_iff {Ω : Type*} {n : ℕ} (H B : Fin n → Set Ω)
    (p : Fin n → ℝ) : IsDeFinettiCondCoherent H B p ↔
      ∀ c : Fin n → ℝ, (∃ i : Fin n, c i ≠ 0 ∧ (H i).Nonempty) →
        ∃ ω ∈ {ω : Ω | ∃ i : Fin n, c i ≠ 0 ∧ ω ∈ H i}, 0 ≤ ∑ i : Fin n, c i *
          indicator (H i) (1 : Ω → ℝ) ω * (indicator (B i) (1 : Ω → ℝ) ω - p i) := by exact Iff.rfl

/-- **Ratio rule from Dubins–de Finetti conditional coherence**: if `(H, B, p)` satisfies
`IsDeFinettiCondCoherent H B p` with `H 0 = univ`, `B 0 = E`, `H 1 = univ`, `B 1 = A ∩ E`,
`H 2 = E`, `B 2 = A`, and `0 < p 0`, then `p 2 = p 1 / p 0`. -/
theorem condProb_eq_div_of_isDeFinettiCondCoherent {Ω : Type*} [Nonempty Ω]
    {H B : Fin 3 → Set Ω} {p : Fin 3 → ℝ} (hcoh : IsDeFinettiCondCoherent H B p)
    {A E : Set Ω} (hH0 : H 0 = univ) (hB0 : B 0 = E) (hH1 : H 1 = univ) (hB1 : B 1 = A ∩ E)
    (hH2 : H 2 = E) (hB2 : B 2 = A) (hp0 : 0 < p 0) :
    p 2 = p 1 / p 0 := by
  by_cases hs : p 1 - p 0 * p 2 = 0
  · exact (eq_div_iff hp0.ne').mpr (by linarith)
  · exfalso
    let s : ℝ := p 1 - p 0 * p 2
    let c : Fin 3 → ℝ := ![-s * p 2, s, -s]
    obtain ⟨ω, _, hgain⟩ := hcoh c ⟨1, hs, by rw [hH1]; exact Set.univ_nonempty⟩
    rw [Fin.sum_univ_three] at hgain
    simp only [c, hH0, hB0, hH1, hB1, hH2, hB2, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, indicator_univ, Pi.one_apply, mul_one] at hgain
    have hind : indicator (A ∩ E) (1 : Ω → ℝ) ω =
        indicator A (1 : Ω → ℝ) ω * indicator E (1 : Ω → ℝ) ω := by
      by_cases hA : ω ∈ A <;> by_cases hE : ω ∈ E <;> simp [hA, hE]
    rw [hind] at hgain
    have hid : (-s * p 2) * (indicator E (1 : Ω → ℝ) ω - p 0) +
        s * (indicator A (1 : Ω → ℝ) ω * indicator E (1 : Ω → ℝ) ω - p 1) +
        -s * indicator E (1 : Ω → ℝ) ω * (indicator A (1 : Ω → ℝ) ω - p 2) = -s ^ 2 := by
      dsimp only [s]
      ring
    have hsq : 0 < s ^ 2 := sq_pos_of_ne_zero hs
    linarith

private lemma condProb_mem_Icc_of_isDeFinettiCondCoherent {Ω : Type*} {E A : Set Ω}
    {p0 p1 r : ℝ} (hE : E.Nonempty)
    (hcoh : IsDeFinettiCondCoherent ![univ, univ, E] ![E, A ∩ E, A] ![p0, p1, r]) :
    0 ≤ r ∧ r ≤ 1 := by
  have extract_mem : ∀ {c2 : ℝ} {ω : Ω},
      (∃ i : Fin 3, (![0, 0, c2] : Fin 3 → ℝ) i ≠ 0 ∧
        ω ∈ (![univ, univ, E] : Fin 3 → Set Ω) i) → ω ∈ E := by
    rintro c2 ω ⟨i, hci, hi⟩
    fin_cases i
    · simp at hci
    · simp at hci
    · exact hi
  constructor
  · obtain ⟨ω, hmem, hgain⟩ := hcoh ![0, 0, -1] ⟨2, by norm_num, hE⟩
    have hωE : ω ∈ E := extract_mem hmem
    rw [Fin.sum_univ_three] at hgain
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      zero_mul, zero_add, indicator_of_mem hωE, Pi.one_apply, mul_one] at hgain
    have h0 : (0 : ℝ) ≤ indicator A (1 : Ω → ℝ) ω :=
      indicator_nonneg (fun _ _ ↦ zero_le_one) ω
    linarith
  · obtain ⟨ω, hmem, hgain⟩ := hcoh ![0, 0, 1] ⟨2, by norm_num, hE⟩
    have hωE : ω ∈ E := extract_mem hmem
    rw [Fin.sum_univ_three] at hgain
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      zero_mul, zero_add, indicator_of_mem hωE, Pi.one_apply, mul_one] at hgain
    have h1 : indicator A (1 : Ω → ℝ) ω ≤ 1 :=
      indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ zero_le_one) ω
    linarith

private lemma finite_level_partition_pos {Ω : Type*} [MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) {ℰ : Set (Set Ω)} (hmeas : ∀ E ∈ ℰ, MeasurableSet E)
    (hdisj : ℰ.Pairwise Disjoint) (n : ℕ) :
    {E ∈ ℰ | (1 : ℝ≥0∞) / (n + 1) ≤ (P : Measure Ω) E}.Finite := by
  by_contra hinf
  obtain ⟨s, hs, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (n + 2)
  have hle : (n + 2 : ℝ≥0∞) * (n + 1 : ℝ≥0∞)⁻¹ ≤ 1 := calc
    _ ≤ ∑ E ∈ s, (P : Measure Ω) E := by
        simpa [hcard, one_div] using Finset.sum_le_sum fun E hE ↦
          show (1 : ℝ≥0∞) / (n + 1) ≤ _ from (hs hE).2
    _ = (P : Measure Ω) (⋃ E ∈ s, E) :=
        (measure_biUnion_finset (fun E₁ h₁ E₂ h₂ hne ↦ hdisj (hs h₁).1 (hs h₂).1 hne)
          (fun E hE ↦ hmeas E (hs hE).1)).symm
    _ ≤ 1 := by simpa using measure_mono (μ := (P : Measure Ω)) (subset_univ _)
  have hlt : (1 : ℝ≥0∞) < (n + 2 : ℝ≥0∞) * (n + 1 : ℝ≥0∞)⁻¹ := by
    rw [← div_eq_mul_inv, ENNReal.lt_div_iff_mul_lt (Or.inr (by simp)) (Or.inr one_ne_zero),
      one_mul]; norm_cast; omega
  exact absurd (hlt.trans_le hle) (lt_irrefl _)

private lemma countable_pos_partition_of_probabilityMeasure {Ω : Type*} [MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) {ℰ : Set (Set Ω)} (hmeas : ∀ E ∈ ℰ, MeasurableSet E)
    (hdisj : ℰ.Pairwise Disjoint) :
    {E ∈ ℰ | 0 < (P : Measure Ω).real E}.Countable := by
  refine (countable_iUnion fun n ↦ (finite_level_partition_pos P hmeas hdisj n).countable).mono
    fun E ⟨hE, hp⟩ ↦ ?_
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hp
  refine mem_iUnion.mpr ⟨n, hE, ?_⟩
  rw [measureReal_def] at hn
  rw [← ENNReal.ofReal_toReal (measure_ne_top (P : Measure Ω) E),
    show (1 : ℝ≥0∞) / (n + 1) = ENNReal.ofReal (1 / (n + 1 : ℝ)) by
      rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one]; congr 1; norm_cast]
  exact ENNReal.ofReal_le_ofReal hn.le

private lemma completelyAdditive_partition_tsum {Ω : Type*} [MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) (hca : IsCompletelyAdditive P)
    {ℰ : Set (Set Ω)} (hmeas : ∀ E ∈ ℰ, MeasurableSet E)
    (hdisj : ℰ.Pairwise Disjoint) (huniv : ⋃₀ ℰ = univ)
    {B : Set Ω} (hB : MeasurableSet B) :
    let ℰ_pos : Set (Set Ω) := {E ∈ ℰ | 0 < (P : Measure Ω).real E}
    Summable (fun E : ℰ_pos ↦ (P : Measure Ω).real (B ∩ E.1)) ∧
      ∑' E : ℰ_pos, (P : Measure Ω).real (B ∩ E.1) = (P : Measure Ω).real B := by
  intro ℰ_pos
  have hcnt : ℰ_pos.Countable := countable_pos_partition_of_probabilityMeasure P hmeas hdisj
  have hpos_meas : MeasurableSet (⋃₀ ℰ_pos) :=
    MeasurableSet.sUnion hcnt fun E hE ↦ hmeas E hE.1
  let ℰ_null : Set (Set Ω) := {E ∈ ℰ | (P : Measure Ω).real E = 0}
  have hcompl : ⋃₀ ℰ_null = (⋃₀ ℰ_pos)ᶜ := by
    ext x
    constructor
    · rintro ⟨E, ⟨hE, hE0⟩, hxE⟩ ⟨E', ⟨hE', hE'pos⟩, hxE'⟩
      have heq : E = E' := hdisj.eq hE hE' (Set.not_disjoint_iff.mpr ⟨x, hxE, hxE'⟩)
      subst heq
      linarith
    · intro hx
      obtain ⟨E, hE, hxE⟩ := huniv ▸ mem_univ x
      have hE0 : (P : Measure Ω).real E = 0 :=
        le_antisymm (le_of_not_gt fun hpos ↦ hx ⟨E, ⟨hE, hpos⟩, hxE⟩) measureReal_nonneg
      exact ⟨E, ⟨hE, hE0⟩, hxE⟩
  have hnull : (P : Measure Ω) (⋃₀ ℰ_pos)ᶜ = 0 := by
    rw [← hcompl]
    refine hca ℰ_null (fun E ⟨hE, hE0⟩ ↦ ⟨hmeas E hE, ?_⟩)
      (by rw [hcompl]; exact hpos_meas.compl)
    rwa [measureReal_def, ENNReal.toReal_eq_zero_iff,
      or_iff_left (measure_ne_top _ _)] at hE0
  have hB_eq : (P : Measure Ω).real B = (P : Measure Ω).real (B ∩ ⋃₀ ℰ_pos) := by
    have hdiff : (P : Measure Ω) (B ∩ ⋃₀ ℰ_pos) + (P : Measure Ω) (B \ ⋃₀ ℰ_pos) =
        (P : Measure Ω) B := measure_inter_add_sdiff B hpos_meas
    have hB0 : (P : Measure Ω) (B \ ⋃₀ ℰ_pos) = 0 :=
      measure_mono_null (sdiff_subset_compl (s := B) (t := ⋃₀ ℰ_pos)) hnull
    rw [hB0, add_zero] at hdiff
    rw [measureReal_def, measureReal_def, hdiff]
  have hpart := summable_tsum_partition P hcnt (fun E hE ↦ hmeas E hE.1)
    (hdisj.mono fun _ hE ↦ hE.1) hB
  exact ⟨hpart.1, hpart.2.trans hB_eq.symm⟩

private lemma nonempty_of_probabilityMeasure {Ω : Type*} [MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) : Nonempty Ω := by
  by_contra h
  rw [not_nonempty_iff] at h
  have hu : (univ : Set Ω) = ∅ := Set.univ_eq_empty_iff.mpr h
  have h1 : (P : Measure Ω) univ = 1 := measure_univ
  rw [hu, measure_empty] at h1
  exact zero_ne_one h1

/-- **Conglomerability of completely additive probability measures in arbitrary partitions**:
any completely additive `ProbabilityMeasure Ω` (`IsCompletelyAdditive P`) is conglomerable in
every measurable partition `ℰ` (countable or uncountable) under any Dubins–de Finetti coherent
conditional assignment `q : ℰ → ℝ`. -/
theorem isConglomerableIn_of_isCompletelyAdditive {Ω : Type*} [MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) (hca : IsCompletelyAdditive P)
    {ℰ : Set (Set Ω)} (hmeas : ∀ E ∈ ℰ, MeasurableSet E)
    (hdisj : ℰ.Pairwise Disjoint) (huniv : ⋃₀ ℰ = univ)
    {A : Set Ω} (hA : MeasurableSet A) (q : ℰ → ℝ)
    (hcoh : ∀ E : ℰ, IsDeFinettiCondCoherent ![univ, univ, E.1] ![E.1, A ∩ E.1, A]
      ![(P : Measure Ω).real E.1, (P : Measure Ω).real (A ∩ E.1), q E])
    (k₁ k₂ : ℝ) (hbd : ∀ E : ℰ, k₁ ≤ q E ∧ q E ≤ k₂) :
    k₁ ≤ (P : Measure Ω).real A ∧ (P : Measure Ω).real A ≤ k₂ := by
  have : Nonempty Ω := nonempty_of_probabilityMeasure P
  let ℰ_pos : Set (Set Ω) := {E ∈ ℰ | 0 < (P : Measure Ω).real E}
  have hA' := completelyAdditive_partition_tsum P hca hmeas hdisj huniv hA
  have hU' := completelyAdditive_partition_tsum P hca hmeas hdisj huniv MeasurableSet.univ
  simp only [univ_inter, probReal_univ] at hU'
  have hd : ∀ E : ℰ_pos,
      k₁ * (P : Measure Ω).real E.1 ≤ (P : Measure Ω).real (A ∩ E.1) ∧
      (P : Measure Ω).real (A ∩ E.1) ≤ k₂ * (P : Measure Ω).real E.1 := fun E ↦ by
    have hq_eq : q ⟨E.1, E.2.1⟩ =
        (P : Measure Ω).real (A ∩ E.1) / (P : Measure Ω).real E.1 :=
      condProb_eq_div_of_isDeFinettiCondCoherent (hcoh ⟨E.1, E.2.1⟩)
        rfl rfl rfl rfl rfl rfl E.2.2
    have h := hbd ⟨E.1, E.2.1⟩
    rw [hq_eq] at h
    exact ⟨(le_div_iff₀ E.2.2).mp h.1, (div_le_iff₀ E.2.2).mp h.2⟩
  refine ⟨?_, ?_⟩
  · rw [← mul_one k₁, ← hU'.2, ← tsum_mul_left, ← hA'.2]
    exact Summable.tsum_le_tsum (fun E ↦ (hd E).1) (hU'.1.mul_left k₁) hA'.1
  · rw [← mul_one k₂, ← hU'.2, ← tsum_mul_left, ← hA'.2]
    exact Summable.tsum_le_tsum (fun E ↦ (hd E).2) hA'.1 (hU'.1.mul_left k₂)

/-- **No constriction across partitions for completely additive credal sets**: if `𝓟` is a
nonempty family of completely additive probability measures with closed `probValues 𝓟 A` and
`ℰ` is any measurable partition with nonempty cells (countable or uncountable), then under any
Dubins–de Finetti coherent conditional assignment `q : ProbabilityMeasure Ω → ℰ → ℝ`:
(1) some cell `E₁ : ℰ` satisfies `L' E₁ ≤ credalLowerProb 𝓟 A` and some cell `E₂ : ℰ` satisfies
`credalUpperProb 𝓟 A ≤ U' E₂`, so uniform weak constriction across `ℰ` and cellwise strict
constriction across `ℰ` both fail; and
(2) whenever every cell has positive `𝓟`-probability, cellwise weak constriction across all
`E : ℰ` also fails. -/
theorem not_weakConstricts_of_isCompletelyAdditive {Ω : Type*} [MeasurableSpace Ω]
    {𝓟 : Set (ProbabilityMeasure Ω)} (h𝓟 : 𝓟.Nonempty)
    (hca : ∀ P ∈ 𝓟, IsCompletelyAdditive P)
    {ℰ : Set (Set Ω)} (hne : ∀ E ∈ ℰ, E.Nonempty)
    (hmeas : ∀ E ∈ ℰ, MeasurableSet E)
    (hdisj : ℰ.Pairwise Disjoint) (huniv : ⋃₀ ℰ = univ)
    {A : Set Ω} (hA : MeasurableSet A) (hcl : IsClosed (probValues 𝓟 A))
    (q : ProbabilityMeasure Ω → ℰ → ℝ)
    (hcoh : ∀ P ∈ 𝓟, ∀ E : ℰ,
      IsDeFinettiCondCoherent ![univ, univ, E.1] ![E.1, A ∩ E.1, A]
        ![(P : Measure Ω).real E.1, (P : Measure Ω).real (A ∩ E.1), q P E]) :
    let L' : ℰ → ℝ := fun E ↦ sInf ((fun P : ProbabilityMeasure Ω ↦ q P E) '' 𝓟)
    let U' : ℰ → ℝ := fun E ↦ sSup ((fun P : ProbabilityMeasure Ω ↦ q P E) '' 𝓟)
    (∃ E₁ : ℰ, L' E₁ ≤ credalLowerProb 𝓟 A) ∧
    (∃ E₂ : ℰ, credalUpperProb 𝓟 A ≤ U' E₂) ∧
    ¬ WeakConstricts (credalLowerProb 𝓟) (credalUpperProb 𝓟)
      (fun _ ↦ sInf (Set.range L')) (fun _ ↦ sSup (Set.range U')) A ∧
    (¬ ∀ E : ℰ, StrictConstrictsCredal 𝓟 (fun _ ↦ L' E) (fun _ ↦ U' E) A) ∧
    ((∀ P ∈ 𝓟, ∀ E ∈ ℰ, 0 < (P : Measure Ω).real E) →
      ¬ ∀ E : ℰ, WeakConstrictsCredal 𝓟 (fun _ ↦ L' E) (fun _ ↦ U' E) A) := by
  intro L' U'
  have : Nonempty Ω := nonempty_of_probabilityMeasure h𝓟.some
  have hq01 : ∀ P ∈ 𝓟, ∀ E : ℰ, 0 ≤ q P E ∧ q P E ≤ 1 := fun P hP E ↦
    condProb_mem_Icc_of_isDeFinettiCondCoherent (hne E.1 E.2) (hcoh P hP E)
  have hbddL : ∀ E : ℰ, BddBelow ((fun P : ProbabilityMeasure Ω ↦ q P E) '' 𝓟) := fun E ↦
    ⟨0, by rintro _ ⟨P, hP, rfl⟩; exact (hq01 P hP E).1⟩
  have hbddU : ∀ E : ℰ, BddAbove ((fun P : ProbabilityMeasure Ω ↦ q P E) '' 𝓟) := fun E ↦
    ⟨1, by rintro _ ⟨P, hP, rfl⟩; exact (hq01 P hP E).2⟩
  have hL'_le : ∀ P ∈ 𝓟, ∀ E : ℰ, L' E ≤ q P E := fun P hP E ↦
    csInf_le (hbddL E) ⟨P, hP, rfl⟩
  have hle_U' : ∀ P ∈ 𝓟, ∀ E : ℰ, q P E ≤ U' E := fun P hP E ↦
    le_csSup (hbddU E) ⟨P, hP, rfl⟩
  have hL'_nonneg : ∀ E : ℰ, 0 ≤ L' E := fun E ↦
    le_csInf (h𝓟.image _) (by rintro _ ⟨P, hP, rfl⟩; exact (hq01 P hP E).1)
  have hU'_le_one : ∀ E : ℰ, U' E ≤ 1 := fun E ↦
    csSup_le (h𝓟.image _) (by rintro _ ⟨P, hP, rfl⟩; exact (hq01 P hP E).2)
  obtain ⟨P_low, hP_low, hP_low_eq⟩ := exists_mem_eq_credalLowerProb_of_isClosed h𝓟 hcl
  obtain ⟨P_high, hP_high, hP_high_eq⟩ := exists_mem_eq_credalUpperProb_of_isClosed h𝓟 hcl
  have hE₁ : ∃ E₁ : ℰ, L' E₁ ≤ credalLowerProb 𝓟 A := by
    by_contra hnot
    push Not at hnot
    let ℰ_pos : Set (Set Ω) := {E ∈ ℰ | 0 < (P_low : Measure Ω).real E}
    have hcnt := countable_pos_partition_of_probabilityMeasure P_low hmeas hdisj
    have := hcnt.to_subtype
    have hA' := completelyAdditive_partition_tsum P_low (hca P_low hP_low) hmeas hdisj huniv hA
    have hU' := completelyAdditive_partition_tsum P_low (hca P_low hP_low) hmeas hdisj huniv
      MeasurableSet.univ
    simp only [univ_inter, probReal_univ] at hU'
    have hex_pos : ∃ E₀ : ℰ_pos, 0 < (P_low : Measure Ω).real E₀.1 := by
      by_contra h0
      push Not at h0
      have hzero : ∑' E : ℰ_pos, (P_low : Measure Ω).real E.1 = 0 := by
        simp_rw [fun E ↦ le_antisymm (h0 E) measureReal_nonneg, tsum_zero]
      rw [hU'.2] at hzero
      exact zero_ne_one hzero.symm
    obtain ⟨E₀, hE₀⟩ := hex_pos
    have hle_term : ∀ E : ℰ_pos,
        credalLowerProb 𝓟 A * (P_low : Measure Ω).real E.1 ≤
          (P_low : Measure Ω).real (A ∩ E.1) := fun E ↦ by
      have hq_eq : q P_low ⟨E.1, E.2.1⟩ =
          (P_low : Measure Ω).real (A ∩ E.1) / (P_low : Measure Ω).real E.1 :=
        condProb_eq_div_of_isDeFinettiCondCoherent (hcoh P_low hP_low ⟨E.1, E.2.1⟩)
          rfl rfl rfl rfl rfl rfl E.2.2
      have hlt : credalLowerProb 𝓟 A < q P_low ⟨E.1, E.2.1⟩ :=
        (hnot ⟨E.1, E.2.1⟩).trans_le (hL'_le P_low hP_low ⟨E.1, E.2.1⟩)
      rw [hq_eq] at hlt
      exact ((le_div_iff₀ E.2.2).mp hlt.le)
    have hlt_term :
        credalLowerProb 𝓟 A * (P_low : Measure Ω).real E₀.1 <
          (P_low : Measure Ω).real (A ∩ E₀.1) := by
      have hq_eq : q P_low ⟨E₀.1, E₀.2.1⟩ =
          (P_low : Measure Ω).real (A ∩ E₀.1) / (P_low : Measure Ω).real E₀.1 :=
        condProb_eq_div_of_isDeFinettiCondCoherent (hcoh P_low hP_low ⟨E₀.1, E₀.2.1⟩)
          rfl rfl rfl rfl rfl rfl E₀.2.2
      have hlt : credalLowerProb 𝓟 A < q P_low ⟨E₀.1, E₀.2.1⟩ :=
        (hnot ⟨E₀.1, E₀.2.1⟩).trans_le (hL'_le P_low hP_low ⟨E₀.1, E₀.2.1⟩)
      rw [hq_eq] at hlt
      exact (lt_div_iff₀ E₀.2.2).mp hlt
    have hsum_lt := (hU'.1.mul_left (credalLowerProb 𝓟 A)).tsum_lt_tsum hle_term hlt_term hA'.1
    rw [tsum_mul_left, hU'.2, mul_one, hA'.2, hP_low_eq] at hsum_lt
    exact lt_irrefl _ hsum_lt
  have hE₂ : ∃ E₂ : ℰ, credalUpperProb 𝓟 A ≤ U' E₂ := by
    by_contra hnot
    push Not at hnot
    let ℰ_pos : Set (Set Ω) := {E ∈ ℰ | 0 < (P_high : Measure Ω).real E}
    have hcnt := countable_pos_partition_of_probabilityMeasure P_high hmeas hdisj
    have := hcnt.to_subtype
    have hA' := completelyAdditive_partition_tsum P_high (hca P_high hP_high) hmeas hdisj huniv hA
    have hU' := completelyAdditive_partition_tsum P_high (hca P_high hP_high) hmeas hdisj huniv
      MeasurableSet.univ
    simp only [univ_inter, probReal_univ] at hU'
    have hex_pos : ∃ E₀ : ℰ_pos, 0 < (P_high : Measure Ω).real E₀.1 := by
      by_contra h0
      push Not at h0
      have hzero : ∑' E : ℰ_pos, (P_high : Measure Ω).real E.1 = 0 := by
        simp_rw [fun E ↦ le_antisymm (h0 E) measureReal_nonneg, tsum_zero]
      rw [hU'.2] at hzero
      exact zero_ne_one hzero.symm
    obtain ⟨E₀, hE₀⟩ := hex_pos
    have hle_term : ∀ E : ℰ_pos,
        (P_high : Measure Ω).real (A ∩ E.1) ≤
          credalUpperProb 𝓟 A * (P_high : Measure Ω).real E.1 := fun E ↦ by
      have hq_eq : q P_high ⟨E.1, E.2.1⟩ =
          (P_high : Measure Ω).real (A ∩ E.1) / (P_high : Measure Ω).real E.1 :=
        condProb_eq_div_of_isDeFinettiCondCoherent (hcoh P_high hP_high ⟨E.1, E.2.1⟩)
          rfl rfl rfl rfl rfl rfl E.2.2
      have hlt : q P_high ⟨E.1, E.2.1⟩ < credalUpperProb 𝓟 A :=
        (hle_U' P_high hP_high ⟨E.1, E.2.1⟩).trans_lt (hnot ⟨E.1, E.2.1⟩)
      rw [hq_eq] at hlt
      exact (div_le_iff₀ E.2.2).mp hlt.le
    have hlt_term :
        (P_high : Measure Ω).real (A ∩ E₀.1) <
          credalUpperProb 𝓟 A * (P_high : Measure Ω).real E₀.1 := by
      have hq_eq : q P_high ⟨E₀.1, E₀.2.1⟩ =
          (P_high : Measure Ω).real (A ∩ E₀.1) / (P_high : Measure Ω).real E₀.1 :=
        condProb_eq_div_of_isDeFinettiCondCoherent (hcoh P_high hP_high ⟨E₀.1, E₀.2.1⟩)
          rfl rfl rfl rfl rfl rfl E₀.2.2
      have hlt : q P_high ⟨E₀.1, E₀.2.1⟩ < credalUpperProb 𝓟 A :=
        (hle_U' P_high hP_high ⟨E₀.1, E₀.2.1⟩).trans_lt (hnot ⟨E₀.1, E₀.2.1⟩)
      rw [hq_eq] at hlt
      exact (div_lt_iff₀ E₀.2.2).mp hlt
    have hsum_lt := hA'.1.tsum_lt_tsum hle_term hlt_term (hU'.1.mul_left (credalUpperProb 𝓟 A))
    rw [tsum_mul_left, hU'.2, mul_one, hA'.2, hP_high_eq] at hsum_lt
    exact lt_irrefl _ hsum_lt
  obtain ⟨E₁, hE₁_le⟩ := hE₁
  obtain ⟨E₂, hE₂_ge⟩ := hE₂
  have hL'_bdd : BddBelow (Set.range L') := ⟨0, by rintro _ ⟨E, rfl⟩; exact hL'_nonneg E⟩
  have hU'_bdd : BddAbove (Set.range U') := ⟨1, by rintro _ ⟨E, rfl⟩; exact hU'_le_one E⟩
  refine ⟨⟨E₁, hE₁_le⟩, ⟨E₂, hE₂_ge⟩, ?_, ?_, ?_⟩
  · rw [weakConstricts_iff]
    have hinf_le : sInf (Set.range L') ≤ credalLowerProb 𝓟 A :=
      (csInf_le hL'_bdd ⟨E₁, rfl⟩).trans hE₁_le
    have hle_sup : credalUpperProb 𝓟 A ≤ sSup (Set.range U') :=
      hE₂_ge.trans (le_csSup hU'_bdd ⟨E₂, rfl⟩)
    rintro (⟨h1, _⟩ | ⟨_, h2⟩) <;> linarith
  · intro hstr
    have h1 := (strictConstrictsCredal_iff.mp (hstr E₁)).1
    linarith
  · intro hpos hwk
    have hU₁_lt : U' E₁ < credalUpperProb 𝓟 A := by
      rcases weakConstrictsCredal_iff.mp (hwk E₁) with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact absurd h1 (not_lt_of_ge hE₁_le)
      · exact h2
    let ℰ_pos : Set (Set Ω) := {E ∈ ℰ | 0 < (P_high : Measure Ω).real E}
    have hcnt := countable_pos_partition_of_probabilityMeasure P_high hmeas hdisj
    have := hcnt.to_subtype
    have hA' := completelyAdditive_partition_tsum P_high (hca P_high hP_high) hmeas hdisj huniv hA
    have hU' := completelyAdditive_partition_tsum P_high (hca P_high hP_high) hmeas hdisj huniv
      MeasurableSet.univ
    simp only [univ_inter, probReal_univ] at hU'
    let E₁' : ℰ_pos := ⟨E₁.1, E₁.2, hpos P_high hP_high E₁.1 E₁.2⟩
    have hle_term : ∀ E : ℰ_pos,
        (P_high : Measure Ω).real (A ∩ E.1) ≤
          credalUpperProb 𝓟 A * (P_high : Measure Ω).real E.1 := fun E ↦ by
      have hU_le : U' ⟨E.1, E.2.1⟩ ≤ credalUpperProb 𝓟 A := by
        rcases weakConstrictsCredal_iff.mp (hwk ⟨E.1, E.2.1⟩) with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact h2
        · exact h2.le
      have hq_eq : q P_high ⟨E.1, E.2.1⟩ =
          (P_high : Measure Ω).real (A ∩ E.1) / (P_high : Measure Ω).real E.1 :=
        condProb_eq_div_of_isDeFinettiCondCoherent (hcoh P_high hP_high ⟨E.1, E.2.1⟩)
          rfl rfl rfl rfl rfl rfl E.2.2
      have hle : q P_high ⟨E.1, E.2.1⟩ ≤ credalUpperProb 𝓟 A :=
        (hle_U' P_high hP_high ⟨E.1, E.2.1⟩).trans hU_le
      rw [hq_eq] at hle
      exact (div_le_iff₀ E.2.2).mp hle
    have hlt_term :
        (P_high : Measure Ω).real (A ∩ E₁'.1) <
          credalUpperProb 𝓟 A * (P_high : Measure Ω).real E₁'.1 := by
      have hq_eq : q P_high E₁ =
          (P_high : Measure Ω).real (A ∩ E₁.1) / (P_high : Measure Ω).real E₁.1 :=
        condProb_eq_div_of_isDeFinettiCondCoherent (hcoh P_high hP_high E₁)
          rfl rfl rfl rfl rfl rfl E₁'.2.2
      have hlt : q P_high E₁ < credalUpperProb 𝓟 A :=
        (hle_U' P_high hP_high E₁).trans_lt hU₁_lt
      rw [hq_eq] at hlt
      exact (div_lt_iff₀ E₁'.2.2).mp hlt
    have hsum_lt := hA'.1.tsum_lt_tsum hle_term hlt_term (hU'.1.mul_left (credalUpperProb 𝓟 A))
    rw [tsum_mul_left, hU'.2, mul_one, hA'.2, hP_high_eq] at hsum_lt
    exact lt_irrefl _ hsum_lt

private lemma exists_nonneg_on_compl_null {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {m : ℕ} (A : Fin m → Set Ω) (hA : ∀ k, MeasurableSet (A k))
    (w : Fin m → ℝ) {Ebad : Set Ω} (hEbad : μ Ebad = 0) :
    ∃ ω ∈ Ebadᶜ, 0 ≤ ∑ k : Fin m, w k * (indicator (A k) (1 : Ω → ℝ) ω - μ.real (A k)) := by
  have hEc : ∀ᵐ ω ∂μ, ω ∈ Ebadᶜ := ae_iff.mpr (by simpa using hEbad)
  have hi : ∀ k, Integrable (indicator (A k) (1 : Ω → ℝ)) μ := fun k ↦
    (integrable_indicator_iff (hA k)).mpr (integrableOn_const (hs := measure_ne_top _ _))
  have ht : ∀ k, Integrable (fun ω ↦ w k * (indicator (A k) 1 ω - μ.real (A k))) μ :=
    fun k ↦ ((hi k).sub (integrable_const _)).const_mul _
  have hz : ∫ ω, (∑ k : Fin m, w k * (indicator (A k) 1 ω - μ.real (A k))) ∂μ = 0 := by
    rw [integral_finsetSum Finset.univ fun k _ ↦ ht k]; exact Finset.sum_eq_zero fun k _ ↦ by
      simp [integral_const_mul, integral_sub (hi k) (integrable_const _),
        integral_indicator_one (hA k)]
  by_contra hneg; push Not at hneg
  obtain ⟨ω, h1, h2⟩ := (hEc.and ((integral_eq_zero_iff_of_nonneg_ae (hEc.mono fun ω hω ↦
    neg_nonneg.mpr (hneg ω hω).le) (integrable_finsetSum Finset.univ fun k _ ↦ ht k).neg).mp
      (by rw [integral_neg, hz, neg_zero]))).exists
  exact (hneg ω h1).ne (neg_eq_zero.mp h2)
/-- Joint finite-bet Dubins–de Finetti conditional coherence of `(uncountableFam α,
uncountableCondMeasure)` for measurable unconditional `A` and conditional `(B_j | E_{x_j})`. -/
theorem uncountableFam_isDeFinettiCondCoherent (α : Ioo (0 : ℝ) 1) {m r : ℕ}
    (A : Fin m → Set (Bool × Icc (0 : ℝ) 1)) (hA : ∀ k, MeasurableSet (A k))
    (x : Fin r → Icc (0 : ℝ) 1) (B : Fin r → Set (Bool × Icc (0 : ℝ) 1)) :
    IsDeFinettiCondCoherent
      (Fin.append (fun _ : Fin m ↦ univ) (fun j : Fin r ↦ uncountableFiber (x j)))
      (Fin.append A B) (Fin.append (fun k : Fin m ↦ (uncountableFam α : Measure _).real (A k))
        (fun j : Fin r ↦ (uncountableCondMeasure (x j) : Measure _).real (B j))) := by
  intro c ⟨i, hci, _⟩
  let H := Fin.append (fun _ : Fin m ↦ univ) (fun j : Fin r ↦ uncountableFiber (x j))
  let E := Fin.append A B
  let p := Fin.append (fun k : Fin m ↦ (uncountableFam α : Measure _).real (A k))
    (fun j : Fin r ↦ (uncountableCondMeasure (x j) : Measure _).real (B j))
  let gain : Bool × Icc (0 : ℝ) 1 → ℝ := fun ω ↦
    ∑ l, c l * indicator (H l) 1 ω * (indicator (E l) 1 ω - p l)
  by_cases hU : ∃ k : Fin m, c (Fin.castAdd r k) ≠ 0
  · obtain ⟨k₀, hk₀⟩ := hU
    obtain ⟨ω, hωEc, hω⟩ := exists_nonneg_on_compl_null (uncountableFam α : Measure _) A hA
      (fun k ↦ c (Fin.castAdd r k)) (Ebad := ⋃ j : Fin r, uncountableFiber (x j))
      (measure_iUnion_null fun j ↦ (uncountableFam_fiber_zero α (x j)).2)
    have hC0 : ∑ j : Fin r, c (Fin.natAdd m j) * indicator (uncountableFiber (x j)) 1 ω *
        (indicator (B j) 1 ω - (uncountableCondMeasure (x j) : Measure _).real (B j)) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        simp [show ω ∉ uncountableFiber (x j) from fun hm ↦ hωEc (mem_iUnion.mpr ⟨j, hm⟩)]
    exact ⟨ω, ⟨Fin.castAdd r k₀, hk₀, by simp [Fin.append_left]⟩, by
      change 0 ≤ gain ω; simp only [gain, H, E, p, Fin.sum_univ_add, Fin.append_left,
        Fin.append_right, indicator_univ, Pi.one_apply, mul_one]; linarith⟩
  · push Not at hU; obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin r, c (Fin.natAdd m j₀) ≠ 0 := by
      cases i using Fin.addCases with
      | left k => exact absurd (hU k) hci | right j => exact ⟨j, hci⟩
    have hsum0 : gain (true, x j₀) + gain (false, x j₀) = 0 := by
      simp only [gain, H, E, p, Fin.sum_univ_add, Fin.append_left, Fin.append_right, hU, zero_mul,
        Finset.sum_const_zero, zero_add, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hj : x j = x j₀
      · have hq := uncountableCondMeasure_real_apply (x j) (B j); rw [hj] at hq ⊢
        simp only [hq, indicator_of_mem (show (true, x j₀) ∈ uncountableFiber (x j₀) by simp),
          indicator_of_mem (show (false, x j₀) ∈ uncountableFiber (x j₀) by simp),
          Pi.one_apply, mul_one]; ring
      · simp [Ne.symm hj]
    exact if ht : 0 ≤ gain (true, x j₀) then
      ⟨(true, x j₀), ⟨Fin.natAdd m j₀, hj₀, by simp [Fin.append_right]⟩, ht⟩ else
      ⟨(false, x j₀), ⟨Fin.natAdd m j₀, hj₀, by simp [Fin.append_right]⟩, by linarith⟩
/-- For `α ≠ 1/2`, `(uncountableFam α, uncountableCondMeasure)` is non-conglomerable across
`{E_x | x ∈ [0, 1]}`. -/
theorem uncountableFam_nonconglomerable (α : Ioo (0 : ℝ) 1) (hα : α.1 ≠ 1 / 2) :
    (∀ x : Icc (0 : ℝ) 1, (uncountableCondMeasure x :
      Measure (Bool × Icc (0 : ℝ) 1)).real uncountableEventTrue = 1 / 2) ∧
      ¬ (1 / 2 ≤ (uncountableFam α : Measure _).real uncountableEventTrue ∧
        (uncountableFam α : Measure _).real uncountableEventTrue ≤ 1 / 2) :=
  ⟨uncountableCondMeasure_eventTrue, fun ⟨h1, h2⟩ ↦ by
    rw [uncountableFam_eventTrue] at h1 h2; exact hα (le_antisymm h2 h1)⟩
/-- Strict uniform constriction across all `x ∈ Icc (0 : ℝ) 1`. -/
theorem uncountableFam_strictConstricts :
    let 𝓟 : Set (ProbabilityMeasure (Bool × Icc (0 : ℝ) 1)) := range uncountableFam
    credalLowerProb 𝓟 uncountableEventTrue = 0 ∧ credalUpperProb 𝓟 uncountableEventTrue = 1 ∧
      ∀ x : Icc (0 : ℝ) 1, StrictConstricts (credalLowerProb 𝓟) (credalUpperProb 𝓟)
          (fun B ↦ (uncountableCondMeasure x : Measure _).real B)
          (fun B ↦ (uncountableCondMeasure x : Measure _).real B) uncountableEventTrue ∧
        StrictConstrictsPrecise 𝓟 (uncountableCondMeasure x) uncountableEventTrue := by
  intro 𝓟
  have hpv : probValues 𝓟 uncountableEventTrue = Ioo (0 : ℝ) 1 := by
    ext r; simp only [mem_probValues_iff, 𝓟, mem_range]
    exact ⟨by rintro ⟨_, ⟨α, rfl⟩, rfl⟩; rw [uncountableFam_eventTrue]; exact α.2,
      fun hr ↦ ⟨uncountableFam ⟨r, hr⟩, ⟨⟨r, hr⟩, rfl⟩, uncountableFam_eventTrue ⟨r, hr⟩⟩⟩
  have hlow : credalLowerProb 𝓟 uncountableEventTrue = 0 := by
    rw [credalLowerProb_eq_sInf_probValues, hpv, csInf_Ioo zero_lt_one]
  have hupp : credalUpperProb 𝓟 uncountableEventTrue = 1 := by
    rw [credalUpperProb_eq_sSup_probValues, hpv, csSup_Ioo zero_lt_one]
  exact ⟨hlow, hupp, fun x ↦
    ⟨by rw [strictConstricts_iff, hlow, hupp, uncountableCondMeasure_eventTrue]; norm_num,
     by rw [strictConstrictsPrecise_iff, hlow, hupp, uncountableCondMeasure_eventTrue]; norm_num⟩⟩

private lemma isCompletelyAdditive_of_finite {Ω : Type*} [MeasurableSpace Ω] [Finite Ω]
    (P : ProbabilityMeasure Ω) : IsCompletelyAdditive P := fun U hU _ ↦
  (measure_sUnion_null_iff (Set.toFinite U).countable).mpr fun u hu ↦ (hU u hu).2

private lemma isDeFinettiCondCoherent_condProb {Ω : Type*} [MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) {E A : Set Ω} (hE : MeasurableSet E) (hA : MeasurableSet A)
    (hEpos : 0 < (P : Measure Ω).real E) :
    IsDeFinettiCondCoherent ![univ, univ, E] ![E, A ∩ E, A]
      ![(P : Measure Ω).real E, (P : Measure Ω).real (A ∩ E),
        ((P : Measure Ω)[|E]).real A] := by
  intro c ⟨i, hci, _⟩
  let q : ℝ := ((P : Measure Ω)[|E]).real A
  have hq : q = (P : Measure Ω).real (A ∩ E) / (P : Measure Ω).real E :=
    cond_measureReal_eq_div P hE A
  let term : Fin 3 → Ω → ℝ := fun j ω ↦
    c j * indicator (![univ, univ, E] j) 1 ω *
      (indicator (![E, A ∩ E, A] j) 1 ω -
        ![(P : Measure Ω).real E, (P : Measure Ω).real (A ∩ E), q] j)
  let g : Ω → ℝ := fun ω ↦ ∑ j : Fin 3, term j ω
  have hiE : Integrable (indicator E (1 : Ω → ℝ)) (P : Measure Ω) :=
    (integrable_indicator_iff hE).mpr (integrableOn_const (hs := measure_ne_top _ _))
  have hiAE : Integrable (indicator (A ∩ E) (1 : Ω → ℝ)) (P : Measure Ω) :=
    (integrable_indicator_iff (hA.inter hE)).mpr (integrableOn_const (hs := measure_ne_top _ _))
  have hterm_eq : ∀ j : Fin 3, ∃ f : Ω → ℝ, (∀ ω, term j ω = f ω) ∧ Integrable f (P : Measure Ω) ∧
      ∫ ω, f ω ∂(P : Measure Ω) = 0 := by
    intro j; fin_cases j
    · refine ⟨fun ω ↦ c 0 * (indicator E 1 ω - (P : Measure Ω).real E), fun ω ↦ by
        simp [term], (hiE.sub (integrable_const _)).const_mul _, by
        simp [integral_const_mul, integral_sub hiE (integrable_const _),
          integral_indicator_one hE]⟩
    · refine ⟨fun ω ↦ c 1 * (indicator (A ∩ E) 1 ω - (P : Measure Ω).real (A ∩ E)),
        fun ω ↦ by simp [term], (hiAE.sub (integrable_const _)).const_mul _, by
        simp [integral_const_mul, integral_sub hiAE (integrable_const _),
          integral_indicator_one (hA.inter hE)]⟩
    · refine ⟨fun ω ↦ c 2 * (indicator (A ∩ E) 1 ω - q * indicator E 1 ω), fun ω ↦ by
        simp only [term]
        have hind : indicator E (1 : Ω → ℝ) ω * indicator A 1 ω = indicator (A ∩ E) 1 ω := by
          by_cases h1 : ω ∈ A <;> by_cases h2 : ω ∈ E <;> simp [h1, h2]
        calc c 2 * indicator E 1 ω * (indicator A 1 ω - q)
            = c 2 * (indicator E 1 ω * indicator A 1 ω - q * indicator E 1 ω) := by ring
          _ = c 2 * (indicator (A ∩ E) 1 ω - q * indicator E 1 ω) := by rw [hind],
        (hiAE.sub (hiE.const_mul _)).const_mul _, by
        rw [integral_const_mul, integral_sub hiAE (hiE.const_mul _),
          integral_indicator_one (hA.inter hE), integral_const_mul, integral_indicator_one hE, hq,
          div_mul_cancel₀ _ hEpos.ne', sub_self, mul_zero]⟩
  have hterm_int : ∀ j : Fin 3, Integrable (term j) (P : Measure Ω) := fun j ↦ by
    obtain ⟨f, hfeq, hfint, _⟩ := hterm_eq j
    simpa [show term j = f from funext hfeq] using hfint
  have hg_int : Integrable g (P : Measure Ω) :=
    integrable_finsetSum Finset.univ fun j _ ↦ hterm_int j
  have hg_zero : ∫ ω, g ω ∂(P : Measure Ω) = 0 := by
    change ∫ ω, ∑ j ∈ (Finset.univ : Finset (Fin 3)), term j ω ∂(P : Measure Ω) = 0
    rw [integral_finsetSum Finset.univ fun j _ ↦ hterm_int j]
    exact Finset.sum_eq_zero fun j _ ↦ by
      obtain ⟨f, hfeq, _, hf0⟩ := hterm_eq j
      simpa [show term j = f from funext hfeq] using hf0
  by_contra hnot; push Not at hnot
  have hnonneg : ∀ ω, 0 ≤ -g ω := fun ω ↦ by
    by_cases h01 : c 0 ≠ 0 ∨ c 1 ≠ 0
    · have hmem : ω ∈ {ω : Ω | ∃ j : Fin 3, c j ≠ 0 ∧ ω ∈ ![univ, univ, E] j} := by
        rcases h01 with h0 | h1
        · exact ⟨0, h0, trivial⟩
        · exact ⟨1, h1, trivial⟩
      exact neg_nonneg.mpr (hnot ω hmem).le
    · push Not at h01
      by_cases hωE : ω ∈ E
      · have hci2 : c 2 ≠ 0 := by fin_cases i <;> simp_all
        exact neg_nonneg.mpr (hnot ω ⟨2, hci2, hωE⟩).le
      · have hg_zero_ω : g ω = 0 := by
          simp [g, term, Fin.sum_univ_three, h01.1, h01.2, hωE]
        rw [hg_zero_ω, neg_zero]
  have hae : ∀ᵐ ω ∂(P : Measure Ω), -g ω = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (.of_forall hnonneg) hg_int.neg).mp (by
      rw [integral_neg, hg_zero, neg_zero])
  have hF : ∃ F : Set Ω, 0 < (P : Measure Ω).real F ∧ F ⊆ {ω | -g ω ≠ 0} := by
    by_cases h01 : c 0 ≠ 0 ∨ c 1 ≠ 0
    · refine ⟨univ, by simp, fun ω _ ↦ neg_ne_zero.mpr (hnot ω ?_).ne⟩
      rcases h01 with h0 | h1
      · exact ⟨0, h0, trivial⟩
      · exact ⟨1, h1, trivial⟩
    · push Not at h01
      have hci2 : c 2 ≠ 0 := by fin_cases i <;> simp_all
      exact ⟨E, hEpos, fun ω hωE ↦ neg_ne_zero.mpr (hnot ω ⟨2, hci2, hωE⟩).ne⟩
  obtain ⟨F, hFpos, hFsub⟩ := hF
  have hF0 : (P : Measure Ω) F = 0 := measure_mono_null hFsub (ae_iff.mp hae)
  rw [measureReal_def, hF0, ENNReal.toReal_zero] at hFpos
  exact lt_irrefl 0 hFpos

private noncomputable def diracBoolProd (x : Bool × Bool) : ProbabilityMeasure (Bool × Bool) :=
  ⟨Measure.dirac x, inferInstance⟩
private noncomputable def boolProdWt0 : Bool × Bool → ℝ
  | (true, _) => 1 / 8 | (false, _) => 3 / 8
private noncomputable def boolProdWt1 : Bool × Bool → ℝ
  | (true, _) => 3 / 8 | (false, _) => 1 / 8
private lemma boolProdWt0_sum : ∑ x : Bool × Bool, boolProdWt0 x = 1 := by
  rw [Fintype.sum_prod_type]; simp only [Fintype.sum_bool, boolProdWt0]; norm_num
private lemma boolProdWt1_sum : ∑ x : Bool × Bool, boolProdWt1 x = 1 := by
  rw [Fintype.sum_prod_type]; simp only [Fintype.sum_bool, boolProdWt1]; norm_num
private noncomputable def boolProdMeasure (w : Bool × Bool → ℝ) (hw₀ : ∀ x, 0 ≤ w x)
    (hw₁ : ∑ x : Bool × Bool, w x = 1) : ProbabilityMeasure (Bool × Bool) :=
  convexCombProbMeasure Finset.univ w (fun x _ ↦ hw₀ x) hw₁ diracBoolProd
private lemma boolProdMeasure_real (w : Bool × Bool → ℝ) (hw₀ : ∀ x, 0 ≤ w x)
    (hw₁ : ∑ x : Bool × Bool, w x = 1) (S : Set (Bool × Bool)) :
    (boolProdMeasure w hw₀ hw₁ : Measure (Bool × Bool)).real S =
      S.indicator w (true, true) + S.indicator w (true, false) +
        S.indicator w (false, true) + S.indicator w (false, false) := by
  rw [boolProdMeasure, convexCombProbMeasure_real_apply, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, diracBoolProd, ProbabilityMeasure.coe_mk, Measure.dirac_real_apply]
  have h0 : ∀ x : Bool × Bool, w x * S.indicator (1 : Bool × Bool → ℝ) x = S.indicator w x :=
    fun x ↦ by by_cases hx : x ∈ S <;> simp [hx]
  simp only [h0]; ring
private lemma boolProdWt0_nonneg (x : Bool × Bool) : 0 ≤ boolProdWt0 x := by
  rcases x with ⟨_ | _, _⟩ <;> norm_num [boolProdWt0]
private lemma boolProdWt1_nonneg (x : Bool × Bool) : 0 ≤ boolProdWt1 x := by
  rcases x with ⟨_ | _, _⟩ <;> norm_num [boolProdWt1]
private noncomputable def caP₀ : ProbabilityMeasure (Bool × Bool) :=
  boolProdMeasure boolProdWt0 boolProdWt0_nonneg boolProdWt0_sum
private noncomputable def caP₁ : ProbabilityMeasure (Bool × Bool) :=
  boolProdMeasure boolProdWt1 boolProdWt1_nonneg boolProdWt1_sum
private def caE₀ : Set (Bool × Bool) := {ω | ω.2 = false}
private def caE₁ : Set (Bool × Bool) := {ω | ω.2 = true}
private def caℰ : Set (Set (Bool × Bool)) := {caE₀, caE₁}
private def caA : Set (Bool × Bool) := {ω | ω.1 = true}
private noncomputable def ca𝓟 : Set (ProbabilityMeasure (Bool × Bool)) := {caP₀, caP₁}
private noncomputable def caQ (P : ProbabilityMeasure (Bool × Bool)) (E : caℰ) : ℝ :=
  ((P : Measure _)[|E.1]).real caA
private lemma caP_evals :
    (caP₀ : Measure _).real caA = 1 / 4 ∧ (caP₁ : Measure _).real caA = 3 / 4 ∧
      (∀ E ∈ caℰ, 0 < (caP₀ : Measure _).real E) ∧
      (∀ E ∈ caℰ, 0 < (caP₁ : Measure _).real E) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [caP₀, boolProdMeasure_real]; simp [caA, boolProdWt0]; norm_num
  · rw [caP₁, boolProdMeasure_real]; simp [caA, boolProdWt1]; norm_num
  · rintro E (rfl | rfl)
    · rw [caP₀, boolProdMeasure_real]; simp [caE₀, boolProdWt0]; norm_num
    · rw [caP₀, boolProdMeasure_real]; simp [caE₁, boolProdWt0]; norm_num
  · rintro E (rfl | rfl)
    · rw [caP₁, boolProdMeasure_real]; simp [caE₀, boolProdWt1]; norm_num
    · rw [caP₁, boolProdMeasure_real]; simp [caE₁, boolProdWt1]; norm_num

private lemma caE_meas : ∀ E ∈ caℰ, MeasurableSet E := fun _ _ ↦ .of_discrete
private lemma caE_disj : caℰ.Pairwise Disjoint := by
  intro X hX Y hY hXY
  rcases hX with rfl | rfl <;> rcases hY with rfl | rfl
  · exact absurd rfl hXY
  · rw [disjoint_left]; rintro ⟨_, b⟩ h1 h2
    change b = false at h1; change b = true at h2
    exact absurd (h1.symm.trans h2) (by decide)
  · rw [disjoint_left]; rintro ⟨_, b⟩ h1 h2
    change b = true at h1; change b = false at h2
    exact absurd (h1.symm.trans h2) (by decide)
  · exact absurd rfl hXY
private lemma caE_univ : ⋃₀ caℰ = univ := by
  ext ⟨a, b⟩
  refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
  cases b
  · exact ⟨caE₀, Or.inl rfl, rfl⟩
  · exact ⟨caE₁, Or.inr rfl, rfl⟩
private lemma caP_pos : ∀ P ∈ ca𝓟, ∀ E ∈ caℰ, 0 < (P : Measure _).real E := by
  obtain ⟨_, _, hpos₀, hpos₁⟩ := caP_evals
  rintro P (rfl | rfl) E hE
  · exact hpos₀ E hE
  · exact hpos₁ E hE
private lemma caP_condCoherent : ∀ P ∈ ca𝓟, ∀ E : caℰ,
    IsDeFinettiCondCoherent ![univ, univ, E.1] ![E.1, caA ∩ E.1, caA]
      ![(P : Measure (Bool × Bool)).real E.1, (P : Measure (Bool × Bool)).real (caA ∩ E.1),
        caQ P E] := fun P hP E ↦
  isDeFinettiCondCoherent_condProb P (caE_meas E.1 E.2) .of_discrete (caP_pos P hP E.1 E.2)
private lemma caP_conglomerable : IsConglomerableInProb caP₀ caℰ := by
  intro B hB k₁ k₂ hposB hbdB
  exact isConglomerableIn_of_isCompletelyAdditive (Ω := Bool × Bool)
    caP₀ (isCompletelyAdditive_of_finite caP₀) caE_meas caE_disj caE_univ hB
    (fun E ↦ ((caP₀ : Measure (Bool × Bool))[|E.1]).real B)
    (fun E ↦ isDeFinettiCondCoherent_condProb (Ω := Bool × Bool)
      caP₀ (caE_meas E.1 E.2) hB (hposB E.1 E.2))
    k₁ k₂ fun E ↦ hbdB E.1 E.2

/-- Non-vacuity witness on `Bool × Bool` for `isConglomerableIn_of_isCompletelyAdditive` and
`not_weakConstricts_of_isCompletelyAdditive`. -/
theorem completelyAdditive_nonvacuity_witness :
    ∃ (𝓟 : Set (ProbabilityMeasure (Bool × Bool))) (P₀ : ProbabilityMeasure (Bool × Bool))
      (ℰ : Set (Set (Bool × Bool))) (A : Set (Bool × Bool))
      (q : ProbabilityMeasure (Bool × Bool) → ℰ → ℝ),
      P₀ ∈ 𝓟 ∧ 𝓟.Nonempty ∧ (∀ P ∈ 𝓟, IsCompletelyAdditive P) ∧ (∀ E ∈ ℰ, E.Nonempty) ∧
      (∀ E ∈ ℰ, MeasurableSet E) ∧ ℰ.Pairwise Disjoint ∧ ⋃₀ ℰ = univ ∧ MeasurableSet A ∧
      IsClosed (probValues 𝓟 A) ∧ (probValues 𝓟 A).Nontrivial ∧
      (∀ P ∈ 𝓟, ∀ E : ℰ, IsDeFinettiCondCoherent ![univ, univ, E.1] ![E.1, A ∩ E.1, A]
        ![(P : Measure (Bool × Bool)).real E.1, (P : Measure (Bool × Bool)).real (A ∩ E.1),
          q P E]) ∧
      (∀ P ∈ 𝓟, ∀ E ∈ ℰ, 0 < (P : Measure (Bool × Bool)).real E) ∧
      IsConglomerableInProb P₀ ℰ ∧
      (let L' : ℰ → ℝ := fun E ↦ sInf ((fun P : ProbabilityMeasure (Bool × Bool) ↦ q P E) '' 𝓟)
       let U' : ℰ → ℝ := fun E ↦ sSup ((fun P : ProbabilityMeasure (Bool × Bool) ↦ q P E) '' 𝓟)
       (∃ E₁ : ℰ, L' E₁ ≤ credalLowerProb 𝓟 A) ∧
       (∃ E₂ : ℰ, credalUpperProb 𝓟 A ≤ U' E₂) ∧
       ¬ WeakConstricts (credalLowerProb 𝓟) (credalUpperProb 𝓟)
         (fun _ ↦ sInf (Set.range L')) (fun _ ↦ sSup (Set.range U')) A ∧
       (¬ ∀ E : ℰ, StrictConstrictsCredal 𝓟 (fun _ ↦ L' E) (fun _ ↦ U' E) A) ∧
       (¬ ∀ E : ℰ, WeakConstrictsCredal 𝓟 (fun _ ↦ L' E) (fun _ ↦ U' E) A)) := by
  have hP₀_mem : caP₀ ∈ ca𝓟 := mem_insert caP₀ {caP₁}
  have hPn : ca𝓟.Nonempty := ⟨caP₀, hP₀_mem⟩
  have hca : ∀ P ∈ ca𝓟, IsCompletelyAdditive P := fun P _ ↦ isCompletelyAdditive_of_finite P
  have hne : ∀ E ∈ caℰ, E.Nonempty := by
    rintro E (rfl | rfl)
    · exact ⟨(true, false), rfl⟩
    · exact ⟨(true, true), rfl⟩
  have hA : MeasurableSet caA := .of_discrete
  obtain ⟨hP₀_A, hP₁_A, _, _⟩ := caP_evals
  have hpv : probValues ca𝓟 caA = {1 / 4, 3 / 4} := by
    rw [probValues_def, ca𝓟, image_pair, hP₀_A, hP₁_A]
  have hcl : IsClosed (probValues ca𝓟 caA) := by
    rw [hpv]; exact isClosed_singleton.union isClosed_singleton
  have hnt : (probValues ca𝓟 caA).Nontrivial :=
    ⟨1 / 4, hpv ▸ mem_insert (1 / 4) _, 3 / 4, hpv ▸ mem_insert_of_mem _ rfl, by norm_num⟩
  obtain ⟨⟨E₁, hE₁⟩, ⟨E₂, hE₂⟩, hnw_unif, hnw_str, hnw_wk⟩ :=
    not_weakConstricts_of_isCompletelyAdditive
      hPn hca hne caE_meas caE_disj caE_univ hA hcl caQ caP_condCoherent
  exact ⟨ca𝓟, caP₀, caℰ, caA, caQ, hP₀_mem, hPn, hca, hne, caE_meas, caE_disj, caE_univ, hA, hcl,
    hnt, caP_condCoherent, caP_pos, caP_conglomerable, ⟨E₁, hE₁⟩, ⟨E₂, hE₂⟩, hnw_unif, hnw_str,
    hnw_wk caP_pos⟩
end CompleteAdditivity

/-! ### 3. Strongly finitely additive ultrafilter content and geometric content on `ℕ` -/
section NatContents

/-- Strongly finitely additive content: admits a countable partition of `Ω` into null sets. -/
def IsStronglyFinitelyAdditive {Ω : Type*} (P : AddContent ℝ≥0∞ (univ : Set (Set Ω))) : Prop :=
  ∃ ℰ : ℕ → Set Ω, Pairwise (Disjoint on ℰ) ∧ (⋃ n, ℰ n) = univ ∧ ∀ n, P (ℰ n) = 0
theorem isStronglyFinitelyAdditive_def {Ω : Type*} (P : AddContent ℝ≥0∞ (univ : Set (Set Ω))) :
    IsStronglyFinitelyAdditive P = (∃ ℰ : ℕ → Set Ω, Pairwise (Disjoint on ℰ) ∧
      (⋃ n, ℰ n) = univ ∧ ∀ n, P (ℰ n) = 0) := by rfl
@[simp, grind =] theorem isStronglyFinitelyAdditive_iff {Ω : Type*}
    {P : AddContent ℝ≥0∞ (univ : Set (Set Ω))} : IsStronglyFinitelyAdditive P ↔ ∃ ℰ : ℕ → Set Ω,
      Pairwise (Disjoint on ℰ) ∧ (⋃ n, ℰ n) = univ ∧ ∀ n, P (ℰ n) = 0 := by exact Iff.rfl
/-- Any strongly finitely additive content with nonzero total mass is not countably additive. -/
theorem IsStronglyFinitelyAdditive.not_isCountablyAdditive {Ω : Type*}
    {P : AddContent ℝ≥0∞ (univ : Set (Set Ω))} (hsfa : IsStronglyFinitelyAdditive P)
    (hpos : P univ ≠ 0) : ¬ P.IsCountablyAdditive := by
  intro hca; rcases isStronglyFinitelyAdditive_iff.mp hsfa with ⟨ℰ, hdisj, hun, h0⟩
  have heq := hca ℰ (fun _ ↦ mem_univ _) hdisj (mem_univ _)
  rw [hun] at heq; simp only [h0, tsum_zero] at heq; exact hpos heq

/-- Ultrafilter finitely additive content on `univ : Set (Set ℕ)` via `Filter.hyperfilter ℕ`. -/
noncomputable def hyperfilterContent : AddContent ℝ≥0∞ (univ : Set (Set ℕ)) :=
  IsSetRing.addContent_of_union
    (indicator {S : Set ℕ | S ∈ (Filter.hyperfilter ℕ : Ultrafilter ℕ)} (1 : Set ℕ → ℝ≥0∞))
    isSetRing_univ (by simp [Ultrafilter.empty_notMem]) (fun {s t} _ _ hdis ↦ by
      by_cases hs : s ∈ (Filter.hyperfilter ℕ : Ultrafilter ℕ) <;>
        by_cases ht : t ∈ (Filter.hyperfilter ℕ : Ultrafilter ℕ)
      · exact absurd (hdis.inter_eq ▸ Filter.inter_mem hs ht)
          (Filter.hyperfilter ℕ).empty_notMem
      · simp [hs, ht, Ultrafilter.union_mem_iff.mpr (Or.inl hs)]
      · simp [hs, ht, Ultrafilter.union_mem_iff.mpr (Or.inr ht)]
      · simp [hs, ht, Ultrafilter.union_mem_iff])
theorem hyperfilterContent_def (S : Set ℕ) : hyperfilterContent S = indicator
    {T : Set ℕ | T ∈ (Filter.hyperfilter ℕ : Ultrafilter ℕ)} (1 : Set ℕ → ℝ≥0∞) S := by rfl
@[simp, grind =] theorem hyperfilterContent_apply (S : Set ℕ) : hyperfilterContent S =
    indicator {T : Set ℕ | T ∈ (Filter.hyperfilter ℕ : Ultrafilter ℕ)}
      (1 : Set ℕ → ℝ≥0∞) S := by rfl
theorem hyperfilterContent_univ : hyperfilterContent univ = 1 :=
  (hyperfilterContent_apply univ).trans
    ((indicator_of_mem (Ultrafilter.mem_coe.mp Filter.univ_mem) _).trans rfl)
theorem hyperfilterContent_singleton (n : ℕ) : hyperfilterContent {n} = 0 := by
  simp [Filter.notMem_hyperfilter_of_finite (finite_singleton n)]
theorem hyperfilterContent_ne_top (S : Set ℕ) : hyperfilterContent S ≠ ∞ := by
  rw [hyperfilterContent_apply]
  by_cases h : S ∈ (Filter.hyperfilter ℕ : Ultrafilter ℕ) <;> simp [h]
theorem hyperfilterContent_isStronglyFinitelyAdditive :
    IsStronglyFinitelyAdditive hyperfilterContent :=
  ⟨fun n ↦ {n}, fun _ _ h ↦ disjoint_singleton.mpr h, by ext n; simp,
    hyperfilterContent_singleton⟩
theorem hyperfilterContent_not_isCountablyAdditive : ¬ hyperfilterContent.IsCountablyAdditive :=
  hyperfilterContent_isStronglyFinitelyAdditive.not_isCountablyAdditive
    (by rw [hyperfilterContent_univ]; simp)

private noncomputable def geomNatMeasure : Measure ℕ :=
  Measure.sum fun n : ℕ ↦ ((1 / 2 : ℝ≥0∞) ^ (n + 1)) • Measure.dirac n
/-- Countably additive geometric probability content on `univ : Set (Set ℕ)` with
`geomNatContent {n} = (1 / 2) ^ (n + 1)`. -/
noncomputable def geomNatContent : AddContent ℝ≥0∞ (univ : Set (Set ℕ)) :=
  IsSetRing.addContent_of_union (fun S ↦ geomNatMeasure S) isSetRing_univ (by simp)
    (fun {s t} _ _ hdis ↦ measure_union hdis .of_discrete)
theorem geomNatContent_def (S : Set ℕ) :
    geomNatContent S = ∑' n : ℕ, indicator S (fun n ↦ (1 / 2 : ℝ≥0∞) ^ (n + 1)) n := by
  change geomNatMeasure S = _; rw [geomNatMeasure, Measure.sum_apply _ .of_discrete]
  exact tsum_congr fun n ↦ by
    by_cases hn : n ∈ S <;> simp [Measure.dirac_apply' _ .of_discrete, hn]
@[simp, grind =] theorem geomNatContent_apply (S : Set ℕ) :
    geomNatContent S = ∑' n : ℕ, indicator S (fun n ↦ (1 / 2 : ℝ≥0∞) ^ (n + 1)) n :=
  geomNatContent_def S
theorem geomNatContent_univ : geomNatContent univ = 1 := by
  rw [geomNatContent_apply]; simp only [indicator_univ, one_div, ENNReal.tsum_geometric_add_one]
  rw [show (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ from by
    rw [← ENNReal.inv_two_add_inv_two, ENNReal.add_sub_cancel_left (by simp)]]
  exact ENNReal.mul_inv_cancel (by simp) (by simp)
theorem geomNatContent_singleton (n : ℕ) : geomNatContent {n} = (1 / 2 : ℝ≥0∞) ^ (n + 1) := by
  rw [geomNatContent_apply, tsum_eq_single n (fun m hm ↦ by simp [hm])]; simp
theorem geomNatContent_ne_top (S : Set ℕ) : geomNatContent S ≠ ∞ :=
  addContent_ne_top_of_univ_ne_top (by rw [geomNatContent_univ]; simp) S
theorem geomNatContent_isCountablyAdditive : geomNatContent.IsCountablyAdditive := fun _ _ h _ ↦
  measure_iUnion (μ := geomNatMeasure) h fun _ ↦ .of_discrete
end NatContents

/-! ### 4. Dubins' non-conglomerable example and weak/strict constriction illustrations -/
section DubinsExamples

/-- Event `A = {true} × ℕ` in `Bool × ℕ`. -/
def dubinsEventA : Set (Bool × ℕ) := {p | p.1 = true}
theorem dubinsEventA_def : dubinsEventA = {p : Bool × ℕ | p.1 = true} := by rfl
@[simp, grind =] theorem mem_dubinsEventA_iff {p} : p ∈ dubinsEventA ↔ p.1 = true := by rfl
/-- Event `B = {false} × ℕ` in `Bool × ℕ`. -/
def dubinsEventB : Set (Bool × ℕ) := {p | p.1 = false}
theorem dubinsEventB_def : dubinsEventB = {p : Bool × ℕ | p.1 = false} := by rfl
@[simp, grind =] theorem mem_dubinsEventB_iff {p} : p ∈ dubinsEventB ↔ p.1 = false := by rfl
/-- Partition cell `{N = n}` in `Bool × ℕ`. -/
def dubinsFiber (n : ℕ) : Set (Bool × ℕ) := {p | p.2 = n}
theorem dubinsFiber_def (n : ℕ) : dubinsFiber n = {p : Bool × ℕ | p.2 = n} := by rfl
@[simp, grind =] theorem mem_dubinsFiber_iff {n p} : p ∈ dubinsFiber n ↔ p.2 = n := by rfl
/-- Denumerable partition `ℰ_N = {{N = n} | n : ℕ}` of `Bool × ℕ`. -/
def dubinsPartition : Set (Set (Bool × ℕ)) := range dubinsFiber
theorem dubinsPartition_def : dubinsPartition = range dubinsFiber := by rfl
@[simp, grind =] theorem mem_dubinsPartition_iff {E} :
    E ∈ dubinsPartition ↔ ∃ n, dubinsFiber n = E := by rfl

private noncomputable def boolMixNatContent (wA wB : ℝ≥0∞)
    (mA mB : AddContent ℝ≥0∞ (univ : Set (Set ℕ))) :
    AddContent ℝ≥0∞ (univ : Set (Set (Bool × ℕ))) :=
  IsSetRing.addContent_of_union (fun S ↦ wA * mA (Prod.mk true ⁻¹' S) +
    wB * mB (Prod.mk false ⁻¹' S)) isSetRing_univ (by simp) fun {s t} _ _ hdis ↦ by
      rw [preimage_union, preimage_union,
        addContent_union isSetRing_univ (mem_univ _) (mem_univ _) (hdis.preimage _),
        addContent_union isSetRing_univ (mem_univ _) (mem_univ _) (hdis.preimage _)]; ring
private lemma boolMix_apply (wA wB : ℝ≥0∞) (mA mB : AddContent ℝ≥0∞ (univ : Set (Set ℕ)))
    (S : Set (Bool × ℕ)) : boolMixNatContent wA wB mA mB S =
      wA * mA (Prod.mk true ⁻¹' S) + wB * mB (Prod.mk false ⁻¹' S) := rfl
private lemma boolMix_props (wA wB : ℝ≥0∞) (mA mB : AddContent ℝ≥0∞ (univ : Set (Set ℕ))) :
    boolMixNatContent wA wB mA mB dubinsEventA = wA * mA univ ∧
      boolMixNatContent wA wB mA mB dubinsEventB = wB * mB univ ∧
      (∀ n, boolMixNatContent wA wB mA mB (dubinsFiber n) = wA * mA {n} + wB * mB {n}) ∧
      (∀ n, boolMixNatContent wA wB mA mB (dubinsFiber n ∩ dubinsEventA) = wA * mA {n}) ∧
      (∀ n, boolMixNatContent wA wB mA mB (dubinsFiber n ∩ dubinsEventB) = wB * mB {n}) := by
  have hp : Prod.mk true ⁻¹' dubinsEventA = univ ∧ Prod.mk false ⁻¹' dubinsEventA = ∅ ∧
      Prod.mk true ⁻¹' dubinsEventB = ∅ ∧ Prod.mk false ⁻¹' dubinsEventB = univ ∧
      (∀ n, Prod.mk true ⁻¹' dubinsFiber n = {n}) ∧
      (∀ n, Prod.mk false ⁻¹' dubinsFiber n = {n}) :=
    ⟨by ext; simp, by ext; simp, by ext; simp, by ext; simp, fun _ ↦ by ext; simp,
      fun _ ↦ by ext; simp⟩
  refine ⟨?_, ?_, fun n ↦ ?_, fun n ↦ ?_, fun n ↦ ?_⟩ <;> simp [boolMix_apply, preimage_inter,
    hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2]
/-- Mixture `a * geomNatContent + b * hyperfilterContent` on `univ : Set (Set ℕ)`. -/
noncomputable def twoMix (a b : ℝ≥0∞) : AddContent ℝ≥0∞ (univ : Set (Set ℕ)) :=
  IsSetRing.addContent_of_union (fun S ↦ a * geomNatContent S + b * hyperfilterContent S)
    isSetRing_univ (by simp) fun {s t} _ _ hdis ↦ by
      rw [addContent_union isSetRing_univ (mem_univ _) (mem_univ _) hdis,
        addContent_union isSetRing_univ (mem_univ _) (mem_univ _) hdis]; ring
theorem twoMix_def (a b : ℝ≥0∞) (S : Set ℕ) :
    twoMix a b S = a * geomNatContent S + b * hyperfilterContent S := by rfl
@[simp, grind =] theorem twoMix_apply (a b : ℝ≥0∞) (S : Set ℕ) :
    twoMix a b S = a * geomNatContent S + b * hyperfilterContent S := by rfl
private lemma twoMix_univ (a b : ℝ≥0∞) : twoMix a b univ = a + b := by
  change a * geomNatContent univ + b * hyperfilterContent univ = _
  rw [geomNatContent_univ, hyperfilterContent_univ, mul_one, mul_one]
private lemma twoMix_singleton (a b : ℝ≥0∞) (n : ℕ) :
    twoMix a b {n} = a * (1 / 2 : ℝ≥0∞) ^ (n + 1) := by
  change a * geomNatContent {n} + b * hyperfilterContent {n} = _
  rw [geomNatContent_singleton, hyperfilterContent_singleton, mul_zero, add_zero]
private lemma toReal_mul_half_pow (w : ℝ≥0∞) (n : ℕ) :
    (w * (1 / 2 : ℝ≥0∞) ^ (n + 1)).toReal = w.toReal * (1 / 2 : ℝ) ^ (n + 1) := by
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, one_div, ENNReal.toReal_inv]; norm_num
private lemma twoMix_toReal_mul (w a b : ℝ) (hw : 0 ≤ w) (ha : 0 ≤ a) (n : ℕ) :
    (ENNReal.ofReal w * twoMix (ENNReal.ofReal a) (ENNReal.ofReal b) {n}).toReal =
      w * a * (1 / 2 : ℝ) ^ (n + 1) := by
  rw [twoMix_singleton, ← mul_assoc, toReal_mul_half_pow, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hw, ENNReal.toReal_ofReal ha]
private lemma dubins_nat_marginal_not_ca (P : AddContent ℝ≥0∞ (univ : Set (Set (Bool × ℕ))))
    (hU : P univ = 1) (hlt : ∑' n : ℕ, (P (dubinsFiber n)).toReal < 1) : ¬ (P.map
      (D := (univ : Set (Set ℕ))) Prod.snd (fun _ _ ↦ mem_univ _)).IsCountablyAdditive := by
  intro hca; have heq := hca (fun n ↦ ({n} : Set ℕ)) (fun _ ↦ mem_univ _)
    (fun _ _ h ↦ disjoint_singleton.mpr h) (mem_univ _)
  simp_rw [show (⋃ n : ℕ, ({n} : Set ℕ)) = univ by ext; simp, AddContent.map_apply, preimage_univ,
    hU, show ∀ n : ℕ, Prod.snd ⁻¹' ({n} : Set ℕ) = dubinsFiber n from fun _ ↦ by ext; simp] at heq
  have hreal := congrArg ENNReal.toReal heq
  rw [ENNReal.toReal_one, ENNReal.tsum_toReal_eq fun n ↦ ne_top_of_le_ne_top (by simp)
    ((le_tsum (fun m ↦ P (dubinsFiber m)) n).trans heq.symm.le)] at hreal; linarith
private lemma isCountablyAdditive_map_snd {P : AddContent ℝ≥0∞ (univ : Set (Set (Bool × ℕ)))}
    (hca : P.IsCountablyAdditive) :
    (P.map (D := (univ : Set (Set ℕ))) Prod.snd (fun _ _ ↦ mem_univ _)).IsCountablyAdditive := by
  intro f _ hdisj _
  simp_rw [AddContent.map_apply, preimage_iUnion]
  exact hca (fun n ↦ Prod.snd ⁻¹' f n) (fun _ ↦ mem_univ _)
    (fun i j hij ↦ (hdisj hij).preimage _) (mem_univ _)
private lemma dubins_not_conglomerable (P : AddContent ℝ≥0∞ (univ : Set (Set (Bool × ℕ)))) (k : ℝ)
    (hpos : ∀ n : ℕ, 0 < (P (dubinsFiber n)).toReal)
    (hcond : ∀ n : ℕ, contentCondProb P dubinsEventA (dubinsFiber n) = k)
    (hne : (P dubinsEventA).toReal ≠ k) : ¬ IsConglomerableIn P dubinsPartition := by
  intro hcong
  have h := hcong dubinsEventA k k (by rintro _ ⟨n, rfl⟩; exact hpos n)
    (by rintro _ ⟨n, rfl⟩; rw [hcond n]; exact ⟨le_rfl, le_rfl⟩)
  exact hne (le_antisymm h.2 h.1)
private lemma dubins_envelopes_eq {ι : Type*} (i₀ : ι) (S : Set ℝ)
    (F : ι → AddContent ℝ≥0∞ (univ : Set (Set (Bool × ℕ)))) (n : ℕ) (k : ℝ)
    (h1 : ∀ α, (F α dubinsEventA).toReal ∈ S)
    (h2 : ∀ r ∈ S, ∃ α, (F α dubinsEventA).toReal = r)
    (hk : ∀ α, contentCondProb (F α) dubinsEventA (dubinsFiber n) = k) :
    contentLowerProb (range F) dubinsEventA = sInf S ∧
      contentUpperProb (range F) dubinsEventA = sSup S ∧
      contentBayesLowerProb (range F) dubinsEventA (dubinsFiber n) = k ∧
      contentBayesUpperProb (range F) dubinsEventA (dubinsFiber n) = k := by
  have hpv : (fun P ↦ (P dubinsEventA).toReal) '' range F = S := by
    ext r; simp only [mem_image, mem_range]; exact ⟨by rintro ⟨_, ⟨α, rfl⟩, rfl⟩; exact h1 α,
      fun hr ↦ let ⟨α, hα⟩ := h2 r hr; ⟨F α, ⟨α, rfl⟩, hα⟩⟩
  have hcv : (fun P ↦ contentCondProb P dubinsEventA (dubinsFiber n)) '' range F = {k} := by
    ext r; simp only [mem_image, mem_range, mem_singleton_iff]
    exact ⟨by rintro ⟨_, ⟨α, rfl⟩, rfl⟩; exact hk α,
      by rintro rfl; exact ⟨F i₀, ⟨i₀, rfl⟩, hk i₀⟩⟩
  rw [contentLowerProb_apply, contentUpperProb_apply, contentBayesLowerProb_apply,
    contentBayesUpperProb_apply, hpv, hcv, csInf_singleton, csSup_singleton]
  exact ⟨rfl, rfl, rfl, rfl⟩
private lemma tsum_half_pow_add_one : ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) = 1 := by
  have h := tsum_geometric_two; rw [summable_geometric_two.tsum_eq_zero_add] at h
  norm_num at h ⊢; linarith

/-- Dubins' finitely additive content on `Bool × ℕ` with `P(A) = P(B) = 1/2`,
`P(N = n | A) = 2^{-(n+1)}`, and `P(N = n | B) = 0`. -/
noncomputable def dubinsContent : AddContent ℝ≥0∞ (univ : Set (Set (Bool × ℕ))) :=
  boolMixNatContent (1 / 2) (1 / 2) geomNatContent hyperfilterContent
theorem dubinsContent_def (S : Set (Bool × ℕ)) : dubinsContent S = (1 / 2 : ℝ≥0∞) *
    geomNatContent (Prod.mk true ⁻¹' S) +
      (1 / 2 : ℝ≥0∞) * hyperfilterContent (Prod.mk false ⁻¹' S) := by rfl
@[simp, grind =] theorem dubinsContent_apply (S : Set (Bool × ℕ)) : dubinsContent S =
    (1 / 2 : ℝ≥0∞) * geomNatContent (Prod.mk true ⁻¹' S) +
      (1 / 2 : ℝ≥0∞) * hyperfilterContent (Prod.mk false ⁻¹' S) := by rfl
/-- Finitely additive family `P_α` for `α ∈ (0, 1]` exhibiting non-strict weak uniform
constriction across `{N = n}` for every `n : ℕ`. -/
noncomputable def dubinsFamily1 (α : Ioc (0 : ℝ) 1) :
    AddContent ℝ≥0∞ (univ : Set (Set (Bool × ℕ))) :=
  boolMixNatContent (ENNReal.ofReal α.1) (ENNReal.ofReal (1 - α.1))
    geomNatContent hyperfilterContent
theorem dubinsFamily1_def (α : Ioc (0 : ℝ) 1) (S : Set (Bool × ℕ)) :
    dubinsFamily1 α S = ENNReal.ofReal α.1 * geomNatContent (Prod.mk true ⁻¹' S) +
      ENNReal.ofReal (1 - α.1) * hyperfilterContent (Prod.mk false ⁻¹' S) := by rfl
@[simp, grind =] theorem dubinsFamily1_apply (α : Ioc (0 : ℝ) 1) (S : Set (Bool × ℕ)) :
    dubinsFamily1 α S = ENNReal.ofReal α.1 * geomNatContent (Prod.mk true ⁻¹' S) +
      ENNReal.ofReal (1 - α.1) * hyperfilterContent (Prod.mk false ⁻¹' S) := by rfl
private lemma dubinsContent_eq_family1 :
    dubinsContent = dubinsFamily1 ⟨1 / 2, by norm_num, by norm_num⟩ := AddContent.ext fun S ↦ by
  have h12 : ENNReal.ofReal (1 / 2 : ℝ) = 1 / 2 := by
    rw [ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  have h12' : ENNReal.ofReal (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num [h12]
  rw [dubinsContent_apply, dubinsFamily1_apply, h12, h12']

theorem dubinsFamily1_univ (α : Ioc (0 : ℝ) 1) : dubinsFamily1 α univ = 1 := by
  rw [dubinsFamily1_apply, preimage_univ, preimage_univ, geomNatContent_univ,
    hyperfilterContent_univ, mul_one, mul_one, add_comm, ofReal_sub_add_of_mem α.2.1.le α.2.2]
theorem dubinsFamily1_eventA (α : Ioc (0 : ℝ) 1) :
    (dubinsFamily1 α dubinsEventA).toReal = α.1 := by
  rw [dubinsFamily1, (boolMix_props _ _ _ _).1, geomNatContent_univ, mul_one,
    ENNReal.toReal_ofReal α.2.1.le]
theorem dubinsFamily1_cond_fiber (α : Ioc (0 : ℝ) 1) (n : ℕ) :
    contentCondProb (dubinsFamily1 α) (dubinsFiber n) dubinsEventA = (1 / 2 : ℝ) ^ (n + 1) ∧
      (α.1 < 1 → 0 < (dubinsFamily1 α dubinsEventB).toReal ∧
        contentCondProb (dubinsFamily1 α) (dubinsFiber n) dubinsEventB = 0) := by
  refine ⟨?_, fun hα ↦ ⟨?_, by rw [contentCondProb_apply, dubinsFamily1,
    (boolMix_props _ _ _ _).2.2.2.2 n, hyperfilterContent_singleton]; simp⟩⟩
  · rw [contentCondProb_apply, dubinsFamily1_eventA, dubinsFamily1,
      (boolMix_props _ _ _ _).2.2.2.1 n, geomNatContent_singleton, toReal_mul_half_pow,
      ENNReal.toReal_ofReal α.2.1.le]
    have hα0 : α.1 ≠ 0 := α.2.1.ne'; field_simp
  · rw [dubinsFamily1, (boolMix_props _ _ _ _).2.1, hyperfilterContent_univ, mul_one,
      ENNReal.toReal_ofReal (sub_nonneg.mpr α.2.2)]
    exact sub_pos.mpr hα
theorem dubinsFamily1_fiber (α : Ioc (0 : ℝ) 1) (n : ℕ) :
    (dubinsFamily1 α (dubinsFiber n)).toReal = α.1 * (1 / 2 : ℝ) ^ (n + 1) := by
  rw [dubinsFamily1, (boolMix_props _ _ _ _).2.2.1 n, geomNatContent_singleton,
    hyperfilterContent_singleton, mul_zero, add_zero, toReal_mul_half_pow,
    ENNReal.toReal_ofReal α.2.1.le]
theorem dubinsFamily1_cond_eventA_given_fiber (α : Ioc (0 : ℝ) 1) (n : ℕ) :
    contentCondProb (dubinsFamily1 α) dubinsEventA (dubinsFiber n) = 1 := by
  rw [contentCondProb_apply, dubinsFamily1_fiber α n, inter_comm, dubinsFamily1,
    (boolMix_props _ _ _ _).2.2.2.1 n, geomNatContent_singleton, toReal_mul_half_pow,
    ENNReal.toReal_ofReal α.2.1.le]; simp [α.2.1.ne']
theorem dubinsFamily1_not_isCountablyAdditive (α : Ioc (0 : ℝ) 1) (hα : α.1 < 1) :
    ¬ (dubinsFamily1 α).IsCountablyAdditive := fun hca ↦
  dubins_nat_marginal_not_ca (dubinsFamily1 α) (dubinsFamily1_univ α)
    (by simp_rw [dubinsFamily1_fiber α, tsum_mul_left, tsum_half_pow_add_one, mul_one]; exact hα)
    (isCountablyAdditive_map_snd hca)
theorem dubinsFamily1_not_isConglomerableIn (α : Ioc (0 : ℝ) 1) (hα : α.1 < 1) :
    ¬ IsConglomerableIn (dubinsFamily1 α) dubinsPartition := by
  refine dubins_not_conglomerable (dubinsFamily1 α) 1 (fun n ↦ ?_)
    (dubinsFamily1_cond_eventA_given_fiber α) (by rw [dubinsFamily1_eventA α]; exact hα.ne)
  rw [dubinsFamily1_fiber α n]; exact mul_pos α.2.1 (by positivity)
theorem dubinsFamily1_weakConstricts (n : ℕ) : let 𝓒₁ := range dubinsFamily1
    WeakConstricts (contentLowerProb 𝓒₁) (contentUpperProb 𝓒₁)
      (fun A ↦ contentBayesLowerProb 𝓒₁ A (dubinsFiber n))
      (fun A ↦ contentBayesUpperProb 𝓒₁ A (dubinsFiber n)) dubinsEventA ∧
    ¬ StrictConstricts (contentLowerProb 𝓒₁) (contentUpperProb 𝓒₁)
      (fun A ↦ contentBayesLowerProb 𝓒₁ A (dubinsFiber n))
      (fun A ↦ contentBayesUpperProb 𝓒₁ A (dubinsFiber n)) dubinsEventA := by
  intro 𝓒₁; obtain ⟨hl, hu, hbl, hbu⟩ := dubins_envelopes_eq ⟨1, zero_lt_one, le_rfl⟩
    (Ioc (0 : ℝ) 1) dubinsFamily1 n 1 (fun α ↦ by rw [dubinsFamily1_eventA]; exact α.2)
    (fun r hr ↦ ⟨⟨r, hr⟩, dubinsFamily1_eventA ⟨r, hr⟩⟩) fun α ↦
      dubinsFamily1_cond_eventA_given_fiber α n
  rw [weakConstricts_iff, strictConstricts_iff, hl, hu, hbl, hbu, csInf_Ioc zero_lt_one,
    csSup_Ioc zero_lt_one]; exact ⟨Or.inl ⟨zero_lt_one, le_rfl⟩, fun h ↦ lt_irrefl (1 : ℝ) h.2⟩

theorem dubinsContent_univ : dubinsContent univ = 1 :=
  dubinsContent_eq_family1 ▸ dubinsFamily1_univ _
theorem dubinsContent_eventA : (dubinsContent dubinsEventA).toReal = 1 / 2 :=
  dubinsContent_eq_family1 ▸ dubinsFamily1_eventA _
theorem dubinsContent_eventB : (dubinsContent dubinsEventB).toReal = 1 / 2 := by
  rw [dubinsContent, (boolMix_props _ _ _ _).2.1, hyperfilterContent_univ, mul_one]; simp
theorem dubinsContent_cond_fiber (n : ℕ) :
    contentCondProb dubinsContent (dubinsFiber n) dubinsEventA = (1 / 2 : ℝ) ^ (n + 1) ∧
      contentCondProb dubinsContent (dubinsFiber n) dubinsEventB = 0 :=
  let h := dubinsContent_eq_family1 ▸ dubinsFamily1_cond_fiber ⟨1 / 2, by norm_num, by norm_num⟩ n
  ⟨h.1, (h.2 (by norm_num)).2⟩
theorem dubinsContent_fiber (n : ℕ) :
    (dubinsContent (dubinsFiber n)).toReal = (1 / 2 : ℝ) ^ (n + 2) := by
  rw [dubinsContent_eq_family1, dubinsFamily1_fiber]; norm_num; rw [pow_succ']; ring
theorem dubinsContent_cond_eventA_given_fiber (n : ℕ) :
    contentCondProb dubinsContent dubinsEventA (dubinsFiber n) = 1 :=
  dubinsContent_eq_family1 ▸ dubinsFamily1_cond_eventA_given_fiber _ n
theorem dubinsContent_marginal_not_isCountablyAdditive : ¬ (dubinsContent.map
    (D := (univ : Set (Set ℕ))) Prod.snd (fun _ _ ↦ mem_univ _)).IsCountablyAdditive := by
  refine dubins_nat_marginal_not_ca dubinsContent dubinsContent_univ ?_
  simp_rw [dubinsContent_fiber, show ∀ n : ℕ, (1 / 2 : ℝ) ^ (n + 2) =
    (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (n + 1) from fun n ↦ by rw [pow_succ'],
    tsum_mul_left, tsum_half_pow_add_one]; norm_num
theorem dubinsContent_not_isCountablyAdditive : ¬ dubinsContent.IsCountablyAdditive := fun hca ↦
  dubinsContent_marginal_not_isCountablyAdditive (isCountablyAdditive_map_snd hca)
theorem dubinsContent_not_isConglomerableIn : ¬ IsConglomerableIn dubinsContent dubinsPartition :=
  dubinsContent_eq_family1 ▸ dubinsFamily1_not_isConglomerableIn _ (by norm_num)

/-- Finitely additive family `P_α` for `α ∈ (0, 1)` exhibiting strict uniform constriction
across `{N = n}` for every `n : ℕ`, with merely finitely additive marginal. -/
noncomputable def dubinsFamily2 (α : Ioo (0 : ℝ) 1) :
    AddContent ℝ≥0∞ (univ : Set (Set (Bool × ℕ))) :=
  boolMixNatContent (ENNReal.ofReal α.1) (ENNReal.ofReal (1 - α.1))
    (twoMix (ENNReal.ofReal (1 - α.1)) (ENNReal.ofReal α.1))
    (twoMix (ENNReal.ofReal α.1) (ENNReal.ofReal (1 - α.1)))
theorem dubinsFamily2_def (α : Ioo (0 : ℝ) 1) (S : Set (Bool × ℕ)) : dubinsFamily2 α S =
    ENNReal.ofReal α.1 * (ENNReal.ofReal (1 - α.1) * geomNatContent (Prod.mk true ⁻¹' S) +
      ENNReal.ofReal α.1 * hyperfilterContent (Prod.mk true ⁻¹' S)) + ENNReal.ofReal (1 - α.1) *
      (ENNReal.ofReal α.1 * geomNatContent (Prod.mk false ⁻¹' S) +
        ENNReal.ofReal (1 - α.1) * hyperfilterContent (Prod.mk false ⁻¹' S)) := by rfl
@[simp, grind =] theorem dubinsFamily2_apply (α : Ioo (0 : ℝ) 1) (S : Set (Bool × ℕ)) :
    dubinsFamily2 α S = ENNReal.ofReal α.1 * (ENNReal.ofReal (1 - α.1) * geomNatContent
      (Prod.mk true ⁻¹' S) + ENNReal.ofReal α.1 * hyperfilterContent (Prod.mk true ⁻¹' S)) +
      ENNReal.ofReal (1 - α.1) * (ENNReal.ofReal α.1 * geomNatContent (Prod.mk false ⁻¹' S) +
      ENNReal.ofReal (1 - α.1) * hyperfilterContent (Prod.mk false ⁻¹' S)) := by rfl

theorem dubinsFamily2_univ (α : Ioo (0 : ℝ) 1) : dubinsFamily2 α univ = 1 := by
  have h1 := ofReal_sub_add_of_mem α.2.1.le α.2.2.le; rw [dubinsFamily2_apply, preimage_univ,
    preimage_univ, geomNatContent_univ, hyperfilterContent_univ]
  simp only [mul_one, h1, add_comm (ENNReal.ofReal α.1)]
theorem dubinsFamily2_eventA (α : Ioo (0 : ℝ) 1) :
    (dubinsFamily2 α dubinsEventA).toReal = α.1 := by
  rw [dubinsFamily2, (boolMix_props _ _ _ _).1, twoMix_univ,
    ofReal_sub_add_of_mem α.2.1.le α.2.2.le, mul_one, ENNReal.toReal_ofReal α.2.1.le]
theorem dubinsFamily2_eventB (α : Ioo (0 : ℝ) 1) :
    (dubinsFamily2 α dubinsEventB).toReal = 1 - α.1 := by
  rw [dubinsFamily2, (boolMix_props _ _ _ _).2.1, twoMix_univ, add_comm,
    ofReal_sub_add_of_mem α.2.1.le α.2.2.le, mul_one,
    ENNReal.toReal_ofReal (sub_nonneg.mpr α.2.2.le)]
theorem dubinsFamily2_cond_fiber (α : Ioo (0 : ℝ) 1) (n : ℕ) :
    contentCondProb (dubinsFamily2 α) (dubinsFiber n) dubinsEventA =
        (1 - α.1) * (1 / 2 : ℝ) ^ (n + 1) ∧
      contentCondProb (dubinsFamily2 α) (dubinsFiber n) dubinsEventB =
        α.1 * (1 / 2 : ℝ) ^ (n + 1) := by
  have hα0 : α.1 ≠ 0 := α.2.1.ne'; have hα1 : 1 - α.1 ≠ 0 := (sub_pos.mpr α.2.2).ne'
  refine ⟨?_, ?_⟩
  · rw [contentCondProb_apply, dubinsFamily2_eventA, dubinsFamily2,
      (boolMix_props _ _ _ _).2.2.2.1 n,
      twoMix_toReal_mul _ _ _ α.2.1.le (sub_nonneg.mpr α.2.2.le)]; field_simp
  · rw [contentCondProb_apply, dubinsFamily2_eventB, dubinsFamily2,
      (boolMix_props _ _ _ _).2.2.2.2 n,
      twoMix_toReal_mul _ _ _ (sub_nonneg.mpr α.2.2.le) α.2.1.le]; field_simp
theorem dubinsFamily2_fiber (α : Ioo (0 : ℝ) 1) (n : ℕ) :
    (dubinsFamily2 α (dubinsFiber n)).toReal = 2 * α.1 * (1 - α.1) * (1 / 2 : ℝ) ^ (n + 1) := by
  rw [dubinsFamily2, (boolMix_props _ _ _ _).2.2.1 n, ENNReal.toReal_add
    (by rw [twoMix_singleton]; finiteness) (by rw [twoMix_singleton]; finiteness),
    twoMix_toReal_mul _ _ _ α.2.1.le (sub_nonneg.mpr α.2.2.le),
    twoMix_toReal_mul _ _ _ (sub_nonneg.mpr α.2.2.le) α.2.1.le]; ring
theorem dubinsFamily2_marginal_tsum (α : Ioo (0 : ℝ) 1) :
    ∑' n : ℕ, (dubinsFamily2 α (dubinsFiber n)).toReal = 2 * α.1 * (1 - α.1) ∧
      2 * α.1 * (1 - α.1) < 1 := by
  simp_rw [dubinsFamily2_fiber α, tsum_mul_left, tsum_half_pow_add_one]
  exact ⟨mul_one _, by nlinarith [sq_nonneg (α.1 - 1 / 2)]⟩
theorem dubinsFamily2_marginal_not_isCountablyAdditive (α : Ioo (0 : ℝ) 1) :
    ¬ ((dubinsFamily2 α).map (D := (univ : Set (Set ℕ)))
      Prod.snd (fun _ _ ↦ mem_univ _)).IsCountablyAdditive :=
  dubins_nat_marginal_not_ca (dubinsFamily2 α) (dubinsFamily2_univ α)
    (by rw [(dubinsFamily2_marginal_tsum α).1]; exact (dubinsFamily2_marginal_tsum α).2)
theorem dubinsFamily2_not_isCountablyAdditive (α : Ioo (0 : ℝ) 1) :
    ¬ (dubinsFamily2 α).IsCountablyAdditive := fun hca ↦
  dubinsFamily2_marginal_not_isCountablyAdditive α (isCountablyAdditive_map_snd hca)
theorem dubinsFamily2_cond_eventA_given_fiber (α : Ioo (0 : ℝ) 1) (n : ℕ) :
    contentCondProb (dubinsFamily2 α) dubinsEventA (dubinsFiber n) = 1 / 2 := by
  rw [contentCondProb_apply, dubinsFamily2_fiber α n, inter_comm, dubinsFamily2,
    (boolMix_props _ _ _ _).2.2.2.1 n, twoMix_toReal_mul _ _ _ α.2.1.le (sub_nonneg.mpr α.2.2.le)]
  have hα0 : α.1 ≠ 0 := α.2.1.ne'; have hα1 : 1 - α.1 ≠ 0 := (sub_pos.mpr α.2.2).ne'; field_simp
theorem dubinsFamily2_not_isConglomerableIn (α : Ioo (0 : ℝ) 1) (hα : α.1 ≠ 1 / 2) :
    ¬ IsConglomerableIn (dubinsFamily2 α) dubinsPartition := by
  refine dubins_not_conglomerable (dubinsFamily2 α) (1 / 2) (fun n ↦ ?_)
    (dubinsFamily2_cond_eventA_given_fiber α) (by rw [dubinsFamily2_eventA α]; exact hα)
  rw [dubinsFamily2_fiber α n]
  exact mul_pos (mul_pos (mul_pos (by norm_num) α.2.1) (sub_pos.mpr α.2.2)) (by positivity)
theorem dubinsFamily2_strictConstricts (n : ℕ) : let 𝓒₂ := range dubinsFamily2
    StrictConstricts (contentLowerProb 𝓒₂) (contentUpperProb 𝓒₂)
      (fun A ↦ contentBayesLowerProb 𝓒₂ A (dubinsFiber n))
      (fun A ↦ contentBayesUpperProb 𝓒₂ A (dubinsFiber n)) dubinsEventA := by
  intro 𝓒₂; obtain ⟨hl, hu, hbl, hbu⟩ := dubins_envelopes_eq ⟨1 / 2, by norm_num, by norm_num⟩
    (Ioo (0 : ℝ) 1) dubinsFamily2 n (1 / 2) (fun α ↦ by rw [dubinsFamily2_eventA]; exact α.2)
    (fun r hr ↦ ⟨⟨r, hr⟩, dubinsFamily2_eventA ⟨r, hr⟩⟩) fun α ↦
      dubinsFamily2_cond_eventA_given_fiber α n
  rw [strictConstricts_iff, hl, hu, hbl, hbu, csInf_Ioo zero_lt_one, csSup_Ioo zero_lt_one]
  norm_num

/-- Mixing a finite weight `a ≠ ∞` of `geomNatContent` with a nonzero weight `b ≠ 0` of
`hyperfilterContent` on `ℕ` fails countable additivity. -/
theorem twoMix_not_isCountablyAdditive {a b : ℝ≥0∞} (ha_top : a ≠ ∞) (hb0 : b ≠ 0) :
    ¬ (twoMix a b).IsCountablyAdditive := by
  intro hca
  have heq := hca (fun n : ℕ ↦ ({n} : Set ℕ)) (fun _ ↦ mem_univ _)
    (fun _ _ h ↦ disjoint_singleton.mpr h) (mem_univ _)
  have hsum : ∑' n : ℕ, twoMix a b {n} = a := by
    simp_rw [twoMix_singleton, ENNReal.tsum_mul_left, one_div, ENNReal.tsum_geometric_add_one]
    rw [show (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ from by
      rw [← ENNReal.inv_two_add_inv_two, ENNReal.add_sub_cancel_left (by simp)]]
    rw [ENNReal.mul_inv_cancel (by simp) (by simp), mul_one]
  rw [show (⋃ n : ℕ, ({n} : Set ℕ)) = univ by ext; simp, twoMix_univ, hsum] at heq
  have hsub := congrArg (· - a) heq
  rw [ENNReal.add_sub_cancel_left ha_top, tsub_self] at hsub
  exact hb0 hsub

/-- Both conditional distributions `P_α(· | A)` and `P_α(· | B)` on `ℕ` in Illustration 2
(`dubinsFamily2`) are merely finitely additive for every `α ∈ (0, 1)`. -/
theorem dubinsFamily2_cond_not_isCountablyAdditive (α : Ioo (0 : ℝ) 1) :
    ¬ (twoMix (ENNReal.ofReal (1 - α.1)) (ENNReal.ofReal α.1)).IsCountablyAdditive ∧
      ¬ (twoMix (ENNReal.ofReal α.1) (ENNReal.ofReal (1 - α.1))).IsCountablyAdditive :=
  ⟨twoMix_not_isCountablyAdditive ENNReal.ofReal_ne_top (ENNReal.ofReal_pos.mpr α.2.1).ne',
    twoMix_not_isCountablyAdditive ENNReal.ofReal_ne_top
      (ENNReal.ofReal_pos.mpr (sub_pos.mpr α.2.2)).ne'⟩
end DubinsExamples
end Papers.arxiv_2301_05655
