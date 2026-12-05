module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michele Caprio, Teddy Seidenfeld,
   "Constriction for sets of probabilities", arXiv:2301.05655, https://arxiv.org/abs/2301.05655.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2301_05655.NonBayesianRules
public import Papers.arxiv_2301_05655.Defs

/-!
# Section 4.2: Intentional Forgetting, Geometric-Rule Errata, and Levi-Neutrality

Formalizes Section 4.2 of `arXiv:2301.05655` inside
`namespace Papers.arxiv_2301_05655` under standard Lean axioms: partition non-constriction and
intentional forgetting for generalized Bayes' updating, closed convex `Bool × Bool` geometric-rule
errata counterexamples, and Levi-neutral reverse conditioning.
-/

public section

namespace Papers.arxiv_2301_05655

open MeasureTheory Set
open scoped ENNReal Finset Function NNReal ProbabilityTheory

/-! ### 1. Partition non-constriction for generalized Bayes' updating -/

section PartitionNoConstriction
variable {Ω ι : Type*} [MeasurableSpace Ω]

private lemma hasSum_inter_partition [Countable ι] (P : ProbabilityMeasure Ω) {E : ι → Set Ω}
    (hEm : ∀ k, MeasurableSet (E k)) (hEd : Pairwise (Disjoint on E))
    (hEu : (⋃ k, E k) = univ) {A : Set Ω} (hA : MeasurableSet A) :
    HasSum (fun k : ι ↦ (P : Measure Ω).real (A ∩ E k)) ((P : Measure Ω).real A) := by
  have he : ∑' k : ι, (P : Measure Ω) (A ∩ E k) = (P : Measure Ω) A := by
    rw [← measure_iUnion (fun _ _ h ↦ (hEd h).mono inter_subset_right inter_subset_right)
      fun k ↦ hA.inter (hEm k), ← inter_iUnion, hEu, inter_univ]
  have hs := congrArg ENNReal.toReal he
  rw [ENNReal.tsum_toReal_eq fun _ ↦ measure_ne_top _ _, ← measureReal_def] at hs
  exact hs ▸ (NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp (by
    simpa [ENNReal.coe_toNNReal (measure_ne_top _ _)] using he ▸ measure_ne_top _ _))).hasSum

private lemma hasSum_const_mul_partition [Countable ι] (P : ProbabilityMeasure Ω) {E : ι → Set Ω}
    (hEm : ∀ k, MeasurableSet (E k)) (hEd : Pairwise (Disjoint on E)) (hEu : (⋃ k, E k) = univ)
    (c : ℝ) : HasSum (fun k : ι ↦ c * (P : Measure Ω).real (E k)) c := by
  simpa [probReal_univ, mul_one] using (hasSum_inter_partition P hEm hEd hEu .univ).mul_left c

private lemma hasSum_cond_mul_partition [Countable ι] (P : ProbabilityMeasure Ω) {E : ι → Set Ω}
    (hEm : ∀ k, MeasurableSet (E k)) (hEd : Pairwise (Disjoint on E)) (hEu : (⋃ k, E k) = univ)
    (hP : ∀ k, (P : Measure Ω) (E k) ≠ 0) {A : Set Ω} (hA : MeasurableSet A) :
    HasSum (fun k : ι ↦ ((P : Measure Ω)[|E k]).real A * (P : Measure Ω).real (E k))
      ((P : Measure Ω).real A) := by
  simpa only [fun k ↦ show ((P : Measure Ω)[|E k]).real A * (P : Measure Ω).real (E k) =
      (P : Measure Ω).real (A ∩ E k) from by
    have hpos : 0 < (P : Measure Ω).real (E k) := ENNReal.toReal_pos (hP k) (measure_ne_top _ _)
    rw [cond_measureReal_eq_div P (hEm k) A, div_mul_cancel₀ _ hpos.ne']] using
    hasSum_inter_partition P hEm hEd hEu hA

/-- **Countable-partition non-constriction bounds for generalized Bayes' updating**. -/
theorem lem_no_contr_bayes {𝓟 : Set (ProbabilityMeasure Ω)} (h𝓟 : 𝓟.Nonempty) [Countable ι]
    {E : ι → Set Ω} (hEm : ∀ k, MeasurableSet (E k)) (hEd : Pairwise (Disjoint on E))
    (hEu : (⋃ k, E k) = univ) (hP_pos : ∀ P ∈ 𝓟, ∀ k, (P : Measure Ω) (E k) ≠ 0)
    {A : Set Ω} (hA : MeasurableSet A) :
    (⨅ k : ι, bayesLowerProb 𝓟 A (E k)) ≤ credalLowerProb 𝓟 A ∧
      credalUpperProb 𝓟 A ≤ (⨆ k : ι, bayesUpperProb 𝓟 A (E k)) := by
  rw [credalLowerProb_eq_sInf_probValues, credalUpperProb_eq_sSup_probValues]
  refine ⟨le_csInf (probValues_nonempty.mpr h𝓟) fun _ hr ↦ ?_,
      csSup_le (probValues_nonempty.mpr h𝓟) fun _ hr ↦ ?_⟩ <;>
    rcases mem_probValues_iff.mp hr with ⟨P, hP, rfl⟩
  · exact hasSum_le (fun k ↦ mul_le_mul_of_nonneg_right ((ciInf_le ⟨0, forall_mem_range.mpr
        fun _ ↦ bayesLowerProb_nonneg 𝓟 A _⟩ k).trans (bayesLowerProb_le_cond_of_mem hP A _))
      measureReal_nonneg) (hasSum_const_mul_partition P hEm hEd hEu _)
      (hasSum_cond_mul_partition P hEm hEd hEu (hP_pos P hP) hA)
  · exact hasSum_le (fun k ↦ mul_le_mul_of_nonneg_right ((cond_le_bayesUpperProb_of_mem hP A
        _).trans (le_ciSup ⟨1, forall_mem_range.mpr fun _ ↦ bayesUpperProb_le_one 𝓟 A _⟩ k))
      measureReal_nonneg) (hasSum_cond_mul_partition P hEm hEd hEu (hP_pos P hP) hA)
      (hasSum_const_mul_partition P hEm hEd hEu _)

/-- **Impossibility of weak constriction across all cells** (endpoint-attained Bayes). -/
theorem thm_no_contr_bayes_of_attained {𝓟 : Set (ProbabilityMeasure Ω)} [Countable ι]
    {E : ι → Set Ω} (hEm : ∀ k, MeasurableSet (E k))
    (hEd : Pairwise (Disjoint on E)) (hEu : (⋃ k, E k) = univ)
    (hP_pos : ∀ P ∈ 𝓟, ∀ k, (P : Measure Ω) (E k) ≠ 0) {A : Set Ω} (hA : MeasurableSet A)
    (hlow : credalLowerProb 𝓟 A ∈ probValues 𝓟 A) (hup : credalUpperProb 𝓟 A ∈ probValues 𝓟 A) :
    ∃ k : ι, ¬ WeakConstrictsCredal 𝓟 (fun B ↦ bayesLowerProb 𝓟 B (E k))
      (fun B ↦ bayesUpperProb 𝓟 B (E k)) A := by
  have : Nonempty ι := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    rcases mem_probValues_iff.mp hlow with ⟨P₀, _, _⟩
    have h1 := measure_univ (μ := (P₀ : Measure Ω))
    rw [hEu.symm.trans (iUnion_of_empty E), measure_empty] at h1
    exact zero_ne_one h1
  by_contra hnot; push Not at hnot
  have hall : ∀ k, credalLowerProb 𝓟 A ≤ bayesLowerProb 𝓟 A (E k) ∧
      bayesUpperProb 𝓟 A (E k) ≤ credalUpperProb 𝓟 A := fun k ↦ by
    rcases weakConstrictsCredal_iff.mp (hnot k) with ⟨_, _⟩ | ⟨_, _⟩ <;>
      exact ⟨by linarith, by linarith⟩
  obtain ⟨k₀⟩ := ‹Nonempty ι›
  have hp := fun P (hP : P ∈ 𝓟) k ↦ ENNReal.toReal_pos (hP_pos P hP k) (measure_ne_top _ _)
  rcases weakConstrictsCredal_iff.mp (hnot k₀) with ⟨hL, _⟩ | ⟨_, hU⟩
  · rcases mem_probValues_iff.mp hlow with ⟨P, hP, hEq⟩
    exact lt_irrefl _ (hasSum_lt (fun k ↦ mul_le_mul_of_nonneg_right ((hall k).1.trans
        (bayesLowerProb_le_cond_of_mem hP A _)) measureReal_nonneg) (mul_lt_mul_of_pos_right
        (hL.trans_le (bayesLowerProb_le_cond_of_mem hP A _)) (hp P hP k₀))
      (hasSum_const_mul_partition P hEm hEd hEu _)
      (hEq ▸ hasSum_cond_mul_partition P hEm hEd hEu (hP_pos P hP) hA))
  · rcases mem_probValues_iff.mp hup with ⟨P, hP, hEq⟩
    exact lt_irrefl _ (hasSum_lt (fun k ↦ mul_le_mul_of_nonneg_right
        ((cond_le_bayesUpperProb_of_mem hP A _).trans (hall k).2) measureReal_nonneg)
      (mul_lt_mul_of_pos_right ((cond_le_bayesUpperProb_of_mem hP A _).trans_lt hU)
        (hp P hP k₀)) (hEq ▸ hasSum_cond_mul_partition P hEm hEd hEu (hP_pos P hP) hA)
      (hasSum_const_mul_partition P hEm hEd hEu _))

/-- **Impossibility of weak constriction across all cells** (closed value set Bayes case). -/
theorem thm_no_contr_bayes {𝓟 : Set (ProbabilityMeasure Ω)} (h𝓟 : 𝓟.Nonempty) [Countable ι]
    {E : ι → Set Ω} (hEm : ∀ k, MeasurableSet (E k))
    (hEd : Pairwise (Disjoint on E)) (hEu : (⋃ k, E k) = univ)
    (hP_pos : ∀ P ∈ 𝓟, ∀ k, (P : Measure Ω) (E k) ≠ 0) {A : Set Ω} (hA : MeasurableSet A)
    (hcl : IsClosed (probValues 𝓟 A)) : ∃ k : ι, ¬ WeakConstrictsCredal 𝓟
      (fun B ↦ bayesLowerProb 𝓟 B (E k)) (fun B ↦ bayesUpperProb 𝓟 B (E k)) A :=
  let ⟨P₀, hP₀, h0⟩ := exists_mem_eq_credalLowerProb_of_isClosed h𝓟 hcl
  let ⟨P₁, hP₁, h1⟩ := exists_mem_eq_credalUpperProb_of_isClosed h𝓟 hcl
  thm_no_contr_bayes_of_attained hEm hEd hEu hP_pos hA
    (mem_probValues_iff.mpr ⟨P₀, hP₀, h0⟩) (mem_probValues_iff.mpr ⟨P₁, hP₁, h1⟩)
end PartitionNoConstriction

/-! ### 2. Dependence functionals, sequential Bayes updates, and intentional forgetting -/

section IntentionalForgetting
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Set `𝓟_⋆(A)` of probability measures in `𝓟` attaining `credalLowerProb 𝓟 A`. -/
noncomputable def lowerAttainers (𝓟 : Set (ProbabilityMeasure Ω)) (A : Set Ω) :
    Set (ProbabilityMeasure Ω) := {P ∈ 𝓟 | (P : Measure Ω).real A = credalLowerProb 𝓟 A}
theorem lowerAttainers_def (𝓟 : Set (ProbabilityMeasure Ω)) (A : Set Ω) :
    lowerAttainers 𝓟 A = {P ∈ 𝓟 | (P : Measure Ω).real A = credalLowerProb 𝓟 A} := by rfl
@[simp, grind =] theorem mem_lowerAttainers_iff {𝓟 : Set (ProbabilityMeasure Ω)} {A : Set Ω}
    {P : ProbabilityMeasure Ω} :
    P ∈ lowerAttainers 𝓟 A ↔ P ∈ 𝓟 ∧ (P : Measure Ω).real A = credalLowerProb 𝓟 A := by rfl
/-- Set `𝓟^⋆(A)` of probability measures in `𝓟` attaining `credalUpperProb 𝓟 A`. -/
noncomputable def upperAttainers (𝓟 : Set (ProbabilityMeasure Ω)) (A : Set Ω) :
    Set (ProbabilityMeasure Ω) := {P ∈ 𝓟 | (P : Measure Ω).real A = credalUpperProb 𝓟 A}
theorem upperAttainers_def (𝓟 : Set (ProbabilityMeasure Ω)) (A : Set Ω) :
    upperAttainers 𝓟 A = {P ∈ 𝓟 | (P : Measure Ω).real A = credalUpperProb 𝓟 A} := by rfl
@[simp, grind =] theorem mem_upperAttainers_iff {𝓟 : Set (ProbabilityMeasure Ω)} {A : Set Ω}
    {P : ProbabilityMeasure Ω} :
    P ∈ upperAttainers 𝓟 A ↔ P ∈ 𝓟 ∧ (P : Measure Ω).real A = credalUpperProb 𝓟 A := by rfl
/-- Dependence functional `d_P(A, B) := P(A ∩ B) - P(A) P(B)`. -/
noncomputable def depFunc (P : ProbabilityMeasure Ω) (A B : Set Ω) : ℝ :=
  (P : Measure Ω).real (A ∩ B) - (P : Measure Ω).real A * (P : Measure Ω).real B
theorem depFunc_def (P : ProbabilityMeasure Ω) : depFunc P = fun A B ↦
    (P : Measure Ω).real (A ∩ B) - (P : Measure Ω).real A * (P : Measure Ω).real B := by rfl
@[simp, grind =] theorem depFunc_apply (P : ProbabilityMeasure Ω) (A B : Set Ω) : depFunc P A B =
    (P : Measure Ω).real (A ∩ B) - (P : Measure Ω).real A * (P : Measure Ω).real B := by rfl
/-- Set `Σ^+(A, B)` of probability measures on which `A` and `B` are positively dependent. -/
def posDepSet (A B : Set Ω) : Set (ProbabilityMeasure Ω) := {P | 0 < depFunc P A B}
theorem posDepSet_def (A B : Set Ω) : posDepSet A B = {P | 0 < depFunc P A B} := by rfl
@[simp, grind =] theorem mem_posDepSet_iff {A B : Set Ω} {P : ProbabilityMeasure Ω} :
    P ∈ posDepSet A B ↔ 0 < depFunc P A B := by rfl
/-- Set `Σ^-(A, B)` of probability measures on which `A` and `B` are negatively dependent. -/
def negDepSet (A B : Set Ω) : Set (ProbabilityMeasure Ω) := {P | depFunc P A B < 0}
theorem negDepSet_def (A B : Set Ω) : negDepSet A B = {P | depFunc P A B < 0} := by rfl
@[simp, grind =] theorem mem_negDepSet_iff {A B : Set Ω} {P : ProbabilityMeasure Ω} :
    P ∈ negDepSet A B ↔ depFunc P A B < 0 := by rfl

private lemma depFunc_eq_zero_of_measure_zero {P : ProbabilityMeasure Ω} {A B : Set Ω}
    (h0 : (P : Measure Ω) B = 0) : depFunc P A B = 0 := by
  simp [depFunc_apply, measureReal_def, h0, measure_mono_null inter_subset_right h0]
/-- Every measure in `negDepSet A B` automatically assigns nonzero measure to `B`. -/
theorem pos_measure_of_mem_negDepSet {A B : Set Ω} {P : ProbabilityMeasure Ω}
    (hP : P ∈ negDepSet A B) : (P : Measure Ω) B ≠ 0 := fun h0 ↦
  by linarith [mem_negDepSet_iff.mp hP, depFunc_eq_zero_of_measure_zero (A := A) h0]
/-- Every measure in `posDepSet A B` automatically assigns nonzero measure to `B`. -/
theorem pos_measure_of_mem_posDepSet {A B : Set Ω} {P : ProbabilityMeasure Ω}
    (hP : P ∈ posDepSet A B) : (P : Measure Ω) B ≠ 0 := fun h0 ↦
  by linarith [mem_posDepSet_iff.mp hP, depFunc_eq_zero_of_measure_zero (A := A) h0]
/-- Strict negative dependence `P ∈ negDepSet A B` implies `P(A | B) < P(A)`. -/
theorem cond_measureReal_lt_of_mem_negDepSet {A B : Set Ω} (hB : MeasurableSet B)
    {P : ProbabilityMeasure Ω} (hP : P ∈ negDepSet A B) :
    ((P : Measure Ω)[|B]).real A < (P : Measure Ω).real A := by
  rw [cond_measureReal_eq_div P hB A, div_lt_iff₀ (show 0 < (P : Measure Ω).real B from
    ENNReal.toReal_pos (pos_measure_of_mem_negDepSet hP) (measure_ne_top _ _))]
  linarith [mem_negDepSet_iff.mp hP, depFunc_apply P A B]
/-- Strict positive dependence `P ∈ posDepSet A B` implies `P(A) < P(A | B)`. -/
theorem lt_cond_measureReal_of_mem_posDepSet {A B : Set Ω} (hB : MeasurableSet B)
    {P : ProbabilityMeasure Ω} (hP : P ∈ posDepSet A B) :
    (P : Measure Ω).real A < ((P : Measure Ω)[|B]).real A := by
  rw [cond_measureReal_eq_div P hB A, lt_div_iff₀ (show 0 < (P : Measure Ω).real B from
    ENNReal.toReal_pos (pos_measure_of_mem_posDepSet hP) (measure_ne_top _ _))]
  linarith [mem_posDepSet_iff.mp hP, depFunc_apply P A B]

/-- Single-step Bayesian update of `𝓟` by `E`, retaining all non-null conditioned measures. -/
noncomputable def bayesStepUpdate (𝓟 : Set (ProbabilityMeasure Ω)) (E : Set Ω) :
    Set (ProbabilityMeasure Ω) := {Q : ProbabilityMeasure Ω |
  ∃ P ∈ 𝓟, (P : Measure Ω) E ≠ 0 ∧ (Q : Measure Ω) = (P : Measure Ω)[|E]}
theorem bayesStepUpdate_def (𝓟 : Set (ProbabilityMeasure Ω)) (E : Set Ω) :
    bayesStepUpdate 𝓟 E = {Q : ProbabilityMeasure Ω |
      ∃ P ∈ 𝓟, (P : Measure Ω) E ≠ 0 ∧ (Q : Measure Ω) = (P : Measure Ω)[|E]} := by rfl
@[simp, grind =] theorem mem_bayesStepUpdate_iff {𝓟 : Set (ProbabilityMeasure Ω)} {E : Set Ω}
    {Q : ProbabilityMeasure Ω} : Q ∈ bayesStepUpdate 𝓟 E ↔
      ∃ P ∈ 𝓟, (P : Measure Ω) E ≠ 0 ∧ (Q : Measure Ω) = (P : Measure Ω)[|E] := by rfl
/-- Conditioning `P ∈ 𝓟` on a non-null event `E` yields an element of `bayesStepUpdate 𝓟 E`. -/
theorem cond_mem_bayesStepUpdate {𝓟 : Set (ProbabilityMeasure Ω)} {P : ProbabilityMeasure Ω}
    (hP : P ∈ 𝓟) {E : Set Ω} (hE : (P : Measure Ω) E ≠ 0) :
    ⟨(P : Measure Ω)[|E], ProbabilityTheory.cond_isProbabilityMeasure hE⟩ ∈
      bayesStepUpdate 𝓟 E := ⟨P, hP, hE, rfl⟩
/-- Updating a credal set by `Set.univ` leaves it unchanged. -/
@[simp] theorem bayesStepUpdate_univ (𝓟 : Set (ProbabilityMeasure Ω)) :
    bayesStepUpdate 𝓟 univ = 𝓟 := by
  ext Q; simp only [mem_bayesStepUpdate_iff]; exact ⟨fun ⟨P, hP, _, hQ⟩ ↦ by
    rw [ProbabilityTheory.cond_univ] at hQ; exact Subtype.ext hQ ▸ hP,
    fun hQ ↦ ⟨Q, hQ, by simp, (ProbabilityTheory.cond_univ _).symm⟩⟩
/-- Sequential two-step Bayesian updating on measurable `E, F` equals updating on `E ∩ F`. -/
theorem bayesStepUpdate_bayesStepUpdate (𝓟 : Set (ProbabilityMeasure Ω)) {E F : Set Ω}
    (hE : MeasurableSet E) (hF : MeasurableSet F) :
    bayesStepUpdate (bayesStepUpdate 𝓟 E) F = bayesStepUpdate 𝓟 (E ∩ F) := by
  ext Q; simp only [mem_bayesStepUpdate_iff]
  refine ⟨fun ⟨_, ⟨P, hP, _, hR⟩, hRF, hQ⟩ ↦ ⟨P, hP, fun h0 ↦ hRF (by
      rw [hR, ProbabilityTheory.cond_apply hE, h0, mul_zero]),
      by rw [hQ, hR, ProbabilityTheory.cond_cond_eq_cond_inter hE hF]⟩, fun ⟨P, hP, hEF, hQ⟩ ↦ ?_⟩
  have hPE : (P : Measure Ω) E ≠ 0 := fun h0 ↦ hEF (measure_mono_null inter_subset_left h0)
  exact ⟨⟨_, ProbabilityTheory.cond_isProbabilityMeasure hPE⟩, ⟨P, hP, hPE, rfl⟩, by
    dsimp; rw [ProbabilityTheory.cond_apply hE]
    exact mul_ne_zero (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _)) hEF,
    by dsimp; rw [ProbabilityTheory.cond_cond_eq_cond_inter hE hF, hQ]⟩

private lemma measureSet_bayesStepUpdate {𝓟 : Set (ProbabilityMeasure Ω)} {E : Set Ω}
    (hE : ∀ P ∈ 𝓟, (P : Measure Ω) E ≠ 0) :
    measureSet (bayesStepUpdate 𝓟 E) = bayesCondSet 𝓟 E := Set.ext fun μ ↦ by
  simp only [mem_measureSet_iff, mem_bayesStepUpdate_iff, mem_bayesCondSet_iff]
  exact ⟨fun ⟨_, ⟨P, hP, _, hQ⟩, hμ⟩ ↦ ⟨P, hP, hμ ▸ hQ.symm⟩, fun ⟨P, hP, hμ⟩ ↦
    ⟨⟨_, ProbabilityTheory.cond_isProbabilityMeasure (hE P hP)⟩, ⟨P, hP, hE P hP, rfl⟩, hμ⟩⟩
/-- `credalLowerProb (bayesStepUpdate 𝓟 E) A = bayesLowerProb 𝓟 A E` when `E` is non-null. -/
theorem credalLowerProb_bayesStepUpdate {𝓟 : Set (ProbabilityMeasure Ω)} {E : Set Ω}
    (hE : ∀ P ∈ 𝓟, (P : Measure Ω) E ≠ 0) (A : Set Ω) :
    credalLowerProb (bayesStepUpdate 𝓟 E) A = bayesLowerProb 𝓟 A E := by
  rw [credalLowerProb_def, measureSet_bayesStepUpdate hE, bayesLowerProb_def]
/-- `credalUpperProb (bayesStepUpdate 𝓟 E) A = bayesUpperProb 𝓟 A E` when `E` is non-null. -/
theorem credalUpperProb_bayesStepUpdate {𝓟 : Set (ProbabilityMeasure Ω)} {E : Set Ω}
    (hE : ∀ P ∈ 𝓟, (P : Measure Ω) E ≠ 0) (A : Set Ω) :
    credalUpperProb (bayesStepUpdate 𝓟 E) A = bayesUpperProb 𝓟 A E := by
  rw [credalUpperProb_def, measureSet_bayesStepUpdate hE, bayesUpperProb_def]

/-- Iterative `t`-step Bayesian update `𝓟_{E_0 ... E_{t-1}}` of a credal set `𝓟`. -/
noncomputable def seqBayesUpdate (𝓟 : Set (ProbabilityMeasure Ω)) (E : ℕ → Set Ω) :
    ℕ → Set (ProbabilityMeasure Ω)
  | 0 => 𝓟 | t + 1 => bayesStepUpdate (seqBayesUpdate 𝓟 E t) (E t)
@[simp, grind =] theorem seqBayesUpdate_zero (𝓟 : Set (ProbabilityMeasure Ω)) (E : ℕ → Set Ω) :
    seqBayesUpdate 𝓟 E 0 = 𝓟 := by rfl
@[simp, grind =] theorem seqBayesUpdate_succ (𝓟 : Set (ProbabilityMeasure Ω)) (E : ℕ → Set Ω)
    (t : ℕ) : seqBayesUpdate 𝓟 E (t + 1) = bayesStepUpdate (seqBayesUpdate 𝓟 E t) (E t) := by rfl
/-- Splitting `m + k` sequential Bayesian updates at `m`. -/
theorem seqBayesUpdate_add (𝓟 : Set (ProbabilityMeasure Ω)) (E : ℕ → Set Ω) (m k : ℕ) :
    seqBayesUpdate 𝓟 E (m + k) = seqBayesUpdate (seqBayesUpdate 𝓟 E m) (fun s ↦ E (m + s)) k := by
  induction k with | zero => rfl | succ k ih => rw [← add_assoc, seqBayesUpdate_succ, ih]; rfl
/-- Sequential `t`-step Bayesian updating equals conditioning on `⋂ s ∈ Finset.range t, E s`. -/
theorem seqBayesUpdate_eq_bayesStepUpdate_iInter (𝓟 : Set (ProbabilityMeasure Ω))
    {E : ℕ → Set Ω} {t : ℕ} (hEm : ∀ s < t, MeasurableSet (E s)) :
    seqBayesUpdate 𝓟 E t = bayesStepUpdate 𝓟 (⋂ s ∈ Finset.range t, E s) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [seqBayesUpdate_succ, ih fun s hs ↦ hEm s (Nat.lt_succ_of_lt hs),
      bayesStepUpdate_bayesStepUpdate _ (Finset.measurableSet_biInter _ fun s hs ↦
        hEm s (Nat.lt_succ_of_lt (Finset.mem_range.mp hs))) (hEm t (Nat.lt_succ_self t)),
      show (⋂ s ∈ Finset.range t, E s) ∩ E t = ⋂ s ∈ Finset.range (t + 1), E s from by
        ext ω; simp only [mem_inter_iff, mem_iInter, Finset.mem_range]
        exact ⟨fun ⟨h₁, h₂⟩ s hs ↦ (Nat.lt_succ_iff_lt_or_eq.mp hs).elim (h₁ s) (· ▸ h₂),
          fun h ↦ ⟨fun s hs ↦ h s (Nat.lt_succ_of_lt hs), h t (Nat.lt_succ_self t)⟩⟩]

omit [MeasurableSpace Ω] in
private lemma biInter_range_sub_eq_Ico (E : ℕ → Set Ω) {m t : ℕ} (hm : m ≤ t) :
    (⋂ s ∈ Finset.range (t - m), E (m + s)) = ⋂ s ∈ Finset.Ico m t, E s := by
  ext ω; simp only [mem_iInter, Finset.mem_range, Finset.mem_Ico]
  exact ⟨fun h s ⟨hms, _⟩ ↦ by simpa [Nat.add_sub_of_le hms] using h (s - m) (by omega),
    fun h s _ ↦ h (m + s) ⟨Nat.le_add_right m s, by omega⟩⟩
omit [MeasurableSpace Ω] in
private lemma biInter_Ico_inter_range (E : ℕ → Set Ω) {m t : ℕ} (hm : m ≤ t) :
    (⋂ s ∈ Finset.Ico m t, E s) ∩ (⋂ s ∈ Finset.range m, E s) = ⋂ s ∈ Finset.range t, E s := by
  ext ω; simp only [mem_inter_iff, mem_iInter, Finset.mem_Ico, Finset.mem_range]
  exact ⟨fun ⟨h₁, h₂⟩ s hst ↦ if hms : m ≤ s then h₁ s ⟨hms, hst⟩ else h₂ s (by omega),
    fun h ↦ ⟨fun s ⟨_, hst⟩ ↦ h s hst, fun s hsm ↦ h s (by omega)⟩⟩

private lemma forgetting_core {𝓟 : Set (ProbabilityMeasure Ω)} (A : Set Ω) {F : Set Ω}
    (hF : MeasurableSet F) (hlow : (lowerAttainers 𝓟 A ∩ negDepSet A F).Nonempty)
    (hup : (upperAttainers 𝓟 A ∩ posDepSet A F).Nonempty) {L U : Set Ω → ℝ}
    (hLP : ∀ P ∈ 𝓟, (P : Measure Ω) F ≠ 0 → L A ≤ ((P : Measure Ω)[|F]).real A)
    (hUQ : ∀ Q ∈ 𝓟, (Q : Measure Ω) F ≠ 0 → ((Q : Measure Ω)[|F]).real A ≤ U A) :
    StrictDilatesCredal 𝓟 L U A ∧
      StrictConstricts L U (credalLowerProb 𝓟) (credalUpperProb 𝓟) A := by
  obtain ⟨P, hP, hPn⟩ := hlow; obtain ⟨Q, hQ, hQp⟩ := hup
  have h1 := (hLP P (mem_lowerAttainers_iff.mp hP).1 (pos_measure_of_mem_negDepSet hPn)).trans_lt
    ((cond_measureReal_lt_of_mem_negDepSet hF hPn).trans_eq (mem_lowerAttainers_iff.mp hP).2)
  have h2 := (mem_upperAttainers_iff.mp hQ).2.symm.trans_lt ((lt_cond_measureReal_of_mem_posDepSet
    hF hQp).trans_le (hUQ Q (mem_upperAttainers_iff.mp hQ).1 (pos_measure_of_mem_posDepSet hQp)))
  exact ⟨strictDilatesCredal_iff.mpr ⟨h1, h2⟩, strictConstricts_iff.mpr ⟨h1, h2⟩⟩

/-- **Single-step forgetting dilation and constriction for generalized Bayes' updating**. -/
theorem bayes_forgetting_strictConstricts {𝓟 : Set (ProbabilityMeasure Ω)} (A : Set Ω)
    {F : Set Ω} (hF : MeasurableSet F) (hlow : (lowerAttainers 𝓟 A ∩ negDepSet A F).Nonempty)
    (hup : (upperAttainers 𝓟 A ∩ posDepSet A F).Nonempty) :
    StrictDilatesCredal 𝓟 (fun B ↦ bayesLowerProb 𝓟 B F) (fun B ↦ bayesUpperProb 𝓟 B F) A ∧
      StrictConstricts (fun B ↦ bayesLowerProb 𝓟 B F) (fun B ↦ bayesUpperProb 𝓟 B F)
        (credalLowerProb 𝓟) (credalUpperProb 𝓟) A :=
  forgetting_core A hF hlow hup (fun _ hP _ ↦ bayesLowerProb_le_cond_of_mem hP A F)
    fun _ hQ _ ↦ cond_le_bayesUpperProb_of_mem hQ A F

/-- **Single-step forgetting dilation and constriction for `bayesStepUpdate`**. -/
theorem bayesStepUpdate_forgetting_strictConstricts {𝓟 : Set (ProbabilityMeasure Ω)} (A : Set Ω)
    {F : Set Ω} (hF : MeasurableSet F) (hlow : (lowerAttainers 𝓟 A ∩ negDepSet A F).Nonempty)
    (hup : (upperAttainers 𝓟 A ∩ posDepSet A F).Nonempty) :
    StrictDilatesCredal 𝓟 (credalLowerProb (bayesStepUpdate 𝓟 F))
        (credalUpperProb (bayesStepUpdate 𝓟 F)) A ∧
      StrictConstricts (credalLowerProb (bayesStepUpdate 𝓟 F))
        (credalUpperProb (bayesStepUpdate 𝓟 F)) (credalLowerProb 𝓟) (credalUpperProb 𝓟) A :=
  forgetting_core A hF hlow hup
    (fun _ hP hPF ↦ credalLowerProb_le_of_mem (cond_mem_bayesStepUpdate hP hPF) A)
    fun _ hQ hQF ↦ le_credalUpperProb_of_mem (cond_mem_bayesStepUpdate hQ hQF) A

private lemma forgetting_of_eq_step {𝓟₀ 𝓟₁ : Set (ProbabilityMeasure Ω)} {A F : Set Ω}
    (hFm : MeasurableSet F) (hsub : 𝓟₁ = bayesStepUpdate 𝓟₀ F)
    (hlow : (lowerAttainers 𝓟₀ A ∩ negDepSet A F).Nonempty)
    (hup : (upperAttainers 𝓟₀ A ∩ posDepSet A F).Nonempty) : StrictDilatesCredal 𝓟₀
      (credalLowerProb 𝓟₁) (credalUpperProb 𝓟₁) A ∧ StrictConstricts (credalLowerProb 𝓟₁)
      (credalUpperProb 𝓟₁) (credalLowerProb 𝓟₀) (credalUpperProb 𝓟₀) A ∧ StrictConstricts
      (fun B ↦ bayesLowerProb 𝓟₀ B F) (fun B ↦ bayesUpperProb 𝓟₀ B F)
      (credalLowerProb 𝓟₀) (credalUpperProb 𝓟₀) A := by
  subst hsub; have h := bayesStepUpdate_forgetting_strictConstricts A hFm hlow hup
  exact ⟨h.1, h.2, (bayes_forgetting_strictConstricts A hFm hlow hup).2⟩

/-- **Tail intentional forgetting under generalized Bayes' updating**. -/
theorem thm_suff_cond_contr_bayes (𝓟 : Set (ProbabilityMeasure Ω)) {E : ℕ → Set Ω} {k t : ℕ}
    (hkt : k ≤ t) (hEm : ∀ s < t, MeasurableSet (E s)) (A : Set Ω)
    (hlow : (lowerAttainers (seqBayesUpdate 𝓟 E (t - k)) A ∩
      negDepSet A (⋂ s ∈ Finset.Ico (t - k) t, E s)).Nonempty)
    (hup : (upperAttainers (seqBayesUpdate 𝓟 E (t - k)) A ∩
      posDepSet A (⋂ s ∈ Finset.Ico (t - k) t, E s)).Nonempty) :
    StrictDilatesCredal (seqBayesUpdate 𝓟 E (t - k)) (credalLowerProb (seqBayesUpdate 𝓟 E t))
        (credalUpperProb (seqBayesUpdate 𝓟 E t)) A ∧
      StrictConstricts (credalLowerProb (seqBayesUpdate 𝓟 E t))
        (credalUpperProb (seqBayesUpdate 𝓟 E t)) (credalLowerProb (seqBayesUpdate 𝓟 E (t - k)))
        (credalUpperProb (seqBayesUpdate 𝓟 E (t - k))) A ∧
      StrictConstricts
        (fun B ↦ bayesLowerProb (seqBayesUpdate 𝓟 E (t - k)) B (⋂ s ∈ Finset.Ico (t - k) t, E s))
        (fun B ↦ bayesUpperProb (seqBayesUpdate 𝓟 E (t - k)) B (⋂ s ∈ Finset.Ico (t - k) t, E s))
        (credalLowerProb (seqBayesUpdate 𝓟 E (t - k)))
        (credalUpperProb (seqBayesUpdate 𝓟 E (t - k))) A :=
  forgetting_of_eq_step (Finset.measurableSet_biInter _ fun s hs ↦ hEm s (Finset.mem_Ico.mp hs).2)
    (by conv_lhs => rw [show t = (t - k) + (t - (t - k)) by omega]
        rw [seqBayesUpdate_add, seqBayesUpdate_eq_bayesStepUpdate_iInter _ fun s hs ↦
          hEm ((t - k) + s) (by omega), biInter_range_sub_eq_Ico E (Nat.sub_le t k)]) hlow hup

/-- **Prefix intentional forgetting under generalized Bayes' updating**. -/
theorem cor_suff_cond_contr_bayes (𝓟 : Set (ProbabilityMeasure Ω)) {E : ℕ → Set Ω} {m t : ℕ}
    (hmt : m ≤ t) (hEm : ∀ s < t, MeasurableSet (E s)) (A : Set Ω)
    (hlow : (lowerAttainers (seqBayesUpdate 𝓟 (fun s ↦ E (m + s)) (t - m)) A ∩
      negDepSet A (⋂ s ∈ Finset.range m, E s)).Nonempty)
    (hup : (upperAttainers (seqBayesUpdate 𝓟 (fun s ↦ E (m + s)) (t - m)) A ∩
      posDepSet A (⋂ s ∈ Finset.range m, E s)).Nonempty) :
    StrictDilatesCredal (seqBayesUpdate 𝓟 (fun s ↦ E (m + s)) (t - m))
        (credalLowerProb (seqBayesUpdate 𝓟 E t)) (credalUpperProb (seqBayesUpdate 𝓟 E t)) A ∧
      StrictConstricts (credalLowerProb (seqBayesUpdate 𝓟 E t))
        (credalUpperProb (seqBayesUpdate 𝓟 E t))
        (credalLowerProb (seqBayesUpdate 𝓟 (fun s ↦ E (m + s)) (t - m)))
        (credalUpperProb (seqBayesUpdate 𝓟 (fun s ↦ E (m + s)) (t - m))) A ∧
      StrictConstricts (fun B ↦ bayesLowerProb (seqBayesUpdate 𝓟 (fun s ↦ E (m + s)) (t - m)) B
          (⋂ s ∈ Finset.range m, E s))
        (fun B ↦ bayesUpperProb (seqBayesUpdate 𝓟 (fun s ↦ E (m + s)) (t - m)) B
          (⋂ s ∈ Finset.range m, E s))
        (credalLowerProb (seqBayesUpdate 𝓟 (fun s ↦ E (m + s)) (t - m)))
        (credalUpperProb (seqBayesUpdate 𝓟 (fun s ↦ E (m + s)) (t - m))) A :=
  forgetting_of_eq_step (Finset.measurableSet_biInter _ fun s hs ↦
      hEm s ((Finset.mem_range.mp hs).trans_le hmt))
    (by rw [seqBayesUpdate_eq_bayesStepUpdate_iInter 𝓟 hEm,
          seqBayesUpdate_eq_bayesStepUpdate_iInter 𝓟 fun s hs ↦ hEm (m + s) (by omega),
          biInter_range_sub_eq_Ico E hmt, bayesStepUpdate_bayesStepUpdate 𝓟
            (Finset.measurableSet_biInter _ fun s hs ↦ hEm s (Finset.mem_Ico.mp hs).2)
            (Finset.measurableSet_biInter _ fun s hs ↦
              hEm s ((Finset.mem_range.mp hs).trans_le hmt)), biInter_Ico_inter_range E hmt])
    hlow hup
end IntentionalForgetting

/-! ### 3. Closedness of finite convex hulls and geometric-rule erratum counterexamples -/

section GeometricErrata

private lemma eq_of_forall_measureReal {Ω : Type*} [MeasurableSpace Ω]
    {P Q : ProbabilityMeasure Ω} (h : ∀ A, (P : Measure Ω).real A = (Q : Measure Ω).real A) :
    P = Q :=
  ProbabilityMeasure.eq_of_forall_toMeasure_apply_eq P Q fun A _ ↦ by
    simpa [measureReal_def, ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
      (measure_ne_top _ _)] using h A

/-- For finite `S`, `probValues (credalConvexHull S) B` is closed in `ℝ`. -/
theorem isClosed_probValues_credalConvexHull_of_finite {Ω : Type*} [MeasurableSpace Ω]
    {S : Set (ProbabilityMeasure Ω)} (hS : S.Finite) (B : Set Ω) :
    IsClosed (probValues (credalConvexHull S) B) := by
  rw [probValues_credalConvexHull, probValues_def]
  exact ((hS.image fun P : ProbabilityMeasure Ω ↦ (P : Measure Ω).real B).isCompact_convexHull
    ℝ).isClosed

/-- `credalConvexHull` is idempotent, hence closed under finite convex combinations. -/
theorem credalConvexHull_idem {Ω : Type*} [MeasurableSpace Ω] (𝓟 : Set (ProbabilityMeasure Ω)) :
    credalConvexHull (credalConvexHull 𝓟) = credalConvexHull 𝓟 := by
  classical
  refine Subset.antisymm ?_ (subset_credalConvexHull _)
  rintro Q hQ; rcases mem_credalConvexHull_iff.mp hQ with ⟨s, w, hw₀, hw₁, hs, rfl⟩
  choose sR wR hwR₀ hwR₁ hsR hReq using fun R : s ↦ mem_credalConvexHull_iff.mp (hs R.2)
  let T := Finset.univ.sigma sR; let v := fun x : Σ R : s, _ ↦ w x.1 * wR x.1 x.2
  have hv₀ : ∀ x ∈ T, 0 ≤ v x := fun x hx ↦
    mul_nonneg (hw₀ x.1 x.1.2) (hwR₀ x.1 x.2 (Finset.mem_sigma.mp hx).2)
  have hv₁ : ∑ x ∈ T, v x = 1 := by
    rw [Finset.sum_sigma]; simp_rw [v, ← Finset.mul_sum, hwR₁, mul_one, Finset.sum_coe_sort, hw₁]
  refine (eq_of_forall_measureReal (P := convexCombProbMeasure s w hw₀ hw₁ id)
      (Q := convexCombProbMeasure T v hv₀ hv₁ Sigma.snd) fun A ↦ ?_) ▸
    convexCombProbMeasure_mem_credalConvexHull hv₀ hv₁ fun x hx ↦
      hsR x.1 (Finset.mem_sigma.mp hx).2
  rw [convexCombProbMeasure_real_apply, convexCombProbMeasure_real_apply, Finset.sum_sigma]
  simp only [id_eq]; rw [← Finset.sum_coe_sort s fun R ↦ w R * (R : Measure Ω).real A]
  exact Finset.sum_congr rfl fun R _ ↦ by
    simp only [hReq R, convexCombProbMeasure_real_apply, id_eq, Finset.mul_sum, mul_assoc, v]

/-- `credalConvexHull {P, Q}` is weakly compact and hence closed in `ProbabilityMeasure Ω`. -/
theorem isClosed_credalConvexHull_pair {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]
    [HasOuterApproxClosed Ω] [BorelSpace Ω] (P Q : ProbabilityMeasure Ω) :
    IsClosed (credalConvexHull {P, Q}) := by
  classical
  let g : Icc (0 : ℝ) 1 → ProbabilityMeasure Ω := fun t ↦
    convexCombProbMeasure {false, true} (fun b ↦ if b then t.1 else 1 - t.1)
      (fun b _ ↦ by cases b <;> [exact sub_nonneg.mpr t.2.2; exact t.2.1])
      (by rw [Finset.sum_pair (by decide)]; simp) fun b ↦ if b then Q else P
  have hr : range g = credalConvexHull {P, Q} := by
    ext R; refine ⟨fun ⟨t, ht⟩ ↦ ht ▸ convexCombProbMeasure_mem_credalConvexHull _ _
        fun b _ ↦ by cases b <;> simp, fun hR ↦ ?_⟩
    rcases mem_credalConvexHull_iff.mp hR with ⟨s, w, hw₀, hw₁, hs, rfl⟩
    let b := ∑ M ∈ s, if M = P then 0 else w M
    refine ⟨⟨b, Finset.sum_nonneg fun M hM ↦ by split_ifs <;> [rfl; exact hw₀ M hM],
      hw₁ ▸ Finset.sum_le_sum fun M hM ↦ by split_ifs <;> [exact hw₀ M hM; exact le_rfl]⟩,
      eq_of_forall_measureReal fun A ↦ ?_⟩
    rw [convexCombProbMeasure_real_apply, Finset.sum_pair (by decide),
      convexCombProbMeasure_real_apply]; simp only [Bool.false_eq_true, ↓reduceIte, id_eq]
    rw [show 1 - b = ∑ M ∈ s, w M - b by rw [hw₁], ← Finset.sum_sub_distrib, Finset.sum_mul,
      Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun M hM ↦ ?_
    by_cases hQP : Q = P <;>
      rcases (by simpa using hs hM : M = P ∨ M = Q) with h | h <;> simp [h, hQP]
  have : CompactSpace (Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  rw [← hr]; refine IsCompact.isClosed (isCompact_range ?_)
  rw [ProbabilityMeasure.continuous_iff_forall_continuous_integral]; intro f
  convert (by fun_prop : Continuous fun t : Icc (0 : ℝ) 1 ↦
    (1 - t.1) * ∫ ω, f ω ∂↑P + t.1 * ∫ ω, f ω ∂↑Q) using 1; ext t
  have hm : (g t : Measure Ω) =
      ENNReal.ofReal (1 - t.1) • (P : Measure Ω) + ENNReal.ofReal t.1 • (Q : Measure Ω) := by
    ext S _; rw [convexCombProbMeasure_apply, Finset.sum_pair (by decide)]; simp
  rw [hm, integral_add_measure ((BoundedContinuousFunction.integrable _ f).smul_measure
    ENNReal.ofReal_ne_top) ((BoundedContinuousFunction.integrable _ f).smul_measure
    ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal (sub_nonneg.mpr t.2.2), ENNReal.toReal_ofReal t.2.1]; simp

private lemma credalLowerProb_pair {Ω : Type*} [MeasurableSpace Ω] (P Q : ProbabilityMeasure Ω)
    (A : Set Ω) : credalLowerProb (credalConvexHull {P, Q}) A =
      min ((P : Measure Ω).real A) ((Q : Measure Ω).real A) := by
  rw [credalLowerProb_credalConvexHull (insert_nonempty P {Q}),
    credalLowerProb_eq_sInf_probValues, probValues_def, image_pair, csInf_pair]
private lemma credalUpperProb_pair {Ω : Type*} [MeasurableSpace Ω] (P Q : ProbabilityMeasure Ω)
    (A : Set Ω) : credalUpperProb (credalConvexHull {P, Q}) A =
      max ((P : Measure Ω).real A) ((Q : Measure Ω).real A) := by
  rw [credalUpperProb_credalConvexHull (insert_nonempty P {Q}),
    credalUpperProb_eq_sSup_probValues, probValues_def, image_pair, csSup_pair]

private def boolA : Set (Bool × Bool) := {ω | ω.1 = true}
private def boolE (b : Bool) : Set (Bool × Bool) := {ω | ω.2 = b}
private noncomputable def diracProb (x : Bool × Bool) : ProbabilityMeasure (Bool × Bool) :=
  ⟨Measure.dirac x, inferInstance⟩
private noncomputable def fourPtWt (a b c d : ℝ) : Bool × Bool → ℝ
  | (true, true) => a | (true, false) => b | (false, true) => c | (false, false) => d
private noncomputable def fourPtMeasure (a b c d : ℝ)
    (hw : 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧ a + b + c + d = 1) :
    ProbabilityMeasure (Bool × Bool) :=
  convexCombProbMeasure Finset.univ (fourPtWt a b c d) (fun ⟨x, y⟩ _ ↦ by
      cases x <;> cases y <;> simp [fourPtWt, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1])
    (by rw [Fintype.sum_prod_type]; simp [fourPtWt]; linarith) diracProb
private lemma fourPtMeasure_evals (a b c d : ℝ)
    (hw : 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧ a + b + c + d = 1) : let P := fourPtMeasure a b c d hw
    (P : Measure _).real boolA = a + b ∧ (P : Measure _).real (boolE false) = b + d ∧
    (P : Measure _).real (boolE true) = a + c ∧ (P : Measure _).real (boolA ∩ boolE false) = b ∧
    (P : Measure _).real (boolAᶜ ∩ boolE false) = d ∧
    (P : Measure _).real (boolA ∩ boolE true) = a ∧
    (P : Measure _).real (boolAᶜ ∩ boolE true) = c := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [fourPtMeasure, convexCombProbMeasure_real_apply, Fintype.sum_prod_type]
     simp [diracProb, Measure.dirac_real_apply, boolA, boolE, fourPtWt])
private lemma boolPair_props (P Q : ProbabilityMeasure (Bool × Bool)) :
    (credalConvexHull {P, Q}).Nonempty ∧ IsClosed (credalConvexHull {P, Q}) ∧
      credalConvexHull (credalConvexHull {P, Q}) = credalConvexHull {P, Q} ∧
      (∀ B, IsClosed (probValues (credalConvexHull {P, Q}) B)) :=
  ⟨⟨P, subset_credalConvexHull _ (by simp)⟩, isClosed_credalConvexHull_pair P Q,
    credalConvexHull_idem _,
    fun B ↦ isClosed_probValues_credalConvexHull_of_finite (toFinite {P, Q}) B⟩
private lemma boolCore_props (P Q : ProbabilityMeasure (Bool × Bool)) :
    let 𝓜 := compatibleCore (credalLowerProb (credalConvexHull {P, Q}))
    𝓜.Nonempty ∧ IsClosed 𝓜 ∧ credalConvexHull 𝓜 = 𝓜 ∧
      compatibleCore (credalLowerProb 𝓜) = 𝓜 ∧ (∀ B, IsClosed (probValues 𝓜 B)) ∧
      (∀ B, credalLowerProb 𝓜 B = credalLowerProb (credalConvexHull {P, Q}) B) ∧
      (∀ B, credalUpperProb 𝓜 B = credalUpperProb (credalConvexHull {P, Q}) B) ∧
      P ∈ 𝓜 ∧ Q ∈ 𝓜 := by
  classical
  let 𝓟₀ := credalConvexHull {P, Q}
  let 𝓜 := compatibleCore (credalLowerProb 𝓟₀)
  have hsub : 𝓟₀ ⊆ 𝓜 := fun R hR ↦
    mem_compatibleCore_iff.mpr fun B _ ↦ credalLowerProb_le_of_mem hR B
  have hP0 : P ∈ 𝓟₀ := subset_credalConvexHull _ (by simp)
  have hQ0 : Q ∈ 𝓟₀ := subset_credalConvexHull _ (by simp)
  have h𝓟₀_ne : 𝓟₀.Nonempty := ⟨P, hP0⟩
  have h𝓜_ne : 𝓜.Nonempty := ⟨P, hsub hP0⟩
  have hL : ∀ B, credalLowerProb 𝓜 B = credalLowerProb 𝓟₀ B := fun B ↦ le_antisymm
    (by rw [credalLowerProb_eq_sInf_probValues, credalLowerProb_eq_sInf_probValues]
        refine csInf_le_csInf (bddBelow_probValues _ _) (probValues_nonempty.mpr h𝓟₀_ne) ?_
        rw [probValues_def, probValues_def]; exact Set.image_mono hsub)
    (le_credalLowerProb_compatibleCore h𝓜_ne MeasurableSet.of_discrete)
  have hU : ∀ B, credalUpperProb 𝓜 B = credalUpperProb 𝓟₀ B := fun B ↦ by
    rw [credalUpperProb_eq_conjugateCap_credalLowerProb h𝓜_ne MeasurableSet.of_discrete,
      credalUpperProb_eq_conjugateCap_credalLowerProb h𝓟₀_ne MeasurableSet.of_discrete,
      conjugateCap_apply, conjugateCap_apply, hL Bᶜ]
  have hcont : ∀ A : Set (Bool × Bool),
      Continuous (fun R : ProbabilityMeasure (Bool × Bool) ↦ (R : Measure (Bool × Bool)).real A) :=
    fun A ↦ by
      let f : BoundedContinuousFunction (Bool × Bool) ℝ :=
        BoundedContinuousFunction.ofNormedAddCommGroup (fun ω ↦ if ω ∈ A then (1 : ℝ) else 0)
          continuous_of_discreteTopology 1 (fun ω ↦ by split_ifs <;> norm_num)
      have h := (ProbabilityMeasure.continuous_iff_forall_continuous_integral
        (μs := (id : ProbabilityMeasure (Bool × Bool) → _))).mp continuous_id f
      convert h using 1
      ext R
      rw [← MeasureTheory.integral_indicator_one (μ := (R : Measure (Bool × Bool)))
        MeasurableSet.of_discrete]
      exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
        by_cases hω : ω ∈ A <;> simp [f, hω])
  have hclosed : IsClosed 𝓜 := by
    rw [show 𝓜 = ⋂ A : Set (Bool × Bool),
        {R : ProbabilityMeasure (Bool × Bool) |
          credalLowerProb 𝓟₀ A ≤ (R : Measure (Bool × Bool)).real A} from by
      ext R; simp [𝓜, MeasurableSet.of_discrete]]
    exact isClosed_iInter fun A ↦ isClosed_Ici.preimage (hcont A)
  have hcore : compatibleCore (credalLowerProb 𝓜) = 𝓜 := by
    ext R; simp only [mem_compatibleCore_iff, 𝓜]
    exact ⟨fun h B hB ↦ (hL B).symm ▸ h hB, fun h B hB ↦ (hL B) ▸ h hB⟩
  have hpv : ∀ B, IsClosed (probValues 𝓜 B) := fun B ↦ by
    have hcl0 : IsClosed (probValues 𝓟₀ B) := (boolPair_props P Q).2.2.2 B
    have hord : (probValues 𝓟₀ B).OrdConnected := (probValues_credalConvexHull {P, Q} B ▸
      convex_convexHull ℝ (probValues {P, Q} B)).ordConnected
    have heq : probValues 𝓜 B = Set.Icc (credalLowerProb 𝓟₀ B) (credalUpperProb 𝓟₀ B) := by
      apply Subset.antisymm
      · rw [probValues_def]; rintro _ ⟨R, hR, rfl⟩
        exact ⟨(hL B) ▸ credalLowerProb_le_of_mem hR B,
          (hU B) ▸ le_credalUpperProb_of_mem hR B⟩
      · intro r hr
        have hlo : credalLowerProb 𝓟₀ B ∈ probValues 𝓟₀ B := by
          rw [credalLowerProb_eq_sInf_probValues]
          exact hcl0.csInf_mem (probValues_nonempty.mpr h𝓟₀_ne) (bddBelow_probValues 𝓟₀ B)
        have hhi : credalUpperProb 𝓟₀ B ∈ probValues 𝓟₀ B := by
          rw [credalUpperProb_eq_sSup_probValues]
          exact hcl0.csSup_mem (probValues_nonempty.mpr h𝓟₀_ne) (bddAbove_probValues 𝓟₀ B)
        have hmem : r ∈ probValues 𝓟₀ B := hord.out hlo hhi hr
        rw [probValues_def] at hmem ⊢
        exact Set.image_mono hsub hmem
    rw [heq]; exact isClosed_Icc
  exact ⟨h𝓜_ne, hclosed, credalConvexHull_compatibleCore _, hcore, hpv, hL, hU,
    hsub hP0, hsub hQ0⟩
private lemma boolCore_nonnull {𝓟 : Set (ProbabilityMeasure (Bool × Bool))}
    (hLE : ∀ k, 0 < credalLowerProb 𝓟 (boolE k)) :
    ∀ R ∈ 𝓟, ∀ k, (R : Measure (Bool × Bool)) (boolE k) ≠ 0 := by
  intro R hR k h0; have h := credalLowerProb_le_of_mem hR (boolE k)
  rw [measureReal_def, h0, ENNReal.toReal_zero] at h; linarith [hLE k]
private lemma boolE_partition : MeasurableSet boolA ∧ (∀ k : Bool, MeasurableSet (boolE k)) ∧
    Pairwise (Disjoint on boolE) ∧ (⋃ k : Bool, boolE k) = univ :=
  ⟨.of_discrete, fun _ ↦ .of_discrete, fun _ _ h ↦ disjoint_left.mpr fun _ ha hb ↦
    h (ha.symm.trans hb), by ext; simp [boolE]⟩

/-- **Geometric-rule erratum counterexample to partition non-constriction** on `Bool × Bool`. -/
theorem geom_partition_strictConstricts_counterexample :
    ∃ (𝓟 : Set (ProbabilityMeasure (Bool × Bool))) (A : Set (Bool × Bool))
      (E : Bool → Set (Bool × Bool)), 𝓟.Nonempty ∧ IsClosed 𝓟 ∧ credalConvexHull 𝓟 = 𝓟 ∧
      compatibleCore (credalLowerProb 𝓟) = 𝓟 ∧ (∀ B, IsClosed (probValues 𝓟 B)) ∧
      MeasurableSet A ∧ (∀ k, MeasurableSet (E k)) ∧ Pairwise (Disjoint on E) ∧
      (⋃ k, E k) = univ ∧ (∀ k, 0 < credalLowerProb 𝓟 (E k)) ∧
      (∀ P ∈ 𝓟, ∀ k, (P : Measure (Bool × Bool)) (E k) ≠ 0) ∧
      credalLowerProb 𝓟 A = 2 / 10 ∧ credalUpperProb 𝓟 A = 7 / 10 ∧
      (∀ k, geomLowerProb 𝓟 A (E k) = 1 / 2 ∧ geomUpperProb 𝓟 A (E k) = 1 / 2) ∧
      credalLowerProb 𝓟 A < (⨅ k, geomLowerProb 𝓟 A (E k)) ∧
      (⨆ k, geomUpperProb 𝓟 A (E k)) < credalUpperProb 𝓟 A ∧
      (∀ k, StrictConstrictsCredal 𝓟 (fun B ↦ geomLowerProb 𝓟 B (E k))
        (fun B ↦ geomUpperProb 𝓟 B (E k)) A) := by
  let P := fourPtMeasure (1 / 10) (1 / 10) (7 / 10) (1 / 10) (by norm_num)
  let Q := fourPtMeasure (1 / 10) (6 / 10) (1 / 10) (2 / 10) (by norm_num)
  let 𝓟₀ := credalConvexHull {P, Q}
  let 𝓟 := compatibleCore (credalLowerProb 𝓟₀)
  obtain ⟨hne, hcl, hconv, hcore, hpv, hL, hU, _, _⟩ := boolCore_props P Q
  have hPv := fourPtMeasure_evals (1 / 10) (1 / 10) (7 / 10) (1 / 10) (by norm_num)
  have hQv := fourPtMeasure_evals (1 / 10) (6 / 10) (1 / 10) (2 / 10) (by norm_num)
  have hLU : credalLowerProb 𝓟 boolA = 2 / 10 ∧ credalUpperProb 𝓟 boolA = 7 / 10 := by
    rw [hL, hU, credalLowerProb_pair, credalUpperProb_pair, hPv.1, hQv.1]
    exact ⟨by norm_num, by norm_num⟩
  have hLE : ∀ k, credalLowerProb 𝓟 (boolE k) = 2 / 10 := by
    rintro (_ | _) <;> rw [hL, credalLowerProb_pair] <;>
      [rw [hPv.2.1, hQv.2.1]; rw [hPv.2.2.1, hQv.2.2.1]] <;> norm_num
  have hG : ∀ k, geomLowerProb 𝓟 boolA (boolE k) = 1 / 2 ∧
      geomUpperProb 𝓟 boolA (boolE k) = 1 / 2 := by
    rintro (_ | _) <;> rw [geomUpperProb_apply, geomLowerProb_apply, geomLowerProb_apply, hLE _,
      hL, hL, credalLowerProb_pair, credalLowerProb_pair] <;>
      [rw [hPv.2.2.2.1, hQv.2.2.2.1, hPv.2.2.2.2.1, hQv.2.2.2.2.1];
       rw [hPv.2.2.2.2.2.1, hQv.2.2.2.2.2.1, hPv.2.2.2.2.2.2, hQv.2.2.2.2.2.2]] <;> norm_num
  have hm := boolE_partition
  have hpos : ∀ k, 0 < credalLowerProb 𝓟 (boolE k) := fun k ↦ by rw [hLE k]; norm_num
  exact ⟨𝓟, boolA, boolE, hne, hcl, hconv, hcore, hpv, hm.1, hm.2.1, hm.2.2.1, hm.2.2.2,
    hpos, boolCore_nonnull hpos, hLU.1, hLU.2, hG,
    by simp_rw [fun k ↦ (hG k).1, ciInf_const, hLU.1]; norm_num,
    by simp_rw [fun k ↦ (hG k).2, ciSup_const, hLU.2]; norm_num,
    fun k ↦ by rw [strictConstrictsCredal_iff, (hG k).1, (hG k).2, hLU.1, hLU.2]; norm_num⟩

private noncomputable def fgP : ProbabilityMeasure (Bool × Bool) :=
  fourPtMeasure (15 / 100) (6 / 100) (5 / 100) (74 / 100) (by norm_num)
private noncomputable def fgQ : ProbabilityMeasure (Bool × Bool) :=
  fourPtMeasure (59 / 100) (21 / 100) (16 / 100) (4 / 100) (by norm_num)
private lemma fg_setup : let 𝓟 := credalConvexHull {fgP, fgQ}
    credalLowerProb 𝓟 boolA = 21 / 100 ∧ credalUpperProb 𝓟 boolA = 80 / 100 ∧
      credalLowerProb 𝓟 (boolE false) = 25 / 100 ∧
      geomLowerProb 𝓟 boolA (boolE false) = 24 / 100 ∧
      geomUpperProb 𝓟 boolA (boolE false) = 84 / 100 ∧
      fgP ∈ lowerAttainers 𝓟 boolA ∩ negDepSet boolA (boolE false) ∧
      fgQ ∈ upperAttainers 𝓟 boolA ∩ posDepSet boolA (boolE false) ∧
      ((fgP : Measure _)[|boolE false]).real boolA = 3 / 40 ∧
      ((fgQ : Measure _)[|boolE false]).real boolA = 21 / 25 := by
  have hPv := fourPtMeasure_evals (15 / 100) (6 / 100) (5 / 100) (74 / 100) (by norm_num)
  have hQv := fourPtMeasure_evals (59 / 100) (21 / 100) (16 / 100) (4 / 100) (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, ⟨mem_lowerAttainers_iff.mpr ⟨?_, ?_⟩, mem_negDepSet_iff.mpr ?_⟩,
    ⟨mem_upperAttainers_iff.mpr ⟨?_, ?_⟩, mem_posDepSet_iff.mpr ?_⟩, ?_, ?_⟩ <;>
    simp only [credalLowerProb_pair, credalUpperProb_pair, geomUpperProb_apply,
      geomLowerProb_apply, depFunc_apply, cond_measureReal_eq_div _ MeasurableSet.of_discrete,
      fgP, fgQ, hPv.1, hQv.1, hPv.2.1, hQv.2.1, hPv.2.2.2.1, hQv.2.2.2.1, hPv.2.2.2.2.1,
      hQv.2.2.2.2.1] <;>
    first | exact subset_credalConvexHull _ (by simp) | norm_num

/-- **Geometric-rule erratum counterexample to intentional forgetting** on `Bool × Bool`. -/
theorem geom_forgetting_counterexample :
    ∃ (𝓟 : Set (ProbabilityMeasure (Bool × Bool))) (A F : Set (Bool × Bool)),
      𝓟.Nonempty ∧ IsClosed 𝓟 ∧ credalConvexHull 𝓟 = 𝓟 ∧
      compatibleCore (credalLowerProb 𝓟) = 𝓟 ∧ (∀ B, IsClosed (probValues 𝓟 B)) ∧
      MeasurableSet A ∧ MeasurableSet F ∧ 0 < credalLowerProb 𝓟 F ∧
      (lowerAttainers 𝓟 A ∩ negDepSet A F).Nonempty ∧
      (upperAttainers 𝓟 A ∩ posDepSet A F).Nonempty ∧
      credalLowerProb 𝓟 A = 21 / 100 ∧ credalUpperProb 𝓟 A = 80 / 100 ∧
      geomLowerProb 𝓟 A F = 24 / 100 ∧ geomUpperProb 𝓟 A F = 84 / 100 ∧
      credalLowerProb 𝓟 A < geomLowerProb 𝓟 A F ∧ credalUpperProb 𝓟 A < geomUpperProb 𝓟 A F ∧
      ¬ StrictDilatesCredal 𝓟 (fun B ↦ geomLowerProb 𝓟 B F) (fun B ↦ geomUpperProb 𝓟 B F) A ∧
      ¬ WeakConstricts (fun B ↦ geomLowerProb 𝓟 B F)
        (fun B ↦ geomUpperProb 𝓟 B F) (credalLowerProb 𝓟) (credalUpperProb 𝓟) A := by
  obtain ⟨hLA, hUA, hLF, hGL, hGU, hPmem, hQmem, _, _⟩ := fg_setup
  obtain ⟨hne, hcl, hconv, hcore, hpv, hL, hU, hPm, hQm⟩ := boolCore_props fgP fgQ
  let 𝓟 := compatibleCore (credalLowerProb (credalConvexHull {fgP, fgQ}))
  have hLA' : credalLowerProb 𝓟 boolA = 21 / 100 := by rw [hL, hLA]
  have hUA' : credalUpperProb 𝓟 boolA = 80 / 100 := by rw [hU, hUA]
  have hGL' : geomLowerProb 𝓟 boolA (boolE false) = 24 / 100 := by
    rw [geomLowerProb_apply, hL, hL, ← geomLowerProb_apply, hGL]
  have hGU' : geomUpperProb 𝓟 boolA (boolE false) = 84 / 100 := by
    rw [geomUpperProb_apply, geomLowerProb_apply, hL, hL, ← geomLowerProb_apply,
      ← geomUpperProb_apply, hGU]
  have hPmem' : fgP ∈ lowerAttainers 𝓟 boolA ∩ negDepSet boolA (boolE false) :=
    ⟨mem_lowerAttainers_iff.mpr ⟨hPm, by
      rw [hLA', ← hLA]; exact (mem_lowerAttainers_iff.mp hPmem.1).2⟩, hPmem.2⟩
  have hQmem' : fgQ ∈ upperAttainers 𝓟 boolA ∩ posDepSet boolA (boolE false) :=
    ⟨mem_upperAttainers_iff.mpr ⟨hQm, by
      rw [hUA', ← hUA]; exact (mem_upperAttainers_iff.mp hQmem.1).2⟩, hQmem.2⟩
  exact ⟨𝓟, boolA, boolE false, hne, hcl, hconv, hcore, hpv, .of_discrete, .of_discrete,
    by rw [hL, hLF]; norm_num, ⟨fgP, hPmem'⟩, ⟨fgQ, hQmem'⟩, hLA', hUA', hGL', hGU',
    by rw [hLA', hGL']; norm_num, by rw [hUA', hGU']; norm_num,
    by rw [strictDilatesCredal_iff, hLA', hGL']; norm_num,
    by rw [weakConstricts_iff, hLA', hGL', hUA', hGU']; norm_num⟩

/-- **Non-vacuity witness for Bayesian intentional forgetting** on `Bool × Bool`. -/
theorem bayes_forgetting_nonvacuity_witness :
    ∃ (𝓟 : Set (ProbabilityMeasure (Bool × Bool))) (A F : Set (Bool × Bool))
      (E : ℕ → Set (Bool × Bool)), 𝓟.Nonempty ∧ IsClosed 𝓟 ∧ (∀ s < 2, MeasurableSet (E s)) ∧
      (lowerAttainers (seqBayesUpdate 𝓟 E 0) A ∩
        negDepSet A (⋂ s ∈ Finset.Ico 0 1, E s)).Nonempty ∧
      (upperAttainers (seqBayesUpdate 𝓟 E 0) A ∩
        posDepSet A (⋂ s ∈ Finset.Ico 0 1, E s)).Nonempty ∧
      StrictDilatesCredal 𝓟 (credalLowerProb (seqBayesUpdate 𝓟 E 1))
        (credalUpperProb (seqBayesUpdate 𝓟 E 1)) A ∧
      StrictConstricts (credalLowerProb (seqBayesUpdate 𝓟 E 1))
        (credalUpperProb (seqBayesUpdate 𝓟 E 1)) (credalLowerProb 𝓟) (credalUpperProb 𝓟) A ∧
      bayesLowerProb 𝓟 A F ≤ 3 / 40 ∧ 21 / 25 ≤ bayesUpperProb 𝓟 A F := by
  obtain ⟨_, _, _, _, _, hPmem, hQmem, hPcond, hQcond⟩ := fg_setup
  let 𝓟 := credalConvexHull {fgP, fgQ}; let E : ℕ → Set (Bool × Bool) := fun _ ↦ boolE false
  have hi : (⋂ s ∈ Finset.Ico 0 1, E s) = boolE false := by ext ω; simp [E]
  have h1 : (lowerAttainers (seqBayesUpdate 𝓟 E 0) boolA ∩
      negDepSet boolA (⋂ s ∈ Finset.Ico 0 1, E s)).Nonempty := hi ▸ ⟨fgP, hPmem⟩
  have h2 : (upperAttainers (seqBayesUpdate 𝓟 E 0) boolA ∩
      posDepSet boolA (⋂ s ∈ Finset.Ico 0 1, E s)).Nonempty := hi ▸ ⟨fgQ, hQmem⟩
  have hthm := thm_suff_cond_contr_bayes 𝓟 (le_refl 1) (fun _ _ ↦ .of_discrete) boolA h1 h2
  exact ⟨𝓟, boolA, boolE false, E, ⟨fgP, subset_credalConvexHull _ (by simp)⟩,
    isClosed_credalConvexHull_pair fgP fgQ, fun _ _ ↦ .of_discrete, h1, h2, hthm.1,
    hthm.2.1, hPcond ▸ bayesLowerProb_le_cond_of_mem (subset_credalConvexHull _ (by simp)) _ _,
    hQcond ▸ cond_le_bayesUpperProb_of_mem (subset_credalConvexHull _ (by simp)) _ _⟩

/-- **Non-vacuity witness for prefix Bayesian intentional forgetting (Corollary 1)** on
`Bool × Bool` with `m = 1` and `t = 2`. -/
theorem cor_suff_cond_contr_bayes_nonvacuity_witness :
    ∃ (𝓟 : Set (ProbabilityMeasure (Bool × Bool))) (A : Set (Bool × Bool))
      (E : ℕ → Set (Bool × Bool)), 𝓟.Nonempty ∧ IsClosed 𝓟 ∧ (∀ s < 2, MeasurableSet (E s)) ∧
      (lowerAttainers (seqBayesUpdate 𝓟 (fun s ↦ E (1 + s)) 1) A ∩
        negDepSet A (⋂ s ∈ Finset.range 1, E s)).Nonempty ∧
      (upperAttainers (seqBayesUpdate 𝓟 (fun s ↦ E (1 + s)) 1) A ∩
        posDepSet A (⋂ s ∈ Finset.range 1, E s)).Nonempty ∧
      StrictDilatesCredal (seqBayesUpdate 𝓟 (fun s ↦ E (1 + s)) 1)
        (credalLowerProb (seqBayesUpdate 𝓟 E 2)) (credalUpperProb (seqBayesUpdate 𝓟 E 2)) A ∧
      StrictConstricts (credalLowerProb (seqBayesUpdate 𝓟 E 2))
        (credalUpperProb (seqBayesUpdate 𝓟 E 2))
        (credalLowerProb (seqBayesUpdate 𝓟 (fun s ↦ E (1 + s)) 1))
        (credalUpperProb (seqBayesUpdate 𝓟 (fun s ↦ E (1 + s)) 1)) A ∧
      StrictConstricts (fun B ↦ bayesLowerProb (seqBayesUpdate 𝓟 (fun s ↦ E (1 + s)) 1) B
          (⋂ s ∈ Finset.range 1, E s))
        (fun B ↦ bayesUpperProb (seqBayesUpdate 𝓟 (fun s ↦ E (1 + s)) 1) B
          (⋂ s ∈ Finset.range 1, E s))
        (credalLowerProb (seqBayesUpdate 𝓟 (fun s ↦ E (1 + s)) 1))
        (credalUpperProb (seqBayesUpdate 𝓟 (fun s ↦ E (1 + s)) 1)) A := by
  obtain ⟨_, _, _, _, _, hPmem, hQmem, _, _⟩ := fg_setup
  let 𝓟 := credalConvexHull {fgP, fgQ}
  let E : ℕ → Set (Bool × Bool) := fun s ↦ if s = 0 then boolE false else univ
  have hr : (⋂ s ∈ Finset.range 1, E s) = boolE false := by ext ω; simp [E]
  have hs : seqBayesUpdate 𝓟 (fun s ↦ E (1 + s)) 1 = 𝓟 := by
    simp [seqBayesUpdate_succ, seqBayesUpdate_zero, E]
  have h1 : (lowerAttainers (seqBayesUpdate 𝓟 (fun s ↦ E (1 + s)) 1) boolA ∩
      negDepSet boolA (⋂ s ∈ Finset.range 1, E s)).Nonempty := by
    rw [hr, hs]; exact ⟨fgP, hPmem⟩
  have h2 : (upperAttainers (seqBayesUpdate 𝓟 (fun s ↦ E (1 + s)) 1) boolA ∩
      posDepSet boolA (⋂ s ∈ Finset.range 1, E s)).Nonempty := by
    rw [hr, hs]; exact ⟨fgQ, hQmem⟩
  have hcor := cor_suff_cond_contr_bayes 𝓟 (by decide : 1 ≤ 2) (fun _ _ ↦ .of_discrete) boolA h1 h2
  exact ⟨𝓟, boolA, E, ⟨fgP, subset_credalConvexHull _ (by simp)⟩,
    isClosed_credalConvexHull_pair fgP fgQ, fun _ _ ↦ .of_discrete, h1, h2, hcor⟩
end GeometricErrata

/-! ### 4. Levi-Neutrality and reverse conditioning -/

section WeakDilation
variable {Ω : Type*}

/-- **Weak dilation** of `A` from `(L, U)` to `(L', U')`. -/
def WeakDilates (L U L' U' : Set Ω → ℝ) (A : Set Ω) : Prop :=
  (L' A < L A ∧ U A ≤ U' A) ∨ (L' A ≤ L A ∧ U A < U' A)
theorem weakDilates_def (L U L' U' : Set Ω → ℝ) (A : Set Ω) : WeakDilates L U L' U' A =
    ((L' A < L A ∧ U A ≤ U' A) ∨ (L' A ≤ L A ∧ U A < U' A)) := by rfl
@[simp, grind =] theorem weakDilates_iff {L U L' U' : Set Ω → ℝ} {A : Set Ω} :
    WeakDilates L U L' U' A ↔ (L' A < L A ∧ U A ≤ U' A) ∨ (L' A ≤ L A ∧ U A < U' A) := by rfl
/-- Reversing `(L', U')` to `(L, U)` weakly constricts `A` iff `(L, U)` weakly dilates `A`. -/
theorem weakConstricts_swap_iff_weakDilates {L U L' U' : Set Ω → ℝ} {A : Set Ω} :
    WeakConstricts L' U' L U A ↔ WeakDilates L U L' U' A := by
  rw [weakConstricts_iff, weakDilates_iff]
end WeakDilation

section LeviNeutrality

variable {Ω ι : Type*} [MeasurableSpace Ω]

/-- If `K` does not rule out `H`, every `(P : Measure Ω)[|H]` is a probability measure. -/
theorem isProbabilityMeasure_cond_of_not_rulesOut {K : BeliefBody Ω} {H : Set Ω}
    (hH : ¬ K.rulesOut H) {P : ProbabilityMeasure Ω} (hP : P ∈ K.credal) :
    IsProbabilityMeasure ((P : Measure Ω)[|H]) :=
  ProbabilityTheory.cond_isProbabilityMeasure (BeliefBody.not_rulesOut_iff.mp hH P hP)
/-- If `K` does not rule out `H` and `K.credal` is nonempty, Bayes conditioning is normalized. -/
theorem bayes_wellDefined_of_not_rulesOut {K : BeliefBody Ω} (hne : K.credal.Nonempty)
    {H : Set Ω} (hH : ¬ K.rulesOut H) {A : Set Ω} (hA : MeasurableSet A) :
    bayesLowerProb K.credal univ H = 1 ∧
      bayesUpperProb K.credal A H = 1 - bayesLowerProb K.credal Aᶜ H :=
  ⟨bayesLowerProb_univ hne (BeliefBody.not_rulesOut_iff.mp hH),
    bayesUpperProb_eq_one_sub_bayesLowerProb_compl hne (BeliefBody.not_rulesOut_iff.mp hH) hA⟩
/-- If `K` rules out measurable `H`, some `P ∈ K.credal` makes `(P : Measure Ω)[|H] = 0`. -/
theorem cond_zero_of_rulesOut {K : BeliefBody Ω} {H : Set Ω} (hHm : MeasurableSet H)
    (hH : K.rulesOut H) : ∃ P ∈ K.credal,
      (P : Measure Ω)[|H] = 0 ∧ ¬ IsProbabilityMeasure ((P : Measure Ω)[|H]) := by
  rcases BeliefBody.rulesOut_iff.mp hH with ⟨P, hP, h0⟩
  have hc : (P : Measure Ω)[|H] = 0 := Measure.measure_univ_eq_zero.mp (by
    rw [ProbabilityTheory.cond_apply hHm, inter_univ, h0, mul_zero])
  exact ⟨P, hP, hc, fun h ↦ by simpa [hc] using h.measure_univ⟩

/-- Expanding belief body `K` by `E`: updates `K.credal` via `bayesStepUpdate` and inserts `E`. -/
noncomputable def BeliefBody.expand (K : BeliefBody Ω) (E : Set Ω) : BeliefBody Ω :=
  ⟨bayesStepUpdate K.credal E, insert E K.fullBeliefs⟩
theorem BeliefBody.expand_def (K : BeliefBody Ω) (E : Set Ω) :
    K.expand E = ⟨bayesStepUpdate K.credal E, insert E K.fullBeliefs⟩ := by rfl
@[simp, grind =] theorem BeliefBody.expand_credal (K : BeliefBody Ω) (E : Set Ω) :
    (K.expand E).credal = bayesStepUpdate K.credal E := by rfl
@[simp, grind =] theorem BeliefBody.expand_fullBeliefs (K : BeliefBody Ω) (E : Set Ω) :
    (K.expand E).fullBeliefs = insert E K.fullBeliefs := by rfl
/-- When `K` does not rule out `E`, `K.expand E` matches `bayesLowerProb`/`bayesUpperProb`. -/
theorem credal_expand_eq_bayes_of_not_rulesOut {K : BeliefBody Ω} {E : Set Ω}
    (hE : ¬ K.rulesOut E) (A : Set Ω) :
    credalLowerProb (K.expand E).credal A = bayesLowerProb K.credal A E ∧
      credalUpperProb (K.expand E).credal A = bayesUpperProb K.credal A E :=
  ⟨credalLowerProb_bayesStepUpdate (BeliefBody.not_rulesOut_iff.mp hE) A,
    credalUpperProb_bayesStepUpdate (BeliefBody.not_rulesOut_iff.mp hE) A⟩

/-- Levi contraction of belief body `K` by `E` restoring `priorCredal`: sets `credal` to
`priorCredal` and erases `E` from `fullBeliefs`. -/
def BeliefBody.contract (K : BeliefBody Ω) (E : Set Ω)
    (priorCredal : Set (ProbabilityMeasure Ω)) : BeliefBody Ω :=
  ⟨priorCredal, K.fullBeliefs \ {E}⟩
/-- Definitional unfolding of `BeliefBody.contract`. -/
theorem BeliefBody.contract_def (K : BeliefBody Ω) (E : Set Ω)
    (priorCredal : Set (ProbabilityMeasure Ω)) :
    K.contract E priorCredal = ⟨priorCredal, K.fullBeliefs \ {E}⟩ := by rfl
@[simp, grind =] theorem BeliefBody.contract_credal (K : BeliefBody Ω) (E : Set Ω)
    (priorCredal : Set (ProbabilityMeasure Ω)) :
    (K.contract E priorCredal).credal = priorCredal := by rfl
@[simp, grind =] theorem BeliefBody.contract_fullBeliefs (K : BeliefBody Ω) (E : Set Ω)
    (priorCredal : Set (ProbabilityMeasure Ω)) :
    (K.contract E priorCredal).fullBeliefs = K.fullBeliefs \ {E} := by rfl
/-- Levi contraction after expansion by `E ∉ K.fullBeliefs` restores `K` (`𝒦_{t+2} = 𝒦_t`). -/
@[simp] theorem BeliefBody.contract_expand_eq_self (K : BeliefBody Ω) {E : Set Ω}
    (hE : E ∉ K.fullBeliefs) : (K.expand E).contract E K.credal = K := by
  ext <;> simp [hE]

/-- **Levi-neutral strict constriction**: reverse conditioning strictly constricts `A`. -/
def LeviNeutralConstricts (K : BeliefBody Ω) (L U : Set Ω → Set Ω → ℝ) (E A : Set Ω) : Prop :=
  StrictConstricts (fun B ↦ L B E) (fun B ↦ U B E) (credalLowerProb K.credal)
    (credalUpperProb K.credal) A
theorem leviNeutralConstricts_def (K : BeliefBody Ω) (L U : Set Ω → Set Ω → ℝ) (E A : Set Ω) :
    LeviNeutralConstricts K L U E A = StrictConstricts (fun B ↦ L B E) (fun B ↦ U B E)
      (credalLowerProb K.credal) (credalUpperProb K.credal) A := by rfl
@[simp, grind =] theorem leviNeutralConstricts_iff {K : BeliefBody Ω} {L U : Set Ω → Set Ω → ℝ}
    {E A : Set Ω} : LeviNeutralConstricts K L U E A ↔
      L A E < credalLowerProb K.credal A ∧ credalUpperProb K.credal A < U A E := by
  rw [leviNeutralConstricts_def, strictConstricts_iff]
/-- **Levi-neutral weak constriction**: reverse conditioning weakly constricts `A`. -/
def LeviNeutralWeakConstricts (K : BeliefBody Ω) (L U : Set Ω → Set Ω → ℝ) (E A : Set Ω) : Prop :=
  WeakConstricts (fun B ↦ L B E) (fun B ↦ U B E) (credalLowerProb K.credal)
    (credalUpperProb K.credal) A
theorem leviNeutralWeakConstricts_def (K : BeliefBody Ω) (L U : Set Ω → Set Ω → ℝ)
    (E A : Set Ω) : LeviNeutralWeakConstricts K L U E A = WeakConstricts (fun B ↦ L B E)
      (fun B ↦ U B E) (credalLowerProb K.credal) (credalUpperProb K.credal) A := by rfl
@[simp, grind =] theorem leviNeutralWeakConstricts_iff {K : BeliefBody Ω}
    {L U : Set Ω → Set Ω → ℝ} {E A : Set Ω} : LeviNeutralWeakConstricts K L U E A ↔
      (L A E < credalLowerProb K.credal A ∧ credalUpperProb K.credal A ≤ U A E) ∨
        (L A E ≤ credalLowerProb K.credal A ∧ credalUpperProb K.credal A < U A E) := by
  rw [leviNeutralWeakConstricts_def, weakConstricts_iff]
/-- **Partition Levi-neutral strict constriction**. -/
def LeviNeutralConstrictsPartition (K : BeliefBody Ω) (L U : Set Ω → Set Ω → ℝ) (E : ι → Set Ω)
    (A : Set Ω) : Prop := ∀ k : ι, LeviNeutralConstricts K L U (E k) A
theorem leviNeutralConstrictsPartition_def (K : BeliefBody Ω) (L U : Set Ω → Set Ω → ℝ)
    (E : ι → Set Ω) (A : Set Ω) : LeviNeutralConstrictsPartition K L U E A =
      ∀ k : ι, LeviNeutralConstricts K L U (E k) A := by rfl
@[simp, grind =] theorem leviNeutralConstrictsPartition_iff {K : BeliefBody Ω}
    {L U : Set Ω → Set Ω → ℝ} {E : ι → Set Ω} {A : Set Ω} :
    LeviNeutralConstrictsPartition K L U E A ↔ ∀ k : ι, L A (E k) < credalLowerProb K.credal A ∧
      credalUpperProb K.credal A < U A (E k) := by simp [leviNeutralConstrictsPartition_def]
/-- **Partition Levi-neutral weak constriction**. -/
def LeviNeutralWeakConstrictsPartition (K : BeliefBody Ω) (L U : Set Ω → Set Ω → ℝ)
    (E : ι → Set Ω) (A : Set Ω) : Prop := ∀ k : ι, LeviNeutralWeakConstricts K L U (E k) A
theorem leviNeutralWeakConstrictsPartition_def (K : BeliefBody Ω) (L U : Set Ω → Set Ω → ℝ)
    (E : ι → Set Ω) (A : Set Ω) : LeviNeutralWeakConstrictsPartition K L U E A =
      ∀ k : ι, LeviNeutralWeakConstricts K L U (E k) A := by rfl
@[simp, grind =] theorem leviNeutralWeakConstrictsPartition_iff {K : BeliefBody Ω}
    {L U : Set Ω → Set Ω → ℝ} {E : ι → Set Ω} {A : Set Ω} :
    LeviNeutralWeakConstrictsPartition K L U E A ↔ ∀ k : ι,
      (L A (E k) < credalLowerProb K.credal A ∧ credalUpperProb K.credal A ≤ U A (E k)) ∨
        (L A (E k) ≤ credalLowerProb K.credal A ∧ credalUpperProb K.credal A < U A (E k)) := by
  simp [leviNeutralWeakConstrictsPartition_def]

/-- Strict dilation upon conditioning by `E` implies Levi-neutral strict constriction of `A`. -/
theorem leviNeutrality_strictConstricts {K : BeliefBody Ω} {L U : Set Ω → Set Ω → ℝ}
    {E A : Set Ω} (hdil : StrictDilatesCredal K.credal (fun B ↦ L B E) (fun B ↦ U B E) A) :
    LeviNeutralConstricts K L U E A := by
  rw [leviNeutralConstricts_def, strictConstricts_swap_iff_strictDilates]
  rwa [strictDilatesCredal_def] at hdil
/-- Weak dilation upon conditioning by `E` implies Levi-neutral weak constriction of `A`. -/
theorem leviNeutrality_weakConstricts {K : BeliefBody Ω} {L U : Set Ω → Set Ω → ℝ} {E A : Set Ω}
    (hdil : WeakDilates (credalLowerProb K.credal) (credalUpperProb K.credal)
      (fun B ↦ L B E) (fun B ↦ U B E) A) : LeviNeutralWeakConstricts K L U E A := by
  rw [leviNeutralWeakConstricts_def, weakConstricts_swap_iff_weakDilates]; exact hdil
/-- Strict dilation across every cell implies partition Levi-neutral strict constriction. -/
theorem leviNeutrality_strictConstricts_partition {K : BeliefBody Ω} {L U : Set Ω → Set Ω → ℝ}
    {E : ι → Set Ω} {A : Set Ω}
    (hdil : ∀ k : ι, StrictDilatesCredal K.credal (fun B ↦ L B (E k)) (fun B ↦ U B (E k)) A) :
    LeviNeutralConstrictsPartition K L U E A := fun k ↦ leviNeutrality_strictConstricts (hdil k)
/-- Weak dilation across every cell implies partition Levi-neutral weak constriction. -/
theorem leviNeutrality_weakConstricts_partition {K : BeliefBody Ω} {L U : Set Ω → Set Ω → ℝ}
    {E : ι → Set Ω} {A : Set Ω}
    (hdil : ∀ k : ι, WeakDilates (credalLowerProb K.credal) (credalUpperProb K.credal)
      (fun B ↦ L B (E k)) (fun B ↦ U B (E k)) A) :
    LeviNeutralWeakConstrictsPartition K L U E A := fun k ↦ leviNeutrality_weakConstricts (hdil k)
/-- Under Bayesian forgetting dependence conditions, `(LN_B, E)` and `K.expand E` constrict. -/
theorem leviNeutrality_bayes_of_forgetting_conds {K : BeliefBody Ω} {E A : Set Ω}
    (hE : MeasurableSet E) (hlow : (lowerAttainers K.credal A ∩ negDepSet A E).Nonempty)
    (hup : (upperAttainers K.credal A ∩ posDepSet A E).Nonempty) :
    LeviNeutralConstricts K (bayesLowerProb K.credal) (bayesUpperProb K.credal) E A ∧
      StrictConstrictsCredal (K.expand E).credal (credalLowerProb K.credal)
        (credalUpperProb K.credal) A :=
  ⟨leviNeutrality_strictConstricts (bayes_forgetting_strictConstricts A hE hlow hup).1, by
    rw [strictConstrictsCredal_def]
    exact (bayesStepUpdate_forgetting_strictConstricts A hE hlow hup).2⟩

/-- **Concrete Bayes/Geometric dilation to Levi-neutral constriction witness** on
`Bool × Bool`. -/
theorem leviNeutrality_partition_witness :
    ∃ (K : BeliefBody (Bool × Bool)) (A : Set (Bool × Bool)) (E : Bool → Set (Bool × Bool)),
      K.credal.Nonempty ∧ IsClosed K.credal ∧ credalConvexHull K.credal = K.credal ∧
      MeasurableSet A ∧ (∀ k, MeasurableSet (E k)) ∧ Pairwise (Disjoint on E) ∧
      (⋃ k, E k) = univ ∧ (∀ k, ¬ K.rulesOut (E k)) ∧ credalLowerProb K.credal A = 2 / 5 ∧
      credalUpperProb K.credal A = 3 / 5 ∧
      LeviNeutralConstrictsPartition K (bayesLowerProb K.credal) (bayesUpperProb K.credal) E A ∧
      LeviNeutralConstrictsPartition K (geomLowerProb K.credal) (geomUpperProb K.credal) E A ∧
      ∀ k, StrictConstrictsCredal (K.expand (E k)).credal
        (credalLowerProb K.credal) (credalUpperProb K.credal) A := by
  let P₀ := fourPtMeasure (5 / 100) (35 / 100) (45 / 100) (15 / 100) (by norm_num)
  let P₁ := fourPtMeasure (45 / 100) (15 / 100) (5 / 100) (35 / 100) (by norm_num)
  let K : BeliefBody (Bool × Bool) := ⟨credalConvexHull {P₀, P₁}, ∅⟩
  have hP₀v := fourPtMeasure_evals (5 / 100) (35 / 100) (45 / 100) (15 / 100) (by norm_num)
  have hP₁v := fourPtMeasure_evals (45 / 100) (15 / 100) (5 / 100) (35 / 100) (by norm_num)
  have hLU : credalLowerProb K.credal boolA = 2 / 5 ∧ credalUpperProb K.credal boolA = 3 / 5 := by
    rw [credalLowerProb_pair, credalUpperProb_pair, hP₀v.1, hP₁v.1]
    exact ⟨by norm_num, by norm_num⟩
  have hLE : ∀ k, credalLowerProb K.credal (boolE k) = 1 / 2 := by
    rintro (_ | _) <;> rw [credalLowerProb_pair] <;>
      [rw [hP₀v.2.1, hP₁v.2.1]; rw [hP₀v.2.2.1, hP₁v.2.2.1]] <;> norm_num
  have hro : ∀ k, ¬ K.rulesOut (boolE k) := fun k ↦ BeliefBody.not_rulesOut_iff.mpr fun R hR ↦
    boolCore_nonnull (fun j ↦ by rw [hLE j]; norm_num) R hR k
  have hm₀ : P₀ ∈ K.credal := subset_credalConvexHull _ (by simp)
  have hm₁ : P₁ ∈ K.credal := subset_credalConvexHull _ (by simp)
  have hdilB : ∀ k, StrictDilatesCredal K.credal (fun B ↦ bayesLowerProb K.credal B (boolE k))
      (fun B ↦ bayesUpperProb K.credal B (boolE k)) boolA := by
    have hd := fun P b ↦ cond_measureReal_eq_div P (MeasurableSet.of_discrete (s := boolE b))
    rintro (_ | _) <;> rw [strictDilatesCredal_iff, hLU.1, hLU.2]
    · exact ⟨(bayesLowerProb_le_cond_of_mem hm₁ _ _).trans_lt (by
          rw [hd, hP₁v.2.2.2.1, hP₁v.2.1]; norm_num),
        lt_of_lt_of_le (by rw [hd, hP₀v.2.2.2.1, hP₀v.2.1]; norm_num)
          (cond_le_bayesUpperProb_of_mem hm₀ _ _)⟩
    · exact ⟨(bayesLowerProb_le_cond_of_mem hm₀ _ _).trans_lt (by
          rw [hd, hP₀v.2.2.2.2.2.1, hP₀v.2.2.1]; norm_num),
        lt_of_lt_of_le (by rw [hd, hP₁v.2.2.2.2.2.1, hP₁v.2.2.1]; norm_num)
          (cond_le_bayesUpperProb_of_mem hm₁ _ _)⟩
  have hdilG : ∀ k, StrictDilatesCredal K.credal (fun B ↦ geomLowerProb K.credal B (boolE k))
      (fun B ↦ geomUpperProb K.credal B (boolE k)) boolA := by
    rintro (_ | _) <;> rw [strictDilatesCredal_iff, hLU.1, hLU.2, geomUpperProb_apply,
      geomLowerProb_apply, geomLowerProb_apply, hLE _, credalLowerProb_pair,
      credalLowerProb_pair] <;>
      [rw [hP₀v.2.2.2.1, hP₁v.2.2.2.1, hP₀v.2.2.2.2.1, hP₁v.2.2.2.2.1];
       rw [hP₀v.2.2.2.2.2.1, hP₁v.2.2.2.2.2.1, hP₀v.2.2.2.2.2.2, hP₁v.2.2.2.2.2.2]] <;> norm_num
  have hlnB := leviNeutrality_strictConstricts_partition hdilB
  have hp := boolPair_props P₀ P₁; have hm := boolE_partition
  exact ⟨K, boolA, boolE, hp.1, hp.2.1, hp.2.2.1, hm.1, hm.2.1, hm.2.2.1, hm.2.2.2, hro,
    hLU.1, hLU.2, hlnB, leviNeutrality_strictConstricts_partition hdilG, fun k ↦ by
      have heq := credal_expand_eq_bayes_of_not_rulesOut (hro k) boolA
      rw [strictConstrictsCredal_iff, heq.1, heq.2]; exact leviNeutralConstricts_iff.mp (hlnB k)⟩
end LeviNeutrality

end Papers.arxiv_2301_05655
