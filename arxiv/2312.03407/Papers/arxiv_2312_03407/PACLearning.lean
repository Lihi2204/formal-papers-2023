module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Balder ten Cate, Maurice Funk, Jean
   Christoph Jung, Carsten Lutz, "Extremal Fitting CQs do not Generalize", arXiv:2312.03407,
   https://arxiv.org/abs/2312.03407. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.MachineLearning.PACLearning.Defs
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import Papers.arxiv_2312_03407.ExtremalFittings
import CslibFrontier.MachineLearning.PACLearning.FiniteClass
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# PAC Learning of Conjunctive Queries and Sample-Efficiency of Smallest Fitting

Formalization of Section 2.1 ("PAC Learning") of Balder ten Cate, Maurice Funk, Jean Christoph
Jung, and Carsten Lutz, *"Extremal Fitting CQs do not Generalize"* (`arXiv:2312.03407`),
including Definition 1 (`def:efflearn`) and Theorem 1 (citing ten Cate, Dalmau, Funk, Lutz,
IPL 2024: any fitting algorithm producing a smallest fitting CQ is a sample-efficient PAC
learning algorithm), proved unconditionally under standard Lean axioms using
`Cslib.MachineLearning.PACLearning` and `CslibFrontier.MachineLearning.PACLearning.FiniteClass`.

## Main definitions

- `cqConcept`, `labeledDist`, `cqError`: binary classification concept of a CQ, labeled
  distribution, and prediction error `error_{P, q_T}(q)` via `Cslib.MachineLearning.PACLearning`.
- `samplePMF`, `labeledExamplesOfSample`: `N` i.i.d. examples drawn from `P` and labeled by `q_T`.
- `CQAlgorithm`, `MultiArityCQAlgorithm`: (potentially randomized) fitting algorithms for CQs,
  together with `IsFitting`, `IsSmallestFitting`, `IsMostSpecificFittingAlg`,
  `IsStronglyMostGeneralFittingAlg`, `IsWeaklyMostGeneralFittingAlg`.
- `IsPolyBoundedSampleSize`, `IsPACLearningAlgorithm`, `IsSampleEfficientPACLearningAlgorithm`,
  `IsSampleEfficientPACLearningAlgorithmAllArities`: Definition 1 (`def:efflearn`).

## Main results

- `IsPolyBoundedSampleSize.exists_nat_bound`: explicit `C * (1/δ + 1/ε + |S| + s_Q + s_E + 1)^d`
  bound from any 5-variable real polynomial.
- `smallest_fitting_is_sample_efficient_pac` (Theorem 1, IPL 2024): every smallest-fitting
  algorithm for `k`-ary CQs is a sample-efficient PAC learning algorithm.
- `exists_smallestFittingAlg`, `exists_mostSpecificFittingAlg`,
  `exists_stronglyMostGeneralFittingAlg`, `exists_weaklyMostGeneralFittingAlg`: non-vacuity
  witnesses inhabiting all four fitting algorithm classes.
-/

public section

namespace Papers.arxiv_2312_03407

open MeasureTheory
open scoped ENNReal NNReal

section MeasurableAndCountable

variable {S : Schema.{0}} {V : Type*} {k : ℕ}

instance instMeasurableSpaceDataExample : MeasurableSpace (DataExample S V k) := ⊤

instance instDiscreteMeasurableSpaceDataExample : DiscreteMeasurableSpace (DataExample S V k) :=
  ⟨fun _ ↦ trivial⟩

instance instMeasurableSpaceConjunctiveQuery : MeasurableSpace (ConjunctiveQuery S V k) := ⊤

instance instDiscreteMeasurableSpaceConjunctiveQuery :
    DiscreteMeasurableSpace (ConjunctiveQuery S V k) :=
  ⟨fun _ ↦ trivial⟩

instance instCountableFact (S : Schema.{0}) (V : Type*) [Countable S.Rel] [Countable V] :
    Countable (Fact S V) :=
  Function.Injective.countable (f := fun f : Fact S V ↦ (⟨f.rel, f.args⟩ : Σ r : S.Rel,
    Fin (S.arity r) → V)) fun f g h ↦ by
      cases f
      cases g
      cases h
      rfl

instance instCountableDatabaseInstance (S : Schema.{0}) (V : Type*) [Countable S.Rel]
    [Countable V] : Countable (DatabaseInstance S V) :=
  Function.Injective.countable (f := DatabaseInstance.facts) fun _ _ h ↦ DatabaseInstance.ext h

instance instCountableDataExample (S : Schema.{0}) (V : Type*) (k : ℕ) [Countable S.Rel]
    [Countable V] : Countable (DataExample S V k) :=
  Function.Injective.countable (f := fun e : DataExample S V k ↦ (e.inst, e.tuple)) fun _ _ h ↦
    DataExample.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

private theorem measurable_of_discrete_domain {α β : Type*} [MeasurableSpace α]
    [DiscreteMeasurableSpace α] [MeasurableSpace β] (f : α → β) : Measurable f :=
  fun _ _ ↦ MeasurableSet.of_discrete

private theorem measurableSet_prod_bool {α : Type*} [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (s : Set (α × Bool)) : MeasurableSet s := by
  have hs : s = ({a | (a, false) ∈ s} ×ˢ {false}) ∪ ({a | (a, true) ∈ s} ×ˢ {true}) := by
    ext ⟨a, b⟩
    cases b <;> simp
  rw [hs]
  exact (MeasurableSet.of_discrete.prod MeasurableSet.of_discrete).union
    (MeasurableSet.of_discrete.prod MeasurableSet.of_discrete)

end MeasurableAndCountable

section ErrorAndSamples

variable {S : Schema.{0}} {k : ℕ}

/-- The Boolean classifier `e ↦ [a ∈ q(I)]` associated with a conjunctive query `q`. -/
noncomputable def cqConcept (q : ConjunctiveQuery S ℕ k) : DataExample S ℕ k → Bool := by
  classical
  exact fun e ↦ decide (q.Eval e.inst e.tuple)

theorem cqConcept_eq_true_iff (q : ConjunctiveQuery S ℕ k) (e : DataExample S ℕ k) :
    cqConcept q e = true ↔ q.Eval e.inst e.tuple := by
  classical
  simp only [cqConcept, decide_eq_true_eq]

theorem cqConcept_congr_equiv {q₁ q₂ : ConjunctiveQuery S ℕ k} (h : q₁.Equiv q₂) :
    cqConcept q₁ = cqConcept q₂ := by
  funext e
  classical
  simp only [cqConcept, decide_eq_decide]
  exact h.eval_iff e.inst e.tuple

/-- Joint distribution on `(example, label)` obtained by drawing `e ~ P` and labeling by `q_T`. -/
noncomputable def labeledDist (P : PMF (DataExample S ℕ k)) (qT : ConjunctiveQuery S ℕ k) :
    Measure (DataExample S ℕ k × Bool) :=
  P.toMeasure.map fun e ↦ (e, cqConcept qT e)

instance instIsProbabilityMeasureLabeledDist (P : PMF (DataExample S ℕ k))
    (qT : ConjunctiveQuery S ℕ k) : IsProbabilityMeasure (labeledDist P qT) :=
  ⟨by
    unfold labeledDist
    rw [Measure.map_apply (measurable_of_discrete_domain _) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩

/-- The expected classification error `error_{P, q_T}(q) = Pr_{e ~ P}[a ∈ q(I) Δ q_T(I)]`,
defined directly via `Cslib.MachineLearning.PACLearning.error`. -/
noncomputable def cqError (P : PMF (DataExample S ℕ k)) (qT q : ConjunctiveQuery S ℕ k) : ℝ≥0∞ :=
  Cslib.MachineLearning.PACLearning.error (labeledDist P qT) (cqConcept q)

theorem cqError_eq_toMeasure (P : PMF (DataExample S ℕ k)) (qT q : ConjunctiveQuery S ℕ k) :
    cqError P qT q = P.toMeasure {e | cqConcept q e ≠ cqConcept qT e} := by
  change (P.toMeasure.map fun e ↦ (e, cqConcept qT e)) {p | cqConcept q p.1 ≠ p.2} = _
  rw [Measure.map_apply (measurable_of_discrete_domain _) (measurableSet_prod_bool _)]
  rfl

theorem cqError_eq_toMeasure_symmDiff (P : PMF (DataExample S ℕ k))
    (qT q : ConjunctiveQuery S ℕ k) :
    cqError P qT q = P.toMeasure {e | q.Eval e.inst e.tuple ↔ ¬ qT.Eval e.inst e.tuple} := by
  rw [cqError_eq_toMeasure]
  congr 1
  ext e
  classical
  simp only [Set.mem_ofPred_eq, cqConcept, ne_eq, decide_eq_decide]
  tauto

theorem cqError_congr_equiv (P : PMF (DataExample S ℕ k)) (qT : ConjunctiveQuery S ℕ k)
    {q₁ q₂ : ConjunctiveQuery S ℕ k} (h : q₁.Equiv q₂) :
    cqError P qT q₁ = cqError P qT q₂ := by
  rw [cqError_eq_toMeasure, cqError_eq_toMeasure, cqConcept_congr_equiv h]

theorem sum_le_cqError (P : PMF (DataExample S ℕ k)) (qT q : ConjunctiveQuery S ℕ k)
    (s : Finset (DataExample S ℕ k))
    (hs : ∀ e ∈ s, cqConcept q e ≠ cqConcept qT e) :
    ∑ e ∈ s, P e ≤ cqError P qT q := by
  rw [cqError_eq_toMeasure, ← PMF.toMeasure_apply_finset]
  exact measure_mono fun e he ↦ hs e he

/-- The distribution of `N` independent identically distributed draws from `P`. -/
noncomputable def samplePMF {α : Type*} (P : PMF α) : (N : ℕ) → PMF (Fin N → α)
  | 0 => PMF.pure Fin.elim0
  | N + 1 => PMF.bind P fun x ↦ PMF.bind (samplePMF P N) fun s ↦ PMF.pure (Fin.cons x s)

theorem samplePMF_apply {α : Type*} (P : PMF α) :
    ∀ (N : ℕ) (s : Fin N → α), samplePMF P N s = ∏ i : Fin N, P (s i)
  | 0, s => by
    have hs : s = Fin.elim0 := funext fun i ↦ Fin.elim0 i
    subst hs
    simp [samplePMF]
  | N + 1, s => by
    classical
    have hcons : Fin.cons (s 0) (Fin.tail s) = s := Fin.cons_self_tail s
    simp only [samplePMF, PMF.bind_apply]
    have hinner : ∀ x : α,
        (∑' t : Fin N → α, samplePMF P N t * PMF.pure (Fin.cons x t) s) =
          if x = s 0 then samplePMF P N (Fin.tail s) else 0 := by
      intro x
      by_cases hx : x = s 0
      · subst hx
        rw [ite_eq_left rfl, tsum_eq_single (Fin.tail s)]
        · rw [PMF.pure_apply, ite_eq_left hcons.symm, mul_one]
        · intro t ht
          have hne : s ≠ Fin.cons (s 0) t := fun heq ↦ by
            apply ht
            have htail := congrArg Fin.tail heq
            simp only [Fin.tail_cons] at htail
            exact htail.symm
          rw [PMF.pure_apply, ite_eq_right hne, mul_zero]
      · rw [ite_eq_right hx]
        refine tsum_eq_zero_iff.2 fun t ↦ ?_
        have hne : s ≠ Fin.cons x t := fun heq ↦ by
          apply hx
          have h0 := congrArg (fun f ↦ f 0) heq
          simp only [Fin.cons_zero] at h0
          exact h0.symm
        rw [PMF.pure_apply, ite_eq_right hne, mul_zero]
    simp_rw [hinner]
    rw [tsum_eq_single (s 0)]
    · rw [ite_eq_left rfl, samplePMF_apply P N (Fin.tail s), Fin.prod_univ_succ]
      rfl
    · intro x hx
      rw [ite_eq_right hx, mul_zero]

theorem mem_support_samplePMF_iff {α : Type*} {P : PMF α} {N : ℕ} {s : Fin N → α} :
    s ∈ (samplePMF P N).support ↔ ∀ i : Fin N, s i ∈ P.support := by
  simp only [PMF.mem_support_iff, samplePMF_apply, ne_eq, Finset.prod_eq_zero_iff,
    Finset.mem_univ, true_and, not_exists]

theorem toMeasure_samplePMF_map_labeled (P : PMF (DataExample S ℕ k))
    (qT : ConjunctiveQuery S ℕ k) (N : ℕ) [Finite S.Rel] :
    (samplePMF P N).toMeasure.map (fun s : Fin N → DataExample S ℕ k ↦
      fun i : Fin N ↦ (s i, cqConcept qT (s i))) =
      Measure.pi (fun _ : Fin N ↦ labeledDist P qT) := by
  have _ : Countable S.Rel := Finite.to_countable
  refine Measure.ext_of_singleton fun S_lbl ↦ ?_
  have hmeas : Measurable (fun s : Fin N → DataExample S ℕ k ↦
      fun i : Fin N ↦ (s i, cqConcept qT (s i))) := measurable_of_countable _
  have hsing : MeasurableSet ({S_lbl} : Set (Fin N → DataExample S ℕ k × Bool)) :=
    MeasurableSet.singleton _
  rw [Measure.map_apply hmeas hsing, Measure.pi_singleton]
  by_cases hmatch : ∀ i : Fin N, (S_lbl i).2 = cqConcept qT (S_lbl i).1
  · have hpre : (fun s : Fin N → DataExample S ℕ k ↦
        fun i : Fin N ↦ (s i, cqConcept qT (s i))) ⁻¹' {S_lbl} =
        {fun i : Fin N ↦ (S_lbl i).1} := by
      ext s
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · intro hs
        funext i
        exact congrArg Prod.fst (congrFun hs i)
      · intro hs
        subst hs
        funext i
        exact Prod.ext rfl (hmatch i).symm
    rw [hpre, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _), samplePMF_apply]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    unfold labeledDist
    rw [Measure.map_apply (measurable_of_discrete_domain _) (measurableSet_prod_bool _)]
    have hpre1 : (fun e : DataExample S ℕ k ↦ (e, cqConcept qT e)) ⁻¹' {S_lbl i} =
        {(S_lbl i).1} := by
      ext e
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · intro he
        exact congrArg Prod.fst he
      · intro he
        subst he
        exact Prod.ext rfl (hmatch i).symm
    rw [hpre1, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.of_discrete)]
  · push Not at hmatch
    obtain ⟨i₀, hi₀⟩ := hmatch
    have hpre : (fun s : Fin N → DataExample S ℕ k ↦
        fun i : Fin N ↦ (s i, cqConcept qT (s i))) ⁻¹' {S_lbl} = ∅ := by
      ext s
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      intro hs
      have h2 := congrArg Prod.snd (congrFun hs i₀)
      have h1 := congrArg Prod.fst (congrFun hs i₀)
      dsimp only at h1 h2
      rw [h1] at h2
      exact hi₀ h2.symm
    rw [hpre, measure_empty]
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    unfold labeledDist
    rw [Measure.map_apply (measurable_of_discrete_domain _) (measurableSet_prod_bool _)]
    have hpre1 : (fun e : DataExample S ℕ k ↦ (e, cqConcept qT e)) ⁻¹' {S_lbl i₀} = ∅ := by
      ext e
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      intro he
      have h1 := congrArg Prod.fst he
      have h2 := congrArg Prod.snd he
      dsimp only at h1 h2
      rw [h1] at h2
      exact hi₀ h2.symm
    rw [hpre1, measure_empty]

/-- The collection `E = (E⁺, E⁻)` of labeled data examples formed by labeling a sample
`s : Fin N → DataExample S ℕ k` according to target CQ `q_T`. -/
noncomputable def labeledExamplesOfSample (qT : ConjunctiveQuery S ℕ k) {N : ℕ}
    (s : Fin N → DataExample S ℕ k) : LabeledExamples S ℕ k := by
  classical
  exact ⟨(Finset.univ.image s).filter fun e ↦ qT.Eval e.inst e.tuple,
         (Finset.univ.image s).filter fun e ↦ ¬ qT.Eval e.inst e.tuple⟩

theorem mem_pos_labeledExamplesOfSample_iff (qT : ConjunctiveQuery S ℕ k) {N : ℕ}
    (s : Fin N → DataExample S ℕ k) (e : DataExample S ℕ k) :
    e ∈ (labeledExamplesOfSample qT s).pos ↔ (∃ i, s i = e) ∧ qT.Eval e.inst e.tuple := by
  classical
  simp only [labeledExamplesOfSample, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
    true_and]

theorem mem_neg_labeledExamplesOfSample_iff (qT : ConjunctiveQuery S ℕ k) {N : ℕ}
    (s : Fin N → DataExample S ℕ k) (e : DataExample S ℕ k) :
    e ∈ (labeledExamplesOfSample qT s).neg ↔ (∃ i, s i = e) ∧ ¬ qT.Eval e.inst e.tuple := by
  classical
  simp only [labeledExamplesOfSample, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
    true_and]

theorem fits_labeledExamplesOfSample_iff (q qT : ConjunctiveQuery S ℕ k) {N : ℕ}
    (s : Fin N → DataExample S ℕ k) :
    q.Fits (labeledExamplesOfSample qT s) ↔
      ∀ i : Fin N, cqConcept q (s i) = cqConcept qT (s i) := by
  constructor
  · intro hfits i
    by_cases hT : qT.Eval (s i).inst (s i).tuple
    · have hpos : s i ∈ (labeledExamplesOfSample qT s).pos :=
        (mem_pos_labeledExamplesOfSample_iff qT s (s i)).2 ⟨⟨i, rfl⟩, hT⟩
      have hq : q.Eval (s i).inst (s i).tuple := hfits.pos_eval hpos
      rw [(cqConcept_eq_true_iff q (s i)).2 hq, (cqConcept_eq_true_iff qT (s i)).2 hT]
    · have hneg : s i ∈ (labeledExamplesOfSample qT s).neg :=
        (mem_neg_labeledExamplesOfSample_iff qT s (s i)).2 ⟨⟨i, rfl⟩, hT⟩
      have hq : ¬ q.Eval (s i).inst (s i).tuple := hfits.neg_not_eval hneg
      have hqf : cqConcept q (s i) = false :=
        Bool.eq_false_iff.2 fun h ↦ hq ((cqConcept_eq_true_iff q (s i)).1 h)
      have hTf : cqConcept qT (s i) = false :=
        Bool.eq_false_iff.2 fun h ↦ hT ((cqConcept_eq_true_iff qT (s i)).1 h)
      rw [hqf, hTf]
  · intro hagree
    refine ConjunctiveQuery.Fits.mk (fun e he ↦ ?_) (fun e he hqe ↦ ?_)
    · obtain ⟨⟨i, rfl⟩, hT⟩ := (mem_pos_labeledExamplesOfSample_iff qT s e).1 he
      have hTt := (cqConcept_eq_true_iff qT (s i)).2 hT
      exact (cqConcept_eq_true_iff q (s i)).1 ((hagree i).trans hTt)
    · obtain ⟨⟨i, rfl⟩, hT⟩ := (mem_neg_labeledExamplesOfSample_iff qT s e).1 he
      have hqt := (cqConcept_eq_true_iff q (s i)).2 hqe
      exact hT ((cqConcept_eq_true_iff qT (s i)).1 ((hagree i).symm.trans hqt))

theorem self_fits_labeledExamplesOfSample (qT : ConjunctiveQuery S ℕ k) {N : ℕ}
    (s : Fin N → DataExample S ℕ k) :
    qT.Fits (labeledExamplesOfSample qT s) :=
  (fits_labeledExamplesOfSample_iff qT qT s).2 fun _ ↦ rfl

end ErrorAndSamples

section AlgorithmsAndPAC

/-- A (potentially randomized) algorithm for `k`-ary CQs taking a finite schema `S` and a
realizable collection of labeled examples `E` and returning a distribution over `k`-ary CQs. -/
structure CQAlgorithm (k : ℕ) where
  /-- Output distribution of the algorithm on schema `S` and realizable example set `E`. -/
  run : (S : Schema.{0}) → [Fintype S.Rel] → (E : LabeledExamples S ℕ k) →
    (∃ q : ConjunctiveQuery S ℕ k, q.Fits E) → PMF (ConjunctiveQuery S ℕ k)

namespace CQAlgorithm

variable {k : ℕ}

/-- A fitting algorithm always returns a CQ fitting `E` (on every element of its support). -/
def IsFitting (A : CQAlgorithm k) : Prop :=
  ∀ (S : Schema.{0}) [Fintype S.Rel] (E : LabeledExamples S ℕ k)
    (hEx : ∃ q : ConjunctiveQuery S ℕ k, q.Fits E),
    ∀ q ∈ (A.run S E hEx).support, q.Fits E

/-- A fitting algorithm that always produces a smallest fitting CQ. -/
def IsSmallestFitting (A : CQAlgorithm k) : Prop :=
  A.IsFitting ∧
  ∀ (S : Schema.{0}) [Fintype S.Rel] (E : LabeledExamples S ℕ k)
    (hEx : ∃ q : ConjunctiveQuery S ℕ k, q.Fits E),
    ∀ q ∈ (A.run S E hEx).support, ∀ q' : ConjunctiveQuery S ℕ k, q'.Fits E → q.size ≤ q'.size

/-- A fitting algorithm that always produces a most-specific fitting CQ. -/
def IsMostSpecificFittingAlg (A : CQAlgorithm k) : Prop :=
  A.IsFitting ∧
  ∀ (S : Schema.{0}) [Fintype S.Rel] (E : LabeledExamples S ℕ k)
    (hEx : ∃ q : ConjunctiveQuery S ℕ k, q.Fits E),
    ∀ q ∈ (A.run S E hEx).support, IsMostSpecificFitting q E

theorem IsMostSpecificFittingAlg.mostSpecific_of_mem_support {A : CQAlgorithm k}
    (hA : A.IsMostSpecificFittingAlg) (S : Schema.{0}) [Fintype S.Rel]
    (E : LabeledExamples S ℕ k) (hEx : ∃ q : ConjunctiveQuery S ℕ k, q.Fits E)
    {q : ConjunctiveQuery S ℕ k} (hq : q ∈ (A.run S E hEx).support) :
    IsMostSpecificFitting q E :=
  hA.2 S E hEx q hq

/-- A fitting algorithm that always produces a strongly most-general fitting CQ whenever one
exists. -/
def IsStronglyMostGeneralFittingAlg (A : CQAlgorithm k) : Prop :=
  A.IsFitting ∧
  ∀ (S : Schema.{0}) [Fintype S.Rel] (E : LabeledExamples S ℕ k)
    (hEx : ∃ q : ConjunctiveQuery S ℕ k, q.Fits E),
    (∃ q₀ : ConjunctiveQuery S ℕ k, IsStronglyMostGeneralFitting q₀ E) →
    ∀ q ∈ (A.run S E hEx).support, IsStronglyMostGeneralFitting q E

theorem IsStronglyMostGeneralFittingAlg.stronglyMostGeneral_of_mem_support {A : CQAlgorithm k}
    (hA : A.IsStronglyMostGeneralFittingAlg) (S : Schema.{0}) [Fintype S.Rel]
    (E : LabeledExamples S ℕ k) (hEx : ∃ q : ConjunctiveQuery S ℕ k, q.Fits E)
    (hExSmg : ∃ q₀ : ConjunctiveQuery S ℕ k, IsStronglyMostGeneralFitting q₀ E)
    {q : ConjunctiveQuery S ℕ k} (hq : q ∈ (A.run S E hEx).support) :
    IsStronglyMostGeneralFitting q E :=
  hA.2 S E hEx hExSmg q hq

/-- A fitting algorithm that always produces a weakly most-general fitting CQ whenever one
exists. -/
def IsWeaklyMostGeneralFittingAlg (A : CQAlgorithm k) : Prop :=
  A.IsFitting ∧
  ∀ (S : Schema.{0}) [Fintype S.Rel] (E : LabeledExamples S ℕ k)
    (hEx : ∃ q : ConjunctiveQuery S ℕ k, q.Fits E),
    (∃ q₀ : ConjunctiveQuery S ℕ k, IsWeaklyMostGeneralFitting q₀ E) →
    ∀ q ∈ (A.run S E hEx).support, IsWeaklyMostGeneralFitting q E

/-- Any fitting algorithm that always produces a weakly most-general fitting CQ (when it exists)
also always produces a strongly most-general fitting CQ when it exists. -/
theorem IsWeaklyMostGeneralFittingAlg.toIsStronglyMostGeneralFittingAlg {A : CQAlgorithm k}
    (hA : A.IsWeaklyMostGeneralFittingAlg) : A.IsStronglyMostGeneralFittingAlg := by
  refine ⟨hA.1, fun S _ E hEx ⟨q₀, hq₀⟩ q hq ↦ ?_⟩
  have hweakEx : ∃ q₁ : ConjunctiveQuery S ℕ k, IsWeaklyMostGeneralFitting q₁ E :=
    ⟨q₀, IsWeaklyMostGeneralFitting.of_isStronglyMostGeneral hq₀⟩
  have hqw : IsWeaklyMostGeneralFitting q E := hA.2 S E hEx hweakEx q hq
  exact stronglyMostGeneral_of_weaklyMostGeneral_of_exists hq₀ hqw

/-- A fitting algorithm that always produces an element of some subset-minimal basis of
most-general fitting CQs whenever a finite basis exists (Section 3 remark). -/
def IsMinimalBasisMostGeneralFittingAlg (A : CQAlgorithm k) : Prop :=
  A.IsFitting ∧
  ∀ (S : Schema.{0}) [Fintype S.Rel] (E : LabeledExamples S ℕ k)
    (hEx : ∃ q : ConjunctiveQuery S ℕ k, q.Fits E),
    (∃ qs : Finset (ConjunctiveQuery S ℕ k), IsBasisMostGeneralFittings qs E) →
    ∀ q ∈ (A.run S E hEx).support,
      ∃ qs : Finset (ConjunctiveQuery S ℕ k),
        IsBasisMostGeneralFittings qs E ∧
        (∀ qs' ⊂ qs, ¬ IsBasisMostGeneralFittings qs' E) ∧ q ∈ qs

/-- Any fitting algorithm outputting elements of a subset-minimal basis of most-general fittings
(when a basis exists) also always produces a strongly most-general fitting when it exists. -/
theorem IsMinimalBasisMostGeneralFittingAlg.toIsStronglyMostGeneralFittingAlg {A : CQAlgorithm k}
    (hA : A.IsMinimalBasisMostGeneralFittingAlg) : A.IsStronglyMostGeneralFittingAlg := by
  refine ⟨hA.1, fun S _ E hEx ⟨q₀, hq₀⟩ q hq ↦ ?_⟩
  have hbasisEx : ∃ qs : Finset (ConjunctiveQuery S ℕ k), IsBasisMostGeneralFittings qs E :=
    ⟨{q₀}, stronglyMostGeneral_singleton_basis hq₀⟩
  obtain ⟨qs, hbasis, hmin, hqmem⟩ := hA.2 S E hEx hbasisEx q hq
  exact stronglyMostGeneral_of_weaklyMostGeneral_of_exists hq₀
    (weaklyMostGeneral_of_minimal_basis hbasis hmin hqmem)

end CQAlgorithm

/-- Polynomial sample-size bound: `m(1/δ, 1/ε, |S|, s_Q, s_E)` is bounded above by a
5-variable real polynomial on `1/δ > 1`, `1/ε > 1`. -/
def IsPolyBoundedSampleSize (m : ℝ → ℝ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∃ p : MvPolynomial (Fin 5) ℝ,
    ∀ (invδ invε : ℝ) (sS sQ sE : ℕ), 1 < invδ → 1 < invε →
      (m invδ invε sS sQ sE : ℝ) ≤
        MvPolynomial.eval ![invδ, invε, (sS : ℝ), (sQ : ℝ), (sE : ℝ)] p

theorem IsPolyBoundedSampleSize.exists_nat_bound {m : ℝ → ℝ → ℕ → ℕ → ℕ → ℕ}
    (hm : IsPolyBoundedSampleSize m) :
    ∃ C d : ℕ, ∀ (invδ invε : ℝ) (sS sQ sE : ℕ), 1 < invδ → 1 < invε →
      (m invδ invε sS sQ sE : ℝ) ≤
        (C : ℝ) * (invδ + invε + (sS : ℝ) + (sQ : ℝ) + (sE : ℝ) + 1) ^ d := by
  obtain ⟨p, hp⟩ := hm
  let coeffSum : ℝ := ∑ e ∈ p.support, |p.coeff e|
  refine ⟨Nat.ceil coeffSum, p.totalDegree, fun invδ invε sS sQ sE hδ hε ↦ ?_⟩
  let v : Fin 5 → ℝ := ![invδ, invε, (sS : ℝ), (sQ : ℝ), (sE : ℝ)]
  let B : ℝ := invδ + invε + (sS : ℝ) + (sQ : ℝ) + (sE : ℝ) + 1
  have hB1 : 1 ≤ B := by
    have : 0 ≤ (sS : ℝ) := Nat.cast_nonneg _
    have : 0 ≤ (sQ : ℝ) := Nat.cast_nonneg _
    have : 0 ≤ (sE : ℝ) := Nat.cast_nonneg _
    linarith
  have hv_nonneg : ∀ i : Fin 5, 0 ≤ v i := by
    intro i
    fin_cases i <;> dsimp [v] <;> positivity
  have hv_le : ∀ i : Fin 5, v i ≤ B := by
    intro i
    have h0 : 0 ≤ (sS : ℝ) := Nat.cast_nonneg _
    have h1 : 0 ≤ (sQ : ℝ) := Nat.cast_nonneg _
    have h2 : 0 ≤ (sE : ℝ) := Nat.cast_nonneg _
    fin_cases i <;> dsimp [v, B] <;> linarith
  have heval : MvPolynomial.eval v p ≤ coeffSum * B ^ p.totalDegree := by
    rw [MvPolynomial.eval_eq']
    calc
      ∑ e ∈ p.support, p.coeff e * ∏ i : Fin 5, (v i) ^ (e i)
          ≤ ∑ e ∈ p.support, |p.coeff e| * B ^ p.totalDegree := by
        refine Finset.sum_le_sum fun e he ↦ ?_
        have hprod_nonneg : 0 ≤ ∏ i : Fin 5, (v i) ^ (e i) :=
          Finset.prod_nonneg fun i _ ↦ pow_nonneg (hv_nonneg i) _
        have hprod_le : ∏ i : Fin 5, (v i) ^ (e i) ≤ B ^ p.totalDegree := by
          have hstep : ∀ s : Finset (Fin 5), ∏ i ∈ s, (v i) ^ (e i) ≤ ∏ i ∈ s, B ^ (e i) := by
            intro s
            induction s using Finset.cons_induction with
            | empty => simp
            | cons a s ha ih =>
              rw [Finset.prod_cons, Finset.prod_cons]
              exact mul_le_mul (pow_le_pow_left₀ (hv_nonneg a) (hv_le a) _) ih
                (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hv_nonneg i) _)
                (pow_nonneg (by linarith) _)
          calc
            ∏ i : Fin 5, (v i) ^ (e i) ≤ ∏ i : Fin 5, B ^ (e i) := hstep Finset.univ
            _ = B ^ (∑ i : Fin 5, e i) := by rw [Finset.prod_pow_eq_pow_sum]
            _ ≤ B ^ p.totalDegree := by
              refine pow_le_pow_right₀ hB1 ?_
              have hdeg : e.sum (fun _ n ↦ n) ≤ p.totalDegree :=
                MvPolynomial.le_totalDegree he
              simpa [Finsupp.sum_fintype] using hdeg
        calc
          p.coeff e * ∏ i : Fin 5, (v i) ^ (e i)
              ≤ |p.coeff e| * ∏ i : Fin 5, (v i) ^ (e i) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) hprod_nonneg
          _ ≤ |p.coeff e| * B ^ p.totalDegree :=
            mul_le_mul_of_nonneg_left hprod_le (abs_nonneg _)
      _ = coeffSum * B ^ p.totalDegree := by rw [← Finset.sum_mul]
  calc
    (m invδ invε sS sQ sE : ℝ) ≤ MvPolynomial.eval v p := hp invδ invε sS sQ sE hδ hε
    _ ≤ coeffSum * B ^ p.totalDegree := heval
    _ ≤ (Nat.ceil coeffSum : ℝ) * B ^ p.totalDegree :=
      mul_le_mul_of_nonneg_right (Nat.le_ceil coeffSum) (pow_nonneg (by linarith) _)

/-- **Definition 1** (`def:efflearn`): `A` is a PAC learning algorithm for `k`-ary CQs with
sample size `m` if for all `ε, δ ∈ (0, 1)`, finite schemas `S`, `s_Q, s_E : ℕ`, distributions
`P` on examples of size `≤ s_E`, target CQs `q_T` of size `≤ s_Q`, and sample sizes
`N ≥ m(1/δ, 1/ε, |S|, s_Q, s_E)`, the output `q_H` has `error_{P, q_T}(q_H) ≤ ε` with
probability at least `1 - δ` (equivalently, failure probability at most `δ`). -/
def IsPACLearningAlgorithm (k : ℕ) (A : CQAlgorithm k)
    (m : ℝ → ℝ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (ε δ : ℝ), 0 < ε → ε < 1 → 0 < δ → δ < 1 →
    ∀ (S : Schema.{0}) [Fintype S.Rel] (sQ sE : ℕ)
      (P : PMF (DataExample S ℕ k)),
      (∀ e ∈ P.support, e.inst.size ≤ sE) →
      ∀ (qT : ConjunctiveQuery S ℕ k), qT.size ≤ sQ →
      ∀ (N : ℕ), m δ⁻¹ ε⁻¹ S.size sQ sE ≤ N →
        PMF.toMeasure
          (PMF.bind (samplePMF P N) fun s ↦
            A.run S (labeledExamplesOfSample qT s) ⟨qT, self_fits_labeledExamplesOfSample qT s⟩)
          {qH | ENNReal.ofReal ε < cqError P qT qH} ≤ ENNReal.ofReal δ

/-- Failure probability at most `δ` is equivalent to success probability at least `1 - δ`. -/
theorem pac_fail_le_iff_success_ge {S : Schema.{0}} {k : ℕ}
    (outPMF : PMF (ConjunctiveQuery S ℕ k)) (P : PMF (DataExample S ℕ k))
    (qT : ConjunctiveQuery S ℕ k) {ε δ : ℝ} (hδ : δ ≤ 1) :
    outPMF.toMeasure {qH | ENNReal.ofReal ε < cqError P qT qH} ≤ ENNReal.ofReal δ ↔
      1 - ENNReal.ofReal δ ≤
        outPMF.toMeasure {qH | cqError P qT qH ≤ ENNReal.ofReal ε} := by
  have hcompl : {qH | cqError P qT qH ≤ ENNReal.ofReal ε} =
      {qH | ENNReal.ofReal ε < cqError P qT qH}ᶜ := by
    ext qH
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_lt]
  rw [hcompl, prob_compl_eq_one_sub (MeasurableSet.of_discrete)]
  have hδ1 : ENNReal.ofReal δ ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hδ
  have hμ1 : outPMF.toMeasure {qH | ENNReal.ofReal ε < cqError P qT qH} ≤ 1 :=
    prob_le_one
  constructor
  · intro h
    exact tsub_le_tsub_left h 1
  · intro h
    have hle := add_le_add_left h (outPMF.toMeasure {qH | ENNReal.ofReal ε < cqError P qT qH})
    rw [tsub_add_cancel_of_le hμ1, add_comm] at hle
    exact ENNReal.le_of_add_le_add_right (by finiteness)
      (calc
        outPMF.toMeasure {qH | ENNReal.ofReal ε < cqError P qT qH} + (1 - ENNReal.ofReal δ)
            ≤ 1 := hle
        _ = ENNReal.ofReal δ + (1 - ENNReal.ofReal δ) := (add_tsub_cancel_of_le hδ1).symm)

/-- A PAC learning algorithm for `k`-ary CQs is *sample-efficient* if it admits a polynomially
bounded sample-size function `m`. -/
def IsSampleEfficientPACLearningAlgorithm (k : ℕ) (A : CQAlgorithm k) : Prop :=
  ∃ m, IsPolyBoundedSampleSize m ∧ IsPACLearningAlgorithm k A m

theorem isSampleEfficientPACLearningAlgorithm_iff {k : ℕ} {A : CQAlgorithm k} :
    IsSampleEfficientPACLearningAlgorithm k A ↔
      ∃ m, IsPolyBoundedSampleSize m ∧ IsPACLearningAlgorithm k A m := by rfl

/-- A fitting algorithm operating across all CQ arities `k : ℕ`. -/
structure MultiArityCQAlgorithm where
  /-- Component algorithm for each query arity `k`. -/
  toArity : (k : ℕ) → CQAlgorithm k

/-- Sample-efficient PAC learnability for a multi-arity CQ algorithm. -/
def IsSampleEfficientPACLearningAlgorithmAllArities (A : MultiArityCQAlgorithm) : Prop :=
  ∃ m, IsPolyBoundedSampleSize m ∧ ∀ k, IsPACLearningAlgorithm k (A.toArity k) m

theorem isSampleEfficientPACLearningAlgorithmAllArities_iff {A : MultiArityCQAlgorithm} :
    IsSampleEfficientPACLearningAlgorithmAllArities A ↔
      ∃ m, IsPolyBoundedSampleSize m ∧ ∀ k, IsPACLearningAlgorithm k (A.toArity k) m := by rfl

theorem IsPACLearningAlgorithm.fail_le {k : ℕ} {A : CQAlgorithm k}
    {m : ℝ → ℝ → ℕ → ℕ → ℕ → ℕ} (h : IsPACLearningAlgorithm k A m)
    (ε δ : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (S : Schema.{0}) [Fintype S.Rel] (sQ sE : ℕ)
    (P : PMF (DataExample S ℕ k)) (hP : ∀ e ∈ P.support, e.inst.size ≤ sE)
    (qT : ConjunctiveQuery S ℕ k) (hqT : qT.size ≤ sQ)
    (N : ℕ) (hN : m δ⁻¹ ε⁻¹ S.size sQ sE ≤ N) :
    PMF.toMeasure
      (PMF.bind (samplePMF P N) fun s ↦
        A.run S (labeledExamplesOfSample qT s) ⟨qT, self_fits_labeledExamplesOfSample qT s⟩)
      {qH | ENNReal.ofReal ε < cqError P qT qH} ≤ ENNReal.ofReal δ :=
  h ε δ hε0 hε1 hδ0 hδ1 S sQ sE P hP qT hqT N hN

end AlgorithmsAndPAC

section SmallestFittingPAC

private def factEquivSigma (S : Schema.{0}) (V : Type*) :
    Fact S V ≃ Σ r : S.Rel, Fin (S.arity r) → V where
  toFun f := ⟨f.rel, f.args⟩
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private local instance instFintypeFact (S : Schema.{0}) [Fintype S.Rel] (V : Type*) [Fintype V] :
    Fintype (Fact S V) :=
  Fintype.ofEquiv _ (factEquivSigma S V).symm

/-- Reconstruct a CQ concept from a finite code `(ans, optFacts)` over `Fin M`. -/
private noncomputable def conceptOfCode (S : Schema.{0}) (k sQ M : ℕ)
    (code : (Fin k → Fin M) × (Fin sQ → Option (Fact S (Fin M)))) :
    DataExample S ℕ k → Bool := by
  classical
  let facts : Finset (Fact S (Fin M)) :=
    Finset.univ.biUnion fun i : Fin sQ ↦
      match code.2 i with
      | none => ∅
      | some f => {f}
  let I : DatabaseInstance S (Fin M) := ⟨facts⟩
  exact if hsafe : ∀ i, code.1 i ∈ I.adom then
    fun e ↦ decide (ConjunctiveQuery.Eval ⟨I, code.1, hsafe⟩ e.inst e.tuple)
  else
    fun _ ↦ false

/-- Finite concept class of all `k`-ary CQs of size `≤ s_Q` over a finite schema `S`. -/
private noncomputable def smallCQConcepts (S : Schema.{0}) [Fintype S.Rel] (k sQ : ℕ) :
    Finset (DataExample S ℕ k → Bool) := by
  classical
  exact Finset.univ.image (conceptOfCode S k sQ (sQ * S.size + 1))

private theorem cqConcept_mem_smallCQConcepts {S : Schema.{0}} [Fintype S.Rel] {k sQ : ℕ}
    (q : ConjunctiveQuery S ℕ k) (hq : q.size ≤ sQ) :
    cqConcept q ∈ smallCQConcepts S k sQ := by
  classical
  obtain ⟨q', hq'size, heq⟩ := q.exists_equiv_fin_of_size_le hq
  let M : ℕ := sQ * S.size + 1
  have hcard : q'.body.facts.card ≤ sQ := by
    rwa [← DatabaseInstance.size_eq_card, ← ConjunctiveQuery.size_eq_body_size]
  let eqv := q'.body.facts.equivFin
  let optFacts : Fin sQ → Option (Fact S (Fin M)) := fun i ↦
    if hi : i.val < q'.body.facts.card then some (eqv.symm ⟨i.val, hi⟩).1 else none
  have hfacts_eq : (Finset.univ.biUnion fun i : Fin sQ ↦
      match optFacts i with | none => ∅ | some f => {f}) = q'.body.facts := by
    ext f
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hf⟩
      dsimp only [optFacts] at hf
      split_ifs at hf with hi
      · rw [Finset.mem_singleton] at hf
        subst hf
        exact (eqv.symm ⟨i.val, hi⟩).2
      · exact (Finset.notMem_empty _ hf).elim
    · intro hf
      let idx := eqv ⟨f, hf⟩
      refine ⟨⟨idx.val, lt_of_lt_of_le idx.isLt hcard⟩, ?_⟩
      dsimp only [optFacts]
      rw [dite_eq_left idx.isLt]
      simp only [Fin.eta, Equiv.symm_apply_apply, Finset.mem_singleton, idx]
  have hconcept_eq : conceptOfCode S k sQ M (q'.ans, optFacts) = cqConcept q := by
    unfold conceptOfCode
    have hI : (⟨Finset.univ.biUnion fun i : Fin sQ ↦
        match optFacts i with | none => ∅ | some f => {f}⟩ : DatabaseInstance S (Fin M)) =
        q'.body := DatabaseInstance.ext hfacts_eq
    have hsafe : ∀ i, q'.ans i ∈ (⟨Finset.univ.biUnion fun j : Fin sQ ↦
        match optFacts j with | none => ∅ | some f => {f}⟩ : DatabaseInstance S (Fin M)).adom := by
      rw [hI]
      exact q'.ans_mem_adom
    rw [dite_eq_left hsafe]
    funext e
    have hq_eq : (⟨⟨Finset.univ.biUnion fun j : Fin sQ ↦
        match optFacts j with | none => ∅ | some f => {f}⟩, q'.ans, hsafe⟩ :
        ConjunctiveQuery S (Fin M) k) = q' := ConjunctiveQuery.ext hI rfl
    rw [hq_eq]
    simp only [cqConcept, decide_eq_decide]
    exact (heq.eval_iff e.inst e.tuple).symm
  unfold smallCQConcepts
  rw [← hconcept_eq]
  exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

private theorem card_smallCQConcepts_le (S : Schema.{0}) [Fintype S.Rel] (k sQ : ℕ) :
    (smallCQConcepts S k sQ).card ≤
      (sQ * S.size + 1) ^ k * ((S.size + 1) * (sQ * S.size + 1) ^ S.size) ^ sQ := by
  classical
  let M : ℕ := sQ * S.size + 1
  have hM1 : 1 ≤ M := Nat.succ_le_succ (Nat.zero_le _)
  have hfactCard : Fintype.card (Fact S (Fin M)) ≤ S.size * M ^ S.size := by
    rw [Fintype.card_congr (factEquivSigma S (Fin M)), Fintype.card_sigma]
    calc
      ∑ r : S.Rel, Fintype.card (Fin (S.arity r) → Fin M)
          = ∑ r : S.Rel, M ^ S.arity r := by simp [Fintype.card_fin]
      _ ≤ ∑ _r : S.Rel, M ^ S.size :=
          Finset.sum_le_sum fun r _ ↦ Nat.pow_le_pow_right hM1 (S.arity_le_size r)
      _ = Fintype.card S.Rel * M ^ S.size := Finset.sum_const_nat fun _ _ ↦ rfl
      _ ≤ S.size * M ^ S.size := Nat.mul_le_mul_right _ S.card_le_size
  have hoptCard : Fintype.card (Option (Fact S (Fin M))) ≤ (S.size + 1) * M ^ S.size := by
    have h1 : 1 ≤ M ^ S.size := Nat.one_le_pow _ _ hM1
    calc
      Fintype.card (Option (Fact S (Fin M))) = Fintype.card (Fact S (Fin M)) + 1 :=
        Fintype.card_option
      _ ≤ S.size * M ^ S.size + M ^ S.size := Nat.add_le_add hfactCard h1
      _ = (S.size + 1) * M ^ S.size := by ring
  unfold smallCQConcepts
  refine Finset.card_image_le.trans ?_
  calc
    Fintype.card ((Fin k → Fin M) × (Fin sQ → Option (Fact S (Fin M))))
        = M ^ k * (Fintype.card (Option (Fact S (Fin M)))) ^ sQ := by
          simp [Fintype.card_prod, Fintype.card_fin]
    _ ≤ M ^ k * ((S.size + 1) * M ^ S.size) ^ sQ :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hoptCard sQ)

private theorem log_card_smallCQConcepts_le (S : Schema.{0}) [Fintype S.Rel] (k sQ : ℕ) :
    Real.log (smallCQConcepts S k sQ).card ≤
      (k : ℝ) * ((sQ : ℝ) * (S.size : ℝ) + 1) +
        (sQ : ℝ) * ((S.size : ℝ) + 1) +
        (sQ : ℝ) * (S.size : ℝ) * ((sQ : ℝ) * (S.size : ℝ) + 1) := by
  let M : ℕ := sQ * S.size + 1
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hSpos : (0 : ℝ) < (S.size : ℝ) + 1 := by positivity
  by_cases hzero : (smallCQConcepts S k sQ).card = 0
  · rw [hzero, Nat.cast_zero, Real.log_zero]
    positivity
  · have hpos : (0 : ℝ) < ((smallCQConcepts S k sQ).card : ℝ) :=
      Nat.cast_pos.2 (Nat.pos_of_ne_zero hzero)
    have hboundNat := card_smallCQConcepts_le S k sQ
    have hbound : ((smallCQConcepts S k sQ).card : ℝ) ≤
        (M : ℝ) ^ k * (((S.size : ℝ) + 1) * (M : ℝ) ^ S.size) ^ sQ := by
      exact_mod_cast hboundNat
    have hlogM : Real.log (M : ℝ) ≤ (M : ℝ) :=
      (Real.log_le_sub_one_of_pos hMpos).trans (by linarith)
    have hlogS : Real.log ((S.size : ℝ) + 1) ≤ (S.size : ℝ) + 1 :=
      (Real.log_le_sub_one_of_pos hSpos).trans (by linarith)
    calc
      Real.log ((smallCQConcepts S k sQ).card : ℝ)
          ≤ Real.log ((M : ℝ) ^ k * (((S.size : ℝ) + 1) * (M : ℝ) ^ S.size) ^ sQ) :=
        Real.log_le_log hpos hbound
      _ = (k : ℝ) * Real.log (M : ℝ) +
          (sQ : ℝ) * (Real.log ((S.size : ℝ) + 1) + (S.size : ℝ) * Real.log (M : ℝ)) := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
          Real.log_mul (by positivity) (by positivity), Real.log_pow]
      _ ≤ (k : ℝ) * (M : ℝ) + (sQ : ℝ) * (((S.size : ℝ) + 1) + (S.size : ℝ) * (M : ℝ)) := by
        gcongr
      _ = (k : ℝ) * ((sQ : ℝ) * (S.size : ℝ) + 1) +
          (sQ : ℝ) * ((S.size : ℝ) + 1) +
          (sQ : ℝ) * (S.size : ℝ) * ((sQ : ℝ) * (S.size : ℝ) + 1) := by
        simp only [M, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
        ring

/-- **Theorem 1** (`\cite{IPL24:PAC}`, ten Cate, Dalmau, Funk, Lutz, IPL 2024):
Any fitting algorithm for `k`-ary CQs that always produces a smallest fitting CQ is a
sample-efficient PAC learning algorithm. -/
theorem smallest_fitting_is_sample_efficient_pac (k : ℕ) (A : CQAlgorithm k)
    (hA : A.IsSmallestFitting) :
    IsSampleEfficientPACLearningAlgorithm k A := by
  let polyExpr : ℝ → ℝ → ℕ → ℕ → ℕ → ℝ := fun invδ invε sS sQ _ ↦
    invε * ((k : ℝ) * ((sQ : ℝ) * (sS : ℝ) + 1) + (sQ : ℝ) * ((sS : ℝ) + 1) +
      (sQ : ℝ) * (sS : ℝ) * ((sQ : ℝ) * (sS : ℝ) + 1) + invδ)
  let m : ℝ → ℝ → ℕ → ℕ → ℕ → ℕ := fun invδ invε sS sQ sE ↦
    Nat.ceil (polyExpr invδ invε sS sQ sE)
  refine ⟨m, ?_, ?_⟩
  · -- Polynomial upper bound via `MvPolynomial (Fin 5) ℝ`
    open MvPolynomial in
    refine ⟨X 1 * (C (k : ℝ) * (X 3 * X 2 + 1) + X 3 * (X 2 + 1) +
        X 3 * X 2 * (X 3 * X 2 + 1) + X 0) + 1, ?_⟩
    intro invδ invε sS sQ sE hδ hε
    have hnonneg : 0 ≤ polyExpr invδ invε sS sQ sE := by
      have hδ0 : 0 ≤ invδ := by linarith
      have hε0 : 0 ≤ invε := by linarith
      dsimp only [polyExpr]
      positivity
    have hceil : (m invδ invε sS sQ sE : ℝ) ≤ polyExpr invδ invε sS sQ sE + 1 :=
      (Nat.ceil_lt_add_one hnonneg).le
    refine hceil.trans_eq ?_
    simp [polyExpr, MvPolynomial.eval_X]
  · -- PAC bound via `CslibFrontier.MachineLearning.PACLearning.FiniteClass`
    intro ε δ hε0 _ hδ0 _ S _ sQ sE P _ qT hqT N hN
    let H := smallCQConcepts S k sQ
    let D := labeledDist P qT
    let outPMF : PMF (ConjunctiveQuery S ℕ k) :=
      PMF.bind (samplePMF P N) fun s ↦
        A.run S (labeledExamplesOfSample qT s) ⟨qT, self_fits_labeledExamplesOfSample qT s⟩
    let BadSample : Set (Fin N → DataExample S ℕ k) :=
      {s | ∃ h ∈ H, ENNReal.ofReal ε < Cslib.MachineLearning.PACLearning.error D h ∧
        ∀ i : Fin N, h (s i) = cqConcept qT (s i)}
    have hout_le : outPMF.toMeasure {qH | ENNReal.ofReal ε < cqError P qT qH} ≤
        (samplePMF P N).toMeasure BadSample := by
      rw [PMF.toMeasure_bind_apply (samplePMF P N) _ _ (MeasurableSet.of_discrete),
        PMF.toMeasure_apply_eq_tsum]
      refine tsum_le_tsum (fun s ↦ ?_)
      by_cases hs : s ∈ BadSample
      · rw [Set.indicator_of_mem hs]
        exact mul_le_of_le_one_right zero_le prob_le_one
      · rw [Set.indicator_of_notMem hs]
        have hzero : (A.run S (labeledExamplesOfSample qT s)
            ⟨qT, self_fits_labeledExamplesOfSample qT s⟩).toMeasure
            {qH | ENNReal.ofReal ε < cqError P qT qH} = 0 := by
          rw [PMF.toMeasure_apply_eq_zero_iff _ (MeasurableSet.of_discrete)]
          rw [Set.disjoint_iff]
          rintro qH ⟨hqHsupp, hqHerr⟩
          apply hs
          have hqHfits : qH.Fits (labeledExamplesOfSample qT s) :=
            hA.1 S _ _ qH hqHsupp
          have hqHsize : qH.size ≤ sQ :=
            (hA.2 S _ _ qH hqHsupp qT (self_fits_labeledExamplesOfSample qT s)).trans hqT
          refine ⟨cqConcept qH, cqConcept_mem_smallCQConcepts qH hqHsize, hqHerr,
            (fits_labeledExamplesOfSample_iff qH qT s).1 hqHfits⟩
        rw [hzero, mul_zero]
    have hbad_meas : MeasurableSet
        {S_lbl : Cslib.MachineLearning.PACLearning.LabeledSample (DataExample S ℕ k) Bool N |
          ∃ h ∈ H, ENNReal.ofReal ε < Cslib.MachineLearning.PACLearning.error D h ∧
            ∀ i : Fin N, h (S_lbl i).1 = (S_lbl i).2} := by
      have _ : Countable S.Rel := Finite.to_countable
      exact Set.Countable.measurableSet (Set.to_countable _)
    have hmap_eq : (samplePMF P N).toMeasure BadSample =
        Measure.pi (fun _ : Fin N ↦ D)
          {S_lbl : Cslib.MachineLearning.PACLearning.LabeledSample (DataExample S ℕ k) Bool N |
            ∃ h ∈ H, ENNReal.ofReal ε < Cslib.MachineLearning.PACLearning.error D h ∧
              ∀ i : Fin N, h (S_lbl i).1 = (S_lbl i).2} := by
      have _ : Countable S.Rel := Finite.to_countable
      rw [← toMeasure_samplePMF_map_labeled P qT N,
        Measure.map_apply (measurable_of_countable _) hbad_meas]
      rfl
    have hunion :=
      Cslib.MachineLearning.PACLearning.measure_pi_exists_consistent_lt_error_le_card_mul_pow
        (H := H) (fun _ _ ↦ measurableSet_prod_bool _) D (m := N) (ENNReal.ofReal ε)
    have hlog_le : Real.log (H.card : ℝ) + Real.log δ⁻¹ ≤ ε * (N : ℝ) := by
      have hlogδ : Real.log δ⁻¹ ≤ δ⁻¹ :=
        (Real.log_le_sub_one_of_pos (inv_pos.2 hδ0)).trans (by linarith)
      have hlogH := log_card_smallCQConcepts_le S k sQ
      have hNreal : polyExpr δ⁻¹ ε⁻¹ S.size sQ sE ≤ (N : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast hN)
      have hmul : ε * polyExpr δ⁻¹ ε⁻¹ S.size sQ sE ≤ ε * (N : ℝ) :=
        mul_le_mul_of_nonneg_left hNreal hε0.le
      have hsimp : ε * polyExpr δ⁻¹ ε⁻¹ S.size sQ sE =
          (k : ℝ) * ((sQ : ℝ) * (S.size : ℝ) + 1) + (sQ : ℝ) * ((S.size : ℝ) + 1) +
            (sQ : ℝ) * (S.size : ℝ) * ((sQ : ℝ) * (S.size : ℝ) + 1) + δ⁻¹ := by
        dsimp only [polyExpr]
        field_simp [hε0.ne']
      linarith
    have hoccam := Cslib.MachineLearning.PACLearning.natCast_mul_one_sub_ofReal_pow_le
      (n := H.card) (m := N) hε0.le hδ0 hlog_le
    exact hout_le.trans (hmap_eq.le.trans (hunion.trans hoccam))

end SmallestFittingPAC

section NonVacuityAlgorithms

/-- Non-vacuity witness for Theorem 1: a smallest-fitting algorithm exists for every arity `k`. -/
theorem exists_smallestFittingAlg (k : ℕ) :
    ∃ A : CQAlgorithm k, A.IsSmallestFitting := by
  classical
  let pick : (S : Schema.{0}) → [Fintype S.Rel] → (E : LabeledExamples S ℕ k) →
      (∃ q : ConjunctiveQuery S ℕ k, q.Fits E) → ConjunctiveQuery S ℕ k := fun _ _ E hEx ↦
    have hexN : ∃ n : ℕ, ∃ q : ConjunctiveQuery _ ℕ k, q.Fits E ∧ q.size = n :=
      ⟨hEx.choose.size, hEx.choose, hEx.choose_spec, rfl⟩
    (Nat.find_spec hexN).choose
  refine ⟨⟨fun S _ E hEx ↦ PMF.pure (pick S E hEx)⟩, ?_, ?_⟩
  · intro S _ E hEx q hq
    rw [PMF.support_pure, Set.mem_singleton_iff] at hq
    subst hq
    have hexN : ∃ n : ℕ, ∃ q' : ConjunctiveQuery S ℕ k, q'.Fits E ∧ q'.size = n :=
      ⟨hEx.choose.size, hEx.choose, hEx.choose_spec, rfl⟩
    exact (Nat.find_spec hexN).choose_spec.1
  · intro S _ E hEx q hq q' hq'
    rw [PMF.support_pure, Set.mem_singleton_iff] at hq
    subst hq
    have hexN : ∃ n : ℕ, ∃ q₁ : ConjunctiveQuery S ℕ k, q₁.Fits E ∧ q₁.size = n :=
      ⟨hEx.choose.size, hEx.choose, hEx.choose_spec, rfl⟩
    rw [(Nat.find_spec hexN).choose_spec.2]
    exact Nat.find_min' hexN ⟨q', hq', rfl⟩

/-- Non-vacuity witness for Theorem 5: a most-specific fitting algorithm exists for every `k`. -/
theorem exists_mostSpecificFittingAlg (k : ℕ) :
    ∃ A : CQAlgorithm k, A.IsMostSpecificFittingAlg := by
  classical
  refine ⟨⟨fun S _ E hEx ↦
    PMF.pure (exists_mostSpecificFitting_of_exists_fitting E hEx).choose⟩, ?_, ?_⟩
  · intro S _ E hEx q hq
    rw [PMF.support_pure, Set.mem_singleton_iff] at hq
    subst hq
    exact (exists_mostSpecificFitting_of_exists_fitting E hEx).choose_spec.fits
  · intro S _ E hEx q hq
    rw [PMF.support_pure, Set.mem_singleton_iff] at hq
    subst hq
    exact (exists_mostSpecificFitting_of_exists_fitting E hEx).choose_spec

/-- Non-vacuity witness for Theorem 4: a strongly most-general fitting algorithm exists for
every arity `k`. -/
theorem exists_stronglyMostGeneralFittingAlg (k : ℕ) :
    ∃ A : CQAlgorithm k, A.IsStronglyMostGeneralFittingAlg := by
  classical
  refine ⟨⟨fun S _ E hEx ↦
    if h : ∃ q₀ : ConjunctiveQuery S ℕ k, IsStronglyMostGeneralFitting q₀ E then
      PMF.pure h.choose
    else
      PMF.pure hEx.choose⟩, ?_, ?_⟩
  · intro S _ E hEx q hq
    dsimp only at hq
    split_ifs at hq with h
    · rw [PMF.support_pure, Set.mem_singleton_iff] at hq
      subst hq
      exact h.choose_spec.fits
    · rw [PMF.support_pure, Set.mem_singleton_iff] at hq
      subst hq
      exact hEx.choose_spec
  · intro S _ E hEx hsmg q hq
    dsimp only at hq
    rw [dite_eq_left hsmg, PMF.support_pure, Set.mem_singleton_iff] at hq
    subst hq
    exact hsmg.choose_spec

/-- Non-vacuity witness for weakly most-general fitting algorithms. -/
theorem exists_weaklyMostGeneralFittingAlg (k : ℕ) :
    ∃ A : CQAlgorithm k, A.IsWeaklyMostGeneralFittingAlg := by
  classical
  refine ⟨⟨fun S _ E hEx ↦
    if h : ∃ q₀ : ConjunctiveQuery S ℕ k, IsWeaklyMostGeneralFitting q₀ E then
      PMF.pure h.choose
    else
      PMF.pure hEx.choose⟩, ?_, ?_⟩
  · intro S _ E hEx q hq
    dsimp only at hq
    split_ifs at hq with h
    · rw [PMF.support_pure, Set.mem_singleton_iff] at hq
      subst hq
      exact h.choose_spec.fits
    · rw [PMF.support_pure, Set.mem_singleton_iff] at hq
      subst hq
      exact hEx.choose_spec
  · intro S _ E hEx hw q hq
    dsimp only at hq
    rw [dite_eq_left hw, PMF.support_pure, Set.mem_singleton_iff] at hq
    subst hq
    exact hw.choose_spec

/-- Non-vacuity witness for minimal-basis most-general fitting algorithms. -/
theorem exists_minimalBasisMostGeneralFittingAlg (k : ℕ) :
    ∃ A : CQAlgorithm k, A.IsMinimalBasisMostGeneralFittingAlg := by
  classical
  have hminBasis : ∀ (S : Schema.{0}) [Fintype S.Rel] (E : LabeledExamples S ℕ k)
      (_hEx : ∃ q : ConjunctiveQuery S ℕ k, q.Fits E)
      (_hb : ∃ qs : Finset (ConjunctiveQuery S ℕ k), IsBasisMostGeneralFittings qs E),
      ∃ q : ConjunctiveQuery S ℕ k, ∃ qs : Finset (ConjunctiveQuery S ℕ k),
        IsBasisMostGeneralFittings qs E ∧
        (∀ qs' ⊂ qs, ¬ IsBasisMostGeneralFittings qs' E) ∧ q ∈ qs := by
    intro S _ E ⟨q₁, hq₁⟩ ⟨qs₀, hqs₀⟩
    have hexN : ∃ n : ℕ, ∃ qs : Finset (ConjunctiveQuery S ℕ k),
        IsBasisMostGeneralFittings qs E ∧ qs.card = n := ⟨qs₀.card, qs₀, hqs₀, rfl⟩
    obtain ⟨qs, hqs, hcard⟩ := Nat.find_spec hexN
    obtain ⟨q, hqmem, _⟩ := hqs.exists_contained hq₁
    refine ⟨q, qs, hqs, fun qs' hss hqs' ↦ ?_, hqmem⟩
    have hlt : qs'.card < Nat.find hexN := hcard ▸ Finset.card_lt_card hss
    exact Nat.find_min hexN hlt ⟨qs', hqs', rfl⟩
  refine ⟨⟨fun S _ E hEx ↦
    if h : ∃ qs : Finset (ConjunctiveQuery S ℕ k), IsBasisMostGeneralFittings qs E then
      PMF.pure (hminBasis S E hEx h).choose
    else
      PMF.pure hEx.choose⟩, ?_, ?_⟩
  · intro S _ E hEx q hq
    dsimp only at hq
    split_ifs at hq with h
    · rw [PMF.support_pure, Set.mem_singleton_iff] at hq
      subst hq
      obtain ⟨qs, hqs, hmin, hqmem⟩ := (hminBasis S E hEx h).choose_spec
      exact (weaklyMostGeneral_of_minimal_basis hqs hmin hqmem).fits
    · rw [PMF.support_pure, Set.mem_singleton_iff] at hq
      subst hq
      exact hEx.choose_spec
  · intro S _ E hEx hb q hq
    dsimp only at hq
    rw [dite_eq_left hb, PMF.support_pure, Set.mem_singleton_iff] at hq
    subst hq
    exact (hminBasis S E hEx hb).choose_spec

end NonVacuityAlgorithms

end Papers.arxiv_2312_03407
