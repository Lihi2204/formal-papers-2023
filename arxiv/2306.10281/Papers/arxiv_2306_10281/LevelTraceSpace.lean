module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diptarka Chakraborty, Sourav Chakraborty,
   Gunjan Kumar, Kuldeep S. Meel, "Approximate Model Counting: Is SAT Oracle More Powerful than
   NP Oracle?", arXiv:2306.10281, https://arxiv.org/abs/2306.10281, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2023.129. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2306_10281.ConditionalMutualInfo
public import Papers.arxiv_2306_10281.InformationBounds
public import Papers.arxiv_2306_10281.SemiObliviousDefs
public import TauCeti.MeasureTheory.MeasurableSpace.Option

import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Joint Level--Trace Probability Space and Random Variables

This module constructs under standard Lean axioms the joint probability space over uniformly
chosen solution-count levels $\ell \in L$ and execution traces of a deterministic semi-oblivious
model counter, together with the level, step-configuration, concentration-regime, and augmented
trace random variables used in Section 3.3 of *Approximate Model Counting: Is SAT Oracle More
Powerful than NP Oracle?* (`arXiv:2306.10281v1`).

## Main declarations

- `Papers.arxiv_2306_10281.levelTracePMF`, `Papers.arxiv_2306_10281.levelTraceMeasure`,
  `Papers.arxiv_2306_10281.instIsProbabilityMeasureLevelTraceMeasure`: joint probability mass
  function and probability measure over `↥L × StepTrace n q`.
- `Papers.arxiv_2306_10281.levelRV`, `Papers.arxiv_2306_10281.stepConfigRV`,
  `Papers.arxiv_2306_10281.configTupleRV`, `Papers.arxiv_2306_10281.regimeIndRV`,
  `Papers.arxiv_2306_10281.augTraceRV`, `Papers.arxiv_2306_10281.augPrefixRV`: random
  variables for the level, step configurations, concentration-regime indicators, and augmented
  traces and prefixes, with measurability and evaluation lemmas.
- `Papers.arxiv_2306_10281.levelTraceMeasure_level_and_configTuple`,
  `Papers.arxiv_2306_10281.levelTraceMeasure_errorProb_eq`,
  `Papers.arxiv_2306_10281.condFiberPMF_levelRV_configTupleRV`,
  `Papers.arxiv_2306_10281.mutualInfoRV_configTupleRV_le_augTraceRV`: conditioning and
  data-processing identities linking `configTupleRV` to `augTraceRV`.

## Source correspondence

Formalizes Section 3.3 (`mainfile.tex`, lines 664--702) of Diptarka Chakraborty, Sourav
Chakraborty, Gunjan Kumar, and Kuldeep S. Meel, *Approximate Model Counting: Is SAT Oracle More
Powerful than NP Oracle?* (`arXiv:2306.10281v1`).

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory Set

namespace Papers.arxiv_2306_10281

/-! ### 1. Joint Level--Trace Probability Space and Random Variables -/

section LevelTraceSpace

/-- Joint `PMF` over a uniformly chosen level `ℓ ∈ L` and the resulting length-`q` trace of a
deterministic semi-oblivious counter `D` on `φ ℓ.val`. -/
def levelTracePMF {n q : ℕ} (L : Finset ℕ) (hL : L.Nonempty)
    (D : DetSemiObliviousCounter n q) (φ : ℕ → BooleanCircuit.Formula (Fin n)) :
    PMF (↥L × StepTrace n q) :=
  (uniformFinsetPMF L.attach (Finset.attach_nonempty_iff.mpr hL)).bind fun ℓ ↦
    (D.runTrace (φ ℓ.val)).map fun tr ↦ (ℓ, tr)

/-- Definitional unfolding of `levelTracePMF`. -/
lemma levelTracePMF_def {n q : ℕ} (L : Finset ℕ) (hL : L.Nonempty)
    (D : DetSemiObliviousCounter n q) (φ : ℕ → BooleanCircuit.Formula (Fin n)) :
    levelTracePMF L hL D φ =
      (uniformFinsetPMF L.attach (Finset.attach_nonempty_iff.mpr hL)).bind fun ℓ ↦
        (D.runTrace (φ ℓ.val)).map fun tr ↦ (ℓ, tr) := by rfl

/-- Pointwise evaluation of `levelTracePMF` at `(ℓ, tr)`. -/
@[simp]
theorem levelTracePMF_apply {n q : ℕ} (L : Finset ℕ) (hL : L.Nonempty)
    (D : DetSemiObliviousCounter n q) (φ : ℕ → BooleanCircuit.Formula (Fin n))
    (ℓ : ↥L) (tr : StepTrace n q) :
    levelTracePMF L hL D φ (ℓ, tr) =
      (Fintype.card ↥L : ℝ≥0∞)⁻¹ * D.runTrace (φ ℓ.val) tr := by
  rw [levelTracePMF_def, PMF.bind_apply, tsum_eq_single ℓ]
  · rw [uniformFinsetPMF_apply, ite_eq_left (Finset.mem_attach L ℓ), Finset.card_attach,
      Fintype.card_coe, PMF.map_apply, tsum_eq_single tr]
    · simp only [↓reduceIte]
    · exact fun _ htr' ↦ ite_eq_right fun heq ↦ htr' (Prod.ext_iff.mp heq).2.symm
  · intro ℓ' hℓ'
    rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun _ ↦ ite_eq_right fun heq ↦
      hℓ' (Prod.ext_iff.mp heq).1.symm, mul_zero]

/-- Probability measure on `↥L × StepTrace n q` induced by `levelTracePMF`. -/
def levelTraceMeasure {n q : ℕ} (L : Finset ℕ) (hL : L.Nonempty)
    (D : DetSemiObliviousCounter n q) (φ : ℕ → BooleanCircuit.Formula (Fin n)) :
    Measure (↥L × StepTrace n q) :=
  (levelTracePMF L hL D φ).toMeasure

/-- Definitional unfolding of `levelTraceMeasure`. -/
lemma levelTraceMeasure_def {n q : ℕ} (L : Finset ℕ) (hL : L.Nonempty)
    (D : DetSemiObliviousCounter n q) (φ : ℕ → BooleanCircuit.Formula (Fin n)) :
    levelTraceMeasure L hL D φ = (levelTracePMF L hL D φ).toMeasure := by rfl

/-- `levelTraceMeasure` is a probability measure. -/
instance instIsProbabilityMeasureLevelTraceMeasure {n q : ℕ} (L : Finset ℕ) (hL : L.Nonempty)
    (D : DetSemiObliviousCounter n q) (φ : ℕ → BooleanCircuit.Formula (Fin n)) :
    IsProbabilityMeasure (levelTraceMeasure L hL D φ) := by
  rw [levelTraceMeasure_def]; infer_instance

private lemma measurableSingletonClass_option_boolFun (n : ℕ) :
    MeasurableSingletonClass (Option (Fin n → Bool)) := ⟨fun o ↦ by
  cases o with
  | none => exact Option.measurableSet_none
  | some x =>
    simpa only [Set.image_singleton] using
      Option.measurableEmbedding_some.measurableSet_image.mpr (measurableSet_singleton x)⟩

/-- Every function out of `↥L × StepTrace n q` into any measurable space is measurable. -/
theorem measurable_of_levelTrace {n q : ℕ} {L : Finset ℕ} {α : Type*} [MeasurableSpace α]
    (f : ↥L × StepTrace n q → α) : Measurable f := by
  let _ := measurableSingletonClass_option_boolFun n; exact measurable_of_countable f

private lemma measurableSet_singleton_levelTrace {n q : ℕ} {L : Finset ℕ}
    (ω : ↥L × StepTrace n q) : MeasurableSet ({ω} : Set (↥L × StepTrace n q)) := by
  let _ := measurableSingletonClass_option_boolFun n; exact measurableSet_singleton ω

/-- Singleton evaluation of `levelTraceMeasure`. -/
@[simp]
theorem levelTraceMeasure_apply_singleton {n q : ℕ} (L : Finset ℕ) (hL : L.Nonempty)
    (D : DetSemiObliviousCounter n q) (φ : ℕ → BooleanCircuit.Formula (Fin n))
    (ℓ : ↥L) (tr : StepTrace n q) :
    levelTraceMeasure L hL D φ {(ℓ, tr)} =
      (Fintype.card ↥L : ℝ≥0∞)⁻¹ * D.runTrace (φ ℓ.val) tr := by
  rw [levelTraceMeasure_def,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton_levelTrace (ℓ, tr)),
    levelTracePMF_apply]

/-- Level random variable `X = ℓ` on `↥L × StepTrace n q`. -/
def levelRV {n q : ℕ} {L : Finset ℕ} : ↥L × StepTrace n q → ↥L := Prod.fst

/-- Definitional unfolding of `levelRV`. -/
lemma levelRV_def {n q : ℕ} {L : Finset ℕ} :
    (levelRV : ↥L × StepTrace n q → ↥L) = Prod.fst := by rfl

/-- Pointwise evaluation of `levelRV`. -/
@[simp]
lemma levelRV_apply {n q : ℕ} {L : Finset ℕ} (ω : ↥L × StepTrace n q) :
    levelRV ω = ω.1 := by rfl

/-- `levelRV` is measurable. -/
@[fun_prop]
theorem measurable_levelRV {n q : ℕ} {L : Finset ℕ} :
    Measurable (levelRV : ↥L × StepTrace n q → ↥L) := measurable_fst

/-- The pushforward of `(levelTracePMF L hL D φ).toMeasure` along `levelRV` is uniform on `↥L`. -/
@[simp]
theorem levelTraceMeasure_map_levelRV_singleton {n q : ℕ} {L : Finset ℕ} (hL : L.Nonempty)
    (D : DetSemiObliviousCounter n q) (φ : ℕ → BooleanCircuit.Formula (Fin n)) (ℓ : ↥L) :
    ((levelTracePMF L hL D φ).toMeasure.map (levelRV (n := n) (q := q) (L := L))) {ℓ} =
      (Fintype.card ↥L : ℝ≥0∞)⁻¹ := by
  rw [Measure.map_apply measurable_levelRV (measurableSet_singleton ℓ),
    PMF.toMeasure_apply _ (measurable_levelRV (measurableSet_singleton ℓ)),
    tsum_fintype, Fintype.sum_prod_type, Finset.sum_eq_single ℓ]
  · have hmem : ∀ tr, (ℓ, tr) ∈ levelRV (n := n) (q := q) (L := L) ⁻¹' ({ℓ} : Set ↥L) :=
      fun _ ↦ rfl
    simp_rw [Set.indicator_of_mem (hmem _), levelTracePMF_apply, ← Finset.mul_sum,
      (tsum_fintype _).symm.trans (D.runTrace (φ ℓ.val)).tsum_coe, mul_one]
  · exact fun ℓ' _ hℓ' ↦ Finset.sum_eq_zero fun tr _ ↦
      Set.indicator_of_notMem (fun hm : levelRV (n := n) (q := q) (L := L) (ℓ', tr) = ℓ ↦
        hℓ' hm) _
  · exact fun h ↦ absurd (Finset.mem_univ ℓ) h

/-- Step-`i` configuration random variable `Z_i`. -/
def stepConfigRV {n q : ℕ} {L : Finset ℕ} (i : Fin q) :
    ↥L × StepTrace n q → StepConfig i.val := fun ω ↦ configPrefix ω.2 i

/-- Definitional unfolding of `stepConfigRV`. -/
lemma stepConfigRV_def {n q : ℕ} {L : Finset ℕ} (i : Fin q) :
    (stepConfigRV i : ↥L × StepTrace n q → StepConfig i.val) =
      fun ω ↦ configPrefix ω.2 i := by rfl

/-- Pointwise evaluation of `stepConfigRV`. -/
@[simp]
lemma stepConfigRV_apply {n q : ℕ} {L : Finset ℕ} (i : Fin q) (ω : ↥L × StepTrace n q) :
    stepConfigRV i ω = configPrefix ω.2 i := by rfl

/-- `stepConfigRV` is measurable. -/
@[fun_prop]
theorem measurable_stepConfigRV {n q : ℕ} {L : Finset ℕ} (i : Fin q) :
    Measurable (stepConfigRV i : ↥L × StepTrace n q → StepConfig i.val) :=
  measurable_of_levelTrace _

/-- Full configuration-tuple random variable `(Z_0, ..., Z_{q-1})`. -/
def configTupleRV {n q : ℕ} {L : Finset ℕ} :
    ↥L × StepTrace n q → ((i : Fin q) → StepConfig i.val) := fun ω ↦ configPrefix ω.2

/-- Definitional unfolding of `configTupleRV`. -/
lemma configTupleRV_def {n q : ℕ} {L : Finset ℕ} :
    (configTupleRV : ↥L × StepTrace n q → ((i : Fin q) → StepConfig i.val)) =
      fun ω ↦ configPrefix ω.2 := by rfl

/-- Pointwise evaluation of `configTupleRV`. -/
@[simp]
lemma configTupleRV_apply {n q : ℕ} {L : Finset ℕ} (ω : ↥L × StepTrace n q) :
    configTupleRV ω = configPrefix ω.2 := by rfl

/-- `configTupleRV` is measurable. -/
@[fun_prop]
theorem measurable_configTupleRV {n q : ℕ} {L : Finset ℕ} :
    Measurable (configTupleRV : ↥L × StepTrace n q → ((i : Fin q) → StepConfig i.val)) :=
  measurable_of_levelTrace _

/-- Concentration-regime indicator random variable `Y_i`. -/
def regimeIndRV (n : ℕ) {q : ℕ} {L : Finset ℕ} (D : DetSemiObliviousCounter n q)
    (i : Fin q) : ↥L × StepTrace n q → Bool :=
  fun ω ↦ concRegimeIndicator n ω.1.val
    (D.policy.unseenTotalCard i (fun t ↦ configPrefix ω.2 ⟨t.val, lt_trans t.isLt i.isLt⟩))

/-- Definitional unfolding of `regimeIndRV`. -/
lemma regimeIndRV_def (n : ℕ) {q : ℕ} {L : Finset ℕ} (D : DetSemiObliviousCounter n q)
    (i : Fin q) :
    (regimeIndRV n D i : ↥L × StepTrace n q → Bool) =
      fun ω ↦ concRegimeIndicator n ω.1.val (D.policy.unseenTotalCard i
        (fun t ↦ configPrefix ω.2 ⟨t.val, lt_trans t.isLt i.isLt⟩)) := by rfl

/-- Pointwise evaluation of `regimeIndRV`. -/
@[simp]
lemma regimeIndRV_apply (n : ℕ) {q : ℕ} {L : Finset ℕ} (D : DetSemiObliviousCounter n q)
    (i : Fin q) (ω : ↥L × StepTrace n q) :
    regimeIndRV n D i ω = concRegimeIndicator n ω.1.val (D.policy.unseenTotalCard i
      (fun t ↦ configPrefix ω.2 ⟨t.val, lt_trans t.isLt i.isLt⟩)) := by rfl

/-- `regimeIndRV` is measurable. -/
@[fun_prop]
theorem measurable_regimeIndRV (n : ℕ) {q : ℕ} {L : Finset ℕ}
    (D : DetSemiObliviousCounter n q) (i : Fin q) :
    Measurable (regimeIndRV (L := L) n D i) := measurable_of_levelTrace _

/-- Augmented trace random variable `((Y_0, Z_0), ..., (Y_{q-1}, Z_{q-1}))`. -/
def augTraceRV (n : ℕ) {q : ℕ} {L : Finset ℕ} (D : DetSemiObliviousCounter n q) :
    ↥L × StepTrace n q → ((i : Fin q) → Bool × StepConfig i.val) :=
  fun ω i ↦ (regimeIndRV n D i ω, stepConfigRV i ω)

/-- Definitional unfolding of `augTraceRV`. -/
lemma augTraceRV_def (n : ℕ) {q : ℕ} {L : Finset ℕ} (D : DetSemiObliviousCounter n q) :
    (augTraceRV n D : ↥L × StepTrace n q → ((i : Fin q) → Bool × StepConfig i.val)) =
      fun ω i ↦ (regimeIndRV n D i ω, stepConfigRV i ω) := by rfl

/-- Pointwise evaluation of `augTraceRV`. -/
@[simp]
lemma augTraceRV_apply (n : ℕ) {q : ℕ} {L : Finset ℕ} (D : DetSemiObliviousCounter n q)
    (ω : ↥L × StepTrace n q) (i : Fin q) :
    augTraceRV n D ω i = (regimeIndRV n D i ω, stepConfigRV i ω) := by rfl

/-- `augTraceRV` is measurable. -/
@[fun_prop]
theorem measurable_augTraceRV (n : ℕ) {q : ℕ} {L : Finset ℕ}
    (D : DetSemiObliviousCounter n q) :
    Measurable (augTraceRV (L := L) n D) := measurable_of_levelTrace _

/-- Augmented prefix random variable `((Y_0, Z_0), ..., (Y_{i-1}, Z_{i-1}))`. -/
def augPrefixRV (n : ℕ) {q : ℕ} {L : Finset ℕ} (D : DetSemiObliviousCounter n q)
    (i : Fin q) : ↥L × StepTrace n q → ((t : Fin i.val) → Bool × StepConfig t.val) :=
  fun ω (t : Fin i.val) ↦ augTraceRV n D ω ⟨t.val, lt_trans t.isLt i.isLt⟩

/-- Definitional unfolding of `augPrefixRV`. -/
lemma augPrefixRV_def (n : ℕ) {q : ℕ} {L : Finset ℕ} (D : DetSemiObliviousCounter n q)
    (i : Fin q) :
    (augPrefixRV n D i : ↥L × StepTrace n q → ((t : Fin i.val) → Bool × StepConfig t.val)) =
      fun ω (t : Fin i.val) ↦ augTraceRV n D ω ⟨t.val, lt_trans t.isLt i.isLt⟩ := by rfl

/-- Pointwise evaluation of `augPrefixRV`. -/
@[simp]
lemma augPrefixRV_apply (n : ℕ) {q : ℕ} {L : Finset ℕ} (D : DetSemiObliviousCounter n q)
    (i : Fin q) (ω : ↥L × StepTrace n q) (t : Fin i.val) :
    augPrefixRV n D i ω t = augTraceRV n D ω ⟨t.val, lt_trans t.isLt i.isLt⟩ := by rfl

/-- `augPrefixRV` is measurable. -/
@[fun_prop]
theorem measurable_augPrefixRV (n : ℕ) {q : ℕ} {L : Finset ℕ}
    (D : DetSemiObliviousCounter n q) (i : Fin q) :
    Measurable (augPrefixRV (L := L) n D i) := measurable_of_levelTrace _

/-- Event measure of `{ω | ω.1 = ℓ ∧ configTupleRV ω ∈ S}` under `levelTracePMF.toMeasure`. -/
theorem levelTraceMeasure_level_and_configTuple {n q : ℕ} {L : Finset ℕ} (hL : L.Nonempty)
    (D : DetSemiObliviousCounter n q) (φ : ℕ → BooleanCircuit.Formula (Fin n))
    (ℓ : ↥L) (S : Set ((i : Fin q) → StepConfig i.val)) :
    (levelTracePMF L hL D φ).toMeasure
        {ω | levelRV (n := n) (q := q) (L := L) ω = ℓ ∧ configTupleRV ω ∈ S} =
      (Fintype.card ↥L : ℝ≥0∞)⁻¹ * (D.runConfigTrace (φ ℓ.val)).toOuterMeasure S := by
  classical
  let _ := measurableSingletonClass_option_boolFun n
  rw [PMF.toMeasure_apply _ .of_discrete, tsum_fintype, Fintype.sum_prod_type,
    Finset.sum_eq_single ℓ]
  · have hrow : (∑ tr : StepTrace n q,
        ({ω | levelRV (n := n) (q := q) (L := L) ω = ℓ ∧ configTupleRV ω ∈ S} : Set _).indicator
          (⇑(levelTracePMF L hL D φ)) (ℓ, tr)) =
        (Fintype.card ↥L : ℝ≥0∞)⁻¹ *
          ∑ tr : StepTrace n q, (configPrefix ⁻¹' S).indicator (⇑(D.runTrace (φ ℓ.val))) tr := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun tr _ ↦ ?_
      by_cases hm : configPrefix tr ∈ S <;> simp [hm]
    rw [hrow, DetSemiObliviousCounter.runConfigTrace_def, PMF.toOuterMeasure_apply, tsum_fintype]
    congr 1; simp_rw [Set.indicator_apply, Set.mem_preimage, PMF.map_apply, tsum_fintype]
    rw [← Finset.sum_fiberwise Finset.univ configPrefix]; refine Finset.sum_congr rfl fun c _ ↦ ?_
    by_cases hc : c ∈ S
    · simp only [Finset.sum_filter, ite_eq_left hc]; refine Finset.sum_congr rfl fun tr _ ↦ ?_
      by_cases hct : configPrefix tr = c <;> simp [hct, hc, Ne.symm]
    · rw [ite_eq_right hc, Finset.sum_filter, Finset.sum_congr rfl fun tr _ ↦ ?_,
        Finset.sum_const_zero]
      by_cases hct : configPrefix tr = c <;> simp [hct, hc]
  · exact fun ℓ' _ hℓ' ↦ Finset.sum_eq_zero fun tr _ ↦
      Set.indicator_of_notMem (fun hm : levelRV (n := n) (q := q) (L := L) (ℓ', tr) = ℓ ∧ _ ↦
        hℓ' hm.1) _
  · exact fun h ↦ absurd (Finset.mem_univ ℓ) h

/-- Joint failure probability of `D` over uniform `ℓ ∈ L` under `levelTracePMF.toMeasure`. -/
theorem levelTraceMeasure_errorProb_eq {n q : ℕ} {L : Finset ℕ} (hL : L.Nonempty)
    (D : DetSemiObliviousCounter n q) (φ : ℕ → BooleanCircuit.Formula (Fin n)) (ε : ℝ) :
    (levelTracePMF L hL D φ).toMeasure
        {ω | ¬ IsApproxEst (sol (φ ω.1.val)).card ε (D.policy.output (configTupleRV ω))} =
      ∑ ℓ : ↥L, (Fintype.card ↥L : ℝ≥0∞)⁻¹ * D.errorProb ε (φ ℓ.val) := by
  classical
  let _ := measurableSingletonClass_option_boolFun n
  let Eℓ : ↥L → Set (↥L × StepTrace n q) := fun ℓ ↦
    {ω | levelRV (n := n) (q := q) (L := L) ω = ℓ ∧
      configTupleRV ω ∈ D.policy.output ⁻¹' {est : ℝ | ¬ IsApproxEst (sol (φ ℓ.val)).card ε est}}
  have hpart : {ω : ↥L × StepTrace n q |
      ¬ IsApproxEst (sol (φ ω.1.val)).card ε (D.policy.output (configTupleRV ω))} =
      ⋃ ℓ : ↥L, Eℓ ℓ := by
    ext ω; simp only [Eℓ, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage, levelRV_apply]
    exact ⟨fun h ↦ ⟨ω.1, rfl, h⟩, fun ⟨ℓ, h1, h2⟩ ↦ h1 ▸ h2⟩
  have hdisj : Pairwise fun ℓ₁ ℓ₂ ↦ Disjoint (Eℓ ℓ₁) (Eℓ ℓ₂) := fun _ _ hne ↦
    Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.1.symm.trans h2.1)
  rw [hpart, measure_iUnion hdisj (fun _ ↦ .of_discrete), tsum_fintype]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [show Eℓ ℓ = _ from rfl, levelTraceMeasure_level_and_configTuple]
  simp only [DetSemiObliviousCounter.errorProb_def, DetSemiObliviousCounter.run_def,
    DetSemiObliviousCounter.runConfigTrace_def, PMF.toOuterMeasure_map_apply]; rfl

/-- Conditional distribution of `configTupleRV` given `levelRV = ℓ` is
`D.runConfigTrace (φ ℓ.val)`. -/
theorem condFiberPMF_levelRV_configTupleRV {n q : ℕ} {L : Finset ℕ} (hL : L.Nonempty)
    (D : DetSemiObliviousCounter n q) (φ : ℕ → BooleanCircuit.Formula (Fin n)) (ℓ : ↥L) :
    let P := (levelTracePMF L hL D φ).toMeasure
    let ρ := P.map fun ω ↦ (levelRV (n := n) (q := q) (L := L) ω, configTupleRV ω)
    have hℓ : ρ.fst {ℓ} ≠ 0 := by
      rw [Measure.fst_map_prodMk₀ measurable_levelRV.aemeasurable
        measurable_configTupleRV.aemeasurable, levelTraceMeasure_map_levelRV_singleton]
      exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
    condFiberPMF ρ ℓ hℓ = D.runConfigTrace (φ ℓ.val) := by
  intro P ρ hℓ; ext c
  have hfst : ρ.fst {ℓ} = (Fintype.card ↥L : ℝ≥0∞)⁻¹ := by
    rw [Measure.fst_map_prodMk₀ measurable_levelRV.aemeasurable
      measurable_configTupleRV.aemeasurable, levelTraceMeasure_map_levelRV_singleton]
  have hsingle : ρ {(ℓ, c)} = (Fintype.card ↥L : ℝ≥0∞)⁻¹ * (D.runConfigTrace (φ ℓ.val)) c := by
    rw [Measure.map_apply (measurable_levelRV.prodMk measurable_configTupleRV)
      (measurableSet_singleton (ℓ, c)),
      show (fun ω : ↥L × StepTrace n q ↦ (levelRV ω, configTupleRV ω)) ⁻¹' {(ℓ, c)} =
        {ω | levelRV (n := n) (q := q) (L := L) ω = ℓ ∧ configTupleRV ω ∈ ({c} : Set _)} by
          ext ω; simp [Prod.ext_iff],
      levelTraceMeasure_level_and_configTuple, PMF.toOuterMeasure_apply_singleton]
  have hcard0 : (Fintype.card ↥L : ℝ≥0∞) ≠ 0 :=
    have : Nonempty ↥L := ⟨ℓ⟩; Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [condFiberPMF_apply, hsingle, hfst, mul_right_comm, ENNReal.mul_inv_cancel
    (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)) (ENNReal.inv_ne_top.mpr hcard0), one_mul]

/-- Data-processing inequality:
$I(X; Z_0, \dots, Z_{q-1}) \le I(X; (Y_0, Z_0), \dots, (Y_{q-1}, Z_{q-1}))$. -/
theorem mutualInfoRV_configTupleRV_le_augTraceRV {n q : ℕ} {L : Finset ℕ} (hL : L.Nonempty)
    (D : DetSemiObliviousCounter n q) (φ : ℕ → BooleanCircuit.Formula (Fin n)) :
    let P := (levelTracePMF L hL D φ).toMeasure
    (mutualInfoRV levelRV configTupleRV P).toReal ≤
      (mutualInfoRV levelRV (augTraceRV n D) P).toReal := by
  intro P
  rw [show (configTupleRV : ↥L × StepTrace n q → ((i : Fin q) → StepConfig i.val)) =
      (fun yz i ↦ (yz i).2) ∘ augTraceRV n D from by funext ω i; rfl]
  exact dataProcessing_comp_right measurable_levelRV.aemeasurable
    (measurable_augTraceRV n D).aemeasurable Measurable.of_discrete

end LevelTraceSpace

end Papers.arxiv_2306_10281

end
