module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naren Sarayu Manoj, Nathan Srebro,
   "Interpolation Learning With Minimum Description Length", arXiv:2302.07263 (v1),
   https://arxiv.org/abs/2302.07263v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2302_07263.InfoTheoryBounds
public import Papers.arxiv_2302_07263.OracleLanguage

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Statistical Learning Setup, Disambiguation Prefix Length, and Random Label Noise

Formalizes the i.i.d. sample measure, training/population/rule error, interpolation, label
consistency, non-atomic marginals, disambiguation and quenched prefix
lengths, and random label noise with Bayes optimality.

## Source correspondence
`paper_results.tex` (, ,
, , ,
`arXiv:2302.07263v1`).

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2302_07263

open MeasureTheory ProbabilityTheory Set

variable {D : Measure ((ℕ → Bool) × Bool)}

/-! ### 1. i.i.d. sample measure -/

section IIDSampleMeasure

/-- The `m`-fold i.i.d. sample product measure `D^⊗m` on `Fin m → (ℕ → Bool) × Bool`. -/
noncomputable def iidSampleMeasure (D : Measure ((ℕ → Bool) × Bool)) (m : ℕ) :
    Measure (Fin m → (ℕ → Bool) × Bool) := Measure.pi fun _ : Fin m ↦ D
lemma iidSampleMeasure_def (D : Measure ((ℕ → Bool) × Bool)) (m : ℕ) :
    iidSampleMeasure D m = Measure.pi fun _ : Fin m ↦ D := by rfl

/-- The `m`-fold i.i.d. sample measure of a probability measure is a probability measure. -/
instance instIsProbabilityMeasureIidSampleMeasure [IsProbabilityMeasure D] (m : ℕ) :
    IsProbabilityMeasure (iidSampleMeasure D m) := by rw [iidSampleMeasure_def]; infer_instance

/-- Evaluating an i.i.d. sample at coordinate `i` pushes `iidSampleMeasure D m` forward to `D`. -/
theorem map_eval_iidSampleMeasure [IsProbabilityMeasure D] {m : ℕ} (i : Fin m) :
    (iidSampleMeasure D m).map (Function.eval i) = D := by
  rw [iidSampleMeasure_def]; exact (measurePreserving_eval (fun _ : Fin m ↦ D) i).map_eq

/-- Coordinates of an `m`-sample drawn from `iidSampleMeasure D m` are mutually independent. -/
theorem iIndepFun_eval_iidSampleMeasure [IsProbabilityMeasure D] (m : ℕ) :
    ProbabilityTheory.iIndepFun (fun (i : Fin m) (S : Fin m → (ℕ → Bool) × Bool) ↦ S i)
      (iidSampleMeasure D m) := by
  rw [iidSampleMeasure_def]
  exact ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin m ↦ D)
    (X := fun (_ : Fin m) (xy : (ℕ → Bool) × Bool) ↦ xy) fun _ ↦ aemeasurable_id

private lemma measurePreserving_eval_pair_iid [IsProbabilityMeasure D] {m : ℕ} {i j : Fin m}
    (hij : i ≠ j) : MeasurePreserving (fun S : Fin m → (ℕ → Bool) × Bool ↦ (S i, S j))
      (iidSampleMeasure D m) (D.prod D) := by
  rw [iidSampleMeasure_def]; exact TauCeti.measurePreserving_eval_pair (fun _ : Fin m ↦ D) hij

end IIDSampleMeasure

/-! ### 2. Training error, interpolation, population error, and rule error -/

section ErrorAndInterpolation

private lemma measurableSet_pred_ne {h : (ℕ → Bool) → Bool} (hh : Measurable h) :
    MeasurableSet {xy : (ℕ → Bool) × Bool | h xy.1 ≠ xy.2} :=
  ((hh.comp measurable_fst).prodMk measurable_snd)
    (MeasurableSet.of_discrete : MeasurableSet {q : Bool × Bool | q.1 ≠ q.2})

/-- Empirical 0-1 training error of program `p` on an `m`-sample `S`, defined as `0` for `m = 0`. -/
noncomputable def trainError {m : ℕ} (S : Fin m → (ℕ → Bool) × Bool) (p : List Bool) : ℝ :=
  if m = 0 then 0
  else ((Finset.univ.filter (fun i : Fin m ↦ decide (evalProgBool p (S i).1 ≠ (S i).2))).card : ℝ)
    / m
lemma trainError_def {m : ℕ} (S : Fin m → (ℕ → Bool) × Bool) (p : List Bool) :
    trainError S p = if m = 0 then 0 else
      ((Finset.univ.filter (fun i : Fin m ↦ decide (evalProgBool p (S i).1 ≠ (S i).2))).card : ℝ)
        / m := by rfl
@[simp] lemma trainError_zero (S : Fin 0 → (ℕ → Bool) × Bool) (p : List Bool) :
    trainError S p = 0 := by simp [trainError_def]
lemma trainError_nonneg {m : ℕ} (S : Fin m → (ℕ → Bool) × Bool) (p : List Bool) :
    0 ≤ trainError S p := by rw [trainError_def]; split_ifs <;> positivity
lemma trainError_le_one {m : ℕ} (S : Fin m → (ℕ → Bool) × Bool) (p : List Bool) :
    trainError S p ≤ 1 := by
  rw [trainError_def]; split_ifs with hm
  · exact zero_le_one
  · refine (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm))).2 ?_
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_fin m)

private lemma trainError_eq_sum_indicator {m : ℕ} (hm : m ≠ 0) (S : Fin m → (ℕ → Bool) × Bool)
    (p : List Bool) : trainError S p = (∑ i : Fin m,
      {xy : (ℕ → Bool) × Bool | evalProgBool p xy.1 ≠ xy.2}.indicator
        (1 : ((ℕ → Bool) × Bool) → ℝ) (S i)) / m := by
  rw [trainError_def, ite_eq_right hm]; congr 1; rw [Finset.card_filter]; push_cast
  exact Finset.sum_congr rfl fun i _ ↦ by
    by_cases h : evalProgBool p (S i).1 ≠ (S i).2 <;> simp [Set.indicator, h]

/-- Empirical training error `S ↦ trainError S p` is measurable for every program `p`. -/
theorem measurable_trainError {m : ℕ} (p : List Bool) :
    Measurable (fun S : Fin m → (ℕ → Bool) × Bool ↦ trainError S p) := by
  by_cases hm : m = 0
  · subst hm
    rw [show (fun S : Fin 0 → (ℕ → Bool) × Bool ↦ trainError S p) = fun _ ↦ 0 from
      funext fun S ↦ trainError_zero S p]; exact measurable_const
  · rw [show (fun S : Fin m → (ℕ → Bool) × Bool ↦ trainError S p) = fun S ↦ (∑ i : Fin m,
        {xy : (ℕ → Bool) × Bool | evalProgBool p xy.1 ≠ xy.2}.indicator
          (1 : ((ℕ → Bool) × Bool) → ℝ) (S i)) / m from
      funext fun S ↦ trainError_eq_sum_indicator hm S p]
    exact (Finset.measurable_sum Finset.univ fun i _ ↦ (measurable_const.indicator
      (measurableSet_pred_ne (measurable_evalProgBool p))).comp (measurable_pi_apply i)).div_const _

/-- Valid oracle program `p` halts with the exact label on every training point of `S`. -/
def Interpolates {m : ℕ} (S : Fin m → (ℕ → Bool) × Bool) (p : List Bool) : Prop :=
  p ∈ ValidOracleProg ∧ ∀ i : Fin m, evalOracleProg p (S i).1 = Part.some (S i).2
lemma interpolates_def {m : ℕ} (S : Fin m → (ℕ → Bool) × Bool) (p : List Bool) :
    Interpolates S p ↔
      p ∈ ValidOracleProg ∧ ∀ i : Fin m, evalOracleProg p (S i).1 = Part.some (S i).2 := by rfl
@[simp] lemma interpolates_iff {m : ℕ} {S : Fin m → (ℕ → Bool) × Bool} {p : List Bool} :
    Interpolates S p ↔
      p ∈ ValidOracleProg ∧ ∀ i : Fin m, evalOracleProg p (S i).1 = Part.some (S i).2 := Iff.rfl
lemma Interpolates.mem_validOracleProg {m : ℕ} {S : Fin m → (ℕ → Bool) × Bool} {p : List Bool}
    (h : Interpolates S p) : p ∈ ValidOracleProg := h.1
lemma Interpolates.evalOracleProg_eq {m : ℕ} {S : Fin m → (ℕ → Bool) × Bool} {p : List Bool}
    (h : Interpolates S p) (i : Fin m) : evalOracleProg p (S i).1 = Part.some (S i).2 := h.2 i
lemma Interpolates.evalProgBool_eq {m : ℕ} {S : Fin m → (ℕ → Bool) × Bool} {p : List Bool}
    (h : Interpolates S p) (i : Fin m) : evalProgBool p (S i).1 = (S i).2 :=
  evalProgBool_eq_some (h.2 i)
lemma Interpolates.trainError_eq_zero {m : ℕ} {S : Fin m → (ℕ → Bool) × Bool} {p : List Bool}
    (h : Interpolates S p) : trainError S p = 0 := by
  rw [trainError_def]; split_ifs; · rfl
  simp [h.evalProgBool_eq]

/-- A measurable learning rule `A` is interpolating if `A S` interpolates `S` almost surely. -/
def IsInterpolatingRule (D : Measure ((ℕ → Bool) × Bool)) {m : ℕ}
    (A : (Fin m → (ℕ → Bool) × Bool) → List Bool) : Prop :=
  Measurable A ∧ ∀ᵐ S ∂(iidSampleMeasure D m), Interpolates S (A S)
lemma isInterpolatingRule_def (D : Measure ((ℕ → Bool) × Bool)) {m : ℕ}
    (A : (Fin m → (ℕ → Bool) × Bool) → List Bool) :
    IsInterpolatingRule D A ↔
      Measurable A ∧ ∀ᵐ S ∂(iidSampleMeasure D m), Interpolates S (A S) := by rfl
@[simp] lemma isInterpolatingRule_iff {m : ℕ} {A : (Fin m → (ℕ → Bool) × Bool) → List Bool} :
    IsInterpolatingRule D A ↔
      Measurable A ∧ ∀ᵐ S ∂(iidSampleMeasure D m), Interpolates S (A S) := Iff.rfl

/-- Population 0-1 error of a Boolean predictor `h : (ℕ → Bool) → Bool` under `D`. -/
noncomputable def popErrorFn (D : Measure ((ℕ → Bool) × Bool)) (h : (ℕ → Bool) → Bool) : ℝ :=
  D.real {xy | h xy.1 ≠ xy.2}
lemma popErrorFn_def (D : Measure ((ℕ → Bool) × Bool)) (h : (ℕ → Bool) → Bool) :
    popErrorFn D h = D.real {xy | h xy.1 ≠ xy.2} := by rfl
lemma popErrorFn_nonneg (D : Measure ((ℕ → Bool) × Bool)) (h : (ℕ → Bool) → Bool) :
    0 ≤ popErrorFn D h := measureReal_nonneg
lemma popErrorFn_le_one (D : Measure ((ℕ → Bool) × Bool)) [IsProbabilityMeasure D]
    (h : (ℕ → Bool) → Bool) : popErrorFn D h ≤ 1 :=
  (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
lemma one_sub_popErrorFn_eq [IsProbabilityMeasure D] {h : (ℕ → Bool) → Bool} (hh : Measurable h) :
    1 - popErrorFn D h = D.real {xy | h xy.1 = xy.2} := by
  rw [popErrorFn_def, show {xy : (ℕ → Bool) × Bool | h xy.1 = xy.2} =
      {xy : (ℕ → Bool) × Bool | h xy.1 ≠ xy.2}ᶜ by ext xy; simp,
    probReal_compl_eq_one_sub (measurableSet_pred_ne hh)]

/-- Population 0-1 error of a program `p : List Bool` under `D`. -/
noncomputable def popError (D : Measure ((ℕ → Bool) × Bool)) (p : List Bool) : ℝ :=
  popErrorFn D (evalProgBool p)
lemma popError_def (D : Measure ((ℕ → Bool) × Bool)) (p : List Bool) :
    popError D p = popErrorFn D (evalProgBool p) := by rfl
lemma popError_eq_measureReal (D : Measure ((ℕ → Bool) × Bool)) (p : List Bool) :
    popError D p = D.real {xy | evalProgBool p xy.1 ≠ xy.2} := by rw [popError_def, popErrorFn_def]
lemma popError_nonneg (D : Measure ((ℕ → Bool) × Bool)) (p : List Bool) :
    0 ≤ popError D p := popErrorFn_nonneg D (evalProgBool p)
lemma popError_le_one (D : Measure ((ℕ → Bool) × Bool)) [IsProbabilityMeasure D] (p : List Bool) :
    popError D p ≤ 1 := popErrorFn_le_one D (evalProgBool p)
lemma one_sub_popError_eq (D : Measure ((ℕ → Bool) × Bool)) [IsProbabilityMeasure D]
    (p : List Bool) : 1 - popError D p = D.real {xy | evalProgBool p xy.1 = xy.2} :=
  one_sub_popErrorFn_eq (measurable_evalProgBool p)
lemma measurable_popError (D : Measure ((ℕ → Bool) × Bool)) : Measurable (popError D) :=
  Measurable.of_discrete

/-- Expected training error over an i.i.d. sample of size `m ≥ 1` equals population error. -/
theorem integral_trainError_eq_popError [IsProbabilityMeasure D] {m : ℕ} (hm : 1 ≤ m)
    (p : List Bool) : ∫ S, trainError S p ∂(iidSampleMeasure D m) = popError D p := by
  have hm0 : m ≠ 0 := by omega
  let E : Set ((ℕ → Bool) × Bool) := {xy | evalProgBool p xy.1 ≠ xy.2}
  have hE : MeasurableSet E := measurableSet_pred_ne (measurable_evalProgBool p)
  have hmeas : Measurable (E.indicator (1 : ((ℕ → Bool) × Bool) → ℝ)) :=
    measurable_const.indicator hE
  have hint_i : ∀ i : Fin m, Integrable (fun S : Fin m → (ℕ → Bool) × Bool ↦
      E.indicator (1 : ((ℕ → Bool) × Bool) → ℝ) (S i)) (iidSampleMeasure D m) := fun i ↦
    Integrable.of_bound (hmeas.comp (measurable_pi_apply i)).aestronglyMeasurable 1
      (ae_of_all _ fun S ↦ by by_cases hS : S i ∈ E <;> simp [Set.indicator, hS])
  have hcoord : ∀ i : Fin m, ∫ S, E.indicator (1 : ((ℕ → Bool) × Bool) → ℝ) (S i)
      ∂(iidSampleMeasure D m) = popError D p := fun i ↦ by
    have hmap := integral_map (μ := iidSampleMeasure D m) (measurable_pi_apply i).aemeasurable
      hmeas.aestronglyMeasurable
    rw [map_eval_iidSampleMeasure i] at hmap
    rw [← hmap, integral_indicator_one hE, ← popError_eq_measureReal]
  rw [show (fun S : Fin m → (ℕ → Bool) × Bool ↦ trainError S p) = fun S ↦
      (∑ i : Fin m, E.indicator (1 : ((ℕ → Bool) × Bool) → ℝ) (S i)) / m from
    funext fun S ↦ trainError_eq_sum_indicator hm0 S p, integral_div,
    integral_finsetSum Finset.univ fun i _ ↦ hint_i i]
  simp only [hcoord, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  field_simp [Nat.cast_ne_zero.mpr hm0]

/-- Expected population error `E_{S ~ D^m}[L_D(A(S))]` of a learning rule `A`. -/
noncomputable def ruleError (D : Measure ((ℕ → Bool) × Bool)) {m : ℕ}
    (A : (Fin m → (ℕ → Bool) × Bool) → List Bool) : ℝ :=
  ∫ S, popError D (A S) ∂(iidSampleMeasure D m)
lemma ruleError_def (D : Measure ((ℕ → Bool) × Bool)) {m : ℕ}
    (A : (Fin m → (ℕ → Bool) × Bool) → List Bool) :
    ruleError D A = ∫ S, popError D (A S) ∂(iidSampleMeasure D m) := by rfl
lemma ruleError_nonneg (D : Measure ((ℕ → Bool) × Bool)) {m : ℕ}
    (A : (Fin m → (ℕ → Bool) × Bool) → List Bool) : 0 ≤ ruleError D A :=
  integral_nonneg fun S ↦ popError_nonneg D (A S)
lemma integrable_popError_comp [IsProbabilityMeasure D] {m : ℕ}
    {A : (Fin m → (ℕ → Bool) × Bool) → List Bool} (hA : Measurable A) :
    Integrable (fun S ↦ popError D (A S)) (iidSampleMeasure D m) :=
  Integrable.of_bound ((measurable_popError D).comp hA).aestronglyMeasurable 1
    (ae_of_all _ fun S ↦ by
      rw [Real.norm_of_nonneg (popError_nonneg D (A S))]; exact popError_le_one D (A S))
lemma ruleError_le_one (D : Measure ((ℕ → Bool) × Bool)) [IsProbabilityMeasure D] {m : ℕ}
    (A : (Fin m → (ℕ → Bool) × Bool) → List Bool) : ruleError D A ≤ 1 := by
  by_cases hint : Integrable (fun S ↦ popError D (A S)) (iidSampleMeasure D m)
  · rw [ruleError_def]
    exact (integral_mono hint (integrable_const (1 : ℝ))
      fun S ↦ popError_le_one D (A S)).trans_eq (by simp)
  · rw [ruleError_def, integral_undef hint]; exact zero_le_one

end ErrorAndInterpolation

/-! ### 3. Label consistency and non-atomic marginals -/

section LabelConsistency

private lemma measurableSet_oracle_eq :
    MeasurableSet {q : (ℕ → Bool) × (ℕ → Bool) | q.1 = q.2} := by
  rw [show {q : (ℕ → Bool) × (ℕ → Bool) | q.1 = q.2} = ⋂ n : ℕ, ⋃ b : Bool,
      ((fun q : (ℕ → Bool) × (ℕ → Bool) ↦ q.1 n) ⁻¹' {b}) ∩
      ((fun q : (ℕ → Bool) × (ℕ → Bool) ↦ q.2 n) ⁻¹' {b}) by
    ext ⟨x, y⟩; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h n ↦ ⟨x n, rfl, h ▸ rfl⟩,
      fun h ↦ funext fun n ↦ by rcases h n with ⟨b, hb1, hb2⟩; exact hb1.trans hb2.symm⟩]
  exact MeasurableSet.iInter fun n ↦ MeasurableSet.iUnion fun b ↦ MeasurableSet.inter
    (((measurable_pi_apply n).comp measurable_fst) (measurableSet_singleton b))
    (((measurable_pi_apply n).comp measurable_snd) (measurableSet_singleton b))

private lemma measurableSet_coord_oracle_eq {m : ℕ} (i j : Fin m) :
    MeasurableSet {S : Fin m → (ℕ → Bool) × Bool | (S i).1 = (S j).1} :=
  ((measurable_fst.comp (measurable_pi_apply i)).prodMk
    (measurable_fst.comp (measurable_pi_apply j))) measurableSet_oracle_eq
private lemma measurableSet_coord_label_eq {m : ℕ} (i j : Fin m) :
    MeasurableSet {S : Fin m → (ℕ → Bool) × Bool | (S i).2 = (S j).2} :=
  ((measurable_snd.comp (measurable_pi_apply i)).prodMk
    (measurable_snd.comp (measurable_pi_apply j)))
    (MeasurableSet.of_discrete : MeasurableSet {q : Bool × Bool | q.1 = q.2})
private lemma measurable_coord_bit {m : ℕ} (i : Fin m) (k : ℕ) :
    Measurable (fun S : Fin m → (ℕ → Bool) × Bool ↦ (S i).1 k) :=
  (measurable_pi_apply k).comp (measurable_fst.comp (measurable_pi_apply i))

/-- Label consistency condition : `P(X = X' ∧ Y ≠ Y') = 0`. -/
def LabelConsistent (D : Measure ((ℕ → Bool) × Bool)) : Prop :=
  (D.prod D) {q | q.1.1 = q.2.1 ∧ q.1.2 ≠ q.2.2} = 0
lemma labelConsistent_def (D : Measure ((ℕ → Bool) × Bool)) :
    LabelConsistent D ↔ (D.prod D) {q | q.1.1 = q.2.1 ∧ q.1.2 ≠ q.2.2} = 0 := by rfl
@[simp] lemma labelConsistent_iff :
    LabelConsistent D ↔ (D.prod D) {q | q.1.1 = q.2.1 ∧ q.1.2 ≠ q.2.2} = 0 := Iff.rfl

/-- Non-atomic input marginal condition `P(X = X') = 0` for independent `X, X' ~ D.fst`. -/
def NonAtomicMarginal (D : Measure ((ℕ → Bool) × Bool)) : Prop :=
  (D.fst.prod D.fst) {q | q.1 = q.2} = 0
lemma nonAtomicMarginal_def (D : Measure ((ℕ → Bool) × Bool)) :
    NonAtomicMarginal D ↔ (D.fst.prod D.fst) {q | q.1 = q.2} = 0 := by rfl
@[simp] lemma nonAtomicMarginal_iff :
    NonAtomicMarginal D ↔ (D.fst.prod D.fst) {q | q.1 = q.2} = 0 := Iff.rfl

private lemma prod_eq_fst_null_of_nonAtomicMarginal [IsProbabilityMeasure D]
    (hD : NonAtomicMarginal D) :
    (D.prod D) {q : ((ℕ → Bool) × Bool) × ((ℕ → Bool) × Bool) | q.1.1 = q.2.1} = 0 := by
  rw [show {q : ((ℕ → Bool) × Bool) × ((ℕ → Bool) × Bool) | q.1.1 = q.2.1} =
        (Prod.map Prod.fst Prod.fst) ⁻¹' {q : (ℕ → Bool) × (ℕ → Bool) | q.1 = q.2} from rfl,
    ← Measure.map_apply (measurable_fst.prodMap measurable_fst) measurableSet_oracle_eq,
    (Measure.map_prod_map D D measurable_fst measurable_fst).symm]; exact hD

/-- Any distribution with a non-atomic input marginal is label-consistent. -/
theorem NonAtomicMarginal.labelConsistent [IsProbabilityMeasure D] (hD : NonAtomicMarginal D) :
    LabelConsistent D :=
  measure_mono_null (fun _ hq ↦ hq.1) (prod_eq_fst_null_of_nonAtomicMarginal hD)

/-- Finite-sample label consistency: identical inputs in `S` carry identical labels. -/
def SampleConsistent {m : ℕ} (S : Fin m → (ℕ → Bool) × Bool) : Prop :=
  ∀ i j : Fin m, (S i).1 = (S j).1 → (S i).2 = (S j).2
lemma sampleConsistent_def {m : ℕ} (S : Fin m → (ℕ → Bool) × Bool) :
    SampleConsistent S ↔ ∀ i j : Fin m, (S i).1 = (S j).1 → (S i).2 = (S j).2 := by rfl
@[simp] lemma sampleConsistent_iff {m : ℕ} {S : Fin m → (ℕ → Bool) × Bool} :
    SampleConsistent S ↔ ∀ i j : Fin m, (S i).1 = (S j).1 → (S i).2 = (S j).2 := Iff.rfl

/-- The set of label-consistent `m`-samples is measurable. -/
theorem measurableSet_sampleConsistent (m : ℕ) :
    MeasurableSet {S : Fin m → (ℕ → Bool) × Bool | SampleConsistent S} := by
  rw [show {S : Fin m → (ℕ → Bool) × Bool | SampleConsistent S} =
      ⋂ i : Fin m, ⋂ j : Fin m, ({S | (S i).1 = (S j).1}ᶜ ∪ {S | (S i).2 = (S j).2}) by
    ext S; simp only [Set.mem_ofPred_eq, sampleConsistent_iff, Set.mem_iInter, Set.mem_union,
      Set.mem_compl_iff]; exact forall₂_congr fun _ _ ↦ imp_iff_not_or]
  exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
    (measurableSet_coord_oracle_eq i j).compl.union (measurableSet_coord_label_eq i j)

/-- Under a label-consistent distribution `D`, an `m`-sample is almost surely label-consistent. -/
theorem ae_sampleConsistent_of_labelConsistent [IsProbabilityMeasure D] (hD : LabelConsistent D)
    (m : ℕ) : ∀ᵐ S ∂(iidSampleMeasure D m), SampleConsistent S := by
  simp only [sampleConsistent_iff, ae_all_iff]; intro i j
  by_cases hij : i = j
  · subst hij; exact ae_of_all _ fun _ _ ↦ rfl
  · have hB : MeasurableSet {q : ((ℕ → Bool) × Bool) × ((ℕ → Bool) × Bool) |
        q.1.1 = q.2.1 ∧ q.1.2 ≠ q.2.2} :=
      ((measurable_fst.prodMap measurable_fst) measurableSet_oracle_eq).inter
        ((measurable_snd.prodMap measurable_snd)
          (MeasurableSet.of_discrete : MeasurableSet {q : Bool × Bool | q.1 ≠ q.2}))
    refine ae_iff.mpr ?_
    rw [show {S : Fin m → (ℕ → Bool) × Bool | ¬((S i).1 = (S j).1 → (S i).2 = (S j).2)} =
        (fun S : Fin m → (ℕ → Bool) × Bool ↦ (S i, S j)) ⁻¹'
          {q | q.1.1 = q.2.1 ∧ q.1.2 ≠ q.2.2} by ext S; simp,
      (measurePreserving_eval_pair_iid hij).measure_preimage hB.nullMeasurableSet]
    exact hD

end LabelConsistency

/-! ### 4. Disambiguation prefix length and quenched prefix length -/

section DisambiguationPrefixLength

private lemma prefixBits_eq_iff {b : ℕ} {x y : ℕ → Bool} :
    prefixBits b x = prefixBits b y ↔ ∀ k : Fin b, x k = y k := by
  simp only [prefixBits_def, List.ofFn_inj, funext_iff]

/-- Predicate asserting that length-`b` input prefixes uniquely identify examples in `S`. -/
def Disambiguates {m : ℕ} (S : Fin m → (ℕ → Bool) × Bool) (b : ℕ) : Prop :=
  ∀ i j : Fin m, prefixBits b (S i).1 = prefixBits b (S j).1 → S i = S j
lemma disambiguates_def {m : ℕ} (S : Fin m → (ℕ → Bool) × Bool) (b : ℕ) :
    Disambiguates S b ↔
      ∀ i j : Fin m, prefixBits b (S i).1 = prefixBits b (S j).1 → S i = S j := by rfl
@[simp] lemma disambiguates_iff {m : ℕ} {S : Fin m → (ℕ → Bool) × Bool} {b : ℕ} :
    Disambiguates S b ↔
      ∀ i j : Fin m, prefixBits b (S i).1 = prefixBits b (S j).1 → S i = S j := Iff.rfl
lemma Disambiguates.mono {m : ℕ} {S : Fin m → (ℕ → Bool) × Bool} {b₁ b₂ : ℕ}
    (h : Disambiguates S b₁) (hb : b₁ ≤ b₂) : Disambiguates S b₂ := fun i j hij ↦
  h i j (prefixBits_eq_iff.mpr fun k ↦ prefixBits_eq_iff.mp hij ⟨k.1, lt_of_lt_of_le k.2 hb⟩)

/-- For every sample size `m` and prefix length `b`, `{S | Disambiguates S b}` is measurable. -/
theorem measurableSet_disambiguates (m b : ℕ) :
    MeasurableSet {S : Fin m → (ℕ → Bool) × Bool | Disambiguates S b} := by
  rw [show {S : Fin m → (ℕ → Bool) × Bool | Disambiguates S b} = ⋂ i : Fin m, ⋂ j : Fin m,
      ((⋂ k : Fin b, {S | (S i).1 k = (S j).1 k})ᶜ ∪
        ({S | (S i).1 = (S j).1} ∩ {S | (S i).2 = (S j).2})) by
    ext S; simp only [Set.mem_ofPred_eq, disambiguates_iff, prefixBits_eq_iff, Set.mem_iInter,
      Set.mem_union, Set.mem_compl_iff, Set.mem_inter_iff, Prod.ext_iff]
    exact forall₂_congr fun _ _ ↦ imp_iff_not_or]
  exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ MeasurableSet.union
    (MeasurableSet.iInter fun k : Fin b ↦ ((measurable_coord_bit i k).prodMk
      (measurable_coord_bit j k))
      (MeasurableSet.of_discrete : MeasurableSet {q : Bool × Bool | q.1 = q.2})).compl
    ((measurableSet_coord_oracle_eq i j).inter (measurableSet_coord_label_eq i j))

/-- A finite sample `S` admits a disambiguating prefix length iff `S` is label-consistent. -/
theorem exists_disambiguates_iff_sampleConsistent {m : ℕ} {S : Fin m → (ℕ → Bool) × Bool} :
    (∃ b : ℕ, Disambiguates S b) ↔ SampleConsistent S := by
  classical
  refine ⟨fun ⟨b, hb⟩ i j hij ↦ congrArg Prod.snd (hb i j (by rw [hij])), fun hS ↦ ?_⟩
  let sep (p : Fin m × Fin m) : ℕ :=
    if h : (S p.1).1 ≠ (S p.2).1 then (Function.ne_iff.mp h).choose + 1 else 0
  refine ⟨Finset.univ.sup sep, fun i j hij ↦ ?_⟩
  have h1 : (S i).1 = (S j).1 := by
    by_contra hne
    have hsep : sep (i, j) = (Function.ne_iff.mp hne).choose + 1 := by simp [sep, hne]
    have hle := Finset.le_sup (f := sep) (Finset.mem_univ (i, j))
    exact (Function.ne_iff.mp hne).choose_spec
      (prefixBits_eq_iff.mp hij ⟨(Function.ne_iff.mp hne).choose, by omega⟩)
  exact Prod.ext h1 (hS i j h1)

/-- Minimal disambiguation prefix length `b(S)`, defaulting to
`0` when `S` is not label-consistent. -/
noncomputable def disambigPrefixLen {m : ℕ} (S : Fin m → (ℕ → Bool) × Bool) : ℕ :=
  @dite _ (∃ b : ℕ, Disambiguates S b) (Classical.propDecidable _)
    (fun h ↦ @Nat.find _ (Classical.decPred _) h) (fun _ ↦ 0)
lemma disambigPrefixLen_def {m : ℕ} (S : Fin m → (ℕ → Bool) × Bool) :
    disambigPrefixLen S = @dite _ (∃ b : ℕ, Disambiguates S b) (Classical.propDecidable _)
      (fun h ↦ @Nat.find _ (Classical.decPred _) h) (fun _ ↦ 0) := by rfl

/-- For every label-consistent sample `S`, `disambigPrefixLen S` disambiguates `S`. -/
theorem disambiguates_disambigPrefixLen {m : ℕ} {S : Fin m → (ℕ → Bool) × Bool}
    (hS : SampleConsistent S) : Disambiguates S (disambigPrefixLen S) := by
  have hex := exists_disambiguates_iff_sampleConsistent.mpr hS
  rw [disambigPrefixLen_def, dite_eq_left_of_eq_true (eq_true hex)]
  exact @Nat.find_spec _ (Classical.decPred _) hex

/-- Minimality of `disambigPrefixLen S`: any disambiguating `b` satisfies `b(S) ≤ b`. -/
theorem disambigPrefixLen_le {m : ℕ} {S : Fin m → (ℕ → Bool) × Bool} {b : ℕ}
    (h : Disambiguates S b) : disambigPrefixLen S ≤ b := by
  have hex : ∃ k : ℕ, Disambiguates S k := ⟨b, h⟩
  rw [disambigPrefixLen_def, dite_eq_left_of_eq_true (eq_true hex)]
  exact @Nat.find_min' _ (Classical.decPred _) hex b h

/-- The disambiguation prefix length `disambigPrefixLen` is measurable. -/
theorem measurable_disambigPrefixLen {m : ℕ} : Measurable (disambigPrefixLen (m := m)) := by
  refine measurable_to_countable' fun b ↦ ?_
  cases b with
  | zero =>
    rw [show disambigPrefixLen (m := m) ⁻¹' {0} =
        {S | Disambiguates S 0} ∪ {S | SampleConsistent S}ᶜ by
      ext S; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_ofPred_eq,
        Set.mem_compl_iff]
      by_cases hS : SampleConsistent S
      · exact ⟨fun h0 ↦ Or.inl (h0 ▸ disambiguates_disambigPrefixLen hS), fun h ↦
          h.elim (fun h0 ↦ Nat.eq_zero_of_le_zero (disambigPrefixLen_le h0)) (absurd hS)⟩
      · have hnot : ¬∃ k, Disambiguates S k := mt exists_disambiguates_iff_sampleConsistent.mp hS
        rw [disambigPrefixLen_def, dite_eq_right_of_eq_false (eq_false hnot)]
        exact iff_of_true rfl (Or.inr hS)]
    exact (measurableSet_disambiguates m 0).union (measurableSet_sampleConsistent m).compl
  | succ k =>
    rw [show disambigPrefixLen (m := m) ⁻¹' {k + 1} =
        {S | Disambiguates S (k + 1)} ∩ {S | Disambiguates S k}ᶜ by
      ext S; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff,
        Set.mem_ofPred_eq, Set.mem_compl_iff]
      refine ⟨fun h ↦ ?_, fun ⟨hk1, hk⟩ ↦ ?_⟩
      · by_cases hex : ∃ n, Disambiguates S n
        · rw [disambigPrefixLen_def, dite_eq_left_of_eq_true (eq_true hex)] at h
          exact ⟨h ▸ @Nat.find_spec _ (Classical.decPred _) hex,
            @Nat.find_min _ (Classical.decPred _) hex k (by omega)⟩
        · rw [disambigPrefixLen_def, dite_eq_right_of_eq_false (eq_false hex)] at h; omega
      · have hle := disambigPrefixLen_le hk1
        have hS := exists_disambiguates_iff_sampleConsistent.mp ⟨k + 1, hk1⟩
        have hgt : k < disambigPrefixLen S := Nat.lt_of_not_le fun hlek ↦
          hk ((disambiguates_disambigPrefixLen hS).mono hlek)
        omega]
    exact (measurableSet_disambiguates m (k + 1)).inter (measurableSet_disambiguates m k).compl

/-- Under a non-atomic input marginal, any sample of size `m ≥ 2` almost surely satisfies
`1 ≤ disambigPrefixLen S`. -/
theorem ae_one_le_disambigPrefixLen_of_nonAtomicMarginal [IsProbabilityMeasure D]
    (hD : NonAtomicMarginal D) {m : ℕ} (hm : 2 ≤ m) :
    ∀ᵐ S ∂(iidSampleMeasure D m), 1 ≤ disambigPrefixLen S := by
  let i₀ : Fin m := ⟨0, by omega⟩; let i₁ : Fin m := ⟨1, by omega⟩
  have hne_idx : i₀ ≠ i₁ := fun h ↦ zero_ne_one (congrArg Fin.val h)
  have hdistinct : ∀ᵐ S ∂(iidSampleMeasure D m), (S i₀).1 ≠ (S i₁).1 := by
    have hE : MeasurableSet {q : ((ℕ → Bool) × Bool) × ((ℕ → Bool) × Bool) | q.1.1 = q.2.1} :=
      (measurable_fst.prodMap measurable_fst) measurableSet_oracle_eq
    refine ae_iff.mpr ?_
    rw [show {S : Fin m → (ℕ → Bool) × Bool | ¬((S i₀).1 ≠ (S i₁).1)} =
        (fun S : Fin m → (ℕ → Bool) × Bool ↦ (S i₀, S i₁)) ⁻¹' {q | q.1.1 = q.2.1} by ext S; simp,
      (measurePreserving_eval_pair_iid hne_idx).measure_preimage hE.nullMeasurableSet]
    exact prod_eq_fst_null_of_nonAtomicMarginal hD
  filter_upwards [ae_sampleConsistent_of_labelConsistent hD.labelConsistent m, hdistinct]
    with S hS hne
  by_contra hlt
  have hdis0 : Disambiguates S 0 :=
    (show disambigPrefixLen S = 0 by omega) ▸ disambiguates_disambigPrefixLen hS
  exact hne (congrArg Prod.fst (hdis0 i₀ i₁ (by simp [prefixBits_def])))

/-- Quenched disambiguation prefix length `b̄(m) = 2 ^ E[log₂ b(S)]`. -/
noncomputable def quenchedPrefixLen (D : Measure ((ℕ → Bool) × Bool)) (m : ℕ) : ℝ :=
  (2 : ℝ) ^ (∫ S, Real.logb 2 (disambigPrefixLen S : ℝ) ∂(iidSampleMeasure D m))
lemma quenchedPrefixLen_def (D : Measure ((ℕ → Bool) × Bool)) (m : ℕ) :
    quenchedPrefixLen D m =
      (2 : ℝ) ^ (∫ S, Real.logb 2 (disambigPrefixLen S : ℝ) ∂(iidSampleMeasure D m)) := by rfl
lemma quenchedPrefixLen_pos (D : Measure ((ℕ → Bool) × Bool)) (m : ℕ) :
    0 < quenchedPrefixLen D m := Real.rpow_pos_of_pos (by norm_num) _
lemma logb_quenchedPrefixLen (D : Measure ((ℕ → Bool) × Bool)) (m : ℕ) :
    Real.logb 2 (quenchedPrefixLen D m) =
      ∫ S, Real.logb 2 (disambigPrefixLen S : ℝ) ∂(iidSampleMeasure D m) := by
  rw [quenchedPrefixLen_def, Real.logb_rpow (by norm_num) (by norm_num)]

/-- Whenever `1 ≤ disambigPrefixLen S` almost surely, `1 ≤ quenchedPrefixLen D m`. -/
theorem one_le_quenchedPrefixLen {m : ℕ}
    (h1 : ∀ᵐ S ∂(iidSampleMeasure D m), 1 ≤ disambigPrefixLen S) :
    1 ≤ quenchedPrefixLen D m := by
  rw [quenchedPrefixLen_def]
  exact Real.one_le_rpow (by norm_num) (integral_nonneg_of_ae
    (h1.mono fun _ hS ↦ Real.logb_nonneg (by norm_num) (by exact_mod_cast hS)))

/-- Jensen inequality for the quenched disambiguation prefix length (`paper_results.tex:35`):
`log₂(b̄(m)) ≤ log₂(E[b(S)])`. -/
theorem logb_quenchedPrefixLen_le_logb_expectation [IsProbabilityMeasure D] {m : ℕ}
    (h1 : ∀ᵐ S ∂(iidSampleMeasure D m), 1 ≤ disambigPrefixLen S)
    (hint : Integrable (fun S ↦ (disambigPrefixLen S : ℝ)) (iidSampleMeasure D m)) :
    Real.logb 2 (quenchedPrefixLen D m) ≤
      Real.logb 2 (∫ S, (disambigPrefixLen S : ℝ) ∂(iidSampleMeasure D m)) := by
  have hlog_int : Integrable (fun S ↦ Real.log (disambigPrefixLen S : ℝ))
      (iidSampleMeasure D m) := by
    refine hint.mono' ((Measurable.of_discrete : Measurable fun n : ℕ ↦ Real.log (n : ℝ)).comp
      measurable_disambigPrefixLen).aestronglyMeasurable (h1.mono fun S hS ↦ ?_)
    have hx : (1 : ℝ) ≤ (disambigPrefixLen S : ℝ) := by exact_mod_cast hS
    rw [Real.norm_of_nonneg (Real.log_nonneg hx)]
    linarith [Real.log_le_sub_one_of_pos (lt_of_lt_of_le zero_lt_one hx)]
  have hjensen := (strictConcaveOn_log_Ioi.concaveOn.subset
    (fun _ hx ↦ lt_of_lt_of_le zero_lt_one hx) (convex_Ici 1)).le_map_integral
    (Real.continuousOn_log.mono fun _ hx ↦ ne_of_gt (lt_of_lt_of_le zero_lt_one hx))
    isClosed_Ici (h1.mono fun _ hS ↦ Set.mem_Ici.mpr (by exact_mod_cast hS)) hint hlog_int
  rw [logb_quenchedPrefixLen]; simp only [Real.logb]; rw [integral_div]
  exact div_le_div_of_nonneg_right hjensen (Real.log_pos (by norm_num)).le

end DisambiguationPrefixLength

/-! ### 5. Random label noise and Bayes optimality -/

section RandomLabelNoise

variable {hStar : (ℕ → Bool) → Bool} {LStar : ℝ}

/-- Random label noise model `Y | X = hStar(X) ⊕ Ber(LStar)` with flip rate `LStar ∈ [0, 1]`
(`paper_results.tex:53-55`). -/
def HasRandomLabelNoise (D : Measure ((ℕ → Bool) × Bool)) (hStar : (ℕ → Bool) → Bool)
    (LStar : ℝ) : Prop :=
  ∃ hL : LStar ∈ Set.Icc (0 : ℝ) 1, Measurable hStar ∧
    D = (D.fst.prod (ProbabilityTheory.bernoulliMeasure true false ⟨LStar, hL⟩)).map
      (fun p ↦ (p.1, xor (hStar p.1) p.2))
lemma hasRandomLabelNoise_def (D : Measure ((ℕ → Bool) × Bool)) (hStar : (ℕ → Bool) → Bool)
    (LStar : ℝ) :
    HasRandomLabelNoise D hStar LStar ↔
      ∃ hL : LStar ∈ Set.Icc (0 : ℝ) 1, Measurable hStar ∧
        D = (D.fst.prod (ProbabilityTheory.bernoulliMeasure true false ⟨LStar, hL⟩)).map
          (fun p ↦ (p.1, xor (hStar p.1) p.2)) := by rfl
lemma HasRandomLabelNoise.mem_Icc (h : HasRandomLabelNoise D hStar LStar) :
    LStar ∈ Set.Icc (0 : ℝ) 1 := h.1
lemma HasRandomLabelNoise.measurable_hStar (h : HasRandomLabelNoise D hStar LStar) :
    Measurable hStar := h.2.1

/-- Population error decomposition under random label noise: for any measurable predictor `f`,
`popErrorFn D f = (1 - 2 * LStar) * P_X(f(X) ≠ hStar(X)) + LStar`. -/
theorem HasRandomLabelNoise.popErrorFn_eq [IsProbabilityMeasure D]
    (h : HasRandomLabelNoise D hStar LStar) {f : (ℕ → Bool) → Bool} (hf : Measurable f) :
    popErrorFn D f = (1 - 2 * LStar) * D.fst.real {x | f x ≠ hStar x} + LStar := by
  rcases h with ⟨hL, hhStar, hD⟩
  let η : Measure Bool := ProbabilityTheory.bernoulliMeasure true false ⟨LStar, hL⟩
  let φ : (ℕ → Bool) × Bool → (ℕ → Bool) × Bool := fun p ↦ (p.1, xor (hStar p.1) p.2)
  have hφ : Measurable φ := measurable_fst.prodMk
    ((Measurable.of_discrete : Measurable fun b : Bool × Bool ↦ xor b.1 b.2).comp
      ((hhStar.comp measurable_fst).prodMk measurable_snd))
  let A : Set (ℕ → Bool) := {x | f x = hStar x}; let B : Set (ℕ → Bool) := {x | f x ≠ hStar x}
  have hB : MeasurableSet B :=
    (hf.prodMk hhStar) (MeasurableSet.of_discrete : MeasurableSet {q : Bool × Bool | q.1 ≠ q.2})
  have hpre : φ ⁻¹' {xy | f xy.1 ≠ xy.2} =
      (A ×ˢ ({true} : Set Bool)) ∪ (B ×ˢ ({false} : Set Bool)) := by
    ext ⟨x, z⟩; simp only [φ, A, B, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_union,
      Set.mem_prod, Set.mem_singleton_iff]
    cases f x <;> cases hStar x <;> cases z <;> decide
  have hdisj : Disjoint (A ×ˢ ({true} : Set Bool)) (B ×ˢ ({false} : Set Bool)) :=
    Set.disjoint_left.2 fun ⟨_, z⟩ h1 h2 ↦ Bool.false_ne_true (h2.2.symm.trans h1.2)
  have hLHS : popErrorFn D f = D.fst.real A * η.real {true} + D.fst.real B * η.real {false} := by
    rw [popErrorFn_def, Measure.real]; nth_rw 1 [hD]
    rw [Measure.map_apply hφ (measurableSet_pred_ne hf), hpre,
      measure_union hdisj (hB.prod (measurableSet_singleton false)), Measure.prod_prod,
      Measure.prod_prod, ENNReal.toReal_add (ENNReal.mul_ne_top (measure_ne_top _ _)
        (measure_ne_top _ _)) (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul]; rfl
  rw [hLHS, ProbabilityTheory.bernoulliMeasure_real_apply_of_mem_of_notMem ⟨LStar, hL⟩
      (measurableSet_singleton true) rfl Bool.false_ne_true,
    ProbabilityTheory.bernoulliMeasure_real_apply_of_notMem_of_mem ⟨LStar, hL⟩
      (measurableSet_singleton false) Bool.false_ne_true.symm rfl,
    show D.fst.real A = 1 - D.fst.real B by
      rw [show A = Bᶜ by ext x; simp [A, B], probReal_compl_eq_one_sub hB]]
  ring

/-- Under random label noise, the ground-truth predictor `hStar` has population error `LStar`. -/
theorem HasRandomLabelNoise.popErrorFn_hStar [IsProbabilityMeasure D]
    (h : HasRandomLabelNoise D hStar LStar) : popErrorFn D hStar = LStar := by
  rw [h.popErrorFn_eq h.measurable_hStar]; simp

/-- Population error of program `p` under random label noise. -/
theorem HasRandomLabelNoise.popError_eq [IsProbabilityMeasure D]
    (h : HasRandomLabelNoise D hStar LStar) (p : List Bool) :
    popError D p = (1 - 2 * LStar) * D.fst.real {x | evalProgBool p x ≠ hStar x} + LStar :=
  h.popErrorFn_eq (measurable_evalProgBool p)

/-- Exact gap identity between `ruleError D A` and `ellSamp LStar = 2 * LStar * (1 - LStar)` under
random label noise (`paper_generalization.tex:147`). -/
theorem HasRandomLabelNoise.ruleError_sub_ellSamp [IsProbabilityMeasure D]
    (h : HasRandomLabelNoise D hStar LStar) {m : ℕ}
    {A : (Fin m → (ℕ → Bool) × Bool) → List Bool} (hA : Measurable A) :
    ruleError D A - ellSamp LStar = (1 - 2 * LStar) *
      ((∫ S, D.fst.real {x | evalProgBool (A S) x ≠ hStar x} ∂(iidSampleMeasure D m)) - LStar) := by
  let g : List Bool → ℝ := fun p ↦ D.fst.real {x | evalProgBool p x ≠ hStar x}
  have hg_int : Integrable (fun S ↦ g (A S)) (iidSampleMeasure D m) :=
    Integrable.of_bound ((Measurable.of_discrete : Measurable g).comp hA).aestronglyMeasurable 1
      (ae_of_all _ fun S ↦ by
        rw [Real.norm_of_nonneg measureReal_nonneg]
        exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
  rw [ruleError_def, ellSamp_def]; simp_rw [h.popError_eq]
  rw [integral_add (hg_int.const_mul (1 - 2 * LStar)) (integrable_const LStar),
    integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
  ring

/-- A measurable predictor `hStar` is Bayes-optimal for `D` if no measurable predictor achieves
strictly smaller population error. -/
def IsBayesPredictor (D : Measure ((ℕ → Bool) × Bool)) (hStar : (ℕ → Bool) → Bool) : Prop :=
  Measurable hStar ∧ ∀ f : (ℕ → Bool) → Bool, Measurable f → popErrorFn D hStar ≤ popErrorFn D f
lemma isBayesPredictor_def (D : Measure ((ℕ → Bool) × Bool)) (hStar : (ℕ → Bool) → Bool) :
    IsBayesPredictor D hStar ↔
      Measurable hStar ∧
        ∀ f : (ℕ → Bool) → Bool, Measurable f → popErrorFn D hStar ≤ popErrorFn D f := by rfl
@[simp] lemma isBayesPredictor_iff :
    IsBayesPredictor D hStar ↔
      Measurable hStar ∧
        ∀ f : (ℕ → Bool) → Bool, Measurable f → popErrorFn D hStar ≤ popErrorFn D f := Iff.rfl

/-- Under random label noise with noise level `LStar ≤ 1 / 2`, `hStar` is Bayes-optimal for `D`. -/
theorem HasRandomLabelNoise.isBayesPredictor [IsProbabilityMeasure D]
    (h : HasRandomLabelNoise D hStar LStar) (hL : LStar ≤ 1 / 2) :
    IsBayesPredictor D hStar := by
  refine ⟨h.measurable_hStar, fun f hf ↦ ?_⟩
  rw [h.popErrorFn_hStar, h.popErrorFn_eq hf]
  linarith [mul_nonneg (show 0 ≤ 1 - 2 * LStar by linarith)
    (measureReal_nonneg (μ := D.fst) (s := {x | f x ≠ hStar x}))]

end RandomLabelNoise

end Papers.arxiv_2302_07263

end
