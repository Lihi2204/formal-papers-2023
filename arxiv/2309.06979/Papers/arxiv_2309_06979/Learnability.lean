module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eran Malach, "Auto-Regressive Next-Token
   Predictors are Universal Learners", arXiv:2309.06979, https://arxiv.org/abs/2309.06979.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import CslibFrontier.MachineLearning.PACLearning.NatarajanUpperBound
public import CslibFrontier.MachineLearning.PACLearning.VCUpperBound
public import Papers.arxiv_2309_06979.Defs
import CslibFrontier.MachineLearning.PACLearning.ERM
import CslibFrontier.MachineLearning.PACLearning.Halfspaces
import CslibFrontier.Tactic.PolyTime
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Auto-Regressive Learnability and Approximation Learning

Formalizes Section 3.1 and Theorem 3.6 of Eran Malach,
*"Auto-Regressive Next-Token Predictors are Universal Learners"* (`arXiv:2309.06979`).

## Main results

- `theorem_ar_learnability`, `theorem_ar_learnability_proper`: Theorem 3.3 (`thm:ar_learnability`,
  `main.tex:766-769`, proof `main.tex:1056-1061`): if `H₁, …, H_T` are PAC learnable with sample
  complexity `m(ε, δ)`, then `H = H₁ × ⋯ × H_T` is AR learnable with sample complexity
  `m(ε / T, δ / T)`.
- `theorem_ar_learnability_polytime`: uniform polynomial-time preservation (`ComputableInPolyTime`)
  for the sample-projection reduction of Theorem 3.3.
- `card_le_of_natarajanShatters_linearPredictorClass`, `isProperPACLearnerFor_linearPredictorClass`,
  `isProperPACLearnerFor_linearPredictorClass_bool`, `isProperARLearnerFor_linearARClass`,
  `isARLearnable_linearARClass`: polynomial Natarajan / VC dimension bounds and proper PAC / AR
  learnability of `H^Lin_t` and `H^Lin` (`main.tex:778-781`).
- `theorem_app_learning`, `theorem_app_learning_proper`: Theorem 3.6 (`thm:app_learning`,
  `main.tex:801-804`, proof `main.tex:1063-1076`): AR learnability of `H` yields an algorithm
  recovering `ĥ` whose `T`-step auto-regressive output `ε`-approximates `h^(T)`.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2309_06979

open Cslib.MachineLearning.PACLearning

/-! ### Accuracy/Confidence Scaling and Step Projections -/

/-- Scale a parameter `x ∈ (0, 1)` by `1 / T` for `T ≥ 1`, staying inside `(0, 1)`. -/
noncomputable def divIoo (x : Set.Ioo (0 : ℝ≥0) 1) {T : ℕ} (hT : 1 ≤ T) :
    Set.Ioo (0 : ℝ≥0) 1 :=
  ⟨x.val / (T : ℝ≥0), by
    have hTpos : (0 : ℝ≥0) < (T : ℝ≥0) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
    have hTge1 : (1 : ℝ≥0) ≤ (T : ℝ≥0) := by exact_mod_cast hT
    refine ⟨div_pos x.prop.1 hTpos, ?_⟩
    rw [div_lt_iff₀ hTpos, one_mul]
    exact lt_of_lt_of_le x.prop.2 hTge1⟩

@[simp]
theorem divIoo_val (x : Set.Ioo (0 : ℝ≥0) 1) {T : ℕ} (hT : 1 ≤ T) :
    (divIoo x hT).val = x.val / (T : ℝ≥0) := by
  rfl

section Projections

variable {D : Type*} {n T m : ℕ}

/-- Projection of a full sequence `(x, z) ∈ D^n × D^T` onto the step-`t` supervised example
`((x, z_{<t}), z_t)` (`main.tex:1057`). -/
def arStepProj (t : Fin T) (p : (Fin n → D) × (Fin T → D)) :
    ((Fin n → D) × (Fin t.val → D)) × D :=
  ((p.1, prefixVec p.2 t), p.2 t)

/-- Componentwise projection of an AR sample of size `m` onto a step-`t` labeled sample. -/
def arSampleProj (t : Fin T) (S : ARSample D n T m) :
    LabeledSample ((Fin n → D) × (Fin t.val → D)) D m :=
  fun i ↦ arStepProj t (S i)

/-- The product AR learner built from component PAC learners `A t` for `t : Fin T`
(`main.tex:1057-1060`). -/
def arProductLearner (d₀ : D)
    (A : ∀ t : Fin T, Learner ((Fin n → D) × (Fin t.val → D)) D m) :
    ARLearner D n T m :=
  fun S ↦ arAssemble d₀ fun t ↦ A t (arSampleProj t S)

/-- `arStepProj t` is measurable. -/
theorem measurable_arStepProj [MeasurableSpace D] (t : Fin T) :
    Measurable (arStepProj (D := D) (n := n) t) := by
  refine Measurable.prodMk ?_ ?_
  · refine Measurable.prodMk measurable_fst ?_
    refine Measurable.of_eval fun i ↦ ?_
    simpa only [prefixVec_apply, Function.comp_def] using
      (measurable_pi_apply (X := fun _ : Fin T ↦ D) ⟨i.val, lt_trans i.isLt t.isLt⟩).comp
        measurable_snd
  · exact (measurable_pi_apply t).comp measurable_snd

/-- `arSampleProj t` is measurable. -/
theorem measurable_arSampleProj [MeasurableSpace D] (t : Fin T) :
    Measurable (arSampleProj (D := D) (n := n) (m := m) t) :=
  Measurable.of_eval fun i ↦ (measurable_arStepProj t).comp (measurable_pi_apply i)

private theorem isProbabilityMeasure_map_arStepProj [MeasurableSpace D]
    (μ : Measure ((Fin n → D) × (Fin T → D))) [IsProbabilityMeasure μ] (t : Fin T) :
    IsProbabilityMeasure (μ.map (arStepProj t)) :=
  ⟨by
    rw [Measure.map_apply (measurable_arStepProj t) MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩

/-- The step-`t` supervised error under the projected distribution `μ.map (arStepProj t)` equals
the `μ`-probability of a step-`t` prediction mismatch. -/
theorem error_map_arStepProj [MeasurableSpace D] [Countable D] [MeasurableSingletonClass D]
    (μ : Measure ((Fin n → D) × (Fin T → D))) (h : ARFunction D n) (t : Fin T) :
    error (μ.map (arStepProj t)) (arRestrict h t.val) =
      μ {p | h (p.1, prefixList p.2 t) ≠ p.2 t} := by
  have hmeas : MeasurableSet {q : ((Fin n → D) × (Fin t.val → D)) × D |
      arRestrict h t.val q.1 ≠ q.2} := Set.to_countable _ |>.measurableSet
  change (μ.map (arStepProj t))
      {q : ((Fin n → D) × (Fin t.val → D)) × D | arRestrict h t.val q.1 ≠ q.2} =
    μ {p | h (p.1, prefixList p.2 t) ≠ p.2 t}
  rw [Measure.map_apply (measurable_arStepProj t) hmeas]
  congr 1
  ext ⟨x, z⟩
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, arStepProj, arRestrict_prefixVec]

/-- If `μ` is AR-realizable by `h`, then each step projection `μ.map (arStepProj t)` has zero
supervised error for `arRestrict h t.val`. -/
theorem error_map_arStepProj_eq_zero [MeasurableSpace D] [Countable D]
    [MeasurableSingletonClass D] {μ : Measure ((Fin n → D) × (Fin T → D))}
    {h : ARFunction D n} (hreal : IsARRealizableByFun T μ h) (t : Fin T) :
    error (μ.map (arStepProj t)) (arRestrict h t.val) = 0 := by
  rw [error_map_arStepProj]
  refine le_antisymm ?_ bot_le
  calc μ {p | h (p.1, prefixList p.2 t) ≠ p.2 t}
      ≤ μ {p | ∃ s : Fin T, h (p.1, prefixList p.2 s) ≠ p.2 s} :=
        measure_mono fun p hp ↦ ⟨t, hp⟩
    _ = arError T μ h := (arError_eq T μ h).symm
    _ = 0 := isARRealizableByFun_iff.mp hreal

/-- If `μ` is AR-realizable by `arProductClass H`, then its step-`t` projection is realizable by
`H t` (`main.tex:1057`). -/
theorem isRealizableBy_map_arStepProj [MeasurableSpace D] [Countable D]
    [MeasurableSingletonClass D]
    {H : ∀ t : Fin T, ConceptClass ((Fin n → D) × (Fin t.val → D)) D}
    {μ : Measure ((Fin n → D) × (Fin T → D))} (hreal : IsARRealizableBy T μ (arProductClass H))
    (t : Fin T) :
    IsRealizableBy (μ.map (arStepProj t)) (H t) := by
  obtain ⟨h, hh, hzero⟩ := isARRealizableBy_iff.mp hreal
  exact ⟨arRestrict h t.val, mem_arProductClass.mp hh t, error_map_arStepProj_eq_zero hzero t⟩

/-- Union bound bounding the horizon-`T` teacher-forcing error by the sum of per-step supervised
errors (`main.tex:1059`). -/
theorem arError_le_sum_error_map [MeasurableSpace D] [Countable D] [MeasurableSingletonClass D]
    (μ : Measure ((Fin n → D) × (Fin T → D))) (h : ARFunction D n) :
    arError T μ h ≤ ∑ t : Fin T, error (μ.map (arStepProj t)) (arRestrict h t.val) := by
  have hsub : {p : (Fin n → D) × (Fin T → D) | ∃ t : Fin T, h (p.1, prefixList p.2 t) ≠ p.2 t} ⊆
      ⋃ t : Fin T, {p | h (p.1, prefixList p.2 t) ≠ p.2 t} := by
    intro p ⟨t, ht⟩
    exact Set.mem_iUnion.mpr ⟨t, ht⟩
  calc arError T μ h
      = μ {p | ∃ t : Fin T, h (p.1, prefixList p.2 t) ≠ p.2 t} := arError_eq T μ h
    _ ≤ μ (⋃ t : Fin T, {p | h (p.1, prefixList p.2 t) ≠ p.2 t}) := measure_mono hsub
    _ ≤ ∑ t : Fin T, μ {p | h (p.1, prefixList p.2 t) ≠ p.2 t} := measure_iUnion_fintype_le _ _
    _ = ∑ t : Fin T, error (μ.map (arStepProj t)) (arRestrict h t.val) := by
        refine Finset.sum_congr rfl fun t _ ↦ (error_map_arStepProj μ h t).symm

private theorem exists_gt_div_of_sum_gt {α : Type*} [Fintype α] {f : α → ℝ≥0∞} {c : ℝ≥0}
    (hc : 0 < (Fintype.card α : ℝ≥0)) (hgt : (c : ℝ≥0∞) < ∑ a : α, f a) :
    ∃ a : α, ((c / (Fintype.card α : ℝ≥0) : ℝ≥0) : ℝ≥0∞) < f a := by
  by_contra hall
  push Not at hall
  have hle : ∑ a : α, f a ≤ (c : ℝ≥0∞) := by
    calc ∑ a : α, f a
        ≤ ∑ _a : α, ((c / (Fintype.card α : ℝ≥0) : ℝ≥0) : ℝ≥0∞) :=
          Finset.sum_le_sum fun a _ ↦ hall a
      _ = (Fintype.card α : ℝ≥0∞) * ((c / (Fintype.card α : ℝ≥0) : ℝ≥0) : ℝ≥0∞) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = (((Fintype.card α : ℝ≥0) * (c / (Fintype.card α : ℝ≥0)) : ℝ≥0) : ℝ≥0∞) := by
          push_cast; rfl
      _ = (c : ℝ≥0∞) := by
          congr 1
          exact mul_div_cancel₀ c hc.ne'
  exact hgt.not_ge hle

/-- Core union-bound step for Theorem 3.3 (`thm:ar_learnability`, `main.tex:1056-1061`): given
component learners `A t` achieving `(ε / T, δ / T)`-PAC guarantees on `H t` with `m` samples,
`arProductLearner d₀ A` achieves an `(ε, δ)`-AR guarantee on `arProductClass H`. -/
theorem arProductLearner_error_bound [MeasurableSpace D] [Countable D]
    [MeasurableSingletonClass D] (hT : 1 ≤ T) (d₀ : D)
    {H : ∀ t : Fin T, ConceptClass ((Fin n → D) × (Fin t.val → D)) D}
    {ε δ : Set.Ioo (0 : ℝ≥0) 1}
    {A : ∀ t : Fin T, Learner ((Fin n → D) × (Fin t.val → D)) D m}
    (hA : ∀ t : Fin T,
      ∀ (ν : Measure (((Fin n → D) × (Fin t.val → D)) × D)) [IsProbabilityMeasure ν],
        IsRealizableBy ν (H t) →
        Measure.pi (fun _ : Fin m ↦ ν)
          {S' | ((divIoo ε hT).val : ℝ≥0∞) < error ν (A t S')} ≤ ((divIoo δ hT).val : ℝ≥0∞))
    (μ : Measure ((Fin n → D) × (Fin T → D))) [IsProbabilityMeasure μ]
    (hreal : IsARRealizableBy T μ (arProductClass H)) :
    Measure.pi (fun _ : Fin m ↦ μ)
      {S : ARSample D n T m | (ε.val : ℝ≥0∞) < arError T μ (arProductLearner d₀ A S)} ≤
      (δ.val : ℝ≥0∞) := by
  have hTpos : (0 : ℝ≥0) < (T : ℝ≥0) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hcard : (Fintype.card (Fin T) : ℝ≥0) = (T : ℝ≥0) := by simp
  have hsub :
      {S : ARSample D n T m | (ε.val : ℝ≥0∞) < arError T μ (arProductLearner d₀ A S)} ⊆
      ⋃ t : Fin T, (arSampleProj t) ⁻¹'
        {S' | ((divIoo ε hT).val : ℝ≥0∞) < error (μ.map (arStepProj t)) (A t S')} := by
    intro S hS
    have hsum : (ε.val : ℝ≥0∞) <
        ∑ t : Fin T, error (μ.map (arStepProj t)) (A t (arSampleProj t S)) := by
      refine lt_of_lt_of_le hS ?_
      simpa only [arProductLearner, arRestrict_arAssemble] using
        arError_le_sum_error_map μ (arProductLearner d₀ A S)
    obtain ⟨t, ht⟩ := exists_gt_div_of_sum_gt (hcard.symm ▸ hTpos) hsum
    rw [hcard] at ht
    exact Set.mem_iUnion.mpr ⟨t, ht⟩
  calc Measure.pi (fun _ : Fin m ↦ μ)
        {S : ARSample D n T m | (ε.val : ℝ≥0∞) < arError T μ (arProductLearner d₀ A S)}
      ≤ Measure.pi (fun _ : Fin m ↦ μ)
          (⋃ t : Fin T, (arSampleProj t) ⁻¹'
            {S' | ((divIoo ε hT).val : ℝ≥0∞) < error (μ.map (arStepProj t)) (A t S')}) :=
        measure_mono hsub
    _ ≤ ∑ t : Fin T, Measure.pi (fun _ : Fin m ↦ μ)
          ((arSampleProj t) ⁻¹'
            {S' | ((divIoo ε hT).val : ℝ≥0∞) < error (μ.map (arStepProj t)) (A t S')}) :=
        measure_iUnion_fintype_le _ _
    _ ≤ ∑ t : Fin T, ((Measure.pi (fun _ : Fin m ↦ μ)).map (arSampleProj t))
          {S' | ((divIoo ε hT).val : ℝ≥0∞) < error (μ.map (arStepProj t)) (A t S')} := by
        refine Finset.sum_le_sum fun t _ ↦
          Measure.le_map_apply (measurable_arSampleProj t).aemeasurable _
    _ = ∑ t : Fin T, Measure.pi (fun _ : Fin m ↦ μ.map (arStepProj t))
          {S' | ((divIoo ε hT).val : ℝ≥0∞) < error (μ.map (arStepProj t)) (A t S')} := by
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        have hprob := isProbabilityMeasure_map_arStepProj μ t
        have hpi := Measure.pi_map_pi (ι := Fin m)
          (μ := fun _ : Fin m ↦ μ) (f := fun _ : Fin m ↦ arStepProj t)
          (fun _ ↦ (measurable_arStepProj t).aemeasurable)
        change ((Measure.pi fun _ : Fin m ↦ μ).map (fun S i ↦ arStepProj t (S i))) _ = _
        rw [hpi]
    _ ≤ ∑ _t : Fin T, ((divIoo δ hT).val : ℝ≥0∞) := by
        refine Finset.sum_le_sum fun t _ ↦ ?_
        have hprob := isProbabilityMeasure_map_arStepProj μ t
        exact hA t (μ.map (arStepProj t)) (isRealizableBy_map_arStepProj hreal t)
    _ = (δ.val : ℝ≥0∞) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, divIoo_val]
        norm_cast
        exact mul_div_cancel₀ δ.val hTpos.ne'

end Projections

/-! ### Theorem 3.3 (`thm:ar_learnability`) -/

section TheoremARLearnability

variable {D : Type*} [Nonempty D] [MeasurableSpace D] [Countable D] [MeasurableSingletonClass D]
variable {n T : ℕ}

/-- Single-parameter form of Theorem 3.3 (`thm:ar_learnability`, `main.tex:766-769`): if each
`H t` admits an `(ε / T, δ / T)`-PAC learner using `m` samples over its realizable distributions,
then `arProductClass H` admits an `(ε, δ)`-AR learner using `m` samples. -/
theorem isARLearnerFor_arProductClass (hT : 1 ≤ T)
    {H : ∀ t : Fin T, ConceptClass ((Fin n → D) × (Fin t.val → D)) D}
    {m : ℕ} {ε δ : Set.Ioo (0 : ℝ≥0) 1}
    (hPAC : ∀ t : Fin T,
      IsPACLearnerFor m (divIoo ε hT) (divIoo δ hT) (H t) (realizableDistributions (H t))) :
    IsARLearnerFor T m ε δ (arProductClass H) := by
  classical
  choose A hA using hPAC
  rw [isARLearnerFor_iff]
  refine ⟨arProductLearner (Classical.arbitrary D) A, fun μ _ hreal ↦ ?_⟩
  refine arProductLearner_error_bound hT (Classical.arbitrary D) (fun t ν _ hν ↦ ?_) μ hreal
  simpa only [IsRealizableBy.optimalError_eq_zero hν, zero_add] using hA t ν hν

/-- Proper-learner version of `isARLearnerFor_arProductClass`: outputs `ĥ ∈ arProductClass H`. -/
theorem isProperARLearnerFor_arProductClass (hT : 1 ≤ T)
    {H : ∀ t : Fin T, ConceptClass ((Fin n → D) × (Fin t.val → D)) D}
    {m : ℕ} {ε δ : Set.Ioo (0 : ℝ≥0) 1}
    (hPAC : ∀ t : Fin T, IsProperPACLearnerFor m (divIoo ε hT) (divIoo δ hT) (H t)) :
    IsProperARLearnerFor T m ε δ (arProductClass H) := by
  classical
  have hPAC' : ∀ t : Fin T, ∃ A : Learner ((Fin n → D) × (Fin t.val → D)) D m,
      (∀ S, A S ∈ H t) ∧
      ∀ (ν : Measure (((Fin n → D) × (Fin t.val → D)) × D)) [IsProbabilityMeasure ν],
        IsRealizableBy ν (H t) →
        Measure.pi (fun _ : Fin m ↦ ν)
          {S | ((divIoo ε hT).val : ℝ≥0∞) < error ν (A S)} ≤ ((divIoo δ hT).val : ℝ≥0∞) :=
    fun t ↦ isProperPACLearnerFor_iff.mp (hPAC t)
  choose A hAprop hAerr using hPAC'
  rw [isProperARLearnerFor_iff]
  refine ⟨arProductLearner (Classical.arbitrary D) A, ?_, fun μ _ hreal ↦ ?_⟩
  · intro S
    exact arAssemble_mem_arProductClass (Classical.arbitrary D) fun t ↦ hAprop t (arSampleProj t S)
  · exact arProductLearner_error_bound hT (Classical.arbitrary D) hAerr μ hreal

/-- **Theorem 3.3 (`thm:ar_learnability`, `main.tex:766-769`)**: if `H₁, …, H_T` are realizably
PAC learnable with sample complexity `m(ε, δ)`, then `H = H₁ × ⋯ × H_T` is AR learnable with
sample complexity `m(ε / T, δ / T)`. -/
theorem theorem_ar_learnability (hT : 1 ≤ T)
    {H : ∀ t : Fin T, ConceptClass ((Fin n → D) × (Fin t.val → D)) D}
    (m : Set.Ioo (0 : ℝ≥0) 1 → Set.Ioo (0 : ℝ≥0) 1 → ℕ)
    (hPAC : ∀ t : Fin T, ∀ ε δ : Set.Ioo (0 : ℝ≥0) 1,
      IsPACLearnerFor (m ε δ) ε δ (H t) (realizableDistributions (H t))) :
    IsARLearnableWith T (arProductClass H) (fun ε δ ↦ m (divIoo ε hT) (divIoo δ hT)) := by
  rw [isARLearnableWith_iff]
  exact fun ε δ ↦ isARLearnerFor_arProductClass hT fun t ↦ hPAC t (divIoo ε hT) (divIoo δ hT)

/-- Proper-learner version of **Theorem 3.3 (`thm:ar_learnability`)**: if each `H t` is properly
PAC learnable with sample complexity `m(ε, δ)`, then `H = H₁ × ⋯ × H_T` is properly AR learnable
with sample complexity `m(ε / T, δ / T)`. -/
theorem theorem_ar_learnability_proper (hT : 1 ≤ T)
    {H : ∀ t : Fin T, ConceptClass ((Fin n → D) × (Fin t.val → D)) D}
    (m : Set.Ioo (0 : ℝ≥0) 1 → Set.Ioo (0 : ℝ≥0) 1 → ℕ)
    (hPAC : ∀ t : Fin T, ∀ ε δ : Set.Ioo (0 : ℝ≥0) 1,
      IsProperPACLearnerFor (m ε δ) ε δ (H t)) :
    IsProperARLearnableWith T (arProductClass H) (fun ε δ ↦ m (divIoo ε hT) (divIoo δ hT)) := by
  rw [isProperARLearnableWith_iff]
  exact fun ε δ ↦ isProperARLearnerFor_arProductClass hT fun t ↦
    hPAC t (divIoo ε hT) (divIoo δ hT)

/-- Infinite-product variant of `isProperARLearnerFor_arProductClass` for `arInfProductClass H`
evaluated over horizon `T`, assuming `H t` is nonempty for `t ≥ T`. -/
theorem isProperARLearnerFor_arInfProductClass (hT : 1 ≤ T)
    {H : ∀ t : ℕ, ConceptClass ((Fin n → D) × (Fin t → D)) D}
    (hne : ∀ t : ℕ, (H t).Nonempty)
    {m : ℕ} {ε δ : Set.Ioo (0 : ℝ≥0) 1}
    (hPAC : ∀ t : Fin T, IsProperPACLearnerFor m (divIoo ε hT) (divIoo δ hT) (H t.val)) :
    IsProperARLearnerFor T m ε δ (arInfProductClass H) := by
  classical
  have hPAC' : ∀ t : Fin T, ∃ A : Learner ((Fin n → D) × (Fin t.val → D)) D m,
      (∀ S, A S ∈ H t.val) ∧
      ∀ (ν : Measure (((Fin n → D) × (Fin t.val → D)) × D)) [IsProbabilityMeasure ν],
        IsRealizableBy ν (H t.val) →
        Measure.pi (fun _ : Fin m ↦ ν)
          {S | ((divIoo ε hT).val : ℝ≥0∞) < error ν (A S)} ≤ ((divIoo δ hT).val : ℝ≥0∞) :=
    fun t ↦ isProperPACLearnerFor_iff.mp (hPAC t)
  choose A hAprop hAerr using hPAC'
  let fill : ∀ t : ℕ, (Fin n → D) × (Fin t → D) → D := fun t ↦ (hne t).choose
  have hfill : ∀ t : ℕ, fill t ∈ H t := fun t ↦ (hne t).choose_spec
  let learner : ARLearner D n T m := fun S ↦
    arAssembleInf fun t ↦
      if ht : t < T then A ⟨t, ht⟩ (arSampleProj ⟨t, ht⟩ S) else fill t
  rw [isProperARLearnerFor_iff]
  refine ⟨learner, ?_, fun μ _ hreal ↦ ?_⟩
  · intro S
    refine arAssembleInf_mem_arInfProductClass fun t ↦ ?_
    by_cases ht : t < T
    · simp only [ht, dite_true]
      exact hAprop ⟨t, ht⟩ _
    · simp only [ht, dite_false]
      exact hfill t
  · have hrealProd : IsARRealizableBy T μ (arProductClass fun t : Fin T ↦ H t.val) := by
      obtain ⟨h, hh, hzero⟩ := isARRealizableBy_iff.mp hreal
      exact isARRealizableBy_iff.mpr
        ⟨h, mem_arProductClass.mpr fun t ↦ mem_arInfProductClass.mp hh t.val, hzero⟩
    have herr_eq : ∀ S : ARSample D n T m,
        arError T μ (learner S) =
          arError T μ (arProductLearner (Classical.arbitrary D) A S) := by
      intro S
      rw [arError_eq, arError_eq]
      congr 1
      ext ⟨x, z⟩
      simp only [Set.mem_ofPred_eq]
      refine exists_congr fun t ↦ ?_
      have h1 : learner S (x, prefixList z t) =
          A t (arSampleProj t S) (x, prefixVec z t) := by
        have := congrFun (arRestrict_arAssembleInf
          (fun k ↦ if hk : k < T then A ⟨k, hk⟩ (arSampleProj ⟨k, hk⟩ S) else fill k) t.val)
          (x, prefixVec z t)
        simpa only [arRestrict_prefixVec, t.isLt, dite_true] using this
      have h2 : arProductLearner (Classical.arbitrary D) A S (x, prefixList z t) =
          A t (arSampleProj t S) (x, prefixVec z t) := by
        rw [arProductLearner]
        have := congrFun (arRestrict_arAssemble (Classical.arbitrary D)
          (fun k : Fin T ↦ A k (arSampleProj k S)) t) (x, prefixVec z t)
        simpa only [arRestrict_prefixVec] using this
      rw [h1, h2]
    simpa only [herr_eq] using
      arProductLearner_error_bound hT (Classical.arbitrary D) hAerr μ hrealProd

end TheoremARLearnability

/-! ### Uniform Polynomial-Time Preservation for Theorem 3.3 -/

section PolyTimeReduction

open Turing.MultiTapeTM

/-- Project a list of training sequences `(x, z)` onto step-`t` labeled examples
`((x, z.take t), z.getD t false)`. -/
def projectListSample (t : ℕ) (S : List (List Bool × List Bool)) :
    List ((List Bool × List Bool) × Bool) :=
  S.map fun p ↦ ((p.1, p.2.take t), p.2.getD t false)

/-- **Uniform polynomial-time preservation (efficiency part of Theorem 3.3, `main.tex:768`)**:
given a uniform polynomial-time component learner `compLearner` mapping
`(t, S_t, (x, z))` to a predicted bit, the induced AR predictor evaluating
`compLearner (z.length, projectListSample z.length S, (x, z))` is computable in polynomial time
on a multi-tape Turing machine. -/
theorem theorem_ar_learnability_polytime
    (compLearner : ℕ × List ((List Bool × List Bool) × Bool) × (List Bool × List Bool) → Bool)
    (hcomp : ComputableInPolyTime compLearner
      (encPair encUnary
        (encPair (encList (encPair (encPair encBits encBits) encBool))
          (encPair encBits encBits)))
      encBool) :
    ComputableInPolyTime
      (fun q : List (List Bool × List Bool) × (List Bool × List Bool) ↦
        compLearner (q.2.2.length, projectListSample q.2.2.length q.1, q.2))
      (encPair (encList (encPair encBits encBits)) (encPair encBits encBits))
      encBool := by
  let E_in := encPair (encList (encPair encBits encBits)) (encPair encBits encBits)
  have hlen : ComputableInPolyTime
      (fun q : List (List Bool × List Bool) × (List Bool × List Bool) ↦ q.2.2.length)
      E_in encUnary := by
    polytime
  have hproj : ComputableInPolyTime
      (fun q : List (List Bool × List Bool) × (List Bool × List Bool) ↦
        projectListSample q.2.2.length q.1)
      E_in (encList (encPair (encPair encBits encBits) encBool)) := by
    unfold projectListSample
    refine ComputableInPolyTime.mapWith
      (encP := encUnary) (encA := encPair encBits encBits)
      (encB := encPair (encPair encBits encBits) encBool)
      (f := fun r : ℕ × (List Bool × List Bool) ↦ ((r.2.1, r.2.2.take r.1), r.2.2.getD r.1 false))
      (par := fun q : List (List Bool × List Bool) × (List Bool × List Bool) ↦ q.2.2.length)
      (list := fun q : List (List Bool × List Bool) × (List Bool × List Bool) ↦ q.1)
      ?_ hlen ?_
    · polytime
    · polytime
  have htail : ComputableInPolyTime
      (fun q : List (List Bool × List Bool) × (List Bool × List Bool) ↦
        (projectListSample q.2.2.length q.1, q.2))
      E_in
      (encPair (encList (encPair (encPair encBits encBits) encBool))
        (encPair encBits encBits)) :=
    ComputableInPolyTime.pair hproj (by polytime)
  have harg : ComputableInPolyTime
      (fun q : List (List Bool × List Bool) × (List Bool × List Bool) ↦
        (q.2.2.length, projectListSample q.2.2.length q.1, q.2))
      E_in
      (encPair encUnary
        (encPair (encList (encPair (encPair encBits encBits) encBool))
          (encPair encBits encBits))) :=
    ComputableInPolyTime.pair hlen htail
  exact hcomp.comp harg

end PolyTimeReduction

/-! ### PAC and AR Learnability of Linear Next-Token Predictors (`main.tex:778-781`) -/

section LinearLearnability

/-- Linear predictors are always nonempty (taking the zero weight tensor `W = 0`). -/
theorem linearPredictorClass_nonempty {D : Type*} [Fintype D] [Nonempty D] [LinearOrder D]
    {d : ℕ} (ψ : D → Fin d → ℝ) (n t : ℕ) :
    (LinearPredictorClass ψ n t).Nonempty :=
  ⟨linearPredictor ψ 0, mem_linearPredictorClass.mpr ⟨0, rfl⟩⟩

/-- **Natarajan dimension bound for multiclass linear predictors** (`main.tex:781`): for any finite
linearly ordered dictionary `D`, embedding `ψ : D → ℝ^d`, context length `n`, and prefix length `t`,
every Natarajan-shattered finite set has cardinality at most `|D| · d · (n + t)`. -/
theorem card_le_of_natarajanShatters_linearPredictorClass
    {D : Type*} [Fintype D] [Nonempty D] [LinearOrder D] {d n t : ℕ}
    (ψ : D → Fin d → ℝ) {W : Finset ((Fin n → D) × (Fin t → D))}
    (hW : NatarajanShatters (LinearPredictorClass ψ n t) ↑W) :
    W.card ≤ Fintype.card D * d * (n + t) := by
  classical
  obtain ⟨f₀, f₁, hne, hshat⟩ := hW
  let a : (Fin n → D) × (Fin t → D) → D := fun p ↦ min (f₀ p) (f₁ p)
  let b : (Fin n → D) × (Fin t → D) → D := fun p ↦ max (f₀ p) (f₁ p)
  have hab : ∀ p ∈ (W : Set _), a p < b p := fun p hp ↦
    min_lt_max.mpr (hne p hp)
  let V := D → Fin d → Fin (n + t) → ℝ
  let Φ : V →ₗ[ℝ] ((Fin n → D) × (Fin t → D)) → ℝ :=
    { toFun := fun M p ↦ linearScore ψ M (a p) p.1 p.2 - linearScore ψ M (b p) p.1 p.2
      map_add' := fun M₁ M₂ ↦ by
        ext p
        dsimp only [Pi.add_apply]
        rw [linearScore_add, linearScore_add]
        ring
      map_smul' := fun r M ↦ by
        ext p
        dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [linearScore_smul, linearScore_smul]
        ring }
  have hShatPos : SetShatters (positivityClass Φ) ↑W := by
    intro U hU
    let B : Set ((Fin n → D) × (Fin t → D)) :=
      {p ∈ (W : Set _) | (p ∈ U ∧ f₀ p = a p) ∨ (p ∉ U ∧ f₀ p = b p)}
    have hBW : B ⊆ ↑W := fun _ hp ↦ hp.1
    obtain ⟨c, hcMem, hcB, hcC⟩ := hshat B hBW
    obtain ⟨M, rfl⟩ := mem_linearPredictorClass.mp hcMem
    refine ⟨fun p ↦ decide (0 < Φ M p), mem_positivityClass.mpr ⟨M, rfl⟩, Set.ext fun p ↦ ?_⟩
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, decide_eq_true_eq]
    constructor
    · rintro ⟨hpos, hpW⟩
      by_contra hpU
      have hp_eq : linearPredictor ψ M p = b p := by
        by_cases h0 : f₀ p = b p
        · have hpB : p ∈ B := ⟨hpW, Or.inr ⟨hpU, h0⟩⟩
          rw [hcB p hpB, h0]
        · have h1 : f₁ p = b p := by
            rcases max_choice (f₀ p) (f₁ p) with hmax | hmax
            · exact absurd hmax.symm h0
            · exact hmax.symm
          have hpB : p ∉ B := fun ⟨_, hdisj⟩ ↦ by
            rcases hdisj with ⟨hmem, _⟩ | ⟨_, hb⟩
            · exact hpU hmem
            · exact h0 hb
          rw [hcC p ⟨hpW, hpB⟩, h1]
      have hle : linearScore ψ M (a p) p.1 p.2 ≤ linearScore ψ M (b p) p.1 p.2 := by
        have := score_le_argmaxToken (fun tok ↦ linearScore ψ M tok p.1 p.2) (a p)
        rw [← linearPredictor_apply, hp_eq] at this
        exact this
      have hPhi : Φ M p ≤ 0 := sub_nonpos.mpr hle
      linarith
    · intro hpU
      have hpW : p ∈ (W : Set _) := hU hpU
      refine ⟨?_, hpW⟩
      have hp_eq : linearPredictor ψ M p = a p := by
        by_cases h0 : f₀ p = a p
        · have hpB : p ∈ B := ⟨hpW, Or.inl ⟨hpU, h0⟩⟩
          rw [hcB p hpB, h0]
        · have h1 : f₁ p = a p := by
            rcases min_choice (f₀ p) (f₁ p) with hmin | hmin
            · exact absurd hmin.symm h0
            · exact hmin.symm
          have hpB : p ∉ B := fun ⟨_, hdisj⟩ ↦ by
            rcases hdisj with ⟨_, ha⟩ | ⟨hnot, _⟩
            · exact h0 ha
            · exact hnot hpU
          rw [hcC p ⟨hpW, hpB⟩, h1]
      have hlt : linearScore ψ M (b p) p.1 p.2 < linearScore ψ M (a p) p.1 p.2 :=
        score_lt_of_argmaxToken_eq_of_lt (fun tok ↦ linearScore ψ M tok p.1 p.2)
          (hab p hpW) (by simpa only [linearPredictor_apply] using hp_eq)
      exact sub_pos.mpr hlt
  have hfin : Module.finrank ℝ V = Fintype.card D * d * (n + t) := by
    simp [V, Module.finrank_pi_fintype, mul_assoc]
  exact hfin ▸ card_le_finrank_of_setShatters_positivityClass Φ hShatPos

/-- Sharper binary VC dimension bound for `LinearPredictorClass ψ n t` when `D = Bool`: every
shattered set has cardinality at most `d * (n + t)`. -/
theorem card_le_of_setShatters_linearPredictorClass_bool {d n t : ℕ}
    (ψ : Bool → Fin d → ℝ) {W : Finset ((Fin n → Bool) × (Fin t → Bool))}
    (hW : SetShatters (LinearPredictorClass ψ n t) ↑W) :
    W.card ≤ d * (n + t) := by
  classical
  let V := Fin d → Fin (n + t) → ℝ
  let Φ : V →ₗ[ℝ] ((Fin n → Bool) × (Fin t → Bool)) → ℝ :=
    { toFun := fun w p ↦ ∑ j : Fin d, ∑ i : Fin (n + t), w j i * ψ (Fin.append p.1 p.2 i) j
      map_add' := fun w₁ w₂ ↦ by
        ext p
        dsimp only [Pi.add_apply]
        simp only [← Finset.sum_add_distrib, ← add_mul]
        rfl
      map_smul' := fun r w ↦ by
        ext p
        dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        simp only [Finset.mul_sum, ← mul_assoc]
        rfl }
  have hShatPos : SetShatters (positivityClass Φ) ↑W := by
    intro U hU
    obtain ⟨c, hcMem, hc⟩ := hW ((W : Set _) \ U) Set.sdiff_subset
    obtain ⟨M, rfl⟩ := mem_linearPredictorClass.mp hcMem
    let w : V := fun j i ↦ M false j i - M true j i
    refine ⟨fun p ↦ decide (0 < Φ w p), mem_positivityClass.mpr ⟨w, rfl⟩, Set.ext fun p ↦ ?_⟩
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, decide_eq_true_eq]
    have hdiff : Φ w p = linearScore ψ M false p.1 p.2 - linearScore ψ M true p.1 p.2 := by
      simp only [Φ, w, LinearMap.coe_mk, AddHom.coe_mk, linearScore_eq, sub_mul,
        Finset.sum_sub_distrib]
    have hmem : (linearPredictor ψ M p = true ∧ p ∈ (W : Set _)) ↔ p ∈ (W : Set _) \ U := by
      have := congrArg (fun s : Set _ ↦ p ∈ s) hc
      exact iff_of_eq (by simpa only [Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_singleton_iff] using this)
    constructor
    · rintro ⟨hpos, hpW⟩
      have hfalse : linearPredictor ψ M p ≠ true := by
        rw [ne_eq, linearPredictor_apply, argmaxToken_bool_eq_true_iff]
        linarith
      by_contra hpU
      exact hfalse (hmem.mpr ⟨hpW, hpU⟩).1
    · intro hpU
      have hpW : p ∈ (W : Set _) := hU hpU
      refine ⟨?_, hpW⟩
      have hnot : linearPredictor ψ M p ≠ true := fun ht ↦ (hmem.mp ⟨ht, hpW⟩).2 hpU
      rw [ne_eq, linearPredictor_apply, argmaxToken_bool_eq_true_iff] at hnot
      linarith
  have hfin : Module.finrank ℝ V = d * (n + t) := by
    simp [V, Module.finrank_pi_fintype]
  exact hfin ▸ card_le_finrank_of_setShatters_positivityClass Φ hShatPos

/-- **Proper PAC learnability of `H^Lin_t` for any finite dictionary `D`** (`main.tex:781`):
`LinearPredictorClass ψ n t` is properly realizably PAC learnable from
`m ≥ natarajanSampleSize (|D| * d * (n + t)) |D| ε δ` i.i.d. examples. -/
theorem isProperPACLearnerFor_linearPredictorClass
    {D : Type*} [Fintype D] [Nonempty D] [LinearOrder D]
    [MeasurableSpace D] [MeasurableSingletonClass D]
    {d n t m : ℕ} (ψ : D → Fin d → ℝ) {ε δ : Set.Ioo (0 : ℝ≥0) 1}
    (hm : natarajanSampleSize (Fintype.card D * d * (n + t)) (Fintype.card D)
      ε.val δ.val ≤ m) :
    IsProperPACLearnerFor m ε δ (LinearPredictorClass ψ n t) := by
  classical
  obtain ⟨A, hA⟩ := exists_isERM (m := m) (linearPredictorClass_nonempty ψ n t)
  rw [isProperPACLearnerFor_iff]
  refine ⟨A, fun S ↦ (hA S).1, fun μ _ hμ ↦ ?_⟩
  simpa only [ENNReal.ofReal_coe_nnreal] using
    hA.isConsistent.measure_pi_lt_error_le_of_natarajanSampleSize_le
      (fun _ hW ↦ card_le_of_natarajanShatters_linearPredictorClass ψ hW) hμ
      (by exact_mod_cast ε.prop.1) (by exact_mod_cast ε.prop.2.le)
      (by exact_mod_cast δ.prop.1) (by exact_mod_cast δ.prop.2.le) hm

/-- **Proper PAC learnability of binary `H^Lin_t`** (`main.tex:781`): for `D = Bool`,
`LinearPredictorClass ψ n t` is properly realizably PAC learnable from
`m ≥ vcSampleSize (d * (n + t)) ε δ` i.i.d. examples. -/
theorem isProperPACLearnerFor_linearPredictorClass_bool
    {d n t m : ℕ} (ψ : Bool → Fin d → ℝ) {ε δ : Set.Ioo (0 : ℝ≥0) 1}
    (hm : vcSampleSize (d * (n + t)) ε.val δ.val ≤ m) :
    IsProperPACLearnerFor m ε δ (LinearPredictorClass ψ n t) := by
  classical
  obtain ⟨A, hA⟩ := exists_isERM (m := m) (linearPredictorClass_nonempty ψ n t)
  rw [isProperPACLearnerFor_iff]
  refine ⟨A, fun S ↦ (hA S).1, fun μ _ hμ ↦ ?_⟩
  simpa only [ENNReal.ofReal_coe_nnreal] using
    hA.isConsistent.measure_pi_lt_error_le_of_vcSampleSize_le
      (fun _ hW ↦ card_le_of_setShatters_linearPredictorClass_bool ψ hW) hμ
      (by exact_mod_cast ε.prop.1) (by exact_mod_cast ε.prop.2.le)
      (by exact_mod_cast δ.prop.1) (by exact_mod_cast δ.prop.2.le) hm

/-- **Proper AR learnability of `H^Lin` for any finite dictionary `D`** (`main.tex:781`):
combining `isProperPACLearnerFor_linearPredictorClass` with Theorem 3.3 (`thm:ar_learnability`). -/
theorem isProperARLearnerFor_linearARClass
    {D : Type*} [Fintype D] [Nonempty D] [LinearOrder D]
    [MeasurableSpace D] [MeasurableSingletonClass D]
    {d n T m : ℕ} (hT : 1 ≤ T) (ψ : D → Fin d → ℝ) {ε δ : Set.Ioo (0 : ℝ≥0) 1}
    (hm : natarajanSampleSize (Fintype.card D * d * (n + T)) (Fintype.card D)
      (divIoo ε hT).val (divIoo δ hT).val ≤ m) :
    IsProperARLearnerFor T m ε δ (LinearARClass ψ n) := by
  rw [linearARClass_eq_arInfProductClass]
  refine isProperARLearnerFor_arInfProductClass hT
    (fun t ↦ linearPredictorClass_nonempty ψ n t) fun t ↦ ?_
  refine isProperPACLearnerFor_linearPredictorClass ψ (le_trans ?_ hm)
  unfold natarajanSampleSize
  have hε : (0 : ℝ) < (divIoo ε hT).val := by exact_mod_cast (divIoo ε hT).prop.1
  have hε1 : ((divIoo ε hT).val : ℝ) ≤ 1 := by exact_mod_cast (divIoo ε hT).prop.2.le
  have hlog1 : 0 ≤ Real.log (48 / ((divIoo ε hT).val : ℝ)) :=
    Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  have hk1 : (1 : ℝ) ≤ Fintype.card D := by exact_mod_cast Fintype.card_pos (α := D)
  have hlogk : 0 ≤ Real.log (Fintype.card D : ℝ) := Real.log_nonneg hk1
  have hle : (Fintype.card D * d * (n + t.val) : ℝ) ≤ Fintype.card D * d * (n + T) := by
    exact_mod_cast Nat.mul_le_mul_left _ (Nat.add_le_add_left t.isLt.le n)
  have htT : t.val ≤ T := t.isLt.le
  gcongr

/-- **Proper AR learnability of binary `H^Lin`** (`main.tex:781`): for `D = Bool`,
`LinearARClass ψ n` is properly AR learnable over horizon `T ≥ 1` from
`m ≥ vcSampleSize (d * (n + T)) (ε / T) (δ / T)` i.i.d. examples. -/
theorem isProperARLearnerFor_linearARClass_bool
    {d n T m : ℕ} (hT : 1 ≤ T) (ψ : Bool → Fin d → ℝ) {ε δ : Set.Ioo (0 : ℝ≥0) 1}
    (hm : vcSampleSize (d * (n + T)) (divIoo ε hT).val (divIoo δ hT).val ≤ m) :
    IsProperARLearnerFor T m ε δ (LinearARClass ψ n) := by
  rw [linearARClass_eq_arInfProductClass]
  refine isProperARLearnerFor_arInfProductClass hT
    (fun t ↦ linearPredictorClass_nonempty ψ n t) fun t ↦ ?_
  refine isProperPACLearnerFor_linearPredictorClass_bool ψ (le_trans ?_ hm)
  unfold vcSampleSize
  have hε : (0 : ℝ) < (divIoo ε hT).val := by exact_mod_cast (divIoo ε hT).prop.1
  have hε1 : ((divIoo ε hT).val : ℝ) ≤ 1 := by exact_mod_cast (divIoo ε hT).prop.2.le
  have hlog1 : 0 ≤ Real.log (48 / ((divIoo ε hT).val : ℝ)) :=
    Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  have htT : t.val ≤ T := t.isLt.le
  gcongr

/-- `LinearARClass ψ n` is AR learnable over any positive horizon `T ≥ 1` (`main.tex:781`). -/
theorem isARLearnable_linearARClass
    {D : Type*} [Fintype D] [Nonempty D] [LinearOrder D]
    [MeasurableSpace D] [MeasurableSingletonClass D]
    {d n T : ℕ} (hT : 1 ≤ T) (ψ : D → Fin d → ℝ) :
    IsARLearnable T (LinearARClass ψ n) :=
  isARLearnable_iff.mpr
    ⟨fun ε δ ↦ ⌈natarajanSampleSize (Fintype.card D * d * (n + T)) (Fintype.card D)
        (divIoo ε hT).val (divIoo δ hT).val⌉₊,
      isARLearnableWith_iff.mpr fun _ _ ↦
        (isProperARLearnerFor_linearARClass hT ψ (Nat.le_ceil _)).toIsARLearnerFor⟩

end LinearLearnability

/-! ### Theorem 3.6 (`thm:app_learning`): AR Learnability Implies Rollout Approximation -/

section TheoremAppLearning

variable {D : Type*} {n T : ℕ}

/-- Key induction of Theorem 3.6 (`main.tex:1066-1075`): if `h` predicts every token of `z`
given its prefix, then `arRollout h x t` matches the first `t` tokens of `z` for all `t ≤ T`. -/
theorem arRollout_eq_prefixList_of_forall_eq (h : ARFunction D n) (x : Fin n → D) (z : Fin T → D)
    (hz : ∀ t : Fin T, h (x, prefixList z t) = z t) :
    ∀ t : Fin T, arRollout h x t.val = prefixList z t := by
  intro ⟨k, hk⟩
  induction k with
  | zero =>
    rw [arRollout_zero, prefixList_zero]
  | succ k ih =>
    have hprev := ih (Nat.lt_of_succ_lt hk)
    rw [arRollout_succ, hprev, hz ⟨k, Nat.lt_of_succ_lt hk⟩]
    refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
    simp only [List.length_append, length_prefixList, List.length_singleton] at hi
    by_cases hlt : i < k
    · rw [List.getElem_append_left (by simp [hlt]), getElem_prefixList, getElem_prefixList]
    · have hik : i = k := by omega
      subst hik
      rw [List.getElem_append_right (by simp), getElem_prefixList]
      simp

/-- If both `h` and `ĥ` match all teacher-forced transitions along `(x, z)`, then their
auto-regressive outputs agree at step `T` (`main.tex:1068-1075`). -/
theorem arOutput_eq_of_forall_step_eq (hT : 1 ≤ T) (h h' : ARFunction D n)
    (x : Fin n → D) (z : Fin T → D)
    (hh : ∀ t : Fin T, h (x, prefixList z t) = z t)
    (hh' : ∀ t : Fin T, h' (x, prefixList z t) = z t) :
    arOutput h' T x = arOutput h T x := by
  let tLast : Fin T := ⟨T - 1, Nat.sub_lt (Nat.pos_of_ne_zero (by omega)) Nat.one_pos⟩
  have h1 : arRollout h x (T - 1) = prefixList z tLast :=
    arRollout_eq_prefixList_of_forall_eq h x z hh tLast
  have h2 : arRollout h' x (T - 1) = prefixList z tLast :=
    arRollout_eq_prefixList_of_forall_eq h' x z hh' tLast
  rw [arOutput_eq, arOutput_eq, h1, h2, hh tLast, hh' tLast]

/-- The pushforward distribution `arRealizableMeasure h T μX` generated by rolling out `h` is
AR-realizable by `h`. -/
theorem isARRealizableByFun_arRealizableMeasure [MeasurableSpace D] [Countable D]
    [MeasurableSingletonClass D] (h : ARFunction D n) (T : ℕ) (μX : Measure (Fin n → D)) :
    IsARRealizableByFun T (arRealizableMeasure h T μX) h := by
  have hmeas_map : Measurable (fun x : Fin n → D ↦ (x, arTrace h T x)) :=
    measurable_of_countable _
  have hmeas_set : MeasurableSet {p : (Fin n → D) × (Fin T → D) |
      ∃ t : Fin T, h (p.1, prefixList p.2 t) ≠ p.2 t} :=
    Set.to_countable _ |>.measurableSet
  rw [isARRealizableByFun_iff, arError_eq, arRealizableMeasure_eq,
    Measure.map_apply hmeas_map hmeas_set]
  have hempty : (fun x : Fin n → D ↦ (x, arTrace h T x)) ⁻¹'
      {p | ∃ t : Fin T, h (p.1, prefixList p.2 t) ≠ p.2 t} = ∅ := by
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists,
      not_not]
    intro t
    rw [prefixList_arTrace, arTrace_apply]
  rw [hempty, measure_empty]

/-- The first marginal of `arRealizableMeasure h T μX` is `μX`. -/
theorem map_fst_arRealizableMeasure [MeasurableSpace D] [Countable D]
    [MeasurableSingletonClass D] (h : ARFunction D n) (T : ℕ) (μX : Measure (Fin n → D)) :
    (arRealizableMeasure h T μX).map Prod.fst = μX := by
  rw [arRealizableMeasure_eq, Measure.map_map measurable_fst (measurable_of_countable _)]
  exact Measure.map_id

/-- `arRealizableMeasure h T μX` is a probability measure whenever `μX` is. -/
theorem isProbabilityMeasure_arRealizableMeasure [MeasurableSpace D] [Countable D]
    [MeasurableSingletonClass D] (h : ARFunction D n) (T : ℕ) (μX : Measure (Fin n → D))
    [IsProbabilityMeasure μX] :
    IsProbabilityMeasure (arRealizableMeasure h T μX) :=
  ⟨by
    rw [arRealizableMeasure_eq, Measure.map_apply (measurable_of_countable _) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩

/-- Under any distribution `μ` realizable by `h`, the inference-mode disagreement probability of
`ĥ^(T)` with `h^(T)` on the context marginal `μ.map Prod.fst` is bounded by the teacher-forcing
error `arError T μ ĥ` (`main.tex:1066-1075`). -/
theorem measure_arOutput_ne_le_arError [MeasurableSpace D] [Countable D]
    [MeasurableSingletonClass D] (hT : 1 ≤ T)
    {μ : Measure ((Fin n → D) × (Fin T → D))} {h : ARFunction D n}
    (hreal : IsARRealizableByFun T μ h) (h' : ARFunction D n) :
    (μ.map Prod.fst) {x : Fin n → D | arOutput h' T x ≠ arOutput h T x} ≤ arError T μ h' := by
  have hmeas : MeasurableSet {x : Fin n → D | arOutput h' T x ≠ arOutput h T x} :=
    Set.to_countable _ |>.measurableSet
  rw [Measure.map_apply measurable_fst hmeas]
  have hsub : Prod.fst ⁻¹' {x : Fin n → D | arOutput h' T x ≠ arOutput h T x} ⊆
      {p : (Fin n → D) × (Fin T → D) | ∃ t : Fin T, h (p.1, prefixList p.2 t) ≠ p.2 t} ∪
      {p : (Fin n → D) × (Fin T → D) | ∃ t : Fin T, h' (p.1, prefixList p.2 t) ≠ p.2 t} := by
    intro ⟨x, z⟩ hne
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_not] at hnot
    exact hne (arOutput_eq_of_forall_step_eq hT h h' x z hnot.1 hnot.2)
  calc μ (Prod.fst ⁻¹' {x | arOutput h' T x ≠ arOutput h T x})
      ≤ μ ({p | ∃ t : Fin T, h (p.1, prefixList p.2 t) ≠ p.2 t} ∪
          {p | ∃ t : Fin T, h' (p.1, prefixList p.2 t) ≠ p.2 t}) := measure_mono hsub
    _ ≤ μ {p | ∃ t : Fin T, h (p.1, prefixList p.2 t) ≠ p.2 t} +
        μ {p | ∃ t : Fin T, h' (p.1, prefixList p.2 t) ≠ p.2 t} := measure_union_le _ _
    _ = arError T μ h + arError T μ h' := by rw [arError_eq, arError_eq]
    _ = arError T μ h' := by rw [isARRealizableByFun_iff.mp hreal, zero_add]

/-- **Theorem 3.6 (`thm:app_learning`, `main.tex:801-804`, proof `main.tex:1063-1076`)**:
if `H` is AR learnable with sample complexity `m(ε, δ)`, then there is a learning algorithm that,
for any `ε, δ ∈ (0, 1)` and any probability distribution `μ` realizable by `h ∈ H`, given `m(ε, δ)`
i.i.d. samples from `μ`, fails with probability at most `δ` to output `ĥ` whose `T`-step rollout
`ε`-approximates `h^(T)` w.r.t. the context marginal `μ.map Prod.fst`. -/
theorem theorem_app_learning [MeasurableSpace D] [Countable D] [MeasurableSingletonClass D]
    (hT : 1 ≤ T) {H : ARHypothesisClass D n}
    {m : Set.Ioo (0 : ℝ≥0) 1 → Set.Ioo (0 : ℝ≥0) 1 → ℕ}
    (hLearn : IsARLearnableWith T H m) :
    ∀ ε δ : Set.Ioo (0 : ℝ≥0) 1, ∃ A : ARLearner D n T (m ε δ),
      ∀ (μ : Measure ((Fin n → D) × (Fin T → D))) [IsProbabilityMeasure μ],
        ∀ h ∈ H, IsARRealizableByFun T μ h →
          Measure.pi (fun _ : Fin (m ε δ) ↦ μ)
            {S : ARSample D n T (m ε δ) |
              ¬ AREpsApproximates (μ.map Prod.fst) (ε.val : ℝ≥0∞) (A S) T (arOutput h T)} ≤
            (δ.val : ℝ≥0∞) := by
  intro ε δ
  obtain ⟨A, hA⟩ := isARLearnerFor_iff.mp (isARLearnableWith_iff.mp hLearn ε δ)
  refine ⟨A, fun μ _ h hh hreal ↦ ?_⟩
  refine le_trans (measure_mono ?_) (hA μ (isARRealizableBy_iff.mpr ⟨h, hh, hreal⟩))
  intro S hnot
  simp only [Set.mem_ofPred_eq, arEpsApproximates_iff, not_le] at hnot ⊢
  exact lt_of_lt_of_le hnot (measure_arOutput_ne_le_arError hT hreal (A S))

/-- Proper-learner version of **Theorem 3.6 (`thm:app_learning`)**, guaranteeing `A S ∈ H`. -/
theorem theorem_app_learning_proper [MeasurableSpace D] [Countable D]
    [MeasurableSingletonClass D] (hT : 1 ≤ T) {H : ARHypothesisClass D n}
    {m : Set.Ioo (0 : ℝ≥0) 1 → Set.Ioo (0 : ℝ≥0) 1 → ℕ}
    (hLearn : IsProperARLearnableWith T H m) :
    ∀ ε δ : Set.Ioo (0 : ℝ≥0) 1, ∃ A : ARLearner D n T (m ε δ),
      (∀ S, A S ∈ H) ∧
      ∀ (μ : Measure ((Fin n → D) × (Fin T → D))) [IsProbabilityMeasure μ],
        ∀ h ∈ H, IsARRealizableByFun T μ h →
          Measure.pi (fun _ : Fin (m ε δ) ↦ μ)
            {S : ARSample D n T (m ε δ) |
              ¬ AREpsApproximates (μ.map Prod.fst) (ε.val : ℝ≥0∞) (A S) T (arOutput h T)} ≤
            (δ.val : ℝ≥0∞) := by
  intro ε δ
  obtain ⟨A, hAprop, hA⟩ := isProperARLearnerFor_iff.mp (isProperARLearnableWith_iff.mp hLearn ε δ)
  refine ⟨A, hAprop, fun μ _ h hh hreal ↦ ?_⟩
  refine le_trans (measure_mono ?_) (hA μ (isARRealizableBy_iff.mpr ⟨h, hh, hreal⟩))
  intro S hnot
  simp only [Set.mem_ofPred_eq, arEpsApproximates_iff, not_le] at hnot ⊢
  exact lt_of_lt_of_le hnot (measure_arOutput_ne_le_arError hT hreal (A S))

end TheoremAppLearning

end Papers.arxiv_2309_06979
