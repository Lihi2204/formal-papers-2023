module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcel Hernandez, Angel Garcia-Fernandez,
   Simon Maskell, "Non-Myopic Sensor Control for Target Search and Track Using a Sample-Based
   GOSPA Implementation", arXiv:2308.07088, https://arxiv.org/abs/2308.07088. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_07088.NonMyopicBellman
public import Papers.arxiv_2308_07088.BernoulliAnalytical

/-!
# Computational Complexity, Baseline Target Localization MSE, and Underestimation Witness

This module formalizes:
1. **Combinatorial branch counts** for sample-based non-myopic Bellman planning versus open-loop
   planning (`bellmanTwoStepStepBranches`, `bellmanTwoStepBranches`, `bellmanThreeStepBranches`,
   and `openLoopActionCount_eq`) from Section 6.2.3.
2. **Baseline target localization MSE** (`targetCondSqErr`, `baselineMse`, `baselineMse_two_eq`,
   `baselineFirstObj`, `exists_baselineOptFirstAction`) and its exact relationship to MS-GOSPA
   when target existence is certain and target states lie within cutoff `c`
   (`msGospa_map_singleton_eq_targetCondSqErr`,
   `msGospa_hypMeasure_eq_targetCondSqErr_of_unit_exist`) from Section 6.3.
3. **Concrete Bayesian strict underestimation and action-discrepancy witness** on
   `EuclideanSpace ℝ (Fin 2)` (`baselineWitness_values`, `baselineWitness_strict_underestimation`,
   `baselineWitness_action_discrepancy`, `baselineWitness_optFirstAction_discrepancy`) realizing
   Section 7.2.1.

## Main declarations

- `Papers.arxiv_2308_07088.bellmanTwoStepStepBranches`,
  `Papers.arxiv_2308_07088.bellmanTwoStepStepBranches_card`,
  `Papers.arxiv_2308_07088.bellmanTwoStepBranches`,
  `Papers.arxiv_2308_07088.bellmanTwoStepMinCount_eq`,
  `Papers.arxiv_2308_07088.bellmanThreeStepBranches`,
  `Papers.arxiv_2308_07088.bellmanThreeStepMinCount_eq`,
  `Papers.arxiv_2308_07088.openLoopActionCount_eq`:
  combinatorial counts for sample-based two-step and three-step Bellman branches versus
  open-loop action sequences.
- `Papers.arxiv_2308_07088.targetCondSqErr`,
  `Papers.arxiv_2308_07088.targetCondSqErr_sum_dirac`,
  `Papers.arxiv_2308_07088.baselineMse`, `Papers.arxiv_2308_07088.baselineMse_two_eq`,
  `Papers.arxiv_2308_07088.baselineFirstObj`,
  `Papers.arxiv_2308_07088.iInf_baselineMse_eq_iInf_firstObj`,
  `Papers.arxiv_2308_07088.exists_baselineOptFirstAction`:
  target-conditional squared localization error, multi-step baseline MSE, `T = 2` expansion,
  and existence of optimal baseline first-step actions.
- `Papers.arxiv_2308_07088.msGospa_map_singleton_eq_targetCondSqErr`,
  `Papers.arxiv_2308_07088.msGospa_hypMeasure_eq_targetCondSqErr_of_unit_exist`:
  exact agreement of single-target MS-GOSPA and target-conditional MSE under unit existence
  probability and cutoff bound.
- `Papers.arxiv_2308_07088.baselineWitness_values`,
  `Papers.arxiv_2308_07088.baselineWitness_strict_underestimation`,
  `Papers.arxiv_2308_07088.baselineWitness_action_discrepancy`,
  `Papers.arxiv_2308_07088.baselineWitness_optFirstAction_discrepancy`:
  concrete planar Bayesian witness where baseline MSE strictly underestimates AMMS-GOSPA and
  selects a strictly suboptimal search action.

## Source correspondence

- `arXiv_manuscript_Oct_2023.tex` (`arXiv:2308.07088`):
  - Section 6.2.3 (lines `1196-1200`): `bellmanTwoStepStepBranches_card`,
    `bellmanTwoStepMinCount_eq`, `bellmanThreeStepMinCount_eq`, `openLoopActionCount_eq`.
  - Section 6.3 (eqs. `(1269)-(1286)`): `targetCondSqErr`, `baselineMse`, `baselineMse_two_eq`,
    `baselineFirstObj`, `exists_baselineOptFirstAction`.
  - Section 7.2.1 (lines `1434-1445`): `baselineWitness_values`,
    `baselineWitness_strict_underestimation`, `baselineWitness_action_discrepancy`.

## Formalization Notes

None in this module.
-/

public section

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2308_07088

section ComputationalComplexity

/-- Single-step sampled branch set `(hypothesis, detection, sample)` for sample-based Bellman
planning with `n` target hypotheses and `nh` measurement samples per hypothesis-detection pair,
restricting the no-target hypothesis `none` to non-detection `false`. -/
def bellmanTwoStepStepBranches (n nh : ℕ) : Finset ((Option (Fin n) × Bool) × Fin nh) :=
  (Finset.univ.filter (fun p : Option (Fin n) × Bool ↦ p.1 = none → p.2 = false)) ×ˢ
    (Finset.univ : Finset (Fin nh))

/-- Definitional unfolding of `bellmanTwoStepStepBranches`. -/
lemma bellmanTwoStepStepBranches_def (n nh : ℕ) :
    bellmanTwoStepStepBranches n nh =
      (Finset.univ.filter (fun p : Option (Fin n) × Bool ↦ p.1 = none → p.2 = false)) ×ˢ
        (Finset.univ : Finset (Fin nh)) := by
  rfl

/-- Membership characterization for `bellmanTwoStepStepBranches`. -/
@[simp, grind =]
lemma mem_bellmanTwoStepStepBranches {n nh : ℕ} (p : (Option (Fin n) × Bool) × Fin nh) :
    p ∈ bellmanTwoStepStepBranches n nh ↔ (p.1.1 = none → p.1.2 = false) := by
  simp [bellmanTwoStepStepBranches_def]

/-- For each first-step action, the number of second-step Bellman minimizations equals
`(2 * n + 1) * nh`. -/
theorem bellmanTwoStepStepBranches_card (n nh : ℕ) :
    (bellmanTwoStepStepBranches n nh).card = (2 * n + 1) * nh := by
  rw [bellmanTwoStepStepBranches_def, Finset.card_product, Finset.card_univ, Fintype.card_fin]
  have hfil :
      Finset.univ.filter (fun p : Option (Fin n) × Bool ↦ p.1 = none → p.2 = false) =
        (Finset.univ : Finset (Option (Fin n) × Bool)).erase (none, true) := by
    ext ⟨o, s⟩
    cases o <;> cases s <;> simp
  rw [hfil, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_prod,
    Fintype.card_option, Fintype.card_fin, Fintype.card_bool]
  congr 1
  omega

/-- Full set of second-step minimization branches `(a₁, ((o, s), j))` for two-step sample-based
Bellman planning over finite action space `A`. -/
def bellmanTwoStepBranches (A : Type*) [Fintype A] (n nh : ℕ) :
    Finset (A × ((Option (Fin n) × Bool) × Fin nh)) :=
  Finset.univ ×ˢ bellmanTwoStepStepBranches n nh

/-- Definitional unfolding of `bellmanTwoStepBranches`. -/
lemma bellmanTwoStepBranches_def (A : Type*) [Fintype A] (n nh : ℕ) :
    bellmanTwoStepBranches A n nh = Finset.univ ×ˢ bellmanTwoStepStepBranches n nh := by
  rfl

/-- Membership characterization for `bellmanTwoStepBranches`. -/
@[simp, grind =]
lemma mem_bellmanTwoStepBranches {A : Type*} [Fintype A] {n nh : ℕ}
    (p : A × ((Option (Fin n) × Bool) × Fin nh)) :
    p ∈ bellmanTwoStepBranches A n nh ↔ (p.2.1.1 = none → p.2.1.2 = false) := by
  simp [bellmanTwoStepBranches_def]

/-- Total number of second-step minimizations in two-step sample-based Bellman planning:
`n_a * (2 * n + 1) * nh`. -/
theorem bellmanTwoStepMinCount_eq (A : Type*) [Fintype A] (n nh : ℕ) :
    (bellmanTwoStepBranches A n nh).card = Fintype.card A * (2 * n + 1) * nh := by
  rw [bellmanTwoStepBranches_def, Finset.card_product, Finset.card_univ,
    bellmanTwoStepStepBranches_card, mul_assoc]

/-- Set of third-step minimization branches for three-step sample-based Bellman planning, pairing
step-1 and step-2 `(action, hypothesis, detection, sample)` branches. -/
def bellmanThreeStepBranches (A : Type*) [Fintype A] (n nh : ℕ) :
    Finset ((A × ((Option (Fin n) × Bool) × Fin nh)) ×
      (A × ((Option (Fin n) × Bool) × Fin nh))) :=
  bellmanTwoStepBranches A n nh ×ˢ bellmanTwoStepBranches A n nh

/-- Definitional unfolding of `bellmanThreeStepBranches`. -/
lemma bellmanThreeStepBranches_def (A : Type*) [Fintype A] (n nh : ℕ) :
    bellmanThreeStepBranches A n nh =
      bellmanTwoStepBranches A n nh ×ˢ bellmanTwoStepBranches A n nh := by
  rfl

/-- Membership characterization for `bellmanThreeStepBranches`. -/
@[simp, grind =]
lemma mem_bellmanThreeStepBranches {A : Type*} [Fintype A] {n nh : ℕ}
    (p : (A × ((Option (Fin n) × Bool) × Fin nh)) ×
      (A × ((Option (Fin n) × Bool) × Fin nh))) :
    p ∈ bellmanThreeStepBranches A n nh ↔
      (p.1.2.1.1 = none → p.1.2.1.2 = false) ∧
        (p.2.2.1.1 = none → p.2.2.1.2 = false) := by
  simp [bellmanThreeStepBranches_def]

/-- Total number of third-step minimizations alone in three-step sample-based Bellman planning:
`((2 * n + 1) * nh * n_a) ^ 2`. -/
theorem bellmanThreeStepMinCount_eq (A : Type*) [Fintype A] (n nh : ℕ) :
    (bellmanThreeStepBranches A n nh).card = ((2 * n + 1) * nh * Fintype.card A) ^ 2 := by
  rw [bellmanThreeStepBranches_def, Finset.card_product, bellmanTwoStepMinCount_eq]
  ring

/-- Number of open-loop action sequences of horizon `T` over finite action space `A`:
`n_a ^ T`. -/
theorem openLoopActionCount_eq (A : Type*) [Fintype A] (T : ℕ) :
    Fintype.card (Fin T → A) = Fintype.card A ^ T := by
  simp

end ComputationalComplexity

section BaselineTargetMse

/-- Target-conditional expected squared localization error `∫ x, dist x xhat ^ 2 ∂μCond`. -/
noncomputable def targetCondSqErr {α : Type*} [PseudoMetricSpace α] [MeasurableSpace α]
    (μCond : Measure α) (xhat : α) : ℝ :=
  ∫ x, dist x xhat ^ 2 ∂μCond

/-- Definitional unfolding of `targetCondSqErr`. -/
lemma targetCondSqErr_def {α : Type*} [PseudoMetricSpace α] [MeasurableSpace α]
    (μCond : Measure α) (xhat : α) :
    targetCondSqErr μCond xhat = ∫ x, dist x xhat ^ 2 ∂μCond := by
  rfl

/-- `targetCondSqErr` is always nonnegative. -/
lemma targetCondSqErr_nonneg {α : Type*} [PseudoMetricSpace α] [MeasurableSpace α]
    (μCond : Measure α) (xhat : α) :
    0 ≤ targetCondSqErr μCond xhat := by
  rw [targetCondSqErr_def]
  exact integral_nonneg fun _ ↦ sq_nonneg _

/-- Evaluation of `targetCondSqErr` on a finite weighted sum of Dirac masses. -/
theorem targetCondSqErr_sum_dirac {α ι : Type*} [PseudoMetricSpace α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [Fintype ι] {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (x : ι → α) (xhat : α) :
    targetCondSqErr (Measure.sum fun i : ι ↦ ENNReal.ofReal (w i) • Measure.dirac (x i)) xhat =
      ∑ i : ι, w i * dist (x i) xhat ^ 2 := by
  rw [targetCondSqErr_def, integral_sum_dirac (fun _ ↦ ENNReal.ofReal_ne_top), tsum_fintype]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_eq_mul, ENNReal.toReal_ofReal (hw i)]

/-- Multi-step baseline target-conditional mean squared localization error `MSE_{1:T}(a)`
conditioned on a target existing. -/
noncomputable def baselineMse {α Z A : Type*} [PseudoMetricSpace α] [MeasurableSpace α]
    [MeasurableSpace Z] (lam : ℝ) (T : ℕ)
    (stepCond : (k : ℕ) → (Fin (k + 1) → A) → Kernel (Fin k → Z) Z)
    (postCond : (t : Fin T) → (Fin (t.1 + 1) → Z) → (Fin (t.1 + 1) → A) → Measure α)
    (est : (t : Fin T) → (Fin (t.1 + 1) → Z) → (Fin (t.1 + 1) → A) → α)
    (a : Fin T → A) : ℝ :=
  ∫ z : Fin T → Z,
    (∑ t : Fin T,
      lam ^ t.1 *
        targetCondSqErr
          (postCond t (prefixFun (t.1 + 1) t.2 z) (prefixFun (t.1 + 1) t.2 a))
          (est t (prefixFun (t.1 + 1) t.2 z) (prefixFun (t.1 + 1) t.2 a)))
    ∂(trajMeasure stepCond T a)

/-- Definitional unfolding of `baselineMse`. -/
lemma baselineMse_def {α Z A : Type*} [PseudoMetricSpace α] [MeasurableSpace α]
    [MeasurableSpace Z] (lam : ℝ) (T : ℕ)
    (stepCond : (k : ℕ) → (Fin (k + 1) → A) → Kernel (Fin k → Z) Z)
    (postCond : (t : Fin T) → (Fin (t.1 + 1) → Z) → (Fin (t.1 + 1) → A) → Measure α)
    (est : (t : Fin T) → (Fin (t.1 + 1) → Z) → (Fin (t.1 + 1) → A) → α)
    (a : Fin T → A) :
    baselineMse lam T stepCond postCond est a =
      ∫ z : Fin T → Z,
        (∑ t : Fin T,
          lam ^ t.1 *
            targetCondSqErr
              (postCond t (prefixFun (t.1 + 1) t.2 z) (prefixFun (t.1 + 1) t.2 a))
              (est t (prefixFun (t.1 + 1) t.2 z) (prefixFun (t.1 + 1) t.2 a)))
        ∂(trajMeasure stepCond T a) := by
  rfl

/-- `baselineMse` is nonnegative whenever `0 ≤ lam`. -/
lemma baselineMse_nonneg {α Z A : Type*} [PseudoMetricSpace α] [MeasurableSpace α]
    [MeasurableSpace Z] {lam : ℝ} (hlam : 0 ≤ lam) (T : ℕ)
    (stepCond : (k : ℕ) → (Fin (k + 1) → A) → Kernel (Fin k → Z) Z)
    (postCond : (t : Fin T) → (Fin (t.1 + 1) → Z) → (Fin (t.1 + 1) → A) → Measure α)
    (est : (t : Fin T) → (Fin (t.1 + 1) → Z) → (Fin (t.1 + 1) → A) → α)
    (a : Fin T → A) :
    0 ≤ baselineMse lam T stepCond postCond est a := by
  rw [baselineMse_def]
  refine integral_nonneg fun z ↦ Finset.sum_nonneg fun t _ ↦ ?_
  exact mul_nonneg (pow_nonneg hlam t.1) (targetCondSqErr_nonneg _ _)

private lemma measurableSingletonClass_of_subsingleton {Ω : Type*} [MeasurableSpace Ω]
    [Subsingleton Ω] : MeasurableSingletonClass Ω := by
  refine ⟨fun ω ↦ ?_⟩
  have h : ({ω} : Set Ω) = Set.univ := by ext x; simp [Subsingleton.elim x ω]
  rw [h]
  exact MeasurableSet.univ

private lemma trajMeasure_one_eq_map {Z A : Type*} [MeasurableSpace Z]
    (step : (k : ℕ) → (Fin (k + 1) → A) → Kernel (Fin k → Z) Z)
    [∀ k a, IsMarkovKernel (step k a)] (a : Fin 1 → A) :
    trajMeasure step 1 a =
      (step 0 a (fun i ↦ Fin.elim0 i)).map (fun z₁ (_ : Fin 1) ↦ z₁) := by
  rw [trajMeasure_succ, trajMeasure_zero]
  have hm : Measurable (fun h : Fin 0 → Z ↦
      (step 0 a h).map (Fin.snoc (α := fun _ ↦ Z) h)) := by
    have hconst : (fun h : Fin 0 → Z ↦ (step 0 a h).map (Fin.snoc (α := fun _ ↦ Z) h)) =
        fun _ ↦ (step 0 a (fun i ↦ Fin.elim0 i)).map
          (Fin.snoc (α := fun _ ↦ Z) (fun i ↦ Fin.elim0 i)) := by
      funext h
      obtain rfl : h = fun i ↦ Fin.elim0 i := Subsingleton.elim _ _
      rfl
    rw [hconst]
    exact measurable_const
  rw [Measure.dirac_bind hm]
  congr 1

private lemma integral_trajMeasure_one {Z A : Type*} [MeasurableSpace Z]
    (step : (k : ℕ) → (Fin (k + 1) → A) → Kernel (Fin k → Z) Z)
    [∀ k a, IsMarkovKernel (step k a)] (a : Fin 1 → A)
    {f : (Fin 1 → Z) → ℝ} (hf : Integrable f (trajMeasure step 1 a)) :
    ∫ z, f z ∂(trajMeasure step 1 a) =
      ∫ z₁, f (fun _ ↦ z₁) ∂(step 0 a (fun i ↦ Fin.elim0 i)) := by
  have : MeasurableSingletonClass (Fin 0 → Z) := measurableSingletonClass_of_subsingleton
  rw [integral_trajMeasure_step step 0 a hf, trajMeasure_zero, integral_dirac]
  have hsnoc : ∀ z₁ : Z,
      Fin.snoc (α := fun _ ↦ Z) (fun i ↦ Fin.elim0 i) z₁ = fun _ : Fin 1 ↦ z₁ :=
    fun z₁ ↦ by ext i; fin_cases i; exact Fin.snoc_last _ _
  simp_rw [hsnoc]

private lemma integrable_trajMeasure_one_iff {Z A : Type*} [MeasurableSpace Z]
    (step : (k : ℕ) → (Fin (k + 1) → A) → Kernel (Fin k → Z) Z)
    [∀ k a, IsMarkovKernel (step k a)] (a : Fin 1 → A) {f : (Fin 1 → Z) → ℝ} :
    Integrable f (trajMeasure step 1 a) ↔
      Integrable (fun z₁ ↦ f (fun _ ↦ z₁)) (step 0 a (fun i ↦ Fin.elim0 i)) := by
  let e : Z ≃ᵐ (Fin 1 → Z) := (MeasurableEquiv.funUnique (Fin 1) Z).symm
  have he : (⇑e : Z → Fin 1 → Z) = fun z₁ _ ↦ z₁ := rfl
  rw [trajMeasure_one_eq_map step a, ← he, e.measurableEmbedding.integrable_map_iff]
  rfl

/-- One-step (`T = 1`) expansion of `baselineMse`. -/
theorem baselineMse_one_eq {α Z A : Type*} [PseudoMetricSpace α] [MeasurableSpace α]
    [MeasurableSpace Z] (lam : ℝ)
    (stepCond : (k : ℕ) → (Fin (k + 1) → A) → Kernel (Fin k → Z) Z)
    [∀ k a, IsMarkovKernel (stepCond k a)]
    (postCond : (t : Fin 1) → (Fin (t.1 + 1) → Z) → (Fin (t.1 + 1) → A) → Measure α)
    (est : (t : Fin 1) → (Fin (t.1 + 1) → Z) → (Fin (t.1 + 1) → A) → α)
    (a : Fin 1 → A)
    (hint₀ : Integrable (fun z₁ : Z ↦
      targetCondSqErr (postCond 0 (fun _ ↦ z₁) a) (est 0 (fun _ ↦ z₁) a))
      (stepCond 0 a (fun i ↦ Fin.elim0 i))) :
    baselineMse lam 1 stepCond postCond est a =
      ∫ z₁ : Z, targetCondSqErr (postCond 0 (fun _ ↦ z₁) a) (est 0 (fun _ ↦ z₁) a)
        ∂(stepCond 0 a (fun i ↦ Fin.elim0 i)) := by
  rw [baselineMse_def]
  have hfn : (fun z : Fin 1 → Z ↦ ∑ t : Fin 1,
      lam ^ t.1 *
        targetCondSqErr (postCond t (prefixFun (t.1 + 1) t.2 z) (prefixFun (t.1 + 1) t.2 a))
          (est t (prefixFun (t.1 + 1) t.2 z) (prefixFun (t.1 + 1) t.2 a))) =
      fun z : Fin 1 → Z ↦ targetCondSqErr (postCond 0 z a) (est 0 z a) := by
    ext z; simp
  rw [hfn]
  exact integral_trajMeasure_one stepCond a
    ((integrable_trajMeasure_one_iff stepCond a).mpr hint₀)

/-- Two-step (`T = 2`) expansion of `baselineMse`. -/
theorem baselineMse_two_eq {α Z A : Type*} [PseudoMetricSpace α] [MeasurableSpace α]
    [MeasurableSpace Z] (lam : ℝ)
    (stepCond : (k : ℕ) → (Fin (k + 1) → A) → Kernel (Fin k → Z) Z)
    [∀ k a, IsMarkovKernel (stepCond k a)]
    (postCond : (t : Fin 2) → (Fin (t.1 + 1) → Z) → (Fin (t.1 + 1) → A) → Measure α)
    (est : (t : Fin 2) → (Fin (t.1 + 1) → Z) → (Fin (t.1 + 1) → A) → α)
    (a : Fin 2 → A)
    (hint₀ : Integrable (fun z₁ : Z ↦
      targetCondSqErr (postCond 0 (fun _ ↦ z₁) (fun _ ↦ a 0))
        (est 0 (fun _ ↦ z₁) (fun _ ↦ a 0)))
      (stepCond 0 (fun _ ↦ a 0) (fun i ↦ Fin.elim0 i)))
    (hint₁ : Integrable (fun z : Fin 2 → Z ↦
      targetCondSqErr (postCond 1 z a) (est 1 z a))
      (trajMeasure stepCond 2 a)) :
    baselineMse lam 2 stepCond postCond est a =
      ∫ z₁ : Z,
        (targetCondSqErr (postCond 0 (fun _ ↦ z₁) (fun _ ↦ a 0))
            (est 0 (fun _ ↦ z₁) (fun _ ↦ a 0)) +
          lam * ∫ z₂ : Z,
            targetCondSqErr
              (postCond 1 (Fin.snoc (α := fun _ ↦ Z) (fun _ ↦ z₁) z₂) a)
              (est 1 (Fin.snoc (α := fun _ ↦ Z) (fun _ ↦ z₁) z₂) a)
            ∂(stepCond 1 a (fun _ ↦ z₁)))
        ∂(stepCond 0 (fun _ ↦ a 0) (fun i ↦ Fin.elim0 i)) := by
  let a₁ : Fin 1 → A := fun _ ↦ a 0
  have ha_init : Fin.init a = a₁ := by ext i; fin_cases i; rfl
  let f₀ : (Fin 1 → Z) → ℝ := fun z₁ ↦ targetCondSqErr (postCond 0 z₁ a₁) (est 0 z₁ a₁)
  let f₁ : (Fin 2 → Z) → ℝ := fun z ↦ targetCondSqErr (postCond 1 z a) (est 1 z a)
  have hf₀_traj1 : Integrable f₀ (trajMeasure stepCond 1 (Fin.init a)) := by
    rw [ha_init]
    exact (integrable_trajMeasure_one_iff stepCond a₁).mpr hint₀
  have hm_init : Measurable (Fin.init : (Fin 2 → Z) → (Fin 1 → Z)) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply (Fin.castSucc i)
  have hf₀_traj2 : Integrable (fun z : Fin 2 → Z ↦ f₀ (Fin.init z))
      (trajMeasure stepCond 2 a) :=
    (trajMeasure_init_map stepCond 1 a ▸ hf₀_traj1).comp_measurable hm_init
  have hint_sum : (fun z : Fin 2 → Z ↦
      ∑ t : Fin 2,
        lam ^ t.1 *
          targetCondSqErr (postCond t (prefixFun (t.1 + 1) t.2 z) (prefixFun (t.1 + 1) t.2 a))
            (est t (prefixFun (t.1 + 1) t.2 z) (prefixFun (t.1 + 1) t.2 a))) =
      fun z ↦ f₀ (Fin.init z) + lam * f₁ z := by
    ext z
    rw [Fin.sum_univ_two]
    dsimp only [f₀, f₁]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one]
    rw [prefixFun_init z, prefixFun_init a, ha_init, prefixFun_refl 2 z, prefixFun_refl 2 a]
  have hint_f0_eq : ∫ z : Fin 2 → Z, f₀ (Fin.init z) ∂(trajMeasure stepCond 2 a) =
      ∫ z₁ : Z, f₀ (fun _ ↦ z₁) ∂(stepCond 0 a₁ (fun i ↦ Fin.elim0 i)) := by
    have hmap := trajMeasure_init_map stepCond 1 a
    rw [← integral_map hm_init.aemeasurable (hmap ▸ hf₀_traj1).aestronglyMeasurable,
      hmap, ha_init]
    exact integral_trajMeasure_one stepCond a₁ (ha_init ▸ hf₀_traj1)
  let g₁ : (Fin 1 → Z) → ℝ := fun h₁ ↦ ∫ z₂ : Z, f₁ (Fin.snoc h₁ z₂) ∂(stepCond 1 a h₁)
  have hg₁_int : Integrable g₁ (trajMeasure stepCond 1 a₁) := by
    let h₀ : Fin 0 → Z := fun i ↦ Fin.elim0 i
    have hcond0 : trajMeasure stepCond 2 a =
        (condTrajKernel stepCond 2 0 (Nat.zero_le 2) a) h₀ :=
      (condTrajKernel_zero stepCond 2 a).symm
    have hcond1 : ∀ h₁ : Fin 1 → Z,
        (condTrajKernel stepCond 2 1 (by omega) a) h₁ =
          (stepCond 1 a h₁).map (Fin.snoc (α := fun _ ↦ Z) h₁) := by
      intro h₁
      rw [condTrajKernel_succ stepCond 2 1 (by omega) (by omega) a, Kernel.comp_apply]
      have hself : (condTrajKernel stepCond 2 (1 + 1) (by omega) a :
          (Fin 2 → Z) → Measure (Fin 2 → Z)) = Measure.dirac :=
        funext fun h₂ ↦ condTrajKernel_self stepCond 2 (by omega) a h₂
      have hpref2 : prefixFun (1 + 1) (by omega) a = a := prefixFun_refl 2 a
      rw [hself, Measure.bind_dirac, hpref2, trajStepKernel_apply]
    have hstep0 : (trajStepKernel stepCond 0 (prefixFun 1 (by omega) a)) h₀ =
        trajMeasure stepCond 1 a₁ := by
      rw [trajStepKernel_apply, trajMeasure_one_eq_map stepCond a₁]
      have hpref : prefixFun 1 (by omega : 1 ≤ 2) a = a₁ := by
        rw [prefixFun_init, ha_init]
      have hsnoc : (Fin.snoc (α := fun _ ↦ Z) h₀) = fun z₁ (_ : Fin 1) ↦ z₁ := by
        ext z₁ i; fin_cases i; exact Fin.snoc_last _ _
      rw [hpref, hsnoc]
    have hcomp := hint₁
    rw [hcond0, condTrajKernel_succ stepCond 2 0 (Nat.zero_le 2) (by omega) a] at hcomp
    have hg_tilde : Integrable
        (fun h₁ : Fin 1 → Z ↦ ∫ z, f₁ z ∂((condTrajKernel stepCond 2 1 (by omega) a) h₁))
        (trajMeasure stepCond 1 a₁) := by
      rw [← hstep0]
      exact hcomp.integral_comp
    have hae_int : ∀ᵐ h₁ ∂(trajMeasure stepCond 1 a₁),
        Integrable f₁ ((stepCond 1 a h₁).map (Fin.snoc (α := fun _ ↦ Z) h₁)) := by
      rw [← hstep0]
      have hbind : Integrable f₁
          (((trajStepKernel stepCond 0 (prefixFun 1 (by omega) a)) h₀).bind
            (condTrajKernel stepCond 2 1 (by omega) a)) := by
        simpa only [Kernel.comp_apply] using hcomp
      have hae' := (Measure.integrable_bind_iff
        (condTrajKernel stepCond 2 1 (by omega) a).measurable
        hbind.aestronglyMeasurable).mp hbind |>.1
      filter_upwards [hae'] with h₁ hh₁
      rwa [← hcond1 h₁]
    refine hg_tilde.congr ?_
    filter_upwards [hae_int] with h₁ hh₁
    rw [hcond1 h₁,
      integral_map (measurable_finSnoc_right h₁).aemeasurable hh₁.aestronglyMeasurable]
  have hg₁_int0 : Integrable (fun z₁ : Z ↦ g₁ (fun _ ↦ z₁))
      (stepCond 0 a₁ (fun i ↦ Fin.elim0 i)) :=
    (integrable_trajMeasure_one_iff stepCond a₁).mp hg₁_int
  have hint_f1_eq : ∫ z : Fin 2 → Z, f₁ z ∂(trajMeasure stepCond 2 a) =
      ∫ z₁ : Z, g₁ (fun _ ↦ z₁) ∂(stepCond 0 a₁ (fun i ↦ Fin.elim0 i)) := by
    rw [integral_trajMeasure_step stepCond 1 a hint₁, ha_init]
    exact integral_trajMeasure_one stepCond a₁ hg₁_int
  rw [baselineMse_def, hint_sum, integral_add hf₀_traj2 (hint₁.const_mul lam),
    integral_const_mul, hint_f0_eq, hint_f1_eq, ← integral_const_mul]
  dsimp only [f₀, g₁, a₁]
  exact (integral_add hint₀ (hg₁_int0.const_mul lam)).symm

/-- Baseline first-step action objective minimizing `baselineMse` over future actions
`a_{2:T}`. -/
noncomputable def baselineFirstObj {α Z A : Type*} [PseudoMetricSpace α] [MeasurableSpace α]
    [MeasurableSpace Z] (lam : ℝ) (T : ℕ) (hT : 1 ≤ T)
    (stepCond : (k : ℕ) → (Fin (k + 1) → A) → Kernel (Fin k → Z) Z)
    (postCond : (t : Fin T) → (Fin (t.1 + 1) → Z) → (Fin (t.1 + 1) → A) → Measure α)
    (est : (t : Fin T) → (Fin (t.1 + 1) → Z) → (Fin (t.1 + 1) → A) → α)
    (a₁ : A) : ℝ :=
  ⨅ b : Fin (T - 1) → A,
    baselineMse lam T stepCond postCond est (appendVec hT (fun _ : Fin 1 ↦ a₁) b)

/-- Definitional unfolding of `baselineFirstObj`. -/
lemma baselineFirstObj_def {α Z A : Type*} [PseudoMetricSpace α] [MeasurableSpace α]
    [MeasurableSpace Z] (lam : ℝ) (T : ℕ) (hT : 1 ≤ T)
    (stepCond : (k : ℕ) → (Fin (k + 1) → A) → Kernel (Fin k → Z) Z)
    (postCond : (t : Fin T) → (Fin (t.1 + 1) → Z) → (Fin (t.1 + 1) → A) → Measure α)
    (est : (t : Fin T) → (Fin (t.1 + 1) → Z) → (Fin (t.1 + 1) → A) → α)
    (a₁ : A) :
    baselineFirstObj lam T hT stepCond postCond est a₁ =
      ⨅ b : Fin (T - 1) → A,
        baselineMse lam T stepCond postCond est (appendVec hT (fun _ : Fin 1 ↦ a₁) b) := by
  rfl

private lemma ciInf_prod_of_bddBelow_local {B₁ B₂ : Type*} [Nonempty B₁] [Nonempty B₂]
    {f : B₁ × B₂ → ℝ} (hf : BddBelow (Set.range f)) :
    (⨅ p : B₁ × B₂, f p) = ⨅ x : B₁, ⨅ y : B₂, f (x, y) := by
  refine le_antisymm ?_ ?_
  · refine le_ciInf fun x ↦ le_ciInf fun y ↦ ciInf_le hf (x, y)
  · refine le_ciInf fun ⟨x, y⟩ ↦ ?_
    have hbdd1 : BddBelow (Set.range fun x' : B₁ ↦ ⨅ y' : B₂, f (x', y')) := by
      refine ⟨hf.some, ?_⟩
      rintro _ ⟨x', rfl⟩
      exact le_ciInf fun y' ↦ hf.some_mem ⟨(x', y'), rfl⟩
    have hbdd2 : BddBelow (Set.range fun y' : B₂ ↦ f (x, y')) :=
      ⟨hf.some, by rintro _ ⟨y', rfl⟩; exact hf.some_mem ⟨(x, y'), rfl⟩⟩
    exact (ciInf_le hbdd1 x).trans (ciInf_le hbdd2 y)

/-- Splitting the global infimum of `baselineMse` over `Fin T → A` into the outer infimum of
`baselineFirstObj` over first-step actions `a₁ : A`. -/
theorem iInf_baselineMse_eq_iInf_firstObj {α Z A : Type*} [PseudoMetricSpace α]
    [MeasurableSpace α] [MeasurableSpace Z] [Nonempty A] {lam : ℝ} (hlam : 0 ≤ lam)
    (T : ℕ) (hT : 1 ≤ T)
    (stepCond : (k : ℕ) → (Fin (k + 1) → A) → Kernel (Fin k → Z) Z)
    (postCond : (t : Fin T) → (Fin (t.1 + 1) → Z) → (Fin (t.1 + 1) → A) → Measure α)
    (est : (t : Fin T) → (Fin (t.1 + 1) → Z) → (Fin (t.1 + 1) → A) → α) :
    (⨅ a : Fin T → A, baselineMse lam T stepCond postCond est a) =
      ⨅ a₁ : A, baselineFirstObj lam T hT stepCond postCond est a₁ := by
  let e := consTailEquiv 0 T hT A
  have hbdd : BddBelow (Set.range fun p : A × (Fin (T - 1) → A) ↦
      baselineMse lam T stepCond postCond est (e p)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨p, rfl⟩
    exact baselineMse_nonneg hlam T stepCond postCond est (e p)
  rw [(e.iInf_congr (f := fun p ↦ baselineMse lam T stepCond postCond est (e p))
      (g := baselineMse lam T stepCond postCond est) (fun _ ↦ rfl)).symm,
    ciInf_prod_of_bddBelow_local hbdd]
  refine iInf_congr fun a₁ ↦ ?_
  rw [baselineFirstObj_def]
  congr 1
  ext b
  have ha : e (a₁, b) = appendVec hT (fun _ : Fin 1 ↦ a₁) b := by
    have hzero : appendVec (Nat.zero_le T) (fun i ↦ Fin.elim0 i) (e (a₁, b)) = e (a₁, b) :=
      appendVec_zero _ _
    have hsnoc : Fin.snoc (α := fun _ ↦ A) (fun i ↦ Fin.elim0 i) a₁ = fun _ : Fin 1 ↦ a₁ := by
      ext i; fin_cases i; exact Fin.snoc_last _ _
    rw [← hzero, consTailEquiv_apply,
      appendVec_snoc_cons (Nat.zero_le T) hT (fun i ↦ Fin.elim0 i) a₁ b, hsnoc]
  rw [ha]

/-- Existence of an optimal baseline first-step action `a₁^b` on finite nonempty action spaces. -/
theorem exists_baselineOptFirstAction {α Z A : Type*} [PseudoMetricSpace α]
    [MeasurableSpace α] [MeasurableSpace Z] [Finite A] [Nonempty A]
    (lam : ℝ) (T : ℕ) (hT : 1 ≤ T)
    (stepCond : (k : ℕ) → (Fin (k + 1) → A) → Kernel (Fin k → Z) Z)
    (postCond : (t : Fin T) → (Fin (t.1 + 1) → Z) → (Fin (t.1 + 1) → A) → Measure α)
    (est : (t : Fin T) → (Fin (t.1 + 1) → Z) → (Fin (t.1 + 1) → A) → α) :
    ∃ a₁ : A, IsMinOnUniv (baselineFirstObj lam T hT stepCond postCond est) a₁ := by
  have : Fintype A := Fintype.ofFinite A
  obtain ⟨a₁, _, ha₁⟩ := Finset.exists_min_image Finset.univ
    (baselineFirstObj lam T hT stepCond postCond est) Finset.univ_nonempty
  exact ⟨a₁, (isMinOnUniv_iff _ _).mpr fun y ↦ ha₁ y (Finset.mem_univ y)⟩

/-- When ground-truth singletons `{x}` lie within cutoff `c` of `xhat` almost everywhere under
`μCond`, MS-GOSPA of `{xhat}` against the pushforward `μCond.map ({·})` equals
`targetCondSqErr μCond xhat`. -/
theorem msGospa_map_singleton_eq_targetCondSqErr {α : Type*} [PseudoMetricSpace α]
    [MeasurableSpace α] [MeasurableSpace (Finset α)]
    {c : ℝ} (hc : 0 < c) (μCond : Measure α) (xhat : α)
    (hm : Measurable (fun x : α ↦ ({x} : Finset α)))
    (hfm : AEStronglyMeasurable (fun X : Finset α ↦ Metric.gospaDist c 2 X {xhat} ^ 2)
      (μCond.map fun x : α ↦ ({x} : Finset α)))
    (hdist : ∀ᵐ x ∂μCond, dist x xhat ≤ c) :
    msGospa c (μCond.map fun x : α ↦ ({x} : Finset α)) {xhat} =
      targetCondSqErr μCond xhat := by
  rw [msGospa_def, integral_map hm.aemeasurable hfm, targetCondSqErr_def]
  refine integral_congr_ae ?_
  filter_upwards [hdist] with x hx
  rw [Metric.gospaDist_two_singleton_singleton_sq hc, ite_eq_left_iff.mpr (fun h ↦ absurd hx h)]
  ring

/-- When target existence probability is `1` (`bernoulliPrior 1 w`) and all particles lie within
cutoff `c` of `xhat`, MS-GOSPA of `{xhat}` equals the weighted squared localization error
`∑ i, w i * dist (x i) xhat ^ 2`. -/
theorem msGospa_hypMeasure_eq_targetCondSqErr_of_unit_exist {α ι : Type*}
    [PseudoMetricSpace α] [MeasurableSpace (Finset α)]
    [MeasurableSingletonClass (Finset α)] [Fintype ι]
    {c : ℝ} (hc : 0 < c) {w : ι → ℝ} (hw : IsProbDist w) (x : ι → α) (xhat : α)
    (hdist : ∀ i : ι, dist (x i) xhat ≤ c) :
    msGospa c (hypMeasure (bernoulliPrior 1 w) x) {xhat} =
      ∑ i : ι, w i * dist (x i) xhat ^ 2 := by
  have hp : IsProbDist (bernoulliPrior 1 w) := isProbDist_bernoulliPrior zero_le_one le_rfl hw
  rw [msGospa_hypMeasure_singleton hc hp x xhat, bernoulliPrior_none]
  simp only [sub_self, mul_zero, zero_add]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inCutoff_of_le (hdist i), bernoulliPrior_some]
  ring

/-- Under unit existence probability and the cutoff bound, `msGospa` of `{xhat}` agrees with
`targetCondSqErr` of the corresponding Dirac mixture on `α`. -/
theorem msGospa_hypMeasure_unit_exist_eq_targetCondSqErr {α ι : Type*}
    [PseudoMetricSpace α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace (Finset α)] [MeasurableSingletonClass (Finset α)] [Fintype ι]
    {c : ℝ} (hc : 0 < c) {w : ι → ℝ} (hw : IsProbDist w) (x : ι → α) (xhat : α)
    (hdist : ∀ i : ι, dist (x i) xhat ≤ c) :
    msGospa c (hypMeasure (bernoulliPrior 1 w) x) {xhat} =
      targetCondSqErr (Measure.sum fun i : ι ↦ ENNReal.ofReal (w i) • Measure.dirac (x i))
        xhat := by
  rw [msGospa_hypMeasure_eq_targetCondSqErr_of_unit_exist hc hw x xhat hdist,
    targetCondSqErr_sum_dirac hw.nonneg x xhat]

end BaselineTargetMse

section BaselineWitness

/-- Two target-state hypotheses `x₀ = (0, 0)` and `x₁ = (2, 0)` in `EuclideanSpace ℝ (Fin 2)`.
-/
noncomputable def baselineWitnessX : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![!₂[0, 0], !₂[2, 0]]

/-- Unfolding of `baselineWitnessX`. -/
lemma baselineWitnessX_def : baselineWitnessX = ![!₂[0, 0], !₂[2, 0]] := by rfl

/-- Evaluation of `baselineWitnessX` at `0`. -/
@[simp]
lemma baselineWitnessX_zero : baselineWitnessX 0 = !₂[0, 0] := by rfl

/-- Evaluation of `baselineWitnessX` at `1`. -/
@[simp]
lemma baselineWitnessX_one : baselineWitnessX 1 = !₂[2, 0] := by rfl

/-- Uniform single-target prior weights `[1 / 2, 1 / 2]` on `Fin 2`. -/
noncomputable def baselineWitnessW : Fin 2 → ℝ := ![1 / 2, 1 / 2]

/-- Unfolding of `baselineWitnessW`. -/
lemma baselineWitnessW_def : baselineWitnessW = ![1 / 2, 1 / 2] := by rfl

/-- `baselineWitnessW` is a probability distribution on `Fin 2`. -/
lemma isProbDist_baselineWitnessW : IsProbDist baselineWitnessW := by
  rw [isProbDist_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i <;> norm_num [baselineWitnessW]
  · norm_num [baselineWitnessW, Fin.sum_univ_two]

/-- Single-hypothesis observation distribution over `Unit ⊕ EuclideanSpace ℝ (Fin 2)` (`inl ()`
for no detection, `inr y` for a detection at `y`): action `0` noiselessly detects only `x₀`,
while action `1` detects both `x₀, x₁` with symmetric `±1` offset around `(1, 0)`. -/
noncomputable def baselineWitnessSingleObs (a : Fin 2) (o : Option (Fin 2)) :
    Measure (Unit ⊕ EuclideanSpace ℝ (Fin 2)) :=
  match a, o with
  | 0, none => Measure.dirac (Sum.inl ())
  | 0, some 0 => Measure.dirac (Sum.inr !₂[0, 0])
  | 0, some 1 => Measure.dirac (Sum.inl ())
  | 1, none => Measure.dirac (Sum.inl ())
  | 1, some _ =>
      ENNReal.ofReal (1 / 2) • Measure.dirac (Sum.inr !₂[0, 0]) +
        ENNReal.ofReal (1 / 2) • Measure.dirac (Sum.inr !₂[2, 0])

/-- Unfolding of `baselineWitnessSingleObs`. -/
lemma baselineWitnessSingleObs_def (a : Fin 2) (o : Option (Fin 2)) :
    baselineWitnessSingleObs a o =
      match a, o with
      | 0, none => Measure.dirac (Sum.inl ())
      | 0, some 0 => Measure.dirac (Sum.inr !₂[0, 0])
      | 0, some 1 => Measure.dirac (Sum.inl ())
      | 1, none => Measure.dirac (Sum.inl ())
      | 1, some _ =>
          ENNReal.ofReal (1 / 2) • Measure.dirac (Sum.inr !₂[0, 0]) +
            ENNReal.ofReal (1 / 2) • Measure.dirac (Sum.inr !₂[2, 0]) := by
  rfl

/-- Exact observation likelihood matching `baselineWitnessSingleObs`. -/
noncomputable def baselineWitnessLik (a : Fin 2) (z : Unit ⊕ EuclideanSpace ℝ (Fin 2))
    (o : Option (Fin 2)) : ℝ := by
  classical
  exact match a, o with
    | 0, none => if z = Sum.inl () then 1 else 0
    | 0, some 0 => if z = Sum.inr !₂[0, 0] then 1 else 0
    | 0, some 1 => if z = Sum.inl () then 1 else 0
    | 1, none => if z = Sum.inl () then 1 else 0
    | 1, some _ => if z = Sum.inr !₂[0, 0] ∨ z = Sum.inr !₂[2, 0] then 1 / 2 else 0

/-- Unfolding of `baselineWitnessLik`. -/
lemma baselineWitnessLik_def (a : Fin 2) (z : Unit ⊕ EuclideanSpace ℝ (Fin 2))
    (o : Option (Fin 2)) :
    baselineWitnessLik a z o =
      match a, o with
      | 0, none => ({Sum.inl ()} : Set (Unit ⊕ EuclideanSpace ℝ (Fin 2))).indicator 1 z
      | 0, some 0 =>
          ({Sum.inr !₂[0, 0]} : Set (Unit ⊕ EuclideanSpace ℝ (Fin 2))).indicator 1 z
      | 0, some 1 => ({Sum.inl ()} : Set (Unit ⊕ EuclideanSpace ℝ (Fin 2))).indicator 1 z
      | 1, none => ({Sum.inl ()} : Set (Unit ⊕ EuclideanSpace ℝ (Fin 2))).indicator 1 z
      | 1, some _ =>
          ({Sum.inr !₂[0, 0], Sum.inr !₂[2, 0]} :
            Set (Unit ⊕ EuclideanSpace ℝ (Fin 2))).indicator (fun _ ↦ (1 / 2 : ℝ)) z := by
  classical
  fin_cases a <;> rcases o with _ | i
  · simp [baselineWitnessLik, Set.indicator]
  · fin_cases i <;> simp [baselineWitnessLik, Set.indicator]
  · simp [baselineWitnessLik, Set.indicator]
  · fin_cases i <;> simp [baselineWitnessLik, Set.indicator]

/-- Unconditional observation kernel averaging `baselineWitnessSingleObs` against the Bernoulli
prior `bernoulliPrior (1 / 2) baselineWitnessW`. -/
noncomputable def baselineWitnessStep (k : ℕ) (a : Fin (k + 1) → Fin 2) :
    Kernel (Fin k → Unit ⊕ EuclideanSpace ℝ (Fin 2)) (Unit ⊕ EuclideanSpace ℝ (Fin 2)) :=
  Kernel.const _
    (Measure.sum fun o : Option (Fin 2) ↦
      ENNReal.ofReal (bernoulliPrior (1 / 2) baselineWitnessW o) •
        baselineWitnessSingleObs (a (Fin.last k)) o)

/-- Unfolding of `baselineWitnessStep`. -/
lemma baselineWitnessStep_def (k : ℕ) (a : Fin (k + 1) → Fin 2) :
    baselineWitnessStep k a =
      Kernel.const _
        (Measure.sum fun o : Option (Fin 2) ↦
          ENNReal.ofReal (bernoulliPrior (1 / 2) baselineWitnessW o) •
            baselineWitnessSingleObs (a (Fin.last k)) o) := by
  rfl

/-- Target-conditional observation kernel averaging `baselineWitnessSingleObs` against the
conditional target-state weights `baselineWitnessW`. -/
noncomputable def baselineWitnessStepCond (k : ℕ) (a : Fin (k + 1) → Fin 2) :
    Kernel (Fin k → Unit ⊕ EuclideanSpace ℝ (Fin 2)) (Unit ⊕ EuclideanSpace ℝ (Fin 2)) :=
  Kernel.const _
    (Measure.sum fun i : Fin 2 ↦
      ENNReal.ofReal (baselineWitnessW i) •
        baselineWitnessSingleObs (a (Fin.last k)) (some i))

/-- Unfolding of `baselineWitnessStepCond`. -/
lemma baselineWitnessStepCond_def (k : ℕ) (a : Fin (k + 1) → Fin 2) :
    baselineWitnessStepCond k a =
      Kernel.const _
        (Measure.sum fun i : Fin 2 ↦
          ENNReal.ofReal (baselineWitnessW i) •
            baselineWitnessSingleObs (a (Fin.last k)) (some i)) := by
  rfl

private lemma isProbabilityMeasure_singleObs (a : Fin 2) (o : Option (Fin 2)) :
    IsProbabilityMeasure (baselineWitnessSingleObs a o) := by
  refine ⟨?_⟩
  fin_cases a <;> rcases o with _ | i
  · simp [baselineWitnessSingleObs_def]
  · fin_cases i <;> simp [baselineWitnessSingleObs_def]
  · simp [baselineWitnessSingleObs_def]
  · fin_cases i <;>
    · simp only [baselineWitnessSingleObs_def, add_apply, smul_apply, smul_eq_mul,
        measure_univ, mul_one]
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num

/-- `baselineWitnessStep` is a Markov kernel for all `k` and `a`. -/
instance instIsMarkovKernel_baselineWitnessStep (k : ℕ) (a : Fin (k + 1) → Fin 2) :
    IsMarkovKernel (baselineWitnessStep k a) := by
  refine ⟨fun _ ↦ ⟨?_⟩⟩
  rw [baselineWitnessStep_def, Kernel.const_apply, Measure.sum_apply _ MeasurableSet.univ,
    tsum_fintype]
  have hp : IsProbDist (bernoulliPrior (1 / 2) baselineWitnessW) :=
    isProbDist_bernoulliPrior (by norm_num) (by norm_num) isProbDist_baselineWitnessW
  simp only [smul_apply, smul_eq_mul]
  have huniv : ∀ o : Option (Fin 2),
      baselineWitnessSingleObs (a (Fin.last k)) o Set.univ = 1 :=
    fun o ↦ (isProbabilityMeasure_singleObs (a (Fin.last k)) o).measure_univ
  simp_rw [huniv, mul_one]
  exact hp.sum_ofReal

/-- `baselineWitnessStepCond` is a Markov kernel for all `k` and `a`. -/
instance instIsMarkovKernel_baselineWitnessStepCond (k : ℕ) (a : Fin (k + 1) → Fin 2) :
    IsMarkovKernel (baselineWitnessStepCond k a) := by
  refine ⟨fun _ ↦ ⟨?_⟩⟩
  rw [baselineWitnessStepCond_def, Kernel.const_apply, Measure.sum_apply _ MeasurableSet.univ,
    tsum_fintype]
  simp only [smul_apply, smul_eq_mul]
  have huniv : ∀ i : Fin 2,
      baselineWitnessSingleObs (a (Fin.last k)) (some i) Set.univ = 1 :=
    fun i ↦ (isProbabilityMeasure_singleObs (a (Fin.last k)) (some i)).measure_univ
  simp_rw [huniv, mul_one]
  exact isProbDist_baselineWitnessW.sum_ofReal

/-- Exact Bayesian target-hypothesis posterior measure for the witness at horizon `T = 1`. -/
noncomputable def baselineWitnessPost
    (mS : MeasurableSpace (Finset (EuclideanSpace ℝ (Fin 2))))
    (t : Fin 1) (z : Fin (t.1 + 1) → Unit ⊕ EuclideanSpace ℝ (Fin 2))
    (a : Fin (t.1 + 1) → Fin 2) :
    Measure (Finset (EuclideanSpace ℝ (Fin 2))) :=
  @hypMeasure (EuclideanSpace ℝ (Fin 2)) (Fin 2) mS
    (postProb (1 / 2) baselineWitnessW (fun _ : Fin 1 ↦ baselineWitnessLik (a 0) (z 0)))
    baselineWitnessX

/-- Unfolding of `baselineWitnessPost`. -/
lemma baselineWitnessPost_def
    (mS : MeasurableSpace (Finset (EuclideanSpace ℝ (Fin 2))))
    (t : Fin 1) (z : Fin (t.1 + 1) → Unit ⊕ EuclideanSpace ℝ (Fin 2))
    (a : Fin (t.1 + 1) → Fin 2) :
    baselineWitnessPost mS t z a =
      @hypMeasure (EuclideanSpace ℝ (Fin 2)) (Fin 2) mS
        (postProb (1 / 2) baselineWitnessW (fun _ : Fin 1 ↦ baselineWitnessLik (a 0) (z 0)))
        baselineWitnessX := by
  rfl

/-- Target-conditional Bayesian posterior state measure for the witness at horizon `T = 1`. -/
noncomputable def baselineWitnessPostCond
    (t : Fin 1) (z : Fin (t.1 + 1) → Unit ⊕ EuclideanSpace ℝ (Fin 2))
    (a : Fin (t.1 + 1) → Fin 2) :
    Measure (EuclideanSpace ℝ (Fin 2)) :=
  Measure.sum fun i : Fin 2 ↦
    ENNReal.ofReal
      (targetPostWeight (1 / 2) baselineWitnessW
        (fun _ : Fin 1 ↦ baselineWitnessLik (a 0) (z 0)) i) •
      Measure.dirac (baselineWitnessX i)

/-- Unfolding of `baselineWitnessPostCond`. -/
lemma baselineWitnessPostCond_def
    (t : Fin 1) (z : Fin (t.1 + 1) → Unit ⊕ EuclideanSpace ℝ (Fin 2))
    (a : Fin (t.1 + 1) → Fin 2) :
    baselineWitnessPostCond t z a =
      Measure.sum fun i : Fin 2 ↦
        ENNReal.ofReal
          (targetPostWeight (1 / 2) baselineWitnessW
            (fun _ : Fin 1 ↦ baselineWitnessLik (a 0) (z 0)) i) •
          Measure.dirac (baselineWitnessX i) := by
  rfl

/-- Target-conditional posterior mean estimator `xHatE` for the witness at horizon `T = 1`. -/
noncomputable def baselineWitnessEst
    (t : Fin 1) (z : Fin (t.1 + 1) → Unit ⊕ EuclideanSpace ℝ (Fin 2))
    (a : Fin (t.1 + 1) → Fin 2) :
    EuclideanSpace ℝ (Fin 2) :=
  xHatE
    (targetPostWeight (1 / 2) baselineWitnessW
      (fun _ : Fin 1 ↦ baselineWitnessLik (a 0) (z 0)))
    baselineWitnessX

/-- Unfolding of `baselineWitnessEst`. -/
lemma baselineWitnessEst_def
    (t : Fin 1) (z : Fin (t.1 + 1) → Unit ⊕ EuclideanSpace ℝ (Fin 2))
    (a : Fin (t.1 + 1) → Fin 2) :
    baselineWitnessEst t z a =
      xHatE
        (targetPostWeight (1 / 2) baselineWitnessW
          (fun _ : Fin 1 ↦ baselineWitnessLik (a 0) (z 0)))
        baselineWitnessX := by
  rfl

private lemma measurableSingletonClass_witnessObs :
    MeasurableSingletonClass (Unit ⊕ EuclideanSpace ℝ (Fin 2)) := by
  refine ⟨fun z ↦ ?_⟩
  rcases z with ⟨⟩ | y
  · convert MeasurableSet.inl_image MeasurableSet.univ
    ext x; cases x <;> simp
  · convert MeasurableSet.inr_image (measurableSet_singleton y)
    ext x; simp

private lemma dist_witnessX_eq_two : dist (baselineWitnessX 0) (baselineWitnessX 1) = 2 := by
  rw [← sq_eq_sq₀ dist_nonneg (by norm_num), EuclideanSpace.dist_sq_eq]
  simp only [Fin.sum_univ_two, baselineWitnessX_zero, baselineWitnessX_one, Real.dist_eq, sq_abs]
  norm_num

private lemma witness_pt_ne_inl_zero :
    (Sum.inr !₂[(0 : ℝ), 0] : Unit ⊕ EuclideanSpace ℝ (Fin 2)) ≠ Sum.inl () := by
  intro h; cases h

private lemma witness_pt_ne_inl_two :
    (Sum.inr !₂[(2 : ℝ), 0] : Unit ⊕ EuclideanSpace ℝ (Fin 2)) ≠ Sum.inl () := by
  intro h; cases h

private lemma integrable_singleObs (a : Fin 2) (o : Option (Fin 2))
    (f : Unit ⊕ EuclideanSpace ℝ (Fin 2) → ℝ) :
    Integrable f (baselineWitnessSingleObs a o) := by
  have : MeasurableSingletonClass (Unit ⊕ EuclideanSpace ℝ (Fin 2)) :=
    measurableSingletonClass_witnessObs
  fin_cases a <;> rcases o with _ | i
  · exact integrable_dirac (by simp)
  · fin_cases i <;> exact integrable_dirac (by simp)
  · exact integrable_dirac (by simp)
  · fin_cases i <;>
    · rw [baselineWitnessSingleObs_def]
      exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top |>.add_measure
        ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)

private lemma integral_singleObs (a : Fin 2) (o : Option (Fin 2))
    (f : Unit ⊕ EuclideanSpace ℝ (Fin 2) → ℝ) :
    ∫ z, f z ∂(baselineWitnessSingleObs a o) =
      match a, o with
      | 0, none => f (Sum.inl ())
      | 0, some 0 => f (Sum.inr !₂[0, 0])
      | 0, some 1 => f (Sum.inl ())
      | 1, none => f (Sum.inl ())
      | 1, some _ => (1 / 2) * f (Sum.inr !₂[0, 0]) + (1 / 2) * f (Sum.inr !₂[2, 0]) := by
  have : MeasurableSingletonClass (Unit ⊕ EuclideanSpace ℝ (Fin 2)) :=
    measurableSingletonClass_witnessObs
  fin_cases a <;> rcases o with _ | i
  · exact integral_dirac f (Sum.inl ())
  · fin_cases i <;> exact integral_dirac f _
  · exact integral_dirac f (Sum.inl ())
  · fin_cases i <;>
    · rw [baselineWitnessSingleObs_def,
        integral_add_measure ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
          ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
        integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
        ENNReal.toReal_ofReal (by norm_num)]
      simp only [smul_eq_mul]

private lemma integrable_witnessStep_zero (a : Fin 2)
    (f : Unit ⊕ EuclideanSpace ℝ (Fin 2) → ℝ) :
    Integrable f (baselineWitnessStep 0 (fun _ ↦ a) (fun i ↦ Fin.elim0 i)) := by
  rw [baselineWitnessStep_def, Kernel.const_apply]
  refine integrable_sum_measure (fun o ↦ (integrable_singleObs a o f).smul_measure
    ENNReal.ofReal_ne_top) (hasSum_fintype _).summable

private lemma integrable_witnessStepCond_zero (a : Fin 2)
    (f : Unit ⊕ EuclideanSpace ℝ (Fin 2) → ℝ) :
    Integrable f (baselineWitnessStepCond 0 (fun _ ↦ a) (fun i ↦ Fin.elim0 i)) := by
  rw [baselineWitnessStepCond_def, Kernel.const_apply]
  refine integrable_sum_measure (fun i ↦ (integrable_singleObs a (some i) f).smul_measure
    ENNReal.ofReal_ne_top) (hasSum_fintype _).summable

private lemma integral_witnessStep_zero (a : Fin 2)
    (f : Unit ⊕ EuclideanSpace ℝ (Fin 2) → ℝ) :
    ∫ z, f z ∂(baselineWitnessStep 0 (fun _ ↦ a) (fun i ↦ Fin.elim0 i)) =
      ∑ o : Option (Fin 2),
        bernoulliPrior (1 / 2) baselineWitnessW o *
          ∫ z, f z ∂(baselineWitnessSingleObs a o) := by
  have hpi : IsProbDist (bernoulliPrior (1 / 2) baselineWitnessW) :=
    isProbDist_bernoulliPrior (by norm_num) (by norm_num) isProbDist_baselineWitnessW
  have hint := integrable_witnessStep_zero a f
  rw [baselineWitnessStep_def, Kernel.const_apply] at hint ⊢
  rw [integral_sum_measure hint, tsum_fintype]
  refine Finset.sum_congr rfl fun o _ ↦ ?_
  rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal (hpi.nonneg o)]

private lemma integral_witnessStepCond_zero (a : Fin 2)
    (f : Unit ⊕ EuclideanSpace ℝ (Fin 2) → ℝ) :
    ∫ z, f z ∂(baselineWitnessStepCond 0 (fun _ ↦ a) (fun i ↦ Fin.elim0 i)) =
      ∑ i : Fin 2,
        baselineWitnessW i * ∫ z, f z ∂(baselineWitnessSingleObs a (some i)) := by
  have hint := integrable_witnessStepCond_zero a f
  rw [baselineWitnessStepCond_def, Kernel.const_apply] at hint ⊢
  rw [integral_sum_measure hint, tsum_fintype]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_smul_measure, smul_eq_mul,
    ENNReal.toReal_ofReal (isProbDist_baselineWitnessW.nonneg i)]

private lemma witness_isProbDist_postProb (a : Fin 2) (z : Unit ⊕ EuclideanSpace ℝ (Fin 2))
    (hγ : 0 < gammaNorm (1 / 2) baselineWitnessW (fun _ : Fin 1 ↦ baselineWitnessLik a z)) :
    IsProbDist (postProb (1 / 2) baselineWitnessW (fun _ : Fin 1 ↦ baselineWitnessLik a z)) := by
  refine isProbDist_postProb (by norm_num) (by norm_num) isProbDist_baselineWitnessW ?_ hγ
  intro j o
  fin_cases j
  classical
  rcases o with _ | i
  · dsimp only [baselineWitnessLik]; fin_cases a <;> split_ifs <;> norm_num
  · fin_cases a <;> fin_cases i <;> dsimp only [baselineWitnessLik] <;> split_ifs <;> norm_num

private lemma witness_targetErr_a0 (z₁ : Unit ⊕ EuclideanSpace ℝ (Fin 2))
    (hz : z₁ = Sum.inl () ∨ z₁ = Sum.inr !₂[0, 0]) :
    targetCondSqErr (baselineWitnessPostCond 0 (fun _ ↦ z₁) (fun _ ↦ 0))
      (baselineWitnessEst 0 (fun _ ↦ z₁) (fun _ ↦ 0)) = 0 := by
  classical
  let lik : Fin 1 → Option (Fin 2) → ℝ := fun _ ↦ baselineWitnessLik 0 z₁
  have hlam : lambdaNorm (1 / 2) baselineWitnessW lik = 1 / 4 := by
    rw [lambdaNorm_def, Fin.sum_univ_two]
    rcases hz with rfl | rfl <;>
      simp [lik, baselineWitnessLik, unnormPost_def, baselineWitnessW,
        witness_pt_ne_inl_zero, witness_pt_ne_inl_zero.symm] <;> norm_num
  rcases hz with rfl | rfl
  · have hw0 : targetPostWeight (1 / 2) baselineWitnessW lik 0 = 0 := by
      rw [targetPostWeight_def, hlam, unnormPost_def]
      simp [lik, baselineWitnessLik, witness_pt_ne_inl_zero.symm]
    have hw1 : targetPostWeight (1 / 2) baselineWitnessW lik 1 = 1 := by
      rw [targetPostWeight_def, hlam, unnormPost_def]
      simp [lik, baselineWitnessLik, baselineWitnessW]
      norm_num
    have hest : baselineWitnessEst 0 (fun _ ↦ Sum.inl ()) (fun _ ↦ 0) = baselineWitnessX 1 := by
      ext l
      rw [baselineWitnessEst_def, xHatE_apply, Fin.sum_univ_two]
      change targetPostWeight (1 / 2) baselineWitnessW lik 0 * baselineWitnessX 0 l +
          targetPostWeight (1 / 2) baselineWitnessW lik 1 * baselineWitnessX 1 l =
        baselineWitnessX 1 l
      rw [hw0, hw1]; ring
    rw [baselineWitnessPostCond_def, hest]
    change targetCondSqErr
        (Measure.sum fun i : Fin 2 ↦
          ENNReal.ofReal (targetPostWeight (1 / 2) baselineWitnessW lik i) •
            Measure.dirac (baselineWitnessX i))
        (baselineWitnessX 1) = 0
    rw [targetCondSqErr_sum_dirac
        (fun i ↦ by fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] <;>
          linarith [hw0, hw1])
        baselineWitnessX (baselineWitnessX 1),
      Fin.sum_univ_two, hw0, hw1]
    simp
  · have hw0 : targetPostWeight (1 / 2) baselineWitnessW lik 0 = 1 := by
      rw [targetPostWeight_def, hlam, unnormPost_def]
      simp [lik, baselineWitnessLik, baselineWitnessW]
      norm_num
    have hw1 : targetPostWeight (1 / 2) baselineWitnessW lik 1 = 0 := by
      rw [targetPostWeight_def, hlam, unnormPost_def]
      simp [lik, baselineWitnessLik, witness_pt_ne_inl_zero]
    have hest : baselineWitnessEst 0 (fun _ ↦ Sum.inr !₂[0, 0]) (fun _ ↦ 0) =
        baselineWitnessX 0 := by
      ext l
      rw [baselineWitnessEst_def, xHatE_apply, Fin.sum_univ_two]
      change targetPostWeight (1 / 2) baselineWitnessW lik 0 * baselineWitnessX 0 l +
          targetPostWeight (1 / 2) baselineWitnessW lik 1 * baselineWitnessX 1 l =
        baselineWitnessX 0 l
      rw [hw0, hw1]; ring
    rw [baselineWitnessPostCond_def, hest]
    change targetCondSqErr
        (Measure.sum fun i : Fin 2 ↦
          ENNReal.ofReal (targetPostWeight (1 / 2) baselineWitnessW lik i) •
            Measure.dirac (baselineWitnessX i))
        (baselineWitnessX 0) = 0
    rw [targetCondSqErr_sum_dirac
        (fun i ↦ by fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] <;>
          linarith [hw0, hw1])
        baselineWitnessX (baselineWitnessX 0),
      Fin.sum_univ_two, hw0, hw1]
    simp

private lemma witness_targetErr_a1_hit {z₁ : Unit ⊕ EuclideanSpace ℝ (Fin 2)}
    (hz : z₁ = Sum.inr !₂[0, 0] ∨ z₁ = Sum.inr !₂[2, 0]) :
    targetCondSqErr (baselineWitnessPostCond 0 (fun _ ↦ z₁) (fun _ ↦ 1))
      (baselineWitnessEst 0 (fun _ ↦ z₁) (fun _ ↦ 1)) = 1 := by
  classical
  let lik : Fin 1 → Option (Fin 2) → ℝ := fun _ ↦ baselineWitnessLik 1 z₁
  have hlam : lambdaNorm (1 / 2) baselineWitnessW lik = 1 / 4 := by
    rw [lambdaNorm_def, Fin.sum_univ_two]
    simp [lik, baselineWitnessLik, hz, unnormPost_def, baselineWitnessW]
    norm_num
  have hw0 : targetPostWeight (1 / 2) baselineWitnessW lik 0 = 1 / 2 := by
    rw [targetPostWeight_def, hlam, unnormPost_def]
    simp [lik, baselineWitnessLik, hz, baselineWitnessW]
    norm_num
  have hw1 : targetPostWeight (1 / 2) baselineWitnessW lik 1 = 1 / 2 := by
    rw [targetPostWeight_def, hlam, unnormPost_def]
    simp [lik, baselineWitnessLik, hz, baselineWitnessW]
    norm_num
  have hest : baselineWitnessEst 0 (fun _ ↦ z₁) (fun _ ↦ 1) = !₂[1, 0] := by
    ext l
    rw [baselineWitnessEst_def, xHatE_apply, Fin.sum_univ_two]
    change targetPostWeight (1 / 2) baselineWitnessW lik 0 * baselineWitnessX 0 l +
        targetPostWeight (1 / 2) baselineWitnessW lik 1 * baselineWitnessX 1 l =
      (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) l
    rw [hw0, hw1]
    fin_cases l <;> norm_num [baselineWitnessX]
  have hd0 : dist (baselineWitnessX 0) (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ^ 2 = 1 := by
    rw [EuclideanSpace.dist_sq_eq]
    simp only [Fin.sum_univ_two, baselineWitnessX_zero, Real.dist_eq, sq_abs]
    norm_num
  have hd1 : dist (baselineWitnessX 1) (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ^ 2 = 1 := by
    rw [EuclideanSpace.dist_sq_eq]
    simp only [Fin.sum_univ_two, baselineWitnessX_one, Real.dist_eq, sq_abs]
    norm_num
  rw [baselineWitnessPostCond_def, hest]
  change targetCondSqErr
      (Measure.sum fun i : Fin 2 ↦
        ENNReal.ofReal (targetPostWeight (1 / 2) baselineWitnessW lik i) •
          Measure.dirac (baselineWitnessX i))
      !₂[1, 0] = 1
  rw [targetCondSqErr_sum_dirac
      (fun i ↦ by fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] <;>
        linarith [hw0, hw1])
      baselineWitnessX !₂[1, 0], Fin.sum_univ_two, hw0, hw1, hd0, hd1]
  norm_num

private lemma witness_mms_a0_inl
    (mS : MeasurableSpace (Finset (EuclideanSpace ℝ (Fin 2))))
    (hms : @MeasurableSingletonClass (Finset (EuclideanSpace ℝ (Fin 2))) mS) :
    @mmsGospa (EuclideanSpace ℝ (Fin 2)) _ mS 10
      (baselineWitnessPost mS 0 (fun _ ↦ Sum.inl ()) (fun _ ↦ 0)) = 50 / 3 := by
  classical
  let lik : Fin 1 → Option (Fin 2) → ℝ := fun _ ↦ baselineWitnessLik 0 (Sum.inl ())
  have hγ : gammaNorm (1 / 2) baselineWitnessW lik = 3 / 4 := by
    rw [gammaNorm_def, Fintype.sum_option, Fin.sum_univ_two]
    simp [lik, baselineWitnessLik, unnormPost_def, baselineWitnessW, witness_pt_ne_inl_zero.symm]
    norm_num
  have hp_none : postProb (1 / 2) baselineWitnessW lik none = 2 / 3 := by
    rw [postProb_def, hγ, unnormPost_def]
    simp [lik, baselineWitnessLik]
    norm_num
  have hp_0 : postProb (1 / 2) baselineWitnessW lik (some 0) = 0 := by
    rw [postProb_def, hγ, unnormPost_def]
    simp [lik, baselineWitnessLik, witness_pt_ne_inl_zero.symm]
  have hp_1 : postProb (1 / 2) baselineWitnessW lik (some 1) = 1 / 3 := by
    rw [postProb_def, hγ, unnormPost_def]
    simp [lik, baselineWitnessLik, baselineWitnessW]
    norm_num
  have hp := witness_isProbDist_postProb 0 (Sum.inl ()) (by linarith)
  rw [baselineWitnessPost_def]
  change @mmsGospa (EuclideanSpace ℝ (Fin 2)) _ mS 10
      (@hypMeasure (EuclideanSpace ℝ (Fin 2)) (Fin 2) mS
        (postProb (1 / 2) baselineWitnessW lik) baselineWitnessX) = 50 / 3
  rw [@mmsGospa_eq_min_empty_singleton (EuclideanSpace ℝ (Fin 2)) _ mS 10 (by norm_num)
    (@hypMeasure (EuclideanSpace ℝ (Fin 2)) (Fin 2) mS
      (postProb (1 / 2) baselineWitnessW lik) baselineWitnessX)
    (@ae_card_le_one_hypMeasure (EuclideanSpace ℝ (Fin 2)) (Fin 2) mS hms _ _ _)
    (fun Xhat ↦ @integrable_hypMeasure (EuclideanSpace ℝ (Fin 2)) (Fin 2) mS hms _ _ _ _)]
  have hempty : @msGospa (EuclideanSpace ℝ (Fin 2)) _ mS 10
      (@hypMeasure (EuclideanSpace ℝ (Fin 2)) (Fin 2) mS
        (postProb (1 / 2) baselineWitnessW lik) baselineWitnessX) ∅ = 50 / 3 := by
    rw [@msGospa_hypMeasure_empty (EuclideanSpace ℝ (Fin 2)) (Fin 2) _ mS hms _ 10
      (by norm_num) _ hp baselineWitnessX, hp_none]
    norm_num
  have hsing : (50 / 3 : ℝ) ≤ ⨅ y : EuclideanSpace ℝ (Fin 2),
      @msGospa (EuclideanSpace ℝ (Fin 2)) _ mS 10
        (@hypMeasure (EuclideanSpace ℝ (Fin 2)) (Fin 2) mS
          (postProb (1 / 2) baselineWitnessW lik) baselineWitnessX) {y} := by
    refine le_ciInf fun y ↦ ?_
    rw [@msGospa_hypMeasure_singleton (Fin 2) _ (EuclideanSpace ℝ (Fin 2)) _ mS hms 10
      (by norm_num) _ hp baselineWitnessX y, Fin.sum_univ_two, hp_none, hp_0, hp_1]
    have hnonneg1 : 0 ≤ inCutoff 10 (baselineWitnessX 1) y *
          dist (baselineWitnessX 1) y ^ 2 +
        (1 - inCutoff 10 (baselineWitnessX 1) y) * 10 ^ 2 := by
      rw [inCutoff_def]; split_ifs <;> positivity
    linarith
  rw [hempty, min_eq_left hsing]

private lemma witness_mms_a0_inr0
    (mS : MeasurableSpace (Finset (EuclideanSpace ℝ (Fin 2))))
    (hms : @MeasurableSingletonClass (Finset (EuclideanSpace ℝ (Fin 2))) mS) :
    @mmsGospa (EuclideanSpace ℝ (Fin 2)) _ mS 10
      (baselineWitnessPost mS 0 (fun _ ↦ Sum.inr !₂[0, 0]) (fun _ ↦ 0)) = 0 := by
  classical
  let lik : Fin 1 → Option (Fin 2) → ℝ := fun _ ↦ baselineWitnessLik 0 (Sum.inr !₂[0, 0])
  have hγ : gammaNorm (1 / 2) baselineWitnessW lik = 1 / 4 := by
    rw [gammaNorm_def, Fintype.sum_option, Fin.sum_univ_two]
    simp [lik, baselineWitnessLik, unnormPost_def, baselineWitnessW, witness_pt_ne_inl_zero]
    norm_num
  have hp_none : postProb (1 / 2) baselineWitnessW lik none = 0 := by
    rw [postProb_def, hγ, unnormPost_def]
    simp [lik, baselineWitnessLik, witness_pt_ne_inl_zero]
  have hp_0 : postProb (1 / 2) baselineWitnessW lik (some 0) = 1 := by
    rw [postProb_def, hγ, unnormPost_def]
    simp [lik, baselineWitnessLik, baselineWitnessW]
    norm_num
  have hp_1 : postProb (1 / 2) baselineWitnessW lik (some 1) = 0 := by
    rw [postProb_def, hγ, unnormPost_def]
    simp [lik, baselineWitnessLik, witness_pt_ne_inl_zero]
  have hp := witness_isProbDist_postProb 0 (Sum.inr !₂[0, 0]) (by linarith)
  rw [baselineWitnessPost_def]
  change @mmsGospa (EuclideanSpace ℝ (Fin 2)) _ mS 10
      (@hypMeasure (EuclideanSpace ℝ (Fin 2)) (Fin 2) mS
        (postProb (1 / 2) baselineWitnessW lik) baselineWitnessX) = 0
  refine le_antisymm ?_ (@mmsGospa_nonneg (EuclideanSpace ℝ (Fin 2)) _ mS 10 _)
  refine (@mmsGospa_le_msGospa (EuclideanSpace ℝ (Fin 2)) _ mS 10 _ {baselineWitnessX 0}).trans_eq
    ?_
  rw [@msGospa_hypMeasure_singleton (Fin 2) _ (EuclideanSpace ℝ (Fin 2)) _ mS hms 10
    (by norm_num) _ hp baselineWitnessX (baselineWitnessX 0), Fin.sum_univ_two, hp_none, hp_0,
    hp_1]
  simp

private lemma witness_mms_a1_inl
    (mS : MeasurableSpace (Finset (EuclideanSpace ℝ (Fin 2))))
    (hms : @MeasurableSingletonClass (Finset (EuclideanSpace ℝ (Fin 2))) mS) :
    @mmsGospa (EuclideanSpace ℝ (Fin 2)) _ mS 10
      (baselineWitnessPost mS 0 (fun _ ↦ Sum.inl ()) (fun _ ↦ 1)) = 0 := by
  classical
  let lik : Fin 1 → Option (Fin 2) → ℝ := fun _ ↦ baselineWitnessLik 1 (Sum.inl ())
  have hγ : gammaNorm (1 / 2) baselineWitnessW lik = 1 / 2 := by
    rw [gammaNorm_def, Fintype.sum_option, Fin.sum_univ_two]
    simp [lik, baselineWitnessLik, unnormPost_def, witness_pt_ne_inl_zero.symm,
      witness_pt_ne_inl_two.symm]
    norm_num
  have hp_none : postProb (1 / 2) baselineWitnessW lik none = 1 := by
    rw [postProb_def, hγ, unnormPost_def]
    simp [lik, baselineWitnessLik]
    norm_num
  have hp := witness_isProbDist_postProb 1 (Sum.inl ()) (by linarith)
  rw [baselineWitnessPost_def]
  change @mmsGospa (EuclideanSpace ℝ (Fin 2)) _ mS 10
      (@hypMeasure (EuclideanSpace ℝ (Fin 2)) (Fin 2) mS
        (postProb (1 / 2) baselineWitnessW lik) baselineWitnessX) = 0
  refine le_antisymm ?_ (@mmsGospa_nonneg (EuclideanSpace ℝ (Fin 2)) _ mS 10 _)
  refine (@mmsGospa_le_msGospa (EuclideanSpace ℝ (Fin 2)) _ mS 10 _ ∅).trans_eq ?_
  rw [@msGospa_hypMeasure_empty (EuclideanSpace ℝ (Fin 2)) (Fin 2) _ mS hms _ 10
    (by norm_num) _ hp baselineWitnessX, hp_none]
  norm_num

private lemma witness_mms_a1_hit
    (mS : MeasurableSpace (Finset (EuclideanSpace ℝ (Fin 2))))
    (hms : @MeasurableSingletonClass (Finset (EuclideanSpace ℝ (Fin 2))) mS)
    {z₁ : Unit ⊕ EuclideanSpace ℝ (Fin 2)}
    (hz : z₁ = Sum.inr !₂[0, 0] ∨ z₁ = Sum.inr !₂[2, 0]) :
    @mmsGospa (EuclideanSpace ℝ (Fin 2)) _ mS 10
      (baselineWitnessPost mS 0 (fun _ ↦ z₁) (fun _ ↦ 1)) = 1 := by
  classical
  let lik : Fin 1 → Option (Fin 2) → ℝ := fun _ ↦ baselineWitnessLik 1 z₁
  have hlik_none : lik 0 none = 0 := by
    rcases hz with rfl | rfl <;>
      simp [lik, baselineWitnessLik, witness_pt_ne_inl_zero, witness_pt_ne_inl_two]
  have hγ : gammaNorm (1 / 2) baselineWitnessW lik = 1 / 4 := by
    rw [gammaNorm_def, Fintype.sum_option, Fin.sum_univ_two, unnormPost_def,
      Fin.prod_univ_one, hlik_none, unnormPost_def, unnormPost_def]
    simp [lik, baselineWitnessLik, hz, baselineWitnessW]
    norm_num
  have hp_none : postProb (1 / 2) baselineWitnessW lik none = 0 := by
    rw [postProb_def, hγ, unnormPost_def, Fin.prod_univ_one, hlik_none]
    norm_num
  have hp_0 : postProb (1 / 2) baselineWitnessW lik (some 0) = 1 / 2 := by
    rw [postProb_def, hγ, unnormPost_def]
    simp [lik, baselineWitnessLik, hz, baselineWitnessW]
    norm_num
  have hp_1 : postProb (1 / 2) baselineWitnessW lik (some 1) = 1 / 2 := by
    rw [postProb_def, hγ, unnormPost_def]
    simp [lik, baselineWitnessLik, hz, baselineWitnessW]
    norm_num
  have hp := witness_isProbDist_postProb 1 z₁ (by linarith)
  rw [baselineWitnessPost_def]
  change @mmsGospa (EuclideanSpace ℝ (Fin 2)) _ mS 10
      (@hypMeasure (EuclideanSpace ℝ (Fin 2)) (Fin 2) mS
        (postProb (1 / 2) baselineWitnessW lik) baselineWitnessX) = 1
  rw [@mmsGospa_eq_min_empty_singleton (EuclideanSpace ℝ (Fin 2)) _ mS 10 (by norm_num)
    (@hypMeasure (EuclideanSpace ℝ (Fin 2)) (Fin 2) mS
      (postProb (1 / 2) baselineWitnessW lik) baselineWitnessX)
    (@ae_card_le_one_hypMeasure (EuclideanSpace ℝ (Fin 2)) (Fin 2) mS hms _ _ _)
    (fun Xhat ↦ @integrable_hypMeasure (EuclideanSpace ℝ (Fin 2)) (Fin 2) mS hms _ _ _ _)]
  have hempty : @msGospa (EuclideanSpace ℝ (Fin 2)) _ mS 10
      (@hypMeasure (EuclideanSpace ℝ (Fin 2)) (Fin 2) mS
        (postProb (1 / 2) baselineWitnessW lik) baselineWitnessX) ∅ = 50 := by
    rw [@msGospa_hypMeasure_empty (EuclideanSpace ℝ (Fin 2)) (Fin 2) _ mS hms _ 10
      (by norm_num) _ hp baselineWitnessX, hp_none]
    norm_num
  have hmid : @msGospa (EuclideanSpace ℝ (Fin 2)) _ mS 10
      (@hypMeasure (EuclideanSpace ℝ (Fin 2)) (Fin 2) mS
        (postProb (1 / 2) baselineWitnessW lik) baselineWitnessX) {!₂[1, 0]} = 1 := by
    rw [@msGospa_hypMeasure_singleton (Fin 2) _ (EuclideanSpace ℝ (Fin 2)) _ mS hms 10
      (by norm_num) _ hp baselineWitnessX !₂[1, 0], Fin.sum_univ_two, hp_none, hp_0, hp_1]
    have hd0 : dist (baselineWitnessX 0) (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) = 1 := by
      rw [← sq_eq_sq₀ dist_nonneg (by norm_num), EuclideanSpace.dist_sq_eq]
      simp only [Fin.sum_univ_two, baselineWitnessX_zero, Real.dist_eq, sq_abs]
      norm_num
    have hd1 : dist (baselineWitnessX 1) (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) = 1 := by
      rw [← sq_eq_sq₀ dist_nonneg (by norm_num), EuclideanSpace.dist_sq_eq]
      simp only [Fin.sum_univ_two, baselineWitnessX_one, Real.dist_eq, sq_abs]
      norm_num
    rw [inCutoff_of_le (hd0.le.trans (by norm_num)),
      inCutoff_of_le (hd1.le.trans (by norm_num)), hd0, hd1]
    norm_num
  have hsing_le : (⨅ y : EuclideanSpace ℝ (Fin 2),
      @msGospa (EuclideanSpace ℝ (Fin 2)) _ mS 10
        (@hypMeasure (EuclideanSpace ℝ (Fin 2)) (Fin 2) mS
          (postProb (1 / 2) baselineWitnessW lik) baselineWitnessX) {y}) ≤ 1 :=
    (ciInf_le ⟨0, by rintro _ ⟨y, rfl⟩; exact @msGospa_nonneg _ _ mS 10 _ _⟩ !₂[1, 0]).trans_eq
      hmid
  have hsing_ge : (1 : ℝ) ≤ ⨅ y : EuclideanSpace ℝ (Fin 2),
      @msGospa (EuclideanSpace ℝ (Fin 2)) _ mS 10
        (@hypMeasure (EuclideanSpace ℝ (Fin 2)) (Fin 2) mS
          (postProb (1 / 2) baselineWitnessW lik) baselineWitnessX) {y} := by
    refine le_ciInf fun y ↦ ?_
    rw [@msGospa_hypMeasure_singleton (Fin 2) _ (EuclideanSpace ℝ (Fin 2)) _ mS hms 10
      (by norm_num) _ hp baselineWitnessX y, Fin.sum_univ_two, hp_none, hp_0, hp_1,
      inCutoff_def, inCutoff_def]
    have htri : 2 ≤ dist (baselineWitnessX 0) y + dist (baselineWitnessX 1) y := by
      calc
        (2 : ℝ) = dist (baselineWitnessX 0) (baselineWitnessX 1) := dist_witnessX_eq_two.symm
        _ ≤ dist (baselineWitnessX 0) y + dist y (baselineWitnessX 1) := dist_triangle _ _ _
        _ = dist (baselineWitnessX 0) y + dist (baselineWitnessX 1) y := by rw [dist_comm y]
    split_ifs with h0 h1
    · nlinarith [sq_nonneg (dist (baselineWitnessX 0) y - dist (baselineWitnessX 1) y)]
    · have : 0 ≤ dist (baselineWitnessX 0) y ^ 2 := sq_nonneg _
      nlinarith
    · have : 0 ≤ dist (baselineWitnessX 1) y ^ 2 := sq_nonneg _
      nlinarith
    · norm_num
  rw [hempty, le_antisymm hsing_le hsing_ge]
  norm_num

private lemma ammsGospaMulti_one_eq
    (mS : MeasurableSpace (Finset (EuclideanSpace ℝ (Fin 2)))) (a : Fin 2) :
    @ammsGospaMulti (EuclideanSpace ℝ (Fin 2)) (Unit ⊕ EuclideanSpace ℝ (Fin 2)) (Fin 2) _ mS _
        10 1 1 baselineWitnessStep (baselineWitnessPost mS) (fun _ ↦ a) =
      ∫ z₁ : Unit ⊕ EuclideanSpace ℝ (Fin 2),
        @mmsGospa (EuclideanSpace ℝ (Fin 2)) _ mS 10
          (baselineWitnessPost mS 0 (fun _ ↦ z₁) (fun _ ↦ a))
        ∂(baselineWitnessStep 0 (fun _ ↦ a) (fun i ↦ Fin.elim0 i)) := by
  rw [ammsGospaMulti_def]
  have hfn : (fun z : Fin 1 → Unit ⊕ EuclideanSpace ℝ (Fin 2) ↦
      @mmsGospaMulti (EuclideanSpace ℝ (Fin 2)) (Unit ⊕ EuclideanSpace ℝ (Fin 2)) (Fin 2) _ mS
        10 1 1 (baselineWitnessPost mS) z (fun _ ↦ a)) =
      fun z ↦ @mmsGospa (EuclideanSpace ℝ (Fin 2)) _ mS 10
        (baselineWitnessPost mS 0 z (fun _ ↦ a)) := by
    ext z
    rw [mmsGospaMulti_eq_sum zero_le_one]
    simp
  rw [hfn]
  have hint : Integrable (fun z : Fin 1 → Unit ⊕ EuclideanSpace ℝ (Fin 2) ↦
      @mmsGospa (EuclideanSpace ℝ (Fin 2)) _ mS 10
        (baselineWitnessPost mS 0 z (fun _ ↦ a)))
      (trajMeasure baselineWitnessStep 1 (fun _ ↦ a)) :=
    (integrable_trajMeasure_one_iff baselineWitnessStep (fun _ ↦ a)).mpr
      (integrable_witnessStep_zero a _)
  exact integral_trajMeasure_one baselineWitnessStep (fun _ ↦ a) hint

/-- Exact numerical values of `baselineMse` and `ammsGospaMulti` on the planar Bayesian witness
for actions `0` and `1`: `baseline(0) = 0`, `baseline(1) = 1`, `amms(0) = 25/2`, and
`amms(1) = 1/2`. -/
theorem baselineWitness_values
    (mS : MeasurableSpace (Finset (EuclideanSpace ℝ (Fin 2))))
    (hms : @MeasurableSingletonClass (Finset (EuclideanSpace ℝ (Fin 2))) mS) :
    baselineMse 1 1 baselineWitnessStepCond baselineWitnessPostCond baselineWitnessEst
        (fun _ ↦ (0 : Fin 2)) = 0 ∧
      baselineMse 1 1 baselineWitnessStepCond baselineWitnessPostCond baselineWitnessEst
        (fun _ ↦ (1 : Fin 2)) = 1 ∧
      @ammsGospaMulti (EuclideanSpace ℝ (Fin 2)) (Unit ⊕ EuclideanSpace ℝ (Fin 2)) (Fin 2) _ mS _
        10 1 1 baselineWitnessStep (baselineWitnessPost mS) (fun _ ↦ (0 : Fin 2)) = 25 / 2 ∧
      @ammsGospaMulti (EuclideanSpace ℝ (Fin 2)) (Unit ⊕ EuclideanSpace ℝ (Fin 2)) (Fin 2) _ mS _
        10 1 1 baselineWitnessStep (baselineWitnessPost mS) (fun _ ↦ (1 : Fin 2)) = 1 / 2 := by
  have hb0 : baselineMse 1 1 baselineWitnessStepCond baselineWitnessPostCond baselineWitnessEst
      (fun _ ↦ (0 : Fin 2)) = 0 := by
    rw [baselineMse_one_eq 1 baselineWitnessStepCond baselineWitnessPostCond baselineWitnessEst
      (fun _ ↦ 0) (integrable_witnessStepCond_zero 0 _), integral_witnessStepCond_zero,
      Fin.sum_univ_two, integral_singleObs, integral_singleObs]
    dsimp only
    erw [witness_targetErr_a0 _ (Or.inr rfl), witness_targetErr_a0 _ (Or.inl rfl)]
    norm_num [baselineWitnessW]
  have hb1 : baselineMse 1 1 baselineWitnessStepCond baselineWitnessPostCond baselineWitnessEst
      (fun _ ↦ (1 : Fin 2)) = 1 := by
    rw [baselineMse_one_eq 1 baselineWitnessStepCond baselineWitnessPostCond baselineWitnessEst
      (fun _ ↦ 1) (integrable_witnessStepCond_zero 1 _), integral_witnessStepCond_zero,
      Fin.sum_univ_two, integral_singleObs, integral_singleObs]
    dsimp only
    erw [witness_targetErr_a1_hit (Or.inl rfl), witness_targetErr_a1_hit (Or.inr rfl)]
    norm_num [baselineWitnessW]
  have ha0 : @ammsGospaMulti (EuclideanSpace ℝ (Fin 2)) (Unit ⊕ EuclideanSpace ℝ (Fin 2))
      (Fin 2) _ mS _ 10 1 1 baselineWitnessStep (baselineWitnessPost mS)
      (fun _ ↦ (0 : Fin 2)) = 25 / 2 := by
    rw [ammsGospaMulti_one_eq mS 0, integral_witnessStep_zero, Fintype.sum_option,
      Fin.sum_univ_two, integral_singleObs, integral_singleObs, integral_singleObs]
    dsimp only
    rw [witness_mms_a0_inl mS hms, witness_mms_a0_inr0 mS hms]
    norm_num [bernoulliPrior_none, bernoulliPrior_some, baselineWitnessW]
  have ha1 : @ammsGospaMulti (EuclideanSpace ℝ (Fin 2)) (Unit ⊕ EuclideanSpace ℝ (Fin 2))
      (Fin 2) _ mS _ 10 1 1 baselineWitnessStep (baselineWitnessPost mS)
      (fun _ ↦ (1 : Fin 2)) = 1 / 2 := by
    rw [ammsGospaMulti_one_eq mS 1, integral_witnessStep_zero, Fintype.sum_option,
      Fin.sum_univ_two, integral_singleObs, integral_singleObs, integral_singleObs]
    dsimp only
    rw [witness_mms_a1_inl mS hms, witness_mms_a1_hit mS hms (Or.inl rfl),
      witness_mms_a1_hit mS hms (Or.inr rfl)]
    norm_num [bernoulliPrior_none, bernoulliPrior_some, baselineWitnessW]
  exact ⟨hb0, hb1, ha0, ha1⟩

/-- Strict underestimation witness: under action `0`, `baselineMse = 0` while
`0 < ammsGospaMulti`, because ignoring target-existence uncertainty fails to account for the
cardinality penalty on non-detection. -/
theorem baselineWitness_strict_underestimation
    (mS : MeasurableSpace (Finset (EuclideanSpace ℝ (Fin 2))))
    (hms : @MeasurableSingletonClass (Finset (EuclideanSpace ℝ (Fin 2))) mS) :
    baselineMse 1 1 baselineWitnessStepCond baselineWitnessPostCond baselineWitnessEst
        (fun _ ↦ (0 : Fin 2)) = 0 ∧
      0 < @ammsGospaMulti (EuclideanSpace ℝ (Fin 2)) (Unit ⊕ EuclideanSpace ℝ (Fin 2))
        (Fin 2) _ mS _ 10 1 1 baselineWitnessStep
        (baselineWitnessPost mS) (fun _ ↦ (0 : Fin 2)) ∧
      baselineMse 1 1 baselineWitnessStepCond baselineWitnessPostCond baselineWitnessEst
        (fun _ ↦ (0 : Fin 2)) <
        @ammsGospaMulti (EuclideanSpace ℝ (Fin 2)) (Unit ⊕ EuclideanSpace ℝ (Fin 2))
          (Fin 2) _ mS _ 10 1 1 baselineWitnessStep
          (baselineWitnessPost mS) (fun _ ↦ (0 : Fin 2)) := by
  obtain ⟨hb0, _, ha0, _⟩ := baselineWitness_values mS hms
  refine ⟨hb0, ?_, ?_⟩ <;> linarith

/-- Action-discrepancy witness: the baseline MSE strictly prefers action `0` over action `1`,
whereas AMMS-GOSPA strictly prefers action `1` over action `0`. -/
theorem baselineWitness_action_discrepancy
    (mS : MeasurableSpace (Finset (EuclideanSpace ℝ (Fin 2))))
    (hms : @MeasurableSingletonClass (Finset (EuclideanSpace ℝ (Fin 2))) mS) :
    baselineMse 1 1 baselineWitnessStepCond baselineWitnessPostCond baselineWitnessEst
        (fun _ ↦ (0 : Fin 2)) <
      baselineMse 1 1 baselineWitnessStepCond baselineWitnessPostCond baselineWitnessEst
        (fun _ ↦ (1 : Fin 2)) ∧
      @ammsGospaMulti (EuclideanSpace ℝ (Fin 2)) (Unit ⊕ EuclideanSpace ℝ (Fin 2))
        (Fin 2) _ mS _ 10 1 1 baselineWitnessStep
        (baselineWitnessPost mS) (fun _ ↦ (1 : Fin 2)) <
      @ammsGospaMulti (EuclideanSpace ℝ (Fin 2)) (Unit ⊕ EuclideanSpace ℝ (Fin 2))
        (Fin 2) _ mS _ 10 1 1 baselineWitnessStep
        (baselineWitnessPost mS) (fun _ ↦ (0 : Fin 2)) := by
  obtain ⟨hb0, hb1, ha0, ha1⟩ := baselineWitness_values mS hms
  exact ⟨by linarith, by linarith⟩

/-- First-step action optimality discrepancy: action `0` is the unique global minimizer of
`baselineFirstObj`, whereas action `1` is the unique global minimizer of both `openLoopFirstObj`
and `bellmanFirstObj`. -/
theorem baselineWitness_optFirstAction_discrepancy
    (mS : MeasurableSpace (Finset (EuclideanSpace ℝ (Fin 2))))
    (hms : @MeasurableSingletonClass (Finset (EuclideanSpace ℝ (Fin 2))) mS) :
    IsMinOnUniv
        (baselineFirstObj 1 1 (by omega) baselineWitnessStepCond baselineWitnessPostCond
          baselineWitnessEst) (0 : Fin 2) ∧
      ¬ IsMinOnUniv
        (baselineFirstObj 1 1 (by omega) baselineWitnessStepCond baselineWitnessPostCond
          baselineWitnessEst) (1 : Fin 2) ∧
      IsMinOnUniv
        (@openLoopFirstObj (EuclideanSpace ℝ (Fin 2)) (Unit ⊕ EuclideanSpace ℝ (Fin 2))
          (Fin 2) _ mS _ baselineWitnessStep 1 (by omega) (baselineWitnessPost mS) 10 1)
        (1 : Fin 2) ∧
      ¬ IsMinOnUniv
        (@openLoopFirstObj (EuclideanSpace ℝ (Fin 2)) (Unit ⊕ EuclideanSpace ℝ (Fin 2))
          (Fin 2) _ mS _ baselineWitnessStep 1 (by omega) (baselineWitnessPost mS) 10 1)
        (0 : Fin 2) ∧
      IsMinOnUniv
        (@bellmanFirstObj (EuclideanSpace ℝ (Fin 2)) (Unit ⊕ EuclideanSpace ℝ (Fin 2))
          (Fin 2) _ mS _ baselineWitnessStep 1 (by omega) (baselineWitnessPost mS) 10 1)
        (1 : Fin 2) := by
  obtain ⟨hb0, hb1, ha0, ha1⟩ := baselineWitness_values mS hms
  have hbase_eval : ∀ a₁ : Fin 2,
      baselineFirstObj 1 1 (by omega) baselineWitnessStepCond baselineWitnessPostCond
        baselineWitnessEst a₁ =
      baselineMse 1 1 baselineWitnessStepCond baselineWitnessPostCond baselineWitnessEst
        (fun _ ↦ a₁) := by
    intro a₁
    rw [baselineFirstObj_def]
    have hconst : ∀ b : Fin (1 - 1) → Fin 2,
        appendVec (by omega : 1 ≤ 1) (fun _ : Fin 1 ↦ a₁) b = fun _ : Fin 1 ↦ a₁ := by
      intro b; rw [appendVec_self]
    simp_rw [hconst, ciInf_const]
  have hol_eval : ∀ a₁ : Fin 2,
      @openLoopFirstObj (EuclideanSpace ℝ (Fin 2)) (Unit ⊕ EuclideanSpace ℝ (Fin 2))
        (Fin 2) _ mS _ baselineWitnessStep 1 (by omega) (baselineWitnessPost mS) 10 1 a₁ =
      @ammsGospaMulti (EuclideanSpace ℝ (Fin 2)) (Unit ⊕ EuclideanSpace ℝ (Fin 2)) (Fin 2) _ mS _
        10 1 1 baselineWitnessStep (baselineWitnessPost mS) (fun _ ↦ a₁) := by
    intro a₁
    rw [@openLoopFirstObj_def]
    have hconst : ∀ b : Fin (1 - 1) → Fin 2,
        appendVec (by omega : 1 ≤ 1) (fun _ : Fin 1 ↦ a₁) b = fun _ : Fin 1 ↦ a₁ := by
      intro b; rw [appendVec_self]
    simp_rw [hconst, ciInf_const]
  have hbell_eval : ∀ a₁ : Fin 2,
      @bellmanFirstObj (EuclideanSpace ℝ (Fin 2)) (Unit ⊕ EuclideanSpace ℝ (Fin 2))
        (Fin 2) _ mS _ baselineWitnessStep 1 (by omega) (baselineWitnessPost mS) 10 1 a₁ =
      @ammsGospaMulti (EuclideanSpace ℝ (Fin 2)) (Unit ⊕ EuclideanSpace ℝ (Fin 2)) (Fin 2) _ mS _
        10 1 1 baselineWitnessStep (baselineWitnessPost mS) (fun _ ↦ a₁) := by
    intro a₁
    rw [@bellmanFirstObj_def]
    simp_rw [@bellmanOptValue_self, add_zero]
    exact (@ammsGospaMulti_one_eq mS a₁).symm
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine (isMinOnUniv_iff _ _).mpr fun y ↦ ?_
    rw [hbase_eval 0, hbase_eval y]
    fin_cases y <;> simp only [Fin.zero_eta, Fin.mk_one] <;> linarith
  · intro h
    have h0 := (isMinOnUniv_iff _ _).mp h 0
    rw [hbase_eval 1, hbase_eval 0] at h0
    linarith
  · refine (isMinOnUniv_iff _ _).mpr fun y ↦ ?_
    rw [hol_eval 1, hol_eval y]
    fin_cases y <;> simp only [Fin.zero_eta, Fin.mk_one] <;> linarith
  · intro h
    have h1 := (isMinOnUniv_iff _ _).mp h 1
    rw [hol_eval 0, hol_eval 1] at h1
    linarith
  · refine (isMinOnUniv_iff _ _).mpr fun y ↦ ?_
    rw [hbell_eval 1, hbell_eval y]
    fin_cases y <;> simp only [Fin.zero_eta, Fin.mk_one] <;> linarith

end BaselineWitness

end Papers.arxiv_2308_07088
