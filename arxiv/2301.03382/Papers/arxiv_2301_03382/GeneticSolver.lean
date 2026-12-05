module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mansoor Davoodi, Ana Batista,
   Abhishek Senapati, and Justin M. Calabrese, "Personnel Scheduling and Testing Strategy
   during Pandemics: The case of COVID-19", arXiv:2301.03382 (v1),
   https://arxiv.org/abs/2301.03382v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Sec. 5).
   Modifications: mathematical models, statements, and proofs formalized in Lean 4
   (licensed under Apache-2.0); no endorsement by the original authors is implied.
   See README.md.
-/

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Order.Filter.Extr
public import Papers.arxiv_2301_03382.SchedulingModels

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Canonical Genetic Algorithm Solver and Penalized Fitness Theory

This module formalizes the binary chromosome encodings, genetic variation conservation laws,
constraint-violation count penalization, feasibility-first separation, global constrained-minimizer
equivalence, elitist generational guarantees, unit-boundary sharpness, multilinear time-complexity
accounting, and population/generation/mutation hyperparameter schedules of the Genetic Algorithm
(GA) solver for Model 1 and Model 2 in Mansoor Davoodi, Ana Batista, Abhishek Senapati, and
Justin M. Calabrese, *Personnel Scheduling and Testing Strategy during Pandemics: The case of
COVID-19* (`arXiv:2301.03382v1`, Section 4 and Subsection 5.4).

## Main declarations

- **Encodings and conservation**: `Papers.arxiv_2301_03382.model2BoolEquiv`,
  `Papers.arxiv_2301_03382.model1BoolEquiv`, `Papers.arxiv_2301_03382.decodeModel2`,
  `Papers.arxiv_2301_03382.decodeModel1`,
  `Papers.arxiv_2301_03382.isBinarySchedule_decodeModel2`,
  `Papers.arxiv_2301_03382.isBinarySchedule_decodeModel1_fst`,
  `Papers.arxiv_2301_03382.isBinarySchedule_decodeModel1_snd`,
  `Papers.arxiv_2301_03382.exists_decodeModel2_of_isBinarySchedule`,
  `Papers.arxiv_2301_03382.exists_decodeModel1_of_isBinarySchedule`,
  `Papers.arxiv_2301_03382.decodeModel1_crossoverLeft_mid`,
  `Papers.arxiv_2301_03382.sum_decodeModel2_crossoverLeft_add_crossoverRight`,
  `Papers.arxiv_2301_03382.sum_decodeModel1_crossoverLeft_add_crossoverRight`,
  `Papers.arxiv_2301_03382.sum_decodeModel2_swapMutate`,
  `Papers.arxiv_2301_03382.sum_decodeModel1_swapMutate`.
- **Constraint-violation penalization**: `Papers.arxiv_2301_03382.Model2ConstraintIdx`,
  `Papers.arxiv_2301_03382.Model1ConstraintIdx`,
  `Papers.arxiv_2301_03382.card_model2ConstraintIdx`,
  `Papers.arxiv_2301_03382.card_model1ConstraintIdx`,
  `Papers.arxiv_2301_03382.model2Constraint`, `Papers.arxiv_2301_03382.model1Constraint`,
  `Papers.arxiv_2301_03382.isConstraintFeasible_model2Constraint_iff`,
  `Papers.arxiv_2301_03382.isConstraintFeasible_model1Constraint_iff`,
  `Papers.arxiv_2301_03382.model2ViolationCount`,
  `Papers.arxiv_2301_03382.model1ViolationCount`,
  `Papers.arxiv_2301_03382.model2ViolationCount_eq_zero_iff`,
  `Papers.arxiv_2301_03382.model1ViolationCount_eq_zero_iff`,
  `Papers.arxiv_2301_03382.model2PenalizedFitness`,
  `Papers.arxiv_2301_03382.model1PenalizedFitness`.
- **Separation, minimizers, elitist GA dynamics, and sharpness**:
  `Papers.arxiv_2301_03382.model1Objective_decodeModel1_bounds`,
  `Papers.arxiv_2301_03382.model2Objective_decodeModel2_bounds`,
  `Papers.arxiv_2301_03382.model1PenalizedFitness_lt_of_feasible_of_infeasible`,
  `Papers.arxiv_2301_03382.model2PenalizedFitness_lt_of_feasible_of_infeasible`,
  `Papers.arxiv_2301_03382.model1PenalizedFitness_lt_one_iff`,
  `Papers.arxiv_2301_03382.model2PenalizedFitness_lt_one_iff`,
  `Papers.arxiv_2301_03382.isMinOn_univ_model1PenalizedFitness_iff`,
  `Papers.arxiv_2301_03382.isMinOn_univ_model2PenalizedFitness_iff`,
  `Papers.arxiv_2301_03382.canonicalOffspringOp`,
  `Papers.arxiv_2301_03382.model1GaTrajectory`,
  `Papers.arxiv_2301_03382.model2GaTrajectory`,
  `Papers.arxiv_2301_03382.unitBoundaryProblem`,
  `Papers.arxiv_2301_03382.unitBoundaryInfeasChrom`,
  `Papers.arxiv_2301_03382.isMinOn_univ_unitBoundaryInfeasChrom`,
  `Papers.arxiv_2301_03382.twoDayProblem_ga_separation_witness`.
- **Complexity and GA hyperparameters**: `Papers.arxiv_2301_03382.chromosomeEvalOps`,
  `Papers.arxiv_2301_03382.gaRunEvalOps`, `Papers.arxiv_2301_03382.gaRunEvalOps_multilinear`,
  `Papers.arxiv_2301_03382.gaRunEvalOps_mono`,
  `Papers.arxiv_2301_03382.model2ScheduleEvalTerms`,
  `Papers.arxiv_2301_03382.model1ScheduleEvalTerms`,
  `Papers.arxiv_2301_03382.model1ScheduleEvalTerms_le_chromosomeEvalOps`,
  `Papers.arxiv_2301_03382.paperGaPopSize`, `Papers.arxiv_2301_03382.paperGaMaxGen`,
  `Papers.arxiv_2301_03382.paperGaMutationProb`,
  `Papers.arxiv_2301_03382.strictMono_paperGaPopSize`,
  `Papers.arxiv_2301_03382.strictMono_paperGaMaxGen`,
  `Papers.arxiv_2301_03382.paperGaMutationProb_mem_Ioc`,
  `Papers.arxiv_2301_03382.strictAntiOn_paperGaMutationProb`.

## Source correspondence

- `template.tex`: Section 4 (, lines
  443–455) and Subsection 5.4 (, line 710).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_03382

/-! ### 0. Self-contained Genetic Algorithm primitives (`GeneticAlgorithm`) -/

namespace GeneticAlgorithm

/-- Left single-point crossover taking prefix `< c` from `z₁` and suffix `≥ c` from `z₂`. -/
def crossoverLeft {L : ℕ} {α : Type*} (c : ℕ) (z₁ z₂ : Fin L → α) : Fin L → α :=
  fun k ↦ if k.1 < c then z₁ k else z₂ k

/-- Right single-point crossover taking prefix `< c` from `z₂` and suffix `≥ c` from `z₁`. -/
def crossoverRight {L : ℕ} {α : Type*} (c : ℕ) (z₁ z₂ : Fin L → α) : Fin L → α :=
  fun k ↦ if k.1 < c then z₂ k else z₁ k

/-- Evaluation of `crossoverLeft` strictly before the cut `c`. -/
theorem crossoverLeft_apply_of_lt {L : ℕ} {α : Type*} {c : ℕ} {k : Fin L}
    (z₁ z₂ : Fin L → α) (hk : k.1 < c) : crossoverLeft c z₁ z₂ k = z₁ k := by
  simp [crossoverLeft, hk]

/-- Evaluation of `crossoverLeft` at or after the cut `c`. -/
theorem crossoverLeft_apply_of_le {L : ℕ} {α : Type*} {c : ℕ} {k : Fin L}
    (z₁ z₂ : Fin L → α) (hk : c ≤ k.1) : crossoverLeft c z₁ z₂ k = z₂ k := by
  simp [crossoverLeft, Nat.not_lt.mpr hk]

/-- Single-point crossover of identical parents returns the same chromosome. -/
@[simp] theorem crossoverLeft_self {L : ℕ} {α : Type*} (c : ℕ) (z : Fin L → α) :
    crossoverLeft c z z = z := by
  ext k; simp [crossoverLeft]

/-- Single-point crossover conserves the total number of `true` alleles across both children. -/
theorem card_true_crossoverLeft_add_crossoverRight {L : ℕ} (c : ℕ) (z₁ z₂ : Fin L → Bool) :
    (Finset.univ.filter fun k : Fin L ↦ crossoverLeft c z₁ z₂ k).card +
      (Finset.univ.filter fun k : Fin L ↦ crossoverRight c z₁ z₂ k).card =
      (Finset.univ.filter fun k : Fin L ↦ z₁ k).card +
        (Finset.univ.filter fun k : Fin L ↦ z₂ k).card := by
  simp only [Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [crossoverLeft, crossoverRight]
  split_ifs <;> omega

/-- Two-locus swap mutation exchanging alleles at `k₁` and `k₂`. -/
def swapMutate {L : ℕ} {α : Type*} (k₁ k₂ : Fin L) (z : Fin L → α) : Fin L → α :=
  fun k ↦ z (Equiv.swap k₁ k₂ k)

/-- Swapping a locus with itself leaves the chromosome unchanged. -/
@[simp] theorem swapMutate_self {L : ℕ} {α : Type*} (m : Fin L) (z : Fin L → α) :
    swapMutate m m z = z := by
  ext k; simp [swapMutate]

/-- Swap mutation preserves the number of `true` alleles. -/
theorem card_true_swapMutate {L : ℕ} (k₁ k₂ : Fin L) (z : Fin L → Bool) :
    (Finset.univ.filter fun k : Fin L ↦ swapMutate k₁ k₂ z k).card =
      (Finset.univ.filter fun k : Fin L ↦ z k).card := by
  rw [Finset.card_filter, Finset.card_filter]
  exact Equiv.sum_comp (Equiv.swap k₁ k₂) (fun k ↦ if z k = true then 1 else 0)

/-- Predicate asserting that `z` satisfies every indexed constraint `C c`. -/
def IsConstraintFeasible {ι α : Type*} (C : ι → α → Prop) (z : α) : Prop :=
  ∀ c, C c z

/-- Expansion of `IsConstraintFeasible`. -/
theorem isConstraintFeasible_iff {ι α : Type*} {C : ι → α → Prop} {z : α} :
    IsConstraintFeasible C z ↔ ∀ c, C c z := Iff.rfl

/-- Number of constraints in `C` violated by `z`. -/
noncomputable def violationCount {ι α : Type*} [Fintype ι] (C : ι → α → Prop) (z : α) : ℕ :=
  (@Finset.filter ι (fun c ↦ ¬ C c z) (Classical.decPred _) Finset.univ).card

/-- Definitional formula for `violationCount`. -/
theorem violationCount_def {ι α : Type*} [Fintype ι] (C : ι → α → Prop) (z : α) :
    violationCount C z =
      (@Finset.filter ι (fun c ↦ ¬ C c z) (Classical.decPred _) Finset.univ).card := rfl

/-- Zero constraint violations characterize `IsConstraintFeasible`. -/
theorem violationCount_eq_zero_iff {ι α : Type*} [Fintype ι] {C : ι → α → Prop} {z : α} :
    violationCount C z = 0 ↔ IsConstraintFeasible C z := by
  simp [violationCount, IsConstraintFeasible, Finset.filter_eq_empty_iff]

/-- `violationCount` never exceeds the total number of indexed constraints. -/
theorem violationCount_le_card {ι α : Type*} [Fintype ι] (C : ι → α → Prop) (z : α) :
    violationCount C z ≤ Fintype.card ι :=
  @Finset.card_filter_le ι Finset.univ (fun c ↦ ¬ C c z) (Classical.decPred _)

/-- Additive unit-weight violation-count penalized fitness `f z + violationCount C z`. -/
noncomputable def penalizedFitness {ι α : Type*} [Fintype ι] (f : α → ℝ)
    (C : ι → α → Prop) (z : α) : ℝ :=
  f z + (violationCount C z : ℝ)

/-- On feasible candidates, `penalizedFitness` equals the raw objective `f`. -/
theorem penalizedFitness_of_isConstraintFeasible {ι α : Type*} [Fintype ι] {f : α → ℝ}
    {C : ι → α → Prop} {z : α} (hz : IsConstraintFeasible C z) :
    penalizedFitness f C z = f z := by
  simp [penalizedFitness, violationCount_eq_zero_iff.mpr hz]

/-- Every infeasible candidate incurs a penalty of at least `1`. -/
theorem add_one_le_penalizedFitness_of_not_isConstraintFeasible {ι α : Type*} [Fintype ι]
    {f : α → ℝ} {C : ι → α → Prop} {z : α} (hz : ¬ IsConstraintFeasible C z) :
    f z + 1 ≤ penalizedFitness f C z := by
  have hpos : 1 ≤ violationCount C z :=
    Nat.one_le_iff_ne_zero.mpr (mt violationCount_eq_zero_iff.mp hz)
  have hpos' : (1 : ℝ) ≤ (violationCount C z : ℝ) := by exact_mod_cast hpos
  simp only [penalizedFitness]
  linarith

/-- Strict feasibility-first separation when feasible values are `< 1` and infeasible are `≥ 0`. -/
theorem penalizedFitness_lt_of_feasible_of_infeasible {ι α : Type*} [Fintype ι]
    {f : α → ℝ} {C : ι → α → Prop} {z₁ z₂ : α}
    (hz₁ : IsConstraintFeasible C z₁) (hz₂ : ¬ IsConstraintFeasible C z₂)
    (hf₁ : f z₁ < 1) (hf₂ : 0 ≤ f z₂) :
    penalizedFitness f C z₁ < penalizedFitness f C z₂ := by
  rw [penalizedFitness_of_isConstraintFeasible hz₁]
  linarith [add_one_le_penalizedFitness_of_not_isConstraintFeasible (f := f) hz₂]

/-- Penalized fitness `< 1` implies constraint feasibility whenever `0 ≤ f z`. -/
theorem isConstraintFeasible_of_penalizedFitness_lt_one {ι α : Type*} [Fintype ι]
    {f : α → ℝ} {C : ι → α → Prop} {z : α}
    (hf : 0 ≤ f z) (hlt : penalizedFitness f C z < 1) :
    IsConstraintFeasible C z := by
  by_contra h
  linarith [add_one_le_penalizedFitness_of_not_isConstraintFeasible (f := f) h]

/-- Global minimizers of `penalizedFitness` on `Set.univ` coincide with constrained minimizers. -/
theorem isMinOn_univ_penalizedFitness_iff {ι α : Type*} [Fintype ι] {f : α → ℝ}
    {C : ι → α → Prop} (hfeas : ∃ w, IsConstraintFeasible C w) (hf0 : ∀ w, 0 ≤ f w)
    (hf1 : ∀ w, IsConstraintFeasible C w → f w < 1) {z : α} :
    IsMinOn (penalizedFitness f C) Set.univ z ↔
      IsConstraintFeasible C z ∧ IsMinOn f {w | IsConstraintFeasible C w} z := by
  obtain ⟨w₀, hw₀⟩ := hfeas
  constructor
  · intro hmin
    have hle₀ : penalizedFitness f C z ≤ penalizedFitness f C w₀ := hmin (Set.mem_univ w₀)
    have hlt1 : penalizedFitness f C z < 1 :=
      hle₀.trans_lt ((penalizedFitness_of_isConstraintFeasible (f := f) hw₀).trans_lt (hf1 w₀ hw₀))
    have hz : IsConstraintFeasible C z :=
      isConstraintFeasible_of_penalizedFitness_lt_one (hf0 z) hlt1
    refine ⟨hz, fun w hw ↦ ?_⟩
    have h : penalizedFitness f C z ≤ penalizedFitness f C w := hmin (Set.mem_univ w)
    rwa [penalizedFitness_of_isConstraintFeasible (f := f) hz,
      penalizedFitness_of_isConstraintFeasible (f := f) hw] at h
  · rintro ⟨hz, hmin⟩ w _
    change penalizedFitness f C z ≤ penalizedFitness f C w
    by_cases hw : IsConstraintFeasible C w
    · rw [penalizedFitness_of_isConstraintFeasible (f := f) hz,
        penalizedFitness_of_isConstraintFeasible (f := f) hw]
      exact hmin hw
    · exact (penalizedFitness_lt_of_feasible_of_infeasible hz hw (hf1 z hz) (hf0 w)).le

/-- Deterministic index of the tournament winner (minimum fitness, smallest index on ties). -/
noncomputable def tournamentWinnerIdx {ι α : Type*} [LinearOrder ι] (fit : α → ℝ)
    (pop : ι → α) (B : Finset ι) (hB : B.Nonempty) : ι := by
  classical
  let S : Finset ℝ := B.image fun i ↦ fit (pop i)
  have hS : S.Nonempty := hB.image _
  exact (B.filter fun i ↦ fit (pop i) = S.min' hS).min' <| by
    obtain ⟨i, hi, him⟩ := Finset.mem_image.mp (Finset.min'_mem S hS)
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, him⟩⟩

private lemma fit_tournamentWinnerIdx_le {ι α : Type*} [LinearOrder ι] (fit : α → ℝ)
    (pop : ι → α) (B : Finset ι) (hB : B.Nonempty) {j : ι} (hj : j ∈ B) :
    fit (pop (tournamentWinnerIdx fit pop B hB)) ≤ fit (pop j) := by
  classical
  let S : Finset ℝ := B.image fun i ↦ fit (pop i)
  have hS : S.Nonempty := hB.image _
  have hmem : tournamentWinnerIdx fit pop B hB ∈ B.filter fun i ↦ fit (pop i) = S.min' hS :=
    Finset.min'_mem _ _
  rw [(Finset.mem_filter.mp hmem).2]
  exact Finset.min'_le S (fit (pop j)) (Finset.mem_image_of_mem _ hj)

/-- Deterministic tournament selection returning the winning individual in bracket `B`. -/
noncomputable def tournamentSelect {ι α : Type*} [LinearOrder ι] (fit : α → ℝ)
    (pop : ι → α) (B : Finset ι) (hB : B.Nonempty) : α :=
  pop (tournamentWinnerIdx fit pop B hB)

/-- Definitional expansion of `tournamentSelect`. -/
theorem tournamentSelect_def {ι α : Type*} [LinearOrder ι] (fit : α → ℝ)
    (pop : ι → α) (B : Finset ι) (hB : B.Nonempty) :
    tournamentSelect fit pop B hB = pop (tournamentWinnerIdx fit pop B hB) := rfl

/-- Strictly monotone rescaling of fitness leaves `tournamentSelect` unchanged. -/
theorem tournamentSelect_comp_strictMono {ι α : Type*} [LinearOrder ι] {φ : ℝ → ℝ}
    (hφ : StrictMono φ) {fit : α → ℝ} {pop : ι → α} {B : Finset ι} {hB : B.Nonempty} :
    tournamentSelect (φ ∘ fit) pop B hB = tournamentSelect fit pop B hB := by
  classical
  dsimp only [tournamentSelect, tournamentWinnerIdx]
  congr 1
  let S : Finset ℝ := B.image fun i ↦ fit (pop i)
  let Sφ : Finset ℝ := B.image fun i ↦ (φ ∘ fit) (pop i)
  have hm : Sφ.min' (hB.image _) = φ (S.min' (hB.image _)) := by
    refine le_antisymm ?_ ?_
    · obtain ⟨i, hi, him⟩ := Finset.mem_image.mp (Finset.min'_mem S (hB.image _))
      rw [← him]
      exact Finset.min'_le Sφ _ (Finset.mem_image_of_mem _ hi)
    · rw [Finset.le_min'_iff]
      intro y hy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
      exact hφ.monotone (Finset.min'_le S _ (Finset.mem_image_of_mem _ hi))
  have hfilt : (B.filter fun i ↦ (φ ∘ fit) (pop i) = Sφ.min' (hB.image _)) =
      (B.filter fun i ↦ fit (pop i) = S.min' (hB.image _)) := by
    ext i
    simp only [Finset.mem_filter, hm, Function.comp_apply, hφ.injective.eq_iff]
  exact (by rintro s _ hs ht rfl; rfl : ∀ {s t : Finset ι} (hs : s.Nonempty) (ht : t.Nonempty),
    s = t → s.min' hs = t.min' ht) _ _ hfilt

/-- Index of the best individual in a nonempty population `Fin (p + 1) → α`. -/
noncomputable def bestPopIdx {p : ℕ} {α : Type*} (fit : α → ℝ) (pop : Fin (p + 1) → α) :
    Fin (p + 1) :=
  tournamentWinnerIdx fit pop Finset.univ Finset.univ_nonempty

/-- Best fitness value attained in a nonempty population `Fin (p + 1) → α`. -/
noncomputable def bestPopVal {p : ℕ} {α : Type*} (fit : α → ℝ) (pop : Fin (p + 1) → α) : ℝ :=
  fit (pop (bestPopIdx fit pop))

private lemma bestPopVal_le {p : ℕ} {α : Type*} (fit : α → ℝ) (pop : Fin (p + 1) → α)
    (j : Fin (p + 1)) : bestPopVal fit pop ≤ fit (pop j) :=
  fit_tournamentWinnerIdx_le fit pop Finset.univ Finset.univ_nonempty (Finset.mem_univ j)

/-- Elitist generational GA trajectory preserving the incumbent elite in slot `0`. -/
noncomputable def gaTrajectory {p : ℕ} {α : Type*} (fit : α → ℝ)
    (initPop : Fin (p + 1) → α)
    (offspringGen : ℕ → (Fin (p + 1) → α) → (Fin (p + 1) → α)) :
    ℕ → (Fin (p + 1) → α)
  | 0 => initPop
  | k + 1 =>
      let prev := gaTrajectory fit initPop offspringGen k
      Function.update (offspringGen k prev) 0 (prev (bestPopIdx fit prev))

/-- Best population fitness is antitone across generations along `gaTrajectory`. -/
theorem antitone_bestPopVal_gaTrajectory {p : ℕ} {α : Type*} (fit : α → ℝ)
    (initPop : Fin (p + 1) → α)
    (offspringGen : ℕ → (Fin (p + 1) → α) → (Fin (p + 1) → α)) :
    Antitone (fun k ↦ bestPopVal fit (gaTrajectory fit initPop offspringGen k)) :=
  antitone_nat_of_succ_le fun k ↦ by
    have h0 := bestPopVal_le fit (gaTrajectory fit initPop offspringGen (k + 1)) 0
    simpa [gaTrajectory, bestPopVal] using h0

/-- Once a feasible individual appears at generation `k₀`, the elite stays feasible for `k ≥ k₀`. -/
theorem isConstraintFeasible_bestPopIdx_gaTrajectory {ι α : Type*} [Fintype ι] {p : ℕ}
    {f : α → ℝ} {C : ι → α → Prop} (hf0 : ∀ z, 0 ≤ f z)
    (hf1 : ∀ z, IsConstraintFeasible C z → f z < 1)
    (initPop : Fin (p + 1) → α)
    (offspringGen : ℕ → (Fin (p + 1) → α) → (Fin (p + 1) → α)) {k₀ k : ℕ}
    (hfeas₀ : ∃ j, IsConstraintFeasible C
      (gaTrajectory (penalizedFitness f C) initPop offspringGen k₀ j))
    (hk : k₀ ≤ k) :
    IsConstraintFeasible C
      (gaTrajectory (penalizedFitness f C) initPop offspringGen k
        (bestPopIdx (penalizedFitness f C)
          (gaTrajectory (penalizedFitness f C) initPop offspringGen k))) := by
  obtain ⟨j₀, hj₀⟩ := hfeas₀
  have hmono := antitone_bestPopVal_gaTrajectory (penalizedFitness f C) initPop offspringGen hk
  have hle₀ := bestPopVal_le (penalizedFitness f C)
    (gaTrajectory (penalizedFitness f C) initPop offspringGen k₀) j₀
  have hlt1 : bestPopVal (penalizedFitness f C)
      (gaTrajectory (penalizedFitness f C) initPop offspringGen k) < 1 :=
    (hmono.trans hle₀).trans_lt
      ((penalizedFitness_of_isConstraintFeasible (f := f) hj₀).trans_lt (hf1 _ hj₀))
  exact isConstraintFeasible_of_penalizedFitness_lt_one (hf0 _) hlt1

/-- Once feasible at generation `k₀`, raw objective values along the elite are antitone. -/
theorem f_bestPopIdx_gaTrajectory_antitone_from {ι α : Type*} [Fintype ι] {p : ℕ}
    {f : α → ℝ} {C : ι → α → Prop} (hf0 : ∀ z, 0 ≤ f z)
    (hf1 : ∀ z, IsConstraintFeasible C z → f z < 1)
    (initPop : Fin (p + 1) → α)
    (offspringGen : ℕ → (Fin (p + 1) → α) → (Fin (p + 1) → α)) {k₀ k₁ k₂ : ℕ}
    (hfeas₀ : ∃ j, IsConstraintFeasible C
      (gaTrajectory (penalizedFitness f C) initPop offspringGen k₀ j))
    (hk₁ : k₀ ≤ k₁) (hk₁₂ : k₁ ≤ k₂) :
    f (gaTrajectory (penalizedFitness f C) initPop offspringGen k₂
        (bestPopIdx (penalizedFitness f C)
          (gaTrajectory (penalizedFitness f C) initPop offspringGen k₂))) ≤
      f (gaTrajectory (penalizedFitness f C) initPop offspringGen k₁
        (bestPopIdx (penalizedFitness f C)
          (gaTrajectory (penalizedFitness f C) initPop offspringGen k₁))) := by
  have hf1_feas := isConstraintFeasible_bestPopIdx_gaTrajectory hf0 hf1 initPop offspringGen
    hfeas₀ hk₁
  have hf2_feas := isConstraintFeasible_bestPopIdx_gaTrajectory hf0 hf1 initPop offspringGen
    hfeas₀ (hk₁.trans hk₁₂)
  have hmono := antitone_bestPopVal_gaTrajectory (penalizedFitness f C) initPop offspringGen hk₁₂
  simpa only [bestPopVal, penalizedFitness_of_isConstraintFeasible (f := f) hf1_feas,
    penalizedFitness_of_isConstraintFeasible (f := f) hf2_feas] using hmono

end GeneticAlgorithm

/-! ### 1. Binary chromosome encodings, schedule decoders, and variation conservation -/

/-- Equivalence `(Fin (D * n) → Bool) ≃ (Fin D → Fin n → Bool)` for Model 2 chromosomes. -/
def model2BoolEquiv (D n : ℕ) : (Fin (D * n) → Bool) ≃ (Fin D → Fin n → Bool) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Bool)).trans (Equiv.curry (Fin D) (Fin n) Bool)
/-- Definitional expansion of `model2BoolEquiv`. -/
theorem model2BoolEquiv_def (D n : ℕ) : model2BoolEquiv D n =
    (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Bool)).trans
      (Equiv.curry (Fin D) (Fin n) Bool) := rfl
/-- Forward evaluation of `model2BoolEquiv` at day `d` and employee `i`. -/
@[simp, grind =] theorem model2BoolEquiv_apply (D n : ℕ) (z : Fin (D * n) → Bool) (d : Fin D)
    (i : Fin n) : model2BoolEquiv D n z d i = z (finProdFinEquiv (d, i)) := rfl
/-- Inverse evaluation of `model2BoolEquiv` at chromosome locus `k`. -/
@[simp, grind =] theorem model2BoolEquiv_symm_apply (D n : ℕ) (b : Fin D → Fin n → Bool)
    (k : Fin (D * n)) :
    (model2BoolEquiv D n).symm b k = b (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := rfl
/-- Locus `⟨k.1, _⟩ : Fin (2 * D * n)` in the presence half of a Model 1 chromosome. -/
def model1PresenceLocus {D n : ℕ} (k : Fin (D * n)) : Fin (2 * D * n) :=
  ⟨k.1, by have hk := k.2; nlinarith⟩
/-- Underlying natural-number index of `model1PresenceLocus`. -/
@[simp, grind =] theorem val_model1PresenceLocus {D n : ℕ} (k : Fin (D * n)) :
    (model1PresenceLocus k).1 = k.1 := rfl
/-- Locus `⟨D * n + k.1, _⟩ : Fin (2 * D * n)` in the testing half of a Model 1 chromosome. -/
def model1TestLocus {D n : ℕ} (k : Fin (D * n)) : Fin (2 * D * n) :=
  ⟨D * n + k.1, by have hk := k.2; nlinarith⟩
/-- Underlying natural-number index of `model1TestLocus`. -/
@[simp, grind =] theorem val_model1TestLocus {D n : ℕ} (k : Fin (D * n)) :
    (model1TestLocus k).1 = D * n + k.1 := rfl
/-- Presence half `Fin (D * n) → Bool` extracted from a Model 1 chromosome. -/
def model1PresenceChrom {D n : ℕ} (z : Fin (2 * D * n) → Bool) : Fin (D * n) → Bool :=
  fun k ↦ z (model1PresenceLocus k)
/-- Locuswise evaluation of `model1PresenceChrom`. -/
@[simp, grind =] theorem model1PresenceChrom_apply {D n : ℕ} (z : Fin (2 * D * n) → Bool)
    (k : Fin (D * n)) : model1PresenceChrom z k = z (model1PresenceLocus k) := rfl
/-- Testing half `Fin (D * n) → Bool` extracted from a Model 1 chromosome. -/
def model1TestChrom {D n : ℕ} (z : Fin (2 * D * n) → Bool) : Fin (D * n) → Bool :=
  fun k ↦ z (model1TestLocus k)
/-- Locuswise evaluation of `model1TestChrom`. -/
@[simp, grind =] theorem model1TestChrom_apply {D n : ℕ} (z : Fin (2 * D * n) → Bool)
    (k : Fin (D * n)) : model1TestChrom z k = z (model1TestLocus k) := rfl
/-- Equivalence `Fin (D * n) ⊕ Fin (D * n) ≃ Fin (2 * D * n)` partitioning Model 1 loci into
presence and testing halves. -/
def model1LocusEquiv (D n : ℕ) : Fin (D * n) ⊕ Fin (D * n) ≃ Fin (2 * D * n) where
  toFun := Sum.elim model1PresenceLocus model1TestLocus
  invFun m := if hm : m.1 < D * n then Sum.inl ⟨m.1, hm⟩ else Sum.inr ⟨m.1 - D * n,
    Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hm) (by have hm2 := m.2; nlinarith)⟩
  left_inv s := by
    rcases s with k | k
    · simp [model1PresenceLocus, k.2]
    · have hnot : ¬ D * n + k.1 < D * n := by omega
      simp [model1TestLocus, hnot]
  right_inv m := by
    by_cases hm : m.1 < D * n
    · simp [hm, model1PresenceLocus]
    · simp only [hm, ↓reduceDIte, Sum.elim_inr]; exact Fin.ext (by simp [model1TestLocus]; omega)
/-- Equivalence `(Fin (2 * D * n) → Bool) ≃ (Fin D → Fin n → Bool) × (Fin D → Fin n → Bool)` for
Model 1 chromosomes. -/
def model1BoolEquiv (D n : ℕ) :
    (Fin (2 * D * n) → Bool) ≃ (Fin D → Fin n → Bool) × (Fin D → Fin n → Bool) :=
  ((Equiv.arrowCongr (model1LocusEquiv D n).symm (Equiv.refl Bool)).trans
    (Equiv.sumArrowEquivProdArrow _ _ Bool)).trans
    (Equiv.prodCongr (model2BoolEquiv D n) (model2BoolEquiv D n))
/-- Forward evaluation of `model1BoolEquiv` into Boolean presence and testing matrices. -/
@[simp, grind =] theorem model1BoolEquiv_apply (D n : ℕ) (z : Fin (2 * D * n) → Bool) :
    model1BoolEquiv D n z =
      (model2BoolEquiv D n (model1PresenceChrom z), model2BoolEquiv D n (model1TestChrom z)) := rfl
/-- Inverse evaluation of `model1BoolEquiv` at chromosome locus `m : Fin (2 * D * n)`. -/
@[simp, grind =] theorem model1BoolEquiv_symm_apply (D n : ℕ)
    (bt : (Fin D → Fin n → Bool) × (Fin D → Fin n → Bool)) (m : Fin (2 * D * n)) :
    (model1BoolEquiv D n).symm bt m =
      if hm : m.1 < D * n then (model2BoolEquiv D n).symm bt.1 ⟨m.1, hm⟩
      else (model2BoolEquiv D n).symm bt.2 ⟨m.1 - D * n,
        Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hm) (by have hm2 := m.2; nlinarith)⟩ := by
  change Sum.elim ((model2BoolEquiv D n).symm bt.1) ((model2BoolEquiv D n).symm bt.2)
    (if hm : m.1 < D * n then Sum.inl ⟨m.1, hm⟩ else Sum.inr ⟨m.1 - D * n, _⟩) = _
  split_ifs <;> rfl

section Decoders
variable {D n : ℕ}
/-- Real-schedule decoder mapping a Model 2 chromosome `z` to its `0`/`1` presence matrix. -/
def decodeModel2 (z : Fin (D * n) → Bool) : Fin D → Fin n → ℝ :=
  boolScheduleToReal (model2BoolEquiv D n z)
/-- Definitional expansion of `decodeModel2`. -/
theorem decodeModel2_def (z : Fin (D * n) → Bool) :
    decodeModel2 z = boolScheduleToReal (model2BoolEquiv D n z) := rfl
/-- Entrywise evaluation of `decodeModel2` at day `d` and employee `i`. -/
@[simp, grind =] theorem decodeModel2_apply (z : Fin (D * n) → Bool) (d : Fin D) (i : Fin n) :
    decodeModel2 z d i = if z (finProdFinEquiv (d, i)) then 1 else 0 := rfl
/-- `decodeModel2` is injective. -/
theorem decodeModel2_injective : Function.Injective (decodeModel2 (D := D) (n := n)) :=
  (boolScheduleToReal_injective D n).comp (model2BoolEquiv D n).injective
/-- Every chromosome decoded by `decodeModel2` yields a binary `{0, 1}` schedule. -/
theorem isBinarySchedule_decodeModel2 (z : Fin (D * n) → Bool) :
    IsBinarySchedule (decodeModel2 z) := isBinarySchedule_boolScheduleToReal (model2BoolEquiv D n z)
/-- Surjectivity of `decodeModel2` onto binary `D × n` schedules. -/
theorem exists_decodeModel2_of_isBinarySchedule {x : Fin D → Fin n → ℝ}
    (hx : IsBinarySchedule x) : ∃ z : Fin (D * n) → Bool, decodeModel2 z = x := by
  obtain ⟨b, rfl⟩ := exists_boolSchedule_of_isBinarySchedule hx
  exact ⟨(model2BoolEquiv D n).symm b, by rw [decodeModel2_def, Equiv.apply_symm_apply]⟩
/-- Real-schedule decoder mapping a Model 1 chromosome `z` to its `(x, t)` `0`/`1` matrices. -/
def decodeModel1 (z : Fin (2 * D * n) → Bool) : (Fin D → Fin n → ℝ) × (Fin D → Fin n → ℝ) :=
  (boolScheduleToReal (model1BoolEquiv D n z).1, boolScheduleToReal (model1BoolEquiv D n z).2)
/-- Definitional expansion of `decodeModel1`. -/
theorem decodeModel1_def (z : Fin (2 * D * n) → Bool) : decodeModel1 z =
    (boolScheduleToReal (model1BoolEquiv D n z).1,
      boolScheduleToReal (model1BoolEquiv D n z).2) := rfl
/-- Decomposition of `decodeModel1 z` into `decodeModel2` on its presence and testing halves. -/
theorem decodeModel1_eq_prod (z : Fin (2 * D * n) → Bool) :
    decodeModel1 z = (decodeModel2 (model1PresenceChrom z), decodeModel2 (model1TestChrom z)) := rfl
/-- Entrywise evaluation of `(decodeModel1 z).1`. -/
@[simp, grind =] theorem decodeModel1_fst_apply (z : Fin (2 * D * n) → Bool) (d : Fin D)
    (i : Fin n) :
    (decodeModel1 z).1 d i = if z (model1PresenceLocus (finProdFinEquiv (d, i))) then 1 else 0 :=
  rfl
/-- Entrywise evaluation of `(decodeModel1 z).2`. -/
@[simp, grind =] theorem decodeModel1_snd_apply (z : Fin (2 * D * n) → Bool) (d : Fin D)
    (i : Fin n) :
    (decodeModel1 z).2 d i = if z (model1TestLocus (finProdFinEquiv (d, i))) then 1 else 0 := rfl
/-- `decodeModel1` is injective. -/
theorem decodeModel1_injective : Function.Injective (decodeModel1 (D := D) (n := n)) := fun _ _ h ↦
  (model1BoolEquiv D n).injective (Prod.ext
    (boolScheduleToReal_injective D n (congr_arg Prod.fst h))
    (boolScheduleToReal_injective D n (congr_arg Prod.snd h)))
/-- The presence component `(decodeModel1 z).1` is always a binary `{0, 1}` schedule. -/
theorem isBinarySchedule_decodeModel1_fst (z : Fin (2 * D * n) → Bool) :
    IsBinarySchedule (decodeModel1 z).1 :=
  isBinarySchedule_boolScheduleToReal (model1BoolEquiv D n z).1
/-- The testing component `(decodeModel1 z).2` is always a binary `{0, 1}` schedule. -/
theorem isBinarySchedule_decodeModel1_snd (z : Fin (2 * D * n) → Bool) :
    IsBinarySchedule (decodeModel1 z).2 :=
  isBinarySchedule_boolScheduleToReal (model1BoolEquiv D n z).2
/-- Surjectivity of `decodeModel1` onto pairs of binary `D × n` schedules. -/
theorem exists_decodeModel1_of_isBinarySchedule {xt : (Fin D → Fin n → ℝ) × (Fin D → Fin n → ℝ)}
    (hx : IsBinarySchedule xt.1) (ht : IsBinarySchedule xt.2) :
    ∃ z : Fin (2 * D * n) → Bool, decodeModel1 z = xt := by
  obtain ⟨bx, hbx⟩ := exists_boolSchedule_of_isBinarySchedule hx
  obtain ⟨bt, hbt⟩ := exists_boolSchedule_of_isBinarySchedule ht
  exact ⟨(model1BoolEquiv D n).symm (bx, bt),
    by rw [decodeModel1_def, Equiv.apply_symm_apply]; exact Prod.ext hbx hbt⟩
/-- Single-point crossover at `D * n` recombines `z₁`'s presence with `z₂`'s testing schedule. -/
theorem decodeModel1_crossoverLeft_mid (z₁ z₂ : Fin (2 * D * n) → Bool) :
    decodeModel1 (GeneticAlgorithm.crossoverLeft (D * n) z₁ z₂) =
      ((decodeModel1 z₁).1, (decodeModel1 z₂).2) := by
  refine Prod.ext (funext fun d ↦ funext fun i ↦ ?_) (funext fun d ↦ funext fun i ↦ ?_)
  · rw [decodeModel1_fst_apply, decodeModel1_fst_apply,
      GeneticAlgorithm.crossoverLeft_apply_of_lt z₁ z₂ (finProdFinEquiv (d, i)).2]
  · rw [decodeModel1_snd_apply, decodeModel1_snd_apply,
      GeneticAlgorithm.crossoverLeft_apply_of_le z₁ z₂ (Nat.le_add_right (D * n) _)]
/-- Total weekly on-site employee-days of `decodeModel2 z` equal the active-allele count of `z`. -/
theorem sum_decodeModel2_eq_card_true (z : Fin (D * n) → Bool) :
    (∑ d : Fin D, ∑ i : Fin n, decodeModel2 z d i) =
      ((Finset.univ.filter fun k : Fin (D * n) ↦ z k).card : ℝ) := by
  rw [← Fintype.sum_prod_type']; simp only [decodeModel2_apply]
  rw [Equiv.sum_comp finProdFinEquiv (fun k ↦ if z k then (1 : ℝ) else 0), Finset.sum_boole]
/-- Total weekly presence-plus-testing sum of `decodeModel1 z` equals the active-allele count. -/
theorem sum_decodeModel1_eq_card_true (z : Fin (2 * D * n) → Bool) :
    (∑ d : Fin D, ∑ i : Fin n, (decodeModel1 z).1 d i) +
        (∑ d : Fin D, ∑ i : Fin n, (decodeModel1 z).2 d i) =
      ((Finset.univ.filter fun m : Fin (2 * D * n) ↦ z m).card : ℝ) := by
  rw [decodeModel1_eq_prod, sum_decodeModel2_eq_card_true, sum_decodeModel2_eq_card_true,
    ← Finset.sum_boole, ← Finset.sum_boole, ← Finset.sum_boole]
  simp_rw [model1PresenceChrom_apply, model1TestChrom_apply]
  rw [← Equiv.sum_comp (model1LocusEquiv D n) (fun m ↦ if z m = true then (1 : ℝ) else 0),
    Fintype.sum_sum_type]; rfl
/-- Single-point crossover on Model 2 chromosomes conserves total weekly employee-days. -/
theorem sum_decodeModel2_crossoverLeft_add_crossoverRight (c : ℕ) (z₁ z₂ : Fin (D * n) → Bool) :
    (∑ d : Fin D, ∑ i : Fin n, decodeModel2 (GeneticAlgorithm.crossoverLeft c z₁ z₂) d i) +
        (∑ d : Fin D, ∑ i : Fin n, decodeModel2 (GeneticAlgorithm.crossoverRight c z₁ z₂) d i) =
      (∑ d : Fin D, ∑ i : Fin n, decodeModel2 z₁ d i) +
        (∑ d : Fin D, ∑ i : Fin n, decodeModel2 z₂ d i) := by
  simp only [sum_decodeModel2_eq_card_true]
  exact_mod_cast GeneticAlgorithm.card_true_crossoverLeft_add_crossoverRight c z₁ z₂
/-- Single-point crossover on Model 1 chromosomes conserves combined presence-plus-test sums. -/
theorem sum_decodeModel1_crossoverLeft_add_crossoverRight (c : ℕ)
    (z₁ z₂ : Fin (2 * D * n) → Bool) :
    ((∑ d : Fin D, ∑ i : Fin n, (decodeModel1 (GeneticAlgorithm.crossoverLeft c z₁ z₂)).1 d i) +
        (∑ d : Fin D, ∑ i : Fin n, (decodeModel1 (GeneticAlgorithm.crossoverLeft c z₁ z₂)).2 d i)) +
      ((∑ d : Fin D, ∑ i : Fin n, (decodeModel1 (GeneticAlgorithm.crossoverRight c z₁ z₂)).1 d i) +
        (∑ d : Fin D, ∑ i : Fin n,
          (decodeModel1 (GeneticAlgorithm.crossoverRight c z₁ z₂)).2 d i)) =
      ((∑ d : Fin D, ∑ i : Fin n, (decodeModel1 z₁).1 d i) +
        (∑ d : Fin D, ∑ i : Fin n, (decodeModel1 z₁).2 d i)) +
      ((∑ d : Fin D, ∑ i : Fin n, (decodeModel1 z₂).1 d i) +
        (∑ d : Fin D, ∑ i : Fin n, (decodeModel1 z₂).2 d i)) := by
  simp only [sum_decodeModel1_eq_card_true]
  exact_mod_cast GeneticAlgorithm.card_true_crossoverLeft_add_crossoverRight c z₁ z₂
/-- Two-locus swap mutation on Model 2 chromosomes preserves total weekly on-site employee-days. -/
theorem sum_decodeModel2_swapMutate (k₁ k₂ : Fin (D * n)) (z : Fin (D * n) → Bool) :
    (∑ d : Fin D, ∑ i : Fin n, decodeModel2 (GeneticAlgorithm.swapMutate k₁ k₂ z) d i) =
      ∑ d : Fin D, ∑ i : Fin n, decodeModel2 z d i := by
  simp only [sum_decodeModel2_eq_card_true]
  exact_mod_cast GeneticAlgorithm.card_true_swapMutate k₁ k₂ z
/-- Two-locus swap mutation on Model 1 chromosomes preserves combined presence-plus-test sums. -/
theorem sum_decodeModel1_swapMutate (k₁ k₂ : Fin (2 * D * n)) (z : Fin (2 * D * n) → Bool) :
    (∑ d : Fin D, ∑ i : Fin n, (decodeModel1 (GeneticAlgorithm.swapMutate k₁ k₂ z)).1 d i) +
        (∑ d : Fin D, ∑ i : Fin n, (decodeModel1 (GeneticAlgorithm.swapMutate k₁ k₂ z)).2 d i) =
      (∑ d : Fin D, ∑ i : Fin n, (decodeModel1 z).1 d i) +
        (∑ d : Fin D, ∑ i : Fin n, (decodeModel1 z).2 d i) := by
  simp only [sum_decodeModel1_eq_card_true]
  exact_mod_cast GeneticAlgorithm.card_true_swapMutate k₁ k₂ z
end Decoders

/-! ### 2. Constraint-violation count penalization for Model 1 and Model 2 -/

section Penalization
variable {D n : ℕ}
/-- Finite index type enumerating all scalar scheduling constraints of Model 2. -/
abbrev Model2ConstraintIdx (P : SchedulingProblem D n) : Type :=
  (Fin D × Fin P.tasks.length) ⊕ (Fin D × Fin P.rooms.length) ⊕ Fin n
/-- Finite index type enumerating all scalar scheduling and testing constraints of Model 1. -/
abbrev Model1ConstraintIdx (P : SchedulingProblem D n) : Type := Model2ConstraintIdx P ⊕ Fin n
/-- Exact number of scalar constraints `D * P.tasks.length + D * P.rooms.length + n` in Model 2. -/
theorem card_model2ConstraintIdx (P : SchedulingProblem D n) :
    Fintype.card (Model2ConstraintIdx P) = D * P.tasks.length + D * P.rooms.length + n := by
  simp only [Model2ConstraintIdx, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring
/-- Exact number of scalar constraints `D * P.tasks.length + D * P.rooms.length + 2 * n` in
Model 1. -/
theorem card_model1ConstraintIdx (P : SchedulingProblem D n) :
    Fintype.card (Model1ConstraintIdx P) = D * P.tasks.length + D * P.rooms.length + 2 * n := by
  rw [Fintype.card_sum, card_model2ConstraintIdx, Fintype.card_fin]; ring
/-- Individual scalar constraint predicate on Model 2 chromosomes. -/
def model2Constraint (P : SchedulingProblem D n) :
    Model2ConstraintIdx P → (Fin (D * n) → Bool) → Prop
  | Sum.inl (d, k), z =>
      ((P.tasks[k]).minPresent : ℝ) ≤ ∑ i ∈ (P.tasks[k]).employees, decodeModel2 z d i
  | Sum.inr (Sum.inl (d, k)), z =>
      ∑ i ∈ (P.rooms[k]).employees, decodeModel2 z d i ≤ ((P.rooms[k]).maxPresent : ℝ)
  | Sum.inr (Sum.inr i), z => (P.minDays i : ℝ) ≤ ∑ d : Fin D, decodeModel2 z d i
/-- Task-constraint evaluation of `model2Constraint`. -/
@[simp, grind =] theorem model2Constraint_inl (P : SchedulingProblem D n) (d : Fin D)
    (k : Fin P.tasks.length) (z : Fin (D * n) → Bool) : model2Constraint P (Sum.inl (d, k)) z ↔
      ((P.tasks[k]).minPresent : ℝ) ≤ ∑ i ∈ (P.tasks[k]).employees, decodeModel2 z d i := Iff.rfl
/-- Room-capacity evaluation of `model2Constraint`. -/
@[simp, grind =] theorem model2Constraint_inr_inl (P : SchedulingProblem D n) (d : Fin D)
    (k : Fin P.rooms.length) (z : Fin (D * n) → Bool) :
    model2Constraint P (Sum.inr (Sum.inl (d, k))) z ↔
      ∑ i ∈ (P.rooms[k]).employees, decodeModel2 z d i ≤ ((P.rooms[k]).maxPresent : ℝ) := Iff.rfl
/-- Minimum-presence evaluation of `model2Constraint`. -/
@[simp, grind =] theorem model2Constraint_inr_inr (P : SchedulingProblem D n) (i : Fin n)
    (z : Fin (D * n) → Bool) : model2Constraint P (Sum.inr (Sum.inr i)) z ↔
      (P.minDays i : ℝ) ≤ ∑ d : Fin D, decodeModel2 z d i := Iff.rfl
/-- Individual scalar constraint predicate on Model 1 chromosomes. -/
def model1Constraint (P : SchedulingProblem D n) (testCap : Fin n → ℕ) :
    Model1ConstraintIdx P → (Fin (2 * D * n) → Bool) → Prop
  | Sum.inl c, z => model2Constraint P c (model1PresenceChrom z)
  | Sum.inr i, z => ∑ d : Fin D, (decodeModel1 z).2 d i ≤ (testCap i : ℝ)
/-- Presence-constraint evaluation of `model1Constraint`. -/
@[simp, grind =] theorem model1Constraint_inl (P : SchedulingProblem D n) (testCap : Fin n → ℕ)
    (c : Model2ConstraintIdx P) (z : Fin (2 * D * n) → Bool) :
    model1Constraint P testCap (Sum.inl c) z ↔ model2Constraint P c (model1PresenceChrom z) :=
  Iff.rfl
/-- Testing-capacity evaluation of `model1Constraint`. -/
@[simp, grind =] theorem model1Constraint_inr (P : SchedulingProblem D n) (testCap : Fin n → ℕ)
    (i : Fin n) (z : Fin (2 * D * n) → Bool) : model1Constraint P testCap (Sum.inr i) z ↔
      ∑ d : Fin D, (decodeModel1 z).2 d i ≤ (testCap i : ℝ) := Iff.rfl
/-- Exact feasibility equivalence between `model2Constraint P` and `IsModel2Feasible P`. -/
theorem isConstraintFeasible_model2Constraint_iff (P : SchedulingProblem D n)
    (z : Fin (D * n) → Bool) : GeneticAlgorithm.IsConstraintFeasible (model2Constraint P) z ↔
      IsModel2Feasible P (decodeModel2 z) := by
  rw [GeneticAlgorithm.isConstraintFeasible_iff, isModel2Feasible_iff,
    SchedulingProblem.isFeasiblePresence_iff]
  refine ⟨fun h ↦ ⟨isBinarySchedule_decodeModel2 z, ?_, ?_, fun i ↦ h (Sum.inr (Sum.inr i))⟩,
    fun ⟨_, ht, hr, hm⟩ c ↦ ?_⟩
  · intro r hr; obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hr
    exact fun d ↦ h (Sum.inl (d, ⟨k, hk⟩))
  · intro l hl; obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hl
    exact fun d ↦ h (Sum.inr (Sum.inl (d, ⟨k, hk⟩)))
  · rcases c with ⟨d, k⟩ | ⟨d, k⟩ | i
    · exact ht P.tasks[k] (List.getElem_mem k.2) d
    · exact hr P.rooms[k] (List.getElem_mem k.2) d
    · exact hm i
/-- Exact feasibility equivalence between `model1Constraint P testCap` and
`IsModel1Feasible P testCap`. -/
theorem isConstraintFeasible_model1Constraint_iff (P : SchedulingProblem D n)
    (testCap : Fin n → ℕ) (z : Fin (2 * D * n) → Bool) :
    GeneticAlgorithm.IsConstraintFeasible (model1Constraint P testCap) z ↔
      IsModel1Feasible P testCap (decodeModel1 z) := by
  rw [GeneticAlgorithm.isConstraintFeasible_iff, isModel1Feasible_iff, ← isModel2Feasible_iff]
  refine ⟨fun h ↦ ⟨(isConstraintFeasible_model2Constraint_iff P _).mp fun c ↦ h (Sum.inl c),
    isBinarySchedule_decodeModel1_snd z, fun i ↦ h (Sum.inr i)⟩, fun ⟨hx, _, hc⟩ c ↦ ?_⟩
  rcases c with c₂ | i
  · exact (isConstraintFeasible_model2Constraint_iff P _).mpr hx c₂
  · exact hc i
/-- Number of Model 2 scalar constraints violated by chromosome `z`. -/
noncomputable def model2ViolationCount (P : SchedulingProblem D n) (z : Fin (D * n) → Bool) : ℕ :=
  GeneticAlgorithm.violationCount (model2Constraint P) z
/-- Definitional expansion of `model2ViolationCount`. -/
theorem model2ViolationCount_def (P : SchedulingProblem D n) (z : Fin (D * n) → Bool) :
    model2ViolationCount P z = GeneticAlgorithm.violationCount (model2Constraint P) z := rfl
/-- Number of Model 1 scalar constraints violated by chromosome `z`. -/
noncomputable def model1ViolationCount (P : SchedulingProblem D n) (testCap : Fin n → ℕ)
    (z : Fin (2 * D * n) → Bool) : ℕ :=
  GeneticAlgorithm.violationCount (model1Constraint P testCap) z
/-- Definitional expansion of `model1ViolationCount`. -/
theorem model1ViolationCount_def (P : SchedulingProblem D n) (testCap : Fin n → ℕ)
    (z : Fin (2 * D * n) → Bool) : model1ViolationCount P testCap z =
      GeneticAlgorithm.violationCount (model1Constraint P testCap) z := rfl
/-- Additive decomposition of `model1ViolationCount` into presence and testing violations. -/
theorem model1ViolationCount_eq_add (P : SchedulingProblem D n) (testCap : Fin n → ℕ)
    (z : Fin (2 * D * n) → Bool) :
    model1ViolationCount P testCap z = model2ViolationCount P (model1PresenceChrom z) +
      (@Finset.filter (Fin n) (fun i ↦ ¬ ∑ d : Fin D, (decodeModel1 z).2 d i ≤ (testCap i : ℝ))
        (Classical.decPred _) Finset.univ).card := by
  rw [model1ViolationCount_def, model2ViolationCount_def, GeneticAlgorithm.violationCount_def,
    GeneticAlgorithm.violationCount_def, Finset.card_filter, Finset.card_filter, Finset.card_filter,
    Fintype.sum_sum_type]; rfl
/-- Zero-violation characterization for Model 2. -/
@[simp, grind =] theorem model2ViolationCount_eq_zero_iff (P : SchedulingProblem D n)
    (z : Fin (D * n) → Bool) : model2ViolationCount P z = 0 ↔ IsModel2Feasible P (decodeModel2 z) :=
  GeneticAlgorithm.violationCount_eq_zero_iff.trans (isConstraintFeasible_model2Constraint_iff P z)
/-- Zero-violation characterization for Model 1. -/
@[simp, grind =] theorem model1ViolationCount_eq_zero_iff (P : SchedulingProblem D n)
    (testCap : Fin n → ℕ) (z : Fin (2 * D * n) → Bool) :
    model1ViolationCount P testCap z = 0 ↔ IsModel1Feasible P testCap (decodeModel1 z) :=
  GeneticAlgorithm.violationCount_eq_zero_iff.trans
    (isConstraintFeasible_model1Constraint_iff P testCap z)
/-- `model2ViolationCount P z` never exceeds `D * P.tasks.length + D * P.rooms.length + n`. -/
theorem model2ViolationCount_le_card (P : SchedulingProblem D n) (z : Fin (D * n) → Bool) :
    model2ViolationCount P z ≤ D * P.tasks.length + D * P.rooms.length + n :=
  (GeneticAlgorithm.violationCount_le_card (model2Constraint P) z).trans_eq
    (card_model2ConstraintIdx P)
/-- `model1ViolationCount P testCap z` never exceeds
`D * P.tasks.length + D * P.rooms.length + 2 * n`. -/
theorem model1ViolationCount_le_card (P : SchedulingProblem D n) (testCap : Fin n → ℕ)
    (z : Fin (2 * D * n) → Bool) :
    model1ViolationCount P testCap z ≤ D * P.tasks.length + D * P.rooms.length + 2 * n :=
  (GeneticAlgorithm.violationCount_le_card (model1Constraint P testCap) z).trans_eq
    (card_model1ConstraintIdx P)
/-- Violation-penalized GA fitness function for Model 2. -/
noncomputable def model2PenalizedFitness (P : SchedulingProblem D n) (prTest : ℝ) :
    (Fin (D * n) → Bool) → ℝ :=
  GeneticAlgorithm.penalizedFitness
    (fun z ↦ model2Objective P prTest (decodeModel2 z)) (model2Constraint P)
/-- Definitional formula for `model2PenalizedFitness`. -/
theorem model2PenalizedFitness_def (P : SchedulingProblem D n) (prTest : ℝ) :
    model2PenalizedFitness P prTest = GeneticAlgorithm.penalizedFitness
      (fun z ↦ model2Objective P prTest (decodeModel2 z)) (model2Constraint P) := rfl
/-- Pointwise evaluation of `model2PenalizedFitness` as objective plus violation count. -/
@[simp, grind =] theorem model2PenalizedFitness_apply (P : SchedulingProblem D n) (prTest : ℝ)
    (z : Fin (D * n) → Bool) : model2PenalizedFitness P prTest z =
      model2Objective P prTest (decodeModel2 z) + (model2ViolationCount P z : ℝ) := rfl
/-- Violation-penalized GA fitness function for Model 1. -/
noncomputable def model1PenalizedFitness (P : SchedulingProblem D n) (testCap : Fin n → ℕ) :
    (Fin (2 * D * n) → Bool) → ℝ :=
  GeneticAlgorithm.penalizedFitness
    (fun z ↦ model1Objective P (decodeModel1 z)) (model1Constraint P testCap)
/-- Definitional formula for `model1PenalizedFitness`. -/
theorem model1PenalizedFitness_def (P : SchedulingProblem D n) (testCap : Fin n → ℕ) :
    model1PenalizedFitness P testCap = GeneticAlgorithm.penalizedFitness
      (fun z ↦ model1Objective P (decodeModel1 z)) (model1Constraint P testCap) := rfl
/-- Pointwise evaluation of `model1PenalizedFitness` as objective plus violation count. -/
@[simp, grind =] theorem model1PenalizedFitness_apply (P : SchedulingProblem D n)
    (testCap : Fin n → ℕ) (z : Fin (2 * D * n) → Bool) : model1PenalizedFitness P testCap z =
      model1Objective P (decodeModel1 z) + (model1ViolationCount P testCap z : ℝ) := rfl
/-- On any Model 2 feasible chromosome `z`, `model2PenalizedFitness` equals `model2Objective`. -/
theorem model2PenalizedFitness_of_feasible {P : SchedulingProblem D n} {prTest : ℝ}
    {z : Fin (D * n) → Bool} (hz : IsModel2Feasible P (decodeModel2 z)) :
    model2PenalizedFitness P prTest z = model2Objective P prTest (decodeModel2 z) :=
  GeneticAlgorithm.penalizedFitness_of_isConstraintFeasible
    (f := fun w ↦ model2Objective P prTest (decodeModel2 w))
    ((isConstraintFeasible_model2Constraint_iff P z).mpr hz)
/-- On any Model 1 feasible chromosome `z`, `model1PenalizedFitness` equals `model1Objective`. -/
theorem model1PenalizedFitness_of_feasible {P : SchedulingProblem D n} {testCap : Fin n → ℕ}
    {z : Fin (2 * D * n) → Bool} (hz : IsModel1Feasible P testCap (decodeModel1 z)) :
    model1PenalizedFitness P testCap z = model1Objective P (decodeModel1 z) :=
  GeneticAlgorithm.penalizedFitness_of_isConstraintFeasible
    (f := fun w ↦ model1Objective P (decodeModel1 w))
    ((isConstraintFeasible_model1Constraint_iff P testCap z).mpr hz)
end Penalization

/-! ### 3. Feasibility-first separation, global minimizer equivalence, elitist GA, and sharpness -/

section SeparationAndMinimization
variable {D n : ℕ}
/-- Every Model 1 chromosome has raw expected infection risk in `[0, 1]`. -/
theorem model1Objective_decodeModel1_mem_Icc {P : SchedulingProblem D n}
    (hD : 0 < D) (hn : 0 < n) (hG : P.graph.IsProbBounded) (hq0 : IsUnitVec P.initRisk)
    (z : Fin (2 * D * n) → Bool) : model1Objective P (decodeModel1 z) ∈ Set.Icc 0 1 :=
  scheduledObjective_mem_Icc hD hn hG hq0 (isBinarySchedule_decodeModel1_fst z).isUnitVec
    (isBinarySchedule_decodeModel1_snd z).isUnitVec
/-- Every Model 2 chromosome has raw expected infection risk in `[0, 1]`. -/
theorem model2Objective_decodeModel2_mem_Icc {P : SchedulingProblem D n} {prTest : ℝ}
    (hD : 0 < D) (hn : 0 < n) (hG : P.graph.IsProbBounded) (hq0 : IsUnitVec P.initRisk)
    (hp0 : 0 ≤ prTest) (hp1 : prTest ≤ 1) (z : Fin (D * n) → Bool) :
    model2Objective P prTest (decodeModel2 z) ∈ Set.Icc 0 1 :=
  randomObjective_mem_Icc hD hn hG hq0 (isBinarySchedule_decodeModel2 z).isUnitVec hp0 hp1
/-- Strict `[0, 1)` objective bounds for every Model 1 chromosome when `∀ i, P.initRisk i < 1`. -/
theorem model1Objective_decodeModel1_bounds {P : SchedulingProblem D n}
    (hD : 0 < D) (hn : 0 < n) (hG : P.graph.IsProbBounded) (hq0 : IsUnitVec P.initRisk)
    (hq0_lt : ∀ i, P.initRisk i < 1) (z : Fin (2 * D * n) → Bool) :
    0 ≤ model1Objective P (decodeModel1 z) ∧ model1Objective P (decodeModel1 z) < 1 :=
  scheduledObjective_lt_one hD hn hG hq0 hq0_lt
    (isBinarySchedule_decodeModel1_fst z).isUnitVec (isBinarySchedule_decodeModel1_snd z).isUnitVec
/-- Strict `[0, 1)` objective bounds for every Model 2 chromosome when `∀ i, P.initRisk i < 1` and
`prTest ∈ [0, 1]`. -/
theorem model2Objective_decodeModel2_bounds {P : SchedulingProblem D n} {prTest : ℝ}
    (hD : 0 < D) (hn : 0 < n) (hG : P.graph.IsProbBounded) (hq0 : IsUnitVec P.initRisk)
    (hq0_lt : ∀ i, P.initRisk i < 1) (hp0 : 0 ≤ prTest) (hp1 : prTest ≤ 1)
    (z : Fin (D * n) → Bool) : 0 ≤ model2Objective P prTest (decodeModel2 z) ∧
      model2Objective P prTest (decodeModel2 z) < 1 :=
  randomObjective_lt_one hD hn hG hq0 hq0_lt (isBinarySchedule_decodeModel2 z).isUnitVec hp0 hp1
/-- Strict feasibility-first separation for Model 1 under `∀ i, P.initRisk i < 1`. -/
theorem model1PenalizedFitness_lt_of_feasible_of_infeasible {P : SchedulingProblem D n}
    {testCap : Fin n → ℕ} (hD : 0 < D) (hn : 0 < n) (hG : P.graph.IsProbBounded)
    (hq0 : IsUnitVec P.initRisk) (hq0_lt : ∀ i, P.initRisk i < 1) {z₁ z₂ : Fin (2 * D * n) → Bool}
    (hz₁ : IsModel1Feasible P testCap (decodeModel1 z₁))
    (hz₂ : ¬ IsModel1Feasible P testCap (decodeModel1 z₂)) :
    model1PenalizedFitness P testCap z₁ < model1PenalizedFitness P testCap z₂ :=
  GeneticAlgorithm.penalizedFitness_lt_of_feasible_of_infeasible
    (f := fun w ↦ model1Objective P (decodeModel1 w))
    ((isConstraintFeasible_model1Constraint_iff P testCap z₁).mpr hz₁)
    (fun hc ↦ hz₂ ((isConstraintFeasible_model1Constraint_iff P testCap z₂).mp hc))
    (model1Objective_decodeModel1_bounds hD hn hG hq0 hq0_lt z₁).2
    (model1Objective_decodeModel1_bounds hD hn hG hq0 hq0_lt z₂).1
/-- Strict feasibility-first separation for Model 2 under `∀ i, P.initRisk i < 1`. -/
theorem model2PenalizedFitness_lt_of_feasible_of_infeasible {P : SchedulingProblem D n}
    {prTest : ℝ} (hD : 0 < D) (hn : 0 < n) (hG : P.graph.IsProbBounded)
    (hq0 : IsUnitVec P.initRisk) (hq0_lt : ∀ i, P.initRisk i < 1)
    (hp0 : 0 ≤ prTest) (hp1 : prTest ≤ 1) {z₁ z₂ : Fin (D * n) → Bool}
    (hz₁ : IsModel2Feasible P (decodeModel2 z₁)) (hz₂ : ¬ IsModel2Feasible P (decodeModel2 z₂)) :
    model2PenalizedFitness P prTest z₁ < model2PenalizedFitness P prTest z₂ :=
  GeneticAlgorithm.penalizedFitness_lt_of_feasible_of_infeasible
    (f := fun w ↦ model2Objective P prTest (decodeModel2 w))
    ((isConstraintFeasible_model2Constraint_iff P z₁).mpr hz₁)
    (fun hc ↦ hz₂ ((isConstraintFeasible_model2Constraint_iff P z₂).mp hc))
    (model2Objective_decodeModel2_bounds hD hn hG hq0 hq0_lt hp0 hp1 z₁).2
    (model2Objective_decodeModel2_bounds hD hn hG hq0 hq0_lt hp0 hp1 z₂).1
/-- Zero-penalty `< 1` feasibility detector for Model 1 under `∀ i, P.initRisk i < 1`. -/
theorem model1PenalizedFitness_lt_one_iff {P : SchedulingProblem D n} {testCap : Fin n → ℕ}
    (hD : 0 < D) (hn : 0 < n) (hG : P.graph.IsProbBounded)
    (hq0 : IsUnitVec P.initRisk) (hq0_lt : ∀ i, P.initRisk i < 1) (z : Fin (2 * D * n) → Bool) :
    model1PenalizedFitness P testCap z < 1 ↔ IsModel1Feasible P testCap (decodeModel1 z) :=
  ⟨fun hlt ↦ (isConstraintFeasible_model1Constraint_iff P testCap z).mp
    (GeneticAlgorithm.isConstraintFeasible_of_penalizedFitness_lt_one
      (f := fun w ↦ model1Objective P (decodeModel1 w))
      (model1Objective_decodeModel1_bounds hD hn hG hq0 hq0_lt z).1 hlt),
    fun hz ↦ (model1PenalizedFitness_of_feasible hz).trans_lt
      (model1Objective_decodeModel1_bounds hD hn hG hq0 hq0_lt z).2⟩
/-- Zero-penalty `< 1` feasibility detector for Model 2 under `∀ i, P.initRisk i < 1` and
`prTest ∈ [0, 1]`. -/
theorem model2PenalizedFitness_lt_one_iff {P : SchedulingProblem D n} {prTest : ℝ}
    (hD : 0 < D) (hn : 0 < n) (hG : P.graph.IsProbBounded)
    (hq0 : IsUnitVec P.initRisk) (hq0_lt : ∀ i, P.initRisk i < 1)
    (hp0 : 0 ≤ prTest) (hp1 : prTest ≤ 1) (z : Fin (D * n) → Bool) :
    model2PenalizedFitness P prTest z < 1 ↔ IsModel2Feasible P (decodeModel2 z) :=
  ⟨fun hlt ↦ (isConstraintFeasible_model2Constraint_iff P z).mp
    (GeneticAlgorithm.isConstraintFeasible_of_penalizedFitness_lt_one
      (f := fun w ↦ model2Objective P prTest (decodeModel2 w))
      (model2Objective_decodeModel2_bounds hD hn hG hq0 hq0_lt hp0 hp1 z).1 hlt),
    fun hz ↦ (model2PenalizedFitness_of_feasible hz).trans_lt
      (model2Objective_decodeModel2_bounds hD hn hG hq0 hq0_lt hp0 hp1 z).2⟩
/-- **Exact global constrained-minimizer equivalence for Model 1** on `Set.univ`. -/
theorem isMinOn_univ_model1PenalizedFitness_iff {P : SchedulingProblem D n}
    {testCap : Fin n → ℕ} (hD : 0 < D) (hn : 0 < n) (hG : P.graph.IsProbBounded)
    (hq0 : IsUnitVec P.initRisk) (hq0_lt : ∀ i, P.initRisk i < 1)
    (hfeas : (model2FeasibleSet P).Nonempty) (z : Fin (2 * D * n) → Bool) :
    IsMinOn (model1PenalizedFitness P testCap) Set.univ z ↔
      IsModel1Feasible P testCap (decodeModel1 z) ∧
        model1Objective P (decodeModel1 z) = model1OptVal P testCap := by
  obtain ⟨⟨xt, hxt, heq⟩, hle⟩ := model1OptVal_mem_and_le P testCap hfeas
  have hxtf := mem_model1FeasibleSet.mp hxt
  obtain ⟨z₀, hz₀⟩ := exists_decodeModel1_of_isBinarySchedule
    (isModel1Feasible_iff.mp hxtf).1.isBinarySchedule (isModel1Feasible_iff.mp hxtf).2.1
  have hz₀c := (isConstraintFeasible_model1Constraint_iff P testCap z₀).mpr (hz₀.symm ▸ hxtf)
  rw [model1PenalizedFitness_def, GeneticAlgorithm.isMinOn_univ_penalizedFitness_iff ⟨z₀, hz₀c⟩
      (fun w ↦ (model1Objective_decodeModel1_bounds hD hn hG hq0 hq0_lt w).1)
      (fun w _ ↦ (model1Objective_decodeModel1_bounds hD hn hG hq0 hq0_lt w).2),
    isConstraintFeasible_model1Constraint_iff, isMinOn_iff]
  exact and_congr_right fun hzf ↦ ⟨fun hm ↦ le_antisymm
    ((hm z₀ hz₀c).trans_eq (hz₀.symm ▸ heq)) (hle _ (mem_model1FeasibleSet.mpr hzf)),
    fun h w hw ↦ h.trans_le (hle _ (mem_model1FeasibleSet.mpr
      ((isConstraintFeasible_model1Constraint_iff P testCap w).mp hw)))⟩
/-- **Exact global constrained-minimizer equivalence for Model 2** on `Set.univ`. -/
theorem isMinOn_univ_model2PenalizedFitness_iff {P : SchedulingProblem D n} {prTest : ℝ}
    (hD : 0 < D) (hn : 0 < n) (hG : P.graph.IsProbBounded)
    (hq0 : IsUnitVec P.initRisk) (hq0_lt : ∀ i, P.initRisk i < 1)
    (hp0 : 0 ≤ prTest) (hp1 : prTest ≤ 1) (hfeas : (model2FeasibleSet P).Nonempty)
    (z : Fin (D * n) → Bool) : IsMinOn (model2PenalizedFitness P prTest) Set.univ z ↔
      IsModel2Feasible P (decodeModel2 z) ∧
        model2Objective P prTest (decodeModel2 z) = model2OptVal P prTest := by
  obtain ⟨⟨x₀, hx₀, heq⟩, hle⟩ := model2OptVal_mem_and_le P prTest hfeas
  have hx₀f := mem_model2FeasibleSet.mp hx₀
  obtain ⟨z₀, hz₀⟩ := exists_decodeModel2_of_isBinarySchedule
    (isModel2Feasible_iff.mp hx₀f).isBinarySchedule
  have hz₀c := (isConstraintFeasible_model2Constraint_iff P z₀).mpr (hz₀.symm ▸ hx₀f)
  rw [model2PenalizedFitness_def, GeneticAlgorithm.isMinOn_univ_penalizedFitness_iff ⟨z₀, hz₀c⟩
      (fun w ↦ (model2Objective_decodeModel2_bounds hD hn hG hq0 hq0_lt hp0 hp1 w).1)
      (fun w _ ↦ (model2Objective_decodeModel2_bounds hD hn hG hq0 hq0_lt hp0 hp1 w).2),
    isConstraintFeasible_model2Constraint_iff, isMinOn_iff]
  exact and_congr_right fun hzf ↦ ⟨fun hm ↦ le_antisymm
    ((hm z₀ hz₀c).trans_eq (hz₀.symm ▸ heq)) (hle _ (mem_model2FeasibleSet.mpr hzf)),
    fun h w hw ↦ h.trans_le (hle _ (mem_model2FeasibleSet.mpr
      ((isConstraintFeasible_model2Constraint_iff P w).mp hw)))⟩
end SeparationAndMinimization

/-! #### Canonical tournament-crossover-swap operator and elitist GA trajectories -/

section ElitistDynamics
/-- Canonical single-offspring GA variation pipeline combining tournament selection on two parent
brackets `B₁` and `B₂`, single-point crossover at cut `c`, and swap mutation at `(m₁, m₂)`. -/
noncomputable def canonicalOffspringOp {ι : Type*} [LinearOrder ι] {L : ℕ} {α : Type*}
    (fit : (Fin L → α) → ℝ) (pop : ι → (Fin L → α))
    (B₁ : Finset ι) (hB₁ : B₁.Nonempty) (B₂ : Finset ι) (hB₂ : B₂.Nonempty)
    (c : ℕ) (m₁ m₂ : Fin L) : Fin L → α :=
  GeneticAlgorithm.swapMutate m₁ m₂ (GeneticAlgorithm.crossoverLeft c
    (GeneticAlgorithm.tournamentSelect fit pop B₁ hB₁)
    (GeneticAlgorithm.tournamentSelect fit pop B₂ hB₂))
/-- Definitional expansion of `canonicalOffspringOp`. -/
theorem canonicalOffspringOp_def {ι : Type*} [LinearOrder ι] {L : ℕ} {α : Type*}
    (fit : (Fin L → α) → ℝ) (pop : ι → (Fin L → α))
    (B₁ : Finset ι) (hB₁ : B₁.Nonempty) (B₂ : Finset ι) (hB₂ : B₂.Nonempty)
    (c : ℕ) (m₁ m₂ : Fin L) :
    canonicalOffspringOp fit pop B₁ hB₁ B₂ hB₂ c m₁ m₂ = GeneticAlgorithm.swapMutate m₁ m₂
      (GeneticAlgorithm.crossoverLeft c (GeneticAlgorithm.tournamentSelect fit pop B₁ hB₁)
        (GeneticAlgorithm.tournamentSelect fit pop B₂ hB₂)) := rfl
/-- Strictly increasing post-composition of fitness leaves `canonicalOffspringOp` unchanged. -/
theorem canonicalOffspringOp_comp_strictMono {ι : Type*} [LinearOrder ι] {L : ℕ} {α : Type*}
    {φ : ℝ → ℝ} (hφ : StrictMono φ) (fit : (Fin L → α) → ℝ) (pop : ι → (Fin L → α))
    (B₁ : Finset ι) (hB₁ : B₁.Nonempty) (B₂ : Finset ι) (hB₂ : B₂.Nonempty)
    (c : ℕ) (m₁ m₂ : Fin L) : canonicalOffspringOp (φ ∘ fit) pop B₁ hB₁ B₂ hB₂ c m₁ m₂ =
      canonicalOffspringOp fit pop B₁ hB₁ B₂ hB₂ c m₁ m₂ := by
  simp only [canonicalOffspringOp_def, GeneticAlgorithm.tournamentSelect_comp_strictMono hφ]
/-- On a consensus population `fun _ ↦ z` with `m₁ = m₂`, `canonicalOffspringOp` returns `z`. -/
@[simp] theorem canonicalOffspringOp_const_self {ι : Type*} [LinearOrder ι] {L : ℕ} {α : Type*}
    (fit : (Fin L → α) → ℝ) (z : Fin L → α)
    (B₁ : Finset ι) (hB₁ : B₁.Nonempty) (B₂ : Finset ι) (hB₂ : B₂.Nonempty) (c : ℕ) (m : Fin L) :
    canonicalOffspringOp fit (fun _ ↦ z) B₁ hB₁ B₂ hB₂ c m m = z := by
  simp [canonicalOffspringOp_def, GeneticAlgorithm.tournamentSelect_def]

variable {D n p : ℕ}
local notation "Pop1" => Fin (p + 1) → (Fin (2 * D * n) → Bool)
local notation "Pop2" => Fin (p + 1) → (Fin (D * n) → Bool)
local notation "best1" P:arg tc:arg pop:arg =>
  pop (GeneticAlgorithm.bestPopIdx (model1PenalizedFitness P tc) pop)
local notation "best2" P:arg pr:arg pop:arg =>
  pop (GeneticAlgorithm.bestPopIdx (model2PenalizedFitness P pr) pop)
/-- Elitist GA generational trajectory for Model 1 under `model1PenalizedFitness P testCap`. -/
noncomputable def model1GaTrajectory (P : SchedulingProblem D n) (testCap : Fin n → ℕ)
    (initPop : Pop1) (offspringGen : ℕ → Pop1 → Pop1) : ℕ → Pop1 :=
  GeneticAlgorithm.gaTrajectory (model1PenalizedFitness P testCap) initPop offspringGen
/-- Definitional expansion of `model1GaTrajectory`. -/
theorem model1GaTrajectory_def (P : SchedulingProblem D n) (testCap : Fin n → ℕ)
    (initPop : Pop1) (offspringGen : ℕ → Pop1 → Pop1) : model1GaTrajectory P testCap initPop
      offspringGen = GeneticAlgorithm.gaTrajectory (model1PenalizedFitness P testCap)
        initPop offspringGen := rfl
/-- Generation `0` of `model1GaTrajectory` equals `initPop`. -/
@[simp, grind =] theorem model1GaTrajectory_zero (P : SchedulingProblem D n) (testCap : Fin n → ℕ)
    (initPop : Pop1) (offspringGen : ℕ → Pop1 → Pop1) :
    model1GaTrajectory P testCap initPop offspringGen 0 = initPop := rfl
/-- Elitist GA generational trajectory for Model 2 under `model2PenalizedFitness P prTest`. -/
noncomputable def model2GaTrajectory (P : SchedulingProblem D n) (prTest : ℝ)
    (initPop : Pop2) (offspringGen : ℕ → Pop2 → Pop2) : ℕ → Pop2 :=
  GeneticAlgorithm.gaTrajectory (model2PenalizedFitness P prTest) initPop offspringGen
/-- Definitional expansion of `model2GaTrajectory`. -/
theorem model2GaTrajectory_def (P : SchedulingProblem D n) (prTest : ℝ)
    (initPop : Pop2) (offspringGen : ℕ → Pop2 → Pop2) : model2GaTrajectory P prTest initPop
      offspringGen = GeneticAlgorithm.gaTrajectory (model2PenalizedFitness P prTest)
        initPop offspringGen := rfl
/-- Generation `0` of `model2GaTrajectory` equals `initPop`. -/
@[simp, grind =] theorem model2GaTrajectory_zero (P : SchedulingProblem D n) (prTest : ℝ)
    (initPop : Pop2) (offspringGen : ℕ → Pop2 → Pop2) :
    model2GaTrajectory P prTest initPop offspringGen 0 = initPop := rfl
/-- `bestPopVal` is antitone across generations along `model1GaTrajectory`. -/
theorem antitone_bestPopVal_model1GaTrajectory (P : SchedulingProblem D n) (testCap : Fin n → ℕ)
    (initPop : Pop1) (offspringGen : ℕ → Pop1 → Pop1) :
    Antitone (fun k ↦ GeneticAlgorithm.bestPopVal (model1PenalizedFitness P testCap)
      (model1GaTrajectory P testCap initPop offspringGen k)) :=
  GeneticAlgorithm.antitone_bestPopVal_gaTrajectory
    (model1PenalizedFitness P testCap) initPop offspringGen
/-- `bestPopVal` is antitone across generations along `model2GaTrajectory`. -/
theorem antitone_bestPopVal_model2GaTrajectory (P : SchedulingProblem D n) (prTest : ℝ)
    (initPop : Pop2) (offspringGen : ℕ → Pop2 → Pop2) :
    Antitone (fun k ↦ GeneticAlgorithm.bestPopVal (model2PenalizedFitness P prTest)
      (model2GaTrajectory P prTest initPop offspringGen k)) :=
  GeneticAlgorithm.antitone_bestPopVal_gaTrajectory
    (model2PenalizedFitness P prTest) initPop offspringGen
/-- Feasibility persistence along `model1GaTrajectory` from generation `k₀` onward. -/
theorem isModel1Feasible_bestPopIdx_model1GaTrajectory {P : SchedulingProblem D n}
    {testCap : Fin n → ℕ} (hD : 0 < D) (hn : 0 < n) (hG : P.graph.IsProbBounded)
    (hq0 : IsUnitVec P.initRisk) (hq0_lt : ∀ i, P.initRisk i < 1)
    (initPop : Pop1) (offspringGen : ℕ → Pop1 → Pop1) {k₀ k : ℕ}
    (hfeas₀ : ∃ j, IsModel1Feasible P testCap
      (decodeModel1 (model1GaTrajectory P testCap initPop offspringGen k₀ j))) (hk : k₀ ≤ k) :
    IsModel1Feasible P testCap
      (decodeModel1 (best1 P testCap (model1GaTrajectory P testCap initPop offspringGen k))) := by
  obtain ⟨j₀, hj₀⟩ := hfeas₀; rw [model1GaTrajectory_def, model1PenalizedFitness_def] at hj₀ ⊢
  exact (isConstraintFeasible_model1Constraint_iff P testCap _).mp
    (GeneticAlgorithm.isConstraintFeasible_bestPopIdx_gaTrajectory
      (f := fun z ↦ model1Objective P (decodeModel1 z))
      (fun z ↦ (model1Objective_decodeModel1_bounds hD hn hG hq0 hq0_lt z).1)
      (fun z _ ↦ (model1Objective_decodeModel1_bounds hD hn hG hq0 hq0_lt z).2)
      initPop offspringGen ⟨j₀, (isConstraintFeasible_model1Constraint_iff P testCap _).mpr hj₀⟩ hk)
/-- Feasibility persistence along `model2GaTrajectory` from generation `k₀` onward. -/
theorem isModel2Feasible_bestPopIdx_model2GaTrajectory {P : SchedulingProblem D n} {prTest : ℝ}
    (hD : 0 < D) (hn : 0 < n) (hG : P.graph.IsProbBounded)
    (hq0 : IsUnitVec P.initRisk) (hq0_lt : ∀ i, P.initRisk i < 1)
    (hp0 : 0 ≤ prTest) (hp1 : prTest ≤ 1) (initPop : Pop2) (offspringGen : ℕ → Pop2 → Pop2)
    {k₀ k : ℕ} (hfeas₀ : ∃ j, IsModel2Feasible P
      (decodeModel2 (model2GaTrajectory P prTest initPop offspringGen k₀ j))) (hk : k₀ ≤ k) :
    IsModel2Feasible P
      (decodeModel2 (best2 P prTest (model2GaTrajectory P prTest initPop offspringGen k))) := by
  obtain ⟨j₀, hj₀⟩ := hfeas₀; rw [model2GaTrajectory_def, model2PenalizedFitness_def] at hj₀ ⊢
  exact (isConstraintFeasible_model2Constraint_iff P _).mp
    (GeneticAlgorithm.isConstraintFeasible_bestPopIdx_gaTrajectory
      (f := fun z ↦ model2Objective P prTest (decodeModel2 z))
      (fun z ↦ (model2Objective_decodeModel2_bounds hD hn hG hq0 hq0_lt hp0 hp1 z).1)
      (fun z _ ↦ (model2Objective_decodeModel2_bounds hD hn hG hq0 hq0_lt hp0 hp1 z).2)
      initPop offspringGen ⟨j₀, (isConstraintFeasible_model2Constraint_iff P _).mpr hj₀⟩ hk)
/-- Monotonic descent of `model1Objective` along `bestPopIdx` from generation `k₀` onward. -/
theorem model1Objective_bestPopIdx_antitone_from {P : SchedulingProblem D n} {testCap : Fin n → ℕ}
    (hD : 0 < D) (hn : 0 < n) (hG : P.graph.IsProbBounded)
    (hq0 : IsUnitVec P.initRisk) (hq0_lt : ∀ i, P.initRisk i < 1)
    (initPop : Pop1) (offspringGen : ℕ → Pop1 → Pop1) {k₀ k₁ k₂ : ℕ}
    (hfeas₀ : ∃ j, IsModel1Feasible P testCap
      (decodeModel1 (model1GaTrajectory P testCap initPop offspringGen k₀ j)))
    (hk₁ : k₀ ≤ k₁) (hk₁₂ : k₁ ≤ k₂) :
    model1Objective P
        (decodeModel1 (best1 P testCap (model1GaTrajectory P testCap initPop offspringGen k₂))) ≤
      model1Objective P (decodeModel1
        (best1 P testCap (model1GaTrajectory P testCap initPop offspringGen k₁))) := by
  obtain ⟨j₀, hj₀⟩ := hfeas₀; rw [model1GaTrajectory_def, model1PenalizedFitness_def] at hj₀ ⊢
  exact GeneticAlgorithm.f_bestPopIdx_gaTrajectory_antitone_from
    (f := fun z ↦ model1Objective P (decodeModel1 z))
    (fun z ↦ (model1Objective_decodeModel1_bounds hD hn hG hq0 hq0_lt z).1)
    (fun z _ ↦ (model1Objective_decodeModel1_bounds hD hn hG hq0 hq0_lt z).2)
    initPop offspringGen ⟨j₀, (isConstraintFeasible_model1Constraint_iff P testCap _).mpr hj₀⟩
    hk₁ hk₁₂
/-- Monotonic descent of `model2Objective` along `bestPopIdx` from generation `k₀` onward. -/
theorem model2Objective_bestPopIdx_antitone_from {P : SchedulingProblem D n} {prTest : ℝ}
    (hD : 0 < D) (hn : 0 < n) (hG : P.graph.IsProbBounded)
    (hq0 : IsUnitVec P.initRisk) (hq0_lt : ∀ i, P.initRisk i < 1)
    (hp0 : 0 ≤ prTest) (hp1 : prTest ≤ 1) (initPop : Pop2) (offspringGen : ℕ → Pop2 → Pop2)
    {k₀ k₁ k₂ : ℕ} (hfeas₀ : ∃ j, IsModel2Feasible P
      (decodeModel2 (model2GaTrajectory P prTest initPop offspringGen k₀ j)))
    (hk₁ : k₀ ≤ k₁) (hk₁₂ : k₁ ≤ k₂) :
    model2Objective P prTest
        (decodeModel2 (best2 P prTest (model2GaTrajectory P prTest initPop offspringGen k₂))) ≤
      model2Objective P prTest
        (decodeModel2 (best2 P prTest (model2GaTrajectory P prTest initPop offspringGen k₁))) := by
  obtain ⟨j₀, hj₀⟩ := hfeas₀; rw [model2GaTrajectory_def, model2PenalizedFitness_def] at hj₀ ⊢
  exact GeneticAlgorithm.f_bestPopIdx_gaTrajectory_antitone_from
    (f := fun z ↦ model2Objective P prTest (decodeModel2 z))
    (fun z ↦ (model2Objective_decodeModel2_bounds hD hn hG hq0 hq0_lt hp0 hp1 z).1)
    (fun z _ ↦ (model2Objective_decodeModel2_bounds hD hn hG hq0 hq0_lt hp0 hp1 z).2)
    initPop offspringGen ⟨j₀, (isConstraintFeasible_model2Constraint_iff P _).mpr hj₀⟩ hk₁ hk₁₂
end ElitistDynamics

/-! #### Unit-boundary sharpness (`∀ i, P.initRisk i < 1` cannot be omitted) -/

/-- Admissible two-employee workplace graph on the unit boundary (`p_{01} = 1`, `β = 1`, `FN = 0`,
`br = 1`). -/
noncomputable def unitBoundaryGraph : WorkplaceGraph 2 where
  contactProb := fun i j ↦ if i = j then 0 else 1
  transProb := 1
  falseNeg := 0
  bgRisk := 1
/-- Contact probability evaluation for `unitBoundaryGraph`. -/
theorem unitBoundaryGraph_contactProb (i j : Fin 2) :
    unitBoundaryGraph.contactProb i j = if i = j then 0 else 1 := rfl
/-- Per-contact transmission probability `1` in `unitBoundaryGraph`. -/
@[simp, grind =] theorem unitBoundaryGraph_transProb (i : Fin 2) :
    unitBoundaryGraph.transProb i = 1 := rfl
/-- Zero false-negative probability in `unitBoundaryGraph`. -/
@[simp, grind =] theorem unitBoundaryGraph_falseNeg : unitBoundaryGraph.falseNeg = 0 := rfl
/-- Unit background infection risk `1` in `unitBoundaryGraph`. -/
@[simp, grind =] theorem unitBoundaryGraph_bgRisk : unitBoundaryGraph.bgRisk = 1 := rfl
/-- Single-day two-employee scheduling problem on `unitBoundaryGraph` requiring both on-site. -/
noncomputable def unitBoundaryProblem : SchedulingProblem 1 2 :=
  SchedulingProblem.ofScaledInit unitBoundaryGraph [⟨Finset.univ, 2⟩] [] 0
/-- Definitional expansion of `unitBoundaryProblem`. -/
theorem unitBoundaryProblem_def : unitBoundaryProblem =
    SchedulingProblem.ofScaledInit unitBoundaryGraph [⟨Finset.univ, 2⟩] [] 0 := rfl
/-- `unitBoundaryProblem.graph` satisfies every admissibility condition of `WorkplaceGraph`. -/
theorem unitBoundaryProblem_graph_isAdmissible : unitBoundaryProblem.graph.IsAdmissible := by
  rw [unitBoundaryProblem_def, SchedulingProblem.ofScaledInit_graph,
    WorkplaceGraph.isAdmissible_iff]
  refine ⟨fun i j ↦ ?_, fun i ↦ by simp [unitBoundaryGraph_contactProb],
    fun i j ↦ by simp only [unitBoundaryGraph_contactProb, eq_comm],
    fun _ ↦ by norm_num, by norm_num, by norm_num⟩
  rw [unitBoundaryGraph_contactProb]; split_ifs <;> norm_num
/-- `unitBoundaryProblem.initRisk` lies in `[0, 1]^2` (attaining the upper boundary `1`). -/
theorem isUnitVec_unitBoundaryProblem_initRisk : IsUnitVec unitBoundaryProblem.initRisk :=
  isUnitVec_scaledInitRisk unitBoundaryProblem_graph_isAdmissible.isProbBounded
private lemma isModel2Feasible_one_unitBoundaryProblem :
    IsModel2Feasible unitBoundaryProblem (1 : Fin 1 → Fin 2 → ℝ) := by
  rw [isModel2Feasible_iff, unitBoundaryProblem_def, SchedulingProblem.isFeasiblePresence_iff]
  refine ⟨isBinarySchedule_one 1 2, ?_, ?_, (isBinarySchedule_one 1 2).meetsMinPresence_zero⟩
  · intro r hr; simp only [SchedulingProblem.ofScaledInit_tasks, List.mem_singleton] at hr; subst hr
    exact meetsTaskRequirement_iff.mpr fun _ ↦ by norm_num [Fin.sum_univ_two]
  · intro l hl; simp only [SchedulingProblem.ofScaledInit_rooms, List.not_mem_nil] at hl
/-- `model2FeasibleSet unitBoundaryProblem` is nonempty (witnessed by `x = 1`). -/
theorem model2FeasibleSet_unitBoundaryProblem_nonempty :
    (model2FeasibleSet unitBoundaryProblem).Nonempty :=
  ⟨1, mem_model2FeasibleSet.mpr isModel2Feasible_one_unitBoundaryProblem⟩
private lemma eval_unitBoundary_one_presence (t : Fin 1 → Fin 2 → ℝ) :
    model1Objective unitBoundaryProblem (1, t) = 1 - t 0 0 * t 0 1 := by
  have herase0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  have herase1 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
  rw [model1Objective_apply, unitBoundaryProblem_def, SchedulingProblem.ofScaledInit_graph,
    SchedulingProblem.ofScaledInit_initRisk, scheduledObjective_def, expectedInfectionObjective_def,
    Fin.sum_univ_one, Fin.sum_univ_two, scheduledTrajectory_succ, Fin.castSucc_zero,
    scheduledTrajectory_zero, scheduledUpdateStep_apply, scheduledUpdateStep_apply,
    contactGraphUpdate_apply, contactGraphUpdate_apply, herase0, herase1, Finset.prod_singleton,
    Finset.prod_singleton]
  simp only [applyScheduledTest_apply, scaledInitRisk_apply, unitBoundaryGraph_contactProb,
    unitBoundaryGraph_transProb, unitBoundaryGraph_falseNeg, unitBoundaryGraph_bgRisk, Pi.one_apply]
  norm_num; ring
private lemma model1Objective_unitBoundaryProblem_eq_one_of_feasible
    {xt : (Fin 1 → Fin 2 → ℝ) × (Fin 1 → Fin 2 → ℝ)}
    (hxt : IsModel1Feasible unitBoundaryProblem ![0, 1] xt) :
    model1Objective unitBoundaryProblem xt = 1 := by
  obtain ⟨hx_feas, ht_bin, ht_cap⟩ := isModel1Feasible_iff.mp hxt
  obtain ⟨hx_bin, htasks, _, _⟩ := SchedulingProblem.isFeasiblePresence_iff.mp hx_feas
  have htask0 : (2 : ℝ) ≤ xt.1 0 0 + xt.1 0 1 := by
    simpa [Fin.sum_univ_two] using
      meetsTaskRequirement_iff.mp (htasks ⟨Finset.univ, 2⟩ (by simp [unitBoundaryProblem_def])) 0
  have hx1 : xt.1 = 1 := by
    ext d i; rw [Fin.eq_zero d]
    match i with
    | 0 | 1 => simp only [Pi.one_apply]; linarith [hx_bin.le_one 0 0, hx_bin.le_one 0 1]
  have ht00 : xt.2 0 0 = 0 := by
    have hc0 := meetsTestCapacity_iff.mp ht_cap 0
    simp only [Fin.sum_univ_one, Matrix.cons_val_zero, Nat.cast_zero] at hc0
    linarith [ht_bin.nonneg 0 0]
  rw [show xt = (xt.1, xt.2) from rfl, hx1, eval_unitBoundary_one_presence, ht00]; norm_num
/-- Under testing capacities `![0, 1]`, `model1OptVal unitBoundaryProblem ![0, 1] = 1`. -/
theorem model1OptVal_unitBoundaryProblem : model1OptVal unitBoundaryProblem ![0, 1] = 1 := by
  obtain ⟨⟨xt, hxt, hxt_eq⟩, _⟩ := model1OptVal_mem_and_le unitBoundaryProblem ![0, 1]
    model2FeasibleSet_unitBoundaryProblem_nonempty
  exact hxt_eq ▸ model1Objective_unitBoundaryProblem_eq_one_of_feasible
    (mem_model1FeasibleSet.mp hxt)
/-- All-true chromosome `fun _ ↦ true` (`x = ![1, 1], t = ![1, 1]`) for `unitBoundaryProblem`. -/
def unitBoundaryInfeasChrom : Fin (2 * 1 * 2) → Bool := fun _ ↦ true
/-- `decodeModel1 unitBoundaryInfeasChrom` equals `(1, 1)`. -/
@[simp, grind =] theorem decodeModel1_unitBoundaryInfeasChrom :
    decodeModel1 unitBoundaryInfeasChrom = (1, 1) := by
  refine Prod.ext (funext fun d ↦ funext fun i ↦ ?_) (funext fun d ↦ funext fun i ↦ ?_) <;>
    simp [unitBoundaryInfeasChrom]
/-- `unitBoundaryInfeasChrom` violates `IsModel1Feasible unitBoundaryProblem ![0, 1]`. -/
theorem not_isModel1Feasible_unitBoundaryInfeasChrom :
    ¬ IsModel1Feasible unitBoundaryProblem ![0, 1] (decodeModel1 unitBoundaryInfeasChrom) := by
  rw [decodeModel1_unitBoundaryInfeasChrom, isModel1Feasible_iff]
  rintro ⟨_, _, hcap⟩; have hc0 := meetsTestCapacity_iff.mp hcap 0
  norm_num [Fin.sum_univ_one] at hc0
/-- `unitBoundaryInfeasChrom` incurs `1` constraint violation under `testCap = ![0, 1]`. -/
theorem model1ViolationCount_unitBoundaryInfeasChrom :
    model1ViolationCount unitBoundaryProblem ![0, 1] unitBoundaryInfeasChrom = 1 := by
  rw [model1ViolationCount_eq_add]
  have hpres_eq : decodeModel2 (model1PresenceChrom unitBoundaryInfeasChrom) = 1 := by
    ext d i; simp [unitBoundaryInfeasChrom]
  have hpres0 := (model2ViolationCount_eq_zero_iff unitBoundaryProblem _).mpr
    (hpres_eq ▸ isModel2Feasible_one_unitBoundaryProblem)
  rw [hpres0, zero_add, Finset.card_filter, Fin.sum_univ_two]
  simp only [decodeModel1_unitBoundaryInfeasChrom, Fin.sum_univ_one, Pi.one_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Nat.cast_zero, Nat.cast_one]
  norm_num
/-- On `unitBoundaryInfeasChrom`, `model1PenalizedFitness` equals `0 + 1 = 1`. -/
theorem model1PenalizedFitness_unitBoundaryInfeasChrom :
    model1PenalizedFitness unitBoundaryProblem ![0, 1] unitBoundaryInfeasChrom = 1 := by
  rw [model1PenalizedFitness_apply, model1ViolationCount_unitBoundaryInfeasChrom,
    decodeModel1_unitBoundaryInfeasChrom, eval_unitBoundary_one_presence]; norm_num
/-- **Sharpness of `∀ i, P.initRisk i < 1`**: on `unitBoundaryProblem` with `testCap = ![0, 1]`, the
infeasible chromosome `unitBoundaryInfeasChrom` globally minimizes `model1PenalizedFitness`. -/
theorem isMinOn_univ_unitBoundaryInfeasChrom :
    IsMinOn (model1PenalizedFitness unitBoundaryProblem ![0, 1]) Set.univ
      unitBoundaryInfeasChrom := by
  rw [isMinOn_iff]; intro z _; rw [model1PenalizedFitness_unitBoundaryInfeasChrom]
  by_cases hz : IsModel1Feasible unitBoundaryProblem ![0, 1] (decodeModel1 z)
  · rw [model1PenalizedFitness_of_feasible hz,
      model1Objective_unitBoundaryProblem_eq_one_of_feasible hz]
  · have hc : ¬ GeneticAlgorithm.IsConstraintFeasible
        (model1Constraint unitBoundaryProblem ![0, 1]) z :=
      fun h ↦ hz ((isConstraintFeasible_model1Constraint_iff unitBoundaryProblem ![0, 1] z).mp h)
    have hnonneg := (model1Objective_decodeModel1_mem_Icc (by decide) (by decide)
      unitBoundaryProblem_graph_isAdmissible.isProbBounded isUnitVec_unitBoundaryProblem_initRisk
      z).1
    rw [model1PenalizedFitness_def]
    linarith [GeneticAlgorithm.add_one_le_penalizedFitness_of_not_isConstraintFeasible
      (f := fun w ↦ model1Objective unitBoundaryProblem (decodeModel1 w)) hc]

/-- Unconditional non-degenerate positive joint-hypothesis witness on `twoDayProblem` (`D = 2 > 0`,
`n = 2 > 0`, `twoDayProblem.graph.IsAdmissible`, `IsUnitVec twoDayProblem.initRisk`,
`∀ i, twoDayProblem.initRisk i < 1`, and `(model2FeasibleSet twoDayProblem).Nonempty`),
instantiating the `< 1` penalized-fitness feasibility detectors and global constrained-minimizer
equivalences for Model 1 (`testCap = fun _ ↦ 1`) and Model 2 (`prTest = 1 / 2`). -/
theorem twoDayProblem_ga_separation_witness :
    twoDayProblem.graph.IsAdmissible ∧
    IsUnitVec twoDayProblem.initRisk ∧
    (∀ i, twoDayProblem.initRisk i < 1) ∧
    (model2FeasibleSet twoDayProblem).Nonempty ∧
    (∀ z : Fin (2 * 2 * 2) → Bool,
      model1PenalizedFitness twoDayProblem (fun _ ↦ 1) z < 1 ↔
        IsModel1Feasible twoDayProblem (fun _ ↦ 1) (decodeModel1 z)) ∧
    (∀ z : Fin (2 * 2) → Bool,
      model2PenalizedFitness twoDayProblem (1 / 2) z < 1 ↔
        IsModel2Feasible twoDayProblem (decodeModel2 z)) ∧
    (∀ z : Fin (2 * 2 * 2) → Bool,
      IsMinOn (model1PenalizedFitness twoDayProblem (fun _ ↦ 1)) Set.univ z ↔
        IsModel1Feasible twoDayProblem (fun _ ↦ 1) (decodeModel1 z) ∧
          model1Objective twoDayProblem (decodeModel1 z) =
            model1OptVal twoDayProblem (fun _ ↦ 1)) ∧
    (∀ z : Fin (2 * 2) → Bool,
      IsMinOn (model2PenalizedFitness twoDayProblem (1 / 2)) Set.univ z ↔
        IsModel2Feasible twoDayProblem (decodeModel2 z) ∧
          model2Objective twoDayProblem (1 / 2) (decodeModel2 z) =
            model2OptVal twoDayProblem (1 / 2)) := by
  have hG : twoDayProblem.graph.IsAdmissible := by
    rw [twoDayProblem_def, SchedulingProblem.ofScaledInit_graph]; exact erratum1Graph_isAdmissible
  have hq0 : IsUnitVec twoDayProblem.initRisk := by
    rw [twoDayProblem_def, SchedulingProblem.ofScaledInit_initRisk]
    exact isUnitVec_scaledInitRisk erratum1Graph_isAdmissible.isProbBounded
  have hq0_lt : ∀ i, twoDayProblem.initRisk i < 1 := fun i ↦ by
    simp only [twoDayProblem_def, SchedulingProblem.ofScaledInit_initRisk, scaledInitRisk_apply,
      erratum1Graph_transProb, erratum1Graph_bgRisk]
    norm_num
  have hfeas : (model2FeasibleSet twoDayProblem).Nonempty := by
    refine ⟨1, ?_⟩
    rw [mem_model2FeasibleSet, isModel2Feasible_iff, twoDayProblem_def,
      SchedulingProblem.isFeasiblePresence_iff]
    refine ⟨isBinarySchedule_one 2 2, ?_, ?_, fun _ ↦ by norm_num [Fin.sum_univ_two]⟩
    · intro r hr; simp only [SchedulingProblem.ofScaledInit_tasks, List.mem_singleton] at hr
      subst hr; intro d; norm_num [Fin.sum_univ_two]
    · intro l hl; simp only [SchedulingProblem.ofScaledInit_rooms, List.mem_singleton] at hl
      subst hl; intro d; norm_num [Fin.sum_univ_two]
  exact ⟨hG, hq0, hq0_lt, hfeas,
    model1PenalizedFitness_lt_one_iff (by decide) (by decide) hG.isProbBounded hq0 hq0_lt,
    model2PenalizedFitness_lt_one_iff (by decide) (by decide) hG.isProbBounded hq0 hq0_lt
      (by norm_num) (by norm_num),
    isMinOn_univ_model1PenalizedFitness_iff (by decide) (by decide) hG.isProbBounded hq0 hq0_lt
      hfeas,
    isMinOn_univ_model2PenalizedFitness_iff (by decide) (by decide) hG.isProbBounded hq0 hq0_lt
      (by norm_num) (by norm_num) hfeas⟩

/-! ### 4. Evaluation complexity accounting and Subsection 5.4 GA hyperparameter schedules -/

section ComplexityAndHyperparameters
/-- Per-chromosome evaluation operation scale `n * D * M` (Section 4, `O(n * D * M)`). -/
def chromosomeEvalOps (n D M : ℕ) : ℕ := n * D * M
/-- Definitional formula for `chromosomeEvalOps`. -/
theorem chromosomeEvalOps_def (n D M : ℕ) : chromosomeEvalOps n D M = n * D * M := rfl
/-- Total evaluation operation scale `p * g * n * D * M` of a GA run (Section 4). -/
def gaRunEvalOps (p g n D M : ℕ) : ℕ := p * g * chromosomeEvalOps n D M
/-- Definitional formula for `gaRunEvalOps`. -/
theorem gaRunEvalOps_def (p g n D M : ℕ) :
    gaRunEvalOps p g n D M = p * g * chromosomeEvalOps n D M := rfl
/-- Expanded product form `gaRunEvalOps p g n D M = p * g * n * D * M`. -/
theorem gaRunEvalOps_eq_mul (p g n D M : ℕ) : gaRunEvalOps p g n D M = p * g * n * D * M := by
  rw [gaRunEvalOps_def, chromosomeEvalOps_def]; ring
/-- Multilinear scaling of `gaRunEvalOps` in each parameter `(p, g, n, D, M)`. -/
theorem gaRunEvalOps_multilinear (k p g n D M : ℕ) :
    gaRunEvalOps (k * p) g n D M = k * gaRunEvalOps p g n D M ∧
    gaRunEvalOps p (k * g) n D M = k * gaRunEvalOps p g n D M ∧
    gaRunEvalOps p g (k * n) D M = k * gaRunEvalOps p g n D M ∧
    gaRunEvalOps p g n (k * D) M = k * gaRunEvalOps p g n D M ∧
    gaRunEvalOps p g n D (k * M) = k * gaRunEvalOps p g n D M := by
  simp only [gaRunEvalOps_eq_mul]; exact ⟨by ring, by ring, by ring, by ring, by ring⟩
/-- Joint monotonicity of `chromosomeEvalOps` in `(n, D, M)`. -/
theorem chromosomeEvalOps_mono {n₁ n₂ D₁ D₂ M₁ M₂ : ℕ}
    (hn : n₁ ≤ n₂) (hD : D₁ ≤ D₂) (hM : M₁ ≤ M₂) :
    chromosomeEvalOps n₁ D₁ M₁ ≤ chromosomeEvalOps n₂ D₂ M₂ :=
  Nat.mul_le_mul (Nat.mul_le_mul hn hD) hM
/-- Joint monotonicity of `gaRunEvalOps` in `(p, g, n, D, M)`. -/
theorem gaRunEvalOps_mono {p₁ p₂ g₁ g₂ n₁ n₂ D₁ D₂ M₁ M₂ : ℕ}
    (hp : p₁ ≤ p₂) (hg : g₁ ≤ g₂) (hn : n₁ ≤ n₂) (hD : D₁ ≤ D₂) (hM : M₁ ≤ M₂) :
    gaRunEvalOps p₁ g₁ n₁ D₁ M₁ ≤ gaRunEvalOps p₂ g₂ n₂ D₂ M₂ :=
  Nat.mul_le_mul (Nat.mul_le_mul hp hg) (chromosomeEvalOps_mono hn hD hM)
/-- Elementary summands and pairwise-contact factors evaluated per Model 2 chromosome. -/
def model2ScheduleEvalTerms {D n : ℕ} (P : SchedulingProblem D n) : ℕ :=
  D * (∑ i : Fin n, ((Finset.univ : Finset (Fin n)).erase i).card) +
    D * (P.tasks.map fun r ↦ r.employees.card).sum +
    D * (P.rooms.map fun l ↦ l.employees.card).sum + n * D
/-- Definitional expansion of `model2ScheduleEvalTerms`. -/
theorem model2ScheduleEvalTerms_def {D n : ℕ} (P : SchedulingProblem D n) :
    model2ScheduleEvalTerms P =
      D * (∑ i : Fin n, ((Finset.univ : Finset (Fin n)).erase i).card) +
        D * (P.tasks.map fun r ↦ r.employees.card).sum +
        D * (P.rooms.map fun l ↦ l.employees.card).sum + n * D := rfl
/-- Elementary summands and pairwise-contact factors evaluated per Model 1 chromosome. -/
def model1ScheduleEvalTerms {D n : ℕ} (P : SchedulingProblem D n) : ℕ :=
  model2ScheduleEvalTerms P + n * D
/-- Definitional expansion of `model1ScheduleEvalTerms`. -/
theorem model1ScheduleEvalTerms_def {D n : ℕ} (P : SchedulingProblem D n) :
    model1ScheduleEvalTerms P = model2ScheduleEvalTerms P + n * D := rfl
private lemma list_sum_finset_card_le {α : Type*} {n : ℕ} (L : List α) (f : α → Finset (Fin n)) :
    (L.map fun a ↦ (f a).card).sum ≤ L.length * n := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have ha : (f a).card ≤ n := (Finset.card_le_univ (f a)).trans_eq (Fintype.card_fin n)
    linarith [Nat.add_le_add ha ih, show n + tl.length * n = (tl.length + 1) * n by ring]
/-- Every Model 1 chromosome evaluation on `P` touches at most `chromosomeEvalOps n D M`
summands whenever `n + P.tasks.length + P.rooms.length + 2 ≤ M`. -/
theorem model1ScheduleEvalTerms_le_chromosomeEvalOps {D n M : ℕ} (P : SchedulingProblem D n)
    (hM : n + P.tasks.length + P.rooms.length + 2 ≤ M) :
    model1ScheduleEvalTerms P ≤ chromosomeEvalOps n D M := by
  have hcontact : ∑ i : Fin n, ((Finset.univ : Finset (Fin n)).erase i).card ≤ n * n :=
    (Finset.sum_le_sum fun i _ ↦ (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)).trans_eq
      (by simp)
  have htasks := list_sum_finset_card_le P.tasks TaskRequirement.employees
  have hrooms := list_sum_finset_card_le P.rooms RoomLimit.employees
  rw [model1ScheduleEvalTerms_def, model2ScheduleEvalTerms_def, chromosomeEvalOps_def]
  calc D * (∑ i : Fin n, ((Finset.univ : Finset (Fin n)).erase i).card) +
        D * (P.tasks.map fun r ↦ r.employees.card).sum +
        D * (P.rooms.map fun l ↦ l.employees.card).sum + n * D + n * D
      ≤ D * (n * n) + D * (P.tasks.length * n) + D * (P.rooms.length * n) + n * D + n * D := by
        gcongr
    _ = n * D * (n + P.tasks.length + P.rooms.length + 2) := by ring
    _ ≤ n * D * M := Nat.mul_le_mul_left (n * D) hM
/-- Every Model 2 chromosome evaluation on `P` touches at most `chromosomeEvalOps n D M` summands
whenever `n + P.tasks.length + P.rooms.length + 2 ≤ M`. -/
theorem model2ScheduleEvalTerms_le_chromosomeEvalOps {D n M : ℕ} (P : SchedulingProblem D n)
    (hM : n + P.tasks.length + P.rooms.length + 2 ≤ M) :
    model2ScheduleEvalTerms P ≤ chromosomeEvalOps n D M :=
  (Nat.le_add_right _ (n * D)).trans (model1ScheduleEvalTerms_le_chromosomeEvalOps P hM)
/-- Total Model 1 chromosome evaluation terms across `p` chromosomes and `g` generations are at
most `gaRunEvalOps p g n D M` whenever `n + P.tasks.length + P.rooms.length + 2 ≤ M`. -/
theorem mul_model1ScheduleEvalTerms_le_gaRunEvalOps {p g D n M : ℕ} (P : SchedulingProblem D n)
    (hM : n + P.tasks.length + P.rooms.length + 2 ≤ M) :
    p * g * model1ScheduleEvalTerms P ≤ gaRunEvalOps p g n D M :=
  Nat.mul_le_mul_left (p * g) (model1ScheduleEvalTerms_le_chromosomeEvalOps P hM)
/-- Total scalar constraint count `Fintype.card (Model1ConstraintIdx P)` is at most
`chromosomeEvalOps n D M` whenever `0 < D`, `0 < n`, and
`n + P.tasks.length + P.rooms.length + 2 ≤ M`. -/
theorem card_model1ConstraintIdx_le_chromosomeEvalOps {D n M : ℕ} (P : SchedulingProblem D n)
    (hD : 0 < D) (hn : 0 < n) (hM : n + P.tasks.length + P.rooms.length + 2 ≤ M) :
    Fintype.card (Model1ConstraintIdx P) ≤ chromosomeEvalOps n D M := by
  rw [card_model1ConstraintIdx, chromosomeEvalOps_def]
  have ht := (one_mul (D * P.tasks.length)).symm.trans_le (Nat.mul_le_mul_right _ hn)
  have hr := (one_mul (D * P.rooms.length)).symm.trans_le (Nat.mul_le_mul_right _ hn)
  have h2n := Nat.mul_le_mul_left 2 ((mul_one n).symm.trans_le (Nat.mul_le_mul_left n hD))
  exact (show D * P.tasks.length + D * P.rooms.length + 2 * n ≤
      n * D * (n + P.tasks.length + P.rooms.length + 2) by nlinarith).trans
    (Nat.mul_le_mul_left (n * D) hM)
/-- Empirical GA population-size schedule `100 + 2 * n` (Subsection 5.4, `line 710`). -/
def paperGaPopSize (n : ℕ) : ℕ := 100 + 2 * n
/-- Definitional formula for `paperGaPopSize`. -/
theorem paperGaPopSize_def (n : ℕ) : paperGaPopSize n = 100 + 2 * n := rfl
/-- Empirical GA maximum-generation schedule `200 + 2 * n` (Subsection 5.4, `line 710`). -/
def paperGaMaxGen (n : ℕ) : ℕ := 200 + 2 * n
/-- Definitional formula for `paperGaMaxGen`. -/
theorem paperGaMaxGen_def (n : ℕ) : paperGaMaxGen n = 200 + 2 * n := rfl
/-- Empirical per-locus GA mutation probability `1 / n` (Subsection 5.4, `line 710`). -/
noncomputable def paperGaMutationProb (n : ℕ) : ℝ := 1 / (n : ℝ)
/-- Definitional formula for `paperGaMutationProb`. -/
theorem paperGaMutationProb_def (n : ℕ) : paperGaMutationProb n = 1 / (n : ℝ) := rfl
/-- `paperGaPopSize n` is always at least `100`. -/
theorem hundred_le_paperGaPopSize (n : ℕ) : 100 ≤ paperGaPopSize n := Nat.le_add_right 100 (2 * n)
/-- `paperGaMaxGen n` exceeds `paperGaPopSize n` by `100` generations for every `n`. -/
theorem paperGaMaxGen_eq_add_hundred (n : ℕ) : paperGaMaxGen n = paperGaPopSize n + 100 := by
  rw [paperGaMaxGen_def, paperGaPopSize_def]; omega
/-- Strict monotonicity of `paperGaPopSize`. -/
theorem strictMono_paperGaPopSize : StrictMono paperGaPopSize :=
  fun _ _ hmn ↦ by rw [paperGaPopSize_def, paperGaPopSize_def]; omega
/-- Strict monotonicity of `paperGaMaxGen`. -/
theorem strictMono_paperGaMaxGen : StrictMono paperGaMaxGen :=
  fun _ _ hmn ↦ by rw [paperGaMaxGen_def, paperGaMaxGen_def]; omega
/-- For every `0 < n`, `paperGaMutationProb n = 1 / n` lies in `(0, 1]`. -/
theorem paperGaMutationProb_mem_Ioc {n : ℕ} (hn : 0 < n) :
    paperGaMutationProb n ∈ Set.Ioc 0 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [Set.mem_Ioc, paperGaMutationProb_def]
  exact ⟨div_pos one_pos hn_pos, div_le_one_of_le₀ (Nat.one_le_cast.mpr hn) hn_pos.le⟩
/-- Strict antitonicity of `paperGaMutationProb` across positive employee counts `0 < m < n`. -/
theorem paperGaMutationProb_lt_of_lt {m n : ℕ} (hm : 0 < m) (hmn : m < n) :
    paperGaMutationProb n < paperGaMutationProb m := by
  rw [paperGaMutationProb_def, paperGaMutationProb_def]
  exact one_div_lt_one_div_of_lt (Nat.cast_pos.mpr hm) (Nat.cast_lt.mpr hmn)
/-- `StrictAntiOn` formulation of `paperGaMutationProb` on `Set.Ioi 0`. -/
theorem strictAntiOn_paperGaMutationProb : StrictAntiOn paperGaMutationProb (Set.Ioi 0) :=
  fun _ hm _ _ hmn ↦ paperGaMutationProb_lt_of_lt hm hmn
/-- Expected mutated loci per Model 2 chromosome of length `D * n` equals `D`. -/
theorem mul_paperGaMutationProb_model2_len (D : ℕ) {n : ℕ} (hn : 0 < n) :
    ((D * n : ℕ) : ℝ) * paperGaMutationProb n = (D : ℝ) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [paperGaMutationProb_def, Nat.cast_mul]; field_simp [hn_ne]
/-- Under `paperGaPopSize` and `paperGaMaxGen`, `gaRunEvalOps` is strictly increasing in `n`
whenever `0 < D` and `0 < M`. -/
theorem strictMono_gaRunEvalOps_paperSchedules {D M : ℕ} (hD : 0 < D) (hM : 0 < M) :
    StrictMono (fun n ↦ gaRunEvalOps (paperGaPopSize n) (paperGaMaxGen n) n D M) := by
  intro m n hmn
  have hp_pos : 0 < paperGaPopSize n := (Nat.zero_lt_succ 99).trans_le (hundred_le_paperGaPopSize n)
  have hg_pos : 0 < paperGaMaxGen n := by rw [paperGaMaxGen_def]; omega
  have h1 : paperGaPopSize m * paperGaMaxGen m * m < paperGaPopSize n * paperGaMaxGen n * n :=
    (Nat.mul_le_mul_right m (Nat.mul_le_mul (strictMono_paperGaPopSize hmn).le
      (strictMono_paperGaMaxGen hmn).le)).trans_lt
      (Nat.mul_lt_mul_of_pos_left hmn (Nat.mul_pos hp_pos hg_pos))
  simpa only [gaRunEvalOps_eq_mul, Nat.mul_assoc] using
    Nat.mul_lt_mul_of_pos_right h1 (Nat.mul_pos hD hM)
end ComplexityAndHyperparameters

end Papers.arxiv_2301_03382

end
