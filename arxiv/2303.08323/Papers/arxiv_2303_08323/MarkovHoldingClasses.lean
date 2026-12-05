module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyyed A. Fatemi, June Zhang, "Estimating
   Parameters of Large CTMP from Single Trajectory with Application to Stochastic Network
   Epidemics Models", arXiv:2303.08323 (v1), https://arxiv.org/abs/2303.08323v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovProcess.MatrixUniformization
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Setoid.Partition

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Holding Classes and Single-Trajectory Parameter Estimation for Finite-State CTMPs

Formalizes Section 3 of Fatemi and Zhang (`arXiv:2303.08323v1`),
covering transition rate matrices (`Matrix.IsMarkovGenerator`), holding-time exit rates
(`Matrix.departureRate`), holding classes, state-space partitioning,
linearly parameterized transition rates, occupation-time and jump-count
estimators, and weighted least-squares /
least-absolute-deviation parameter estimation.

## Main declarations

* `holdingSetoid`, `holdingClass`, `holdingClasses`, `numHoldingClasses`: holding-class
  equivalence relation, equivalence classes, partition of the state space, and class count.
* `numHoldingClasses_eq_card_image_departureRate`, `numHoldingClasses_le_card_image_of_factor`:
  exact characterization of the number of holding classes as the number of distinct departure
  rates, and upper-bound transfer through any sufficient summary statistic.
* `HasLinearHoldingRates`: linear dependence of holding-class departure rates on a parameter
  vector `\theta \in \mathbb{R}^b`.
* `Trajectory`, `stateOccupationTime`, `stateTransitionCount`, `holdingClassOccupationTime`,
  `holdingClassTransitionCount`: piecewise-constant continuous-time trajectory statistics.
* `transitionRateMLE`, `stateHoldingRateMLE`, `stateHoldingRateMLE_eq_sum_transitionRateMLE`,
  `holdingClassRateMLE`, `holdingClassRateUMVUE`: MLE and UMVUE rate estimators.
* `weightedLeastSquaresLoss`, `weightedLeastDeviationLoss`, `IsWLSSolution`,
  `isWLSSolution_iff_sqrt`, `IsLADSolution`, `closedFormWLS`, `observedHoldingClasses`,
  `observedFeatureMatrix`, `observedClassRatesMLE`, `estimateThetaWLS`,
  `estimateThetaWLS_eq_of_exact_rates`: weighted least-squares and least-absolute-deviation
  estimation and Algorithm 1 pipeline.

## Source correspondence

`Network_Process_Estimation_format.tex` (`arXiv:2303.08323v1`):
* , : `diag_eq_neg_sum_offDiag`,
  `abs_diag_eq_departureRate`.
* : `holdingSetoid`, `holdingClass`, `holdingClasses`,
  `numHoldingClasses`, `holdingClasses_isPartition`.
* : `HasLinearHoldingRates`.
* , :
  `transitionRateMLE`, `stateHoldingRateMLE`, `stateHoldingRateMLE_eq_sum_transitionRateMLE`.
* , :
  `holdingClassRateMLE`, `holdingClassRateUMVUE`.
* , , :
  `weightedLeastSquaresLoss`, `weightedLeastDeviationLoss`, `IsWLSSolution`,
  `isWLSSolution_iff_sqrt`, `IsLADSolution`, `closedFormWLS`, `observedHoldingClasses`,
  `card_observedHoldingClasses_le`, `observedFeatureMatrix`, `observedClassRatesMLE`,
  `estimateThetaWLS`, `estimateThetaWLS_eq_of_exact_rates`.

## Formalization Notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2303_08323

/-! ### 1. Transition Rate Matrices and Holding Classes -/

section HoldingClasses

/-- Two Markov states `i, j ∈ D` belong to the same holding class if and only if they have the
same diagonal transition rate `Q i i = Q j j`. -/
def holdingSetoid {D : Type*} (Q : Matrix D D ℝ) : Setoid D where
  r i j := Q i i = Q j j
  iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

@[simp]
theorem holdingSetoid_iff {D : Type*} (Q : Matrix D D ℝ) (i j : D) :
    (holdingSetoid Q).r i j ↔ Q i i = Q j j :=
  Iff.rfl

variable {D : Type*} [Fintype D]

/-- Row-sum identity `q(i, i) = -∑_{j ≠ i} q(i, j)` for a Markov generator. -/
theorem diag_eq_neg_sum_offDiag [DecidableEq D] {Q : Matrix D D ℝ} (hQ : Q.IsMarkovGenerator)
    (i : D) : Q i i = -∑ j ∈ Finset.univ.erase i, Q i j := by
  rw [hQ.diag_eq_neg_departureRate, Matrix.departureRate_def]

/-- The magnitude `|q(i, i)|` of a diagonal entry equals the departure (holding-time) rate
`Matrix.departureRate Q i = ∑_{j ≠ i} q(i, j)`. -/
theorem abs_diag_eq_departureRate [DecidableEq D] {Q : Matrix D D ℝ} (hQ : Q.IsMarkovGenerator)
    (i : D) : |Q i i| = Matrix.departureRate Q i := by
  rw [abs_of_nonpos (hQ.diag_nonpos i), hQ.departureRate_eq_neg_diag]

/-- For a Markov generator `Q`, two states belong to the same holding class if and only if
their departure (holding-time) rates coincide. -/
theorem holdingSetoid_iff_departureRate [DecidableEq D] {Q : Matrix D D ℝ}
    (hQ : Q.IsMarkovGenerator) (i j : D) :
    (holdingSetoid Q).r i j ↔ Matrix.departureRate Q i = Matrix.departureRate Q j := by
  simp only [holdingSetoid_iff, hQ.diag_eq_neg_departureRate, neg_inj]

/-- The holding class `H(i) ⊆ D` of state `i` consists of all states sharing the same diagonal
entry as `i`. -/
noncomputable def holdingClass (Q : Matrix D D ℝ) (i : D) : Finset D := by
  classical
  exact Finset.univ.filter fun j ↦ Q i i = Q j j

@[simp]
theorem mem_holdingClass_iff (Q : Matrix D D ℝ) (i j : D) :
    j ∈ holdingClass Q i ↔ Q i i = Q j j := by
  classical
  simp [holdingClass]

theorem self_mem_holdingClass (Q : Matrix D D ℝ) (i : D) :
    i ∈ holdingClass Q i :=
  (mem_holdingClass_iff Q i i).mpr rfl

/-- Every holding class `holdingClass Q i` is nonempty. -/
theorem holdingClass_nonempty (Q : Matrix D D ℝ) (i : D) :
    (holdingClass Q i).Nonempty :=
  ⟨i, self_mem_holdingClass Q i⟩

/-- Two states generate the same holding class if and only if they have the same diagonal rate. -/
theorem holdingClass_eq_iff (Q : Matrix D D ℝ) (i j : D) :
    holdingClass Q i = holdingClass Q j ↔ Q i i = Q j j := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hi : i ∈ holdingClass Q j := h ▸ self_mem_holdingClass Q i
    exact ((mem_holdingClass_iff Q j i).mp hi).symm
  · ext k
    simp only [mem_holdingClass_iff, h]

/-- The finite set of all holding classes `{H_1, ..., H_K}` partitioning `D`. -/
noncomputable def holdingClasses (Q : Matrix D D ℝ) : Finset (Finset D) := by
  classical
  exact Finset.univ.image (holdingClass Q)

/-- Membership characterization for `holdingClasses Q`. -/
theorem mem_holdingClasses_iff (Q : Matrix D D ℝ) (H : Finset D) :
    H ∈ holdingClasses Q ↔ ∃ i : D, holdingClass Q i = H := by
  classical
  simp [holdingClasses]

/-- Distinct holding classes are pairwise disjoint. -/
theorem pairwiseDisjoint_holdingClasses (Q : Matrix D D ℝ) :
    (holdingClasses Q : Set (Finset D)).PairwiseDisjoint id := by
  intro H₁ h₁ H₂ h₂ hne
  rcases (mem_holdingClasses_iff Q H₁).mp h₁ with ⟨i, rfl⟩
  rcases (mem_holdingClasses_iff Q H₂).mp h₂ with ⟨j, rfl⟩
  change Disjoint (holdingClass Q i) (holdingClass Q j)
  rw [Finset.disjoint_left]
  intro k hk₁ hk₂
  apply hne
  rw [holdingClass_eq_iff]
  exact ((mem_holdingClass_iff Q i k).mp hk₁).trans ((mem_holdingClass_iff Q j k).mp hk₂).symm

/-- The holding classes cover the entire state space `D`. -/
theorem biUnion_holdingClasses [DecidableEq D] (Q : Matrix D D ℝ) :
    (holdingClasses Q).biUnion id = Finset.univ := by
  ext i
  simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
  exact ⟨holdingClass Q i, (mem_holdingClasses_iff Q _).mpr ⟨i, rfl⟩, self_mem_holdingClass Q i⟩

/-- Set-level partition witness corresponding to `D = H_1 ∪ ... ∪ H_K`. -/
theorem holdingClasses_isPartition (Q : Matrix D D ℝ) :
    Setoid.IsPartition
      ((holdingClasses Q : Set (Finset D)).image fun H : Finset D ↦ (H : Set D)) := by
  refine ⟨?_, fun s ↦ ?_⟩
  · rintro ⟨H, hH, hEmpty⟩
    rcases (mem_holdingClasses_iff Q H).mp hH with ⟨i, rfl⟩
    have hi : i ∈ (holdingClass Q i : Set D) := self_mem_holdingClass Q i
    change (holdingClass Q i : Set D) = ∅ at hEmpty
    rw [hEmpty] at hi
    exact hi
  · refine ⟨(holdingClass Q s : Set D), ?_, ?_⟩
    · exact ⟨⟨holdingClass Q s, (mem_holdingClasses_iff Q _).mpr ⟨s, rfl⟩, rfl⟩,
        self_mem_holdingClass Q s⟩
    · rintro T ⟨⟨H, hH, rfl⟩, hsT⟩
      rcases (mem_holdingClasses_iff Q H).mp hH with ⟨i, rfl⟩
      have hEq : Q i i = Q s s := (mem_holdingClass_iff Q i s).mp hsT
      rw [(holdingClass_eq_iff Q i s).mpr hEq]

/-- The number of holding classes `K` of a transition rate matrix `Q`. -/
noncomputable def numHoldingClasses (Q : Matrix D D ℝ) : ℕ :=
  (holdingClasses Q).card

/-- The number of holding classes equals the number of distinct diagonal entries of `Q`. -/
theorem numHoldingClasses_eq_card_image_diag (Q : Matrix D D ℝ) :
    numHoldingClasses Q =
      ((by classical exact Finset.univ.image fun i : D ↦ Q i i) : Finset ℝ).card := by
  classical
  change (holdingClasses Q).card = (Finset.univ.image fun i : D ↦ Q i i).card
  refine Finset.card_bij
    (fun H hH ↦ Q (Classical.choose ((mem_holdingClasses_iff Q H).mp hH))
      (Classical.choose ((mem_holdingClasses_iff Q H).mp hH))) ?_ ?_ ?_
  · intro H hH
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · intro H₁ h₁ H₂ h₂ hEq
    have hspec₁ := Classical.choose_spec ((mem_holdingClasses_iff Q H₁).mp h₁)
    have hspec₂ := Classical.choose_spec ((mem_holdingClasses_iff Q H₂).mp h₂)
    rw [← hspec₁, ← hspec₂, holdingClass_eq_iff]
    exact hEq
  · intro r hr
    rcases Finset.mem_image.mp hr with ⟨i, _, rfl⟩
    have hmem : holdingClass Q i ∈ holdingClasses Q := (mem_holdingClasses_iff Q _).mpr ⟨i, rfl⟩
    refine ⟨holdingClass Q i, hmem, ?_⟩
    have hspec := Classical.choose_spec ((mem_holdingClasses_iff Q (holdingClass Q i)).mp hmem)
    exact (holdingClass_eq_iff Q _ i).mp hspec

/-- For a Markov generator `Q`, the number of holding classes equals the number of distinct
departure (holding-time) rates `Matrix.departureRate Q i`. -/
theorem numHoldingClasses_eq_card_image_departureRate [DecidableEq D] {Q : Matrix D D ℝ}
    (hQ : Q.IsMarkovGenerator) :
    numHoldingClasses Q =
      ((by classical exact Finset.univ.image (Matrix.departureRate Q)) : Finset ℝ).card := by
  classical
  rw [numHoldingClasses_eq_card_image_diag]
  have hImg : (Finset.univ.image fun i : D ↦ Q i i) =
      (Finset.univ.image (Matrix.departureRate Q)).image Neg.neg := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, hQ.diag_eq_neg_departureRate]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨Matrix.departureRate Q i, ⟨i, rfl⟩, rfl⟩
    · rintro ⟨y, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, rfl⟩
  rw [hImg, Finset.card_image_of_injective _ neg_injective]

/-- If a summary statistic `f : D → α` uniquely determines the departure rate of every state
(`f i = f j → departureRate Q i = departureRate Q j`), then the number of holding classes is at
most the number of distinct values of `f`. -/
theorem numHoldingClasses_le_card_image_of_factor [DecidableEq D] {α : Type*} [DecidableEq α]
    {Q : Matrix D D ℝ} (hQ : Q.IsMarkovGenerator) (f : D → α)
    (hfactor : ∀ i j : D, f i = f j → Matrix.departureRate Q i = Matrix.departureRate Q j) :
    numHoldingClasses Q ≤ (Finset.univ.image f).card := by
  rw [numHoldingClasses_eq_card_image_departureRate hQ]
  classical
  let g : α → ℝ := fun a ↦
    if ha : ∃ i : D, f i = a then Matrix.departureRate Q ha.choose else 0
  have hsub : Finset.univ.image (Matrix.departureRate Q) ⊆ (Finset.univ.image f).image g := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨i, _, rfl⟩
    refine Finset.mem_image.mpr ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i), ?_⟩
    have hex : ∃ j : D, f j = f i := ⟨i, rfl⟩
    change (if ha : ∃ j : D, f j = f i then Matrix.departureRate Q ha.choose else 0) =
      Matrix.departureRate Q i
    rw [dite_eq_left]
    · exact hfactor _ i hex.choose_spec
    · exact hex
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- Common departure rate `q(H, H)` of a holding class `H ∈ holdingClasses Q`. -/
noncomputable def holdingClassRate [DecidableEq D] (Q : Matrix D D ℝ) (H : Finset D) : ℝ :=
  if hH : H.Nonempty then Matrix.departureRate Q hH.choose else 0

/-- On any subset `H` with constant diagonal entry, `holdingClassRate Q H` equals
`Matrix.departureRate Q i` for every `i ∈ H`. -/
theorem holdingClassRate_eq_departureRate [DecidableEq D] {Q : Matrix D D ℝ}
    (hQ : Q.IsMarkovGenerator) {H : Finset D} (hH : ∀ i ∈ H, ∀ j ∈ H, Q i i = Q j j) {i : D}
    (hi : i ∈ H) : holdingClassRate Q H = Matrix.departureRate Q i := by
  have hne : H.Nonempty := ⟨i, hi⟩
  unfold holdingClassRate
  rw [dite_eq_left hne]
  have hEq : Q hne.choose hne.choose = Q i i := hH hne.choose hne.choose_spec i hi
  exact (holdingSetoid_iff_departureRate hQ hne.choose i).mp hEq

/-- A Markov generator `Q` has linearly parameterized holding-class departure rates with respect
to feature matrix `F : Finset D → Fin b → ℝ` and parameter vector `θ : Fin b → ℝ` when
`(F *ᵥ θ) H = holdingClassRate Q H` for every holding class `H`. -/
def HasLinearHoldingRates [DecidableEq D] {b : ℕ} (Q : Matrix D D ℝ)
    (F : Matrix (Finset D) (Fin b) ℝ) (θ : Fin b → ℝ) : Prop :=
  ∀ H ∈ holdingClasses Q, (F *ᵥ θ) H = holdingClassRate Q H

@[simp]
theorem hasLinearHoldingRates_iff [DecidableEq D] {b : ℕ} (Q : Matrix D D ℝ)
    (F : Matrix (Finset D) (Fin b) ℝ) (θ : Fin b → ℝ) :
    HasLinearHoldingRates Q F θ ↔ ∀ H ∈ holdingClasses Q, (F *ᵥ θ) H = holdingClassRate Q H :=
  Iff.rfl

end HoldingClasses

/-! ### 2. Single-Trajectory Rate Estimators and Weighted Regression -/

section TrajectoryEstimation

/-- A finite-duration piecewise-constant right-continuous trajectory
`Σ = {x(t_0), ..., x(t_{M-1})}` with `M` observation epochs (`M ≥ 1`) and nondecreasing timestamps
`t_0 ≤ t_1 ≤ ... ≤ t_{M-1}`. -/
structure Trajectory (D : Type*) where
  /-- Number of recorded epochs `M ≥ 1`. -/
  numEpochs : ℕ
  /-- Positivity of the epoch count (`M ≥ 1`). -/
  numEpochs_pos : 0 < numEpochs
  /-- Observation timestamps `t_0 ≤ t_1 ≤ ... ≤ t_{M-1}`. -/
  time : Fin numEpochs → ℝ
  /-- Monotonicity of observation timestamps (`t_0 ≤ t_1 ≤ ... ≤ t_{M-1}`). -/
  time_mono : Monotone time
  /-- Observed Markov state `x(t_m)` at epoch `m`. -/
  state : Fin numEpochs → D

/-- Total observation duration `T = t_{M-1} - t_0`. -/
@[expose] def Trajectory.duration {D : Type*} (traj : Trajectory D) : ℝ :=
  traj.time ⟨traj.numEpochs - 1, Nat.sub_lt traj.numEpochs_pos zero_lt_one⟩ -
    traj.time ⟨0, traj.numEpochs_pos⟩

/-- Definitional unfolding of `Trajectory.duration`. -/
theorem Trajectory.duration_def {D : Type*} (traj : Trajectory D) :
    traj.duration =
      traj.time ⟨traj.numEpochs - 1, Nat.sub_lt traj.numEpochs_pos zero_lt_one⟩ -
        traj.time ⟨0, traj.numEpochs_pos⟩ :=
  rfl

/-- Total trajectory duration `t_{M-1} - t_0` is nonnegative. -/
theorem Trajectory.duration_nonneg {D : Type*} (traj : Trajectory D) :
    0 ≤ traj.duration := by
  unfold Trajectory.duration
  have hle : (⟨0, traj.numEpochs_pos⟩ : Fin traj.numEpochs) ≤
      ⟨traj.numEpochs - 1, Nat.sub_lt traj.numEpochs_pos zero_lt_one⟩ :=
    Fin.mk_le_mk.mpr (Nat.zero_le _)
  linarith [traj.time_mono hle]

/-- Holding interval length `t_{m+1} - t_m` following epoch `m < M - 1`. -/
@[expose] def Trajectory.intervalLength {D : Type*} (traj : Trajectory D)
    (m : Fin (traj.numEpochs - 1)) : ℝ :=
  traj.time ⟨m.1 + 1, by omega⟩ - traj.time ⟨m.1, by omega⟩

/-- Definitional unfolding of `Trajectory.intervalLength`. -/
theorem Trajectory.intervalLength_def {D : Type*} (traj : Trajectory D)
    (m : Fin (traj.numEpochs - 1)) :
    traj.intervalLength m = traj.time ⟨m.1 + 1, by omega⟩ - traj.time ⟨m.1, by omega⟩ :=
  rfl

/-- Every holding interval length `t_{m+1} - t_m` is nonnegative. -/
theorem Trajectory.intervalLength_nonneg {D : Type*} (traj : Trajectory D)
    (m : Fin (traj.numEpochs - 1)) : 0 ≤ traj.intervalLength m := by
  unfold Trajectory.intervalLength
  have hle : (⟨m.1, by omega⟩ : Fin traj.numEpochs) ≤ ⟨m.1 + 1, by omega⟩ :=
    Fin.mk_le_mk.mpr (Nat.le_succ _)
  linarith [traj.time_mono hle]

/-- Total occupation time `R_i(T) = ∫_{t_0}^{t_{M-1}} 1(X(t) = i) dt` spent in state `i`. -/
@[expose] def stateOccupationTime {D : Type*} [DecidableEq D] (traj : Trajectory D) (i : D) : ℝ :=
  ∑ m : Fin (traj.numEpochs - 1),
    if traj.state ⟨m.1, by omega⟩ = i then traj.intervalLength m else 0

/-- Definitional unfolding of `stateOccupationTime`. -/
theorem stateOccupationTime_def {D : Type*} [DecidableEq D] (traj : Trajectory D) (i : D) :
    stateOccupationTime traj i =
      ∑ m : Fin (traj.numEpochs - 1),
        if traj.state ⟨m.1, by omega⟩ = i then traj.intervalLength m else 0 :=
  rfl

/-- State occupation time `R_i(T)` is nonnegative. -/
theorem stateOccupationTime_nonneg {D : Type*} [DecidableEq D] (traj : Trajectory D) (i : D) :
    0 ≤ stateOccupationTime traj i := by
  unfold stateOccupationTime
  refine Finset.sum_nonneg fun m _ ↦ ?_
  split_ifs
  · exact traj.intervalLength_nonneg m
  · exact le_rfl

/-- Number of observed transitions `N_{ij}(T)` from state `i` to state `j` along `traj`. -/
@[expose] def stateTransitionCount {D : Type*} [DecidableEq D] (traj : Trajectory D) (i j : D) :
    ℕ :=
  (Finset.univ.filter fun m : Fin (traj.numEpochs - 1) ↦
    traj.state ⟨m.1, by omega⟩ = i ∧ traj.state ⟨m.1 + 1, by omega⟩ = j).card

/-- Definitional unfolding of `stateTransitionCount`. -/
theorem stateTransitionCount_def {D : Type*} [DecidableEq D] (traj : Trajectory D) (i j : D) :
    stateTransitionCount traj i j =
      (Finset.univ.filter fun m : Fin (traj.numEpochs - 1) ↦
        traj.state ⟨m.1, by omega⟩ = i ∧ traj.state ⟨m.1 + 1, by omega⟩ = j).card :=
  rfl

/-- Total occupation time `R_H(T) = ∑_{x ∈ H} R_x(T)` in holding class `H`. -/
@[expose] def holdingClassOccupationTime {D : Type*} [DecidableEq D] (traj : Trajectory D)
    (H : Finset D) : ℝ :=
  ∑ x ∈ H, stateOccupationTime traj x

/-- Definitional unfolding of `holdingClassOccupationTime`. -/
theorem holdingClassOccupationTime_def {D : Type*} [DecidableEq D] (traj : Trajectory D)
    (H : Finset D) :
    holdingClassOccupationTime traj H = ∑ x ∈ H, stateOccupationTime traj x :=
  rfl

/-- Number of transitions `N_{H_1, H_2}(T) = ∑_{x ∈ H_1} ∑_{y ∈ H_2} N_{xy}(T)` from holding
class `H_1` to holding class `H_2`. -/
@[expose] def holdingClassTransitionCount {D : Type*} [DecidableEq D] (traj : Trajectory D)
    (H₁ H₂ : Finset D) : ℕ :=
  ∑ x ∈ H₁, ∑ y ∈ H₂, stateTransitionCount traj x y

/-- Definitional unfolding of `holdingClassTransitionCount`. -/
theorem holdingClassTransitionCount_def {D : Type*} [DecidableEq D] (traj : Trajectory D)
    (H₁ H₂ : Finset D) :
    holdingClassTransitionCount traj H₁ H₂ =
      ∑ x ∈ H₁, ∑ y ∈ H₂, stateTransitionCount traj x y :=
  rfl

/-- Maximum likelihood estimator `q̂(i, j)_{MLE} = N_{ij}(T) / R_i(T)`. -/
@[expose] noncomputable def transitionRateMLE {D : Type*} [DecidableEq D] (traj : Trajectory D)
    (i j : D) : ℝ :=
  (stateTransitionCount traj i j : ℝ) / stateOccupationTime traj i

/-- Definitional unfolding of `transitionRateMLE`. -/
theorem transitionRateMLE_def {D : Type*} [DecidableEq D] (traj : Trajectory D) (i j : D) :
    transitionRateMLE traj i j = (stateTransitionCount traj i j : ℝ) / stateOccupationTime traj i :=
  rfl

/-- State-level holding-time rate MLE `|q̂(i, i)_{MLE}| = (∑_{j ≠ i} N_{ij}(T)) / R_i(T)`. -/
@[expose] noncomputable def stateHoldingRateMLE {D : Type*} [Fintype D] [DecidableEq D]
    (traj : Trajectory D) (i : D) : ℝ :=
  ((∑ j ∈ Finset.univ.erase i, stateTransitionCount traj i j : ℕ) : ℝ) /
    stateOccupationTime traj i

/-- Definitional unfolding of `stateHoldingRateMLE`. -/
theorem stateHoldingRateMLE_def {D : Type*} [Fintype D] [DecidableEq D]
    (traj : Trajectory D) (i : D) :
    stateHoldingRateMLE traj i =
      ((∑ j ∈ Finset.univ.erase i, stateTransitionCount traj i j : ℕ) : ℝ) /
        stateOccupationTime traj i :=
  rfl

/-- The state holding-rate MLE equals the sum of off-diagonal transition-rate MLEs
`∑_{j ≠ i} q̂(i, j)_{MLE}`. -/
theorem stateHoldingRateMLE_eq_sum_transitionRateMLE {D : Type*} [Fintype D] [DecidableEq D]
    (traj : Trajectory D) (i : D) :
    stateHoldingRateMLE traj i =
      ∑ j ∈ Finset.univ.erase i, transitionRateMLE traj i j := by
  rw [stateHoldingRateMLE_def, Nat.cast_sum, Finset.sum_div]
  rfl

/-- Holding-class exit rate MLE
`q̂(H_i, H_i)_{MLE} = (∑_{H_j ≠ H_i} N_{H_i, H_j}(T)) / R_{H_i}(T)`. -/
@[expose] noncomputable def holdingClassRateMLE {D : Type*} [Fintype D] [DecidableEq D]
    (Q : Matrix D D ℝ) (traj : Trajectory D) (H : Finset D) : ℝ :=
  ((∑ H' ∈ (holdingClasses Q).erase H, holdingClassTransitionCount traj H H' : ℕ) : ℝ) /
    holdingClassOccupationTime traj H

/-- Definitional unfolding of `holdingClassRateMLE`. -/
theorem holdingClassRateMLE_def {D : Type*} [Fintype D] [DecidableEq D]
    (Q : Matrix D D ℝ) (traj : Trajectory D) (H : Finset D) :
    holdingClassRateMLE Q traj H =
      ((∑ H' ∈ (holdingClasses Q).erase H, holdingClassTransitionCount traj H H' : ℕ) : ℝ) /
        holdingClassOccupationTime traj H :=
  rfl

/-- Holding-class exit rate UMVUE
`q̂(H_i, H_i)_{UMVUE} = (∑_{H_j ≠ H_i} N_{H_i, H_j}(T) - 1) / R_{H_i}(T)`. -/
@[expose] noncomputable def holdingClassRateUMVUE {D : Type*} [Fintype D] [DecidableEq D]
    (Q : Matrix D D ℝ) (traj : Trajectory D) (H : Finset D) : ℝ :=
  (((∑ H' ∈ (holdingClasses Q).erase H, holdingClassTransitionCount traj H H' : ℕ) : ℝ) - 1) /
    holdingClassOccupationTime traj H

/-- Definitional unfolding of `holdingClassRateUMVUE`. -/
theorem holdingClassRateUMVUE_def {D : Type*} [Fintype D] [DecidableEq D]
    (Q : Matrix D D ℝ) (traj : Trajectory D) (H : Finset D) :
    holdingClassRateUMVUE Q traj H =
      (((∑ H' ∈ (holdingClasses Q).erase H, holdingClassTransitionCount traj H H' : ℕ) : ℝ) - 1) /
        holdingClassOccupationTime traj H :=
  rfl

/-- When observed transitions equal expected counts `N_{ij}(T) = q(i, j) R_i(T)` and
`R_i(T) ≠ 0`, the MLE recovers the exact transition rate `q(i, j)`. -/
theorem transitionRateMLE_eq_of_proportional {D : Type*} [DecidableEq D] (traj : Trajectory D)
    {i j : D} {q : ℝ} (hR : stateOccupationTime traj i ≠ 0)
    (hN : (stateTransitionCount traj i j : ℝ) = q * stateOccupationTime traj i) :
    transitionRateMLE traj i j = q := by
  unfold transitionRateMLE
  rw [hN, mul_div_cancel_right₀ _ hR]

/-- When observed inter-class transitions equal `q * R_H(T)` and `R_H(T) ≠ 0`, the holding-class
MLE recovers `q`. -/
theorem holdingClassRateMLE_eq_of_proportional {D : Type*} [Fintype D] [DecidableEq D]
    (Q : Matrix D D ℝ) (traj : Trajectory D) {H : Finset D} {q : ℝ}
    (hR : holdingClassOccupationTime traj H ≠ 0)
    (hN : ((∑ H' ∈ (holdingClasses Q).erase H, holdingClassTransitionCount traj H H' : ℕ) : ℝ) =
      q * holdingClassOccupationTime traj H) :
    holdingClassRateMLE Q traj H = q := by
  unfold holdingClassRateMLE
  rw [hN, mul_div_cancel_right₀ _ hR]

/-- Weighted least-squares objective with diagonal weights `w : Fin m → ℝ`. -/
@[expose] def weightedLeastSquaresLoss {m b : ℕ} (F : Matrix (Fin m) (Fin b) ℝ) (w qHat : Fin m → ℝ)
    (θ : Fin b → ℝ) : ℝ :=
  ∑ i : Fin m, w i * ((F *ᵥ θ) i - qHat i) ^ 2

/-- Definitional unfolding of `weightedLeastSquaresLoss`. -/
theorem weightedLeastSquaresLoss_def {m b : ℕ} (F : Matrix (Fin m) (Fin b) ℝ) (w qHat : Fin m → ℝ)
    (θ : Fin b → ℝ) :
    weightedLeastSquaresLoss F w qHat θ = ∑ i : Fin m, w i * ((F *ᵥ θ) i - qHat i) ^ 2 :=
  rfl

/-- Weighted least absolute deviation (LAD) objective `∑_i √w_i |(F θ)_i - q̂_i|`. -/
@[expose] noncomputable def weightedLeastDeviationLoss {m b : ℕ} (F : Matrix (Fin m) (Fin b) ℝ)
    (w qHat : Fin m → ℝ) (θ : Fin b → ℝ) : ℝ :=
  ∑ i : Fin m, Real.sqrt (w i) * |(F *ᵥ θ) i - qHat i|

/-- Definitional unfolding of `weightedLeastDeviationLoss`. -/
theorem weightedLeastDeviationLoss_def {m b : ℕ} (F : Matrix (Fin m) (Fin b) ℝ)
    (w qHat : Fin m → ℝ) (θ : Fin b → ℝ) :
    weightedLeastDeviationLoss F w qHat θ =
      ∑ i : Fin m, Real.sqrt (w i) * |(F *ᵥ θ) i - qHat i| :=
  rfl

/-- `θHat` is a global minimizer of the weighted least-squares objective. -/
def IsWLSSolution {m b : ℕ} (F : Matrix (Fin m) (Fin b) ℝ) (w qHat : Fin m → ℝ)
    (θHat : Fin b → ℝ) : Prop :=
  ∀ θ : Fin b → ℝ, weightedLeastSquaresLoss F w qHat θHat ≤ weightedLeastSquaresLoss F w qHat θ

/-- For nonnegative weights `w_i ≥ 0`, minimizing the squared weighted residual equals minimizing
the Euclidean norm `‖W^{1/2}(F θ - q̂)‖_2 = √(weightedLeastSquaresLoss F w qHat θ)`. -/
theorem isWLSSolution_iff_sqrt {m b : ℕ} (F : Matrix (Fin m) (Fin b) ℝ) {w : Fin m → ℝ}
    (hw : ∀ i, 0 ≤ w i) (qHat : Fin m → ℝ) (θHat : Fin b → ℝ) :
    IsWLSSolution F w qHat θHat ↔
      ∀ θ : Fin b → ℝ,
        Real.sqrt (weightedLeastSquaresLoss F w qHat θHat) ≤
          Real.sqrt (weightedLeastSquaresLoss F w qHat θ) := by
  have hnonneg : ∀ θ, 0 ≤ weightedLeastSquaresLoss F w qHat θ := fun θ ↦
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (sq_nonneg _)
  refine ⟨fun h θ ↦ Real.sqrt_le_sqrt (h θ), fun h θ ↦ ?_⟩
  exact (Real.sqrt_le_sqrt_iff (hnonneg θ)).mp (h θ)

/-- `θHat` is a global minimizer of the weighted least-deviation objective. -/
def IsLADSolution {m b : ℕ} (F : Matrix (Fin m) (Fin b) ℝ) (w qHat : Fin m → ℝ)
    (θHat : Fin b → ℝ) : Prop :=
  ∀ θ : Fin b → ℝ,
    weightedLeastDeviationLoss F w qHat θHat ≤ weightedLeastDeviationLoss F w qHat θ

@[simp]
theorem isLADSolution_iff {m b : ℕ} (F : Matrix (Fin m) (Fin b) ℝ) (w qHat : Fin m → ℝ)
    (θHat : Fin b → ℝ) :
    IsLADSolution F w qHat θHat ↔
      ∀ θ : Fin b → ℝ,
        weightedLeastDeviationLoss F w qHat θHat ≤ weightedLeastDeviationLoss F w qHat θ :=
  Iff.rfl

/-- Every solution of the weighted normal equations `Fᵀ diag(w) F θHat = Fᵀ diag(w) qHat` with
nonnegative weights `w_i ≥ 0` minimizes the weighted least-squares objective. -/
theorem isWLSSolution_of_normal_eq {m b : ℕ} (F : Matrix (Fin m) (Fin b) ℝ) {w : Fin m → ℝ}
    (hw : ∀ i, 0 ≤ w i) (qHat : Fin m → ℝ) (θStar : Fin b → ℝ)
    (hnorm : (Fᵀ * Matrix.diagonal w * F) *ᵥ θStar = (Fᵀ * Matrix.diagonal w) *ᵥ qHat) :
    IsWLSSolution F w qHat θStar := by
  intro θ
  unfold weightedLeastSquaresLoss
  have hortho : ∑ i : Fin m, w i * ((F *ᵥ θStar) i - qHat i) * (F *ᵥ (θ - θStar)) i = 0 := by
    have hentry : ∀ j : Fin b,
        ((Fᵀ * Matrix.diagonal w) *ᵥ ((F *ᵥ θStar) - qHat)) j = 0 := by
      intro j
      have hj := congr_fun hnorm j
      have hmul : (Fᵀ * Matrix.diagonal w * F) *ᵥ θStar =
          (Fᵀ * Matrix.diagonal w) *ᵥ (F *ᵥ θStar) := by
        rw [Matrix.mulVec_mulVec]
      rw [hmul] at hj
      rw [Matrix.mulVec_sub, Pi.sub_apply, sub_eq_zero]
      exact hj
    have hdot : ∑ j : Fin b, (θ - θStar) j *
        ((Fᵀ * Matrix.diagonal w) *ᵥ ((F *ᵥ θStar) - qHat)) j = 0 := by
      simp [hentry]
    calc
      ∑ i : Fin m, w i * ((F *ᵥ θStar) i - qHat i) * (F *ᵥ (θ - θStar)) i
        = ∑ i : Fin m, ∑ j : Fin b,
            (θ - θStar) j * (F i j * (w i * ((F *ᵥ θStar) i - qHat i))) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
      _ = ∑ j : Fin b, (θ - θStar) j *
            ((Fᵀ * Matrix.diagonal w) *ᵥ ((F *ᵥ θStar) - qHat)) j := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [Matrix.mulVec, dotProduct, Matrix.mul_diagonal, Matrix.transpose_apply,
            Pi.sub_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
      _ = 0 := hdot
  have hdecomp :
      ∑ i : Fin m, w i * ((F *ᵥ θ) i - qHat i) ^ 2 =
      ∑ i : Fin m, w i * ((F *ᵥ θStar) i - qHat i) ^ 2 +
        ∑ i : Fin m, w i * ((F *ᵥ (θ - θStar)) i) ^ 2 +
        2 * ∑ i : Fin m, w i * ((F *ᵥ θStar) i - qHat i) * (F *ᵥ (θ - θStar)) i := by
    simp only [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hlin : (F *ᵥ θ) i = (F *ᵥ θStar) i + (F *ᵥ (θ - θStar)) i := by
      rw [← Pi.add_apply, ← Matrix.mulVec_add, add_sub_cancel]
    rw [hlin]
    ring
  rw [hdecomp, hortho, mul_zero, add_zero]
  have hnonneg : 0 ≤ ∑ i : Fin m, w i * ((F *ᵥ (θ - θStar)) i) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (sq_nonneg _)
  linarith

/-- Closed-form weighted least-squares estimator `θ̂ = (Fᵀ W F)⁻¹ Fᵀ W q̂` when the Gram matrix
`G = Fᵀ diag(w) F` has unit determinant (`IsUnit G.det`). -/
noncomputable def closedFormWLS {m b : ℕ} (F : Matrix (Fin m) (Fin b) ℝ) (w qHat : Fin m → ℝ) :
    Fin b → ℝ :=
  ((Fᵀ * Matrix.diagonal w * F)⁻¹ * Fᵀ * Matrix.diagonal w) *ᵥ qHat

/-- When `Fᵀ diag(w) F` has unit determinant, `closedFormWLS F w qHat` satisfies the weighted
normal equations `Fᵀ diag(w) F θ̂ = Fᵀ diag(w) q̂`. -/
theorem closedFormWLS_satisfies_normal_eq {m b : ℕ} (F : Matrix (Fin m) (Fin b) ℝ)
    (w qHat : Fin m → ℝ) (hdet : IsUnit (Fᵀ * Matrix.diagonal w * F).det) :
    (Fᵀ * Matrix.diagonal w * F) *ᵥ closedFormWLS F w qHat = (Fᵀ * Matrix.diagonal w) *ᵥ qHat := by
  simp only [closedFormWLS, Matrix.mulVec_mulVec]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]

/-- When `Fᵀ diag(w) F` is invertible (`IsUnit det`) and `w_i ≥ 0`, `closedFormWLS F w qHat`
is a global minimizer of the weighted least-squares objective. -/
theorem isWLSSolution_closedFormWLS {m b : ℕ} (F : Matrix (Fin m) (Fin b) ℝ) {w : Fin m → ℝ}
    (hw : ∀ i, 0 ≤ w i) (qHat : Fin m → ℝ)
    (hdet : IsUnit (Fᵀ * Matrix.diagonal w * F).det) :
    IsWLSSolution F w qHat (closedFormWLS F w qHat) :=
  isWLSSolution_of_normal_eq F hw qHat (closedFormWLS F w qHat)
    (closedFormWLS_satisfies_normal_eq F w qHat hdet)

/-- Set `H_obs = {holdingClass Q (x(t_m)) : m < M}` of holding classes visited along trajectory
`traj`. -/
noncomputable def observedHoldingClasses {D : Type*} [Fintype D] [DecidableEq D]
    (Q : Matrix D D ℝ) (traj : Trajectory D) : Finset (Finset D) :=
  Finset.univ.image fun m : Fin traj.numEpochs ↦ holdingClass Q (traj.state m)

@[simp]
theorem mem_observedHoldingClasses_iff {D : Type*} [Fintype D] [DecidableEq D]
    (Q : Matrix D D ℝ) (traj : Trajectory D) (H : Finset D) :
    H ∈ observedHoldingClasses Q traj ↔
      ∃ m : Fin traj.numEpochs, holdingClass Q (traj.state m) = H := by
  simp [observedHoldingClasses]

/-- Every observed holding class belongs to `holdingClasses Q`. -/
theorem observedHoldingClasses_subset {D : Type*} [Fintype D] [DecidableEq D]
    (Q : Matrix D D ℝ) (traj : Trajectory D) :
    observedHoldingClasses Q traj ⊆ holdingClasses Q := by
  intro H hH
  rcases (mem_observedHoldingClasses_iff Q traj H).mp hH with ⟨m, rfl⟩
  exact (mem_holdingClasses_iff Q _).mpr ⟨traj.state m, rfl⟩

/-- The number of observed holding classes along `traj` satisfies `m ≤ K`. -/
theorem card_observedHoldingClasses_le {D : Type*} [Fintype D] [DecidableEq D]
    (Q : Matrix D D ℝ) (traj : Trajectory D) :
    (observedHoldingClasses Q traj).card ≤ numHoldingClasses Q :=
  Finset.card_le_card (observedHoldingClasses_subset Q traj)

/-- Canonical indexing `obs ≃ Fin obs.card` of an observed subset of holding classes. -/
noncomputable def observedClassEnum {D : Type*} (obs : Finset (Finset D)) :
    obs ≃ Fin obs.card :=
  obs.equivFin

/-- Restricted `m × b` feature matrix `F_obs` indexed by the `m = obs.card` observed holding
classes. -/
noncomputable def observedFeatureMatrix {D : Type*} {b : ℕ}
    (F : Matrix (Finset D) (Fin b) ℝ) (obs : Finset (Finset D)) :
    Matrix (Fin obs.card) (Fin b) ℝ :=
  Matrix.of fun i j ↦ F ((observedClassEnum obs).symm i).1 j

@[simp]
theorem observedFeatureMatrix_apply {D : Type*} {b : ℕ}
    (F : Matrix (Finset D) (Fin b) ℝ) (obs : Finset (Finset D))
    (i : Fin obs.card) (j : Fin b) :
    observedFeatureMatrix F obs i j = F ((observedClassEnum obs).symm i).1 j := by
  simp [observedFeatureMatrix]

/-- Vector `q̂_obs : Fin obs.card → ℝ` of holding-class exit-rate MLEs across the observed holding
classes. -/
@[expose] noncomputable def observedClassRatesMLE {D : Type*} [Fintype D] [DecidableEq D]
    (Q : Matrix D D ℝ) (traj : Trajectory D) (obs : Finset (Finset D)) :
    Fin obs.card → ℝ :=
  fun i ↦ holdingClassRateMLE Q traj ((observedClassEnum obs).symm i).1

/-- End-to-end WLS parameter estimator combining observed holding classes,
restricted feature matrix `observedFeatureMatrix`, holding-class rate MLEs
`observedClassRatesMLE`, and `closedFormWLS`. -/
@[expose] noncomputable def estimateThetaWLS {D : Type*} [Fintype D] [DecidableEq D] {b : ℕ}
    (Q : Matrix D D ℝ) (F : Matrix (Finset D) (Fin b) ℝ) (traj : Trajectory D)
    (obs : Finset (Finset D)) (w : Fin obs.card → ℝ) : Fin b → ℝ :=
  closedFormWLS (observedFeatureMatrix F obs) w (observedClassRatesMLE Q traj obs)

/-- Exact parameter recovery: if `Q` has linearly parameterized holding rates
`F θ = holdingClassRate Q` (`HasLinearHoldingRates Q F θ`), `obs ⊆ holdingClasses Q` has
positive occupation time and exact observed exit counts on every `H ∈ obs`, and the weighted
Gram matrix `F_obsᵀ diag(w) F_obs` is invertible, then `estimateThetaWLS` recovers `θ`. -/
theorem estimateThetaWLS_eq_of_exact_rates {D : Type*} [Fintype D] [DecidableEq D] {b : ℕ}
    {Q : Matrix D D ℝ} {F : Matrix (Finset D) (Fin b) ℝ} {θ : Fin b → ℝ}
    (hlin : HasLinearHoldingRates Q F θ)
    {traj : Trajectory D} {obs : Finset (Finset D)}
    (hobs : obs ⊆ holdingClasses Q)
    {w : Fin obs.card → ℝ}
    (hdet : IsUnit ((observedFeatureMatrix F obs)ᵀ * Matrix.diagonal w *
      observedFeatureMatrix F obs).det)
    (hR : ∀ H ∈ obs, holdingClassOccupationTime traj H ≠ 0)
    (hN : ∀ H ∈ obs,
      ((∑ H' ∈ (holdingClasses Q).erase H, holdingClassTransitionCount traj H H' : ℕ) : ℝ) =
        holdingClassRate Q H * holdingClassOccupationTime traj H) :
    estimateThetaWLS Q F traj obs w = θ := by
  unfold estimateThetaWLS
  let Fobs := observedFeatureMatrix F obs
  let qHat := observedClassRatesMLE Q traj obs
  have hqHat : qHat = Fobs *ᵥ θ := by
    ext i
    let H := ((observedClassEnum obs).symm i).1
    have hH_obs : H ∈ obs := ((observedClassEnum obs).symm i).2
    have hmle : qHat i = holdingClassRate Q H :=
      holdingClassRateMLE_eq_of_proportional Q traj (hR H hH_obs) (hN H hH_obs)
    rw [hmle, ← hlin H (hobs hH_obs)]
    rfl
  have hnorm :
      (Fobsᵀ * Matrix.diagonal w * Fobs) *ᵥ closedFormWLS Fobs w qHat =
        (Fobsᵀ * Matrix.diagonal w * Fobs) *ᵥ θ := by
    calc
      (Fobsᵀ * Matrix.diagonal w * Fobs) *ᵥ closedFormWLS Fobs w qHat
        = (Fobsᵀ * Matrix.diagonal w) *ᵥ qHat :=
          closedFormWLS_satisfies_normal_eq Fobs w qHat hdet
      _ = (Fobsᵀ * Matrix.diagonal w) *ᵥ (Fobs *ᵥ θ) := by rw [hqHat]
      _ = (Fobsᵀ * Matrix.diagonal w * Fobs) *ᵥ θ := Matrix.mulVec_mulVec _ _ _
  calc
    closedFormWLS Fobs w qHat
      = 1 *ᵥ closedFormWLS Fobs w qHat := (Matrix.one_mulVec _).symm
    _ = ((Fobsᵀ * Matrix.diagonal w * Fobs)⁻¹ * (Fobsᵀ * Matrix.diagonal w * Fobs)) *ᵥ
          closedFormWLS Fobs w qHat := by
        rw [Matrix.nonsing_inv_mul _ hdet]
    _ = (Fobsᵀ * Matrix.diagonal w * Fobs)⁻¹ *ᵥ
          ((Fobsᵀ * Matrix.diagonal w * Fobs) *ᵥ closedFormWLS Fobs w qHat) := by
        rw [Matrix.mulVec_mulVec]
    _ = (Fobsᵀ * Matrix.diagonal w * Fobs)⁻¹ *ᵥ ((Fobsᵀ * Matrix.diagonal w * Fobs) *ᵥ θ) := by
        rw [hnorm]
    _ = ((Fobsᵀ * Matrix.diagonal w * Fobs)⁻¹ * (Fobsᵀ * Matrix.diagonal w * Fobs)) *ᵥ θ := by
        simp only [Matrix.mulVec_mulVec]
    _ = 1 *ᵥ θ := by rw [Matrix.nonsing_inv_mul _ hdet]
    _ = θ := Matrix.one_mulVec θ

end TrajectoryEstimation

end Papers.arxiv_2303_08323
