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

public import Papers.arxiv_2303_08323.MarkovHoldingClasses
public import Papers.arxiv_2303_08323.ContactProcess
public import Papers.arxiv_2303_08323.ReversibleContactProcess

import Mathlib.Data.Fin.VecNotation
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Joint Non-Vacuity Witnesses and Complete-Graph Counterexample

Provides concrete intended-domain witnesses and errata counterexamples for Sections 3, 4, 5, and 7
of Fatemi and Zhang (`arXiv:2303.08323v1`) under standard Lean axioms:

1. **Joint non-vacuity on `K_3` (`SimpleGraph (Fin 3)`)**: instantiates the contact process
   generator with distinct positive rates `(μ, β, δ) = (1, 2, 4)` and the reversible contact
   process generator with `(μ, β, δ) = (1, 2, 3)`, verifying `IsMarkovGenerator`, linear
   holding-rate parameterization, and equality `K = N + 1 = 4`,
   together with an irrational-rate witness `(1, 2, √2)` satisfying the contact-process
   nondegeneracy hypothesis.
2. **Degenerate-parameter counterexample on `K_2` (`SimpleGraph (Fin 2)`)**: instantiates the
   complete-graph contact process with strictly positive parameters `(μ, β, δ) = (1, 1, 1)`,
   showing that the all-susceptible and all-infected configurations share departure rate `2` and
   hence `K < 3 = N + 1`.
3. **Trajectory estimator, Algorithm 1, WLS/LAD, and error-metric witnesses**: constructs a 3-epoch
   continuous-time trajectory on `Fin 2`, verifies `holdingClassRateMLE`, end-to-end parameter
   recovery via `estimateThetaWLS`, `IsWLSSolution`, `IsLADSolution`, and
   `ProbabilityTheory.sampleMAE` / `symmetricMeanAbsolutePercentageError`.

## Main declarations

* `completeThreeContactGenerator_isMarkovGenerator`,
  `completeThreeContactGenerator_hasLinearHoldingRates`,
  `completeThreeContactGenerator_numHoldingClasses`, `irrationalRates_nondegenerate`,
  `completeThreeRevContactGenerator_isMarkovGenerator`,
  `completeThreeRevContactGenerator_hasLinearHoldingRates`: joint non-vacuity witnesses on `K_3` and
  nondegenerate irrational-rate witness.
* `completeTwoDegenerate_sameHoldingClass`, `completeTwoDegenerate_numHoldingClasses_lt`:
  complete-graph `K_2` counterexample showing `K < N + 1` when level departure rates collide.
* `sampleTrajectory`, `sampleTrajectory_duration`, `sampleTrajectory_occupation_zero`,
  `sampleTrajectory_transition_zero_one`, `sampleTrajectory_mle_zero_one`,
  `sampleTrajectory_holdingClassRateMLE`, `sampleTrajectory_estimateThetaWLS_eq`: concrete
  trajectory witness for occupation-time, jump-count, holding-class MLE, and Algorithm 1
  parameter recovery.
* `sampleDesignMatrix`, `sampleWeights`, `sampleRateVector`, `sampleClosedFormWLS_eq`,
  `sampleClosedFormWLS_isWLSSolution`, `sampleLAD_isLADSolution`, `sampleMAE_and_SMAPE_witness`:
  concrete WLS, LAD, MAE, and SMAPE witnesses.

## Source correspondence

`Network_Process_Estimation_format.tex` (`arXiv:2303.08323v1`):
* , , ,
  , : `sampleTrajectory`, `sampleTrajectory_mle_zero_one`,
  `sampleTrajectory_holdingClassRateMLE`, `sampleTrajectory_estimateThetaWLS_eq`,
  `sampleClosedFormWLS_eq`, `sampleClosedFormWLS_isWLSSolution`, `sampleLAD_isLADSolution`.
* : `irrationalRates_nondegenerate`.
* , Section 4.1 complete-graph bound (lines 910–923):
  `completeThreeContactGenerator_hasLinearHoldingRates`,
  `completeThreeContactGenerator_numHoldingClasses`, `completeTwoDegenerate_sameHoldingClass`,
  `completeTwoDegenerate_numHoldingClasses_lt`.
* , :
  `completeThreeRevContactGenerator_isMarkovGenerator`,
  `completeThreeRevContactGenerator_hasLinearHoldingRates`.
*  (Section 7): `sampleMAE_and_SMAPE_witness`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2303_08323

/-! ### 1. Joint Non-Vacuity on Complete Graph `K_3` and Irrational Nondegeneracy Witness -/

section CompleteThreeWitness

/-- The contact process generator on `K_3` (`⊤ : SimpleGraph (Fin 3)`) with distinct positive
parameters `(μ, β, δ) = (1, 2, 4)` is a continuous-time Markov generator. -/
theorem completeThreeContactGenerator_isMarkovGenerator :
    (contactProcessGenerator (⊤ : SimpleGraph (Fin 3)) 1 2 4).IsMarkovGenerator :=
  contactProcessGenerator_isMarkovGenerator (⊤ : SimpleGraph (Fin 3))
    (by norm_num) (by norm_num) (by norm_num)

/-- The contact process generator on `K_3` with `(μ, β, δ) = (1, 2, 4)` satisfies the linear
holding-rate system `(F *ᵥ ![1, 2, 4]) H = holdingClassRate Q H`. -/
theorem completeThreeContactGenerator_hasLinearHoldingRates :
    HasLinearHoldingRates (contactProcessGenerator (⊤ : SimpleGraph (Fin 3)) 1 2 4)
      (contactFeatureMatrix (⊤ : SimpleGraph (Fin 3))) ![1, 2, 4] :=
  contactProcess_hasLinearHoldingRates (⊤ : SimpleGraph (Fin 3))
    (by norm_num) (by norm_num) (by norm_num)

/-- On `K_3` (`N = 3`) with `(μ, β, δ) = (1, 2, 4)`, the four level departure rates
`(3, 12, 13, 6)` are pairwise distinct, so the contact process achieves `K = N + 1 = 4`
holding classes. -/
theorem completeThreeContactGenerator_numHoldingClasses :
    numHoldingClasses (contactProcessGenerator (⊤ : SimpleGraph (Fin 3)) 1 2 4) = 4 := by
  have hiff := contactProcess_numHoldingClasses_top_eq_iff (V := Fin 3) (μ := 1) (β := 2) (δ := 4)
    (by norm_num) (by norm_num) (by norm_num)
  rw [Fintype.card_fin] at hiff
  refine hiff.mpr fun s₁ hs₁ s₂ hs₂ hEq ↦ ?_
  simp only [Finset.coe_range, Set.mem_Iio] at hs₁ hs₂
  interval_cases s₁ <;> interval_cases s₂ <;> first | rfl | norm_num at hEq

/-- Concrete irrational-rate witness `(μ, β, δ) = (1, 2, √2)` satisfying the nondegeneracy
hypothesis of `contactProcess_sameHoldingClass_iff_of_nondegenerate`:
`(ds : ℝ) * (2 - 1) + (dm : ℝ) * √2 = 0` forces `ds = 0` and `dm = 0`. -/
theorem irrationalRates_nondegenerate :
    ∀ (ds dm : ℤ), (ds : ℝ) * ((2 : ℝ) - 1) + (dm : ℝ) * Real.sqrt 2 = 0 →
      ds = 0 ∧ dm = 0 := by
  intro ds dm hEq
  have hirr : Irrational (Real.sqrt 2) := irrational_sqrt_two
  have hdm : dm = 0 := by
    by_contra hne
    have hdm_ne : (dm : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hne
    have hsqrt : ((-ds : ℤ) : ℝ) / ((dm : ℤ) : ℝ) = Real.sqrt 2 := by
      have h1 : (ds : ℝ) + (dm : ℝ) * Real.sqrt 2 = 0 := by linarith
      field_simp [hdm_ne]
      rw [Int.cast_neg]
      linarith
    refine hirr ⟨((-ds : ℤ) : ℚ) / ((dm : ℤ) : ℚ), ?_⟩
    rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast]
    exact hsqrt
  subst hdm
  simp only [Int.cast_zero, zero_mul, add_zero] at hEq
  have hds : (ds : ℝ) = 0 := by linarith
  exact ⟨Int.cast_eq_zero.mp hds, rfl⟩

/-- The reversible contact process generator on `K_3` (`⊤ : SimpleGraph (Fin 3)`) with positive
parameters `(μ, β, δ) = (1, 2, 3)` is a continuous-time Markov generator. -/
theorem completeThreeRevContactGenerator_isMarkovGenerator :
    (revContactProcessGenerator (⊤ : SimpleGraph (Fin 3)) 1 2 3).IsMarkovGenerator :=
  revContactProcessGenerator_isMarkovGenerator (⊤ : SimpleGraph (Fin 3))
    (by norm_num) (by norm_num) (by norm_num)

/-- The reversible contact process generator on `K_3` (`dmax = 2`) with `(μ, β, δ) = (1, 2, 3)`
satisfies the lifted linear holding-rate system. -/
theorem completeThreeRevContactGenerator_hasLinearHoldingRates :
    HasLinearHoldingRates (revContactProcessGenerator (⊤ : SimpleGraph (Fin 3)) 1 2 3)
      (revContactFeatureMatrix (⊤ : SimpleGraph (Fin 3)) 2) (revContactLiftedParam 2 1 2 3) := by
  refine revContactProcess_hasLinearHoldingRates (⊤ : SimpleGraph (Fin 3)) (fun v ↦ ?_)
    (by norm_num) (by norm_num) (by norm_num)
  have hlt := (⊤ : SimpleGraph (Fin 3)).degree_lt_card_verts v
  simp only [Fintype.card_fin] at hlt
  omega

end CompleteThreeWitness

/-! ### 2. Degenerate-Parameter Counterexample on Complete Graph `K_2` -/

section CompleteTwoCounterexample

/-- On `K_2` (`⊤ : SimpleGraph (Fin 2)`) with strictly positive parameters `(μ, β, δ) = (1, 1, 1)`,
the all-susceptible configuration `![false, false]` and all-infected configuration `![true, true]`
both have departure rate `2` and therefore lie in the same holding class. -/
theorem completeTwoDegenerate_sameHoldingClass :
    (holdingSetoid (contactProcessGenerator (⊤ : SimpleGraph (Fin 2)) 1 1 1)).r
      ![false, false] ![true, true] := by
  rw [holdingSetoid_iff, contactProcessGenerator_apply_diag, contactProcessGenerator_apply_diag,
    ← Matrix.departureRate_def, ← Matrix.departureRate_def,
    contactProcessGenerator_departureRate, contactProcessGenerator_departureRate,
    totalSusceptibleInfectedNeighbors_top, totalSusceptibleInfectedNeighbors_top]
  have hs0 : (susceptibleSet (![false, false] : Config (Fin 2))).card = 2 := by
    have hset : susceptibleSet (![false, false] : Config (Fin 2)) = Finset.univ := by
      ext i
      fin_cases i <;> simp
    rw [hset, Finset.card_univ, Fintype.card_fin]
  have hs2 : (susceptibleSet (![true, true] : Config (Fin 2))).card = 0 := by
    have hset : susceptibleSet (![true, true] : Config (Fin 2)) = ∅ := by
      ext i
      fin_cases i <;> simp
    rw [hset, Finset.card_empty]
  rw [hs0, hs2]
  norm_num

/-- On `K_2` (`N = 2`) with strictly positive parameters `(μ, β, δ) = (1, 1, 1)`, the number of
holding classes is strictly less than `N + 1 = 3`, showing that complete-graph equality `K = N + 1`
requires pairwise distinct level departure rates. -/
theorem completeTwoDegenerate_numHoldingClasses_lt :
    numHoldingClasses (contactProcessGenerator (⊤ : SimpleGraph (Fin 2)) 1 1 1) < 3 := by
  have hle := contactProcess_numHoldingClasses_top_le (V := Fin 2) (μ := 1) (β := 1) (δ := 1)
    (by norm_num) (by norm_num) (by norm_num)
  have hiff := contactProcess_numHoldingClasses_top_eq_iff (V := Fin 2) (μ := 1) (β := 1) (δ := 1)
    (by norm_num) (by norm_num) (by norm_num)
  rw [Fintype.card_fin] at hle hiff
  have hne : numHoldingClasses (contactProcessGenerator (⊤ : SimpleGraph (Fin 2)) 1 1 1) ≠ 3 := by
    intro heq
    have hinj := hiff.mp heq
    have h0 : (0 : ℕ) ∈ (Finset.range 3 : Set ℕ) := by simp
    have h2 : (2 : ℕ) ∈ (Finset.range 3 : Set ℕ) := by simp
    have h02 := hinj h0 h2 (by dsimp only; norm_num)
    omega
  omega

end CompleteTwoCounterexample

/-! ### 3. Trajectory, Algorithm 1, WLS/LAD, and Error-Metric Witnesses -/

section TrajectoryAndWLSWitness

/-- A concrete 3-epoch piecewise-constant trajectory on `Fin 2` with timestamps `![0, 1, 3]` and
visited states `![0, 1, 0]`. -/
def sampleTrajectory : Trajectory (Fin 2) where
  numEpochs := 3
  numEpochs_pos := by decide
  time := ![0, 1, 3]
  time_mono := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  state := ![0, 1, 0]

/-- The 3-epoch sample trajectory has observation duration `T = 3 - 0 = 3`. -/
theorem sampleTrajectory_duration : sampleTrajectory.duration = 3 := by
  rw [Trajectory.duration_def]
  simp [sampleTrajectory]

/-- The sample trajectory spends occupation time `R_0(T) = 1` in state `0`. -/
theorem sampleTrajectory_occupation_zero : stateOccupationTime sampleTrajectory 0 = 1 := by
  rw [stateOccupationTime_def]
  have h0 : (⟨0, by decide⟩ : Fin (sampleTrajectory.numEpochs - 1)) ∈ Finset.univ :=
    Finset.mem_univ _
  rw [Finset.sum_eq_single_of_mem ⟨0, by decide⟩ h0]
  · simp [Trajectory.intervalLength_def, sampleTrajectory]
  · intro m _ hm
    have hm1 : m.1 = 1 := by
      have hlt : m.1 < 2 := m.2
      have hne : m.1 ≠ 0 := fun h ↦ hm (Fin.ext h)
      omega
    have hst : sampleTrajectory.state ⟨m.1, by omega⟩ = 1 := by
      simp [sampleTrajectory, hm1]
    rw [hst]
    simp

private lemma sampleTrajectory_occupation_one : stateOccupationTime sampleTrajectory 1 = 2 := by
  rw [stateOccupationTime_def]
  have h1 : (⟨1, by decide⟩ : Fin (sampleTrajectory.numEpochs - 1)) ∈ Finset.univ :=
    Finset.mem_univ _
  rw [Finset.sum_eq_single_of_mem ⟨1, by decide⟩ h1]
  · simp [Trajectory.intervalLength_def, sampleTrajectory]
    norm_num
  · intro m _ hm
    have hm0 : m.1 = 0 := by
      have hlt : m.1 < 2 := m.2
      have hne : m.1 ≠ 1 := fun h ↦ hm (Fin.ext h)
      omega
    have hst : sampleTrajectory.state ⟨m.1, by omega⟩ = 0 := by
      simp [sampleTrajectory, hm0]
    rw [hst]
    simp

/-- The sample trajectory records `N_{0,1}(T) = 1` transition from state `0` to state `1`. -/
theorem sampleTrajectory_transition_zero_one : stateTransitionCount sampleTrajectory 0 1 = 1 := by
  rw [stateTransitionCount_def, Finset.card_eq_one]
  refine ⟨⟨0, by decide⟩, ?_⟩
  ext m
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
  have hm : m.1 = 0 ∨ m.1 = 1 := by
    have hlt : m.1 < 2 := m.2
    omega
  rcases hm with h0 | h1
  · simp [sampleTrajectory, h0]
  · simp [sampleTrajectory, h1]

private lemma sampleTrajectory_transition_one_zero :
    stateTransitionCount sampleTrajectory 1 0 = 1 := by
  rw [stateTransitionCount_def, Finset.card_eq_one]
  refine ⟨⟨1, by decide⟩, ?_⟩
  ext m
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
  have hm : m.1 = 0 ∨ m.1 = 1 := by
    have hlt : m.1 < 2 := m.2
    omega
  rcases hm with h0 | h1
  · simp [sampleTrajectory, h0]
  · simp [sampleTrajectory, h1]

/-- The transition-rate MLE for `0 → 1` on `sampleTrajectory`
equals `q̂(0, 1) = 1 / 1 = 1`. -/
theorem sampleTrajectory_mle_zero_one : transitionRateMLE sampleTrajectory 0 1 = 1 := by
  refine transitionRateMLE_eq_of_proportional sampleTrajectory ?_ ?_
  · rw [sampleTrajectory_occupation_zero]
    norm_num
  · rw [sampleTrajectory_transition_zero_one, sampleTrajectory_occupation_zero]
    norm_num

/-- Two-state symmetric-asymmetric CTMP generator `Q = !![-1, 1; 1/2, -1/2]` on `Fin 2`. -/
noncomputable def sampleTwoStateGenerator : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-1, 1; (1 / 2 : ℝ), -(1 / 2 : ℝ)]

private lemma sampleTwoStateGenerator_isMarkovGenerator :
    sampleTwoStateGenerator.IsMarkovGenerator := by
  rw [Matrix.isMarkovGenerator_iff, Matrix.isMetzler_iff_hasNonnegOffDiag]
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [sampleTwoStateGenerator] at hij ⊢
  · fin_cases i <;> simp [sampleTwoStateGenerator, Fin.sum_univ_two]

private lemma sampleTwoState_holdingClass_zero :
    holdingClass sampleTwoStateGenerator 0 = {0} := by
  ext j
  fin_cases j <;> simp [sampleTwoStateGenerator]

private lemma sampleTwoState_holdingClass_one :
    holdingClass sampleTwoStateGenerator 1 = {1} := by
  ext j
  fin_cases j <;> simp [sampleTwoStateGenerator]

private lemma sampleTwoState_holdingClasses_eq :
    holdingClasses sampleTwoStateGenerator = {{0}, {1}} := by
  ext H
  rw [mem_holdingClasses_iff]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i
    · simp [sampleTwoState_holdingClass_zero]
    · simp [sampleTwoState_holdingClass_one]
  · intro hH
    simp only [Finset.mem_insert, Finset.mem_singleton] at hH
    rcases hH with rfl | rfl
    · exact ⟨0, sampleTwoState_holdingClass_zero⟩
    · exact ⟨1, sampleTwoState_holdingClass_one⟩

/-- On `sampleTwoStateGenerator` and `sampleTrajectory`, the holding-class exit-rate MLEs
recover the true holding rates `1` and `1/2` on `{0}`
and `{1}`. -/
theorem sampleTrajectory_holdingClassRateMLE :
    holdingClassRateMLE sampleTwoStateGenerator sampleTrajectory {0} = 1 ∧
      holdingClassRateMLE sampleTwoStateGenerator sampleTrajectory {1} = (1 / 2 : ℝ) := by
  have herase0 : (holdingClasses sampleTwoStateGenerator).erase {0} = {{1}} := by
    rw [sampleTwoState_holdingClasses_eq]
    ext H
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hne, rfl | rfl⟩
      · exact absurd rfl hne
      · rfl
    · rintro rfl
      refine ⟨?_, Or.inr rfl⟩
      intro h
      have h0 : (0 : Fin 2) ∈ ({0} : Finset (Fin 2)) := by simp
      rw [← h] at h0
      simp at h0
  have herase1 : (holdingClasses sampleTwoStateGenerator).erase {1} = {{0}} := by
    rw [sampleTwoState_holdingClasses_eq]
    ext H
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hne, rfl | rfl⟩
      · rfl
      · exact absurd rfl hne
    · rintro rfl
      refine ⟨?_, Or.inl rfl⟩
      intro h
      have h0 : (0 : Fin 2) ∈ ({0} : Finset (Fin 2)) := by simp
      rw [h] at h0
      simp at h0
  constructor
  · refine holdingClassRateMLE_eq_of_proportional sampleTwoStateGenerator sampleTrajectory ?_ ?_
    · rw [holdingClassOccupationTime_def, Finset.sum_singleton, sampleTrajectory_occupation_zero]
      norm_num
    · rw [herase0, Finset.sum_singleton, holdingClassTransitionCount_def, Finset.sum_singleton,
        Finset.sum_singleton, sampleTrajectory_transition_zero_one, holdingClassOccupationTime_def,
        Finset.sum_singleton, sampleTrajectory_occupation_zero]
      norm_num
  · refine holdingClassRateMLE_eq_of_proportional sampleTwoStateGenerator sampleTrajectory ?_ ?_
    · rw [holdingClassOccupationTime_def, Finset.sum_singleton, sampleTrajectory_occupation_one]
      norm_num
    · rw [herase1, Finset.sum_singleton, holdingClassTransitionCount_def, Finset.sum_singleton,
        Finset.sum_singleton, sampleTrajectory_transition_one_zero, holdingClassOccupationTime_def,
        Finset.sum_singleton, sampleTrajectory_occupation_one]
      norm_num

/-- On `sampleTwoStateGenerator` and `sampleTrajectory` (where a single exit transition is
observed in each class), `holdingClassRateUMVUE` evaluates to `0`. -/
theorem sampleTrajectory_holdingClassRateUMVUE :
    holdingClassRateUMVUE sampleTwoStateGenerator sampleTrajectory {0} = 0 := by
  have herase0 : (holdingClasses sampleTwoStateGenerator).erase {0} = {{1}} := by
    rw [sampleTwoState_holdingClasses_eq]
    ext H
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨hne, rfl | rfl⟩
      · exact absurd rfl hne
      · rfl
    · rintro rfl
      refine ⟨?_, Or.inr rfl⟩
      intro h
      have h0 : (0 : Fin 2) ∈ ({0} : Finset (Fin 2)) := by simp
      rw [← h] at h0
      simp at h0
  rw [holdingClassRateUMVUE_def, herase0, Finset.sum_singleton, holdingClassTransitionCount_def,
    Finset.sum_singleton, Finset.sum_singleton, sampleTrajectory_transition_zero_one,
    holdingClassOccupationTime_def, Finset.sum_singleton, sampleTrajectory_occupation_zero]
  norm_num

/-- Feature matrix `F` encoding `holdingClassRate sampleTwoStateGenerator H = (F *ᵥ ![1, 1/2]) H`
for the two singleton holding classes `{0}` and `{1}`. -/
noncomputable def sampleTwoStateFeatureMatrix : Matrix (Finset (Fin 2)) (Fin 2) ℝ :=
  Matrix.of fun H j ↦
    if H = {0} then (if j = 0 then 1 else 0)
    else if H = {1} then (if j = 1 then 1 else 0)
    else 0

private lemma sampleTwoState_hasLinearHoldingRates :
    HasLinearHoldingRates sampleTwoStateGenerator
      sampleTwoStateFeatureMatrix ![1, (1 / 2 : ℝ)] := by
  rw [hasLinearHoldingRates_iff, sampleTwoState_holdingClasses_eq]
  intro H hH
  have hrate0 : holdingClassRate sampleTwoStateGenerator ({0} : Finset (Fin 2)) = 1 := by
    rw [holdingClassRate_eq_departureRate sampleTwoStateGenerator_isMarkovGenerator
      (fun i hi j hj ↦ by simp_all) (Finset.mem_singleton_self 0),
      Matrix.departureRate_def]
    simp [sampleTwoStateGenerator]
  have hrate1 : holdingClassRate sampleTwoStateGenerator ({1} : Finset (Fin 2)) = (1 / 2 : ℝ) := by
    rw [holdingClassRate_eq_departureRate sampleTwoStateGenerator_isMarkovGenerator
      (fun i hi j hj ↦ by simp_all) (Finset.mem_singleton_self 1),
      Matrix.departureRate_def]
    simp [sampleTwoStateGenerator]
  have hne : ({0} : Finset (Fin 2)) ≠ {1} := by decide
  simp only [Finset.mem_insert, Finset.mem_singleton] at hH
  rcases hH with rfl | rfl
  · rw [hrate0]
    simp [sampleTwoStateFeatureMatrix, Matrix.mulVec, dotProduct]
  · rw [hrate1]
    simp [sampleTwoStateFeatureMatrix, hne.symm, Matrix.mulVec, dotProduct]

/-- End-to-end parameter recovery witness for `estimateThetaWLS`: along
`sampleTrajectory`, extracting `observedHoldingClasses sampleTwoStateGenerator sampleTrajectory` and
solving WLS with unit weights recovers `![1, 1/2]` exactly. -/
theorem sampleTrajectory_estimateThetaWLS_eq :
    estimateThetaWLS sampleTwoStateGenerator sampleTwoStateFeatureMatrix sampleTrajectory
      (observedHoldingClasses sampleTwoStateGenerator sampleTrajectory) (fun _ ↦ 1) =
      ![1, (1 / 2 : ℝ)] := by
  let obs := observedHoldingClasses sampleTwoStateGenerator sampleTrajectory
  have hobs_eq : obs = {{0}, {1}} := by
    have hsub := observedHoldingClasses_subset sampleTwoStateGenerator sampleTrajectory
    rw [sampleTwoState_holdingClasses_eq] at hsub
    have h0_mem : ({0} : Finset (Fin 2)) ∈ obs := by
      rw [mem_observedHoldingClasses_iff]
      refine ⟨⟨0, by decide⟩, ?_⟩
      simpa [sampleTrajectory] using sampleTwoState_holdingClass_zero
    have h1_mem : ({1} : Finset (Fin 2)) ∈ obs := by
      rw [mem_observedHoldingClasses_iff]
      refine ⟨⟨1, by decide⟩, ?_⟩
      simpa [sampleTrajectory] using sampleTwoState_holdingClass_one
    ext H
    refine ⟨fun hH ↦ hsub hH, fun hH ↦ ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hH
    rcases hH with rfl | rfl <;> assumption
  let Fobs := observedFeatureMatrix sampleTwoStateFeatureMatrix obs
  have hGram_mul : Fobsᵀ * Matrix.diagonal (fun _ : Fin obs.card ↦ (1 : ℝ)) * Fobs =
      Fobsᵀ * Fobs := by
    rw [Matrix.diagonal_one, Matrix.mul_one]
  have hFobs_orth : Fobsᵀ * Fobs = 1 := by
    ext j₁ j₂
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hsum : ∑ i : Fin obs.card, Fobsᵀ j₁ i * Fobs i j₂ =
        ∑ H ∈ obs, sampleTwoStateFeatureMatrix H j₁ * sampleTwoStateFeatureMatrix H j₂ := by
      have heq := Equiv.sum_comp (observedClassEnum obs).symm
        (fun H : obs ↦ sampleTwoStateFeatureMatrix H.1 j₁ * sampleTwoStateFeatureMatrix H.1 j₂)
      rw [← Finset.sum_coe_sort obs
        (fun H ↦ sampleTwoStateFeatureMatrix H j₁ * sampleTwoStateFeatureMatrix H j₂), ← heq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Fobs, Matrix.transpose_apply]
    rw [hsum, hobs_eq, Finset.sum_pair (by decide)]
    fin_cases j₁ <;> fin_cases j₂ <;> simp [sampleTwoStateFeatureMatrix]
  have hdet : IsUnit (Fobsᵀ * Matrix.diagonal (fun _ : Fin obs.card ↦ (1 : ℝ)) * Fobs).det := by
    rw [hGram_mul, hFobs_orth, Matrix.det_one]
    exact isUnit_one
  have herase0 : (holdingClasses sampleTwoStateGenerator).erase {0} = {{1}} := by
    rw [sampleTwoState_holdingClasses_eq]
    ext H
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨hne, rfl | rfl⟩
      · exact absurd rfl hne
      · rfl
    · rintro rfl
      refine ⟨?_, Or.inr rfl⟩
      intro h
      have h0 : (0 : Fin 2) ∈ ({0} : Finset (Fin 2)) := by simp
      rw [← h] at h0
      simp at h0
  have herase1 : (holdingClasses sampleTwoStateGenerator).erase {1} = {{0}} := by
    rw [sampleTwoState_holdingClasses_eq]
    ext H
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨hne, rfl | rfl⟩
      · rfl
      · exact absurd rfl hne
    · rintro rfl
      refine ⟨?_, Or.inl rfl⟩
      intro h
      have h0 : (0 : Fin 2) ∈ ({0} : Finset (Fin 2)) := by simp
      rw [h] at h0
      simp at h0
  refine estimateThetaWLS_eq_of_exact_rates sampleTwoState_hasLinearHoldingRates
    (observedHoldingClasses_subset sampleTwoStateGenerator sampleTrajectory) hdet ?_ ?_
  · intro H hH
    change H ∈ obs at hH
    rw [hobs_eq] at hH
    simp only [Finset.mem_insert, Finset.mem_singleton] at hH
    rcases hH with rfl | rfl
    · rw [holdingClassOccupationTime_def, Finset.sum_singleton, sampleTrajectory_occupation_zero]
      norm_num
    · rw [holdingClassOccupationTime_def, Finset.sum_singleton, sampleTrajectory_occupation_one]
      norm_num
  · intro H hH
    change H ∈ obs at hH
    rw [hobs_eq] at hH
    simp only [Finset.mem_insert, Finset.mem_singleton] at hH
    rcases hH with rfl | rfl
    · have hrate0 : holdingClassRate sampleTwoStateGenerator ({0} : Finset (Fin 2)) = 1 := by
        rw [holdingClassRate_eq_departureRate sampleTwoStateGenerator_isMarkovGenerator
          (fun i hi j hj ↦ by simp_all) (Finset.mem_singleton_self 0),
          Matrix.departureRate_def]
        simp [sampleTwoStateGenerator]
      rw [herase0, Finset.sum_singleton, holdingClassTransitionCount_def, Finset.sum_singleton,
        Finset.sum_singleton, sampleTrajectory_transition_zero_one, holdingClassOccupationTime_def,
        Finset.sum_singleton, sampleTrajectory_occupation_zero, hrate0]
      norm_num
    · have hrate1 :
          holdingClassRate sampleTwoStateGenerator ({1} : Finset (Fin 2)) = (1 / 2 : ℝ) := by
        rw [holdingClassRate_eq_departureRate sampleTwoStateGenerator_isMarkovGenerator
          (fun i hi j hj ↦ by simp_all) (Finset.mem_singleton_self 1),
          Matrix.departureRate_def]
        simp [sampleTwoStateGenerator]
      rw [herase1, Finset.sum_singleton, holdingClassTransitionCount_def, Finset.sum_singleton,
        Finset.sum_singleton, sampleTrajectory_transition_one_zero, holdingClassOccupationTime_def,
        Finset.sum_singleton, sampleTrajectory_occupation_one, hrate1]
      norm_num

/-- Concrete `2 × 2` full-rank design matrix `I_2` for weighted least squares. -/
def sampleDesignMatrix : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 1]

/-- Unit weight vector `![1, 1]` for weighted least squares. -/
def sampleWeights : Fin 2 → ℝ := ![1, 1]

/-- Target holding-rate vector `![2, 5]` for weighted least squares. -/
def sampleRateVector : Fin 2 → ℝ := ![2, 5]

private lemma sampleGram_eq_one :
    sampleDesignMatrixᵀ * Matrix.diagonal sampleWeights * sampleDesignMatrix = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sampleDesignMatrix, sampleWeights, Matrix.mul_apply, Fin.sum_univ_two]

private lemma sampleNormalRHS_eq :
    (sampleDesignMatrixᵀ * Matrix.diagonal sampleWeights) *ᵥ sampleRateVector =
      sampleRateVector := by
  ext i
  fin_cases i <;>
    simp [sampleDesignMatrix, sampleWeights, sampleRateVector, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]

/-- The closed-form WLS estimator on `(sampleDesignMatrix, sampleWeights,
sampleRateVector)` recovers `![2, 5]`. -/
theorem sampleClosedFormWLS_eq :
    closedFormWLS sampleDesignMatrix sampleWeights sampleRateVector = ![2, 5] := by
  have hdet :
      IsUnit (sampleDesignMatrixᵀ * Matrix.diagonal sampleWeights * sampleDesignMatrix).det := by
    rw [sampleGram_eq_one, Matrix.det_one]
    exact isUnit_one
  have hnorm :=
    closedFormWLS_satisfies_normal_eq sampleDesignMatrix sampleWeights sampleRateVector hdet
  rw [sampleGram_eq_one, Matrix.one_mulVec, sampleNormalRHS_eq] at hnorm
  exact hnorm.trans rfl

/-- `![2, 5]` is a global minimizer (`IsWLSSolution`) of the weighted least-squares objective. -/
theorem sampleClosedFormWLS_isWLSSolution :
    IsWLSSolution sampleDesignMatrix sampleWeights sampleRateVector ![2, 5] := by
  refine isWLSSolution_of_normal_eq sampleDesignMatrix (fun i ↦ ?_) sampleRateVector ![2, 5] ?_
  · fin_cases i <;> simp [sampleWeights]
  · rw [sampleGram_eq_one, Matrix.one_mulVec, sampleNormalRHS_eq]
    rfl

/-- `![2, 5]` is a global minimizer (`IsLADSolution`) of the weighted least-absolute-deviation
objective on `(sampleDesignMatrix, sampleWeights, sampleRateVector)`. -/
theorem sampleLAD_isLADSolution :
    IsLADSolution sampleDesignMatrix sampleWeights sampleRateVector ![2, 5] := by
  rw [isLADSolution_iff]
  intro θ
  rw [weightedLeastDeviationLoss_def, weightedLeastDeviationLoss_def]
  have hzero :
      (∑ i : Fin 2, Real.sqrt (sampleWeights i) *
        |(sampleDesignMatrix *ᵥ ![2, 5]) i - sampleRateVector i|) = 0 := by
    simp [sampleDesignMatrix, sampleWeights, sampleRateVector, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]
  rw [hzero]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)

/-- Concrete evaluation witness for `ProbabilityTheory.sampleMAE` and
`symmetricMeanAbsolutePercentageError`: on `est = ![0, 0]` and
`truth = ![2, 4]`, `sampleMAE est truth = 3` and `SMAPE = 100`. -/
theorem sampleMAE_and_SMAPE_witness :
    ProbabilityTheory.sampleMAE (![0, 0] : Fin 2 → ℝ) ![2, 4] = 3 ∧
      symmetricMeanAbsolutePercentageError (![0, 0] : Fin 2 → ℝ) ![2, 4] = 100 := by
  constructor
  · rw [ProbabilityTheory.sampleMAE_def, Fintype.card_fin, Fin.sum_univ_two]
    norm_num
  · refine symmetricMeanAbsolutePercentageError_eq_hundred_of_zero_est (by decide) ?_ ?_
    · intro i
      fin_cases i <;> rfl
    · intro i
      fin_cases i <;> norm_num

end TrajectoryAndWLSWitness

end Papers.arxiv_2303_08323
