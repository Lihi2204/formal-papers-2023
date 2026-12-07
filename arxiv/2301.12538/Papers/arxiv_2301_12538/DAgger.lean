module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Moya, Amirhossein Mollaali,
   Guang Lin, and Meng Yue, "On Approximating the Dynamic Response of Synchronous
   Generators via Operator Learning: A Step Towards Building Deep Operator-based Power Grid
   Simulators", arXiv:2301.12538 (v2), https://arxiv.org/abs/2301.12538. Original paper
   copyright (c) 2023-2026 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2301_12538.NonautonomousODE
public import Papers.arxiv_2301_12538.ResidualDeepONet
public import Mathlib.Data.Finset.Card

/-!
# Data Aggregation (DAgger) for Synchronous Generator DeepONets

This module formalizes under standard Lean axioms the iterative Data Aggregation (DAgger)
algorithm from Section 5 (Algorithm 3) of Moya, Mollaali, Lin, and Yue (*On Approximating the
Dynamic Response of Synchronous Generators via Operator Learning: A Step Towards Building Deep
Operator-based Power Grid Simulators*, `arXiv:2301.12538v2`):

1. **Closed-loop rollout sampling (`openLoopSimY`, `stepRolloutSample`, `collectRolloutSamples`)**:
   rollout collection interacting with simulator feedback `simY` over per-step sensor
   discretizations in `[0, h_n]`, plus the open-loop specialization `openLoopSimY`.
2. **Iterative DAgger aggregation (`daggerIteration`, `daggerAggregate`, `daggerTrain`,
   `residualDaggerIteration`, `residualDaggerAggregate`, `residualDaggerTrain`)**:
   `nIter`-step dataset aggregation (Algorithm 3) for both direct and residual DeepONet rollouts,
   together with step monotonicity, subset inclusion, initial-data retention, cardinality
   monotonicity, rollout membership (`mem_daggerAggregate_of_rollout`), ground-truth oracle label
   preservation (`daggerAggregate_labels_exact`), and final trained DeepONet readout.
3. **Non-vacuity witnesses (`exists_nontrivial_residualOp_and_daggerAggregate`,
   `exists_closedLoop_daggerAggregate_feedback`)**: concrete demonstrations of nontrivial residual
   trajectory recovery and genuine closed-loop distributional shift in `daggerAggregate`.

## Main declarations

- **Data Aggregation (DAgger)**: `openLoopSimY`, `stepRolloutSample`, `collectStepRolloutSamples`,
  `stepDaggerIteration`, `stepDaggerAggregate`, `rolloutSample`, `collectRolloutSamples`,
  `rolloutSample_mem_collectRolloutSamples`, `collectRolloutSamples_labels_exact`,
  `daggerIteration`, `daggerAggregate`, `daggerTrain`, `daggerAggregate_zero`,
  `daggerAggregate_succ`, `daggerAggregate_subset_succ`, `daggerAggregate_mono`,
  `init_subset_daggerAggregate`, `card_daggerAggregate_mono`, `mem_daggerAggregate_of_rollout`,
  `daggerAggregate_labels_exact`, `eval_eq_oracleOp_of_daggerAggregate_loss_eq_zero`,
  `residualRolloutSample`, `collectResidualRolloutSamples`, `residualDaggerIteration`,
  `residualDaggerAggregate`, `residualDaggerTrain`, `residualDaggerAggregate_mono`,
  `mem_residualDaggerAggregate_of_rollout`, `residualDaggerAggregate_labels_exact`.
- **Non-vacuity witnesses**: `exists_nontrivial_residualOp_and_daggerAggregate`,
  `exists_closedLoop_daggerAggregate_feedback`.

## Source correspondence

- Section 5 (*The Data Aggregation (DAgger) Algorithm* / Algorithm 3, `5-DAgger.tex`):
  `rolloutSample`, `collectRolloutSamples`, `daggerIteration`, `daggerAggregate`, `daggerTrain`,
  `daggerAggregate_subset_succ`, `daggerAggregate_mono`, `init_subset_daggerAggregate`,
  `card_daggerAggregate_mono`, `mem_daggerAggregate_of_rollout`, `daggerAggregate_labels_exact`,
  `residualDaggerAggregate`, `residualDaggerTrain`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_12538

/-! ### 1. Data Aggregation (DAgger) Algorithm and Mathematical Invariants -/

section DAgger

variable
  {nx ny m np q nRollout : ℕ} {withSensorLocs : Bool} {T h : ℝ}

/-- Open-loop specialization lifting pre-specified interacting trajectories `ys` to the
simulator-interaction signature `Fin nRollout → (n : Fin P.numSteps) → ...`. -/
@[expose] def openLoopSimY (P : TimePartition T h)
    (ys : Fin nRollout → ℝ → EuclideanSpace ℝ (Fin ny)) :
    Fin nRollout → ∀ _ : Fin P.numSteps, EuclideanSpace ℝ (Fin nx) → ℝ →
      EuclideanSpace ℝ (Fin ny) :=
  fun r n _ s ↦ ys r (P.node n.castSucc + s)

/-- Single visited rollout sample along an arbitrary rollout step operator `stepOp` at rollout
index `r` and partition step `n`, with simulator-coupled interacting trajectory `simY r n (xTraj n)`
sampled by `S n` on `[0, h_n]` and labeled by the ground-truth oracle operator `oracleOp`. -/
@[expose] noncomputable def stepRolloutSample
    (stepOp : Fin nRollout → ℕ → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx))
    (x₀s : Fin nRollout → EuclideanSpace ℝ (Fin nx))
    (P : TimePartition T h)
    (S : ∀ n : Fin P.numSteps, SensorDiscretization m (P.stepSize n))
    (simY : Fin nRollout → ∀ _ : Fin P.numSteps,
      EuclideanSpace ℝ (Fin nx) → ℝ → EuclideanSpace ℝ (Fin ny))
    (lams : Fin nRollout → EuclideanSpace ℝ (Fin np))
    (oracleOp : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin (m * ny)) →
      (Fin m → ℝ) → EuclideanSpace ℝ (Fin np) → ℝ → EuclideanSpace ℝ (Fin nx))
    (r : Fin nRollout) (n : Fin P.numSteps) :
    TrainingSample nx ny m np :=
  let xTraj := deepONetScheme (stepOp r) (x₀s r)
  let yFlat := flattenSensors (sampleSensors (S n) (simY r n (xTraj n.val)) 0)
  { state := xTraj n.val
    sensorValues := yFlat
    sensorLocs := (S n).loc
    params := lams r
    stepSize := P.stepSize n
    target := oracleOp (xTraj n.val) yFlat (S n).loc (lams r) (P.stepSize n) }

/-- Finite dataset of all rollout samples visited across `nRollout` closed-loop trajectories and
`P.numSteps` partition steps under `stepOp`, labeled with `oracleOp`. -/
@[expose] noncomputable def collectStepRolloutSamples
    (stepOp : Fin nRollout → ℕ → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx))
    (x₀s : Fin nRollout → EuclideanSpace ℝ (Fin nx))
    (P : TimePartition T h)
    (S : ∀ n : Fin P.numSteps, SensorDiscretization m (P.stepSize n))
    (simY : Fin nRollout → ∀ _ : Fin P.numSteps,
      EuclideanSpace ℝ (Fin nx) → ℝ → EuclideanSpace ℝ (Fin ny))
    (lams : Fin nRollout → EuclideanSpace ℝ (Fin np))
    (oracleOp : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin (m * ny)) →
      (Fin m → ℝ) → EuclideanSpace ℝ (Fin np) → ℝ → EuclideanSpace ℝ (Fin nx)) :
    Finset (TrainingSample nx ny m np) := by
  classical
  exact Finset.univ.image fun rn : Fin nRollout × Fin P.numSteps ↦
    stepRolloutSample stepOp x₀s P S simY lams oracleOp rn.1 rn.2

private lemma stepRolloutSample_mem_collectStepRolloutSamples
    (stepOp : Fin nRollout → ℕ → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx))
    (x₀s : Fin nRollout → EuclideanSpace ℝ (Fin nx))
    (P : TimePartition T h)
    (S : ∀ n : Fin P.numSteps, SensorDiscretization m (P.stepSize n))
    (simY : Fin nRollout → ∀ _ : Fin P.numSteps,
      EuclideanSpace ℝ (Fin nx) → ℝ → EuclideanSpace ℝ (Fin ny))
    (lams : Fin nRollout → EuclideanSpace ℝ (Fin np))
    (oracleOp : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin (m * ny)) →
      (Fin m → ℝ) → EuclideanSpace ℝ (Fin np) → ℝ → EuclideanSpace ℝ (Fin nx))
    (r : Fin nRollout) (n : Fin P.numSteps) :
    stepRolloutSample stepOp x₀s P S simY lams oracleOp r n ∈
      collectStepRolloutSamples stepOp x₀s P S simY lams oracleOp := by
  classical
  exact Finset.mem_image_of_mem _ (Finset.mem_univ (r, n))

private lemma collectStepRolloutSamples_labels_exact
    (stepOp : Fin nRollout → ℕ → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx))
    (x₀s : Fin nRollout → EuclideanSpace ℝ (Fin nx))
    (P : TimePartition T h)
    (S : ∀ n : Fin P.numSteps, SensorDiscretization m (P.stepSize n))
    (simY : Fin nRollout → ∀ _ : Fin P.numSteps,
      EuclideanSpace ℝ (Fin nx) → ℝ → EuclideanSpace ℝ (Fin ny))
    (lams : Fin nRollout → EuclideanSpace ℝ (Fin np))
    (oracleOp : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin (m * ny)) →
      (Fin m → ℝ) → EuclideanSpace ℝ (Fin np) → ℝ → EuclideanSpace ℝ (Fin nx)) :
    ∀ s ∈ collectStepRolloutSamples stepOp x₀s P S simY lams oracleOp,
      s.target = oracleOp s.state s.sensorValues s.sensorLocs s.params s.stepSize := by
  classical
  intro s hs
  rcases Finset.mem_image.mp hs with ⟨rn, _, rfl⟩
  rfl

/-- Single closed-loop rollout sample generated by a trained `LocalDeepONet` `D` interacting with
simulator feedback `simY` at rollout `r` and partition step `n`, labeled by `oracleOp`. -/
@[expose] noncomputable def rolloutSample
    (D : LocalDeepONet nx ny m np q withSensorLocs)
    (x₀s : Fin nRollout → EuclideanSpace ℝ (Fin nx))
    (P : TimePartition T h)
    (S : ∀ n : Fin P.numSteps, SensorDiscretization m (P.stepSize n))
    (simY : Fin nRollout → ∀ _ : Fin P.numSteps,
      EuclideanSpace ℝ (Fin nx) → ℝ → EuclideanSpace ℝ (Fin ny))
    (lams : Fin nRollout → EuclideanSpace ℝ (Fin np))
    (oracleOp : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin (m * ny)) →
      (Fin m → ℝ) → EuclideanSpace ℝ (Fin np) → ℝ → EuclideanSpace ℝ (Fin nx))
    (r : Fin nRollout) (n : Fin P.numSteps) :
    TrainingSample nx ny m np :=
  stepRolloutSample (fun r ↦ closedLoopDeepONetStepOp D P S (simY r) (lams r))
    x₀s P S simY lams oracleOp r n

/-- Collect the finite dataset `Finset (TrainingSample nx ny m np)` of all closed-loop rollout
points `(x_r(t_n), \tilde{y}_{m,r}^n, d_n, \lambda_r, h_n)` visited by interacting `D` with the
simulator `simY`, labeled by the ground-truth operator `oracleOp`. -/
@[expose] noncomputable def collectRolloutSamples
    (D : LocalDeepONet nx ny m np q withSensorLocs)
    (x₀s : Fin nRollout → EuclideanSpace ℝ (Fin nx))
    (P : TimePartition T h)
    (S : ∀ n : Fin P.numSteps, SensorDiscretization m (P.stepSize n))
    (simY : Fin nRollout → ∀ _ : Fin P.numSteps,
      EuclideanSpace ℝ (Fin nx) → ℝ → EuclideanSpace ℝ (Fin ny))
    (lams : Fin nRollout → EuclideanSpace ℝ (Fin np))
    (oracleOp : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin (m * ny)) →
      (Fin m → ℝ) → EuclideanSpace ℝ (Fin np) → ℝ → EuclideanSpace ℝ (Fin nx)) :
    Finset (TrainingSample nx ny m np) :=
  collectStepRolloutSamples (fun r ↦ closedLoopDeepONetStepOp D P S (simY r) (lams r))
    x₀s P S simY lams oracleOp

/-- Every rollout sample `(r, n)` belongs to `collectRolloutSamples`. -/
theorem rolloutSample_mem_collectRolloutSamples
    (D : LocalDeepONet nx ny m np q withSensorLocs)
    (x₀s : Fin nRollout → EuclideanSpace ℝ (Fin nx))
    (P : TimePartition T h)
    (S : ∀ n : Fin P.numSteps, SensorDiscretization m (P.stepSize n))
    (simY : Fin nRollout → ∀ _ : Fin P.numSteps,
      EuclideanSpace ℝ (Fin nx) → ℝ → EuclideanSpace ℝ (Fin ny))
    (lams : Fin nRollout → EuclideanSpace ℝ (Fin np))
    (oracleOp : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin (m * ny)) →
      (Fin m → ℝ) → EuclideanSpace ℝ (Fin np) → ℝ → EuclideanSpace ℝ (Fin nx))
    (r : Fin nRollout) (n : Fin P.numSteps) :
    rolloutSample D x₀s P S simY lams oracleOp r n ∈
      collectRolloutSamples D x₀s P S simY lams oracleOp :=
  stepRolloutSample_mem_collectStepRolloutSamples
    (fun r ↦ closedLoopDeepONetStepOp D P S (simY r) (lams r)) x₀s P S simY lams oracleOp r n

/-- Every sample returned by `collectRolloutSamples` carries the exact ground-truth label
assigned by `oracleOp`. -/
theorem collectRolloutSamples_labels_exact
    (D : LocalDeepONet nx ny m np q withSensorLocs)
    (x₀s : Fin nRollout → EuclideanSpace ℝ (Fin nx))
    (P : TimePartition T h)
    (S : ∀ n : Fin P.numSteps, SensorDiscretization m (P.stepSize n))
    (simY : Fin nRollout → ∀ _ : Fin P.numSteps,
      EuclideanSpace ℝ (Fin nx) → ℝ → EuclideanSpace ℝ (Fin ny))
    (lams : Fin nRollout → EuclideanSpace ℝ (Fin np))
    (oracleOp : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin (m * ny)) →
      (Fin m → ℝ) → EuclideanSpace ℝ (Fin np) → ℝ → EuclideanSpace ℝ (Fin nx)) :
    ∀ s ∈ collectRolloutSamples D x₀s P S simY lams oracleOp,
      s.target = oracleOp s.state s.sensorValues s.sensorLocs s.params s.stepSize :=
  collectStepRolloutSamples_labels_exact _ x₀s P S simY lams oracleOp

section Iteration

variable
  (stepOpOf : LocalDeepONet nx ny m np q withSensorLocs →
    Fin nRollout → ℕ → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx))
  (train : Finset (TrainingSample nx ny m np) →
    LocalDeepONet nx ny m np q withSensorLocs)
  (x₀s : Fin nRollout → EuclideanSpace ℝ (Fin nx))
  (P : TimePartition T h)
  (S : ∀ n : Fin P.numSteps, SensorDiscretization m (P.stepSize n))
  (simY : Fin nRollout → ∀ _ : Fin P.numSteps,
    EuclideanSpace ℝ (Fin nx) → ℝ → EuclideanSpace ℝ (Fin ny))
  (lams : Fin nRollout → EuclideanSpace ℝ (Fin np))
  (oracleOp : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin (m * ny)) →
    (Fin m → ℝ) → EuclideanSpace ℝ (Fin np) → ℝ → EuclideanSpace ℝ (Fin nx))

/-- Single DAgger aggregation step for a general rollout step-operator family `stepOpOf`. -/
@[expose] noncomputable def stepDaggerIteration
    (D_train : Finset (TrainingSample nx ny m np)) :
    Finset (TrainingSample nx ny m np) := by
  classical
  exact D_train ∪
    collectStepRolloutSamples (stepOpOf (train D_train)) x₀s P S simY lams oracleOp

/-- Multi-step DAgger aggregation for a general rollout step-operator family `stepOpOf`. -/
@[expose] noncomputable def stepDaggerAggregate
    (D_init : Finset (TrainingSample nx ny m np))
    (nIter : ℕ) : Finset (TrainingSample nx ny m np) :=
  Nat.rec D_init
    (fun _ acc ↦ stepDaggerIteration stepOpOf train x₀s P S simY lams oracleOp acc) nIter

private lemma stepDaggerAggregate_subset_succ
    (D_init : Finset (TrainingSample nx ny m np)) (k : ℕ) :
    stepDaggerAggregate stepOpOf train x₀s P S simY lams oracleOp D_init k ⊆
      stepDaggerAggregate stepOpOf train x₀s P S simY lams oracleOp D_init (k + 1) := by
  classical
  change stepDaggerAggregate stepOpOf train x₀s P S simY lams oracleOp D_init k ⊆
    stepDaggerIteration stepOpOf train x₀s P S simY lams oracleOp
      (stepDaggerAggregate stepOpOf train x₀s P S simY lams oracleOp D_init k)
  rw [stepDaggerIteration]
  exact Finset.subset_union_left

private lemma stepDaggerAggregate_mono
    (D_init : Finset (TrainingSample nx ny m np)) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    stepDaggerAggregate stepOpOf train x₀s P S simY lams oracleOp D_init k₁ ⊆
      stepDaggerAggregate stepOpOf train x₀s P S simY lams oracleOp D_init k₂ :=
  monotone_nat_of_le_succ
    (stepDaggerAggregate_subset_succ stepOpOf train x₀s P S simY lams oracleOp D_init) hk

private lemma mem_stepDaggerAggregate_of_rollout
    (D_init : Finset (TrainingSample nx ny m np))
    {k nIter : ℕ} (hk : k < nIter) (r : Fin nRollout) (n : Fin P.numSteps) :
    stepRolloutSample
      (stepOpOf
        (train (stepDaggerAggregate stepOpOf train x₀s P S simY lams oracleOp D_init k)))
      x₀s P S simY lams oracleOp r n ∈
      stepDaggerAggregate stepOpOf train x₀s P S simY lams oracleOp D_init nIter := by
  have hmem_succ :
      stepRolloutSample
        (stepOpOf
          (train (stepDaggerAggregate stepOpOf train x₀s P S simY lams oracleOp D_init k)))
        x₀s P S simY lams oracleOp r n ∈
        stepDaggerAggregate stepOpOf train x₀s P S simY lams oracleOp D_init (k + 1) := by
    classical
    change _ ∈ stepDaggerIteration stepOpOf train x₀s P S simY lams oracleOp
      (stepDaggerAggregate stepOpOf train x₀s P S simY lams oracleOp D_init k)
    rw [stepDaggerIteration]
    exact Finset.mem_union_right _
      (stepRolloutSample_mem_collectStepRolloutSamples _ x₀s P S simY lams oracleOp r n)
  exact stepDaggerAggregate_mono stepOpOf train x₀s P S simY lams oracleOp D_init hk hmem_succ

private lemma stepDaggerAggregate_labels_exact
    (D_init : Finset (TrainingSample nx ny m np))
    (hinit : ∀ s ∈ D_init,
      s.target = oracleOp s.state s.sensorValues s.sensorLocs s.params s.stepSize)
    (k : ℕ) :
    ∀ s ∈ stepDaggerAggregate stepOpOf train x₀s P S simY lams oracleOp D_init k,
      s.target = oracleOp s.state s.sensorValues s.sensorLocs s.params s.stepSize := by
  induction k with
  | zero => exact hinit
  | succ k ih =>
    intro s hs
    classical
    change s ∈ stepDaggerIteration stepOpOf train x₀s P S simY lams oracleOp
      (stepDaggerAggregate stepOpOf train x₀s P S simY lams oracleOp D_init k) at hs
    rw [stepDaggerIteration] at hs
    rcases Finset.mem_union.mp hs with hs_prev | hs_new
    · exact ih s hs_prev
    · exact collectStepRolloutSamples_labels_exact _ x₀s P S simY lams oracleOp s hs_new

end Iteration

section StandardDAgger

variable
  (train : Finset (TrainingSample nx ny m np) →
    LocalDeepONet nx ny m np q withSensorLocs)
  (x₀s : Fin nRollout → EuclideanSpace ℝ (Fin nx))
  (P : TimePartition T h)
  (S : ∀ n : Fin P.numSteps, SensorDiscretization m (P.stepSize n))
  (simY : Fin nRollout → ∀ _ : Fin P.numSteps,
    EuclideanSpace ℝ (Fin nx) → ℝ → EuclideanSpace ℝ (Fin ny))
  (lams : Fin nRollout → EuclideanSpace ℝ (Fin np))
  (oracleOp : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin (m * ny)) →
    (Fin m → ℝ) → EuclideanSpace ℝ (Fin np) → ℝ → EuclideanSpace ℝ (Fin nx))

/-- Single iteration of the closed-loop Data Aggregation (DAgger) algorithm: given a training
procedure `train` producing a `LocalDeepONet` from the current dataset `D_train`, rolls out
`nRollout` closed-loop trajectories interacting with simulator `simY` and aggregates
`D_train ∪ collectRolloutSamples (train D_train) x₀s P S simY lams oracleOp`. -/
@[expose] noncomputable def daggerIteration
    (D_train : Finset (TrainingSample nx ny m np)) :
    Finset (TrainingSample nx ny m np) :=
  stepDaggerIteration (fun D r ↦ closedLoopDeepONetStepOp D P S (simY r) (lams r))
    train x₀s P S simY lams oracleOp D_train

/-- Multi-step iterative closed-loop DAgger dataset aggregation starting from `D_init` and
executing `nIter` iterations via `Nat.rec`. -/
@[expose] noncomputable def daggerAggregate
    (D_init : Finset (TrainingSample nx ny m np))
    (nIter : ℕ) : Finset (TrainingSample nx ny m np) :=
  stepDaggerAggregate (fun D r ↦ closedLoopDeepONetStepOp D P S (simY r) (lams r))
    train x₀s P S simY lams oracleOp D_init nIter

/-- Final trained `LocalDeepONet` returned by `nIter` iterations of closed-loop DAgger
(Algorithm 3). -/
@[expose] noncomputable def daggerTrain
    (D_init : Finset (TrainingSample nx ny m np))
    (nIter : ℕ) : LocalDeepONet nx ny m np q withSensorLocs :=
  train (daggerAggregate train x₀s P S simY lams oracleOp D_init nIter)

/-- At `0` iterations, `daggerAggregate` returns the initial training dataset `D_init`. -/
@[simp]
theorem daggerAggregate_zero
    (D_init : Finset (TrainingSample nx ny m np)) :
    daggerAggregate train x₀s P S simY lams oracleOp D_init 0 = D_init := rfl

/-- Recursive step relation for `daggerAggregate`. -/
@[simp]
theorem daggerAggregate_succ
    (D_init : Finset (TrainingSample nx ny m np)) (k : ℕ) :
    daggerAggregate train x₀s P S simY lams oracleOp D_init (k + 1) =
      daggerIteration train x₀s P S simY lams oracleOp
        (daggerAggregate train x₀s P S simY lams oracleOp D_init k) := rfl

/-- Single-step inclusion invariant of DAgger: the aggregated dataset at iteration `k` is a subset
of the dataset at iteration `k + 1`. -/
theorem daggerAggregate_subset_succ
    (D_init : Finset (TrainingSample nx ny m np)) (k : ℕ) :
    daggerAggregate train x₀s P S simY lams oracleOp D_init k ⊆
      daggerAggregate train x₀s P S simY lams oracleOp D_init (k + 1) :=
  stepDaggerAggregate_subset_succ _ train x₀s P S simY lams oracleOp D_init k

/-- Monotonicity of `daggerAggregate` with respect to iteration count: `k₁ ≤ k₂` implies
`daggerAggregate ... k₁ ⊆ daggerAggregate ... k₂`. -/
theorem daggerAggregate_mono
    (D_init : Finset (TrainingSample nx ny m np)) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    daggerAggregate train x₀s P S simY lams oracleOp D_init k₁ ⊆
      daggerAggregate train x₀s P S simY lams oracleOp D_init k₂ :=
  stepDaggerAggregate_mono _ train x₀s P S simY lams oracleOp D_init hk

/-- Retention of initial training data across all iterations of DAgger:
`D_init ⊆ daggerAggregate ... k`. -/
theorem init_subset_daggerAggregate
    (D_init : Finset (TrainingSample nx ny m np)) (k : ℕ) :
    D_init ⊆ daggerAggregate train x₀s P S simY lams oracleOp D_init k :=
  daggerAggregate_mono train x₀s P S simY lams oracleOp D_init (Nat.zero_le k)

/-- Monotonicity of dataset cardinality across DAgger iterations:
`k₁ ≤ k₂ → (daggerAggregate ... k₁).card ≤ (daggerAggregate ... k₂).card`. -/
theorem card_daggerAggregate_mono
    (D_init : Finset (TrainingSample nx ny m np)) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    (daggerAggregate train x₀s P S simY lams oracleOp D_init k₁).card ≤
      (daggerAggregate train x₀s P S simY lams oracleOp D_init k₂).card :=
  Finset.card_le_card (daggerAggregate_mono train x₀s P S simY lams oracleOp D_init hk)

/-- Every sample generated by any closed-loop rollout `r : Fin nRollout` at step
`n : Fin P.numSteps` during iteration `k < nIter` is retained in `daggerAggregate ... nIter`. -/
theorem mem_daggerAggregate_of_rollout
    (D_init : Finset (TrainingSample nx ny m np))
    {k nIter : ℕ} (hk : k < nIter) (r : Fin nRollout) (n : Fin P.numSteps) :
    rolloutSample (train (daggerAggregate train x₀s P S simY lams oracleOp D_init k))
      x₀s P S simY lams oracleOp r n ∈
      daggerAggregate train x₀s P S simY lams oracleOp D_init nIter :=
  mem_stepDaggerAggregate_of_rollout
    (fun D r ↦ closedLoopDeepONetStepOp D P S (simY r) (lams r))
    train x₀s P S simY lams oracleOp D_init hk r n

/-- Label consistency invariant of DAgger: if every sample in `D_init` carries the ground-truth
label assigned by `oracleOp`, then every sample in `daggerAggregate ... k` carries the exact
ground-truth label assigned by `oracleOp`. -/
theorem daggerAggregate_labels_exact
    (D_init : Finset (TrainingSample nx ny m np))
    (hinit : ∀ s ∈ D_init,
      s.target = oracleOp s.state s.sensorValues s.sensorLocs s.params s.stepSize)
    (k : ℕ) :
    ∀ s ∈ daggerAggregate train x₀s P S simY lams oracleOp D_init k,
      s.target = oracleOp s.state s.sensorValues s.sensorLocs s.params s.stepSize :=
  stepDaggerAggregate_labels_exact _ train x₀s P S simY lams oracleOp D_init hinit k

/-- If `D` achieves zero empirical training loss on an indexed enumeration of
`daggerAggregate ... k` and `D_init` is labeled by `oracleOp`, then `D.eval` matches `oracleOp` on
every sample in `daggerAggregate ... k`. -/
theorem eval_eq_oracleOp_of_daggerAggregate_loss_eq_zero
    {N : ℕ} (D_init : Finset (TrainingSample nx ny m np))
    (hinit : ∀ s ∈ D_init,
      s.target = oracleOp s.state s.sensorValues s.sensorLocs s.params s.stepSize)
    (k : ℕ) (hN : 0 < N) (samples : Fin N → TrainingSample nx ny m np)
    (hrange : ∀ s ∈ daggerAggregate train x₀s P S simY lams oracleOp D_init k,
      ∃ j : Fin N, samples j = s)
    (D : LocalDeepONet nx ny m np q withSensorLocs)
    (hloss : deepONetTrainingLoss samples D = 0) :
    ∀ s ∈ daggerAggregate train x₀s P S simY lams oracleOp D_init k,
      D.eval s.state s.sensorValues s.sensorLocs s.params s.stepSize =
        oracleOp s.state s.sensorValues s.sensorLocs s.params s.stepSize := by
  intro s hs
  rcases hrange s hs with ⟨j, hj⟩
  have hmatch := (deepONetTrainingLoss_eq_zero_iff hN samples D).mp hloss j
  rw [hj] at hmatch
  exact hmatch.trans
    (daggerAggregate_labels_exact train x₀s P S simY lams oracleOp D_init hinit k s hs)

end StandardDAgger

/-- Single closed-loop rollout sample generated by the residual DeepONet numerical scheme with
approximate operator `approxOp r` and trained residual DeepONet `D` interacting with simulator
`simY`, labeled by `oracleOp`. -/
noncomputable def residualRolloutSample
    (approxOp : Fin nRollout → ℕ → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx))
    (D : LocalDeepONet nx ny m np q withSensorLocs)
    (x₀s : Fin nRollout → EuclideanSpace ℝ (Fin nx))
    (P : TimePartition T h)
    (S : ∀ n : Fin P.numSteps, SensorDiscretization m (P.stepSize n))
    (simY : Fin nRollout → ∀ _ : Fin P.numSteps,
      EuclideanSpace ℝ (Fin nx) → ℝ → EuclideanSpace ℝ (Fin ny))
    (lams : Fin nRollout → EuclideanSpace ℝ (Fin np))
    (oracleOp : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin (m * ny)) →
      (Fin m → ℝ) → EuclideanSpace ℝ (Fin np) → ℝ → EuclideanSpace ℝ (Fin nx))
    (r : Fin nRollout) (n : Fin P.numSteps) :
    TrainingSample nx ny m np :=
  stepRolloutSample (fun r ↦ closedLoopResidualDeepONetStepOp (approxOp r) D P S (simY r) (lams r))
    x₀s P S simY lams oracleOp r n

/-- Collect the finite dataset of closed-loop rollout points visited by the residual DeepONet
numerical scheme with approximate operator `approxOp r` and trained residual DeepONet `D`
interacting with simulator `simY`, labeled by `oracleOp`. -/
noncomputable def collectResidualRolloutSamples
    (approxOp : Fin nRollout → ℕ → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx))
    (D : LocalDeepONet nx ny m np q withSensorLocs)
    (x₀s : Fin nRollout → EuclideanSpace ℝ (Fin nx))
    (P : TimePartition T h)
    (S : ∀ n : Fin P.numSteps, SensorDiscretization m (P.stepSize n))
    (simY : Fin nRollout → ∀ _ : Fin P.numSteps,
      EuclideanSpace ℝ (Fin nx) → ℝ → EuclideanSpace ℝ (Fin ny))
    (lams : Fin nRollout → EuclideanSpace ℝ (Fin np))
    (oracleOp : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin (m * ny)) →
      (Fin m → ℝ) → EuclideanSpace ℝ (Fin np) → ℝ → EuclideanSpace ℝ (Fin nx)) :
    Finset (TrainingSample nx ny m np) :=
  collectStepRolloutSamples
    (fun r ↦ closedLoopResidualDeepONetStepOp (approxOp r) D P S (simY r) (lams r))
    x₀s P S simY lams oracleOp

section ResidualDAgger

variable
  (approxOp : Fin nRollout → ℕ → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx))
  (train : Finset (TrainingSample nx ny m np) →
    LocalDeepONet nx ny m np q withSensorLocs)
  (x₀s : Fin nRollout → EuclideanSpace ℝ (Fin nx))
  (P : TimePartition T h)
  (S : ∀ n : Fin P.numSteps, SensorDiscretization m (P.stepSize n))
  (simY : Fin nRollout → ∀ _ : Fin P.numSteps,
    EuclideanSpace ℝ (Fin nx) → ℝ → EuclideanSpace ℝ (Fin ny))
  (lams : Fin nRollout → EuclideanSpace ℝ (Fin np))
  (oracleOp : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin (m * ny)) →
    (Fin m → ℝ) → EuclideanSpace ℝ (Fin np) → ℝ → EuclideanSpace ℝ (Fin nx))

/-- Single DAgger iteration using the closed-loop residual DeepONet rollout scheme. -/
noncomputable def residualDaggerIteration
    (D_train : Finset (TrainingSample nx ny m np)) :
    Finset (TrainingSample nx ny m np) :=
  stepDaggerIteration
    (fun D r ↦ closedLoopResidualDeepONetStepOp (approxOp r) D P S (simY r) (lams r))
    train x₀s P S simY lams oracleOp D_train

/-- Multi-step iterative closed-loop DAgger aggregation using the residual DeepONet rollout
scheme. -/
noncomputable def residualDaggerAggregate
    (D_init : Finset (TrainingSample nx ny m np))
    (nIter : ℕ) : Finset (TrainingSample nx ny m np) :=
  stepDaggerAggregate
    (fun D r ↦ closedLoopResidualDeepONetStepOp (approxOp r) D P S (simY r) (lams r))
    train x₀s P S simY lams oracleOp D_init nIter

/-- Final trained residual `LocalDeepONet` returned by `nIter` iterations of closed-loop
residual DAgger (Algorithm 3). -/
noncomputable def residualDaggerTrain
    (D_init : Finset (TrainingSample nx ny m np))
    (nIter : ℕ) : LocalDeepONet nx ny m np q withSensorLocs :=
  train (residualDaggerAggregate approxOp train x₀s P S simY lams oracleOp D_init nIter)

/-- Monotonicity of `residualDaggerAggregate` with respect to iteration count. -/
theorem residualDaggerAggregate_mono
    (D_init : Finset (TrainingSample nx ny m np)) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    residualDaggerAggregate approxOp train x₀s P S simY lams oracleOp D_init k₁ ⊆
      residualDaggerAggregate approxOp train x₀s P S simY lams oracleOp D_init k₂ :=
  stepDaggerAggregate_mono _ train x₀s P S simY lams oracleOp D_init hk

/-- Every sample generated by any residual rollout `r` at step `n` during iteration `k < nIter`
lies in `residualDaggerAggregate ... nIter`. -/
theorem mem_residualDaggerAggregate_of_rollout
    (D_init : Finset (TrainingSample nx ny m np))
    {k nIter : ℕ} (hk : k < nIter) (r : Fin nRollout) (n : Fin P.numSteps) :
    residualRolloutSample approxOp
      (train
        (residualDaggerAggregate approxOp train x₀s P S simY lams oracleOp D_init k))
      x₀s P S simY lams oracleOp r n ∈
      residualDaggerAggregate approxOp train x₀s P S simY lams oracleOp D_init nIter :=
  mem_stepDaggerAggregate_of_rollout
    (fun D r ↦ closedLoopResidualDeepONetStepOp (approxOp r) D P S (simY r) (lams r))
    train x₀s P S simY lams oracleOp D_init hk r n

/-- Label consistency invariant for `residualDaggerAggregate`. -/
theorem residualDaggerAggregate_labels_exact
    (D_init : Finset (TrainingSample nx ny m np))
    (hinit : ∀ s ∈ D_init,
      s.target = oracleOp s.state s.sensorValues s.sensorLocs s.params s.stepSize)
    (k : ℕ) :
    ∀ s ∈ residualDaggerAggregate approxOp train x₀s P S simY lams oracleOp D_init k,
      s.target = oracleOp s.state s.sensorValues s.sensorLocs s.params s.stepSize :=
  stepDaggerAggregate_labels_exact _ train x₀s P S simY lams oracleOp D_init hinit k

end ResidualDAgger

end DAgger

/-! ### 2. Non-Vacuity Witnesses -/

section NonVacuity

private def witnessBranchLayer : NeuralNetwork.AffineLayer 4 1 :=
  ⟨Matrix.of fun _ j ↦ if j.val = 1 then 1 else 0, 0⟩

private def witnessTrunkLayer : NeuralNetwork.AffineLayer 1 1 :=
  ⟨Matrix.of fun _ _ ↦ 1, 0⟩

private noncomputable def witnessResidualNet : LocalDeepONet 1 1 1 1 1 true where
  net :=
    ⟨⟨4, 1, NeuralNetwork.ANNChain.single witnessBranchLayer⟩,
     ⟨1, 1, NeuralNetwork.ANNChain.single witnessTrunkLayer⟩,
     rfl, rfl, rfl, rfl⟩
  act := id

private lemma witnessResidualNet_eval_apply
    (x yFlat : EuclideanSpace ℝ (Fin 1)) (locs : Fin 1 → ℝ)
    (lam : EuclideanSpace ℝ (Fin 1)) (hn : ℝ) :
    witnessResidualNet.eval x yFlat locs lam hn 0 = yFlat 0 * hn := by
  have hpair : finProdFinEquiv ((0 : Fin 1), (0 : Fin 1)) = (0 : Fin 1) := rfl
  rw [LocalDeepONet.eval_apply, Fin.sum_univ_one, hpair]
  have henc1 : encodeBranchInput (ny := 1) true x yFlat locs lam 1 = yFlat 0 := by
    have h1 : (1 : Fin 4) = Fin.castAdd 1 (Fin.castAdd 1 (Fin.natAdd 1 (0 : Fin 1))) := rfl
    rw [h1, encodeBranchInput_true, Fin.append_left, Fin.append_left, Fin.append_right]
  have hb : witnessResidualNet.net.branchEval id
      (encodeBranchInput (ny := 1) true x yFlat locs lam) 0 = yFlat 0 := by
    simp [DeepOperator.DeepONet.branchEval_def, witnessResidualNet, witnessBranchLayer,
      Matrix.mulVec, dotProduct, Fin.sum_univ_four, henc1]
  have ht : witnessResidualNet.net.trunkEval id
      (WithLp.toLp 2 fun _ : Fin 1 ↦ hn) 0 = hn := by
    simp [DeepOperator.DeepONet.trunkEval_def, witnessResidualNet, witnessTrunkLayer,
      Matrix.mulVec, dotProduct]
  have hact : witnessResidualNet.act = id := rfl
  rw [hact, hb, ht]

/-- Non-vacuity witness establishing that for concrete nonautonomous vector fields `f ≠ fApprox`
with constant unit forcing `y(t) = 1`:
1. `residualOp f fApprox` is strictly nonzero (`residualOp ≠ 0`);
2. `residualDeepONetScheme` with an explicit `LocalDeepONet` recovers `solutionOp` exactly at all
   partition nodes; and
3. `daggerAggregate` strictly expands the training dataset
   (`D_init.card < (daggerAggregate ... 1).card`) while preserving exact oracle labels. -/
theorem exists_nontrivial_residualOp_and_daggerAggregate :
    ∃ (f fApprox : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) →
        EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (P : TimePartition 1 1)
      (S : ∀ n : Fin P.numSteps, SensorDiscretization 1 (P.stepSize n))
      (x₀ : EuclideanSpace ℝ (Fin 1)) (y : ℝ → EuclideanSpace ℝ (Fin 1))
      (lam : EuclideanSpace ℝ (Fin 1))
      (approxOp : ℕ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (D : LocalDeepONet 1 1 1 1 1 true)
      (D_init : Finset (TrainingSample 1 1 1 1))
      (oracleOp : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) →
        (Fin 1 → ℝ) → EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1)),
      residualOp f fApprox 1 x₀ y lam 1 ≠ 0 ∧
      (∀ k : Fin (P.numSteps + 1),
        residualDeepONetScheme approxOp D P S x₀ y lam k.val =
          solutionOp f 1 x₀ y lam (P.node k)) ∧
      D_init.card <
        (daggerAggregate (fun _ ↦ D) (fun _ : Fin 1 ↦ x₀) P S (openLoopSimY P (fun _ ↦ y))
          (fun _ ↦ lam) oracleOp D_init 1).card := by
  let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) →
      EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ yv _ ↦ yv
  let fApprox : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) →
      EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ _ _ ↦ 0
  let P : TimePartition 1 1 :=
    { numSteps := 1
      numSteps_pos := Nat.one_pos
      node := fun k ↦ (k.val : ℝ)
      node_zero := by simp
      node_last := Nat.cast_one
      node_lt_succ := fun n ↦ by simp
      stepSize_le := fun n ↦ by simp }
  let S : ∀ n : Fin P.numSteps, SensorDiscretization 1 (P.stepSize n) :=
    fun n ↦ SensorDiscretization.zeroOrder (P.stepSize n) (P.stepSize_nonneg n)
  let x₀ : EuclideanSpace ℝ (Fin 1) := 0
  let y : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 ![1]
  let lam : EuclideanSpace ℝ (Fin 1) := 0
  let approxOp : ℕ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ z ↦ z
  let oracleOp : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) →
      (Fin 1 → ℝ) → EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) :=
    fun z yFlat _ _ hn ↦ z + hn • yFlat
  have hf_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ f p.2 (y p.1) lam)
      (Set.Icc 0 1 ×ˢ Set.univ) := by fun_prop
  have hf_lip : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x₁ x₂,
      ‖f x₁ (y s) lam - f x₂ (y s) lam‖ ≤ 0 * ‖x₁ - x₂‖ := by
    intro s _ x₁ x₂; simp [f]
  have hsol_f : ∀ z : EuclideanSpace ℝ (Fin 1), ∀ hn : ℝ, 0 ≤ hn →
      localSolutionOp f hn z (fun _ ↦ WithLp.toLp 2 ![1]) lam hn =
        z + hn • WithLp.toLp 2 ![1] := by
    intro z hn hhn
    have hcont' : ContinuousOn
        (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ f p.2 (WithLp.toLp 2 ![1]) lam)
        (Set.Icc 0 hn ×ˢ Set.univ) := by fun_prop
    have hlip' : ∀ s ∈ Set.Icc 0 hn, ∀ w₁ w₂,
        ‖f w₁ (WithLp.toLp 2 ![1]) lam - f w₂ (WithLp.toLp 2 ![1]) lam‖ ≤ 0 * ‖w₁ - w₂‖ := by
      intro s _ w₁ w₂; simp [f]
    have huniq := eq_localSolutionOp_of_hasDerivWithinAt f hhn z
      (fun _ ↦ WithLp.toLp 2 ![1]) lam hcont' hlip'
      (w := fun τ ↦ z + τ • WithLp.toLp 2 ![1]) (by simp)
      (fun τ _ ↦ by
        simpa [f] using
          (((hasDerivAt_id τ).smul_const (WithLp.toLp 2 ![1])).const_add z).hasDerivWithinAt)
    exact (huniq ⟨hhn, le_rfl⟩).symm
  have hsol_approx : ∀ z : EuclideanSpace ℝ (Fin 1), ∀ hn : ℝ, 0 ≤ hn →
      approxModelLocalOp fApprox hn z (fun _ ↦ WithLp.toLp 2 ![1]) lam hn = z := by
    intro z hn hhn
    have hcont' : ContinuousOn
        (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ fApprox p.2 (WithLp.toLp 2 ![1]) lam)
        (Set.Icc 0 hn ×ˢ Set.univ) := by fun_prop
    have hlip' : ∀ s ∈ Set.Icc 0 hn, ∀ w₁ w₂,
        ‖fApprox w₁ (WithLp.toLp 2 ![1]) lam - fApprox w₂ (WithLp.toLp 2 ![1]) lam‖ ≤
          0 * ‖w₁ - w₂‖ := by
      intro s _ w₁ w₂; simp [fApprox]
    have huniq := eq_localSolutionOp_of_hasDerivWithinAt fApprox hhn z
      (fun _ ↦ WithLp.toLp 2 ![1]) lam hcont' hlip'
      (w := fun _ ↦ z) rfl (fun τ _ ↦ by simpa [fApprox] using hasDerivWithinAt_const τ _ z)
    rw [approxModelLocalOp_def]
    exact (huniq ⟨hhn, le_rfl⟩).symm
  refine ⟨f, fApprox, P, S, x₀, y, lam, approxOp, witnessResidualNet, ∅, oracleOp, ?_, ?_, ?_⟩
  · have hres1 : residualOp f fApprox 1 x₀ y lam 1 = WithLp.toLp 2 ![1] := by
      rw [residualOp_eq_sub_approx]
      have h1 : localSolutionOp f 1 x₀ y lam 1 = x₀ + (1 : ℝ) • WithLp.toLp 2 ![1] :=
        hsol_f x₀ 1 zero_le_one
      have h2 : approxModelLocalOp fApprox 1 x₀ y lam 1 = x₀ := hsol_approx x₀ 1 zero_le_one
      rw [h1, h2]
      simp [x₀]
    rw [hres1]
    intro hzero
    have hcoord : (WithLp.toLp 2 ![1] : EuclideanSpace ℝ (Fin 1)) 0 = 0 := by rw [hzero]; rfl
    have hone : (WithLp.toLp 2 ![1] : EuclideanSpace ℝ (Fin 1)) 0 = 1 := rfl
    linarith
  · refine residualDeepONetScheme_eq_solutionOp_of_exact f fApprox P S x₀ y lam hf_cont hf_lip
      approxOp (fun n z ↦ (hsol_approx z (P.stepSize n) (P.stepSize_nonneg n)).symm)
      witnessResidualNet (fun n z ↦ ?_)
    have hstep1 : P.stepSize n = 1 := by
      rw [Fin.eq_zero n, P.stepSize_def]
      simp [P]
    have hy_eq : (fun s ↦ y (P.node n.castSucc + s)) = fun _ ↦ WithLp.toLp 2 ![1] := rfl
    ext i
    rw [Fin.eq_zero i]
    have hyflat0 : flattenSensors (sampleSensors (S n) y (P.node n.castSucc)) 0 = 1 := by
      have h0 : (0 : Fin (1 * 1)) = finProdFinEquiv ((0 : Fin 1), (0 : Fin 1)) := rfl
      rw [h0, flattenSensors_finProdFinEquiv, sampleSensors_apply]
      rfl
    have heval : (witnessResidualNet.eval z
        (flattenSensors (sampleSensors (S n) y (P.node n.castSucc)))
        (S n).loc lam (P.stepSize n)) 0 = 1 := by
      rw [witnessResidualNet_eval_apply, hyflat0, hstep1, one_mul]
    have hrhs : (residualOp f fApprox (P.stepSize n) z
        (fun s ↦ y (P.node n.castSucc + s)) lam (P.stepSize n)) 0 = 1 := by
      rw [residualOp_eq_sub_approx, hy_eq]
      conv_lhs =>
        arg 1
        rw [hstep1, hsol_f z 1 zero_le_one, hsol_approx z 1 zero_le_one, add_sub_cancel_left]
      simp
    exact heval.trans hrhs.symm
  · classical
    rw [daggerAggregate_succ, daggerAggregate_zero, daggerIteration, stepDaggerIteration,
      Finset.empty_union, Finset.card_empty, Finset.card_pos]
    exact ⟨_, stepRolloutSample_mem_collectStepRolloutSamples _
      (fun _ : Fin 1 ↦ x₀) P S (openLoopSimY P (fun _ ↦ y)) (fun _ ↦ lam) oracleOp
      0 ⟨0, Nat.one_pos⟩⟩

/-- Closed-loop DAgger witness: when the simulator coupling `simY` depends on the predicted state
(`simY _ _ z _ = z`), distinct DeepONet networks `D₁, D₂` induce distinct closed-loop rollout
trajectories and distinct simulator-feedback sensor observations `sample.sensorValues` at step `1`,
demonstrating genuine closed-loop distributional shift in `daggerAggregate`. -/
theorem exists_closedLoop_daggerAggregate_feedback :
    ∃ (P : TimePartition (2 * (1 : ℝ)) 1)
      (S : ∀ n : Fin P.numSteps, SensorDiscretization 1 (P.stepSize n))
      (simY : Fin 1 → ∀ _ : Fin P.numSteps,
        EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1))
      (x₀s : Fin 1 → EuclideanSpace ℝ (Fin 1))
      (lams : Fin 1 → EuclideanSpace ℝ (Fin 1))
      (oracleOp : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) →
        (Fin 1 → ℝ) → EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1))
      (D₁ D₂ : LocalDeepONet 1 1 1 1 1 true)
      (n1 : Fin P.numSteps),
      (∀ r n z s, simY r n z s = z) ∧
      (rolloutSample D₁ x₀s P S simY lams oracleOp 0 n1).sensorValues ≠
        (rolloutSample D₂ x₀s P S simY lams oracleOp 0 n1).sensorValues ∧
      (rolloutSample D₁ x₀s P S simY lams oracleOp 0 n1) ∈
        daggerAggregate (fun _ ↦ D₁) x₀s P S simY lams oracleOp ∅ 1 ∧
      (rolloutSample D₂ x₀s P S simY lams oracleOp 0 n1) ∈
        daggerAggregate (fun _ ↦ D₂) x₀s P S simY lams oracleOp ∅ 1 := by
  let P : TimePartition (2 * (1 : ℝ)) 1 :=
    TimePartition.uniform 2 (by norm_num) (1 : ℝ) (by norm_num)
  let S : ∀ n : Fin P.numSteps, SensorDiscretization 1 (P.stepSize n) :=
    fun n ↦ SensorDiscretization.zeroOrder (P.stepSize n) (P.stepSize_nonneg n)
  let simY : Fin 1 → ∀ _ : Fin P.numSteps,
      EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) :=
    fun _ _ z _ ↦ z
  let x₀s : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let lams : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let oracleOp : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) →
      (Fin 1 → ℝ) → EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) :=
    fun z yFlat _ _ _ ↦ z + yFlat
  let D₁ : LocalDeepONet 1 1 1 1 1 true :=
    { net := ⟨⟨4, 1, NeuralNetwork.ANNChain.single ⟨0, fun _ ↦ 0⟩⟩,
              ⟨1, 1, NeuralNetwork.ANNChain.single ⟨0, fun _ ↦ 0⟩⟩, rfl, rfl, rfl, rfl⟩
      act := id }
  let D₂ : LocalDeepONet 1 1 1 1 1 true :=
    { net := ⟨⟨4, 1, NeuralNetwork.ANNChain.single ⟨0, fun _ ↦ 1⟩⟩,
              ⟨1, 1, NeuralNetwork.ANNChain.single ⟨0, fun _ ↦ 1⟩⟩, rfl, rfl, rfl, rfl⟩
      act := id }
  let n1 : Fin P.numSteps := ⟨1, Nat.one_lt_two⟩
  refine ⟨P, S, simY, x₀s, lams, oracleOp, D₁, D₂, n1, fun _ _ _ _ ↦ rfl, ?_⟩
  let n0 : Fin P.numSteps := ⟨0, Nat.zero_lt_two⟩
  have hfin : (finProdFinEquiv ((0 : Fin 1), (0 : Fin 1)) : Fin 1) = 0 := rfl
  have h1 : (rolloutSample D₁ x₀s P S simY lams oracleOp 0 n1).sensorValues = 0 := by
    ext i
    rw [Fin.eq_zero i]
    dsimp only [rolloutSample, stepRolloutSample]
    have h0 : (0 : Fin (1 * 1)) = finProdFinEquiv ((0 : Fin 1), (0 : Fin 1)) := rfl
    rw [h0, flattenSensors_finProdFinEquiv, sampleSensors_apply]
    dsimp only [simY]
    rw [hfin]
    change (deepONetScheme (closedLoopDeepONetStepOp D₁ P S (simY 0) (lams 0)) (x₀s 0) 1) 0 = 0
    rw [deepONetScheme_succ, deepONetScheme_zero]
    change (closedLoopDeepONetStepOp D₁ P S (simY 0) (lams 0) n0.val (x₀s 0)) 0 = 0
    rw [closedLoopDeepONetStepOp_lt]
    change (D₁.eval 0 (flattenSensors (sampleSensors (S n0) (simY 0 n0 0) 0))
      (S n0).loc 0 (P.stepSize n0)) 0 = 0
    rw [LocalDeepONet.eval_apply, Fin.sum_univ_one]
    simp [DeepOperator.DeepONet.branchEval_def, DeepOperator.DeepONet.trunkEval_def, D₁]
  have h2 : (rolloutSample D₂ x₀s P S simY lams oracleOp 0 n1).sensorValues =
      WithLp.toLp 2 ![1] := by
    ext i
    rw [Fin.eq_zero i]
    dsimp only [rolloutSample, stepRolloutSample]
    have h0 : (0 : Fin (1 * 1)) = finProdFinEquiv ((0 : Fin 1), (0 : Fin 1)) := rfl
    rw [h0, flattenSensors_finProdFinEquiv, sampleSensors_apply]
    dsimp only [simY]
    rw [hfin]
    change (deepONetScheme (closedLoopDeepONetStepOp D₂ P S (simY 0) (lams 0)) (x₀s 0) 1) 0 = 1
    rw [deepONetScheme_succ, deepONetScheme_zero]
    change (closedLoopDeepONetStepOp D₂ P S (simY 0) (lams 0) n0.val (x₀s 0)) 0 = 1
    rw [closedLoopDeepONetStepOp_lt]
    change (D₂.eval 0 (flattenSensors (sampleSensors (S n0) (simY 0 n0 0) 0))
      (S n0).loc 0 (P.stepSize n0)) 0 = 1
    rw [LocalDeepONet.eval_apply, Fin.sum_univ_one]
    simp [DeepOperator.DeepONet.branchEval_def, DeepOperator.DeepONet.trunkEval_def, D₂]
  refine ⟨?_, ?_, ?_⟩
  · rw [h1, h2]
    intro heq
    have hcoord :
        (0 : EuclideanSpace ℝ (Fin 1)) 0 =
          (WithLp.toLp 2 ![1] : EuclideanSpace ℝ (Fin 1)) 0 :=
      congrArg (fun v ↦ v 0) heq
    norm_num at hcoord
  · exact mem_daggerAggregate_of_rollout (fun _ ↦ D₁) x₀s P S simY lams oracleOp ∅
      Nat.zero_lt_one 0 n1
  · exact mem_daggerAggregate_of_rollout (fun _ ↦ D₂) x₀s P S simY lams oracleOp ∅
      Nat.zero_lt_one 0 n1

end NonVacuity

end Papers.arxiv_2301_12538
