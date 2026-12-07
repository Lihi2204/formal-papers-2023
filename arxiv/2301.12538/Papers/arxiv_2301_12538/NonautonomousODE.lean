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

public import PaperLib.Analysis.ODE.NonautonomousFlow
public import PaperLib.NumericalAnalysis.DeepOperator.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.NumericalAnalysis.DeepOperator.BoundaryEnforcement
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Nonautonomous ODEs and Local Deep Operator Learning for Synchronous Generators

This module formalizes under standard Lean axioms the mathematical problem formulation and local
Deep Operator Network (DeepONet) framework from Sections 2 and 3 of Moya, Mollaali, Lin, and Yue
(*On Approximating the Dynamic Response of Synchronous Generators via Operator Learning: A Step
Towards Building Deep Operator-based Power Grid Simulators*, `arXiv:2301.12538v2`):

1. **Time partitions (`TimePartition`)**: finite strictly increasing partitions
   `0 = t_0 < t_1 < ... < t_M = T` with positive step sizes `h_n = t_{n+1} - t_n ≤ h`, positivity
   of `h` and `T`, node monotonicity, telescoping step-size sums, and uniform partitions.
2. **Multi-machine differential-algebraic equations (`MultiMachineDAE`)**: coupled generator
   differential dynamics, stator `d-q` algebraic interface maps, and network algebraic constraints,
   together with solution predicates and reduction to controlled ODEs.
3. **Nonautonomous initial value problems and exact solution operator (`solutionOp`)**: controlled
   and autonomous-input nonautonomous IVPs on `EuclideanSpace ℝ (Fin nx)`, canonical flow
   realization via `ODE.nonautFlow`, continuity, Picard integral representation, within-interval
   and interior differentiability, uniqueness, and subinterval restriction on `[t_n, t_n + h_n]`.
4. **Sensor discretizations and local solution operators (`SensorDiscretization`,
   `localSolutionOp`, `localZeroOrderOp`, `incrementalLocalOp`)**: per-step relative sensor grids
   in `[0, h_n]`, sensor sampling and Euclidean flattening via `finProdFinEquiv`, singleton
   reduction for `m = 1`, local flow and zero-order hold operators, and `G_Δ = G - id`.
5. **Local DeepONet architecture, training loss, and recursive scheme (`LocalDeepONet`,
   `deepONetTrainingLoss`, `deepONetScheme`)**: branch–trunk architecture with optional relative
   sensor-location concatenation, coordinatewise dot-product readout, continuity, empirical mean
   squared error training loss with nonnegativity and global minimality of exact interpolants, the
   recursive time-stepping scheme (Algorithm 1) with per-step sensor discretizations and closed-loop
   simulator coupling, exact trajectory recovery theorems, and a `Real.tanh` architectural witness.

## Main declarations

- **Time partitions**: `TimePartition`, `TimePartition.stepSize`, `TimePartition.stepSize_pos`,
  `TimePartition.stepSize_nonneg`, `TimePartition.stepSize_le_h`, `TimePartition.h_pos`,
  `TimePartition.T_pos`, `TimePartition.strictMono_node`, `TimePartition.node_mem_Icc`,
  `TimePartition.sum_stepSize_eq_T`, `TimePartition.node_eq_sum_stepSize`,
  `TimePartition.uniform`.
- **Multi-machine DAE**: `MultiMachineDAE`, `IsMultiMachineDAESolution`,
  `IsMultiMachineDAESolution.hasDerivWithinAt_reduced`.
- **Nonautonomous IVP & exact flow**: `IsControlledIVPSolution`, `IsNonautonomousIVPSolution`,
  `solutionOp`, `solutionOp_def`, `solutionOp_zero`, `continuousOn_solutionOp`,
  `solutionOp_eq_integral`, `hasDerivWithinAt_solutionOp`, `hasDerivAt_solutionOp`,
  `eq_solutionOp_of_hasDerivWithinAt`, `solutionOp_subinterval_eq`.
- **Sensor discretization & local operators**: `SensorDiscretization`,
  `SensorDiscretization.zeroOrder`, `SensorDiscretization.ofUniform`,
  `node_add_sensorLoc_mem_Icc`, `sampleSensors`, `flattenSensors`, `sampleSensors_one_eq`,
  `localSolutionOp`, `localZeroOrderOp`, `localSolutionOp_zero`, `localSolutionOp_eq_integral`,
  `hasDerivWithinAt_localSolutionOp`, `eq_localSolutionOp_of_hasDerivWithinAt`,
  `incrementalLocalOp`, `localSolutionOp_eq_add_incremental`.
- **Local DeepONet & recursive scheme**: `LocalDeepONet`, `encodeBranchInput`,
  `LocalDeepONet.eval`, `LocalDeepONet.eval_apply`, `LocalDeepONet.continuous_eval`,
  `TrainingSample`, `deepONetTrainingLoss`, `deepONetTrainingLoss_nonneg`,
  `deepONetTrainingLoss_eq_zero_iff`, `isMinOn_deepONetTrainingLoss_of_exact`, `deepONetScheme`,
  `closedLoopDeepONetStepOp`, `deepONetStepOp`, `incrementalDeepONetStepOp`,
  `deepONetScheme_eq_solutionOp_of_exact`, `deepONetScheme_incremental_eq_solutionOp_of_exact`,
  `exists_nontrivial_localDeepONet`.

## Source correspondence

- Section 2 (*Problem Formulation*): `MultiMachineDAE`, `IsMultiMachineDAESolution`,
  `IsControlledIVPSolution`, `IsNonautonomousIVPSolution`, `solutionOp`, `solutionOp_eq_integral`,
  `localZeroOrderOp`.
- Section 3 (*The Deep Operator Learning Framework*): `SensorDiscretization`, `sampleSensors`,
  `flattenSensors`, `sampleSensors_one_eq`, `localSolutionOp`, `incrementalLocalOp`,
  `localSolutionOp_eq_add_incremental`, `LocalDeepONet`, `encodeBranchInput`,
  `LocalDeepONet.eval`, `LocalDeepONet.eval_apply`, `TrainingSample`, `deepONetTrainingLoss`,
  `TimePartition`, `deepONetScheme`, `deepONetStepOp`, `incrementalDeepONetStepOp`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_12538

/-! ### 1. Time Partitions -/

section TimePartition

/-- A finite strictly increasing partition `0 = t_0 < t_1 < ... < t_M = T` of `[0, T]` with
positive number of steps `numSteps` and step sizes bounded above by `h`. -/
structure TimePartition (T h : ℝ) where
  /-- Number of time steps `M ≥ 1` in the partition. -/
  numSteps : ℕ
  /-- Positivity of the step count `0 < M`. -/
  numSteps_pos : 0 < numSteps
  /-- Partition grid nodes `t_0, t_1, ..., t_M`. -/
  node : Fin (numSteps + 1) → ℝ
  /-- Left endpoint condition `t_0 = 0`. -/
  node_zero : node 0 = 0
  /-- Right endpoint condition `t_M = T`. -/
  node_last : node ⟨numSteps, Nat.lt_succ_self numSteps⟩ = T
  /-- Strict monotonicity across consecutive nodes `t_n < t_{n+1}`. -/
  node_lt_succ : ∀ n : Fin numSteps, node n.castSucc < node n.succ
  /-- Maximum step-size bound `t_{n+1} - t_n ≤ h`. -/
  stepSize_le : ∀ n : Fin numSteps, node n.succ - node n.castSucc ≤ h

namespace TimePartition

/-- The `n`-th step size `h_n = t_{n+1} - t_n` of a time partition `P`. -/
@[expose] def stepSize {T h : ℝ} (P : TimePartition T h) (n : Fin P.numSteps) : ℝ :=
  P.node n.succ - P.node n.castSucc

/-- Definitional expansion of `TimePartition.stepSize`. -/
lemma stepSize_def {T h : ℝ} (P : TimePartition T h) (n : Fin P.numSteps) :
    P.stepSize n = P.node n.succ - P.node n.castSucc := rfl

/-- Every step size `h_n` of a time partition is strictly positive. -/
theorem stepSize_pos {T h : ℝ} (P : TimePartition T h) (n : Fin P.numSteps) :
    0 < P.stepSize n :=
  sub_pos.mpr (P.node_lt_succ n)

/-- Every step size `h_n` of a time partition is nonnegative. -/
theorem stepSize_nonneg {T h : ℝ} (P : TimePartition T h) (n : Fin P.numSteps) :
    0 ≤ P.stepSize n :=
  (P.stepSize_pos n).le

/-- Every step size `h_n` is bounded above by `h`. -/
theorem stepSize_le_h {T h : ℝ} (P : TimePartition T h) (n : Fin P.numSteps) :
    P.stepSize n ≤ h :=
  P.stepSize_le n

/-- The maximum step-size bound `h` of any `TimePartition T h` is strictly positive. -/
theorem h_pos {T h : ℝ} (P : TimePartition T h) : 0 < h :=
  let n₀ : Fin P.numSteps := ⟨0, P.numSteps_pos⟩
  lt_of_lt_of_le (P.stepSize_pos n₀) (P.stepSize_le_h n₀)

/-- The node map `k ↦ t_k` of a time partition is strictly monotone. -/
theorem strictMono_node {T h : ℝ} (P : TimePartition T h) : StrictMono P.node :=
  Fin.strictMono_iff_lt_succ.mpr P.node_lt_succ

/-- The time horizon `T` of any `TimePartition T h` is strictly positive. -/
theorem T_pos {T h : ℝ} (P : TimePartition T h) : 0 < T := by
  have hlt : (0 : Fin (P.numSteps + 1)) < ⟨P.numSteps, Nat.lt_succ_self P.numSteps⟩ :=
    Fin.mk_lt_mk.mpr P.numSteps_pos
  have hnode := P.strictMono_node hlt
  rwa [P.node_zero, P.node_last] at hnode

/-- Every partition node `t_k` lies in the closed horizon `[0, T]`. -/
theorem node_mem_Icc {T h : ℝ} (P : TimePartition T h) (k : Fin (P.numSteps + 1)) :
    P.node k ∈ Set.Icc 0 T := by
  refine ⟨?_, ?_⟩
  · simpa [P.node_zero] using P.strictMono_node.monotone (Fin.zero_le k)
  · have hle : k ≤ ⟨P.numSteps, Nat.lt_succ_self P.numSteps⟩ :=
      Fin.mk_le_mk.mpr (Nat.lt_succ_iff.mp k.isLt)
    simpa [P.node_last] using P.strictMono_node.monotone hle

private lemma sum_stepSize_prefix {T h : ℝ} (P : TimePartition T h) :
    ∀ (m : ℕ) (hm : m ≤ P.numSteps),
      (∑ n : Fin m, P.stepSize ⟨n.val, lt_of_lt_of_le n.isLt hm⟩) =
        P.node ⟨m, Nat.lt_succ_of_le hm⟩
  | 0, _ => by
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    exact P.node_zero.symm
  | m + 1, hm => by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [sum_stepSize_prefix P m (Nat.le_of_succ_le hm)]
    have hstep : P.stepSize ⟨m, hm⟩ =
        P.node ⟨m + 1, Nat.lt_succ_of_le hm⟩ -
          P.node ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩ := rfl
    rw [hstep, add_sub_cancel]

/-- Each partition node `t_k` equals the prefix sum `∑_{n < k} h_n` of preceding step sizes. -/
theorem node_eq_sum_stepSize {T h : ℝ} (P : TimePartition T h) (k : Fin (P.numSteps + 1)) :
    P.node k =
      ∑ n : Fin k.val, P.stepSize ⟨n.val, lt_of_lt_of_le n.isLt (Nat.lt_succ_iff.mp k.isLt)⟩ :=
  (sum_stepSize_prefix P k.val (Nat.lt_succ_iff.mp k.isLt)).symm

/-- The step sizes of a partition sum to the time horizon `T`. -/
theorem sum_stepSize_eq_T {T h : ℝ} (P : TimePartition T h) :
    (∑ n : Fin P.numSteps, P.stepSize n) = T := by
  have h := sum_stepSize_prefix P P.numSteps le_rfl
  simpa [P.node_last] using h

/-- Uniform time partition of `[0, M * h]` into `M > 0` equal subintervals of length `h > 0`. -/
@[expose] def uniform (M : ℕ) (hM : 0 < M) (h : ℝ) (hh : 0 < h) : TimePartition (M * h) h where
  numSteps := M
  numSteps_pos := hM
  node k := (k.val : ℝ) * h
  node_zero := by simp
  node_last := rfl
  node_lt_succ n := by
    simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
    linarith
  stepSize_le n := by
    simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
    linarith

/-- Every step of `TimePartition.uniform` has step size equal to `h`. -/
@[simp, grind =]
theorem stepSize_uniform (M : ℕ) (hM : 0 < M) (h : ℝ) (hh : 0 < h) (n : Fin M) :
    (uniform M hM h hh).stepSize n = h := by
  simp only [stepSize, uniform, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
  ring

end TimePartition

end TimePartition

/-! ### 2. Multi-Machine Differential-Algebraic Equations -/

section MultiMachineDAE

/-- Multi-machine power grid differential-algebraic equation (DAE) model with synchronous
generator state dimension `nz`, stator `d-q` current dimension `ni`, bus terminal voltage
dimension `nv`, and control input dimension `nu`. -/
structure MultiMachineDAE (nz ni nv nu : ℕ) where
  /-- Synchronous generator differential vector field `f_o(z, I_{d-q}, V, u)`. -/
  dynField : EuclideanSpace ℝ (Fin nz) → EuclideanSpace ℝ (Fin ni) →
    EuclideanSpace ℝ (Fin nv) → EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nz)
  /-- Stator algebraic interface map `h(z, V)` producing `I_{d-q}`. -/
  statorMap : EuclideanSpace ℝ (Fin nz) → EuclideanSpace ℝ (Fin nv) → EuclideanSpace ℝ (Fin ni)
  /-- Network algebraic constraint map `g(z, I_{d-q}, V) = 0`. -/
  networkMap : EuclideanSpace ℝ (Fin nz) → EuclideanSpace ℝ (Fin ni) →
    EuclideanSpace ℝ (Fin nv) → EuclideanSpace ℝ (Fin nv)

/-- Predicate asserting that `(z, idq, v)` solves the multi-machine DAE `dae` on `[0, T]` under
control trajectory `u`. -/
@[expose] def IsMultiMachineDAESolution {nz ni nv nu : ℕ} (dae : MultiMachineDAE nz ni nv nu)
    (T : ℝ) (z : ℝ → EuclideanSpace ℝ (Fin nz)) (idq : ℝ → EuclideanSpace ℝ (Fin ni))
    (v : ℝ → EuclideanSpace ℝ (Fin nv)) (u : ℝ → EuclideanSpace ℝ (Fin nu)) : Prop :=
  ∀ t ∈ Set.Icc 0 T,
    HasDerivWithinAt z (dae.dynField (z t) (idq t) (v t) (u t)) (Set.Icc 0 T) t ∧
    idq t = dae.statorMap (z t) (v t) ∧
    dae.networkMap (z t) (idq t) (v t) = 0

/-- Eliminating the stator current `idq = dae.statorMap z v` in a multi-machine DAE solution
yields the reduced nonautonomous differential equation on `[0, T]`. -/
theorem IsMultiMachineDAESolution.hasDerivWithinAt_reduced {nz ni nv nu : ℕ}
    {dae : MultiMachineDAE nz ni nv nu} {T : ℝ} {z : ℝ → EuclideanSpace ℝ (Fin nz)}
    {idq : ℝ → EuclideanSpace ℝ (Fin ni)} {v : ℝ → EuclideanSpace ℝ (Fin nv)}
    {u : ℝ → EuclideanSpace ℝ (Fin nu)} (hsol : IsMultiMachineDAESolution dae T z idq v u)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivWithinAt z (dae.dynField (z t) (dae.statorMap (z t) (v t)) (v t) (u t))
      (Set.Icc 0 T) t := by
  obtain ⟨hderiv, hidq, _⟩ := hsol t ht
  rwa [← hidq]

end MultiMachineDAE

/-! ### 3. Nonautonomous IVPs and Exact Solution Operator -/

section ExactSolutionOperator

variable {nx ny nu np : ℕ}

/-- Solution predicate for the controlled nonautonomous initial value problem
`x'(t) = f(x(t), y(t), u(t); λ)` on `[0, T]` with initial state `x(0) = x₀`. -/
@[expose] def IsControlledIVPSolution
    (f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny) →
      EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nx))
    (T : ℝ) (x₀ : EuclideanSpace ℝ (Fin nx))
    (y : ℝ → EuclideanSpace ℝ (Fin ny)) (u : ℝ → EuclideanSpace ℝ (Fin nu))
    (lam : EuclideanSpace ℝ (Fin np)) (x : ℝ → EuclideanSpace ℝ (Fin nx)) : Prop :=
  x 0 = x₀ ∧ ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt x (f (x t) (y t) (u t) lam) (Set.Icc 0 T) t

/-- Solution predicate for the interacting-variable nonautonomous initial value problem
`x'(t) = f(x(t), y(t); λ)` on `[0, T]` with initial state `x(0) = x₀`. -/
@[expose] def IsNonautonomousIVPSolution
    (f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny) →
      EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nx))
    (T : ℝ) (x₀ : EuclideanSpace ℝ (Fin nx))
    (y : ℝ → EuclideanSpace ℝ (Fin ny)) (lam : EuclideanSpace ℝ (Fin np))
    (x : ℝ → EuclideanSpace ℝ (Fin nx)) : Prop :=
  x 0 = x₀ ∧ ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt x (f (x t) (y t) lam) (Set.Icc 0 T) t

/-- Exact solution operator `G(x₀, y; λ)(t)` of the nonautonomous IVP
`x'(s) = f(x(s), y(s); λ)`, `x(0) = x₀`, on `[0, T]`, realized via `ODE.nonautFlow`. -/
@[expose] noncomputable def solutionOp
    (f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny) →
      EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nx))
    (T : ℝ) (x₀ : EuclideanSpace ℝ (Fin nx))
    (y : ℝ → EuclideanSpace ℝ (Fin ny)) (lam : EuclideanSpace ℝ (Fin np))
    (t : ℝ) : EuclideanSpace ℝ (Fin nx) :=
  ODE.nonautFlow (fun s x ↦ f x (y s) lam) 0 T 0 x₀ t

/-- Definitional expansion of `solutionOp` in terms of `ODE.nonautFlow`. -/
theorem solutionOp_def
    (f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny) →
      EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nx))
    (T : ℝ) (x₀ : EuclideanSpace ℝ (Fin nx))
    (y : ℝ → EuclideanSpace ℝ (Fin ny)) (lam : EuclideanSpace ℝ (Fin np))
    (t : ℝ) :
    solutionOp f T x₀ y lam t = ODE.nonautFlow (fun s x ↦ f x (y s) lam) 0 T 0 x₀ t := rfl

/-- Initial condition `G(x₀, y; λ)(0) = x₀` whenever `0 ≤ T`. -/
@[simp]
theorem solutionOp_zero
    (f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny) →
      EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nx))
    (T : ℝ) (hT : 0 ≤ T) (x₀ : EuclideanSpace ℝ (Fin nx))
    (y : ℝ → EuclideanSpace ℝ (Fin ny)) (lam : EuclideanSpace ℝ (Fin np)) :
    solutionOp f T x₀ y lam 0 = x₀ :=
  ODE.nonautFlow_init _ ⟨le_rfl, hT⟩ x₀

/-- Continuity of `t ↦ solutionOp f T x₀ y lam t` on `[0, T]`. -/
theorem continuousOn_solutionOp
    (f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny) →
      EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nx))
    {T K : ℝ} (hT : 0 ≤ T) (x₀ : EuclideanSpace ℝ (Fin nx))
    (y : ℝ → EuclideanSpace ℝ (Fin ny)) (lam : EuclideanSpace ℝ (Fin np))
    (hf_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin nx) ↦ f p.2 (y p.1) lam)
      (Set.Icc 0 T ×ˢ Set.univ))
    (hf_lip : ∀ s ∈ Set.Icc 0 T, ∀ x₁ x₂, ‖f x₁ (y s) lam - f x₂ (y s) lam‖ ≤ K * ‖x₁ - x₂‖) :
    ContinuousOn (solutionOp f T x₀ y lam) (Set.Icc 0 T) :=
  ODE.continuousOn_nonautFlow ⟨le_rfl, hT⟩ hf_cont hf_lip x₀

/-- Picard integral equation `G(x₀, y; λ)(t) = x₀ + ∫_{0}^{t} f(x(s), y(s); λ) ds` on `[0, T]`. -/
theorem solutionOp_eq_integral
    (f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny) →
      EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nx))
    {T K : ℝ} (hT : 0 ≤ T) (x₀ : EuclideanSpace ℝ (Fin nx))
    (y : ℝ → EuclideanSpace ℝ (Fin ny)) (lam : EuclideanSpace ℝ (Fin np))
    (hf_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin nx) ↦ f p.2 (y p.1) lam)
      (Set.Icc 0 T ×ˢ Set.univ))
    (hf_lip : ∀ s ∈ Set.Icc 0 T, ∀ x₁ x₂, ‖f x₁ (y s) lam - f x₂ (y s) lam‖ ≤ K * ‖x₁ - x₂‖)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    solutionOp f T x₀ y lam t =
      x₀ + ∫ s in (0 : ℝ)..t, f (solutionOp f T x₀ y lam s) (y s) lam :=
  ODE.nonautFlow_eq_integral ⟨le_rfl, hT⟩ hf_cont hf_lip x₀ ht

/-- Within-interval derivative of `solutionOp f T x₀ y lam` at every `t ∈ [0, T]`. -/
theorem hasDerivWithinAt_solutionOp
    (f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny) →
      EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nx))
    {T K : ℝ} (hT : 0 ≤ T) (x₀ : EuclideanSpace ℝ (Fin nx))
    (y : ℝ → EuclideanSpace ℝ (Fin ny)) (lam : EuclideanSpace ℝ (Fin np))
    (hf_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin nx) ↦ f p.2 (y p.1) lam)
      (Set.Icc 0 T ×ˢ Set.univ))
    (hf_lip : ∀ s ∈ Set.Icc 0 T, ∀ x₁ x₂, ‖f x₁ (y s) lam - f x₂ (y s) lam‖ ≤ K * ‖x₁ - x₂‖)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivWithinAt (solutionOp f T x₀ y lam)
      (f (solutionOp f T x₀ y lam t) (y t) lam) (Set.Icc 0 T) t :=
  ODE.hasDerivWithinAt_nonautFlow ⟨le_rfl, hT⟩ hf_cont hf_lip x₀ ht

/-- Interior derivative of `solutionOp f T x₀ y lam` at every `t ∈ (0, T)`. -/
theorem hasDerivAt_solutionOp
    (f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny) →
      EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nx))
    {T K : ℝ} (x₀ : EuclideanSpace ℝ (Fin nx))
    (y : ℝ → EuclideanSpace ℝ (Fin ny)) (lam : EuclideanSpace ℝ (Fin np))
    (hf_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin nx) ↦ f p.2 (y p.1) lam)
      (Set.Icc 0 T ×ˢ Set.univ))
    (hf_lip : ∀ s ∈ Set.Icc 0 T, ∀ x₁ x₂, ‖f x₁ (y s) lam - f x₂ (y s) lam‖ ≤ K * ‖x₁ - x₂‖)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 T) :
    HasDerivAt (solutionOp f T x₀ y lam) (f (solutionOp f T x₀ y lam t) (y t) lam) t :=
  ODE.hasDerivAt_nonautFlow ⟨le_rfl, ht.1.le.trans ht.2.le⟩ hf_cont hf_lip x₀ ht

/-- `solutionOp f T x₀ y lam` satisfies `IsNonautonomousIVPSolution` on `[0, T]`. -/
theorem isNonautonomousIVPSolution_solutionOp
    (f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny) →
      EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nx))
    {T K : ℝ} (hT : 0 ≤ T) (x₀ : EuclideanSpace ℝ (Fin nx))
    (y : ℝ → EuclideanSpace ℝ (Fin ny)) (lam : EuclideanSpace ℝ (Fin np))
    (hf_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin nx) ↦ f p.2 (y p.1) lam)
      (Set.Icc 0 T ×ˢ Set.univ))
    (hf_lip : ∀ s ∈ Set.Icc 0 T, ∀ x₁ x₂, ‖f x₁ (y s) lam - f x₂ (y s) lam‖ ≤ K * ‖x₁ - x₂‖) :
    IsNonautonomousIVPSolution f T x₀ y lam (solutionOp f T x₀ y lam) :=
  ⟨solutionOp_zero f T hT x₀ y lam,
    fun _ ht ↦ hasDerivWithinAt_solutionOp f hT x₀ y lam hf_cont hf_lip ht⟩

/-- Grönwall uniqueness on `[0, T]`: any curve solving `x'(t) = f(x(t), y(t); λ)` within `[0, T]`
with `x(0) = x₀` coincides with `solutionOp f T x₀ y lam` on `[0, T]`. -/
theorem eq_solutionOp_of_hasDerivWithinAt
    (f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny) →
      EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nx))
    {T K : ℝ} (hT : 0 ≤ T) (x₀ : EuclideanSpace ℝ (Fin nx))
    (y : ℝ → EuclideanSpace ℝ (Fin ny)) (lam : EuclideanSpace ℝ (Fin np))
    (hf_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin nx) ↦ f p.2 (y p.1) lam)
      (Set.Icc 0 T ×ˢ Set.univ))
    (hf_lip : ∀ s ∈ Set.Icc 0 T, ∀ x₁ x₂, ‖f x₁ (y s) lam - f x₂ (y s) lam‖ ≤ K * ‖x₁ - x₂‖)
    {x : ℝ → EuclideanSpace ℝ (Fin nx)} (hx₀ : x 0 = x₀)
    (hx_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt x (f (x t) (y t) lam) (Set.Icc 0 T) t) :
    Set.EqOn x (solutionOp f T x₀ y lam) (Set.Icc 0 T) :=
  ODE.eq_nonautFlow_of_hasDerivWithinAt ⟨le_rfl, hT⟩ hf_cont hf_lip
    (fun t ht ↦ (hx_deriv t ht).continuousWithinAt) hx₀ hx_deriv

/-- Subinterval flow restriction: on the `n`-th subinterval `[t_n, t_n + h_n]` of `P`,
`solutionOp f T x₀ y lam (t_n + τ)` equals the local flow of `s ↦ f · (y(t_n + s)) lam` on
`[0, h_n]` initialized at `solutionOp f T x₀ y lam t_n`. -/
theorem solutionOp_subinterval_eq
    (f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny) →
      EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nx))
    {T h K : ℝ} (P : TimePartition T h) (n : Fin P.numSteps)
    (x₀ : EuclideanSpace ℝ (Fin nx))
    (y : ℝ → EuclideanSpace ℝ (Fin ny)) (lam : EuclideanSpace ℝ (Fin np))
    (hf_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin nx) ↦ f p.2 (y p.1) lam)
      (Set.Icc 0 T ×ˢ Set.univ))
    (hf_lip : ∀ s ∈ Set.Icc 0 T, ∀ x₁ x₂, ‖f x₁ (y s) lam - f x₂ (y s) lam‖ ≤ K * ‖x₁ - x₂‖)
    {τ : ℝ} (hτ : τ ∈ Set.Icc 0 (P.stepSize n)) :
    solutionOp f T x₀ y lam (P.node n.castSucc + τ) =
      ODE.nonautFlow (fun s w ↦ f w (y (P.node n.castSucc + s)) lam) 0 (P.stepSize n) 0
        (solutionOp f T x₀ y lam (P.node n.castSucc)) τ := by
  have hT : 0 ≤ T := P.T_pos.le
  have htn_mem := P.node_mem_Icc n.castSucc
  have htn1_mem := P.node_mem_Icc n.succ
  have hshift_mem : ∀ s ∈ Set.Icc 0 (P.stepSize n), P.node n.castSucc + s ∈ Set.Icc 0 T := by
    intro s hs
    refine ⟨add_nonneg htn_mem.1 hs.1, ?_⟩
    have hle : P.node n.castSucc + s ≤ P.node n.succ := by
      have hs' := hs.2
      rw [P.stepSize_def] at hs'
      linarith
    exact hle.trans htn1_mem.2
  have hG_cont : ContinuousOn
      (Function.uncurry fun s (w : EuclideanSpace ℝ (Fin nx)) ↦
        f w (y (P.node n.castSucc + s)) lam)
      (Set.Icc 0 (P.stepSize n) ×ˢ Set.univ) :=
    hf_cont.comp ((continuous_const.add continuous_fst).prodMk continuous_snd).continuousOn
      fun p hp ↦ ⟨hshift_mem p.1 hp.1, Set.mem_univ _⟩
  have hG_lip : ∀ s ∈ Set.Icc 0 (P.stepSize n), ∀ w₁ w₂,
      ‖f w₁ (y (P.node n.castSucc + s)) lam - f w₂ (y (P.node n.castSucc + s)) lam‖ ≤
        K * ‖w₁ - w₂‖ :=
    fun s hs ↦ hf_lip (P.node n.castSucc + s) (hshift_mem s hs)
  let γ : ℝ → EuclideanSpace ℝ (Fin nx) :=
    fun r ↦ solutionOp f T x₀ y lam (P.node n.castSucc + r)
  have hγ_cont : ContinuousOn γ (Set.Icc 0 (P.stepSize n)) :=
    (continuousOn_solutionOp f hT x₀ y lam hf_cont hf_lip).comp
      (continuous_const.add continuous_id).continuousOn hshift_mem
  have hγ_init : γ 0 = solutionOp f T x₀ y lam (P.node n.castSucc) := by
    simp [γ]
  have hγ_deriv : ∀ r ∈ Set.Icc 0 (P.stepSize n),
      HasDerivWithinAt γ (f (γ r) (y (P.node n.castSucc + r)) lam)
        (Set.Icc 0 (P.stepSize n)) r := by
    intro r hr
    have hsol_d := hasDerivWithinAt_solutionOp f hT x₀ y lam hf_cont hf_lip (hshift_mem r hr)
    have hlin_d : HasDerivWithinAt (fun s : ℝ ↦ P.node n.castSucc + s) 1
        (Set.Icc 0 (P.stepSize n)) r :=
      ((hasDerivAt_id r).const_add (P.node n.castSucc)).hasDerivWithinAt
    have hcomp := hsol_d.scomp r hlin_d hshift_mem
    rw [one_smul] at hcomp
    exact hcomp
  exact ODE.eq_nonautFlow_of_hasDerivWithinAt ⟨le_rfl, P.stepSize_nonneg n⟩
    hG_cont hG_lip hγ_cont hγ_init hγ_deriv hτ

end ExactSolutionOperator

/-! ### 4. Sensor Discretizations and Local Solution Operators -/

section LocalSolutionOperator

/-- Discretization of a local subinterval `[t_n, t_n + h_n]` using `m ≥ 1` relative sensor
locations `d_0, ..., d_{m-1} ∈ [0, h_n]`. -/
structure SensorDiscretization (m : ℕ) (hn : ℝ) where
  /-- Positive sensor count `m ≥ 1`. -/
  m_pos : 0 < m
  /-- Relative sensor offsets `d_0, ..., d_{m-1}`. -/
  loc : Fin m → ℝ
  /-- Lower bound `0 ≤ d_k`. -/
  loc_nonneg : ∀ k : Fin m, 0 ≤ loc k
  /-- Upper bound `d_k ≤ h_n`. -/
  loc_le : ∀ k : Fin m, loc k ≤ hn

namespace SensorDiscretization

/-- Single-sensor (`m = 1`, `d_0 = 0`) zero-order discretization on `[0, hn]`. -/
@[expose] def zeroOrder (hn : ℝ) (hhn : 0 ≤ hn) : SensorDiscretization 1 hn where
  m_pos := Nat.one_pos
  loc := fun _ ↦ 0
  loc_nonneg := fun _ ↦ le_rfl
  loc_le := fun _ ↦ hhn

/-- Restrict a sensor discretization on `[0, h₁]` to `[0, h₂]` when `h₁ ≤ h₂`. -/
@[expose] def castLe {m : ℕ} {h₁ h₂ : ℝ} (S : SensorDiscretization m h₁) (hle : h₁ ≤ h₂) :
    SensorDiscretization m h₂ where
  m_pos := S.m_pos
  loc := S.loc
  loc_nonneg := S.loc_nonneg
  loc_le k := (S.loc_le k).trans hle

/-- Re-index a fixed step-`h` sensor discretization as a per-step discretization on
`TimePartition.uniform M hM h hh`. -/
@[expose] def ofUniform {m M : ℕ} {h : ℝ} (hM : 0 < M) (hh : 0 < h)
    (S : SensorDiscretization m h) (n : Fin M) :
    SensorDiscretization m ((TimePartition.uniform M hM h hh).stepSize n) :=
  S.castLe (by rw [TimePartition.stepSize_uniform])

end SensorDiscretization

/-- Every per-step sensor sample time `t_n + d_k` with `d_k ∈ [0, h_n]` lies inside the local
subinterval `[t_n, t_{n+1}]` and inside the global horizon `[0, T]`. -/
theorem node_add_sensorLoc_mem_Icc {m : ℕ} {T h : ℝ} (P : TimePartition T h)
    (S : ∀ n : Fin P.numSteps, SensorDiscretization m (P.stepSize n))
    (n : Fin P.numSteps) (k : Fin m) :
    P.node n.castSucc + (S n).loc k ∈ Set.Icc (P.node n.castSucc) (P.node n.succ) ∧
      P.node n.castSucc + (S n).loc k ∈ Set.Icc 0 T := by
  have hsub : P.node n.castSucc + (S n).loc k ∈ Set.Icc (P.node n.castSucc) (P.node n.succ) := by
    refine ⟨le_add_of_nonneg_right ((S n).loc_nonneg k), ?_⟩
    linarith [(S n).loc_le k, P.stepSize_def n]
  have h0 := (P.node_mem_Icc n.castSucc).1
  have hT := (P.node_mem_Icc n.succ).2
  exact ⟨hsub, ⟨h0.trans hsub.1, hsub.2.trans hT⟩⟩

/-- Sample an interacting-variable trajectory `y` at the `m` relative sensor locations shifted by
subinterval start time `tn`, producing `\tilde{y}_m^n = (y(t_n + d_0), ..., y(t_n + d_{m-1}))`. -/
@[expose] def sampleSensors {m ny : ℕ} {h : ℝ} (S : SensorDiscretization m h)
    (y : ℝ → EuclideanSpace ℝ (Fin ny)) (tn : ℝ) :
    Fin m → EuclideanSpace ℝ (Fin ny) :=
  fun k ↦ y (tn + S.loc k)

/-- Coordinate evaluation of `sampleSensors` at sensor index `k`. -/
@[simp, grind =]
lemma sampleSensors_apply {m ny : ℕ} {h : ℝ} (S : SensorDiscretization m h)
    (y : ℝ → EuclideanSpace ℝ (Fin ny)) (tn : ℝ) (k : Fin m) :
    sampleSensors S y tn k = y (tn + S.loc k) := rfl

/-- When `m = 1` and `S.loc 0 = 0`, sensor sampling reduces to the singleton value `y(t_n)`. -/
@[simp, grind =]
theorem sampleSensors_one_eq {ny : ℕ} {h : ℝ} (S : SensorDiscretization 1 h)
    (h0 : S.loc 0 = 0) (y : ℝ → EuclideanSpace ℝ (Fin ny)) (tn : ℝ) :
    sampleSensors S y tn = fun _ ↦ y tn := by
  ext k i
  rw [Fin.eq_zero k, sampleSensors_apply S y tn 0, h0, add_zero]

/-- Sampling a shifted trajectory `s ↦ y (t₀ + s)` at relative offset `0` equals sampling `y` at
`t₀`. -/
lemma sampleSensors_zero_shift {m ny : ℕ} {h : ℝ} (S : SensorDiscretization m h)
    (y : ℝ → EuclideanSpace ℝ (Fin ny)) (t₀ : ℝ) :
    sampleSensors S (fun s ↦ y (t₀ + s)) 0 = sampleSensors S y t₀ := by
  ext k i
  rw [sampleSensors_apply S, sampleSensors_apply S, zero_add]

/-- Flatten an `m`-tuple of `ny`-dimensional sensor vectors into `EuclideanSpace ℝ (Fin (m * ny))`
in row-major order via `finProdFinEquiv`. -/
@[expose] def flattenSensors {m ny : ℕ} (ySamples : Fin m → EuclideanSpace ℝ (Fin ny)) :
    EuclideanSpace ℝ (Fin (m * ny)) :=
  WithLp.toLp 2 fun idx ↦
    ySamples (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2

/-- Coordinate evaluation of `flattenSensors` at flattened index `idx`. -/
@[simp, grind =]
lemma flattenSensors_apply {m ny : ℕ} (ySamples : Fin m → EuclideanSpace ℝ (Fin ny))
    (idx : Fin (m * ny)) :
    flattenSensors ySamples idx =
      ySamples (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2 := rfl

/-- Row-major indexing of `flattenSensors` at `finProdFinEquiv (k, j)` recovers `ySamples k j`. -/
@[grind =]
theorem flattenSensors_finProdFinEquiv {m ny : ℕ}
    (ySamples : Fin m → EuclideanSpace ℝ (Fin ny)) (k : Fin m) (j : Fin ny) :
    flattenSensors ySamples (finProdFinEquiv (k, j)) = ySamples k j := by
  simp

/-- Squared Euclidean norm of `flattenSensors ySamples` equals the sum of squared norms across the
`m` sensors. -/
theorem flattenSensors_norm_sq {m ny : ℕ} (ySamples : Fin m → EuclideanSpace ℝ (Fin ny)) :
    ‖flattenSensors ySamples‖ ^ 2 = ∑ k : Fin m, ‖ySamples k‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [EuclideanSpace.real_norm_sq_eq]

/-- Continuity of sensor flattening `flattenSensors`. -/
theorem continuous_flattenSensors {m ny : ℕ} :
    Continuous (flattenSensors (m := m) (ny := ny)) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun idx ↦ ?_)
  exact (continuous_apply _).comp
    ((PiLp.continuous_ofLp 2 _).comp (continuous_apply (finProdFinEquiv.symm idx).1))

section LocalOps

variable {nx ny np : ℕ}

/-- Local solution operator on `[0, hn]` (representing `[t_n, t_n + h_n]`) starting from state `z`
with local interacting-variable trajectory `yLocal` and parameter vector `lam`. -/
@[expose] noncomputable def localSolutionOp
    (f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny) →
      EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nx))
    (hn : ℝ) (z : EuclideanSpace ℝ (Fin nx))
    (yLocal : ℝ → EuclideanSpace ℝ (Fin ny)) (lam : EuclideanSpace ℝ (Fin np))
    (τ : ℝ) : EuclideanSpace ℝ (Fin nx) :=
  ODE.nonautFlow (fun s w ↦ f w (yLocal s) lam) 0 hn 0 z τ

/-- Definitional expansion of `localSolutionOp`. -/
theorem localSolutionOp_def
    (f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny) →
      EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nx))
    (hn : ℝ) (z : EuclideanSpace ℝ (Fin nx))
    (yLocal : ℝ → EuclideanSpace ℝ (Fin ny)) (lam : EuclideanSpace ℝ (Fin np))
    (τ : ℝ) :
    localSolutionOp f hn z yLocal lam τ =
      ODE.nonautFlow (fun s w ↦ f w (yLocal s) lam) 0 hn 0 z τ := rfl

/-- Initial value `localSolutionOp f hn z yLocal lam 0 = z` whenever `0 ≤ hn`. -/
@[simp]
theorem localSolutionOp_zero
    (f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny) →
      EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nx))
    (hn : ℝ) (hhn : 0 ≤ hn) (z : EuclideanSpace ℝ (Fin nx))
    (yLocal : ℝ → EuclideanSpace ℝ (Fin ny)) (lam : EuclideanSpace ℝ (Fin np)) :
    localSolutionOp f hn z yLocal lam 0 = z :=
  ODE.nonautFlow_init _ ⟨le_rfl, hhn⟩ z

/-- Continuity of `τ ↦ localSolutionOp f hn z yLocal lam τ` on `[0, hn]`. -/
theorem continuousOn_localSolutionOp
    (f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny) →
      EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nx))
    {hn K : ℝ} (hhn : 0 ≤ hn) (z : EuclideanSpace ℝ (Fin nx))
    (yLocal : ℝ → EuclideanSpace ℝ (Fin ny)) (lam : EuclideanSpace ℝ (Fin np))
    (hf_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin nx) ↦ f p.2 (yLocal p.1) lam)
      (Set.Icc 0 hn ×ˢ Set.univ))
    (hf_lip : ∀ s ∈ Set.Icc 0 hn, ∀ w₁ w₂,
      ‖f w₁ (yLocal s) lam - f w₂ (yLocal s) lam‖ ≤ K * ‖w₁ - w₂‖) :
    ContinuousOn (localSolutionOp f hn z yLocal lam) (Set.Icc 0 hn) :=
  ODE.continuousOn_nonautFlow ⟨le_rfl, hhn⟩ hf_cont hf_lip z

/-- Integral representation of `localSolutionOp` on `[0, hn]`. -/
theorem localSolutionOp_eq_integral
    (f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny) →
      EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nx))
    {hn K : ℝ} (hhn : 0 ≤ hn) (z : EuclideanSpace ℝ (Fin nx))
    (yLocal : ℝ → EuclideanSpace ℝ (Fin ny)) (lam : EuclideanSpace ℝ (Fin np))
    (hf_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin nx) ↦ f p.2 (yLocal p.1) lam)
      (Set.Icc 0 hn ×ˢ Set.univ))
    (hf_lip : ∀ s ∈ Set.Icc 0 hn, ∀ w₁ w₂,
      ‖f w₁ (yLocal s) lam - f w₂ (yLocal s) lam‖ ≤ K * ‖w₁ - w₂‖)
    {τ : ℝ} (hτ : τ ∈ Set.Icc 0 hn) :
    localSolutionOp f hn z yLocal lam τ =
      z + ∫ s in (0 : ℝ)..τ, f (localSolutionOp f hn z yLocal lam s) (yLocal s) lam :=
  ODE.nonautFlow_eq_integral ⟨le_rfl, hhn⟩ hf_cont hf_lip z hτ

/-- Within-interval derivative of `localSolutionOp` on `[0, hn]`. -/
theorem hasDerivWithinAt_localSolutionOp
    (f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny) →
      EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nx))
    {hn K : ℝ} (hhn : 0 ≤ hn) (z : EuclideanSpace ℝ (Fin nx))
    (yLocal : ℝ → EuclideanSpace ℝ (Fin ny)) (lam : EuclideanSpace ℝ (Fin np))
    (hf_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin nx) ↦ f p.2 (yLocal p.1) lam)
      (Set.Icc 0 hn ×ˢ Set.univ))
    (hf_lip : ∀ s ∈ Set.Icc 0 hn, ∀ w₁ w₂,
      ‖f w₁ (yLocal s) lam - f w₂ (yLocal s) lam‖ ≤ K * ‖w₁ - w₂‖)
    {τ : ℝ} (hτ : τ ∈ Set.Icc 0 hn) :
    HasDerivWithinAt (localSolutionOp f hn z yLocal lam)
      (f (localSolutionOp f hn z yLocal lam τ) (yLocal τ) lam) (Set.Icc 0 hn) τ :=
  ODE.hasDerivWithinAt_nonautFlow ⟨le_rfl, hhn⟩ hf_cont hf_lip z hτ

/-- Grönwall uniqueness for `localSolutionOp` on `[0, hn]`. -/
theorem eq_localSolutionOp_of_hasDerivWithinAt
    (f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny) →
      EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nx))
    {hn K : ℝ} (hhn : 0 ≤ hn) (z : EuclideanSpace ℝ (Fin nx))
    (yLocal : ℝ → EuclideanSpace ℝ (Fin ny)) (lam : EuclideanSpace ℝ (Fin np))
    (hf_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin nx) ↦ f p.2 (yLocal p.1) lam)
      (Set.Icc 0 hn ×ˢ Set.univ))
    (hf_lip : ∀ s ∈ Set.Icc 0 hn, ∀ w₁ w₂,
      ‖f w₁ (yLocal s) lam - f w₂ (yLocal s) lam‖ ≤ K * ‖w₁ - w₂‖)
    {w : ℝ → EuclideanSpace ℝ (Fin nx)} (hw₀ : w 0 = z)
    (hw_deriv : ∀ τ ∈ Set.Icc 0 hn,
      HasDerivWithinAt w (f (w τ) (yLocal τ) lam) (Set.Icc 0 hn) τ) :
    Set.EqOn w (localSolutionOp f hn z yLocal lam) (Set.Icc 0 hn) :=
  ODE.eq_nonautFlow_of_hasDerivWithinAt ⟨le_rfl, hhn⟩ hf_cont hf_lip
    (fun τ hτ ↦ (hw_deriv τ hτ).continuousWithinAt) hw₀ hw_deriv

/-- Zero-order local solution operator corresponding to holding the single-sensor value `yn`
constant across `[0, hn]`. -/
@[expose] noncomputable def localZeroOrderOp
    (f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny) →
      EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nx))
    (hn : ℝ) (z : EuclideanSpace ℝ (Fin nx))
    (yn : EuclideanSpace ℝ (Fin ny)) (lam : EuclideanSpace ℝ (Fin np))
    (τ : ℝ) : EuclideanSpace ℝ (Fin nx) :=
  localSolutionOp f hn z (fun _ ↦ yn) lam τ

/-- Definitional expansion of `localZeroOrderOp`. -/
theorem localZeroOrderOp_def
    (f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny) →
      EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nx))
    (hn : ℝ) (z : EuclideanSpace ℝ (Fin nx))
    (yn : EuclideanSpace ℝ (Fin ny)) (lam : EuclideanSpace ℝ (Fin np))
    (τ : ℝ) :
    localZeroOrderOp f hn z yn lam τ = localSolutionOp f hn z (fun _ ↦ yn) lam τ := rfl

/-- Initial value `localZeroOrderOp f hn z yn lam 0 = z` whenever `0 ≤ hn`. -/
@[simp]
theorem localZeroOrderOp_zero
    (f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny) →
      EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nx))
    (hn : ℝ) (hhn : 0 ≤ hn) (z : EuclideanSpace ℝ (Fin nx))
    (yn : EuclideanSpace ℝ (Fin ny)) (lam : EuclideanSpace ℝ (Fin np)) :
    localZeroOrderOp f hn z yn lam 0 = z :=
  localSolutionOp_zero f hn hhn z (fun _ ↦ yn) lam

/-- Integral representation of `localZeroOrderOp` for constant interacting input `yn`. -/
theorem localZeroOrderOp_eq_integral
    (f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny) →
      EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nx))
    {hn K : ℝ} (hhn : 0 ≤ hn) (z : EuclideanSpace ℝ (Fin nx))
    (yn : EuclideanSpace ℝ (Fin ny)) (lam : EuclideanSpace ℝ (Fin np))
    (hf_cont : Continuous fun w : EuclideanSpace ℝ (Fin nx) ↦ f w yn lam)
    (hf_lip : ∀ w₁ w₂, ‖f w₁ yn lam - f w₂ yn lam‖ ≤ K * ‖w₁ - w₂‖)
    {τ : ℝ} (hτ : τ ∈ Set.Icc 0 hn) :
    localZeroOrderOp f hn z yn lam τ =
      z + ∫ s in (0 : ℝ)..τ, f (localZeroOrderOp f hn z yn lam s) yn lam :=
  localSolutionOp_eq_integral f hhn z (fun _ ↦ yn) lam
    (hf_cont.comp continuous_snd).continuousOn (fun _ _ ↦ hf_lip) hτ

/-- Incremental local solution operator
`\tilde{G}_\Delta(z, yLocal, \lambda)(\tau) = \tilde{G}(z, yLocal, \lambda)(\tau) - z`. -/
@[expose] noncomputable def incrementalLocalOp
    (f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny) →
      EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nx))
    (hn : ℝ) (z : EuclideanSpace ℝ (Fin nx))
    (yLocal : ℝ → EuclideanSpace ℝ (Fin ny)) (lam : EuclideanSpace ℝ (Fin np))
    (τ : ℝ) : EuclideanSpace ℝ (Fin nx) :=
  localSolutionOp f hn z yLocal lam τ - z

/-- Definitional expansion of `incrementalLocalOp`. -/
theorem incrementalLocalOp_def
    (f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny) →
      EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nx))
    (hn : ℝ) (z : EuclideanSpace ℝ (Fin nx))
    (yLocal : ℝ → EuclideanSpace ℝ (Fin ny)) (lam : EuclideanSpace ℝ (Fin np))
    (τ : ℝ) :
    incrementalLocalOp f hn z yLocal lam τ = localSolutionOp f hn z yLocal lam τ - z := rfl

/-- Initial value `incrementalLocalOp f hn z yLocal lam 0 = 0` whenever `0 ≤ hn`. -/
@[simp]
theorem incrementalLocalOp_zero
    (f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny) →
      EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nx))
    (hn : ℝ) (hhn : 0 ≤ hn) (z : EuclideanSpace ℝ (Fin nx))
    (yLocal : ℝ → EuclideanSpace ℝ (Fin ny)) (lam : EuclideanSpace ℝ (Fin np)) :
    incrementalLocalOp f hn z yLocal lam 0 = 0 := by
  simp [incrementalLocalOp, hhn]

/-- Decomposition `localSolutionOp = z + incrementalLocalOp`. -/
theorem localSolutionOp_eq_add_incremental
    (f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny) →
      EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nx))
    (hn : ℝ) (z : EuclideanSpace ℝ (Fin nx))
    (yLocal : ℝ → EuclideanSpace ℝ (Fin ny)) (lam : EuclideanSpace ℝ (Fin np))
    (τ : ℝ) :
    localSolutionOp f hn z yLocal lam τ = z + incrementalLocalOp f hn z yLocal lam τ := by
  rw [incrementalLocalOp_def, add_sub_cancel]

/-- Integral representation of `incrementalLocalOp` on `[0, hn]`. -/
theorem incrementalLocalOp_eq_integral
    (f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny) →
      EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nx))
    {hn K : ℝ} (hhn : 0 ≤ hn) (z : EuclideanSpace ℝ (Fin nx))
    (yLocal : ℝ → EuclideanSpace ℝ (Fin ny)) (lam : EuclideanSpace ℝ (Fin np))
    (hf_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin nx) ↦ f p.2 (yLocal p.1) lam)
      (Set.Icc 0 hn ×ˢ Set.univ))
    (hf_lip : ∀ s ∈ Set.Icc 0 hn, ∀ w₁ w₂,
      ‖f w₁ (yLocal s) lam - f w₂ (yLocal s) lam‖ ≤ K * ‖w₁ - w₂‖)
    {τ : ℝ} (hτ : τ ∈ Set.Icc 0 hn) :
    incrementalLocalOp f hn z yLocal lam τ =
      ∫ s in (0 : ℝ)..τ, f (localSolutionOp f hn z yLocal lam s) (yLocal s) lam := by
  rw [incrementalLocalOp_def, localSolutionOp_eq_integral f hhn z yLocal lam hf_cont hf_lip hτ,
    add_sub_cancel_left]

end LocalOps

end LocalSolutionOperator

/-! ### 5. Local DeepONet, Training Loss, and Recursive Numerical Scheme -/

section LocalDeepONet

/-- Local multi-output Deep Operator Network (`LocalDeepONet`) approximating either the local
solution operator `\tilde{G}` or incremental local operator `\tilde{G}_\Delta` over step sizes
`h_n ∈ (0, h]`, optionally including relative sensor locations in the branch input. -/
structure LocalDeepONet (nx ny m np q : ℕ) (withSensorLocs : Bool) where
  /-- Underlying vector-valued branch–trunk `DeepOperator.DeepONet` with `1`-dimensional step-size
  trunk input, `nx`-dimensional state output, and latent width `q` per output coordinate. -/
  net : DeepOperator.DeepONet
    (if withSensorLocs then nx + m * ny + m + np else nx + m * ny + np) 1 nx q
  /-- Scalar activation function applied in the hidden layers of branch and trunk networks. -/
  act : ℝ → ℝ

/-- Concatenate the current state `x ∈ ℝ^{n_x}`, flattened sensor values
`yFlat ∈ ℝ^{m · n_y}`, optional relative sensor locations `sensorLocs ∈ ℝ^m`, and generator
parameters `lam ∈ ℝ^{n_p}` into the branch input vector. -/
@[expose] def encodeBranchInput {nx ny m np : ℕ} (withSensorLocs : Bool)
    (x : EuclideanSpace ℝ (Fin nx)) (yFlat : EuclideanSpace ℝ (Fin (m * ny)))
    (sensorLocs : Fin m → ℝ) (lam : EuclideanSpace ℝ (Fin np)) :
    Fin (if withSensorLocs then nx + m * ny + m + np else nx + m * ny + np) → ℝ :=
  match withSensorLocs with
  | true => Fin.append (Fin.append (Fin.append x.ofLp yFlat.ofLp) sensorLocs) lam.ofLp
  | false => Fin.append (Fin.append x.ofLp yFlat.ofLp) lam.ofLp

/-- Unfolding of `encodeBranchInput` when relative sensor locations are included. -/
lemma encodeBranchInput_true {nx ny m np : ℕ}
    (x : EuclideanSpace ℝ (Fin nx)) (yFlat : EuclideanSpace ℝ (Fin (m * ny)))
    (sensorLocs : Fin m → ℝ) (lam : EuclideanSpace ℝ (Fin np)) :
    encodeBranchInput true x yFlat sensorLocs lam =
      Fin.append (Fin.append (Fin.append x.ofLp yFlat.ofLp) sensorLocs) lam.ofLp := rfl

/-- Unfolding of `encodeBranchInput` when relative sensor locations are omitted. -/
lemma encodeBranchInput_false {nx ny m np : ℕ}
    (x : EuclideanSpace ℝ (Fin nx)) (yFlat : EuclideanSpace ℝ (Fin (m * ny)))
    (sensorLocs : Fin m → ℝ) (lam : EuclideanSpace ℝ (Fin np)) :
    encodeBranchInput false x yFlat sensorLocs lam =
      Fin.append (Fin.append x.ofLp yFlat.ofLp) lam.ofLp := rfl

private lemma continuous_finAppend {a b : ℕ} :
    Continuous (fun p : (Fin a → ℝ) × (Fin b → ℝ) ↦ Fin.append p.1 p.2) := by
  refine continuous_pi fun i ↦ ?_
  by_cases hi : i.val < a
  · let j : Fin a := ⟨i.val, hi⟩
    have hj : Fin.castAdd b j = i := Fin.ext rfl
    have hfun : (fun p : (Fin a → ℝ) × (Fin b → ℝ) ↦ Fin.append p.1 p.2 i) =
        fun p ↦ p.1 j := funext fun p ↦ by rw [← hj, Fin.append_left]
    rw [hfun]
    exact (continuous_apply j).comp continuous_fst
  · have hge : a ≤ i.val := Nat.le_of_not_lt hi
    let k : Fin b := ⟨i.val - a, by omega⟩
    have hk : Fin.natAdd a k = i := Fin.ext (by simp [k, Nat.add_sub_of_le hge])
    have hfun : (fun p : (Fin a → ℝ) × (Fin b → ℝ) ↦ Fin.append p.1 p.2 i) =
        fun p ↦ p.2 k := funext fun p ↦ by rw [← hk, Fin.append_right]
    rw [hfun]
    exact (continuous_apply k).comp continuous_snd

/-- Joint continuity of `encodeBranchInput` in state, flattened sensors, locations, and
parameters. -/
theorem continuous_encodeBranchInput {nx ny m np : ℕ} (withSensorLocs : Bool) :
    Continuous (fun p : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin (m * ny)) ×
        (Fin m → ℝ) × EuclideanSpace ℝ (Fin np) ↦
      encodeBranchInput withSensorLocs p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  have hx : Continuous (fun p : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin (m * ny)) ×
      (Fin m → ℝ) × EuclideanSpace ℝ (Fin np) ↦ p.1.ofLp) :=
    (PiLp.continuous_ofLp 2 _).comp continuous_fst
  have hy : Continuous (fun p : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin (m * ny)) ×
      (Fin m → ℝ) × EuclideanSpace ℝ (Fin np) ↦ p.2.1.ofLp) :=
    (PiLp.continuous_ofLp 2 _).comp (continuous_fst.comp continuous_snd)
  have hs : Continuous (fun p : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin (m * ny)) ×
      (Fin m → ℝ) × EuclideanSpace ℝ (Fin np) ↦ p.2.2.1) :=
    continuous_fst.comp (continuous_snd.comp continuous_snd)
  have hl : Continuous (fun p : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin (m * ny)) ×
      (Fin m → ℝ) × EuclideanSpace ℝ (Fin np) ↦ p.2.2.2.ofLp) :=
    (PiLp.continuous_ofLp 2 _).comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
  cases withSensorLocs with
  | false =>
    exact continuous_finAppend.comp ((continuous_finAppend.comp (hx.prodMk hy)).prodMk hl)
  | true =>
    exact continuous_finAppend.comp
      ((continuous_finAppend.comp ((continuous_finAppend.comp (hx.prodMk hy)).prodMk hs)).prodMk hl)

namespace LocalDeepONet

variable {nx ny m np q : ℕ} {withSensorLocs : Bool}

/-- Forward evaluation `G_θ(x, \tilde{y}_m^n, \lambda)(h_n) ∈ ℝ^{n_x}` of a `LocalDeepONet`. -/
@[expose] def eval (D : LocalDeepONet nx ny m np q withSensorLocs)
    (x : EuclideanSpace ℝ (Fin nx)) (yFlat : EuclideanSpace ℝ (Fin (m * ny)))
    (sensorLocs : Fin m → ℝ) (lam : EuclideanSpace ℝ (Fin np)) (hn : ℝ) :
    EuclideanSpace ℝ (Fin nx) :=
  D.net.eval D.act (encodeBranchInput withSensorLocs x yFlat sensorLocs lam)
    (WithLp.toLp 2 fun _ : Fin 1 ↦ hn)

/-- Definitional expansion of `LocalDeepONet.eval`. -/
lemma eval_def (D : LocalDeepONet nx ny m np q withSensorLocs)
    (x : EuclideanSpace ℝ (Fin nx)) (yFlat : EuclideanSpace ℝ (Fin (m * ny)))
    (sensorLocs : Fin m → ℝ) (lam : EuclideanSpace ℝ (Fin np)) (hn : ℝ) :
    D.eval x yFlat sensorLocs lam hn =
      D.net.eval D.act (encodeBranchInput withSensorLocs x yFlat sensorLocs lam)
        (WithLp.toLp 2 fun _ : Fin 1 ↦ hn) := rfl

/-- Coordinatewise inner-product expansion of `LocalDeepONet.eval`. -/
@[simp, grind =]
theorem eval_apply (D : LocalDeepONet nx ny m np q withSensorLocs)
    (x : EuclideanSpace ℝ (Fin nx)) (yFlat : EuclideanSpace ℝ (Fin (m * ny)))
    (sensorLocs : Fin m → ℝ) (lam : EuclideanSpace ℝ (Fin np)) (hn : ℝ) (i : Fin nx) :
    D.eval x yFlat sensorLocs lam hn i = ∑ j : Fin q,
      D.net.branchEval D.act (encodeBranchInput withSensorLocs x yFlat sensorLocs lam)
        (finProdFinEquiv (i, j)) *
      D.net.trunkEval D.act (WithLp.toLp 2 fun _ : Fin 1 ↦ hn) (finProdFinEquiv (i, j)) :=
  D.net.eval_apply D.act _ _ i

/-- Continuity of `hn ↦ D.eval x yFlat sensorLocs lam hn` for any continuous activation `D.act`. -/
theorem continuous_eval (D : LocalDeepONet nx ny m np q withSensorLocs)
    (ha : Continuous D.act) (x : EuclideanSpace ℝ (Fin nx))
    (yFlat : EuclideanSpace ℝ (Fin (m * ny))) (sensorLocs : Fin m → ℝ)
    (lam : EuclideanSpace ℝ (Fin np)) :
    Continuous (fun hn : ℝ ↦ D.eval x yFlat sensorLocs lam hn) := by
  have htrunk : Continuous (fun hn : ℝ ↦ (WithLp.toLp 2 fun _ : Fin 1 ↦ hn)) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ continuous_id)
  exact (D.net.continuous_eval ha _).comp htrunk

/-- Joint continuity of `D.eval` in all branch inputs and step size `hn` whenever `D.act` is
continuous. -/
theorem continuous_eval_uncurry (D : LocalDeepONet nx ny m np q withSensorLocs)
    (ha : Continuous D.act) :
    Continuous (fun p : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin (m * ny)) ×
        (Fin m → ℝ) × EuclideanSpace ℝ (Fin np) × ℝ ↦
      D.eval p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  have hbr :=
    continuous_encodeBranchInput (nx := nx) (ny := ny) (m := m) (np := np) withSensorLocs
  have hargs : Continuous (fun p : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin (m * ny)) ×
      (Fin m → ℝ) × EuclideanSpace ℝ (Fin np) × ℝ ↦
      (p.1, p.2.1, p.2.2.1, p.2.2.2.1)) := by fun_prop
  have hstep : Continuous (fun p : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin (m * ny)) ×
      (Fin m → ℝ) × EuclideanSpace ℝ (Fin np) × ℝ ↦
      (WithLp.toLp 2 fun _ : Fin 1 ↦ p.2.2.2.2)) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ by fun_prop)
  exact (D.net.continuous_eval_uncurry ha).comp ((hbr.comp hargs).prodMk hstep)

end LocalDeepONet

/-- Single training triplet
`((x_k(t_n), \tilde{y}_{m,k}^n, d_k, \lambda_k), h_{n,k}, \tilde{G}_{*,k})` for supervised training
of a `LocalDeepONet`. -/
@[ext]
structure TrainingSample (nx ny m np : ℕ) where
  /-- Initial state `x_k(t_n) ∈ ℝ^{n_x}`. -/
  state : EuclideanSpace ℝ (Fin nx)
  /-- Flattened sensor observations `\tilde{y}_{m,k}^n ∈ ℝ^{m · n_y}`. -/
  sensorValues : EuclideanSpace ℝ (Fin (m * ny))
  /-- Relative sensor locations `{d_{k-1}}_{k=1}^m ∈ ℝ^m`. -/
  sensorLocs : Fin m → ℝ
  /-- Generator parameter vector `\lambda_k ∈ ℝ^{n_p}`. -/
  params : EuclideanSpace ℝ (Fin np)
  /-- Local time step size `h_{n,k} ∈ ℝ`. -/
  stepSize : ℝ
  /-- Ground-truth local operator or incremental operator target `\tilde{G}_{*,k} ∈ ℝ^{n_x}`. -/
  target : EuclideanSpace ℝ (Fin nx)

/-- Empirical mean squared Euclidean training loss
`\mathcal{L}(\theta; \mathcal{D}_{\mathrm{train}}) =`
`N^{-1} \sum_{k=1}^N \|target_k - D(x_k, y_k, d_k, \lambda_k)(h_k)\|_2^2`. -/
@[expose] noncomputable def deepONetTrainingLoss {nx ny m np q N : ℕ} {withSensorLocs : Bool}
    (samples : Fin N → TrainingSample nx ny m np)
    (D : LocalDeepONet nx ny m np q withSensorLocs) : ℝ :=
  (N : ℝ)⁻¹ * ∑ k : Fin N,
    ‖(samples k).target -
      D.eval (samples k).state (samples k).sensorValues
        (samples k).sensorLocs (samples k).params (samples k).stepSize‖ ^ 2

/-- Definitional expansion of `deepONetTrainingLoss`. -/
lemma deepONetTrainingLoss_def {nx ny m np q N : ℕ} {withSensorLocs : Bool}
    (samples : Fin N → TrainingSample nx ny m np)
    (D : LocalDeepONet nx ny m np q withSensorLocs) :
    deepONetTrainingLoss samples D =
      (N : ℝ)⁻¹ * ∑ k : Fin N,
        ‖(samples k).target -
          D.eval (samples k).state (samples k).sensorValues
            (samples k).sensorLocs (samples k).params (samples k).stepSize‖ ^ 2 := rfl

/-- The empirical training loss `deepONetTrainingLoss` is always nonnegative. -/
theorem deepONetTrainingLoss_nonneg {nx ny m np q N : ℕ} {withSensorLocs : Bool}
    (samples : Fin N → TrainingSample nx ny m np)
    (D : LocalDeepONet nx ny m np q withSensorLocs) :
    0 ≤ deepONetTrainingLoss samples D := by
  rw [deepONetTrainingLoss_def samples D]
  positivity

/-- Any `LocalDeepONet` that reproduces every training target has zero training loss. -/
theorem deepONetTrainingLoss_eq_zero_of_exact {nx ny m np q N : ℕ} {withSensorLocs : Bool}
    (samples : Fin N → TrainingSample nx ny m np)
    {D : LocalDeepONet nx ny m np q withSensorLocs}
    (hexact : ∀ k : Fin N,
      D.eval (samples k).state (samples k).sensorValues
        (samples k).sensorLocs (samples k).params (samples k).stepSize = (samples k).target) :
    deepONetTrainingLoss samples D = 0 := by
  rw [deepONetTrainingLoss_def]
  simp [hexact]

/-- On a nonempty dataset (`0 < N`), `deepONetTrainingLoss` vanishes if and only if `D` matches
every training sample target. -/
theorem deepONetTrainingLoss_eq_zero_iff {nx ny m np q N : ℕ} {withSensorLocs : Bool}
    (hN : 0 < N) (samples : Fin N → TrainingSample nx ny m np)
    (D : LocalDeepONet nx ny m np q withSensorLocs) :
    deepONetTrainingLoss samples D = 0 ↔
      ∀ k : Fin N,
        D.eval (samples k).state (samples k).sensorValues
          (samples k).sensorLocs (samples k).params (samples k).stepSize =
          (samples k).target := by
  rw [deepONetTrainingLoss_def, mul_eq_zero, inv_eq_zero, Nat.cast_eq_zero,
    or_iff_right hN.ne',
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp only [Finset.mem_univ, forall_true_left, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]
  exact forall_congr' fun _ ↦ eq_comm

/-- Global optimality of an exact interpolant for `deepONetTrainingLoss`. -/
theorem isMinOn_deepONetTrainingLoss_of_exact {nx ny m np q N : ℕ} {withSensorLocs : Bool}
    (samples : Fin N → TrainingSample nx ny m np)
    {D : LocalDeepONet nx ny m np q withSensorLocs}
    (hexact : ∀ k : Fin N,
      D.eval (samples k).state (samples k).sensorValues
        (samples k).sensorLocs (samples k).params (samples k).stepSize = (samples k).target) :
    IsMinOn (deepONetTrainingLoss samples) Set.univ D := by
  intro D' _
  rw [deepONetTrainingLoss_eq_zero_of_exact samples hexact]
  exact deepONetTrainingLoss_nonneg samples D'

/-- Recursive DeepONet numerical time-stepping scheme: initializes at `x₀` and advances via
`x_{n+1} = stepOp n x_n`. -/
@[expose] def deepONetScheme {nx : ℕ}
    (stepOp : ℕ → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx))
    (x₀ : EuclideanSpace ℝ (Fin nx)) : ℕ → EuclideanSpace ℝ (Fin nx)
  | 0 => x₀
  | n + 1 => stepOp n (deepONetScheme stepOp x₀ n)

/-- Initial condition `deepONetScheme stepOp x₀ 0 = x₀`. -/
@[simp, grind =]
theorem deepONetScheme_zero {nx : ℕ}
    (stepOp : ℕ → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx))
    (x₀ : EuclideanSpace ℝ (Fin nx)) :
    deepONetScheme stepOp x₀ 0 = x₀ := rfl

/-- Recursive step equation
`deepONetScheme stepOp x₀ (n + 1) = stepOp n (deepONetScheme stepOp x₀ n)`. -/
@[simp, grind =]
theorem deepONetScheme_succ {nx : ℕ}
    (stepOp : ℕ → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx))
    (x₀ : EuclideanSpace ℝ (Fin nx)) (n : ℕ) :
    deepONetScheme stepOp x₀ (n + 1) = stepOp n (deepONetScheme stepOp x₀ n) := rfl

/-- Closed-loop single-step update operator induced by a direct `LocalDeepONet` `D` interacting
with a simulator input map `ySim n z` on `[0, h_n]` over time partition `P` and per-step sensor
discretizations `S n` in `[0, h_n]`. -/
@[expose] def closedLoopDeepONetStepOp {nx ny m np q : ℕ} {withSensorLocs : Bool} {T h : ℝ}
    (D : LocalDeepONet nx ny m np q withSensorLocs) (P : TimePartition T h)
    (S : ∀ n : Fin P.numSteps, SensorDiscretization m (P.stepSize n))
    (ySim : ∀ _ : Fin P.numSteps, EuclideanSpace ℝ (Fin nx) → ℝ → EuclideanSpace ℝ (Fin ny))
    (lam : EuclideanSpace ℝ (Fin np)) (n : ℕ) (z : EuclideanSpace ℝ (Fin nx)) :
    EuclideanSpace ℝ (Fin nx) :=
  if hn : n < P.numSteps then
    let idx : Fin P.numSteps := ⟨n, hn⟩
    D.eval z (flattenSensors (sampleSensors (S idx) (ySim idx z) 0))
      (S idx).loc lam (P.stepSize idx)
  else
    z

/-- Unfolding of `closedLoopDeepONetStepOp` at an active partition step `n : Fin P.numSteps`. -/
@[simp]
theorem closedLoopDeepONetStepOp_lt {nx ny m np q : ℕ} {withSensorLocs : Bool} {T h : ℝ}
    (D : LocalDeepONet nx ny m np q withSensorLocs) (P : TimePartition T h)
    (S : ∀ n : Fin P.numSteps, SensorDiscretization m (P.stepSize n))
    (ySim : ∀ _ : Fin P.numSteps, EuclideanSpace ℝ (Fin nx) → ℝ → EuclideanSpace ℝ (Fin ny))
    (lam : EuclideanSpace ℝ (Fin np)) (n : Fin P.numSteps)
    (z : EuclideanSpace ℝ (Fin nx)) :
    closedLoopDeepONetStepOp D P S ySim lam n.val z =
      D.eval z (flattenSensors (sampleSensors (S n) (ySim n z) 0))
        (S n).loc lam (P.stepSize n) := by
  change (if hn : n.val < P.numSteps then
    let idx : Fin P.numSteps := ⟨n.val, hn⟩
    D.eval z (flattenSensors (sampleSensors (S idx) (ySim idx z) 0))
      (S idx).loc lam (P.stepSize idx) else z) = _
  simp [n.isLt]

/-- Single-step update operator induced by a direct `LocalDeepONet` `D` over time partition `P`
and per-step sensor discretizations `S n` on `[0, h_n]`. -/
@[expose] def deepONetStepOp {nx ny m np q : ℕ} {withSensorLocs : Bool} {T h : ℝ}
    (D : LocalDeepONet nx ny m np q withSensorLocs) (P : TimePartition T h)
    (S : ∀ n : Fin P.numSteps, SensorDiscretization m (P.stepSize n))
    (y : ℝ → EuclideanSpace ℝ (Fin ny))
    (lam : EuclideanSpace ℝ (Fin np)) (n : ℕ) (z : EuclideanSpace ℝ (Fin nx)) :
    EuclideanSpace ℝ (Fin nx) :=
  if hn : n < P.numSteps then
    let idx : Fin P.numSteps := ⟨n, hn⟩
    D.eval z (flattenSensors (sampleSensors (S idx) y (P.node idx.castSucc)))
      (S idx).loc lam (P.stepSize idx)
  else
    z

/-- Unfolding of `deepONetStepOp` at an active partition step `n : Fin P.numSteps`. -/
@[simp]
theorem deepONetStepOp_lt {nx ny m np q : ℕ} {withSensorLocs : Bool} {T h : ℝ}
    (D : LocalDeepONet nx ny m np q withSensorLocs) (P : TimePartition T h)
    (S : ∀ n : Fin P.numSteps, SensorDiscretization m (P.stepSize n))
    (y : ℝ → EuclideanSpace ℝ (Fin ny))
    (lam : EuclideanSpace ℝ (Fin np)) (n : Fin P.numSteps)
    (z : EuclideanSpace ℝ (Fin nx)) :
    deepONetStepOp D P S y lam n.val z =
      D.eval z (flattenSensors (sampleSensors (S n) y (P.node n.castSucc)))
        (S n).loc lam (P.stepSize n) := by
  change (if hn : n.val < P.numSteps then
    let idx : Fin P.numSteps := ⟨n.val, hn⟩
    D.eval z (flattenSensors (sampleSensors (S idx) y (P.node idx.castSucc)))
      (S idx).loc lam (P.stepSize idx) else z) = _
  simp [n.isLt]

/-- Open-loop `deepONetStepOp` is the state-independent specialization of
`closedLoopDeepONetStepOp`. -/
theorem deepONetStepOp_eq_closedLoop {nx ny m np q : ℕ} {withSensorLocs : Bool} {T h : ℝ}
    (D : LocalDeepONet nx ny m np q withSensorLocs) (P : TimePartition T h)
    (S : ∀ n : Fin P.numSteps, SensorDiscretization m (P.stepSize n))
    (y : ℝ → EuclideanSpace ℝ (Fin ny)) (lam : EuclideanSpace ℝ (Fin np)) :
    deepONetStepOp D P S y lam =
      closedLoopDeepONetStepOp D P S (fun idx _ s ↦ y (P.node idx.castSucc + s)) lam := by
  funext n z
  by_cases hn : n < P.numSteps
  · let idx : Fin P.numSteps := ⟨n, hn⟩
    change deepONetStepOp D P S y lam idx.val z =
      closedLoopDeepONetStepOp D P S (fun i _ s ↦ y (P.node i.castSucc + s)) lam idx.val z
    rw [deepONetStepOp_lt, closedLoopDeepONetStepOp_lt, sampleSensors_zero_shift]
  · simp [deepONetStepOp, closedLoopDeepONetStepOp, hn]

/-- Single-step update operator induced by an incremental `LocalDeepONet` `D`
(`z ↦ z + D(z, \tilde{y}_m^n, \lambda)(h_n)`) over time partition `P` and per-step sensor
discretizations `S n` on `[0, h_n]`. -/
@[expose] def incrementalDeepONetStepOp {nx ny m np q : ℕ} {withSensorLocs : Bool} {T h : ℝ}
    (D : LocalDeepONet nx ny m np q withSensorLocs) (P : TimePartition T h)
    (S : ∀ n : Fin P.numSteps, SensorDiscretization m (P.stepSize n))
    (y : ℝ → EuclideanSpace ℝ (Fin ny))
    (lam : EuclideanSpace ℝ (Fin np)) (n : ℕ) (z : EuclideanSpace ℝ (Fin nx)) :
    EuclideanSpace ℝ (Fin nx) :=
  if hn : n < P.numSteps then
    let idx : Fin P.numSteps := ⟨n, hn⟩
    z + D.eval z (flattenSensors (sampleSensors (S idx) y (P.node idx.castSucc)))
      (S idx).loc lam (P.stepSize idx)
  else
    z

/-- Unfolding of `incrementalDeepONetStepOp` at an active partition step `n : Fin P.numSteps`. -/
@[simp]
theorem incrementalDeepONetStepOp_lt {nx ny m np q : ℕ} {withSensorLocs : Bool} {T h : ℝ}
    (D : LocalDeepONet nx ny m np q withSensorLocs) (P : TimePartition T h)
    (S : ∀ n : Fin P.numSteps, SensorDiscretization m (P.stepSize n))
    (y : ℝ → EuclideanSpace ℝ (Fin ny))
    (lam : EuclideanSpace ℝ (Fin np)) (n : Fin P.numSteps)
    (z : EuclideanSpace ℝ (Fin nx)) :
    incrementalDeepONetStepOp D P S y lam n.val z =
      z + D.eval z (flattenSensors (sampleSensors (S n) y (P.node n.castSucc)))
        (S n).loc lam (P.stepSize n) := by
  change (if hn : n.val < P.numSteps then
    let idx : Fin P.numSteps := ⟨n.val, hn⟩
    z + D.eval z (flattenSensors (sampleSensors (S idx) y (P.node idx.castSucc)))
      (S idx).loc lam (P.stepSize idx) else z) = _
  simp [n.isLt]

private theorem deepONetScheme_prefix_eq {nx : ℕ}
    (stepOp : ℕ → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx))
    (x₀ : EuclideanSpace ℝ (Fin nx)) {M : ℕ} (g : ℕ → EuclideanSpace ℝ (Fin nx))
    (hg0 : g 0 = x₀) (hstep : ∀ n < M, g (n + 1) = stepOp n (g n)) :
    ∀ k ≤ M, deepONetScheme stepOp x₀ k = g k
  | 0, _ => hg0.symm
  | k + 1, hk => by
    rw [deepONetScheme_succ,
      deepONetScheme_prefix_eq stepOp x₀ g hg0 hstep k (Nat.le_of_succ_le hk),
      (hstep k hk).symm]

private theorem deepONetScheme_eq_solutionOp_of_step {nx ny np : ℕ} {T h K : ℝ}
    (f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny) →
      EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nx))
    (P : TimePartition T h) (x₀ : EuclideanSpace ℝ (Fin nx))
    (y : ℝ → EuclideanSpace ℝ (Fin ny)) (lam : EuclideanSpace ℝ (Fin np))
    (hf_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin nx) ↦ f p.2 (y p.1) lam)
      (Set.Icc 0 T ×ˢ Set.univ))
    (hf_lip : ∀ s ∈ Set.Icc 0 T, ∀ x₁ x₂, ‖f x₁ (y s) lam - f x₂ (y s) lam‖ ≤ K * ‖x₁ - x₂‖)
    (stepOp : ℕ → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx))
    (hstep_exact : ∀ n : Fin P.numSteps, ∀ z : EuclideanSpace ℝ (Fin nx),
      stepOp n.val z =
        localSolutionOp f (P.stepSize n) z (fun s ↦ y (P.node n.castSucc + s))
          lam (P.stepSize n))
    (k : Fin (P.numSteps + 1)) :
    deepONetScheme stepOp x₀ k.val = solutionOp f T x₀ y lam (P.node k) := by
  let g : ℕ → EuclideanSpace ℝ (Fin nx) := fun r ↦
    if hr : r ≤ P.numSteps then
      solutionOp f T x₀ y lam (P.node ⟨r, Nat.lt_succ_of_le hr⟩)
    else
      0
  have hg0 : g 0 = x₀ := by
    simp [g, P.node_zero, solutionOp_zero f T P.T_pos.le]
  have hstep : ∀ n < P.numSteps, g (n + 1) = stepOp n (g n) := by
    intro n hn
    let idx : Fin P.numSteps := ⟨n, hn⟩
    have hgn : g n = solutionOp f T x₀ y lam (P.node idx.castSucc) := by
      simp [g, hn.le, idx]
    have hgn1 : g (n + 1) = solutionOp f T x₀ y lam (P.node idx.succ) := by
      simp [g, hn, idx]
    rw [hgn1, hgn, show n = idx.val from rfl, hstep_exact idx, localSolutionOp_def]
    have hsub := solutionOp_subinterval_eq f P idx x₀ y lam hf_cont hf_lip
      ⟨P.stepSize_nonneg idx, le_rfl⟩
    have hnode_add : P.node idx.castSucc + P.stepSize idx = P.node idx.succ := by
      rw [P.stepSize_def, add_sub_cancel]
    rw [hnode_add] at hsub
    exact hsub
  have hpref := deepONetScheme_prefix_eq stepOp x₀ g hg0 hstep k.val (Nat.lt_succ_iff.mp k.isLt)
  rw [hpref]
  simp [g, Nat.lt_succ_iff.mp k.isLt]

/-- Exact trajectory recovery for the recursive DeepONet scheme: if a `LocalDeepONet` `D`
reproduces the local solution operator at every step of `P`, then `deepONetScheme` recovers
`solutionOp` at every partition node `t_k`. -/
theorem deepONetScheme_eq_solutionOp_of_exact {nx ny m np q : ℕ} {withSensorLocs : Bool}
    {T h K : ℝ} (f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny) →
      EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nx))
    (P : TimePartition T h)
    (S : ∀ n : Fin P.numSteps, SensorDiscretization m (P.stepSize n))
    (x₀ : EuclideanSpace ℝ (Fin nx)) (y : ℝ → EuclideanSpace ℝ (Fin ny))
    (lam : EuclideanSpace ℝ (Fin np))
    (hf_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin nx) ↦ f p.2 (y p.1) lam)
      (Set.Icc 0 T ×ˢ Set.univ))
    (hf_lip : ∀ s ∈ Set.Icc 0 T, ∀ x₁ x₂, ‖f x₁ (y s) lam - f x₂ (y s) lam‖ ≤ K * ‖x₁ - x₂‖)
    (D : LocalDeepONet nx ny m np q withSensorLocs)
    (hexact : ∀ n : Fin P.numSteps, ∀ z : EuclideanSpace ℝ (Fin nx),
      D.eval z (flattenSensors (sampleSensors (S n) y (P.node n.castSucc)))
        (S n).loc lam (P.stepSize n) =
        localSolutionOp f (P.stepSize n) z (fun s ↦ y (P.node n.castSucc + s))
          lam (P.stepSize n))
    (k : Fin (P.numSteps + 1)) :
    deepONetScheme (deepONetStepOp D P S y lam) x₀ k.val =
      solutionOp f T x₀ y lam (P.node k) :=
  deepONetScheme_eq_solutionOp_of_step f P x₀ y lam hf_cont hf_lip
    (deepONetStepOp D P S y lam)
    (fun n z ↦ by rw [deepONetStepOp_lt, hexact n z]) k

/-- Exact trajectory recovery for the recursive DeepONet scheme using an incremental
`LocalDeepONet` `D` matching `incrementalLocalOp` at every partition step. -/
theorem deepONetScheme_incremental_eq_solutionOp_of_exact {nx ny m np q : ℕ}
    {withSensorLocs : Bool} {T h K : ℝ}
    (f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny) →
      EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nx))
    (P : TimePartition T h)
    (S : ∀ n : Fin P.numSteps, SensorDiscretization m (P.stepSize n))
    (x₀ : EuclideanSpace ℝ (Fin nx)) (y : ℝ → EuclideanSpace ℝ (Fin ny))
    (lam : EuclideanSpace ℝ (Fin np))
    (hf_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin nx) ↦ f p.2 (y p.1) lam)
      (Set.Icc 0 T ×ˢ Set.univ))
    (hf_lip : ∀ s ∈ Set.Icc 0 T, ∀ x₁ x₂, ‖f x₁ (y s) lam - f x₂ (y s) lam‖ ≤ K * ‖x₁ - x₂‖)
    (D : LocalDeepONet nx ny m np q withSensorLocs)
    (hexact : ∀ n : Fin P.numSteps, ∀ z : EuclideanSpace ℝ (Fin nx),
      D.eval z (flattenSensors (sampleSensors (S n) y (P.node n.castSucc)))
        (S n).loc lam (P.stepSize n) =
        incrementalLocalOp f (P.stepSize n) z (fun s ↦ y (P.node n.castSucc + s))
          lam (P.stepSize n))
    (k : Fin (P.numSteps + 1)) :
    deepONetScheme (incrementalDeepONetStepOp D P S y lam) x₀ k.val =
      solutionOp f T x₀ y lam (P.node k) :=
  deepONetScheme_eq_solutionOp_of_step f P x₀ y lam hf_cont hf_lip
    (incrementalDeepONetStepOp D P S y lam)
    (fun n z ↦ by
      rw [incrementalDeepONetStepOp_lt, hexact n z, ← localSolutionOp_eq_add_incremental])
    k

/-! ### 6. Non-Vacuity Architectural Witness -/

private def witnessBranchIn : NeuralNetwork.AffineLayer 7 2 :=
  ⟨Matrix.of fun i j ↦ if i.val = 0 ∧ j.val = 0 then 1 else 0, 0⟩

private def witnessTrunkIn : NeuralNetwork.AffineLayer 1 2 :=
  ⟨Matrix.of fun i j ↦ if i.val = 0 ∧ j.val = 0 then 1 else 0, 0⟩

private def witnessHead : NeuralNetwork.AffineLayer 2 4 :=
  ⟨Matrix.of fun p i ↦ if p.val = 0 ∧ i.val = 0 then 1 else 0, 0⟩

private noncomputable def witnessLocalDeepONet : LocalDeepONet 2 1 2 1 2 true where
  net :=
    ⟨⟨7, 4, NeuralNetwork.ANNChain.cons witnessBranchIn
        (NeuralNetwork.ANNChain.single witnessHead)⟩,
     ⟨1, 4, NeuralNetwork.ANNChain.cons witnessTrunkIn
        (NeuralNetwork.ANNChain.single witnessHead)⟩,
     rfl, rfl, rfl, rfl⟩
  act := Real.tanh

private lemma witness_tanh_one_ne_zero : Real.tanh 1 ≠ 0 := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq]
  exact div_ne_zero
    (div_ne_zero (sub_ne_zero.mpr (Real.exp_lt_exp.mpr (by norm_num)).ne') two_ne_zero)
    (Real.cosh_pos 1).ne'

private lemma witnessLocalDeepONet_eval_zero
    (x : EuclideanSpace ℝ (Fin 2)) (yFlat : EuclideanSpace ℝ (Fin 2))
    (sensorLocs : Fin 2 → ℝ) (lam : EuclideanSpace ℝ (Fin 1)) (hn : ℝ) :
    witnessLocalDeepONet.eval x yFlat sensorLocs lam hn 0 =
      Real.tanh (x 0) * Real.tanh hn := by
  have hpair00 : finProdFinEquiv ((0 : Fin 2), (0 : Fin 2)) = (0 : Fin 4) := rfl
  have hpair01 : finProdFinEquiv ((0 : Fin 2), (1 : Fin 2)) = (1 : Fin 4) := rfl
  rw [LocalDeepONet.eval_apply, Fin.sum_univ_two, hpair00, hpair01]
  have henc0 : encodeBranchInput (ny := 1) true x yFlat sensorLocs lam 0 = x 0 := by
    have h0 : (0 : Fin 7) = Fin.castAdd 1 (Fin.castAdd 2 (Fin.castAdd 2 (0 : Fin 2))) := rfl
    rw [h0, encodeBranchInput_true, Fin.append_left, Fin.append_left, Fin.append_left]
  have hb0 : witnessLocalDeepONet.net.branchEval Real.tanh
      (encodeBranchInput (ny := 1) true x yFlat sensorLocs lam) 0 = Real.tanh (x 0) := by
    simp [DeepOperator.DeepONet.branchEval_def, witnessLocalDeepONet, witnessHead,
      witnessBranchIn, Matrix.mulVec, dotProduct, Fin.sum_univ_seven, henc0]
  have hb1 : witnessLocalDeepONet.net.branchEval Real.tanh
      (encodeBranchInput (ny := 1) true x yFlat sensorLocs lam) 1 = 0 := by
    simp [DeepOperator.DeepONet.branchEval_def, witnessLocalDeepONet, witnessHead,
      witnessBranchIn, Matrix.mulVec, dotProduct]
  have ht0 : witnessLocalDeepONet.net.trunkEval Real.tanh
      (WithLp.toLp 2 fun _ : Fin 1 ↦ hn) 0 = Real.tanh hn := by
    simp [DeepOperator.DeepONet.trunkEval_def, witnessLocalDeepONet, witnessHead,
      witnessTrunkIn, Matrix.mulVec, dotProduct]
  have hact : witnessLocalDeepONet.act = Real.tanh := rfl
  rw [hact, hb0, hb1, ht0, zero_mul, add_zero]

/-- Non-vacuity architectural witness: there exists a `Real.tanh`-activated `LocalDeepONet`
with strictly positive layer dimensions, at least one hidden layer in both branch and trunk
subnetworks, continuous evaluation in step size `h_n`, and genuinely state- and step-size-varying
nonzero outputs. -/
theorem exists_nontrivial_localDeepONet :
    ∃ (D : LocalDeepONet 2 1 2 1 2 true) (x₁ x₂ : EuclideanSpace ℝ (Fin 2))
      (yFlat : EuclideanSpace ℝ (Fin 2)) (sensorLocs : Fin 2 → ℝ)
      (lam : EuclideanSpace ℝ (Fin 1)) (h₁ h₂ : ℝ),
      D.net.branch.HasPosDims ∧ D.net.trunk.HasPosDims ∧
      1 ≤ D.net.branch.hiddenLength ∧ 1 ≤ D.net.trunk.hiddenLength ∧
      Continuous (fun hn : ℝ ↦ D.eval x₁ yFlat sensorLocs lam hn) ∧
      D.eval x₁ yFlat sensorLocs lam h₁ ≠ 0 ∧
      D.eval x₁ yFlat sensorLocs lam h₁ ≠ D.eval x₁ yFlat sensorLocs lam h₂ ∧
      D.eval x₁ yFlat sensorLocs lam h₁ ≠ D.eval x₂ yFlat sensorLocs lam h₁ := by
  let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let x₂ : EuclideanSpace ℝ (Fin 2) := 0
  let yFlat : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
  let sensorLocs : Fin 2 → ℝ := ![0, 1 / 2]
  let lam : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![2]
  refine ⟨witnessLocalDeepONet, x₁, x₂, yFlat, sensorLocs, lam, 1, 0,
    by simp [witnessLocalDeepONet], by simp [witnessLocalDeepONet],
    by simp [witnessLocalDeepONet], by simp [witnessLocalDeepONet],
    witnessLocalDeepONet.continuous_eval
      (NeuralNetwork.contDiff_tanh (k := 0)).continuous x₁ yFlat sensorLocs lam,
    ?_, ?_, ?_⟩
  · intro heq
    have h0 : witnessLocalDeepONet.eval x₁ yFlat sensorLocs lam 1 0 = 0 := by
      rw [heq]; rfl
    rw [witnessLocalDeepONet_eval_zero] at h0
    have hx10 : x₁ 0 = 1 := rfl
    rw [hx10] at h0
    exact mul_ne_zero witness_tanh_one_ne_zero witness_tanh_one_ne_zero h0
  · intro heq
    have h0 : witnessLocalDeepONet.eval x₁ yFlat sensorLocs lam 1 0 =
        witnessLocalDeepONet.eval x₁ yFlat sensorLocs lam 0 0 := by
      rw [heq]
    rw [witnessLocalDeepONet_eval_zero, witnessLocalDeepONet_eval_zero] at h0
    have hx10 : x₁ 0 = 1 := rfl
    rw [hx10, Real.tanh_zero, mul_zero] at h0
    exact mul_ne_zero witness_tanh_one_ne_zero witness_tanh_one_ne_zero h0
  · intro heq
    have h0 : witnessLocalDeepONet.eval x₁ yFlat sensorLocs lam 1 0 =
        witnessLocalDeepONet.eval x₂ yFlat sensorLocs lam 1 0 := by
      rw [heq]
    rw [witnessLocalDeepONet_eval_zero, witnessLocalDeepONet_eval_zero] at h0
    have hx10 : x₁ 0 = 1 := rfl
    have hx20 : x₂ 0 = 0 := rfl
    rw [hx10, hx20, Real.tanh_zero, zero_mul] at h0
    exact mul_ne_zero witness_tanh_one_ne_zero witness_tanh_one_ne_zero h0

end LocalDeepONet

end Papers.arxiv_2301_12538
