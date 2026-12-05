module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Chen, C. Deng, M. H. Duong, T. A. Han,
   "On the number of equilibria of the replicator-mutator dynamics for noisy social dilemmas",
   arXiv:2303.16558 (v1), https://arxiv.org/abs/2303.16558. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.ReplicatorDynamics
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Tactic

/-!
# Replicator-Mutator Dynamics for Pairwise Social Dilemmas

This module formalizes the deterministic dynamical setup and equilibrium root classification
for $n$-strategy replicator-mutator equations and symmetric two-strategy pairwise social dilemmas
with uniform mutation rate $q$.

## Main Declarations

* `Papers.«arxiv-2303.16558».matrixFitness`, `Papers.«arxiv-2303.16558».meanFitness`,
  `Papers.«arxiv-2303.16558».IsStochasticMutation`,
  `Papers.«arxiv-2303.16558».replicatorMutatorField`,
  `Papers.«arxiv-2303.16558».replicatorMutatorField_one_eq_replicatorField`,
  `Papers.«arxiv-2303.16558».replicatorMutatorEquilibria`,
  `Papers.«arxiv-2303.16558».equilibriumCount`: general $n$-strategy replicator-mutator vector
  field and equilibrium count on the standard simplex `Convexity.StdSimplex ℝ (Fin n)`.
* `Papers.«arxiv-2303.16558».twoStrategyMutation`,
  `Papers.«arxiv-2303.16558».twoStrategyMutation_mem_rowStochastic`,
  `Papers.«arxiv-2303.16558».twoStrategyMutation_mem_doublyStochastic`,
  `Papers.«arxiv-2303.16558».twoStrategyMutation_zero`,
  `Papers.«arxiv-2303.16558».replicatorMutatorField_twoStrategy_zero_eq_replicatorField`,
  `Papers.«arxiv-2303.16558».simplexOfUnit`,
  `Papers.«arxiv-2303.16558».simplexEquivUnit`, `Papers.«arxiv-2303.16558».twoStrategyRhs₁`,
  `Papers.«arxiv-2303.16558».twoStrategyRhs₁_def`, `Papers.«arxiv-2303.16558».twoStrategyCubic`:
  two-strategy reduction on $[0, 1]$, $q = 0$ bridge to `GameTheory.replicatorField`, and cubic
  equilibrium equation.
* `Papers.«arxiv-2303.16558».socialDilemmaMatrix`,
  `Papers.«arxiv-2303.16558».IsPrisonersDilemma`, `Papers.«arxiv-2303.16558».IsSnowDrift`,
  `Papers.«arxiv-2303.16558».IsStagHunt`, `Papers.«arxiv-2303.16558».IsHarmony`: normalized
  pairwise social dilemma payoff matrices and the four classical dilemma regimes.
* `Papers.«arxiv-2303.16558».socialDilemmaCubic`,
  `Papers.«arxiv-2303.16558».equilibriaEquivUnitRoots`,
  `Papers.«arxiv-2303.16558».equilibriumCount_socialDilemma_eq`,
  `Papers.«arxiv-2303.16558».equilibriumCount_socialDilemma_zero_eq_two_of_add_sub_one_eq_zero`:
  identification of equilibria with roots of the social-dilemma cubic in $[0, 1]$, together with
  general $(T, S)$ (including the degenerate line $S + T - 1 = 0, S \neq 0$) and regime-specific
  equilibrium counts at the boundary mutation rates $q = 0$ and $q = 1 / 2$.
* `Papers.«arxiv-2303.16558».mobiusUnitToPos`, `Papers.«arxiv-2303.16558».reducedQuadratic`,
  `Papers.«arxiv-2303.16558».equilibriaEquivZeroOrPosRoots`,
  `Papers.«arxiv-2303.16558».reducedDiscrim`, `Papers.«arxiv-2303.16558».discrim_reducedDiscrim_T`,
  `Papers.«arxiv-2303.16558».discrim_reducedDiscrim_T_eq`,
  `Papers.«arxiv-2303.16558».discrim_reducedDiscrim_S`, `Papers.«arxiv-2303.16558».threshT₁`,
  `Papers.«arxiv-2303.16558».threshT₁_def`, `Papers.«arxiv-2303.16558».threshT₂`,
  `Papers.«arxiv-2303.16558».threshT₂_def`, `Papers.«arxiv-2303.16558».threshS₁`,
  `Papers.«arxiv-2303.16558».threshS₁_def`, `Papers.«arxiv-2303.16558».threshS₂`,
  `Papers.«arxiv-2303.16558».threshS₂_def`, `Papers.«arxiv-2303.16558».threshT₃`,
  `Papers.«arxiv-2303.16558».threshT₃_def`: Möbius reduction to positive roots of a quadratic,
  discriminant factorizations, threshold curves, exact pointwise classification of equilibrium
  counts in $\{1, 2, 3\}$, and explicit non-vacuity witnesses (`exists_socialDilemma_regimes`,
  `exists_equilibriumCount_one_two_three`, `exists_harmony_equilibriumCount_two`).
-/

public section

namespace Papers.arxiv_2303_16558

section GeneralDynamics

variable {n : ℕ}

/-- Linear fitness vector $f(\mathbf{x}) = A \mathbf{x}$ induced by a payoff matrix $A$. -/
noncomputable def matrixFitness (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  A.mulVec x
theorem matrixFitness_def (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    matrixFitness A x = A.mulVec x := by rfl
@[simp] theorem matrixFitness_apply (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (i : Fin n) :
    matrixFitness A x i = ∑ j, A i j * x j := by rfl

/-- Population mean fitness $\bar{f}(\mathbf{x}) = \sum_{i=1}^n x_i f_i(\mathbf{x})$. -/
noncomputable def meanFitness (f : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) : ℝ :=
  ∑ i, x i * f x i
theorem meanFitness_def (f : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) :
    meanFitness f x = ∑ i, x i * f x i := by rfl

/-- Row-stochasticity of a mutation matrix $Q = (q_{ji})$ where $q_{ji}$ is the probability of
mutating from strategy $j$ to strategy $i$. -/
abbrev IsStochasticMutation (Q : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  Q ∈ Matrix.rowStochastic ℝ (Fin n)
theorem isStochasticMutation_def (Q : Matrix (Fin n) (Fin n) ℝ) :
    IsStochasticMutation Q = (Q ∈ Matrix.rowStochastic ℝ (Fin n)) := by rfl
theorem isStochasticMutation_iff (Q : Matrix (Fin n) (Fin n) ℝ) :
    IsStochasticMutation Q ↔ (∀ j i, 0 ≤ Q j i) ∧ ∀ j, ∑ i, Q j i = 1 :=
  Matrix.mem_rowStochastic_iff_sum

/-- Right-hand side of the $n$-strategy replicator-mutator ODE on the standard simplex:
$g_i(\mathbf{x}) = \sum_{j=1}^n x_j f_j(\mathbf{x}) q_{ji} - x_i \bar{f}(\mathbf{x})$. -/
noncomputable def replicatorMutatorField (f : (Fin n → ℝ) → (Fin n → ℝ))
    (Q : Matrix (Fin n) (Fin n) ℝ) (x : Convexity.StdSimplex ℝ (Fin n)) (i : Fin n) : ℝ :=
  ∑ j, x.weights j * f x.weights j * Q j i - x.weights i * meanFitness f x.weights
theorem replicatorMutatorField_def (f : (Fin n → ℝ) → (Fin n → ℝ))
    (Q : Matrix (Fin n) (Fin n) ℝ) (x : Convexity.StdSimplex ℝ (Fin n)) (i : Fin n) :
    replicatorMutatorField f Q x i =
      ∑ j, x.weights j * f x.weights j * Q j i - x.weights i * meanFitness f x.weights := by rfl

/-- Mass conservation on the simplex: when rows of $Q$ sum to $1$, the components of the
replicator-mutator vector field sum to $0$. -/
theorem sum_replicatorMutatorField_eq_zero (f : (Fin n → ℝ) → (Fin n → ℝ))
    (Q : Matrix (Fin n) (Fin n) ℝ) (x : Convexity.StdSimplex ℝ (Fin n))
    (hQ : ∀ j, ∑ i, Q j i = 1) :
    ∑ i, replicatorMutatorField f Q x i = 0 := by
  simp only [replicatorMutatorField_def, meanFitness_def, Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  have h1 : (∑ j : Fin n, ∑ i : Fin n, x.weights j * f x.weights j * Q j i) =
      ∑ j : Fin n, x.weights j * f x.weights j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum, hQ j, mul_one]
  have h2 : (∑ i : Fin n, x.weights i * ∑ j : Fin n, x.weights j * f x.weights j) =
      ∑ j : Fin n, x.weights j * f x.weights j := by
    rw [← Finset.sum_mul, x.total_of_fintype, one_mul]
  rw [h1, h2, sub_self]

/-- Without mutation ($Q = I$), the replicator-mutator field reduces to the standard replicator
field $x_i (f_i(\mathbf{x}) - \bar{f}(\mathbf{x}))$. -/
theorem replicatorMutatorField_one (f : (Fin n → ℝ) → (Fin n → ℝ))
    (x : Convexity.StdSimplex ℝ (Fin n)) (i : Fin n) :
    replicatorMutatorField f 1 x i = x.weights i * (f x.weights i - meanFitness f x.weights) := by
  rw [replicatorMutatorField_def]
  have hsum : (∑ j : Fin n, x.weights j * f x.weights j * (1 : Matrix (Fin n) (Fin n) ℝ) j i) =
      x.weights i * f x.weights i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hsum, mul_sub]

/-- Without mutation ($Q = I$), the replicator-mutator field agrees with PaperLib's canonical
`GameTheory.replicatorField` on `x.weights`. -/
theorem replicatorMutatorField_one_eq_replicatorField
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (x : Convexity.StdSimplex ℝ (Fin n)) :
    replicatorMutatorField f 1 x = GameTheory.replicatorField f x.weights := by
  ext i
  rw [replicatorMutatorField_one, GameTheory.replicatorField_apply, meanFitness_def]

/-- Equilibrium set of the linear-fitness replicator-mutator dynamics on the standard simplex. -/
def replicatorMutatorEquilibria (A : Matrix (Fin n) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) : Set (Convexity.StdSimplex ℝ (Fin n)) :=
  {x | ∀ i, replicatorMutatorField (matrixFitness A) Q x i = 0}

theorem replicatorMutatorEquilibria_def (A : Matrix (Fin n) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) :
    replicatorMutatorEquilibria A Q =
      {x | ∀ i, replicatorMutatorField (matrixFitness A) Q x i = 0} := by rfl

@[simp]
theorem mem_replicatorMutatorEquilibria_iff (A : Matrix (Fin n) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (x : Convexity.StdSimplex ℝ (Fin n)) :
    x ∈ replicatorMutatorEquilibria A Q ↔
      ∀ i, replicatorMutatorField (matrixFitness A) Q x i = 0 := Iff.rfl

/-- Number of equilibria of the replicator-mutator dynamics on the standard simplex. -/
noncomputable def equilibriumCount (A : Matrix (Fin n) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) : ℕ :=
  Nat.card (replicatorMutatorEquilibria A Q)

theorem equilibriumCount_def (A : Matrix (Fin n) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) :
    equilibriumCount A Q = Nat.card (replicatorMutatorEquilibria A Q) := by rfl

end GeneralDynamics

section TwoStrategyReduction

/-- Symmetric two-strategy mutation matrix with mutation rate $q$. -/
def twoStrategyMutation (q : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := ![![1 - q, q], ![q, 1 - q]]

theorem twoStrategyMutation_def (q : ℝ) :
    twoStrategyMutation q = ![![1 - q, q], ![q, 1 - q]] := by rfl

@[simp] theorem twoStrategyMutation_zero_zero (q : ℝ) : twoStrategyMutation q 0 0 = 1 - q := by rfl
@[simp] theorem twoStrategyMutation_zero_one (q : ℝ) : twoStrategyMutation q 0 1 = q := by rfl
@[simp] theorem twoStrategyMutation_one_zero (q : ℝ) : twoStrategyMutation q 1 0 = q := by rfl
@[simp] theorem twoStrategyMutation_one_one (q : ℝ) : twoStrategyMutation q 1 1 = 1 - q := by rfl

theorem twoStrategyMutation_row_sum (q : ℝ) (j : Fin 2) :
    ∑ i, twoStrategyMutation q j i = 1 := by
  fin_cases j <;> simp [Fin.sum_univ_two]

/-- For $0 \le q \le 1$, `twoStrategyMutation q` belongs to `Matrix.rowStochastic ℝ (Fin 2)`. -/
theorem twoStrategyMutation_mem_rowStochastic {q : ℝ} (hq : 0 ≤ q ∧ q ≤ 1) :
    twoStrategyMutation q ∈ Matrix.rowStochastic ℝ (Fin 2) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun j i => ?_, twoStrategyMutation_row_sum q⟩
  fin_cases j <;> fin_cases i <;> simp <;> linarith

/-- For $0 \le q \le 1$, `twoStrategyMutation q` belongs to `doublyStochastic ℝ (Fin 2)`. -/
theorem twoStrategyMutation_mem_doublyStochastic {q : ℝ} (hq : 0 ≤ q ∧ q ≤ 1) :
    twoStrategyMutation q ∈ doublyStochastic ℝ (Fin 2) := by
  rw [mem_doublyStochastic]
  refine ⟨fun j i => ?_, ?_, ?_⟩
  · fin_cases j <;> fin_cases i <;> simp <;> linarith
  · ext j; fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · ext i; fin_cases i <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]

/-- For $0 \le q \le 1$, `twoStrategyMutation q` is a stochastic mutation matrix. -/
theorem isStochasticMutation_twoStrategyMutation {q : ℝ} (hq : 0 ≤ q ∧ q ≤ 1) :
    IsStochasticMutation (twoStrategyMutation q) :=
  twoStrategyMutation_mem_rowStochastic hq

/-- At $q = 0$, the symmetric two-strategy mutation matrix reduces to the identity matrix. -/
theorem twoStrategyMutation_zero : twoStrategyMutation 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- At $q = 0$, the two-strategy linear-fitness replicator-mutator field reduces to
`GameTheory.replicatorField`. -/
theorem replicatorMutatorField_twoStrategy_zero_eq_replicatorField
    (A : Matrix (Fin 2) (Fin 2) ℝ) (x : Convexity.StdSimplex ℝ (Fin 2)) :
    replicatorMutatorField (matrixFitness A) (twoStrategyMutation 0) x =
      GameTheory.replicatorField (matrixFitness A) x.weights := by
  rw [twoStrategyMutation_zero, replicatorMutatorField_one_eq_replicatorField]

/-- Embedding of $x \in [0, 1]$ into the two-strategy simplex as $(x, 1 - x)$. -/
noncomputable def simplexOfUnit (x : Set.Icc (0 : ℝ) 1) : Convexity.StdSimplex ℝ (Fin 2) :=
  Convexity.StdSimplex.duple (0 : Fin 2) 1 x.2.1 (sub_nonneg.2 x.2.2) (by ring)

theorem simplexOfUnit_def (x : Set.Icc (0 : ℝ) 1) :
    simplexOfUnit x =
      Convexity.StdSimplex.duple (0 : Fin 2) 1 x.2.1 (sub_nonneg.2 x.2.2) (by ring) := by rfl

@[simp] theorem simplexOfUnit_weights_zero (x : Set.Icc (0 : ℝ) 1) :
    (simplexOfUnit x).weights 0 = x.1 := by simp [simplexOfUnit_def]

@[simp] theorem simplexOfUnit_weights_one (x : Set.Icc (0 : ℝ) 1) :
    (simplexOfUnit x).weights 1 = 1 - x.1 := by simp [simplexOfUnit_def]

/-- Bijection between the two-strategy standard simplex and $[0, 1]$ via the first coordinate. -/
noncomputable def simplexEquivUnit : Convexity.StdSimplex ℝ (Fin 2) ≃ Set.Icc (0 : ℝ) 1 where
  toFun s := ⟨s.weights 0, s.weights_nonneg 0, s.weights_apply_le_one 0⟩
  invFun x := simplexOfUnit x
  left_inv s := by
    ext i; fin_cases i
    · simp
    · simp; linarith [s.total_fin_two]
  right_inv x := by ext; simp

theorem simplexEquivUnit_def :
    simplexEquivUnit =
      { toFun := fun s => ⟨s.weights 0, s.weights_nonneg 0, s.weights_apply_le_one 0⟩
        invFun := simplexOfUnit
        left_inv := fun s => by
          ext i; fin_cases i
          · simp
          · simp; linarith [s.total_fin_two]
        right_inv := fun x => by ext; simp } := by rfl

@[simp] theorem simplexEquivUnit_apply (s : Convexity.StdSimplex ℝ (Fin 2)) :
    simplexEquivUnit s = ⟨s.weights 0, s.weights_nonneg 0, s.weights_apply_le_one 0⟩ := by rfl

@[simp] theorem simplexEquivUnit_symm_apply (x : Set.Icc (0 : ℝ) 1) :
    simplexEquivUnit.symm x = simplexOfUnit x := by rfl

theorem coe_simplexEquivUnit_apply (s : Convexity.StdSimplex ℝ (Fin 2)) :
    (simplexEquivUnit s : ℝ) = s.weights 0 := by rfl

/-- Unexpanded right-hand side of the two-strategy replicator-mutator equation in terms of
$q_{11}$, $q_{21}$, and the frequency $x$ of strategy $S_1$. -/
def twoStrategyRhs₁ (A : Matrix (Fin 2) (Fin 2) ℝ) (q₁₁ q₂₁ x : ℝ) : ℝ :=
  q₁₁ * A 0 0 * x ^ 2 + q₁₁ * x * (1 - x) * A 0 1 +
    q₂₁ * x * (1 - x) * A 1 0 + q₂₁ * A 1 1 * (1 - x) ^ 2 -
    x * (A 0 0 * x ^ 2 + (A 0 1 + A 1 0) * x * (1 - x) + A 1 1 * (1 - x) ^ 2)

theorem twoStrategyRhs₁_def (A : Matrix (Fin 2) (Fin 2) ℝ) (q₁₁ q₂₁ x : ℝ) :
    twoStrategyRhs₁ A q₁₁ q₂₁ x =
      q₁₁ * A 0 0 * x ^ 2 + q₁₁ * x * (1 - x) * A 0 1 +
        q₂₁ * x * (1 - x) * A 1 0 + q₂₁ * A 1 1 * (1 - x) ^ 2 -
        x * (A 0 0 * x ^ 2 + (A 0 1 + A 1 0) * x * (1 - x) + A 1 1 * (1 - x) ^ 2) := by rfl

/-- Expanded cubic form of the two-strategy replicator-mutator ODE for $q_{11} = q_{22} = 1 - q$
and $q_{12} = q_{21} = q$. -/
def twoStrategyCubic (A : Matrix (Fin 2) (Fin 2) ℝ) (q x : ℝ) : ℝ :=
  (A 0 1 + A 1 0 - A 0 0 - A 1 1) * x ^ 3 +
    (A 0 0 - A 1 0 - 2 * (A 0 1 - A 1 1) + q * (A 1 1 + A 0 1 - A 0 0 - A 1 0)) * x ^ 2 +
    (A 0 1 - A 1 1 + q * (A 1 0 - A 0 1 - 2 * A 1 1)) * x +
    q * A 1 1

theorem twoStrategyCubic_def (A : Matrix (Fin 2) (Fin 2) ℝ) (q x : ℝ) :
    twoStrategyCubic A q x =
      (A 0 1 + A 1 0 - A 0 0 - A 1 1) * x ^ 3 +
        (A 0 0 - A 1 0 - 2 * (A 0 1 - A 1 1) + q * (A 1 1 + A 0 1 - A 0 0 - A 1 0)) * x ^ 2 +
        (A 0 1 - A 1 1 + q * (A 1 0 - A 0 1 - 2 * A 1 1)) * x +
        q * A 1 1 := by rfl

/-- Evaluation of the first coordinate of the replicator-mutator vector field on `(x, 1 - x)` for
an arbitrary $2 \times 2$ mutation matrix $Q$. -/
theorem replicatorMutatorField_twoStrategy_zero_general (A : Matrix (Fin 2) (Fin 2) ℝ)
    (Q : Matrix (Fin 2) (Fin 2) ℝ) (x : Set.Icc (0 : ℝ) 1) :
    replicatorMutatorField (matrixFitness A) Q (simplexOfUnit x) 0 =
      twoStrategyRhs₁ A (Q 0 0) (Q 1 0) x.1 := by
  simp only [replicatorMutatorField_def, meanFitness_def, matrixFitness_apply,
    Fin.sum_univ_two, simplexOfUnit_weights_zero, simplexOfUnit_weights_one, twoStrategyRhs₁_def]
  ring

/-- Algebraic equivalence between the factored and expanded cubic forms of the two-strategy
replicator-mutator ODE. -/
theorem twoStrategyRhs₁_eq_twoStrategyCubic (A : Matrix (Fin 2) (Fin 2) ℝ) (q x : ℝ) :
    twoStrategyRhs₁ A (1 - q) q x = twoStrategyCubic A q x := by
  rw [twoStrategyRhs₁_def, twoStrategyCubic_def]; ring

/-- Both two-strategy scalar ODE forms agree with the first coordinate of the simplex
replicator-mutator field at `simplexOfUnit x`. -/
theorem replicatorMutatorField_twoStrategy_zero_eq (A : Matrix (Fin 2) (Fin 2) ℝ) (q : ℝ)
    (x : Set.Icc (0 : ℝ) 1) :
    replicatorMutatorField (matrixFitness A) (twoStrategyMutation q) (simplexOfUnit x) 0 =
      twoStrategyRhs₁ A (1 - q) q x.1 ∧
    replicatorMutatorField (matrixFitness A) (twoStrategyMutation q) (simplexOfUnit x) 0 =
      twoStrategyCubic A q x.1 := by
  have h1 : replicatorMutatorField (matrixFitness A) (twoStrategyMutation q)
      (simplexOfUnit x) 0 = twoStrategyRhs₁ A (1 - q) q x.1 := by
    rw [replicatorMutatorField_twoStrategy_zero_general, twoStrategyMutation_zero_zero,
      twoStrategyMutation_one_zero]
  exact ⟨h1, h1.trans (twoStrategyRhs₁_eq_twoStrategyCubic A q x.1)⟩

/-- On the two-strategy simplex, a point is a replicator-mutator equilibrium if and only if its
first coordinate is a root of `twoStrategyCubic`. -/
theorem mem_replicatorMutatorEquilibria_twoStrategy_iff (A : Matrix (Fin 2) (Fin 2) ℝ) (q : ℝ)
    (w : Convexity.StdSimplex ℝ (Fin 2)) :
    w ∈ replicatorMutatorEquilibria A (twoStrategyMutation q) ↔
      twoStrategyCubic A q (simplexEquivUnit w : ℝ) = 0 := by
  have hsum : replicatorMutatorField (matrixFitness A) (twoStrategyMutation q) w 0 +
      replicatorMutatorField (matrixFitness A) (twoStrategyMutation q) w 1 = 0 := by
    simpa [Fin.sum_univ_two] using
      sum_replicatorMutatorField_eq_zero (matrixFitness A) (twoStrategyMutation q) w
        (twoStrategyMutation_row_sum q)
  have hw : simplexOfUnit (simplexEquivUnit w) = w := simplexEquivUnit.left_inv w
  rw [mem_replicatorMutatorEquilibria_iff, Fin.forall_fin_two]
  constructor
  · rintro ⟨h0, -⟩
    rw [← hw, (replicatorMutatorField_twoStrategy_zero_eq A q (simplexEquivUnit w)).2] at h0
    exact h0
  · intro hcubic
    have h0 : replicatorMutatorField (matrixFitness A) (twoStrategyMutation q) w 0 = 0 := by
      rw [← hw, (replicatorMutatorField_twoStrategy_zero_eq A q (simplexEquivUnit w)).2]
      exact hcubic
    exact ⟨h0, by linarith⟩

/-- Normalized pairwise social dilemma payoff matrix $\begin{pmatrix} 1 & S \\ T & 0 \end{pmatrix}$
with $R = 1$ and $P = 0$. -/
def socialDilemmaMatrix (T S : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := ![![1, S], ![T, 0]]

theorem socialDilemmaMatrix_def (T S : ℝ) : socialDilemmaMatrix T S = ![![1, S], ![T, 0]] := by rfl

@[simp] theorem socialDilemmaMatrix_zero_zero (T S : ℝ) : socialDilemmaMatrix T S 0 0 = 1 := by rfl
@[simp] theorem socialDilemmaMatrix_zero_one (T S : ℝ) : socialDilemmaMatrix T S 0 1 = S := by rfl
@[simp] theorem socialDilemmaMatrix_one_zero (T S : ℝ) : socialDilemmaMatrix T S 1 0 = T := by rfl
@[simp] theorem socialDilemmaMatrix_one_one (T S : ℝ) : socialDilemmaMatrix T S 1 1 = 0 := by rfl

/-- Prisoner's Dilemma (PD) parameter regime: $2 \ge T > 1 > 0 > S \ge -1$. -/
def IsPrisonersDilemma (T S : ℝ) : Prop := 2 ≥ T ∧ T > 1 ∧ 0 > S ∧ S ≥ -1
theorem isPrisonersDilemma_def (T S : ℝ) :
    IsPrisonersDilemma T S = (2 ≥ T ∧ T > 1 ∧ 0 > S ∧ S ≥ -1) := by rfl
theorem isPrisonersDilemma_iff (T S : ℝ) :
    IsPrisonersDilemma T S ↔ 2 ≥ T ∧ T > 1 ∧ 0 > S ∧ S ≥ -1 := Iff.rfl

/-- Snow-Drift (SD) game parameter regime: $2 \ge T > 1 > S > 0$. -/
def IsSnowDrift (T S : ℝ) : Prop := 2 ≥ T ∧ T > 1 ∧ 1 > S ∧ S > 0
theorem isSnowDrift_def (T S : ℝ) :
    IsSnowDrift T S = (2 ≥ T ∧ T > 1 ∧ 1 > S ∧ S > 0) := by rfl
theorem isSnowDrift_iff (T S : ℝ) :
    IsSnowDrift T S ↔ 2 ≥ T ∧ T > 1 ∧ 1 > S ∧ S > 0 := Iff.rfl

/-- Stag Hunt (SH) game parameter regime: $1 > T > 0 > S \ge -1$. -/
def IsStagHunt (T S : ℝ) : Prop := 1 > T ∧ T > 0 ∧ 0 > S ∧ S ≥ -1
theorem isStagHunt_def (T S : ℝ) :
    IsStagHunt T S = (1 > T ∧ T > 0 ∧ 0 > S ∧ S ≥ -1) := by rfl
theorem isStagHunt_iff (T S : ℝ) :
    IsStagHunt T S ↔ 1 > T ∧ T > 0 ∧ 0 > S ∧ S ≥ -1 := Iff.rfl

/-- Harmony (H) game parameter regime: $1 > T \ge 0$ and $1 \ge S > 0$. -/
def IsHarmony (T S : ℝ) : Prop := 1 > T ∧ T ≥ 0 ∧ 1 ≥ S ∧ S > 0
theorem isHarmony_def (T S : ℝ) :
    IsHarmony T S = (1 > T ∧ T ≥ 0 ∧ 1 ≥ S ∧ S > 0) := by rfl
theorem isHarmony_iff (T S : ℝ) :
    IsHarmony T S ↔ 1 > T ∧ T ≥ 0 ∧ 1 ≥ S ∧ S > 0 := Iff.rfl

theorem isPrisonersDilemma_S_neg {T S : ℝ} (h : IsPrisonersDilemma T S) : S < 0 := h.2.2.1
theorem isStagHunt_S_neg {T S : ℝ} (h : IsStagHunt T S) : S < 0 := h.2.2.1
theorem isSnowDrift_S_pos {T S : ℝ} (h : IsSnowDrift T S) : 0 < S := h.2.2.2
theorem isHarmony_S_pos {T S : ℝ} (h : IsHarmony T S) : 0 < S := h.2.2.2
theorem isPrisonersDilemma_T_pos {T S : ℝ} (h : IsPrisonersDilemma T S) : 0 < T := by
  linarith [h.2.1]
theorem isSnowDrift_T_pos {T S : ℝ} (h : IsSnowDrift T S) : 0 < T := by
  linarith [h.2.1]
theorem isStagHunt_T_pos {T S : ℝ} (h : IsStagHunt T S) : 0 < T := h.2.1
theorem isHarmony_T_nonneg {T S : ℝ} (h : IsHarmony T S) : 0 ≤ T := h.2.1

end TwoStrategyReduction

section CubicAndBoundaryCases

/-- Cubic polynomial whose roots in $[0, 1]$ determine the equilibria of a pairwise social
dilemma with mutation rate $q$. -/
def socialDilemmaCubic (T S q x : ℝ) : ℝ :=
  (T + S - 1) * x ^ 3 + (1 - T - 2 * S + q * (S - 1 - T)) * x ^ 2 + (S + q * (T - S)) * x

theorem socialDilemmaCubic_def (T S q x : ℝ) :
    socialDilemmaCubic T S q x =
      (T + S - 1) * x ^ 3 + (1 - T - 2 * S + q * (S - 1 - T)) * x ^ 2 +
        (S + q * (T - S)) * x := by rfl

theorem twoStrategyCubic_socialDilemmaMatrix (T S q x : ℝ) :
    twoStrategyCubic (socialDilemmaMatrix T S) q x = socialDilemmaCubic T S q x := by
  simp only [twoStrategyCubic_def, socialDilemmaCubic_def, socialDilemmaMatrix_zero_zero,
    socialDilemmaMatrix_zero_one, socialDilemmaMatrix_one_zero, socialDilemmaMatrix_one_one]
  ring

/-- Bijection between replicator-mutator equilibria of a social dilemma game and roots of
`socialDilemmaCubic T S q` in $[0, 1]$. -/
noncomputable def equilibriaEquivUnitRoots (T S q : ℝ) :
    replicatorMutatorEquilibria (socialDilemmaMatrix T S) (twoStrategyMutation q) ≃
      {x : Set.Icc (0 : ℝ) 1 | socialDilemmaCubic T S q x.1 = 0} where
  toFun w := ⟨simplexEquivUnit w.1, by
    have hw := (mem_replicatorMutatorEquilibria_twoStrategy_iff (socialDilemmaMatrix T S) q w.1).1
      w.2
    rwa [twoStrategyCubic_socialDilemmaMatrix] at hw⟩
  invFun x := ⟨simplexOfUnit x.1, by
    rw [mem_replicatorMutatorEquilibria_twoStrategy_iff, ← simplexEquivUnit_symm_apply x.1,
      simplexEquivUnit.apply_symm_apply, twoStrategyCubic_socialDilemmaMatrix]
    exact x.2⟩
  left_inv w := by ext1; exact simplexEquivUnit.left_inv w.1
  right_inv x := by ext1; exact simplexEquivUnit.right_inv x.1

theorem equilibriaEquivUnitRoots_def (T S q : ℝ) :
    equilibriaEquivUnitRoots T S q =
      { toFun := fun w => ⟨simplexEquivUnit w.1, by
          have hw := (mem_replicatorMutatorEquilibria_twoStrategy_iff
            (socialDilemmaMatrix T S) q w.1).1 w.2
          rwa [twoStrategyCubic_socialDilemmaMatrix] at hw⟩
        invFun := fun x => ⟨simplexOfUnit x.1, by
          rw [mem_replicatorMutatorEquilibria_twoStrategy_iff, ← simplexEquivUnit_symm_apply x.1,
            simplexEquivUnit.apply_symm_apply, twoStrategyCubic_socialDilemmaMatrix]
          exact x.2⟩
        left_inv := fun w => by ext1; exact simplexEquivUnit.left_inv w.1
        right_inv := fun x => by ext1; exact simplexEquivUnit.right_inv x.1 } := by rfl

@[simp]
theorem equilibriaEquivUnitRoots_apply (T S q : ℝ)
    (w : replicatorMutatorEquilibria (socialDilemmaMatrix T S) (twoStrategyMutation q)) :
    (equilibriaEquivUnitRoots T S q w).1 = simplexEquivUnit w.1 := by rfl

@[simp]
theorem equilibriaEquivUnitRoots_symm_apply (T S q : ℝ)
    (x : {x : Set.Icc (0 : ℝ) 1 | socialDilemmaCubic T S q x.1 = 0}) :
    ((equilibriaEquivUnitRoots T S q).symm x).1 = simplexOfUnit x.1 := by rfl

/-- The equilibrium count of a social dilemma equals the number of roots of `socialDilemmaCubic`
in $[0, 1]$. -/
theorem equilibriumCount_socialDilemma_eq (T S q : ℝ) :
    equilibriumCount (socialDilemmaMatrix T S) (twoStrategyMutation q) =
      Nat.card {x : Set.Icc (0 : ℝ) 1 | socialDilemmaCubic T S q x.1 = 0} := by
  rw [equilibriumCount_def]
  exact Nat.card_congr (equilibriaEquivUnitRoots T S q)

/-- The boundary point $x = 0$ is always a replicator-mutator equilibrium of any social dilemma
for every mutation rate $q$. -/
theorem zero_mem_replicatorMutatorEquilibria (T S q : ℝ) :
    simplexOfUnit ⟨0, le_rfl, zero_le_one⟩ ∈
      replicatorMutatorEquilibria (socialDilemmaMatrix T S) (twoStrategyMutation q) := by
  rw [mem_replicatorMutatorEquilibria_twoStrategy_iff,
    ← simplexEquivUnit_symm_apply ⟨0, le_rfl, zero_le_one⟩,
    simplexEquivUnit.apply_symm_apply, twoStrategyCubic_socialDilemmaMatrix,
    socialDilemmaCubic_def]
  simp

/-- Factorization of `socialDilemmaCubic` at $q = 0$. -/
theorem socialDilemmaCubic_zero (T S x : ℝ) :
    socialDilemmaCubic T S 0 x = x * (x - 1) * ((T + S - 1) * x - S) := by
  rw [socialDilemmaCubic_def]; ring

/-- Root characterization at $q = 0$ when $S + T - 1 \neq 0$: the real roots are
$0$, $1$, and $S / (S + T - 1)$. -/
theorem socialDilemmaCubic_zero_eq_zero_iff (T S x : ℝ) (h : S + T - 1 ≠ 0) :
    socialDilemmaCubic T S 0 x = 0 ↔ x = 0 ∨ x = 1 ∨ x = S / (S + T - 1) := by
  rw [socialDilemmaCubic_zero, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  constructor
  · rintro ((rfl | rfl) | hx)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · refine Or.inr (Or.inr ?_); rw [eq_div_iff h]; linear_combination hx
  · rintro (rfl | rfl | rfl)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr rfl)
    · refine Or.inr ?_
      have hmul : (S + T - 1) * (S / (S + T - 1)) = S := mul_div_cancel₀ S h
      linear_combination hmul

private noncomputable def unitZero : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
private noncomputable def unitOne : Set.Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
private noncomputable def unitHalf : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩

private theorem unitZero_ne_unitOne : unitZero ≠ unitOne := by
  intro h; have := congrArg Subtype.val h; norm_num [unitZero, unitOne] at this

private theorem unitZero_ne_unitHalf : unitZero ≠ unitHalf := by
  intro h; have := congrArg Subtype.val h; norm_num [unitZero, unitHalf] at this

/-- At $q = 0$, whenever $S / (S + T - 1) \in (0, 1)$, the social dilemma has $3$ equilibria:
$0$, $1$, and $S / (S + T - 1)$. -/
theorem equilibriumCount_socialDilemma_zero_eq_three_of_mem_Ioo {T S : ℝ}
    (h0 : 0 < S / (S + T - 1)) (h1 : S / (S + T - 1) < 1) :
    equilibriumCount (socialDilemmaMatrix T S) (twoStrategyMutation 0) = 3 := by
  classical
  have hne : S + T - 1 ≠ 0 := by intro h0'; rw [h0', div_zero] at h0; exact lt_irrefl 0 h0
  let x₂ : Set.Icc (0 : ℝ) 1 := ⟨S / (S + T - 1), le_of_lt h0, le_of_lt h1⟩
  have h02 : unitZero ≠ x₂ := by
    intro h; have : (0 : ℝ) = S / (S + T - 1) := congrArg Subtype.val h; linarith
  have h12 : unitOne ≠ x₂ := by
    intro h; have : (1 : ℝ) = S / (S + T - 1) := congrArg Subtype.val h; linarith
  rw [equilibriumCount_socialDilemma_eq,
    Nat.subtype_card ({unitZero, unitOne, x₂} : Finset (Set.Icc (0 : ℝ) 1))]
  · simp [unitZero_ne_unitOne, h02, h12]
  · intro x
    simp only [Finset.mem_insert, Finset.mem_singleton, Set.mem_ofPred_eq,
      socialDilemmaCubic_zero_eq_zero_iff T S x.1 hne, Subtype.ext_iff, unitZero, unitOne, x₂]

private theorem equilibriumCount_zero_of_no_interior_root {T S : ℝ}
    (hno : ∀ x : ℝ, 0 < x → x < 1 → (T + S - 1) * x - S ≠ 0) :
    equilibriumCount (socialDilemmaMatrix T S) (twoStrategyMutation 0) = 2 := by
  classical
  rw [equilibriumCount_socialDilemma_eq,
    Nat.subtype_card ({unitZero, unitOne} : Finset (Set.Icc (0 : ℝ) 1))]
  · simp [unitZero_ne_unitOne]
  · intro x
    simp only [Finset.mem_insert, Finset.mem_singleton, Set.mem_ofPred_eq,
      socialDilemmaCubic_zero, mul_eq_zero, sub_eq_zero, Subtype.ext_iff, unitZero, unitOne]
    constructor
    · rintro (hx0 | hx1)
      · exact Or.inl (Or.inl hx0)
      · exact Or.inl (Or.inr hx1)
    · rintro ((hx0 | hx1) | hx)
      · exact Or.inl hx0
      · exact Or.inr hx1
      · by_cases hx0 : x.1 = 0
        · exact Or.inl hx0
        · by_cases hx1 : x.1 = 1
          · exact Or.inr hx1
          · exact absurd (sub_eq_zero.2 hx) (hno x.1 (lt_of_le_of_ne x.2.1 (Ne.symm hx0))
              (lt_of_le_of_ne x.2.2 hx1))

/-- At $q = 0$, whenever $S + T - 1 \neq 0$ and $S / (S + T - 1) \notin (0, 1)$, the social
dilemma has $2$ equilibria: $0$ and $1$. -/
theorem equilibriumCount_socialDilemma_zero_eq_two_of_not_mem_Ioo {T S : ℝ}
    (hne : S + T - 1 ≠ 0) (hout : S / (S + T - 1) ≤ 0 ∨ 1 ≤ S / (S + T - 1)) :
    equilibriumCount (socialDilemmaMatrix T S) (twoStrategyMutation 0) = 2 := by
  refine equilibriumCount_zero_of_no_interior_root fun x hx0 hx1 hx => ?_
  have hx_eq : x = S / (S + T - 1) := (eq_div_iff hne).2 (by linear_combination hx)
  rcases hout with hle | hge <;> linarith

/-- At $q = 0$, on the degenerate line $S + T - 1 = 0$ with $S \neq 0$, the social dilemma has $2$
equilibria: $0$ and $1$. -/
theorem equilibriumCount_socialDilemma_zero_eq_two_of_add_sub_one_eq_zero {T S : ℝ}
    (hsum : S + T - 1 = 0) (hS : S ≠ 0) :
    equilibriumCount (socialDilemmaMatrix T S) (twoStrategyMutation 0) = 2 := by
  refine equilibriumCount_zero_of_no_interior_root fun x _ _ hx => ?_
  have hTS : T + S - 1 = 0 := by linear_combination hsum
  rw [hTS, zero_mul, zero_sub, neg_eq_zero] at hx
  exact hS hx

/-- At $q = 0$, on the fully degenerate point $(T, S) = (1, 0)$, every $x \in [0, 1]$ is an
equilibrium, so the equilibrium set is infinite and `Nat.card` returns $0$. -/
theorem equilibriumCount_socialDilemma_zero_eq_zero_of_eq_one_zero :
    equilibriumCount (socialDilemmaMatrix 1 0) (twoStrategyMutation 0) = 0 := by
  rw [equilibriumCount_socialDilemma_eq]
  have hset : {x : Set.Icc (0 : ℝ) 1 | socialDilemmaCubic 1 0 0 x.1 = 0} = Set.univ := by
    ext x
    simp [socialDilemmaCubic_def]
  rw [hset]
  have hinj : Function.Injective (fun n : ℕ =>
      (⟨⟨1 / ((n : ℝ) + 1), by positivity,
          div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)⟩,
        Set.mem_univ _⟩ :
        (Set.univ : Set (Set.Icc (0 : ℝ) 1)))) := by
    intro m n h
    have hval : (1 : ℝ) / ((m : ℝ) + 1) = 1 / ((n : ℝ) + 1) :=
      congrArg (fun z => z.1.1) h
    have hm : (m : ℝ) + 1 ≠ 0 := by positivity
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    rw [one_div, one_div, inv_inj] at hval
    exact_mod_cast (by linarith : (m : ℝ) = n)
  have : Infinite (Set.univ : Set (Set.Icc (0 : ℝ) 1)) := Infinite.of_injective _ hinj
  exact Nat.card_eq_zero_of_infinite

/-- At $q = 0$, the Snow-Drift game has $3$ equilibria. -/
theorem equilibriumCount_socialDilemma_zero_of_sd {T S : ℝ} (h : IsSnowDrift T S) :
    equilibriumCount (socialDilemmaMatrix T S) (twoStrategyMutation 0) = 3 := by
  rcases h with ⟨_, hT1, _, hS0⟩
  have hden : 0 < S + T - 1 := by linarith
  exact equilibriumCount_socialDilemma_zero_eq_three_of_mem_Ioo (div_pos hS0 hden)
    ((div_lt_one hden).2 (by linarith))

/-- At $q = 0$, the Stag Hunt game has $3$ equilibria. -/
theorem equilibriumCount_socialDilemma_zero_of_sh {T S : ℝ} (h : IsStagHunt T S) :
    equilibriumCount (socialDilemmaMatrix T S) (twoStrategyMutation 0) = 3 := by
  rcases h with ⟨hT1, _, hS0, _⟩
  have hden : S + T - 1 < 0 := by linarith
  refine equilibriumCount_socialDilemma_zero_eq_three_of_mem_Ioo
    (div_pos_of_neg_of_neg hS0 hden) ?_
  rw [div_lt_one_of_neg hden]; linarith

/-- At $q = 0$, the Prisoner's Dilemma has $2$ equilibria. -/
theorem equilibriumCount_socialDilemma_zero_of_pd {T S : ℝ} (h : IsPrisonersDilemma T S) :
    equilibriumCount (socialDilemmaMatrix T S) (twoStrategyMutation 0) = 2 := by
  rcases h with ⟨_, hT1, hS0, _⟩
  refine equilibriumCount_zero_of_no_interior_root fun x hx0 hx1 => ?_
  have h1 : (T + S - 1) * x - S = (T - 1) * x + S * (x - 1) := by ring
  rw [h1]
  have hp1 : 0 < (T - 1) * x := mul_pos (by linarith) hx0
  have hp2 : 0 < S * (x - 1) := mul_pos_of_neg_of_neg hS0 (by linarith)
  linarith

/-- At $q = 0$, the Harmony game has $2$ equilibria. -/
theorem equilibriumCount_socialDilemma_zero_of_h {T S : ℝ} (h : IsHarmony T S) :
    equilibriumCount (socialDilemmaMatrix T S) (twoStrategyMutation 0) = 2 := by
  rcases h with ⟨hT1, _, _, hS0⟩
  refine equilibriumCount_zero_of_no_interior_root fun x hx0 hx1 => ?_
  have h1 : (T + S - 1) * x - S = (T - 1) * x + S * (x - 1) := by ring
  rw [h1]
  have hn1 : (T - 1) * x < 0 := mul_neg_of_neg_of_pos (by linarith) hx0
  have hn2 : S * (x - 1) < 0 := mul_neg_of_pos_of_neg hS0 (by linarith)
  linarith

/-- Factorization of `socialDilemmaCubic` at $q = 1 / 2$. -/
theorem socialDilemmaCubic_half (T S x : ℝ) :
    socialDilemmaCubic T S (1 / 2) x = x * (x - 1 / 2) * ((T + S - 1) * x - (T + S)) := by
  rw [socialDilemmaCubic_def]; ring

private theorem equilibriumCount_half_of_no_other_root {T S : ℝ}
    (hno : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → x ≠ 0 → x ≠ 1 / 2 → (T + S - 1) * x - (T + S) ≠ 0) :
    equilibriumCount (socialDilemmaMatrix T S) (twoStrategyMutation (1 / 2)) = 2 := by
  classical
  rw [equilibriumCount_socialDilemma_eq,
    Nat.subtype_card ({unitZero, unitHalf} : Finset (Set.Icc (0 : ℝ) 1))]
  · simp [unitZero_ne_unitHalf]
  · intro x
    simp only [Finset.mem_insert, Finset.mem_singleton, Set.mem_ofPred_eq,
      socialDilemmaCubic_half, mul_eq_zero, sub_eq_zero, Subtype.ext_iff, unitZero, unitHalf]
    constructor
    · rintro (hx0 | hx1)
      · exact Or.inl (Or.inl hx0)
      · exact Or.inl (Or.inr hx1)
    · rintro ((hx0 | hx1) | hx)
      · exact Or.inl hx0
      · exact Or.inr hx1
      · by_cases hx0 : x.1 = 0
        · exact Or.inl hx0
        · by_cases hx1 : x.1 = 1 / 2
          · exact Or.inr hx1
          · exact absurd (sub_eq_zero.2 hx) (hno x.1 x.2.1 x.2.2 hx0 hx1)

/-- At $q = 1 / 2$, whenever $T + S < 0$ and $T + S \neq -1$, the social dilemma has $3$
equilibria: $0$, $1 / 2$, and $(T + S) / (T + S - 1) \in (0, 1)$. -/
theorem equilibriumCount_socialDilemma_half_eq_three {T S : ℝ}
    (hTS : T + S < 0) (hTS_ne : T + S ≠ -1) :
    equilibriumCount (socialDilemmaMatrix T S) (twoStrategyMutation (1 / 2)) = 3 := by
  classical
  have hden : T + S - 1 < 0 := by linarith
  have hne : T + S - 1 ≠ 0 := ne_of_lt hden
  have hpos : 0 < (T + S) / (T + S - 1) := div_pos_of_neg_of_neg hTS hden
  have hlt1 : (T + S) / (T + S - 1) < 1 := (div_lt_one_of_neg hden).2 (by linarith)
  let x₂ : Set.Icc (0 : ℝ) 1 := ⟨(T + S) / (T + S - 1), le_of_lt hpos, le_of_lt hlt1⟩
  have h02 : unitZero ≠ x₂ := by
    intro h; have : (0 : ℝ) = (T + S) / (T + S - 1) := congrArg Subtype.val h; linarith
  have h12 : unitHalf ≠ x₂ := by
    intro h
    have heq : (1 / 2 : ℝ) = (T + S) / (T + S - 1) := congrArg Subtype.val h
    have hmul : (T + S) / (T + S - 1) * (T + S - 1) = (1 / 2 : ℝ) * (T + S - 1) :=
      congrArg (· * (T + S - 1)) heq.symm
    rw [div_mul_cancel₀ _ hne] at hmul
    apply hTS_ne
    linarith
  rw [equilibriumCount_socialDilemma_eq,
    Nat.subtype_card ({unitZero, unitHalf, x₂} : Finset (Set.Icc (0 : ℝ) 1))]
  · simp [unitZero_ne_unitHalf, h02, h12]
  · intro x
    have hmem : x ∈ ({unitZero, unitHalf, x₂} : Finset (Set.Icc (0 : ℝ) 1)) ↔
        x.1 = 0 ∨ x.1 = 1 / 2 ∨ x.1 = (T + S) / (T + S - 1) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, unitZero, unitHalf, x₂]
    rw [hmem, Set.mem_ofPred_eq, socialDilemmaCubic_half, mul_eq_zero, mul_eq_zero,
      sub_eq_zero, sub_eq_zero]
    constructor
    · rintro (hx0 | hx1 | hx2)
      · exact Or.inl (Or.inl hx0)
      · exact Or.inl (Or.inr hx1)
      · refine Or.inr ?_; rw [hx2, mul_div_cancel₀ _ hne]
    · rintro ((hx0 | hx1) | hx)
      · exact Or.inl hx0
      · exact Or.inr (Or.inl hx1)
      · refine Or.inr (Or.inr ?_); rw [eq_div_iff hne]; linear_combination hx

/-- At $q = 1 / 2$, whenever $0 \le T + S$, the social dilemma has $2$ equilibria: $0$ and
$1 / 2$. -/
theorem equilibriumCount_socialDilemma_half_eq_two_of_nonneg {T S : ℝ} (hTS : 0 ≤ T + S) :
    equilibriumCount (socialDilemmaMatrix T S) (twoStrategyMutation (1 / 2)) = 2 := by
  refine equilibriumCount_half_of_no_other_root fun x hx0 hx1 hx_ne0 _ => ?_
  have hxpos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hx_ne0)
  have hnonpos : (T + S) * (x - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hTS (by linarith)
  have hlin : (T + S - 1) * x - (T + S) = (T + S) * (x - 1) - x := by ring
  rw [hlin]
  linarith

/-- At $q = 1 / 2$, when $T + S = -1$, the third root $(T + S) / (T + S - 1)$ coincides with
$1 / 2$, so the social dilemma has $2$ equilibria: $0$ and $1 / 2$. -/
theorem equilibriumCount_socialDilemma_half_eq_two_of_eq_neg_one {T S : ℝ} (hTS : T + S = -1) :
    equilibriumCount (socialDilemmaMatrix T S) (twoStrategyMutation (1 / 2)) = 2 := by
  refine equilibriumCount_half_of_no_other_root fun x _ _ _ hx_half => ?_
  have hlin : (T + S - 1) * x - (T + S) = -2 * x + 1 := by
    calc
      (T + S - 1) * x - (T + S) = (-1 - 1) * x - (-1) := by rw [hTS]
      _ = -2 * x + 1 := by ring
  rw [hlin]
  intro hzero
  apply hx_half
  linarith

/-- At $q = 1 / 2$, the Prisoner's Dilemma has $2$ equilibria. -/
theorem equilibriumCount_socialDilemma_half_of_pd {T S : ℝ} (h : IsPrisonersDilemma T S) :
    equilibriumCount (socialDilemmaMatrix T S) (twoStrategyMutation (1 / 2)) = 2 := by
  rcases h with ⟨_, hT1, _, hS1⟩
  exact equilibriumCount_socialDilemma_half_eq_two_of_nonneg (by linarith)

/-- At $q = 1 / 2$, the Snow-Drift game has $2$ equilibria. -/
theorem equilibriumCount_socialDilemma_half_of_sd {T S : ℝ} (h : IsSnowDrift T S) :
    equilibriumCount (socialDilemmaMatrix T S) (twoStrategyMutation (1 / 2)) = 2 := by
  rcases h with ⟨_, hT1, _, hS0⟩
  exact equilibriumCount_socialDilemma_half_eq_two_of_nonneg (by linarith)

/-- At $q = 1 / 2$, the Harmony game has $2$ equilibria. -/
theorem equilibriumCount_socialDilemma_half_of_h {T S : ℝ} (h : IsHarmony T S) :
    equilibriumCount (socialDilemmaMatrix T S) (twoStrategyMutation (1 / 2)) = 2 := by
  rcases h with ⟨_, hT0, _, hS0⟩
  exact equilibriumCount_socialDilemma_half_eq_two_of_nonneg (by linarith)

/-- At $q = 1 / 2$, the Stag Hunt game with $T + S < 0$ has $3$ equilibria. -/
theorem equilibriumCount_socialDilemma_half_of_sh_of_add_neg {T S : ℝ} (h : IsStagHunt T S)
    (hTS : T + S < 0) :
    equilibriumCount (socialDilemmaMatrix T S) (twoStrategyMutation (1 / 2)) = 3 := by
  rcases h with ⟨_, hT0, _, hS1⟩
  exact equilibriumCount_socialDilemma_half_eq_three hTS (by linarith)

/-- At $q = 1 / 2$, the Stag Hunt game with $0 \le T + S$ has $2$ equilibria. -/
theorem equilibriumCount_socialDilemma_half_of_sh_of_add_nonneg {T S : ℝ} (h : IsStagHunt T S)
    (hTS : 0 ≤ T + S) :
    equilibriumCount (socialDilemmaMatrix T S) (twoStrategyMutation (1 / 2)) = 2 := by
  rcases h with ⟨hT1, _, hS0, _⟩
  refine equilibriumCount_half_of_no_other_root fun x hx0 _ hx_ne0 _ => ?_
  have hTS1 : T + S - 1 < 0 := by linarith
  have hxpos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hx_ne0)
  have hneg : (T + S - 1) * x < 0 := mul_neg_of_neg_of_pos hTS1 hxpos
  linarith

end CubicAndBoundaryCases

section MobiusAndRootClassification

/-- Quadratic $x^2$-coefficient $a = T + S - 1$ of `socialDilemmaQuadratic`. -/
def coeffA (T S : ℝ) : ℝ := T + S - 1

theorem coeffA_def (T S : ℝ) : coeffA T S = T + S - 1 := by rfl

/-- Quadratic $x$-coefficient $b = 1 - T - 2S + q(S - 1 - T)$ of `socialDilemmaQuadratic`. -/
def coeffB (T S q : ℝ) : ℝ := 1 - T - 2 * S + q * (S - 1 - T)

theorem coeffB_def (T S q : ℝ) : coeffB T S q = 1 - T - 2 * S + q * (S - 1 - T) := by rfl

/-- Constant coefficient $c = S + q(T - S)$ of `socialDilemmaQuadratic`. -/
def coeffC (T S q : ℝ) : ℝ := S + q * (T - S)

theorem coeffC_def (T S q : ℝ) : coeffC T S q = S + q * (T - S) := by rfl

/-- Quadratic factor $h(x) = a x^2 + b x + c$ governing nonzero equilibria of a social dilemma. -/
def socialDilemmaQuadratic (T S q x : ℝ) : ℝ :=
  coeffA T S * x ^ 2 + coeffB T S q * x + coeffC T S q

theorem socialDilemmaQuadratic_def (T S q x : ℝ) :
    socialDilemmaQuadratic T S q x =
      coeffA T S * x ^ 2 + coeffB T S q * x + coeffC T S q := by rfl

theorem socialDilemmaCubic_eq_mul_quadratic (T S q x : ℝ) :
    socialDilemmaCubic T S q x = x * socialDilemmaQuadratic T S q x := by
  rw [socialDilemmaCubic_def, socialDilemmaQuadratic_def, coeffA_def, coeffB_def, coeffC_def]
  ring

theorem socialDilemmaQuadratic_one (T S q : ℝ) :
    socialDilemmaQuadratic T S q 1 = -q := by
  rw [socialDilemmaQuadratic_def, coeffA_def, coeffB_def, coeffC_def]
  ring

/-- Möbius bijection $t = x / (1 - x)$ from $(0, 1)$ onto $(0, \infty)$ with inverse
$x = t / (1 + t)$. -/
noncomputable def mobiusUnitToPos : Set.Ioo (0 : ℝ) 1 ≃ Set.Ioi (0 : ℝ) where
  toFun x := ⟨x.1 / (1 - x.1), div_pos x.2.1 (sub_pos.2 x.2.2)⟩
  invFun t := ⟨t.1 / (1 + t.1), div_pos t.2 (by linarith [t.2.out]),
    (div_lt_one (by linarith [t.2.out])).2 (by linarith [t.2.out])⟩
  left_inv x := by ext; have h : 1 - x.1 ≠ 0 := sub_ne_zero.2 (ne_of_gt x.2.2); field_simp; ring
  right_inv t := by ext; have h : 1 + t.1 ≠ 0 := ne_of_gt (by linarith [t.2.out]); field_simp; ring

theorem mobiusUnitToPos_def :
    mobiusUnitToPos =
      { toFun := fun x => ⟨x.1 / (1 - x.1), div_pos x.2.1 (sub_pos.2 x.2.2)⟩
        invFun := fun t => ⟨t.1 / (1 + t.1), div_pos t.2 (by linarith [t.2.out]),
          (div_lt_one (by linarith [t.2.out])).2 (by linarith [t.2.out])⟩
        left_inv := fun x => by
          ext; have h : 1 - x.1 ≠ 0 := sub_ne_zero.2 (ne_of_gt x.2.2); field_simp; ring
        right_inv := fun t => by
          ext; have h : 1 + t.1 ≠ 0 := ne_of_gt (by linarith [t.2.out]); field_simp; ring } := by
            rfl

@[simp] theorem mobiusUnitToPos_apply (x : Set.Ioo (0 : ℝ) 1) :
    mobiusUnitToPos x = ⟨x.1 / (1 - x.1), div_pos x.2.1 (sub_pos.2 x.2.2)⟩ := by rfl

@[simp] theorem mobiusUnitToPos_symm_apply (t : Set.Ioi (0 : ℝ)) :
    mobiusUnitToPos.symm t = ⟨t.1 / (1 + t.1), div_pos t.2 (by linarith [t.2.out]),
      (div_lt_one (by linarith [t.2.out])).2 (by linarith [t.2.out])⟩ := by rfl

theorem coe_mobiusUnitToPos_apply (x : Set.Ioo (0 : ℝ) 1) :
    (mobiusUnitToPos x : ℝ) = x.1 / (1 - x.1) := by rfl

theorem coe_mobiusUnitToPos_symm_apply (t : Set.Ioi (0 : ℝ)) :
    (mobiusUnitToPos.symm t : ℝ) = t.1 / (1 + t.1) := by rfl

/-- Reduced quadratic $g(t) = -q t^2 + (-q - a + c) t + c$ obtained under $t = x / (1 - x)$. -/
def reducedQuadratic (T S q t : ℝ) : ℝ :=
  -q * t ^ 2 + (-q - coeffA T S + coeffC T S q) * t + coeffC T S q

theorem reducedQuadratic_def (T S q t : ℝ) :
    reducedQuadratic T S q t =
      -q * t ^ 2 + (-q - coeffA T S + coeffC T S q) * t + coeffC T S q := by rfl

/-- Algebraic identity $h(t / (1 + t)) (1 + t)^2 = g(t)$ for $1 + t \neq 0$. -/
theorem socialDilemmaQuadratic_mobius_mul_sq (T S q t : ℝ) (ht : 1 + t ≠ 0) :
    socialDilemmaQuadratic T S q (t / (1 + t)) * (1 + t) ^ 2 = reducedQuadratic T S q t := by
  rw [socialDilemmaQuadratic_def, reducedQuadratic_def, coeffA_def, coeffB_def, coeffC_def]
  field_simp; ring

theorem socialDilemmaQuadratic_mobius_eq_zero_iff (T S q : ℝ) (t : Set.Ioi (0 : ℝ)) :
    socialDilemmaQuadratic T S q (mobiusUnitToPos.symm t : ℝ) = 0 ↔
      reducedQuadratic T S q t.1 = 0 := by
  have ht : 1 + t.1 ≠ 0 := by linarith [t.2.out]
  have hsq : (1 + t.1) ^ 2 ≠ 0 := pow_ne_zero 2 ht
  rw [coe_mobiusUnitToPos_symm_apply, ← socialDilemmaQuadratic_mobius_mul_sq T S q t.1 ht,
    mul_eq_zero, or_iff_left hsq]

/-- Bijection between social-dilemma equilibria for $q > 0$ and the disjoint union of the boundary
equilibrium $x = 0$ with positive roots of `reducedQuadratic`. -/
noncomputable def equilibriaEquivZeroOrPosRoots {T S q : ℝ} (hq : 0 < q) :
    replicatorMutatorEquilibria (socialDilemmaMatrix T S) (twoStrategyMutation q) ≃
      Unit ⊕ {t : ℝ | 0 < t ∧ reducedQuadratic T S q t = 0} :=
  (equilibriaEquivUnitRoots T S q).trans
    { toFun := fun x => by
        classical
        by_cases hx0 : x.1.1 = 0
        · exact Sum.inl ()
        · have hc := x.2
          rw [Set.mem_ofPred_eq, socialDilemmaCubic_eq_mul_quadratic, mul_eq_zero] at hc
          have hquad := hc.resolve_left hx0
          have hx1 : x.1.1 ≠ 1 := fun h1 => by
            rw [h1, socialDilemmaQuadratic_one] at hquad; linarith
          let u : Set.Ioo (0 : ℝ) 1 :=
            ⟨x.1.1, lt_of_le_of_ne x.1.2.1 (Ne.symm hx0), lt_of_le_of_ne x.1.2.2 hx1⟩
          exact Sum.inr ⟨(mobiusUnitToPos u).1, (mobiusUnitToPos u).2, by
            rw [← socialDilemmaQuadratic_mobius_eq_zero_iff, Equiv.symm_apply_apply]; exact hquad⟩
      invFun
        | Sum.inl () => ⟨⟨0, le_rfl, zero_le_one⟩, by
            rw [Set.mem_ofPred_eq, socialDilemmaCubic_eq_mul_quadratic]; exact zero_mul _⟩
        | Sum.inr t =>
          let u := mobiusUnitToPos.symm ⟨t.1, t.2.1⟩
          ⟨⟨u.1, le_of_lt u.2.1, le_of_lt u.2.2⟩, by
            rw [Set.mem_ofPred_eq, socialDilemmaCubic_eq_mul_quadratic, mul_eq_zero]
            exact Or.inr ((socialDilemmaQuadratic_mobius_eq_zero_iff T S q ⟨t.1, t.2.1⟩).2 t.2.2)⟩
      left_inv := fun x => by
        classical
        by_cases hx0 : x.1.1 = 0
        · simp only [hx0, ↓reduceDIte]; ext1; ext; exact hx0.symm
        · simp only [hx0, ↓reduceDIte]; ext1; ext
          change (mobiusUnitToPos.symm (mobiusUnitToPos _)).1 = x.1.1; rw [Equiv.symm_apply_apply]
      right_inv
        | Sum.inl () => by classical simp
        | Sum.inr t => by
          classical
          have hu0 : (mobiusUnitToPos.symm ⟨t.1, t.2.1⟩).1 ≠ 0 :=
            ne_of_gt (mobiusUnitToPos.symm ⟨t.1, t.2.1⟩).2.1
          simp only [hu0, ↓reduceDIte, Sum.inr.injEq]; ext1
          change (mobiusUnitToPos (mobiusUnitToPos.symm ⟨t.1, t.2.1⟩)).1 = t.1
          rw [Equiv.apply_symm_apply] }

theorem equilibriaEquivZeroOrPosRoots_def {T S q : ℝ} (hq : 0 < q) :
    equilibriaEquivZeroOrPosRoots (T := T) (S := S) hq =
      (equilibriaEquivUnitRoots T S q).trans
        { toFun := fun x => by
            classical
            by_cases hx0 : x.1.1 = 0
            · exact Sum.inl ()
            · have hc := x.2
              rw [Set.mem_ofPred_eq, socialDilemmaCubic_eq_mul_quadratic, mul_eq_zero] at hc
              have hquad := hc.resolve_left hx0
              have hx1 : x.1.1 ≠ 1 := fun h1 => by
                rw [h1, socialDilemmaQuadratic_one] at hquad; linarith
              let u : Set.Ioo (0 : ℝ) 1 :=
                ⟨x.1.1, lt_of_le_of_ne x.1.2.1 (Ne.symm hx0), lt_of_le_of_ne x.1.2.2 hx1⟩
              exact Sum.inr ⟨(mobiusUnitToPos u).1, (mobiusUnitToPos u).2, by
                rw [← socialDilemmaQuadratic_mobius_eq_zero_iff, Equiv.symm_apply_apply]
                exact hquad⟩
          invFun
            | Sum.inl () => ⟨⟨0, le_rfl, zero_le_one⟩, by
                rw [Set.mem_ofPred_eq, socialDilemmaCubic_eq_mul_quadratic]; exact zero_mul _⟩
            | Sum.inr t =>
              let u := mobiusUnitToPos.symm ⟨t.1, t.2.1⟩
              ⟨⟨u.1, le_of_lt u.2.1, le_of_lt u.2.2⟩, by
                rw [Set.mem_ofPred_eq, socialDilemmaCubic_eq_mul_quadratic, mul_eq_zero]
                exact Or.inr
                  ((socialDilemmaQuadratic_mobius_eq_zero_iff T S q ⟨t.1, t.2.1⟩).2 t.2.2)⟩
          left_inv := fun x => by
            classical
            by_cases hx0 : x.1.1 = 0
            · simp only [hx0, ↓reduceDIte]; ext1; ext; exact hx0.symm
            · simp only [hx0, ↓reduceDIte]; ext1; ext
              change (mobiusUnitToPos.symm (mobiusUnitToPos _)).1 = x.1.1
              rw [Equiv.symm_apply_apply]
          right_inv
            | Sum.inl () => by classical simp
            | Sum.inr t => by
              classical
              have hu0 : (mobiusUnitToPos.symm ⟨t.1, t.2.1⟩).1 ≠ 0 :=
                ne_of_gt (mobiusUnitToPos.symm ⟨t.1, t.2.1⟩).2.1
              simp only [hu0, ↓reduceDIte, Sum.inr.injEq]; ext1
              change (mobiusUnitToPos (mobiusUnitToPos.symm ⟨t.1, t.2.1⟩)).1 = t.1
              rw [Equiv.apply_symm_apply] } := by rfl

private theorem finite_pos_roots_reducedQuadratic (T S q : ℝ) (hq : q ≠ 0) :
    Finite {t : ℝ | 0 < t ∧ reducedQuadratic T S q t = 0} := by
  classical
  set B := -q - coeffA T S + coeffC T S q
  set C := coeffC T S q
  set Δ := B ^ 2 + 4 * q * C
  let s : Finset ℝ := {B / (2 * q), (B - Real.sqrt Δ) / (2 * q), (B + Real.sqrt Δ) / (2 * q)}
  have hsub : ∀ t : ℝ, 0 < t ∧ reducedQuadratic T S q t = 0 → t ∈ s := by
    rintro t ⟨_, ht⟩
    rw [reducedQuadratic_def] at ht
    have hq_neg : -q ≠ 0 := neg_ne_zero.2 hq
    have hquad : (-q) * (t * t) + B * t + C = 0 := by linear_combination ht
    have hdisc_eq : discrim (-q) B C = Δ := by simp [discrim, Δ]
    rcases lt_trichotomy Δ 0 with hΔ | hΔ | hΔ
    · have hsq := discrim_eq_sq_of_quadratic_eq_zero hquad
      rw [hdisc_eq] at hsq; nlinarith [sq_nonneg (2 * (-q) * t + B)]
    · rw [← hdisc_eq] at hΔ
      have hr := (quadratic_eq_zero_iff_of_discrim_eq_zero hq_neg hΔ t).1 hquad
      have hr' : t = B / (2 * q) := by rw [hr]; field_simp
      simp [s, hr']
    · have hsq : discrim (-q) B C = Real.sqrt Δ * Real.sqrt Δ := by
        rw [hdisc_eq, Real.mul_self_sqrt (le_of_lt hΔ)]
      rcases (quadratic_eq_zero_iff hq_neg hsq t).1 hquad with hr | hr
      · have hr' : t = (B - Real.sqrt Δ) / (2 * q) := by rw [hr]; field_simp; ring
        simp [s, hr']
      · have hr' : t = (B + Real.sqrt Δ) / (2 * q) := by rw [hr]; field_simp; ring
        simp [s, hr']
  exact @Finite.of_injective _ (s : Set ℝ) (Finset.finite_toSet s)
    (fun x => ⟨x.1, hsub x.1 x.2⟩) (fun a b h => Subtype.ext (Subtype.mk.inj h))

/-- For $q > 0$, the equilibrium count equals $1$ plus the number of positive roots of
`reducedQuadratic`. -/
theorem equilibriumCount_eq_one_add_card_pos_roots {T S q : ℝ} (hq : 0 < q) :
    equilibriumCount (socialDilemmaMatrix T S) (twoStrategyMutation q) =
      1 + Nat.card {t : ℝ | 0 < t ∧ reducedQuadratic T S q t = 0} := by
  have hfin : Finite {t : ℝ | 0 < t ∧ reducedQuadratic T S q t = 0} :=
    finite_pos_roots_reducedQuadratic T S q (ne_of_gt hq)
  rw [equilibriumCount_def, Nat.card_congr (equilibriaEquivZeroOrPosRoots hq),
    Nat.card_sum, Nat.card_unique]

/-- Discriminant $\Delta = (-q - a + c)^2 + 4 q c$ of `reducedQuadratic`. -/
def reducedDiscrim (T S q : ℝ) : ℝ :=
  (-q - coeffA T S + coeffC T S q) ^ 2 + 4 * q * coeffC T S q

theorem reducedDiscrim_def (T S q : ℝ) :
    reducedDiscrim T S q = (-q - coeffA T S + coeffC T S q) ^ 2 + 4 * q * coeffC T S q := by rfl

/-- Expansion of $\Delta$ as a quadratic polynomial in $T$. -/
theorem reducedDiscrim_eq_quadratic_T (T S q : ℝ) :
    reducedDiscrim T S q =
      (1 - q) ^ 2 * T ^ 2 + 2 * ((q - q ^ 2) * S + q ^ 2 + 2 * q - 1) * T +
        q ^ 2 * S ^ 2 + 2 * q * (1 - q) * S + (q - 1) ^ 2 := by
  rw [reducedDiscrim_def, coeffA_def, coeffC_def]; ring

/-- Discriminant with respect to $T$ of the quadratic expression for $\Delta$. -/
theorem discrim_reducedDiscrim_T (S q : ℝ) :
    discrim ((1 - q) ^ 2) (2 * ((q - q ^ 2) * S + q ^ 2 + 2 * q - 1))
        (q ^ 2 * S ^ 2 + 2 * q * (1 - q) * S + (q - 1) ^ 2) =
      16 * (q * (2 * q - 1) * (q - (q - 1) * S)) := by
  rw [discrim]; ring

theorem discrim_reducedDiscrim_T_eq (S q : ℝ) :
    16 * (q * (2 * q - 1) * (q - (q - 1) * S)) =
      16 * (2 * q ^ 3 - q ^ 2 - (2 * q ^ 3 - 3 * q ^ 2 + q) * S) := by ring

/-- Expansion of $\Delta$ as a quadratic polynomial in $S$. -/
theorem reducedDiscrim_eq_quadratic_S (T S q : ℝ) :
    reducedDiscrim T S q =
      q ^ 2 * S ^ 2 + 2 * q * (1 - q) * (T + 1) * S +
        (4 * q ^ 2 * T + (1 - q) ^ 2 * (T - 1) ^ 2) := by
  rw [reducedDiscrim_def, coeffA_def, coeffC_def]; ring

/-- Discriminant with respect to $S$ of the quadratic expression for $\Delta$. -/
theorem discrim_reducedDiscrim_S (T q : ℝ) :
    discrim (q ^ 2) (2 * q * (1 - q) * (T + 1)) (4 * q ^ 2 * T + (1 - q) ^ 2 * (T - 1) ^ 2) =
      16 * q ^ 2 * T * (1 - 2 * q) := by
  rw [discrim]; ring

/-- Lower root $T_1(S, q)$ of $\Delta(T) = 0$. -/
noncomputable def threshT₁ (S q : ℝ) : ℝ :=
  (-((1 - q) * q * S + q ^ 2 + 2 * q - 1) -
      2 * Real.sqrt (2 * q ^ 3 - q ^ 2 - (2 * q ^ 3 - 3 * q ^ 2 + q) * S)) / (1 - q) ^ 2

theorem threshT₁_def (S q : ℝ) :
    threshT₁ S q =
      (-((1 - q) * q * S + q ^ 2 + 2 * q - 1) -
          2 * Real.sqrt (2 * q ^ 3 - q ^ 2 - (2 * q ^ 3 - 3 * q ^ 2 + q) * S)) /
        (1 - q) ^ 2 := by rfl

/-- Upper root $T_2(S, q)$ of $\Delta(T) = 0$. -/
noncomputable def threshT₂ (S q : ℝ) : ℝ :=
  (-((1 - q) * q * S + q ^ 2 + 2 * q - 1) +
      2 * Real.sqrt (2 * q ^ 3 - q ^ 2 - (2 * q ^ 3 - 3 * q ^ 2 + q) * S)) / (1 - q) ^ 2

theorem threshT₂_def (S q : ℝ) :
    threshT₂ S q =
      (-((1 - q) * q * S + q ^ 2 + 2 * q - 1) +
          2 * Real.sqrt (2 * q ^ 3 - q ^ 2 - (2 * q ^ 3 - 3 * q ^ 2 + q) * S)) /
        (1 - q) ^ 2 := by rfl

/-- Lower threshold $s_1(q) = -q(1 - q) / (1 - 2q)$ for $S$. -/
noncomputable def threshS₁ (q : ℝ) : ℝ := -q * (1 - q) / (1 - 2 * q)

theorem threshS₁_def (q : ℝ) : threshS₁ q = -q * (1 - q) / (1 - 2 * q) := by rfl

/-- Upper threshold $s_2(q) = q / (q - 1)$ for $S$. -/
noncomputable def threshS₂ (q : ℝ) : ℝ := q / (q - 1)

theorem threshS₂_def (q : ℝ) : threshS₂ q = q / (q - 1) := by rfl

/-- Critical threshold $T_3(S, q) = (q - 1) S / q$ where $c = 0$. -/
noncomputable def threshT₃ (S q : ℝ) : ℝ := (q - 1) * S / q

theorem threshT₃_def (S q : ℝ) : threshT₃ S q = (q - 1) * S / q := by rfl

/-- For $0 < q < 1 / 2$, $s_1(q) < s_2(q)$. -/
theorem threshS₁_lt_threshS₂ {q : ℝ} (hq : 0 < q) (hq' : q < 1 / 2) :
    threshS₁ q < threshS₂ q := by
  rw [threshS₁_def, threshS₂_def, ← sub_pos]
  have h1 : 0 < 1 - q := by linarith
  have h2 : 0 < 1 - 2 * q := by linarith
  have hq1 : q - 1 ≠ 0 := by linarith
  have h2' : 1 - 2 * q ≠ 0 := ne_of_gt h2
  have hdiff : q / (q - 1) - -q * (1 - q) / (1 - 2 * q) = q ^ 3 / ((1 - q) * (1 - 2 * q)) := by
    rw [div_sub_div _ _ hq1 h2',
      div_eq_div_iff (mul_ne_zero hq1 h2') (mul_ne_zero (ne_of_gt h1) h2')]
    ring
  rw [hdiff]
  exact div_pos (pow_pos hq 3) (mul_pos h1 h2)

/-- For $0 < q < 1 / 2$, $s_2(q) \in (-1, 0)$. -/
theorem threshS₂_mem_Ioo {q : ℝ} (hq : 0 < q) (hq' : q < 1 / 2) :
    threshS₂ q ∈ Set.Ioo (-1 : ℝ) 0 := by
  rw [threshS₂_def, Set.mem_Ioo]
  have hq1 : q - 1 < 0 := by linarith
  refine ⟨?_, div_neg_of_pos_of_neg hq hq1⟩
  rw [lt_div_iff_of_neg hq1]; linarith

/-- For $0 < q < 1 / 2$, $s_1(q) < 0$. -/
theorem threshS₁_neg {q : ℝ} (hq : 0 < q) (hq' : q < 1 / 2) :
    threshS₁ q < 0 := by
  rw [threshS₁_def]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.2 hq) (by linarith)) (by linarith)

/-- For all $S, q \in \mathbb{R}$, $T_1(S, q) \le T_2(S, q)$. -/
theorem threshT₁_le_threshT₂ (S q : ℝ) :
    threshT₁ S q ≤ threshT₂ S q := by
  rw [threshT₁_def, threshT₂_def]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg (1 - q))
  linarith [Real.sqrt_nonneg (2 * q ^ 3 - q ^ 2 - (2 * q ^ 3 - 3 * q ^ 2 + q) * S)]

/-- Factorization of $\Delta(T, S, q)$ in terms of $T_1(S, q)$ and $T_2(S, q)$. -/
theorem reducedDiscrim_eq_mul_sub_threshT {S q : ℝ} (hq : q ≠ 1)
    (hD : 0 ≤ 2 * q ^ 3 - q ^ 2 - (2 * q ^ 3 - 3 * q ^ 2 + q) * S) (T : ℝ) :
    reducedDiscrim T S q = (1 - q) ^ 2 * (T - threshT₁ S q) * (T - threshT₂ S q) := by
  rw [reducedDiscrim_eq_quadratic_T, threshT₁_def, threshT₂_def]
  set D := 2 * q ^ 3 - q ^ 2 - (2 * q ^ 3 - 3 * q ^ 2 + q) * S
  set M := (1 - q) * q * S + q ^ 2 + 2 * q - 1
  have h1q : 1 - q ≠ 0 := sub_ne_zero.2 hq.symm
  have hsq : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD
  have hfac : (1 - q) ^ 2 * (T - (-M - 2 * Real.sqrt D) / (1 - q) ^ 2) *
      (T - (-M + 2 * Real.sqrt D) / (1 - q) ^ 2) =
      ((1 - q) ^ 2 * T + M) ^ 2 / (1 - q) ^ 2 - 4 * Real.sqrt D ^ 2 / (1 - q) ^ 2 := by
    field_simp; ring
  rw [hfac, hsq]; field_simp; dsimp [M, D]; ring

private theorem reducedQuadratic_eq_zero_iff_of_discrim_pos {T S q : ℝ} (hq : 0 < q)
    (hΔ : 0 < reducedDiscrim T S q) (t : ℝ) :
    reducedQuadratic T S q t = 0 ↔
      t = (-q - coeffA T S + coeffC T S q - Real.sqrt (reducedDiscrim T S q)) / (2 * q) ∨
        t = (-q - coeffA T S + coeffC T S q + Real.sqrt (reducedDiscrim T S q)) / (2 * q) := by
  set B := -q - coeffA T S + coeffC T S q
  set C := coeffC T S q
  set Δ := reducedDiscrim T S q
  set s := Real.sqrt Δ
  have hs_sq : s * s = Δ := Real.mul_self_sqrt (le_of_lt hΔ)
  have hq_neg : -q ≠ 0 := neg_ne_zero.2 (ne_of_gt hq)
  have hdisc : discrim (-q) B C = s * s := by
    rw [hs_sq]; dsimp only [Δ]; rw [reducedDiscrim_def, discrim]; ring
  rw [reducedQuadratic_def]
  have h0 : -q * t ^ 2 + B * t + C = (-q) * (t * t) + B * t + C := by ring
  rw [h0, quadratic_eq_zero_iff hq_neg hdisc t]
  have hr1 : (-B + s) / (2 * -q) = (B - s) / (2 * q) := by field_simp; ring
  have hr2 : (-B - s) / (2 * -q) = (B + s) / (2 * q) := by field_simp; ring
  rw [hr1, hr2]

private theorem card_pos_roots_of_three_cond {T S q : ℝ} (hq : 0 < q)
    (hΔ : reducedDiscrim T S q > 0) (hC : coeffC T S q < 0)
    (hB : -q - coeffA T S + coeffC T S q > 0) :
    Nat.card {t : ℝ | 0 < t ∧ reducedQuadratic T S q t = 0} = 2 := by
  classical
  set B := -q - coeffA T S + coeffC T S q
  set s := Real.sqrt (reducedDiscrim T S q)
  have hs_pos : 0 < s := Real.sqrt_pos.2 hΔ
  have hs_lt_B : s < B := by
    have hs_sq : s * s = B ^ 2 + 4 * q * coeffC T S q :=
      (Real.mul_self_sqrt (le_of_lt hΔ)).trans (reducedDiscrim_def T S q)
    have h4qC : 4 * q * coeffC T S q < 0 := mul_neg_of_pos_of_neg (by linarith) hC
    nlinarith
  let t₁ := (B - s) / (2 * q)
  let t₂ := (B + s) / (2 * q)
  have ht₁_pos : 0 < t₁ := div_pos (by linarith) (by linarith)
  have ht₂_pos : 0 < t₂ := div_pos (by linarith) (by linarith)
  have ht₁₂ : t₁ ≠ t₂ := fun h => by
    have : B - s = B + s := (div_left_inj₀ (by linarith : (2 * q) ≠ 0)).1 h; linarith
  rw [Nat.subtype_card ({t₁, t₂} : Finset ℝ)]
  · simp [ht₁₂]
  · intro t
    simp only [Finset.mem_insert, Finset.mem_singleton, Set.mem_ofPred_eq]
    rw [reducedQuadratic_eq_zero_iff_of_discrim_pos hq hΔ t]
    exact ⟨fun h => h.elim (fun h1 => ⟨h1 ▸ ht₁_pos, Or.inl h1⟩)
      (fun h2 => ⟨h2 ▸ ht₂_pos, Or.inr h2⟩), fun h => h.2⟩

private theorem card_pos_roots_of_C_pos {T S q : ℝ} (hq : 0 < q) (hC : coeffC T S q > 0) :
    Nat.card {t : ℝ | 0 < t ∧ reducedQuadratic T S q t = 0} = 1 := by
  classical
  set B := -q - coeffA T S + coeffC T S q
  have hΔ : 0 < reducedDiscrim T S q := by
    rw [reducedDiscrim_def]
    have h4qC : 0 < 4 * q * coeffC T S q := mul_pos (by linarith) hC
    nlinarith [sq_nonneg B]
  set s := Real.sqrt (reducedDiscrim T S q)
  have hs_pos : 0 < s := Real.sqrt_pos.2 hΔ
  have hB_lt_s : B < s ∧ -B < s := by
    have hs_sq : s * s = B ^ 2 + 4 * q * coeffC T S q :=
      (Real.mul_self_sqrt (le_of_lt hΔ)).trans (reducedDiscrim_def T S q)
    have h4qC : 0 < 4 * q * coeffC T S q := mul_pos (by linarith) hC
    exact ⟨by nlinarith, by nlinarith⟩
  let t₁ := (B - s) / (2 * q)
  let t₂ := (B + s) / (2 * q)
  have ht₁_neg : t₁ < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
  have ht₂_pos : 0 < t₂ := div_pos (by linarith) (by linarith)
  rw [Nat.subtype_card ({t₂} : Finset ℝ)]
  · simp
  · intro t
    simp only [Finset.mem_singleton, Set.mem_ofPred_eq]
    rw [reducedQuadratic_eq_zero_iff_of_discrim_pos hq hΔ t]
    refine ⟨fun h => ⟨h ▸ ht₂_pos, Or.inr h⟩, ?_⟩
    rintro ⟨ht_pos, h1 | h2⟩
    · linarith
    · exact h2

private theorem card_pos_roots_of_C_zero_B_pos {T S q : ℝ} (hq : 0 < q)
    (hC : coeffC T S q = 0) (hB : -q - coeffA T S + coeffC T S q > 0) :
    Nat.card {t : ℝ | 0 < t ∧ reducedQuadratic T S q t = 0} = 1 := by
  classical
  set B := -q - coeffA T S + coeffC T S q
  let t₀ := B / q
  have ht₀_pos : 0 < t₀ := div_pos hB hq
  rw [Nat.subtype_card ({t₀} : Finset ℝ)]
  · simp
  · intro t
    simp only [Finset.mem_singleton, Set.mem_ofPred_eq]
    rw [reducedQuadratic_def]
    change t = t₀ ↔ 0 < t ∧ -q * t ^ 2 + B * t + coeffC T S q = 0
    rw [hC, add_zero]
    have hfac : -q * t ^ 2 + B * t = t * (-q * t + B) := by ring
    rw [hfac, mul_eq_zero]
    constructor
    · rintro rfl; refine ⟨ht₀_pos, Or.inr ?_⟩; simp only [t₀]; field_simp; ring
    · rintro ⟨ht_pos, ht0 | hlin⟩
      · linarith
      · simp only [t₀]; rw [eq_div_iff (ne_of_gt hq)]; linarith

private theorem card_pos_roots_of_discrim_zero {T S q : ℝ} (hq : 0 < q)
    (hΔ : reducedDiscrim T S q = 0) (hB : -q - coeffA T S + coeffC T S q > 0) :
    Nat.card {t : ℝ | 0 < t ∧ reducedQuadratic T S q t = 0} = 1 := by
  classical
  set B := -q - coeffA T S + coeffC T S q
  set C := coeffC T S q
  let t₀ := B / (2 * q)
  have ht₀_pos : 0 < t₀ := div_pos hB (by linarith)
  have hdisc : discrim (-q) B C = 0 := by
    rw [discrim]; have hΔ' := hΔ; rw [reducedDiscrim_def] at hΔ'; linear_combination hΔ'
  rw [Nat.subtype_card ({t₀} : Finset ℝ)]
  · simp
  · intro t
    simp only [Finset.mem_singleton, Set.mem_ofPred_eq]
    rw [reducedQuadratic_def]
    have hquad_iff : -q * t ^ 2 + B * t + C = 0 ↔ t = t₀ := by
      have h0 : -q * t ^ 2 + B * t + C = (-q) * (t * t) + B * t + C := by ring
      rw [h0, quadratic_eq_zero_iff_of_discrim_eq_zero (neg_ne_zero.2 (ne_of_gt hq)) hdisc t]
      simp only [t₀]; field_simp
    rw [hquad_iff]
    exact ⟨fun h => ⟨h ▸ ht₀_pos, h⟩, fun h => h.2⟩

private theorem card_pos_roots_of_not_two_not_three {T S q : ℝ} (hq : 0 < q)
    (hnot2 : ¬ (coeffC T S q > 0 ∨
      (coeffC T S q = 0 ∧ -q - coeffA T S + coeffC T S q > 0) ∨
      (reducedDiscrim T S q = 0 ∧ coeffC T S q < 0 ∧ -q - coeffA T S + coeffC T S q > 0)))
    (hnot3 : ¬ (reducedDiscrim T S q > 0 ∧ coeffC T S q < 0 ∧
      -q - coeffA T S + coeffC T S q > 0)) :
    Nat.card {t : ℝ | 0 < t ∧ reducedQuadratic T S q t = 0} = 0 := by
  have hemp : IsEmpty {t : ℝ | 0 < t ∧ reducedQuadratic T S q t = 0} := by
    refine ⟨fun ⟨t, ht_pos, ht⟩ => ?_⟩
    set B := -q - coeffA T S + coeffC T S q
    set C := coeffC T S q
    rw [reducedQuadratic_def] at ht
    have hC_le : C ≤ 0 := not_lt.1 (fun h => hnot2 (Or.inl h))
    have hqt2 : 0 < q * t ^ 2 := mul_pos hq (sq_pos_of_pos ht_pos)
    rcases eq_or_lt_of_le hC_le with hC0 | hC_neg
    · have hB_le : B ≤ 0 := not_lt.1 (fun h => hnot2 (Or.inr (Or.inl ⟨hC0, h⟩)))
      have hBt : B * t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hB_le (le_of_lt ht_pos)
      linarith
    · by_cases hB : B > 0
      · have hΔ_nonneg : 0 ≤ reducedDiscrim T S q := by
          rw [reducedDiscrim_def]
          have hid : B ^ 2 + 4 * q * C =
              (2 * q * t - B) ^ 2 + 4 * q * (-q * t ^ 2 + B * t + C) := by ring
          change 0 ≤ B ^ 2 + 4 * q * C; rw [hid, ht, mul_zero, add_zero]; exact sq_nonneg _
        rcases eq_or_lt_of_le hΔ_nonneg with hΔ0 | hΔ_pos
        · exact hnot2 (Or.inr (Or.inr ⟨hΔ0.symm, hC_neg, hB⟩))
        · exact hnot3 ⟨hΔ_pos, hC_neg, hB⟩
      · have hB_le : B ≤ 0 := not_lt.1 hB
        have hBt : B * t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hB_le (le_of_lt ht_pos)
        linarith
  exact @Nat.card_of_isEmpty _ hemp

private theorem equilibriumCount_trichotomy {T S q : ℝ} (hq : 0 < q) :
    ((reducedDiscrim T S q > 0 ∧ coeffC T S q < 0 ∧ -q - coeffA T S + coeffC T S q > 0) ∧
        equilibriumCount (socialDilemmaMatrix T S) (twoStrategyMutation q) = 3) ∨
      ((coeffC T S q > 0 ∨
          (coeffC T S q = 0 ∧ -q - coeffA T S + coeffC T S q > 0) ∨
          (reducedDiscrim T S q = 0 ∧ coeffC T S q < 0 ∧ -q - coeffA T S + coeffC T S q > 0)) ∧
        equilibriumCount (socialDilemmaMatrix T S) (twoStrategyMutation q) = 2) ∨
      (¬ (reducedDiscrim T S q > 0 ∧ coeffC T S q < 0 ∧ -q - coeffA T S + coeffC T S q > 0) ∧
        ¬ (coeffC T S q > 0 ∨
          (coeffC T S q = 0 ∧ -q - coeffA T S + coeffC T S q > 0) ∨
          (reducedDiscrim T S q = 0 ∧ coeffC T S q < 0 ∧ -q - coeffA T S + coeffC T S q > 0)) ∧
        equilibriumCount (socialDilemmaMatrix T S) (twoStrategyMutation q) = 1) := by
  rw [equilibriumCount_eq_one_add_card_pos_roots hq]
  by_cases h3 : reducedDiscrim T S q > 0 ∧ coeffC T S q < 0 ∧
      -q - coeffA T S + coeffC T S q > 0
  · exact Or.inl ⟨h3, by rw [card_pos_roots_of_three_cond hq h3.1 h3.2.1 h3.2.2]⟩
  · by_cases h2 : coeffC T S q > 0 ∨
        (coeffC T S q = 0 ∧ -q - coeffA T S + coeffC T S q > 0) ∨
        (reducedDiscrim T S q = 0 ∧ coeffC T S q < 0 ∧ -q - coeffA T S + coeffC T S q > 0)
    · refine Or.inr (Or.inl ⟨h2, ?_⟩)
      rcases h2 with hC | ⟨hC, hB⟩ | ⟨hΔ, _, hB⟩
      · rw [card_pos_roots_of_C_pos hq hC]
      · rw [card_pos_roots_of_C_zero_B_pos hq hC hB]
      · rw [card_pos_roots_of_discrim_zero hq hΔ hB]
    · exact Or.inr (Or.inr ⟨h3, h2, by rw [card_pos_roots_of_not_two_not_three hq h2 h3]⟩)

/-- For $q > 0$, the number of equilibria of any pairwise social dilemma lies in $\{1, 2, 3\}$. -/
theorem equilibriumCount_mem_one_two_three {T S q : ℝ} (hq : 0 < q) :
    1 ≤ equilibriumCount (socialDilemmaMatrix T S) (twoStrategyMutation q) ∧
      equilibriumCount (socialDilemmaMatrix T S) (twoStrategyMutation q) ≤ 3 := by
  rcases equilibriumCount_trichotomy (T := T) (S := S) hq with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ <;> omega

/-- Exact characterization of when a pairwise social dilemma has $3$ equilibria for $q > 0$. -/
theorem equilibriumCount_eq_three_iff {T S q : ℝ} (hq : 0 < q) :
    equilibriumCount (socialDilemmaMatrix T S) (twoStrategyMutation q) = 3 ↔
      reducedDiscrim T S q > 0 ∧ coeffC T S q < 0 ∧ -q - coeffA T S + coeffC T S q > 0 := by
  rcases equilibriumCount_trichotomy (T := T) (S := S) hq with ⟨h3, hc⟩ | ⟨h2, hc⟩ | ⟨h3, _, hc⟩
  · exact ⟨fun _ => h3, fun _ => hc⟩
  · refine ⟨fun h => absurd (hc.symm.trans h) (by norm_num), fun h3 => ?_⟩
    rcases h2 with hC | ⟨hC, _⟩ | ⟨hΔ, _, _⟩ <;> linarith [h3.1, h3.2.1]
  · exact ⟨fun h => absurd (hc.symm.trans h) (by norm_num), fun h => absurd h h3⟩

/-- Exact characterization of when a pairwise social dilemma has $2$ equilibria for $q > 0$. -/
theorem equilibriumCount_eq_two_iff {T S q : ℝ} (hq : 0 < q) :
    equilibriumCount (socialDilemmaMatrix T S) (twoStrategyMutation q) = 2 ↔
      coeffC T S q > 0 ∨
        (coeffC T S q = 0 ∧ -q - coeffA T S + coeffC T S q > 0) ∨
        (reducedDiscrim T S q = 0 ∧ coeffC T S q < 0 ∧ -q - coeffA T S + coeffC T S q > 0) := by
  rcases equilibriumCount_trichotomy (T := T) (S := S) hq with ⟨h3, hc⟩ | ⟨h2, hc⟩ | ⟨_, h2, hc⟩
  · refine ⟨fun h => absurd (hc.symm.trans h) (by norm_num), fun h2 => ?_⟩
    rcases h2 with hC | ⟨hC, _⟩ | ⟨hΔ, _, _⟩ <;> linarith [h3.1, h3.2.1]
  · exact ⟨fun _ => h2, fun _ => hc⟩
  · exact ⟨fun h => absurd (hc.symm.trans h) (by norm_num), fun h => absurd h h2⟩

/-- Exact characterization of when a pairwise social dilemma has $1$ equilibrium for $q > 0$. -/
theorem equilibriumCount_eq_one_iff {T S q : ℝ} (hq : 0 < q) :
    equilibriumCount (socialDilemmaMatrix T S) (twoStrategyMutation q) = 1 ↔
      equilibriumCount (socialDilemmaMatrix T S) (twoStrategyMutation q) ≠ 2 ∧
        equilibriumCount (socialDilemmaMatrix T S) (twoStrategyMutation q) ≠ 3 := by
  obtain ⟨hge1, hle3⟩ := equilibriumCount_mem_one_two_three (T := T) (S := S) hq
  omega

end MobiusAndRootClassification

section NonVacuityWitnesses

/-- Concrete $(T, S) \in [0, 2] \times [-1, 1]$ parameter witnesses for each of the four
normalized pairwise social dilemma regimes: Prisoner's Dilemma, Snow-Drift, Stag Hunt, and
Harmony. -/
theorem exists_socialDilemma_regimes :
    (∃ T S : ℝ, T ∈ Set.Icc (0 : ℝ) 2 ∧ S ∈ Set.Icc (-1 : ℝ) 1 ∧ IsPrisonersDilemma T S) ∧
    (∃ T S : ℝ, T ∈ Set.Icc (0 : ℝ) 2 ∧ S ∈ Set.Icc (-1 : ℝ) 1 ∧ IsSnowDrift T S) ∧
    (∃ T S : ℝ, T ∈ Set.Icc (0 : ℝ) 2 ∧ S ∈ Set.Icc (-1 : ℝ) 1 ∧ IsStagHunt T S) ∧
    (∃ T S : ℝ, T ∈ Set.Icc (0 : ℝ) 2 ∧ S ∈ Set.Icc (-1 : ℝ) 1 ∧ IsHarmony T S) := by
  refine ⟨⟨3 / 2, -(1 / 2), ?_⟩, ⟨3 / 2, 1 / 2, ?_⟩, ⟨1 / 2, -(1 / 2), ?_⟩, ⟨1 / 2, 1 / 2, ?_⟩⟩
  · simp only [Set.mem_Icc, isPrisonersDilemma_iff]; norm_num
  · simp only [Set.mem_Icc, isSnowDrift_iff]; norm_num
  · simp only [Set.mem_Icc, isStagHunt_iff]; norm_num
  · simp only [Set.mem_Icc, isHarmony_iff]; norm_num

/-- Concrete $(T, S, q)$ triples with $0 < q < 1 / 2$ and genuine social-dilemma payoffs
achieving equilibrium counts $1$, $2$, and $3$. -/
theorem exists_equilibriumCount_one_two_three :
    (∃ T S q : ℝ, (0 < q ∧ q < 1 / 2) ∧ IsPrisonersDilemma T S ∧
      equilibriumCount (socialDilemmaMatrix T S) (twoStrategyMutation q) = 1) ∧
    (∃ T S q : ℝ, (0 < q ∧ q < 1 / 2) ∧ IsSnowDrift T S ∧
      equilibriumCount (socialDilemmaMatrix T S) (twoStrategyMutation q) = 2) ∧
    (∃ T S q : ℝ, (0 < q ∧ q < 1 / 2) ∧ IsStagHunt T S ∧
      equilibriumCount (socialDilemmaMatrix T S) (twoStrategyMutation q) = 3) := by
  refine ⟨⟨3 / 2, -(1 / 2), 1 / 4, ?_⟩, ⟨3 / 2, 1 / 2, 1 / 4, ?_⟩, ⟨1 / 2, -(1 / 2), 1 / 10, ?_⟩⟩
  · refine ⟨by norm_num, by rw [isPrisonersDilemma_iff]; norm_num, ?_⟩
    have hq0 : (0 : ℝ) < 1 / 4 := by norm_num
    rw [equilibriumCount_eq_one_iff hq0, ne_eq, ne_eq,
      equilibriumCount_eq_two_iff (T := 3 / 2) (S := -(1 / 2)) hq0,
      equilibriumCount_eq_three_iff (T := 3 / 2) (S := -(1 / 2)) hq0]
    simp only [reducedDiscrim_def, coeffA_def, coeffC_def]
    constructor
    · rintro (h1 | ⟨-, h2⟩ | ⟨h3, -⟩) <;> norm_num at *
    · rintro ⟨-, h2, -⟩; norm_num at h2
  · refine ⟨by norm_num, by rw [isSnowDrift_iff]; norm_num, ?_⟩
    have hq0 : (0 : ℝ) < 1 / 4 := by norm_num
    rw [equilibriumCount_eq_two_iff hq0]
    refine Or.inl ?_
    rw [coeffC_def]
    norm_num
  · refine ⟨by norm_num, by rw [isStagHunt_iff]; norm_num, ?_⟩
    have hq0 : (0 : ℝ) < 1 / 10 := by norm_num
    rw [equilibriumCount_eq_three_iff hq0]
    simp only [reducedDiscrim_def, coeffA_def, coeffC_def]
    norm_num

/-- Concrete $(T, S, q)$ triple with $0 < q < 1 / 2$ in the Harmony regime achieving equilibrium
count $2$. -/
theorem exists_harmony_equilibriumCount_two :
    ∃ T S q : ℝ, (0 < q ∧ q < 1 / 2) ∧ IsHarmony T S ∧
      equilibriumCount (socialDilemmaMatrix T S) (twoStrategyMutation q) = 2 := by
  refine ⟨1 / 2, 1 / 2, 1 / 4, by norm_num, by rw [isHarmony_iff]; norm_num, ?_⟩
  have hq0 : (0 : ℝ) < 1 / 4 := by norm_num
  rw [equilibriumCount_eq_two_iff hq0]
  refine Or.inl ?_
  rw [coeffC_def]
  norm_num

/-- Concrete simplex equilibrium witness with stochastic, doubly stochastic mutation matrix. -/
theorem exists_replicatorMutator_simplex_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (Q : Matrix (Fin 2) (Fin 2) ℝ)
      (x : Convexity.StdSimplex ℝ (Fin 2)),
      IsStochasticMutation Q ∧ Q ∈ doublyStochastic ℝ (Fin 2) ∧
        x ∈ replicatorMutatorEquilibria A Q :=
  ⟨socialDilemmaMatrix (3 / 2) (-(1 / 2)), twoStrategyMutation (1 / 4),
    simplexOfUnit ⟨0, le_rfl, zero_le_one⟩,
    isStochasticMutation_twoStrategyMutation (by norm_num),
    twoStrategyMutation_mem_doublyStochastic (by norm_num),
    zero_mem_replicatorMutatorEquilibria (3 / 2) (-(1 / 2)) (1 / 4)⟩

end NonVacuityWitnesses

end Papers.arxiv_2303_16558
