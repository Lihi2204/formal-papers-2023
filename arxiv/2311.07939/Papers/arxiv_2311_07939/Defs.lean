module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammadreza Doostmohammadian, Wei Jiang,
   Muwahida Liaquat, Alireza Aghasi, Houman Zarrabi, "Discretized Distributed Optimization over
   Dynamic Digraphs", arXiv:2311.07939, https://arxiv.org/abs/2311.07939. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Digraph.WeightedLaplacian
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Algebra.Order.Star.Real

/-!
# Core Definitions for Distributed Optimization over Dynamic Digraphs

Defines the fundamental operators, admissibility predicates, continuous-time and discrete-time
gradient-tracking dynamics, block system matrices, Lyapunov functionals, and smoothed
distributed support vector machine (D-SVM) objectives studied in Doostmohammadian, Jiang,
Liaquat, Aghasi, and Zarrabi, *Discretized Distributed Optimization over Dynamic Digraphs*
(`arXiv:2311.07939`).

## Main declarations

* `Papers.«arxiv-2311.07939».negOutLaplacian`,
  `Papers.«arxiv-2311.07939».maxNegOutLaplacianDiag`,
  `Papers.«arxiv-2311.07939».IsAdmissibleWeightMatrix`,
  `Papers.«arxiv-2311.07939».eulerConsensusMatrix`: negative out-Laplacian
  `W̄ = W - diag(outWeight W)`, maximum diagonal magnitude `w̄_max`, admissible weight matrices,
  and Euler consensus matrix `P_w = 1 + η • W̄`.
* `Papers.«arxiv-2311.07939».aggregateObjective`,
  `Papers.«arxiv-2311.07939».IsConsensusState`,
  `Papers.«arxiv-2311.07939».IsCTGradientTrackingSol`: distributed consensus-constrained
  optimization objective and continuous-time gradient-tracking ODE solutions.
* `Papers.«arxiv-2311.07939».dtGradientTrackingStep`,
  `Papers.«arxiv-2311.07939».dtGradientTrackingIter`,
  `Papers.«arxiv-2311.07939».dtGradientTrackingStepScaled`: discrete-time gradient-tracking
  updates and trajectories.
* `Papers.«arxiv-2311.07939».hessianBlockDiag`,
  `Papers.«arxiv-2311.07939».systemMatrix₀`,
  `Papers.«arxiv-2311.07939».systemMatrix₁`,
  `Papers.«arxiv-2311.07939».systemMatrix`,
  `Papers.«arxiv-2311.07939».eulerSystemMatrix`: block-diagonal Hessian `H`, continuous-time
  system matrix `M(α) = M₀ + α M₁`, and Euler system matrix `M_d(η, α) = I + η M(α)`.
* `Papers.«arxiv-2311.07939».nodeAvg`,
  `Papers.«arxiv-2311.07939».nodeDisagreement`,
  `Papers.«arxiv-2311.07939».disagreementNormSq`,
  `Papers.«arxiv-2311.07939».ctLyapunovEnergy`,
  `Papers.«arxiv-2311.07939».HasSpectralGap`: consensus average, disagreement energy, common
  Lyapunov functional, and mirror-Laplacian spectral gap predicate.
* `Papers.«arxiv-2311.07939».dsvmLocalLoss`: smoothed logarithmic hinge loss for D-SVM.

## Source correspondence

* `main_dsvm2.tex` (`arXiv:2311.07939`):
  * Section II.A & Assumption 2 (`\label{ass_Wg}`): `negOutLaplacian`, `maxNegOutLaplacianDiag`,
    `IsAdmissibleWeightMatrix`.
  * Section II.B Eqs. (1)–(3) (`\label{eq_prob}`, `\label{eq_prob_laplac}`,
    `\label{eq_prob_general}`): `aggregateObjective`, `IsConsensusState`.
  * Section III.A Eqs. (4)–(7) (`\label{eq_xdot}`, `\label{eq_ydot}`, `\label{eq_M}`):
    `IsCTGradientTrackingSol`, `hessianBlockDiag`, `systemMatrix₀`, `systemMatrix₁`,
    `systemMatrix`.
  * Section IV.A Eqs. (25)–(27) (`\label{eq_xydot_d}`, `\label{eq_xdot_d}`, `\label{eq_ydot_d}`)
    & Lemma 7 (`\label{lem_olfati}`): `eulerConsensusMatrix`, `eulerSystemMatrix`,
    `dtGradientTrackingStep`, `dtGradientTrackingIter`, `dtGradientTrackingStepScaled`.
  * Section V Eq. (36) (`\label{eq_svm_smooth}`): `dsvmLocalLoss`.
-/

@[expose] public section

open Matrix
open scoped Kronecker Matrix RealInnerProductSpace

namespace Papers.arxiv_2311_07939

/-! ### Digraph Negative Out-Laplacian and Admissible Weight Matrices -/

section DigraphDefs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The negative out-Laplacian `W̄ = -W.outLaplacian = W - diag(outWeight W)` used throughout
the continuous- and discrete-time consensus dynamics. For `i ≠ j`, `W̄ i j = W i j`, and on the
diagonal `W̄ i i = -(∑ j, W i j) + W i i = -∑_{j ≠ i} W i j`. -/
def negOutLaplacian (W : Matrix V V ℝ) : Matrix V V ℝ := -W.outLaplacian

theorem negOutLaplacian_def (W : Matrix V V ℝ) :
    negOutLaplacian W = -W.outLaplacian := rfl

@[simp, grind =]
theorem negOutLaplacian_apply (W : Matrix V V ℝ) (i j : V) :
    negOutLaplacian W i j = W i j - (if i = j then W.outWeight i else 0) := by
  simp [negOutLaplacian_def, outLaplacian_apply]

theorem negOutLaplacian_apply_of_ne (W : Matrix V V ℝ) {i j : V} (hij : i ≠ j) :
    negOutLaplacian W i j = W i j := by
  simp [hij]

theorem negOutLaplacian_diag (W : Matrix V V ℝ) (i : V) :
    negOutLaplacian W i i = -(∑ j ∈ Finset.univ.erase i, W i j) := by
  rw [negOutLaplacian_apply, outWeight_def]
  simp only [↓reduceIte]
  have h := Finset.add_sum_erase Finset.univ (fun j ↦ W i j) (Finset.mem_univ i)
  linarith

theorem negOutLaplacian_mulVec_apply (W : Matrix V V ℝ) (x : V → ℝ) (i : V) :
    (negOutLaplacian W *ᵥ x) i = -∑ j, W i j * (x i - x j) := by
  rw [negOutLaplacian_def, neg_mulVec, Pi.neg_apply, outLaplacian_mulVec_apply]

@[simp]
theorem negOutLaplacian_mulVec_const (W : Matrix V V ℝ) (c : ℝ) :
    negOutLaplacian W *ᵥ (fun _ ↦ c) = 0 := by
  rw [negOutLaplacian_def, neg_mulVec, outLaplacian_mulVec_const, neg_zero]

@[simp]
theorem negOutLaplacian_mulVec_one (W : Matrix V V ℝ) :
    negOutLaplacian W *ᵥ (1 : V → ℝ) = 0 :=
  negOutLaplacian_mulVec_const W 1

theorem one_vecMul_negOutLaplacian_eq_zero_iff (W : Matrix V V ℝ) :
    (1 : V → ℝ) ᵥ* negOutLaplacian W = 0 ↔ W.IsWeightBalanced := by
  rw [negOutLaplacian_def, vecMul_neg, neg_eq_zero,
    show (1 : V → ℝ) = fun _ ↦ (1 : ℝ) from rfl,
    ← isWeightBalanced_iff_vecMul_one_outLaplacian]

/-- Maximum off-diagonal row sum `w̄_max = max_i ∑_{j ≠ i} |W̄_{ij}|` (equals `max_i |W̄_{ii}|`
for nonnegative weights). -/
noncomputable def maxNegOutLaplacianDiag (W : Matrix V V ℝ) : ℝ :=
  if h : (Finset.univ : Finset V).Nonempty then
    Finset.univ.sup' h (fun i ↦ |negOutLaplacian W i i|)
  else 0

theorem maxNegOutLaplacianDiag_def (W : Matrix V V ℝ) :
    maxNegOutLaplacianDiag W =
      if h : (Finset.univ : Finset V).Nonempty then
        Finset.univ.sup' h (fun i ↦ |negOutLaplacian W i i|)
      else 0 := rfl

theorem maxNegOutLaplacianDiag_nonneg (W : Matrix V V ℝ) : 0 ≤ maxNegOutLaplacianDiag W := by
  rw [maxNegOutLaplacianDiag_def]
  split_ifs with h
  · obtain ⟨i, hi⟩ := h
    exact (abs_nonneg _).trans (Finset.le_sup' (fun k ↦ |negOutLaplacian W k k|) hi)
  · exact le_rfl

theorem abs_negOutLaplacian_diag_le_max (W : Matrix V V ℝ) (i : V) :
    |negOutLaplacian W i i| ≤ maxNegOutLaplacianDiag W := by
  have hne : (Finset.univ : Finset V).Nonempty := ⟨i, Finset.mem_univ i⟩
  rw [maxNegOutLaplacianDiag_def]
  simp only [hne, ↓reduceDIte]
  exact Finset.le_sup' (fun k ↦ |negOutLaplacian W k k|) (Finset.mem_univ i)

theorem offDiagRowSum_negOutLaplacian_eq_abs_diag {W : Matrix V V ℝ}
    (hW : W.IsNonnegWeightMatrix) (i : V) :
    (negOutLaplacian W).offDiagRowSum i = |negOutLaplacian W i i| := by
  rw [offDiagRowSum_def, negOutLaplacian_diag, abs_neg]
  have hnn : 0 ≤ ∑ j ∈ Finset.univ.erase i, W i j := Finset.sum_nonneg fun j _ ↦ hW i j
  rw [abs_of_nonneg hnn]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [negOutLaplacian_apply_of_ne W (Finset.mem_erase.mp hj).1.symm, Real.norm_of_nonneg (hW i j)]

/-- Admissible digraph weight matrix: nonnegative entries, zero diagonal (loopless), strict
sub-unit row sums `∑ j, W i j < 1`, weight balance, and strong connectivity. -/
structure IsAdmissibleWeightMatrix (W : Matrix V V ℝ) : Prop where
  /-- All link weights are nonnegative. -/
  nonneg : W.IsNonnegWeightMatrix
  /-- There are no self-loops. -/
  diag_zero : ∀ i, W i i = 0
  /-- Every node has total outgoing weight strictly less than `1`. -/
  outWeight_lt_one : ∀ i, W.outWeight i < 1
  /-- Total incoming weight equals total outgoing weight at every node. -/
  balanced : W.IsWeightBalanced
  /-- The underlying support digraph is strongly connected. -/
  stronglyConnected : W.IsStronglyConnected

theorem IsAdmissibleWeightMatrix.negOutLaplacian_diag_eq_neg_outWeight {W : Matrix V V ℝ}
    (hW : IsAdmissibleWeightMatrix W) (i : V) :
    negOutLaplacian W i i = -W.outWeight i := by
  rw [negOutLaplacian_apply, hW.diag_zero i]; simp

omit [DecidableEq V] in
theorem IsAdmissibleWeightMatrix.outWeight_pos {W : Matrix V V ℝ} [Nontrivial V]
    (hW : IsAdmissibleWeightMatrix W) (i : V) : 0 < W.outWeight i := by
  obtain ⟨j, hji⟩ := exists_ne i
  have hreach := (isStronglyConnected_iff_forall_ne_reflTransGen W).mp hW.stronglyConnected i j
  rcases Relation.ReflTransGen.cases_head hreach with rfl | ⟨k, ⟨hik, hpos⟩, _⟩
  · exact absurd rfl hji
  · rw [outWeight_def]
    exact lt_of_lt_of_le hpos (Finset.single_le_sum (fun m _ ↦ hW.nonneg i m) (Finset.mem_univ k))

theorem IsAdmissibleWeightMatrix.maxNegOutLaplacianDiag_pos {W : Matrix V V ℝ} [Nontrivial V]
    (hW : IsAdmissibleWeightMatrix W) : 0 < maxNegOutLaplacianDiag W := by
  obtain ⟨i⟩ := (inferInstance : Nonempty V)
  have hpos := hW.outWeight_pos i
  calc 0 < W.outWeight i := hpos
    _ = |negOutLaplacian W i i| := by
        rw [hW.negOutLaplacian_diag_eq_neg_outWeight i, abs_neg, abs_of_pos hpos]
    _ ≤ maxNegOutLaplacianDiag W := abs_negOutLaplacian_diag_le_max W i

theorem IsAdmissibleWeightMatrix.maxNegOutLaplacianDiag_lt_one {W : Matrix V V ℝ} [Nonempty V]
    (hW : IsAdmissibleWeightMatrix W) : maxNegOutLaplacianDiag W < 1 := by
  have hne : (Finset.univ : Finset V).Nonempty := Finset.univ_nonempty
  rw [maxNegOutLaplacianDiag_def]
  simp only [hne, ↓reduceDIte, Finset.sup'_lt_iff]
  intro i _
  rw [hW.negOutLaplacian_diag_eq_neg_outWeight i, abs_neg,
    abs_of_nonneg (outWeight_nonneg hW.nonneg i)]
  exact hW.outWeight_lt_one i

/-- The Euler-discretized consensus matrix `P_w = 1 + η • W̄`. -/
def eulerConsensusMatrix (W : Matrix V V ℝ) (η : ℝ) : Matrix V V ℝ :=
  1 + η • negOutLaplacian W

theorem eulerConsensusMatrix_def (W : Matrix V V ℝ) (η : ℝ) :
    eulerConsensusMatrix W η = 1 + η • negOutLaplacian W := rfl

@[simp, grind =]
theorem eulerConsensusMatrix_apply (W : Matrix V V ℝ) (η : ℝ) (i j : V) :
    eulerConsensusMatrix W η i j =
      (if i = j then 1 else 0) + η * negOutLaplacian W i j := by
  simp [eulerConsensusMatrix_def, Matrix.one_apply]

end DigraphDefs

/-! ### Distributed Optimization Objectives and Gradient-Tracking Dynamics -/

section DynamicsDefs

variable {V E : Type*} [Fintype V]

/-- Aggregate distributed cost `F(x) = ∑ i, f i (x i)` for local cost functions `f : V → E → ℝ`. -/
def aggregateObjective (f : V → E → ℝ) (x : V → E) : ℝ :=
  ∑ i, f i (x i)

theorem aggregateObjective_def (f : V → E → ℝ) (x : V → E) :
    aggregateObjective f x = ∑ i, f i (x i) := rfl

@[simp]
theorem aggregateObjective_const (f : V → E → ℝ) (c : E) :
    aggregateObjective f (fun _ ↦ c) = ∑ i, f i c := rfl

/-- Consensus state predicate `x i = x j` for all nodes `i, j : V`. -/
def IsConsensusState (x : V → E) : Prop :=
  ∀ i j : V, x i = x j

omit [Fintype V] in
theorem isConsensusState_def (x : V → E) :
    IsConsensusState x ↔ ∀ i j : V, x i = x j := Iff.rfl

omit [Fintype V] in
theorem isConsensusState_const (c : E) : IsConsensusState (fun _ : V ↦ c) :=
  fun _ _ ↦ rfl

/-- A solution `(x, y)` to the continuous-time gradient-tracking dynamics over a switching
digraph `(W, A)` with step-size `α` and local gradient maps `g i : E → E` (representing `∇ f_i`). -/
structure IsCTGradientTrackingSol [NormedAddCommGroup E] [NormedSpace ℝ E]
    (W A : ℝ → Matrix V V ℝ) (α : ℝ) (g : V → E → E) (x y : V → ℝ → E) : Prop where
  /-- State evolution `ẋ_i(t) = -∑_j W_{ij}(t) (x_i(t) - x_j(t)) - α y_i(t)`. -/
  hasDerivAt_x : ∀ (i : V) (t : ℝ),
    HasDerivAt (x i) (-∑ j, W t i j • (x i t - x j t) - α • y i t) t
  /-- Gradient-tracker evolution `ẏ_i(t) = -∑_j A_{ij}(t) (y_i(t) - y_j(t)) + d/dt g_i(x_i(t))`. -/
  hasDerivAt_grad : ∀ (i : V) (t : ℝ),
    ∃ dg : E, HasDerivAt (fun s ↦ g i (x i s)) dg t ∧
      HasDerivAt (y i) (-∑ j, A t i j • (y i t - y j t) + dg) t

/-- One step of the discrete-time gradient-tracking update:
`x_i(k+1) = x_i(k) - η ∑_j W_{ij} (x_i(k) - x_j(k)) - α y_i(k)`,
`y_i(k+1) = y_i(k) - η ∑_j A_{ij} (y_i(k) - y_j(k)) + g_i(x_i(k+1)) - g_i(x_i(k))`. -/
def dtGradientTrackingStep [AddCommGroup E] [Module ℝ E]
    (W A : Matrix V V ℝ) (η α : ℝ) (g : V → E → E)
    (state : (V → E) × (V → E)) : (V → E) × (V → E) :=
  let x := state.1
  let y := state.2
  let x' : V → E := fun i ↦ x i - η • (∑ j, W i j • (x i - x j)) - α • y i
  let y' : V → E := fun i ↦ y i - η • (∑ j, A i j • (y i - y j)) + (g i (x' i) - g i (x i))
  (x', y')

theorem dtGradientTrackingStep_def [AddCommGroup E] [Module ℝ E]
    (W A : Matrix V V ℝ) (η α : ℝ) (g : V → E → E) (x y : V → E) :
    dtGradientTrackingStep W A η α g (x, y) =
      (fun i ↦ x i - η • (∑ j, W i j • (x i - x j)) - α • y i,
       fun i ↦ y i - η • (∑ j, A i j • (y i - y j)) +
         (g i (x i - η • (∑ j, W i j • (x i - x j)) - α • y i) - g i (x i))) := rfl

/-- Iterated discrete-time trajectory under switching matrices `W, A : ℕ → Matrix V V ℝ`. -/
def dtGradientTrackingIter [AddCommGroup E] [Module ℝ E]
    (W A : ℕ → Matrix V V ℝ) (η α : ℝ) (g : V → E → E)
    (x₀ y₀ : V → E) : ℕ → (V → E) × (V → E)
  | 0 => (x₀, y₀)
  | k + 1 => dtGradientTrackingStep (W k) (A k) η α g (dtGradientTrackingIter W A η α g x₀ y₀ k)

@[simp, grind =]
theorem dtGradientTrackingIter_zero [AddCommGroup E] [Module ℝ E]
    (W A : ℕ → Matrix V V ℝ) (η α : ℝ) (g : V → E → E) (x₀ y₀ : V → E) :
    dtGradientTrackingIter W A η α g x₀ y₀ 0 = (x₀, y₀) := rfl

@[simp, grind =]
theorem dtGradientTrackingIter_succ [AddCommGroup E] [Module ℝ E]
    (W A : ℕ → Matrix V V ℝ) (η α : ℝ) (g : V → E → E) (x₀ y₀ : V → E) (k : ℕ) :
    dtGradientTrackingIter W A η α g x₀ y₀ (k + 1) =
      dtGradientTrackingStep (W k) (A k) η α g (dtGradientTrackingIter W A η α g x₀ y₀ k) := rfl

/-- Euler-scaled discrete-time gradient-tracking step where `-α y_i` is scaled by the sampling
step `η` (`- (η * α) • y i`), matching `M_d(η, α) = I + η M(α)`. -/
def dtGradientTrackingStepScaled [AddCommGroup E] [Module ℝ E]
    (W A : Matrix V V ℝ) (η α : ℝ) (g : V → E → E)
    (state : (V → E) × (V → E)) : (V → E) × (V → E) :=
  dtGradientTrackingStep W A η (η * α) g state

theorem dtGradientTrackingStepScaled_def [AddCommGroup E] [Module ℝ E]
    (W A : Matrix V V ℝ) (η α : ℝ) (g : V → E → E) (state : (V → E) × (V → E)) :
    dtGradientTrackingStepScaled W A η α g state =
      dtGradientTrackingStep W A η (η * α) g state := rfl

end DynamicsDefs

/-! ### Block System Matrices and Lyapunov Functionals -/

section SystemMatrixAndLyapunovDefs

variable {V M : Type*} [Fintype V] [DecidableEq V] [Fintype M] [DecidableEq M]

/-- Block-diagonal Hessian matrix `H = blockdiag[H_i]` on `V × M`. -/
def hessianBlockDiag (H : V → Matrix M M ℝ) : Matrix (V × M) (V × M) ℝ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then H p.1 p.2 q.2 else 0

omit [Fintype V] [Fintype M] [DecidableEq M] in
theorem hessianBlockDiag_def (H : V → Matrix M M ℝ) :
    hessianBlockDiag H = Matrix.of fun p q ↦ if p.1 = q.1 then H p.1 p.2 q.2 else 0 := rfl

omit [Fintype V] [Fintype M] [DecidableEq M] in
@[simp, grind =]
theorem hessianBlockDiag_apply (H : V → Matrix M M ℝ) (p q : V × M) :
    hessianBlockDiag H p q = if p.1 = q.1 then H p.1 p.2 q.2 else 0 := rfl

/-- Unperturbed block-triangular system matrix `M₀` of size `(V × M) ⊕ (V × M)`:
`[[W̄ ⊗ I_m, 0], [H (W̄ ⊗ I_m), Ā ⊗ I_m]]`. -/
def systemMatrix₀ (W A : Matrix V V ℝ) (H : V → Matrix M M ℝ) :
    Matrix ((V × M) ⊕ (V × M)) ((V × M) ⊕ (V × M)) ℝ :=
  Matrix.fromBlocks
    (negOutLaplacian W ⊗ₖ (1 : Matrix M M ℝ))
    0
    (hessianBlockDiag H * (negOutLaplacian W ⊗ₖ (1 : Matrix M M ℝ)))
    (negOutLaplacian A ⊗ₖ (1 : Matrix M M ℝ))

theorem systemMatrix₀_def (W A : Matrix V V ℝ) (H : V → Matrix M M ℝ) :
    systemMatrix₀ W A H =
      Matrix.fromBlocks
        (negOutLaplacian W ⊗ₖ (1 : Matrix M M ℝ))
        0
        (hessianBlockDiag H * (negOutLaplacian W ⊗ₖ (1 : Matrix M M ℝ)))
        (negOutLaplacian A ⊗ₖ (1 : Matrix M M ℝ)) := rfl

/-- Perturbation matrix `M₁ = [[0, -I_{mn}], [0, -H]]`. -/
def systemMatrix₁ (H : V → Matrix M M ℝ) :
    Matrix ((V × M) ⊕ (V × M)) ((V × M) ⊕ (V × M)) ℝ :=
  Matrix.fromBlocks 0 (-(1 : Matrix (V × M) (V × M) ℝ)) 0 (-hessianBlockDiag H)

omit [Fintype V] [Fintype M] in
theorem systemMatrix₁_def (H : V → Matrix M M ℝ) :
    systemMatrix₁ H =
      Matrix.fromBlocks 0 (-(1 : Matrix (V × M) (V × M) ℝ)) 0 (-hessianBlockDiag H) := rfl

/-- Full continuous-time system matrix `M(α) = M₀ + α • M₁`. -/
def systemMatrix (W A : Matrix V V ℝ) (H : V → Matrix M M ℝ) (α : ℝ) :
    Matrix ((V × M) ⊕ (V × M)) ((V × M) ⊕ (V × M)) ℝ :=
  Matrix.fromBlocks
    (negOutLaplacian W ⊗ₖ (1 : Matrix M M ℝ))
    (-(α • (1 : Matrix (V × M) (V × M) ℝ)))
    (hessianBlockDiag H * (negOutLaplacian W ⊗ₖ (1 : Matrix M M ℝ)))
    (negOutLaplacian A ⊗ₖ (1 : Matrix M M ℝ) - α • hessianBlockDiag H)

theorem systemMatrix_def (W A : Matrix V V ℝ) (H : V → Matrix M M ℝ) (α : ℝ) :
    systemMatrix W A H α =
      Matrix.fromBlocks
        (negOutLaplacian W ⊗ₖ (1 : Matrix M M ℝ))
        (-(α • (1 : Matrix (V × M) (V × M) ℝ)))
        (hessianBlockDiag H * (negOutLaplacian W ⊗ₖ (1 : Matrix M M ℝ)))
        (negOutLaplacian A ⊗ₖ (1 : Matrix M M ℝ) - α • hessianBlockDiag H) := rfl

theorem systemMatrix_eq_add_smul (W A : Matrix V V ℝ) (H : V → Matrix M M ℝ) (α : ℝ) :
    systemMatrix W A H α = systemMatrix₀ W A H + α • systemMatrix₁ H := by
  ext (i | i) (j | j) <;>
    simp [systemMatrix_def, systemMatrix₀_def, systemMatrix₁_def, sub_eq_add_neg]

theorem systemMatrix_zero_eq (W A : Matrix V V ℝ) (H : V → Matrix M M ℝ) :
    systemMatrix W A H 0 = systemMatrix₀ W A H := by
  rw [systemMatrix_eq_add_smul, zero_smul, add_zero]

/-- Euler Forward Method discrete-time system matrix `M_d(η, α) = 1 + η • M(α)`. -/
def eulerSystemMatrix (W A : Matrix V V ℝ) (H : V → Matrix M M ℝ) (η α : ℝ) :
    Matrix ((V × M) ⊕ (V × M)) ((V × M) ⊕ (V × M)) ℝ :=
  1 + η • systemMatrix W A H α

theorem eulerSystemMatrix_def (W A : Matrix V V ℝ) (H : V → Matrix M M ℝ) (η α : ℝ) :
    eulerSystemMatrix W A H η α = 1 + η • systemMatrix W A H α := rfl

end SystemMatrixAndLyapunovDefs

section LyapunovAndDsvmDefs

variable {V E : Type*} [Fintype V]

/-- Network average `x̄ = (card V)⁻¹ • ∑ i, x i`. -/
noncomputable def nodeAvg [AddCommMonoid E] [Module ℝ E] (x : V → E) : E :=
  (Fintype.card V : ℝ)⁻¹ • ∑ i, x i

theorem nodeAvg_def [AddCommMonoid E] [Module ℝ E] (x : V → E) :
    nodeAvg x = (Fintype.card V : ℝ)⁻¹ • ∑ i, x i := rfl

/-- Disagreement residual `x_⊥ i = x i - nodeAvg x`. -/
noncomputable def nodeDisagreement [AddCommGroup E] [Module ℝ E] (x : V → E) (i : V) : E :=
  x i - nodeAvg x

theorem nodeDisagreement_def [AddCommGroup E] [Module ℝ E] (x : V → E) (i : V) :
    nodeDisagreement x i = x i - nodeAvg x := rfl

/-- Squared disagreement norm `∑ i, ‖x i - nodeAvg x‖²`. -/
noncomputable def disagreementNormSq [NormedAddCommGroup E] [NormedSpace ℝ E] (x : V → E) : ℝ :=
  ∑ i, ‖nodeDisagreement x i‖ ^ 2

theorem disagreementNormSq_def [NormedAddCommGroup E] [NormedSpace ℝ E] (x : V → E) :
    disagreementNormSq x = ∑ i, ‖nodeDisagreement x i‖ ^ 2 := rfl

theorem disagreementNormSq_nonneg [NormedAddCommGroup E] [NormedSpace ℝ E] (x : V → E) :
    0 ≤ disagreementNormSq x :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Common Lyapunov functional `V(x, y) = (∑ i, f_i(x̄) - ∑ i, f_i(x*)) + ½ ‖x_⊥‖² + ½ c₂ ‖y_⊥‖²`
for switching weight-balanced gradient-tracking dynamics. -/
noncomputable def ctLyapunovEnergy [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : V → E → ℝ) (xstar : E) (c₂ : ℝ) (x y : V → E) : ℝ :=
  ((∑ i, f i (nodeAvg x)) - ∑ i, f i xstar) +
    (1 / 2 : ℝ) * disagreementNormSq x +
    (c₂ / 2 : ℝ) * disagreementNormSq y

theorem ctLyapunovEnergy_def [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : V → E → ℝ) (xstar : E) (c₂ : ℝ) (x y : V → E) :
    ctLyapunovEnergy f xstar c₂ x y =
      ((∑ i, f i (nodeAvg x)) - ∑ i, f i xstar) +
        (1 / 2 : ℝ) * disagreementNormSq x +
        (c₂ / 2 : ℝ) * disagreementNormSq y := rfl

/-- Scalar mirror-Laplacian spectral gap predicate for a weight-balanced matrix `W`:
`μ * ∑ i, (x i)² ≤ x ⬝ᵥ W.outLaplacian *ᵥ x` for every zero-sum vector `x : V → ℝ`. -/
def HasSpectralGap [DecidableEq V] (W : Matrix V V ℝ) (μ : ℝ) : Prop :=
  ∀ x : V → ℝ, ∑ i, x i = 0 → μ * (∑ i, (x i) ^ 2) ≤ x ⬝ᵥ W.outLaplacian *ᵥ x

theorem hasSpectralGap_def [DecidableEq V] (W : Matrix V V ℝ) (μ : ℝ) :
    HasSpectralGap W μ ↔
      ∀ x : V → ℝ, ∑ i, x i = 0 → μ * (∑ i, (x i) ^ 2) ≤ x ⬝ᵥ W.outLaplacian *ᵥ x :=
  Iff.rfl

/-- Local smooth logarithmic hinge loss for distributed support vector machines on
`(ω, ν) ∈ (Fin d → ℝ) × ℝ`, given local sample features `φ : Fin N → Fin d → ℝ`, binary labels
`l : Fin N → ℝ`, regularization constant `C`, and smoothing parameter `μ`:
`f_i(ω, ν) = ∑ k, (ω k)^2 + C * ∑ j, (1 / μ) * log (1 + exp (μ * (1 - l j * (ω ⬝ᵥ φ j - ν))))`.
-/
noncomputable def dsvmLocalLoss {d N : ℕ} (C μ : ℝ) (φ : Fin N → Fin d → ℝ) (l : Fin N → ℝ)
    (x : (Fin d → ℝ) × ℝ) : ℝ :=
  (∑ k : Fin d, (x.1 k) ^ 2) +
    C * ∑ j : Fin N, μ⁻¹ * Real.log (1 + Real.exp (μ * (1 - l j * (x.1 ⬝ᵥ φ j - x.2))))

theorem dsvmLocalLoss_def {d N : ℕ} (C μ : ℝ) (φ : Fin N → Fin d → ℝ) (l : Fin N → ℝ)
    (x : (Fin d → ℝ) × ℝ) :
    dsvmLocalLoss C μ φ l x =
      (∑ k : Fin d, (x.1 k) ^ 2) +
        C * ∑ j : Fin N, μ⁻¹ * Real.log (1 + Real.exp (μ * (1 - l j * (x.1 ⬝ᵥ φ j - x.2)))) :=
  rfl

end LyapunovAndDsvmDefs

end Papers.arxiv_2311_07939
