module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitrios S. Karachalios, Maryam Nezami,
   Georg Schildbach, Hossameldin S. Abbas, "Error Bounds in Nonlinear Model Predictive Control
   with Linear Differential Inclusions of Parametric-Varying Embeddings", arXiv:2310.01049,
   https://arxiv.org/abs/2310.01049. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Topology.ContinuousOn
public import Papers.arxiv_2310_01049.LpvMpc
public import Papers.arxiv_2310_01049.PolytopicLdi

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Error Dynamics and Polytopic LDI Error Tubes for LPVMPC

This module formalizes Section 3 (Analysis of the Error Dynamics and Bounds) of Karachalios,
Nezami, Schildbach, and Abbas, *"Error Bounds in Nonlinear Model Predictive Control with Linear
Differential Inclusions of Parametric-Varying Embeddings"* (`arXiv:2310.01049v1`) in Lean with
standard axioms.

## Main declarations

- `error_step_eq`, `sigmaMat`, `stateSigma`, `nonlinearOp`, `error_dynamics_eq`,
  `error_decomposition_eq`: exact one-step error dynamics separating the closed-loop nominal
  matrix `A_{c0}`, the scheduling-mismatch term, and the nonlinear operator increment
  `g(x) - g(x_prev)`.
- `rowwiseJacobian`, `error_propagation_rowwise_mvt`, `error_propagation_single_xi_of_row`,
  `exists_not_single_xi_error_propagation`: rowwise mean value theorem propagation of the
  nonlinear operator increment, sufficiency of a single intermediate point when only one
  output coordinate of `g` is nonzero, and a 2D LPV counterexample showing a single intermediate
  point fails in general.
- `mismatchPolytope`, `convex_mismatchPolytope`, `sigmaMat_mulVec_mem_mismatchPolytope`:
  polytopic enclosure of the scheduling-mismatch term with at most `2^{n_x}` vertices.
- `jacobianPolytope`, `convex_jacobianPolytope`, `rowwiseJacobian_mulVec_mem_jacobianPolytope`,
  `card_jacobianPolytope_vertices_le`: polytopic enclosure of the Jacobian-increment product
  with at most `2^{n_x (n_x + 1)}` vertices.
- `errorTube`, `convex_errorTube`, `errorTubeVertices`,
  `errorTube_eq_convexHull_errorTubeVertices`, `error_mem_errorTube`,
  `state_mem_predicted_add_errorTube_iff`, `lpvmpc_state_mem_error_tube`,
  `lpvmpc_state_mem_box_error_tube`: recursive Minkowski-sum error tubes, finite vertex
  representations, and receding-horizon state inclusion guarantees.

## Source correspondence

- One-step error dynamics:
  `error_step_eq`.
- Scheduling-weighted matrix, nonlinear operator `g(x) = \sigma(x) x`, and affine error
  dynamics: `sigmaMat`, `stateSigma`,
  `nonlinearOp`, `error_dynamics_eq`.
- Prior-trajectory scheduling initialization and MVT error propagation:
  `error_decomposition_eq`, `rowwiseJacobian`,
  `error_propagation_rowwise_mvt`, `error_propagation_single_xi_of_row`,
  `exists_not_single_xi_error_propagation`.
- Polytopic LDI enclosures `\mathbb{V}_{i|k}` and `\mathbb{W}_{i|k}`, recursive Minkowski-sum
  error tubes `\mathbb{E}_{i|k}`, and state tube inclusions:
  `mismatchPolytope`, `jacobianPolytope`, `errorTube`, `errorTubeVertices`,
  `errorTube_eq_convexHull_errorTubeVertices`, `error_mem_errorTube`,
  `state_mem_predicted_add_errorTube_iff`, `lpvmpc_state_mem_error_tube`,
  `lpvmpc_state_mem_box_error_tube`.
-/

@[expose] public section

namespace Papers.arxiv_2310_01049

open scoped Matrix Pointwise

/-! ### Error Dynamics and Nonlinear Operator Decomposition -/

/-- One-step error state transition when the true and predicted dynamics share the same control
input `uStar` and input matrix `B`. -/
theorem error_step_eq {nx nu np : ℕ}
    (Ac : (Fin np → ℝ) → Matrix (Fin nx) (Fin nx) ℝ)
    (B : Matrix (Fin nx) (Fin nu) ℝ)
    (pTrue pHat : Fin np → ℝ) (x xHat : Fin nx → ℝ) (uStar : Fin nu → ℝ) :
    errorState (Ac pTrue *ᵥ x + B *ᵥ uStar) (Ac pHat *ᵥ xHat + B *ᵥ uStar) =
      Ac pTrue *ᵥ x - Ac pHat *ᵥ xHat := by
  rw [errorState_def, add_sub_add_right_eq_sub]

/-- Parameter-dependent scheduling matrix `∑ l, p l • Acl l`. -/
def sigmaMat {nx np : ℕ} (Acl : Fin np → Matrix (Fin nx) (Fin nx) ℝ)
    (p : Fin np → ℝ) : Matrix (Fin nx) (Fin nx) ℝ :=
  ∑ l : Fin np, p l • Acl l

/-- Unfolding lemma for `sigmaMat`. -/
theorem sigmaMat_def {nx np : ℕ} (Acl : Fin np → Matrix (Fin nx) (Fin nx) ℝ)
    (p : Fin np → ℝ) :
    sigmaMat Acl p = ∑ l : Fin np, p l • Acl l :=
  rfl

/-- Evaluating `sigmaMat Acl` at the zero scheduling vector yields the zero matrix. -/
@[simp]
theorem sigmaMat_zero {nx np : ℕ} (Acl : Fin np → Matrix (Fin nx) (Fin nx) ℝ) :
    sigmaMat Acl 0 = 0 := by
  simp [sigmaMat_def]

/-- Additivity of `sigmaMat Acl` in the scheduling vector. -/
theorem sigmaMat_add {nx np : ℕ} (Acl : Fin np → Matrix (Fin nx) (Fin nx) ℝ)
    (p₁ p₂ : Fin np → ℝ) :
    sigmaMat Acl (p₁ + p₂) = sigmaMat Acl p₁ + sigmaMat Acl p₂ := by
  simp only [sigmaMat_def, Pi.add_apply, add_smul, Finset.sum_add_distrib]

/-- State-dependent scheduling matrix `σ(x) := ∑ l, ρ(x)_l A_{cl}`. -/
def stateSigma {nx np : ℕ} (Acl : Fin np → Matrix (Fin nx) (Fin nx) ℝ)
    (rho : (Fin nx → ℝ) → (Fin np → ℝ)) (x : Fin nx → ℝ) :
    Matrix (Fin nx) (Fin nx) ℝ :=
  sigmaMat Acl (rho x)

/-- Unfolding lemma for `stateSigma`. -/
theorem stateSigma_def {nx np : ℕ} (Acl : Fin np → Matrix (Fin nx) (Fin nx) ℝ)
    (rho : (Fin nx → ℝ) → (Fin np → ℝ)) (x : Fin nx → ℝ) :
    stateSigma Acl rho x = sigmaMat Acl (rho x) :=
  rfl

/-- Nonlinear state operator `g(x) := σ(x) x` absorbing the scheduling dependence. -/
def nonlinearOp {nx np : ℕ} (Acl : Fin np → Matrix (Fin nx) (Fin nx) ℝ)
    (rho : (Fin nx → ℝ) → (Fin np → ℝ)) (x : Fin nx → ℝ) : Fin nx → ℝ :=
  stateSigma Acl rho x *ᵥ x

/-- Unfolding lemma for `nonlinearOp`. -/
theorem nonlinearOp_def {nx np : ℕ} (Acl : Fin np → Matrix (Fin nx) (Fin nx) ℝ)
    (rho : (Fin nx → ℝ) → (Fin np → ℝ)) (x : Fin nx → ℝ) :
    nonlinearOp Acl rho x = stateSigma Acl rho x *ᵥ x :=
  rfl

/-- Exact affine error dynamics `e^+ = A_{c0} e + g(x) - σ̂ x̂` for a predicted scheduling
parameter `pHat`. -/
theorem error_dynamics_eq {nx nu np : ℕ}
    (Ac0 : Matrix (Fin nx) (Fin nx) ℝ)
    (Acl : Fin np → Matrix (Fin nx) (Fin nx) ℝ)
    (B : Matrix (Fin nx) (Fin nu) ℝ)
    (rho : (Fin nx → ℝ) → (Fin np → ℝ))
    (pHat : Fin np → ℝ) (x xHat : Fin nx → ℝ) (uStar : Fin nu → ℝ) :
    errorState ((Ac0 + sigmaMat Acl (rho x)) *ᵥ x + B *ᵥ uStar)
        ((Ac0 + sigmaMat Acl pHat) *ᵥ xHat + B *ᵥ uStar) =
      Ac0 *ᵥ errorState x xHat + nonlinearOp Acl rho x - sigmaMat Acl pHat *ᵥ xHat := by
  rw [error_step_eq (fun p ↦ Ac0 + sigmaMat Acl p) B (rho x) pHat x xHat uStar]
  rw [errorState_def, nonlinearOp_def, stateSigma_def]
  simp only [Matrix.add_mulVec, Matrix.mulVec_sub]
  abel

/-- Exact error decomposition when the predicted scheduling vector equals `ρ(xPrev)` from a
reference state `xPrev`. -/
theorem error_decomposition_eq {nx nu np : ℕ}
    (Ac0 : Matrix (Fin nx) (Fin nx) ℝ)
    (Acl : Fin np → Matrix (Fin nx) (Fin nx) ℝ)
    (B : Matrix (Fin nx) (Fin nu) ℝ)
    (rho : (Fin nx → ℝ) → (Fin np → ℝ))
    (pHat : Fin np → ℝ) (x xHat xPrev : Fin nx → ℝ) (uStar : Fin nu → ℝ)
    (hp : pHat = rho xPrev) :
    errorState ((Ac0 + sigmaMat Acl (rho x)) *ᵥ x + B *ᵥ uStar)
        ((Ac0 + sigmaMat Acl pHat) *ᵥ xHat + B *ᵥ uStar) =
      Ac0 *ᵥ errorState x xHat + sigmaMat Acl pHat *ᵥ (xPrev - xHat) +
        (nonlinearOp Acl rho x - nonlinearOp Acl rho xPrev) := by
  rw [error_dynamics_eq]
  have hprev : nonlinearOp Acl rho xPrev = sigmaMat Acl pHat *ᵥ xPrev := by
    rw [nonlinearOp_def, stateSigma_def, hp]
  rw [hprev, Matrix.mulVec_sub]
  abel

/-! ### Mean Value Theorem Error Propagation and Single-Point Counterexample -/

/-- Rowwise Jacobian matrix whose `r`-th row is row `r` of `jacobianMatrix g (ξ r)`. -/
noncomputable def rowwiseJacobian {n m : ℕ}
    (g : (Fin n → ℝ) → (Fin m → ℝ)) (ξ : Fin m → (Fin n → ℝ)) :
    Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun r s ↦ jacobianMatrix g (ξ r) r s

/-- Unfolding lemma for `rowwiseJacobian`. -/
theorem rowwiseJacobian_def {n m : ℕ}
    (g : (Fin n → ℝ) → (Fin m → ℝ)) (ξ : Fin m → (Fin n → ℝ)) :
    rowwiseJacobian g ξ = Matrix.of fun r s ↦ jacobianMatrix g (ξ r) r s :=
  rfl

/-- Entrywise evaluation of `rowwiseJacobian`. -/
@[simp, grind =]
theorem rowwiseJacobian_apply {n m : ℕ}
    (g : (Fin n → ℝ) → (Fin m → ℝ)) (ξ : Fin m → (Fin n → ℝ))
    (r : Fin m) (s : Fin n) :
    rowwiseJacobian g ξ r s = jacobianMatrix g (ξ r) r s :=
  rfl

/-- Continuity of `nonlinearOp Acl rho` on a set `s` whenever `rho` is continuous on `s`. -/
theorem continuousOn_nonlinearOp {nx np : ℕ}
    (Acl : Fin np → Matrix (Fin nx) (Fin nx) ℝ)
    {rho : (Fin nx → ℝ) → (Fin np → ℝ)} {s : Set (Fin nx → ℝ)}
    (hrho : ContinuousOn rho s) :
    ContinuousOn (nonlinearOp Acl rho) s := by
  refine continuousOn_pi.mpr fun r ↦ ?_
  have hrow : ∀ x, nonlinearOp Acl rho x r =
      ∑ l : Fin np, rho x l * (Acl l *ᵥ x) r := by
    intro x
    rw [nonlinearOp_def, stateSigma_def, sigmaMat_def]
    simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
  simp_rw [hrow]
  have hsum : ∀ t : Finset (Fin np),
      ContinuousOn (fun x ↦ ∑ l ∈ t, rho x l * (Acl l *ᵥ x) r) s := by
    intro t
    induction t using Finset.induction with
    | empty =>
      simpa using continuousOn_const
    | insert a t ha ih =>
      simp_rw [Finset.sum_insert ha]
      refine ContinuousOn.add ?_ ih
      refine ((continuous_apply a).continuousOn.comp hrho (Set.mapsTo_image _ _)).mul ?_
      have hlin : Continuous (fun x : Fin nx → ℝ ↦ (Acl a *ᵥ x) r) := by
        simp only [Matrix.mulVec, dotProduct]
        fun_prop
      exact hlin.continuousOn
  exact hsum Finset.univ

/-- Differentiability of `nonlinearOp Acl rho` at `x` whenever `rho` is differentiable at `x`. -/
theorem differentiableAt_nonlinearOp {nx np : ℕ}
    (Acl : Fin np → Matrix (Fin nx) (Fin nx) ℝ)
    {rho : (Fin nx → ℝ) → (Fin np → ℝ)} {x : Fin nx → ℝ}
    (hrho : DifferentiableAt ℝ rho x) :
    DifferentiableAt ℝ (nonlinearOp Acl rho) x := by
  refine differentiableAt_pi.mpr fun r ↦ ?_
  have hrow : (fun z ↦ nonlinearOp Acl rho z r) =
      fun z ↦ ∑ l : Fin np, rho z l * ∑ j : Fin nx, Acl l r j * z j := by
    ext z
    rw [nonlinearOp_def, stateSigma_def, sigmaMat_def]
    simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    simp_rw [Finset.mul_sum, mul_assoc]
  rw [hrow]
  refine DifferentiableAt.fun_sum fun l _ ↦ ?_
  refine (differentiableAt_pi.mp hrho l).mul ?_
  exact DifferentiableAt.fun_sum fun j _ ↦
    (differentiableAt_const _).mul (differentiableAt_pi.mp differentiableAt_id j)

/-- Rowwise mean value theorem expansion of the nonlinear operator increment
`nonlinearOp Acl rho x - nonlinearOp Acl rho xPrev`. -/
theorem nonlinearOp_sub_eq_rowwise_mvt {nx np : ℕ}
    (Acl : Fin np → Matrix (Fin nx) (Fin nx) ℝ)
    (rho : (Fin nx → ℝ) → (Fin np → ℝ))
    {x xPrev : Fin nx → ℝ}
    (hg_cont : ContinuousOn (nonlinearOp Acl rho) (segment ℝ xPrev x))
    (hg_diff : ∀ z ∈ openSegment ℝ xPrev x, DifferentiableAt ℝ (nonlinearOp Acl rho) z) :
    ∃ ξ : Fin nx → (Fin nx → ℝ), (∀ r, ξ r ∈ openSegment ℝ xPrev x) ∧
      nonlinearOp Acl rho x - nonlinearOp Acl rho xPrev =
        rowwiseJacobian (nonlinearOp Acl rho) ξ *ᵥ (x - xPrev) := by
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := rowwise_mean_value_theorem hg_cont hg_diff
  refine ⟨ξ, hξ_mem, ?_⟩
  rw [hξ_eq, rowwiseJacobian_def, add_sub_cancel_left]

/-- Exact error propagation equation using row-dependent intermediate points
`ξ : Fin nx → (Fin nx → ℝ)` in `openSegment ℝ xPrev x`. -/
theorem error_propagation_rowwise_mvt {nx nu np : ℕ}
    (Ac0 : Matrix (Fin nx) (Fin nx) ℝ)
    (Acl : Fin np → Matrix (Fin nx) (Fin nx) ℝ)
    (B : Matrix (Fin nx) (Fin nu) ℝ)
    (rho : (Fin nx → ℝ) → (Fin np → ℝ))
    (pHat : Fin np → ℝ) (x xHat xPrev : Fin nx → ℝ) (uStar : Fin nu → ℝ)
    (hp : pHat = rho xPrev)
    (hg_cont : ContinuousOn (nonlinearOp Acl rho) (segment ℝ xPrev x))
    (hg_diff : ∀ z ∈ openSegment ℝ xPrev x, DifferentiableAt ℝ (nonlinearOp Acl rho) z) :
    ∃ ξ : Fin nx → (Fin nx → ℝ), (∀ r, ξ r ∈ openSegment ℝ xPrev x) ∧
      errorState ((Ac0 + sigmaMat Acl (rho x)) *ᵥ x + B *ᵥ uStar)
          ((Ac0 + sigmaMat Acl pHat) *ᵥ xHat + B *ᵥ uStar) =
        Ac0 *ᵥ errorState x xHat + sigmaMat Acl pHat *ᵥ (xPrev - xHat) +
          rowwiseJacobian (nonlinearOp Acl rho) ξ *ᵥ (x - xPrev) := by
  obtain ⟨ξ, hξ_mem, hξ_sub⟩ := nonlinearOp_sub_eq_rowwise_mvt Acl rho hg_cont hg_diff
  refine ⟨ξ, hξ_mem, ?_⟩
  rw [error_decomposition_eq Ac0 Acl B rho pHat x xHat xPrev uStar hp, hξ_sub]

/-- When all coordinates of `nonlinearOp Acl rho` except `r0` vanish identically, a single
intermediate point `ξ ∈ openSegment ℝ xPrev x` suffices in the error propagation equation. -/
theorem error_propagation_single_xi_of_row {nx nu np : ℕ}
    (Ac0 : Matrix (Fin nx) (Fin nx) ℝ)
    (Acl : Fin np → Matrix (Fin nx) (Fin nx) ℝ)
    (B : Matrix (Fin nx) (Fin nu) ℝ)
    (rho : (Fin nx → ℝ) → (Fin np → ℝ))
    (pHat : Fin np → ℝ) (x xHat xPrev : Fin nx → ℝ) (uStar : Fin nu → ℝ)
    (hp : pHat = rho xPrev)
    (hg_cont : ContinuousOn (nonlinearOp Acl rho) (segment ℝ xPrev x))
    (hg_diff : ∀ z ∈ openSegment ℝ xPrev x, DifferentiableAt ℝ (nonlinearOp Acl rho) z)
    (r0 : Fin nx) (hrow : ∀ z r, r ≠ r0 → nonlinearOp Acl rho z r = 0) :
    ∃ ξ ∈ openSegment ℝ xPrev x,
      errorState ((Ac0 + sigmaMat Acl (rho x)) *ᵥ x + B *ᵥ uStar)
          ((Ac0 + sigmaMat Acl pHat) *ᵥ xHat + B *ᵥ uStar) =
        Ac0 *ᵥ errorState x xHat + sigmaMat Acl pHat *ᵥ (xPrev - xHat) +
          jacobianMatrix (nonlinearOp Acl rho) ξ *ᵥ (x - xPrev) := by
  obtain ⟨ξRow, hξRow_mem, hξRow_eq⟩ :=
    error_propagation_rowwise_mvt Ac0 Acl B rho pHat x xHat xPrev uStar hp hg_cont hg_diff
  refine ⟨ξRow r0, hξRow_mem r0, ?_⟩
  have hmat : rowwiseJacobian (nonlinearOp Acl rho) ξRow =
      jacobianMatrix (nonlinearOp Acl rho) (ξRow r0) := by
    ext r s
    rw [rowwiseJacobian_apply]
    by_cases hr : r = r0
    · subst hr
      rfl
    · have hzero : (fun z ↦ nonlinearOp Acl rho z r) = fun _ ↦ (0 : ℝ) :=
        funext fun z ↦ hrow z r hr
      have hfd : ∀ z, fderiv ℝ (fun _ : Fin nx → ℝ ↦ (0 : ℝ)) z = 0 :=
        fun z ↦ (hasFDerivAt_const (0 : ℝ) z).fderiv
      rw [jacobianMatrix_apply, jacobianMatrix_apply, hzero, hfd, hfd]
  rwa [hmat] at hξRow_eq

private def coordProj2 (i : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i

/-- Concrete 2D LPV counterexample demonstrating that a single intermediate point
`ξ ∈ openSegment ℝ xPrev x` fails in general in the error propagation equation even for
smooth scheduling maps and distinct states `xPrev ≠ x`. -/
theorem exists_not_single_xi_error_propagation :
    ∃ (Ac0 : Matrix (Fin 2) (Fin 2) ℝ)
      (Acl : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ)
      (B : Matrix (Fin 2) (Fin 1) ℝ)
      (rho : (Fin 2 → ℝ) → (Fin 1 → ℝ))
      (pHat : Fin 1 → ℝ) (x xHat xPrev : Fin 2 → ℝ) (uStar : Fin 1 → ℝ),
      xPrev ≠ x ∧
      pHat = rho xPrev ∧
      ContinuousOn (nonlinearOp Acl rho) (segment ℝ xPrev x) ∧
      (∀ z ∈ openSegment ℝ xPrev x, DifferentiableAt ℝ (nonlinearOp Acl rho) z) ∧
      ¬ ∃ ξ ∈ openSegment ℝ xPrev x,
        errorState ((Ac0 + sigmaMat Acl (rho x)) *ᵥ x + B *ᵥ uStar)
            ((Ac0 + sigmaMat Acl pHat) *ᵥ xHat + B *ᵥ uStar) =
          Ac0 *ᵥ errorState x xHat + sigmaMat Acl pHat *ᵥ (xPrev - xHat) +
            jacobianMatrix (nonlinearOp Acl rho) ξ *ᵥ (x - xPrev) := by
  let Ac0 : Matrix (Fin 2) (Fin 2) ℝ := 0
  let Acl : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  let B : Matrix (Fin 2) (Fin 1) ℝ := 0
  let rho : (Fin 2 → ℝ) → (Fin 1 → ℝ) := fun z ↦ ![z 0 ^ 2]
  let xPrev : Fin 2 → ℝ := ![0, 1]
  let x : Fin 2 → ℝ := ![1, 2]
  let xHat : Fin 2 → ℝ := ![0, 0]
  let pHat : Fin 1 → ℝ := rho xPrev
  let uStar : Fin 1 → ℝ := ![0]
  have hg_eq : nonlinearOp Acl rho = fun z : Fin 2 → ℝ ↦ ![z 0 ^ 3, z 0 ^ 2 * z 1] := by
    ext z r
    rw [nonlinearOp_def, stateSigma_def, sigmaMat_def, Fin.sum_univ_one]
    simp only [rho, Acl, Matrix.cons_val_zero, Matrix.smul_mulVec, Matrix.one_mulVec,
      Pi.smul_apply, smul_eq_mul]
    fin_cases r <;> simp
    ring
  refine ⟨Ac0, Acl, B, rho, pHat, x, xHat, xPrev, uStar, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h0 := congr_fun h 0
    simp [xPrev, x] at h0
  · rfl
  · rw [hg_eq]
    refine Continuous.continuousOn ?_
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · exact (continuous_apply 0).pow 3
    · exact ((continuous_apply 0).pow 2).mul (continuous_apply 1)
  · intro z _
    rw [hg_eq]
    refine differentiableAt_pi.mpr fun i ↦ ?_
    fin_cases i
    · exact (coordProj2 0).differentiableAt.pow 3
    · exact ((coordProj2 0).differentiableAt.pow 2).mul (coordProj2 1).differentiableAt
  · rintro ⟨ξ, hξ_mem, hξ_eq⟩
    rw [error_decomposition_eq Ac0 Acl B rho pHat x xHat xPrev uStar rfl] at hξ_eq
    have hsub : nonlinearOp Acl rho x - nonlinearOp Acl rho xPrev =
        jacobianMatrix (nonlinearOp Acl rho) ξ *ᵥ (x - xPrev) := by
      have h0 : Ac0 *ᵥ errorState x xHat + sigmaMat Acl pHat *ᵥ (xPrev - xHat) = 0 := by
        have hp0 : pHat = 0 := by
          ext i
          fin_cases i
          simp [pHat, rho, xPrev]
        simp [Ac0, hp0]
      rw [h0] at hξ_eq
      simpa using hξ_eq
    have hmvt : nonlinearOp Acl rho x =
        nonlinearOp Acl rho xPrev + jacobianMatrix (nonlinearOp Acl rho) ξ *ᵥ (x - xPrev) :=
      eq_add_of_sub_eq' hsub
    rw [hg_eq] at hmvt
    exact exists_not_single_xi_mvt_fin_two ⟨ξ, hξ_mem, hmvt⟩

/-! ### Polytopic LDI Enclosures and Recursive Error Tubes -/

/-- Polytopic convex-hull enclosure `V` of the scheduling-mismatch product `σ̂ (x_prev - x̂)` over
the coordinate box `[vlo, vhi]`. -/
noncomputable def mismatchPolytope {nx np : ℕ}
    (Acl : Fin np → Matrix (Fin nx) (Fin nx) ℝ)
    (pHat : Fin np → ℝ) (vlo vhi : Fin nx → ℝ) : Set (Fin nx → ℝ) :=
  convexHull ℝ (linearBoxVertices (sigmaMat Acl pHat) vlo vhi : Set (Fin nx → ℝ))

/-- Unfolding lemma for `mismatchPolytope`. -/
theorem mismatchPolytope_def {nx np : ℕ}
    (Acl : Fin np → Matrix (Fin nx) (Fin nx) ℝ)
    (pHat : Fin np → ℝ) (vlo vhi : Fin nx → ℝ) :
    mismatchPolytope Acl pHat vlo vhi =
      convexHull ℝ (linearBoxVertices (sigmaMat Acl pHat) vlo vhi : Set (Fin nx → ℝ)) :=
  rfl

/-- Every `mismatchPolytope` is convex over `ℝ`. -/
theorem convex_mismatchPolytope {nx np : ℕ}
    (Acl : Fin np → Matrix (Fin nx) (Fin nx) ℝ)
    (pHat : Fin np → ℝ) (vlo vhi : Fin nx → ℝ) :
    Convex ℝ (mismatchPolytope Acl pHat vlo vhi) :=
  convex_convexHull ℝ _

/-- The vertex set generating `mismatchPolytope Acl pHat vlo vhi` has cardinality at most
`2^{n_x}`. -/
theorem card_mismatchPolytope_vertices_le {nx np : ℕ}
    (Acl : Fin np → Matrix (Fin nx) (Fin nx) ℝ)
    (pHat : Fin np → ℝ) (vlo vhi : Fin nx → ℝ) :
    (linearBoxVertices (sigmaMat Acl pHat) vlo vhi).card ≤ 2 ^ nx :=
  card_linearBoxVertices_le (sigmaMat Acl pHat) vlo vhi

/-- Whenever `v` lies in the coordinate box `[vlo, vhi]`, `sigmaMat Acl pHat *ᵥ v` belongs to
`mismatchPolytope Acl pHat vlo vhi`. -/
theorem sigmaMat_mulVec_mem_mismatchPolytope {nx np : ℕ}
    (Acl : Fin np → Matrix (Fin nx) (Fin nx) ℝ)
    (pHat : Fin np → ℝ) {vlo vhi v : Fin nx → ℝ}
    (hv : ∀ s, vlo s ≤ v s ∧ v s ≤ vhi s) :
    sigmaMat Acl pHat *ᵥ v ∈ mismatchPolytope Acl pHat vlo vhi :=
  mulVec_mem_linearBoxVertices_hull (sigmaMat Acl pHat) hv

/-- Polytopic convex-hull enclosure `W` of the bilinear Jacobian-increment product `J v` over the
entrywise Jacobian box `[Jlo, Jhi]` and increment box `[vlo, vhi]`. -/
noncomputable def jacobianPolytope {nx : ℕ}
    (Jlo Jhi : Matrix (Fin nx) (Fin nx) ℝ) (vlo vhi : Fin nx → ℝ) :
    Set (Fin nx → ℝ) :=
  convexHull ℝ (bilinearBoxVertices Jlo Jhi vlo vhi : Set (Fin nx → ℝ))

/-- Unfolding lemma for `jacobianPolytope`. -/
theorem jacobianPolytope_def {nx : ℕ}
    (Jlo Jhi : Matrix (Fin nx) (Fin nx) ℝ) (vlo vhi : Fin nx → ℝ) :
    jacobianPolytope Jlo Jhi vlo vhi =
      convexHull ℝ (bilinearBoxVertices Jlo Jhi vlo vhi : Set (Fin nx → ℝ)) :=
  rfl

/-- Every `jacobianPolytope` is convex over `ℝ`. -/
theorem convex_jacobianPolytope {nx : ℕ}
    (Jlo Jhi : Matrix (Fin nx) (Fin nx) ℝ) (vlo vhi : Fin nx → ℝ) :
    Convex ℝ (jacobianPolytope Jlo Jhi vlo vhi) :=
  convex_convexHull ℝ _

/-- Whenever every row-evaluated Jacobian entry `jacobianMatrix g (ξ r) r s` lies in
`[Jlo r s, Jhi r s]` and `v` lies in `[vlo, vhi]`, `rowwiseJacobian g ξ *ᵥ v` belongs to
`jacobianPolytope Jlo Jhi vlo vhi`. -/
theorem rowwiseJacobian_mulVec_mem_jacobianPolytope {nx : ℕ}
    (g : (Fin nx → ℝ) → (Fin nx → ℝ)) (ξ : Fin nx → (Fin nx → ℝ))
    {Jlo Jhi : Matrix (Fin nx) (Fin nx) ℝ} {vlo vhi v : Fin nx → ℝ}
    (hJ : ∀ r s, Jlo r s ≤ jacobianMatrix g (ξ r) r s ∧
      jacobianMatrix g (ξ r) r s ≤ Jhi r s)
    (hv : ∀ s, vlo s ≤ v s ∧ v s ≤ vhi s) :
    rowwiseJacobian g ξ *ᵥ v ∈ jacobianPolytope Jlo Jhi vlo vhi := by
  rw [jacobianPolytope_def]
  refine mulVec_mem_bilinearBoxVertices_hull (M := rowwiseJacobian g ξ) ?_ hv
  intro r s
  rw [rowwiseJacobian_apply]
  exact hJ r s

/-- The vertex set `bilinearBoxVertices Jlo Jhi vlo vhi` generating `jacobianPolytope` has
cardinality at most `2^{n_x (n_x + 1)}`. -/
theorem card_jacobianPolytope_vertices_le {nx : ℕ}
    (Jlo Jhi : Matrix (Fin nx) (Fin nx) ℝ) (vlo vhi : Fin nx → ℝ) :
    (bilinearBoxVertices Jlo Jhi vlo vhi).card ≤ 2 ^ (nx * (nx + 1)) := by
  have h := card_bilinearBoxVertices_le Jlo Jhi vlo vhi
  rwa [show nx * nx + nx = nx * (nx + 1) by ring] at h

/-- Recursive Minkowski-sum error tube `E_0 = {0}`, `E_{i+1} = (A_{c0} E_i) + V_i + W_i`. -/
def errorTube {nx : ℕ} (Ac0 : Matrix (Fin nx) (Fin nx) ℝ)
    (V W : ℕ → Set (Fin nx → ℝ)) : ℕ → Set (Fin nx → ℝ)
  | 0 => {0}
  | i + 1 => ((Ac0.mulVecLin) '' errorTube Ac0 V W i) + V i + W i

/-- Unfolding lemma for `errorTube` in terms of `Nat.rec`. -/
theorem errorTube_def {nx : ℕ} (Ac0 : Matrix (Fin nx) (Fin nx) ℝ)
    (V W : ℕ → Set (Fin nx → ℝ)) :
    errorTube Ac0 V W =
      Nat.rec {0} (fun i E ↦ ((Ac0.mulVecLin) '' E) + V i + W i) := by
  funext i
  induction i with
  | zero => rfl
  | succ i ih => simp [errorTube, ih]

/-- Initial error tube at horizon step `0`. -/
@[simp]
theorem errorTube_zero {nx : ℕ} (Ac0 : Matrix (Fin nx) (Fin nx) ℝ)
    (V W : ℕ → Set (Fin nx → ℝ)) :
    errorTube Ac0 V W 0 = {0} :=
  rfl

/-- One-step Minkowski-sum recursion for `errorTube` at step `i + 1`. -/
@[simp]
theorem errorTube_succ {nx : ℕ} (Ac0 : Matrix (Fin nx) (Fin nx) ℝ)
    (V W : ℕ → Set (Fin nx → ℝ)) (i : ℕ) :
    errorTube Ac0 V W (i + 1) =
      ((Ac0.mulVecLin) '' errorTube Ac0 V W i) + V i + W i :=
  rfl

/-- Every stage `errorTube Ac0 V W i` is convex whenever all stage sets `V j` and `W j`
are convex. -/
theorem convex_errorTube {nx : ℕ} (Ac0 : Matrix (Fin nx) (Fin nx) ℝ)
    {V W : ℕ → Set (Fin nx → ℝ)}
    (hV : ∀ i, Convex ℝ (V i)) (hW : ∀ i, Convex ℝ (W i)) (i : ℕ) :
    Convex ℝ (errorTube Ac0 V W i) := by
  induction i with
  | zero =>
    rw [errorTube_zero]
    exact convex_singleton 0
  | succ i ih =>
    rw [errorTube_succ]
    exact ((ih.linear_image Ac0.mulVecLin).add (hV i)).add (hW i)

/-- Recursive finite vertex representation of `errorTube` generated from vertex sequences
`Vvert` and `Wvert`. -/
noncomputable def errorTubeVertices {nx : ℕ} (Ac0 : Matrix (Fin nx) (Fin nx) ℝ)
    (Vvert Wvert : ℕ → Finset (Fin nx → ℝ)) : ℕ → Finset (Fin nx → ℝ)
  | 0 => {0}
  | i + 1 =>
    (errorTubeVertices Ac0 Vvert Wvert i).image Ac0.mulVecLin + Vvert i + Wvert i

/-- Unfolding lemma for `errorTubeVertices` in terms of `Nat.rec`. -/
theorem errorTubeVertices_def {nx : ℕ} (Ac0 : Matrix (Fin nx) (Fin nx) ℝ)
    (Vvert Wvert : ℕ → Finset (Fin nx → ℝ)) :
    errorTubeVertices Ac0 Vvert Wvert =
      Nat.rec {0} (fun i E ↦ E.image Ac0.mulVecLin + Vvert i + Wvert i) := by
  funext i
  induction i with
  | zero => rfl
  | succ i ih => simp [errorTubeVertices, ih]

/-- Initial error-tube vertex set `{0}` at step `0`. -/
@[simp]
theorem errorTubeVertices_zero {nx : ℕ} (Ac0 : Matrix (Fin nx) (Fin nx) ℝ)
    (Vvert Wvert : ℕ → Finset (Fin nx → ℝ)) :
    errorTubeVertices Ac0 Vvert Wvert 0 = {0} :=
  rfl

/-- One-step recursion for `errorTubeVertices` at step `i + 1`. -/
@[simp]
theorem errorTubeVertices_succ {nx : ℕ} (Ac0 : Matrix (Fin nx) (Fin nx) ℝ)
    (Vvert Wvert : ℕ → Finset (Fin nx → ℝ)) (i : ℕ) :
    errorTubeVertices Ac0 Vvert Wvert (i + 1) =
      (errorTubeVertices Ac0 Vvert Wvert i).image Ac0.mulVecLin + Vvert i + Wvert i :=
  rfl

private lemma convexHull_add {E : Type*} [AddCommGroup E] [Module ℝ E] (s t : Set E) :
    convexHull ℝ s + convexHull ℝ t = convexHull ℝ (s + t) := by
  refine Set.Subset.antisymm ?_ convexHull_add_subset
  rintro z ⟨x, hx, y, hy, rfl⟩
  have h1 : ∀ a ∈ s, a +ᵥ convexHull ℝ t ⊆ convexHull ℝ (s + t) := by
    intro a ha
    rw [← convexHull_vadd]
    refine convexHull_mono ?_
    rintro w ⟨b, hb, rfl⟩
    exact Set.add_mem_add ha hb
  have h2 : s ⊆ {a : E | a + y ∈ convexHull ℝ (s + t)} :=
    fun a ha ↦ h1 a ha ⟨y, hy, rfl⟩
  have hconv : Convex ℝ {a : E | a + y ∈ convexHull ℝ (s + t)} := by
    intro a₁ ha₁ a₂ ha₂ c₁ c₂ hc₁ hc₂ hsum
    change (c₁ • a₁ + c₂ • a₂) + y ∈ convexHull ℝ (s + t)
    have heq : (c₁ • a₁ + c₂ • a₂) + y = c₁ • (a₁ + y) + c₂ • (a₂ + y) := by
      have hy1 : y = (c₁ + c₂) • y := by rw [hsum, one_smul]
      nth_rw 1 [hy1]
      module
    rw [heq]
    exact (convex_convexHull ℝ (s + t)) ha₁ ha₂ hc₁ hc₂ hsum
  exact convexHull_min h2 hconv hx

/-- Every `errorTube Ac0 V W i` equals the convex hull of `errorTubeVertices Ac0 Vvert Wvert i`
whenever each `V j` and `W j` is the convex hull of `Vvert j` and `Wvert j`. -/
theorem errorTube_eq_convexHull_errorTubeVertices {nx : ℕ}
    (Ac0 : Matrix (Fin nx) (Fin nx) ℝ)
    (V W : ℕ → Set (Fin nx → ℝ))
    (Vvert Wvert : ℕ → Finset (Fin nx → ℝ))
    (hV : ∀ i, V i = convexHull ℝ (Vvert i : Set (Fin nx → ℝ)))
    (hW : ∀ i, W i = convexHull ℝ (Wvert i : Set (Fin nx → ℝ)))
    (i : ℕ) :
    errorTube Ac0 V W i =
      convexHull ℝ (errorTubeVertices Ac0 Vvert Wvert i : Set (Fin nx → ℝ)) := by
  induction i with
  | zero =>
    rw [errorTube_zero, errorTubeVertices_zero, Finset.coe_singleton, convexHull_singleton]
  | succ i ih =>
    rw [errorTube_succ, errorTubeVertices_succ, ih, hV i, hW i]
    rw [LinearMap.image_convexHull, ← Finset.coe_image]
    rw [convexHull_add, convexHull_add, Finset.coe_add, Finset.coe_add]

/-- Inductive error-tube inclusion: any error sequence `e` starting at `0` and satisfying
`e (i + 1) = Ac0 *ᵥ e i + v + w` with `v ∈ V i` and `w ∈ W i` remains inside
`errorTube Ac0 V W i` for all `i`. -/
theorem error_mem_errorTube {nx : ℕ}
    (Ac0 : Matrix (Fin nx) (Fin nx) ℝ)
    (V W : ℕ → Set (Fin nx → ℝ))
    (e : ℕ → Fin nx → ℝ)
    (he0 : e 0 = 0)
    (hstep : ∀ i, ∃ v ∈ V i, ∃ w ∈ W i, e (i + 1) = Ac0 *ᵥ e i + v + w)
    (i : ℕ) :
    e i ∈ errorTube Ac0 V W i := by
  induction i with
  | zero =>
    rw [errorTube_zero, he0]
    exact Set.mem_singleton 0
  | succ i ih =>
    obtain ⟨v, hv, w, hw, hsucc⟩ := hstep i
    rw [errorTube_succ, hsucc]
    refine Set.add_mem_add (Set.add_mem_add ?_ hv) hw
    exact ⟨e i, ih, rfl⟩

/-- Finite-horizon version of `error_mem_errorTube` for sequences indexed by `Fin (N + 1)`. -/
theorem error_mem_errorTube_fin {nx N : ℕ}
    (Ac0 : Matrix (Fin nx) (Fin nx) ℝ)
    (V W : ℕ → Set (Fin nx → ℝ))
    (e : Fin (N + 1) → Fin nx → ℝ)
    (he0 : e 0 = 0)
    (hstep : ∀ i : Fin N,
      ∃ v ∈ V i.val, ∃ w ∈ W i.val, e i.succ = Ac0 *ᵥ e (Fin.castSucc i) + v + w)
    (i : Fin (N + 1)) :
    e i ∈ errorTube Ac0 V W i.val := by
  induction i using Fin.induction with
  | zero =>
    simp only [Fin.val_zero, errorTube_zero, he0, Set.mem_singleton_iff]
  | succ j ih =>
    obtain ⟨v, hv, w, hw, hsucc⟩ := hstep j
    simp only [Fin.val_succ, errorTube_succ, hsucc]
    refine Set.add_mem_add (Set.add_mem_add ?_ hv) hw
    exact ⟨e (Fin.castSucc j), ih, rfl⟩

/-- Equivalence between error-tube membership `e ∈ E` and translated state inclusion
`xTrue ∈ {xHat} + E`. -/
theorem state_mem_predicted_add_errorTube_iff {nx : ℕ}
    (xTrue xHat : Fin nx → ℝ) (E : Set (Fin nx → ℝ)) :
    errorState xTrue xHat ∈ E ↔ xTrue ∈ ({xHat} : Set (Fin nx → ℝ)) + E := by
  rw [errorState_def, Set.mem_add]
  constructor
  · intro h
    refine ⟨xHat, Set.mem_singleton xHat, xTrue - xHat, h, ?_⟩
    abel
  · rintro ⟨y, hy, e, he, rfl⟩
    rw [Set.mem_singleton_iff.mp hy, add_sub_cancel_left]
    exact he

/-- Full receding-horizon polytopic error-tube inclusion for general convex or nonconvex stage
enclosures `V` and `W`: if `V i` and `W i` enclose the scheduling mismatch and rowwise Jacobian
increment at each horizon step `i`, then `trueTrajectory S.toLpvEmbedding K x0 u i` lies in
`{predictedTrajectory ... i} + errorTube Ac0 V W i`. -/
theorem lpvmpc_state_mem_error_tube {nx nu np N : ℕ}
    (S : StateLpvEmbedding nx nu np)
    (K : Matrix (Fin nu) (Fin nx) ℝ)
    (x0 : Fin nx → ℝ)
    (u : Fin N → Fin nu → ℝ)
    (xPrev : Fin N → Fin nx → ℝ)
    (pHat : Fin N → Fin np → ℝ)
    (V W : ℕ → Set (Fin nx → ℝ))
    (hp : ∀ i : Fin N, pHat i = S.rho (xPrev i))
    (hg_cont : ∀ i : Fin N,
      ContinuousOn (nonlinearOp S.A S.rho)
        (segment ℝ (xPrev i) (trueTrajectory S.toLpvEmbedding K x0 u (Fin.castSucc i))))
    (hg_diff : ∀ i : Fin N,
      ∀ z ∈ openSegment ℝ (xPrev i) (trueTrajectory S.toLpvEmbedding K x0 u (Fin.castSucc i)),
        DifferentiableAt ℝ (nonlinearOp S.A S.rho) z)
    (hV : ∀ i : Fin N,
      sigmaMat S.A (pHat i) *ᵥ
        (xPrev i -
          predictedTrajectory (S.toLpvEmbedding.closedLoopA0 K) S.A S.B pHat x0 u
            (Fin.castSucc i)) ∈ V i.val)
    (hW : ∀ i : Fin N,
      ∀ ξ : Fin nx → (Fin nx → ℝ),
        (∀ r, ξ r ∈ openSegment ℝ (xPrev i)
          (trueTrajectory S.toLpvEmbedding K x0 u (Fin.castSucc i))) →
        rowwiseJacobian (nonlinearOp S.A S.rho) ξ *ᵥ
          (trueTrajectory S.toLpvEmbedding K x0 u (Fin.castSucc i) - xPrev i) ∈ W i.val)
    (i : Fin (N + 1)) :
    trueTrajectory S.toLpvEmbedding K x0 u i ∈
      ({predictedTrajectory (S.toLpvEmbedding.closedLoopA0 K) S.A S.B pHat x0 u i} :
        Set (Fin nx → ℝ)) +
        errorTube (S.toLpvEmbedding.closedLoopA0 K) V W i.val := by
  let Ac0 := S.toLpvEmbedding.closedLoopA0 K
  let xTrue := trueTrajectory S.toLpvEmbedding K x0 u
  let xHat := predictedTrajectory Ac0 S.A S.B pHat x0 u
  let e : Fin (N + 1) → Fin nx → ℝ := fun j ↦ errorState (xTrue j) (xHat j)
  rw [← state_mem_predicted_add_errorTube_iff]
  refine error_mem_errorTube_fin Ac0 V W e ?_ ?_ i
  · simp [e, xTrue, xHat]
  · intro j
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ :=
      error_propagation_rowwise_mvt Ac0 S.A S.B S.rho (pHat j)
        (xTrue (Fin.castSucc j)) (xHat (Fin.castSucc j)) (xPrev j) (u j)
        (hp j) (hg_cont j) (hg_diff j)
    refine ⟨_, hV j, _, hW j ξ hξ_mem, ?_⟩
    have hxTrue_succ : xTrue j.succ =
        (Ac0 + sigmaMat S.A (S.rho (xTrue (Fin.castSucc j)))) *ᵥ xTrue (Fin.castSucc j) +
          S.B *ᵥ u j := by
      simp only [xTrue, trueTrajectory_succ, closedLoopMat_eq_affine,
        StateLpvEmbedding.toLpvEmbedding_A, StateLpvEmbedding.toLpvEmbedding_B,
        StateLpvEmbedding.toLpvEmbedding_rho, sigmaMat_def, Ac0]
    have hxHat_succ : xHat j.succ =
        (Ac0 + sigmaMat S.A (pHat j)) *ᵥ xHat (Fin.castSucc j) + S.B *ᵥ u j := by
      simp only [xHat, predictedTrajectory_succ, sigmaMat_def]
    change errorState (xTrue j.succ) (xHat j.succ) =
      Ac0 *ᵥ errorState (xTrue (Fin.castSucc j)) (xHat (Fin.castSucc j)) +
        sigmaMat S.A (pHat j) *ᵥ (xPrev j - xHat (Fin.castSucc j)) +
        rowwiseJacobian (nonlinearOp S.A S.rho) ξ *ᵥ
          (xTrue (Fin.castSucc j) - xPrev j)
    rw [hxTrue_succ, hxHat_succ]
    exact hξ_eq

/-- Horizon-indexed sequence of scheduling-mismatch polytopes extended by `{0}` past `N`. -/
noncomputable def stageMismatchPolytope {nx np N : ℕ}
    (Acl : Fin np → Matrix (Fin nx) (Fin nx) ℝ)
    (pHat : Fin N → Fin np → ℝ)
    (vlo vhi : Fin N → Fin nx → ℝ) : ℕ → Set (Fin nx → ℝ) :=
  fun k ↦ if hk : k < N then
    mismatchPolytope Acl (pHat ⟨k, hk⟩) (vlo ⟨k, hk⟩) (vhi ⟨k, hk⟩)
  else {0}

/-- Evaluation of `stageMismatchPolytope` at horizon index `i : Fin N`. -/
@[simp]
theorem stageMismatchPolytope_fin {nx np N : ℕ}
    (Acl : Fin np → Matrix (Fin nx) (Fin nx) ℝ)
    (pHat : Fin N → Fin np → ℝ)
    (vlo vhi : Fin N → Fin nx → ℝ) (i : Fin N) :
    stageMismatchPolytope Acl pHat vlo vhi i.val =
      mismatchPolytope Acl (pHat i) (vlo i) (vhi i) := by
  simp [stageMismatchPolytope, i.isLt]

/-- Horizon-indexed sequence of Jacobian-increment polytopes extended by `{0}` past `N`. -/
noncomputable def stageJacobianPolytope {nx N : ℕ}
    (Jlo Jhi : Fin N → Matrix (Fin nx) (Fin nx) ℝ)
    (wlo whi : Fin N → Fin nx → ℝ) : ℕ → Set (Fin nx → ℝ) :=
  fun k ↦ if hk : k < N then
    jacobianPolytope (Jlo ⟨k, hk⟩) (Jhi ⟨k, hk⟩) (wlo ⟨k, hk⟩) (whi ⟨k, hk⟩)
  else {0}

/-- Evaluation of `stageJacobianPolytope` at horizon index `i : Fin N`. -/
@[simp]
theorem stageJacobianPolytope_fin {nx N : ℕ}
    (Jlo Jhi : Fin N → Matrix (Fin nx) (Fin nx) ℝ)
    (wlo whi : Fin N → Fin nx → ℝ) (i : Fin N) :
    stageJacobianPolytope Jlo Jhi wlo whi i.val =
      jacobianPolytope (Jlo i) (Jhi i) (wlo i) (whi i) := by
  simp [stageJacobianPolytope, i.isLt]

/-- Full receding-horizon box-polytopic error-tube inclusion theorem: under coordinate-box bounds
on `xPrev i - xHat i`, `xTrue i - xPrev i`, and the Jacobian of `nonlinearOp S.A S.rho` on
`openSegment ℝ (xPrev i) (xTrue i)`, the true closed-loop state lies inside the translated
polytopic error tube around the predicted state at every horizon step `i`. -/
theorem lpvmpc_state_mem_box_error_tube {nx nu np N : ℕ}
    (S : StateLpvEmbedding nx nu np)
    (K : Matrix (Fin nu) (Fin nx) ℝ)
    (x0 : Fin nx → ℝ)
    (u : Fin N → Fin nu → ℝ)
    (xPrev : Fin N → Fin nx → ℝ)
    (pHat : Fin N → Fin np → ℝ)
    (Jlo Jhi : Fin N → Matrix (Fin nx) (Fin nx) ℝ)
    (vlo vhi wlo whi : Fin N → Fin nx → ℝ)
    (hp : ∀ i : Fin N, pHat i = S.rho (xPrev i))
    (hg_cont : ∀ i : Fin N,
      ContinuousOn (nonlinearOp S.A S.rho)
        (segment ℝ (xPrev i) (trueTrajectory S.toLpvEmbedding K x0 u (Fin.castSucc i))))
    (hg_diff : ∀ i : Fin N,
      ∀ z ∈ openSegment ℝ (xPrev i) (trueTrajectory S.toLpvEmbedding K x0 u (Fin.castSucc i)),
        DifferentiableAt ℝ (nonlinearOp S.A S.rho) z)
    (hv : ∀ i : Fin N, ∀ s,
      vlo i s ≤
        (xPrev i -
          predictedTrajectory (S.toLpvEmbedding.closedLoopA0 K) S.A S.B pHat x0 u
            (Fin.castSucc i)) s ∧
      (xPrev i -
          predictedTrajectory (S.toLpvEmbedding.closedLoopA0 K) S.A S.B pHat x0 u
            (Fin.castSucc i)) s ≤ vhi i s)
    (hw : ∀ i : Fin N, ∀ s,
      wlo i s ≤ (trueTrajectory S.toLpvEmbedding K x0 u (Fin.castSucc i) - xPrev i) s ∧
      (trueTrajectory S.toLpvEmbedding K x0 u (Fin.castSucc i) - xPrev i) s ≤ whi i s)
    (hJ : ∀ i : Fin N,
      ∀ z ∈ openSegment ℝ (xPrev i) (trueTrajectory S.toLpvEmbedding K x0 u (Fin.castSucc i)),
        ∀ r s, Jlo i r s ≤ jacobianMatrix (nonlinearOp S.A S.rho) z r s ∧
          jacobianMatrix (nonlinearOp S.A S.rho) z r s ≤ Jhi i r s)
    (i : Fin (N + 1)) :
    trueTrajectory S.toLpvEmbedding K x0 u i ∈
      ({predictedTrajectory (S.toLpvEmbedding.closedLoopA0 K) S.A S.B pHat x0 u i} :
        Set (Fin nx → ℝ)) +
        errorTube (S.toLpvEmbedding.closedLoopA0 K)
          (stageMismatchPolytope S.A pHat vlo vhi)
          (stageJacobianPolytope Jlo Jhi wlo whi) i.val := by
  refine lpvmpc_state_mem_error_tube S K x0 u xPrev pHat
    (stageMismatchPolytope S.A pHat vlo vhi)
    (stageJacobianPolytope Jlo Jhi wlo whi)
    hp hg_cont hg_diff ?_ ?_ i
  · intro j
    rw [stageMismatchPolytope_fin]
    exact sigmaMat_mulVec_mem_mismatchPolytope S.A (pHat j) (hv j)
  · intro j ξ hξ
    rw [stageJacobianPolytope_fin]
    exact rowwiseJacobian_mulVec_mem_jacobianPolytope (nonlinearOp S.A S.rho) ξ
      (fun r s ↦ hJ j (ξ r) (hξ r) r s) (hw j)

/-- Horizon-indexed sequence of finite vertex sets for `stageMismatchPolytope`. -/
noncomputable def stageMismatchVertices {nx np N : ℕ}
    (Acl : Fin np → Matrix (Fin nx) (Fin nx) ℝ)
    (pHat : Fin N → Fin np → ℝ)
    (vlo vhi : Fin N → Fin nx → ℝ) : ℕ → Finset (Fin nx → ℝ) :=
  fun k ↦ if hk : k < N then
    linearBoxVertices (sigmaMat Acl (pHat ⟨k, hk⟩)) (vlo ⟨k, hk⟩) (vhi ⟨k, hk⟩)
  else {0}

/-- Horizon-indexed sequence of finite vertex sets for `stageJacobianPolytope`. -/
noncomputable def stageJacobianVertices {nx N : ℕ}
    (Jlo Jhi : Fin N → Matrix (Fin nx) (Fin nx) ℝ)
    (wlo whi : Fin N → Fin nx → ℝ) : ℕ → Finset (Fin nx → ℝ) :=
  fun k ↦ if hk : k < N then
    bilinearBoxVertices (Jlo ⟨k, hk⟩) (Jhi ⟨k, hk⟩) (wlo ⟨k, hk⟩) (whi ⟨k, hk⟩)
  else {0}

/-- Every stage of `stageMismatchPolytope` equals the convex hull of `stageMismatchVertices`. -/
theorem stageMismatchPolytope_eq_convexHull {nx np N : ℕ}
    (Acl : Fin np → Matrix (Fin nx) (Fin nx) ℝ)
    (pHat : Fin N → Fin np → ℝ)
    (vlo vhi : Fin N → Fin nx → ℝ) (k : ℕ) :
    stageMismatchPolytope Acl pHat vlo vhi k =
      convexHull ℝ (stageMismatchVertices Acl pHat vlo vhi k : Set (Fin nx → ℝ)) := by
  by_cases hk : k < N
  · simp [stageMismatchPolytope, stageMismatchVertices, hk, mismatchPolytope_def]
  · simp [stageMismatchPolytope, stageMismatchVertices, hk]

/-- Every stage of `stageJacobianPolytope` equals the convex hull of `stageJacobianVertices`. -/
theorem stageJacobianPolytope_eq_convexHull {nx N : ℕ}
    (Jlo Jhi : Fin N → Matrix (Fin nx) (Fin nx) ℝ)
    (wlo whi : Fin N → Fin nx → ℝ) (k : ℕ) :
    stageJacobianPolytope Jlo Jhi wlo whi k =
      convexHull ℝ (stageJacobianVertices Jlo Jhi wlo whi k : Set (Fin nx → ℝ)) := by
  by_cases hk : k < N
  · simp [stageJacobianPolytope, stageJacobianVertices, hk, jacobianPolytope_def]
  · simp [stageJacobianPolytope, stageJacobianVertices, hk]

/-- Every stage of the box-polytopic error tube equals the convex hull of its recursively
generated finite vertex set `errorTubeVertices`. -/
theorem lpvmpc_box_error_tube_eq_convexHull {nx np N : ℕ}
    (Ac0 : Matrix (Fin nx) (Fin nx) ℝ)
    (Acl : Fin np → Matrix (Fin nx) (Fin nx) ℝ)
    (pHat : Fin N → Fin np → ℝ)
    (Jlo Jhi : Fin N → Matrix (Fin nx) (Fin nx) ℝ)
    (vlo vhi wlo whi : Fin N → Fin nx → ℝ) (k : ℕ) :
    errorTube Ac0
        (stageMismatchPolytope Acl pHat vlo vhi)
        (stageJacobianPolytope Jlo Jhi wlo whi) k =
      convexHull ℝ
        (errorTubeVertices Ac0
          (stageMismatchVertices Acl pHat vlo vhi)
          (stageJacobianVertices Jlo Jhi wlo whi) k : Set (Fin nx → ℝ)) :=
  errorTube_eq_convexHull_errorTubeVertices Ac0 _ _ _ _
    (stageMismatchPolytope_eq_convexHull Acl pHat vlo vhi)
    (stageJacobianPolytope_eq_convexHull Jlo Jhi wlo whi) k

/-- Intended-domain non-vacuity check: for a nontrivial 2D state-dependent LPV system modeled
on the unbalanced disk structure (`nx = 2, nu = 1, np = 1, N = 2`) with `x0 ≠ 0`, `u ≠ 0`,
and `S.A 0 ≠ 0`, all hypotheses of `lpvmpc_state_mem_box_error_tube` and
`error_propagation_single_xi_of_row` are jointly satisfied and yield explicit convex-hull
error-tube inclusions. -/
theorem exists_nonempty_box_error_tube :
    ∃ (S : StateLpvEmbedding 2 1 1)
      (K : Matrix (Fin 1) (Fin 2) ℝ)
      (x0 : Fin 2 → ℝ)
      (u : Fin 2 → Fin 1 → ℝ)
      (xPrev : Fin 2 → Fin 2 → ℝ)
      (pHat : Fin 2 → Fin 1 → ℝ)
      (Jlo Jhi : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (vlo vhi wlo whi : Fin 2 → Fin 2 → ℝ),
      x0 ≠ 0 ∧ u ≠ 0 ∧ S.A 0 ≠ 0 ∧
      (∀ i, pHat i = S.rho (xPrev i)) ∧
      (∀ z r, r ≠ 1 → nonlinearOp S.A S.rho z r = 0) ∧
      (∀ i : Fin 2,
        trueTrajectory S.toLpvEmbedding K x0 u (Fin.castSucc i) ∈
          ({predictedTrajectory (S.toLpvEmbedding.closedLoopA0 K) S.A S.B pHat x0 u
              (Fin.castSucc i)} : Set (Fin 2 → ℝ)) +
            convexHull ℝ
              (errorTubeVertices (S.toLpvEmbedding.closedLoopA0 K)
                (stageMismatchVertices S.A pHat vlo vhi)
                (stageJacobianVertices Jlo Jhi wlo whi) i.val : Set (Fin 2 → ℝ))) := by
  let S : StateLpvEmbedding 2 1 1 :=
    { A0 := Matrix.of ![![1, 1], ![0, 1 / 2]]
      A := fun _ ↦ Matrix.of ![![0, 0], ![1, 0]]
      B := Matrix.of ![![0], ![1]]
      rho := fun z ↦ ![z 0] }
  let K : Matrix (Fin 1) (Fin 2) ℝ := 0
  let x0 : Fin 2 → ℝ := ![-6, 0]
  let u : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 1
  let xPrev : Fin 2 → Fin 2 → ℝ := fun _ ↦ ![0, 0]
  let pHat : Fin 2 → Fin 1 → ℝ := fun i ↦ S.rho (xPrev i)
  let Jlo : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.of ![![0, 0], ![-12, 0]]
  let Jhi : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.of ![![0, 0], ![0, 0]]
  let vlo : Fin 2 → Fin 2 → ℝ := fun _ ↦ ![-10, -100]
  let vhi : Fin 2 → Fin 2 → ℝ := fun _ ↦ ![10, 100]
  let wlo : Fin 2 → Fin 2 → ℝ := fun _ ↦ ![-10, -100]
  let whi : Fin 2 → Fin 2 → ℝ := fun _ ↦ ![10, 100]
  have hg_eq : nonlinearOp S.A S.rho = fun z : Fin 2 → ℝ ↦ ![0, z 0 ^ 2] := by
    ext z r
    rw [nonlinearOp_def, stateSigma_def, sigmaMat_def, Fin.sum_univ_one]
    fin_cases r <;> simp [S, Matrix.mulVec, dotProduct]
    ring
  have hAc0 : S.toLpvEmbedding.closedLoopA0 K = Matrix.of ![![1, 1], ![0, 1 / 2]] := by
    change S.A0 + S.B * 0 = Matrix.of ![![1, 1], ![0, 1 / 2]]
    rw [Matrix.mul_zero, add_zero]
  have hx0_eq : trueTrajectory S.toLpvEmbedding K x0 u 0 = ![-6, 0] := rfl
  have hx1_eq : trueTrajectory S.toLpvEmbedding K x0 u 1 = ![-6, 37] := by
    change trueTrajectory S.toLpvEmbedding K x0 u (0 : Fin 2).succ = ![-6, 37]
    rw [trueTrajectory_succ, closedLoopMat_eq_affine, hAc0, Fin.castSucc_zero, hx0_eq]
    ext r
    fin_cases r <;> simp [S, u, dotProduct]
    norm_num
  have hxhat0_eq :
      predictedTrajectory (S.toLpvEmbedding.closedLoopA0 K) S.A S.B pHat x0 u 0 = ![-6, 0] :=
    rfl
  have hxhat1_eq :
      predictedTrajectory (S.toLpvEmbedding.closedLoopA0 K) S.A S.B pHat x0 u 1 = ![-6, 1] := by
    change predictedTrajectory (S.toLpvEmbedding.closedLoopA0 K) S.A S.B pHat x0 u
      (0 : Fin 2).succ = ![-6, 1]
    rw [predictedTrajectory_succ, Fin.castSucc_zero, hxhat0_eq, hAc0]
    ext r
    fin_cases r <;> simp [S, pHat, xPrev, u, dotProduct]
  refine ⟨S, K, x0, u, xPrev, pHat, Jlo, Jhi, vlo, vhi, wlo, whi, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h0 := congr_fun h 0
    simp [x0] at h0
  · intro h
    have h0 := congr_fun (congr_fun h 0) 0
    simp [u] at h0
  · intro h
    have h10 := congr_fun (congr_fun h 1) 0
    simp [S] at h10
  · exact fun _ ↦ rfl
  · intro z r hr
    rw [hg_eq]
    fin_cases r
    · simp
    · exact False.elim (hr rfl)
  · intro i
    rw [← lpvmpc_box_error_tube_eq_convexHull]
    refine lpvmpc_state_mem_box_error_tube S K x0 u xPrev pHat Jlo Jhi vlo vhi wlo whi
      (fun _ ↦ rfl) ?_ ?_ ?_ ?_ ?_ (Fin.castSucc i)
    · intro j
      rw [hg_eq]
      refine Continuous.continuousOn ?_
      refine continuous_pi fun r ↦ ?_
      fin_cases r
      · exact continuous_const
      · exact (continuous_apply 0).pow 2
    · intro j z _
      rw [hg_eq]
      refine differentiableAt_pi.mpr fun r ↦ ?_
      fin_cases r
      · exact differentiableAt_const 0
      · exact (coordProj2 0).differentiableAt.pow 2
    · intro j s
      fin_cases j
      · have h0 : predictedTrajectory (S.toLpvEmbedding.closedLoopA0 K) S.A S.B pHat x0 u
            (⟨0, by omega⟩ : Fin 2).castSucc = ![-6, 0] := hxhat0_eq
        rw [h0]
        fin_cases s
        · simp [vlo, vhi, xPrev]; norm_num
        · simp [vlo, vhi, xPrev]
      · have h1 : predictedTrajectory (S.toLpvEmbedding.closedLoopA0 K) S.A S.B pHat x0 u
            (⟨1, by omega⟩ : Fin 2).castSucc = ![-6, 1] := hxhat1_eq
        rw [h1]
        fin_cases s
        · simp [vlo, vhi, xPrev]; norm_num
        · simp [vlo, vhi, xPrev]; norm_num
    · intro j s
      fin_cases j
      · have h0 : trueTrajectory S.toLpvEmbedding K x0 u
            (⟨0, by omega⟩ : Fin 2).castSucc = ![-6, 0] := hx0_eq
        rw [h0]
        fin_cases s
        · simp [wlo, whi, xPrev]; norm_num
        · simp [wlo, whi, xPrev]
      · have h1 : trueTrajectory S.toLpvEmbedding K x0 u
            (⟨1, by omega⟩ : Fin 2).castSucc = ![-6, 37] := hx1_eq
        rw [h1]
        fin_cases s
        · simp [wlo, whi, xPrev]; norm_num
        · simp [wlo, whi, xPrev]; norm_num
    · intro j z hz r s
      have hz0_range : -6 ≤ z 0 ∧ z 0 ≤ 0 := by
        rw [openSegment_eq_image' ℝ] at hz
        obtain ⟨t, ht, rfl⟩ := hz
        have hxj0 : trueTrajectory S.toLpvEmbedding K x0 u (Fin.castSucc j) 0 = -6 := by
          fin_cases j
          · change trueTrajectory S.toLpvEmbedding K x0 u 0 0 = -6
            rw [hx0_eq]
            rfl
          · change trueTrajectory S.toLpvEmbedding K x0 u 1 0 = -6
            rw [hx1_eq]
            rfl
        have hxp0 : xPrev j 0 = 0 := by simp [xPrev]
        simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
          hxj0, hxp0, sub_zero, zero_add]
        constructor <;> nlinarith [ht.1, ht.2]
      have hjac0 : ∀ s', jacobianMatrix (nonlinearOp S.A S.rho) z 0 s' = 0 := by
        intro s'
        rw [jacobianMatrix_apply, hg_eq]
        have hzfun : (fun w : Fin 2 → ℝ ↦ (![0, w 0 ^ 2] : Fin 2 → ℝ) 0) = fun _ ↦ (0 : ℝ) :=
          rfl
        have hfd : fderiv ℝ (fun _ : Fin 2 → ℝ ↦ (0 : ℝ)) z = 0 :=
          (hasFDerivAt_const (0 : ℝ) z).fderiv
        rw [hzfun, hfd, zero_apply]
      have hjac1 : ∀ s', jacobianMatrix (nonlinearOp S.A S.rho) z 1 s' =
          2 * z 0 * (coordProj2 0) (Pi.single s' 1) := by
        intro s'
        rw [jacobianMatrix_apply]
        have h1 : (fun y : Fin 2 → ℝ ↦ nonlinearOp S.A S.rho y 1) = fun y ↦ y 0 ^ 2 := by
          ext y
          rw [hg_eq]
          rfl
        have hfd := (coordProj2 0).hasFDerivAt (x := z) |>.pow 2
        change HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 0 ^ 2) _ z at hfd
        rw [h1, hfd.fderiv]
        simp [coordProj2]
      fin_cases r <;> fin_cases s
      · change Jlo j 0 0 ≤ jacobianMatrix (nonlinearOp S.A S.rho) z 0 0 ∧
          jacobianMatrix (nonlinearOp S.A S.rho) z 0 0 ≤ Jhi j 0 0
        rw [hjac0 0]
        simp [Jlo, Jhi]
      · change Jlo j 0 1 ≤ jacobianMatrix (nonlinearOp S.A S.rho) z 0 1 ∧
          jacobianMatrix (nonlinearOp S.A S.rho) z 0 1 ≤ Jhi j 0 1
        rw [hjac0 1]
        simp [Jlo, Jhi]
      · change Jlo j 1 0 ≤ jacobianMatrix (nonlinearOp S.A S.rho) z 1 0 ∧
          jacobianMatrix (nonlinearOp S.A S.rho) z 1 0 ≤ Jhi j 1 0
        rw [hjac1 0]
        simp only [coordProj2, ContinuousLinearMap.proj_apply, Pi.single_eq_same, mul_one,
          Jlo, Jhi, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
        constructor <;> linarith [hz0_range.1, hz0_range.2]
      · change Jlo j 1 1 ≤ jacobianMatrix (nonlinearOp S.A S.rho) z 1 1 ∧
          jacobianMatrix (nonlinearOp S.A S.rho) z 1 1 ≤ Jhi j 1 1
        rw [hjac1 1]
        simp [coordProj2, Jlo, Jhi]

end Papers.arxiv_2310_01049
