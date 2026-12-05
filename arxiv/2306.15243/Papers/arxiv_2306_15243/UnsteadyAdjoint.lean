module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Ning and Taylor McDonnell,
   "Automating Steady and Unsteady Adjoints: Efficiently Utilizing Implicit and Algorithmic
   Differentiation", arXiv:2306.15243 (v1), https://arxiv.org/abs/2306.15243. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_15243.NonlinearAdjoint
public import Mathlib.LinearAlgebra.Matrix.Block

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Discrete Unsteady Adjoints via Implicit and Algorithmic Differentiation

This module formalizes Section 2.2 ("Differential Equations", excluding Section 2.2.3 on explicit
methods) of Ning and McDonnell, *Automating Steady and Unsteady Adjoints: Efficiently Utilizing
Implicit and Algorithmic Differentiation* (`arXiv:2306.15243`), building on
`Papers.arxiv_2306_15243.NonlinearAdjoint`.

## Main declarations

* `packTraj`, `trajResidual`, `odeResids`,
  `augTimeStepRes`: trajectory flattening equivalence, stacked ODE residuals, and
  `S ⊕ Fin 1` augmented-state formulation for `x`-dependent time grids.
* `IsCausalStep`, `HasMarkovOrder`,
  `HasMarkovOrder.isCausalStep`, `stepInputJac`,
  `stepStateJac`, `inputJac_trajResidual_apply`,
  `stateJac_trajResidual_apply`, `stepStateJac_eq_zero_of_lt`,
  `stepStateJac_eq_zero_of_markov`,
  `stateJac_trajResidual_eq_zero_of_lt`,
  `blockTriangular_transpose_stateJac_trajResidual`,
  `det_stateJac_trajResidual_eq_prod`,
  `isUnit_stateJac_trajResidual_iff`: causality, Markov memory, block Jacobians,
  block triangularity, determinant factorization, and step-diagonal invertibility equivalence.
* `forwardSubst`, `forwardSubst_zero`,
  `forwardSubst_eq_sub_sum`, `forwardSubst_eq_markovTwo`,
  `isForwardAdjointTangent_trajResidual_iff`,
  `eq_forwardSubst_iff_isForwardAdjointTangent`,
  `packTraj_forwardSubst_eq_forwardAdjointTangent`,
  `forwardSubstRhs_eq_neg_fderiv`,
  `fderiv_implicit_eq_forwardSubst`:
  forward substitution, 2-step Markov recurrence, global forward-mode equivalence, single-JVP
  right-hand side, and implicit trajectory sensitivity propagation.
* `reverseSubst`, `reverseSubst_last`,
  `reverseSubst_eq_sub_sum`, `reverseSubst_eq_markovTwo`,
  `isReverseAdjoint_trajResidual_iff`,
  `eq_reverseSubst_iff_isReverseAdjoint`,
  `packTraj_reverseSubst_eq_reverseAdjoint`, `reverseGradAccum`,
  `reverseGradAccum_eq_vjpInputGrad`, `stepVjp_simultaneous_grad`,
  `coordGrad_objective_eq_add_reverseGradAccum`: backward reverse substitution,
  2-step Markov adjoint recurrence, global reverse-mode equivalence, stepwise input VJP
  accumulation, simultaneous step-`i` scalarized VJP splitting, and composite objective gradients.
* `odeWitnessStepRes`, `exists_implicitUnsteadyWitness_fin3`:
  concrete 2-step nonlinear implicit scalar ODE trajectory witness.

## Source correspondence

Corresponds to `implicitad.tex`, Section 2.2 (lines 181–313):
`\label{eq:oderesids}` (lines 183–196), Section 2.2.1 (`\label{eq:fbigmatrix}`,
Eq. (244), single-JVP RHS at line 252), and Section 2.2.2
(`\label{eq:rbigmatrix}`, Eq. (293),
simultaneous step-`i` VJP at line 310).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2306_15243

open AdjointSensitivity Filter Set Topology
open scoped ContDiff Matrix

/-! ### 1. Trajectory Packing, ODE Residuals, and Time Augmentation -/

section TrajectoryPacking

variable {n : ℕ} {X S : Type*}

/-- Canonical continuous linear equivalence packing `Fin (n + 1) → S → ℝ` into
`Fin (n + 1) × S → ℝ`. -/
def packTraj : (Fin (n + 1) → S → ℝ) ≃L[ℝ] (Fin (n + 1) × S → ℝ) where
  toFun y p := y p.1 p.2
  invFun yFlat i s := yFlat (i, s)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := continuous_pi fun p ↦ (continuous_apply p.2).comp (continuous_apply p.1)
  continuous_invFun := continuous_pi fun i ↦ continuous_pi fun s ↦ continuous_apply (i, s)

lemma packTraj_def (y : Fin (n + 1) → S → ℝ) :
    (packTraj y : Fin (n + 1) × S → ℝ) = fun p ↦ y p.1 p.2 := rfl

@[simp, grind =] lemma packTraj_apply (y : Fin (n + 1) → S → ℝ) (p : Fin (n + 1) × S) :
    packTraj y p = y p.1 p.2 := rfl

@[simp, grind =] lemma packTraj_symm_apply (yFlat : Fin (n + 1) × S → ℝ)
    (i : Fin (n + 1)) (s : S) : (packTraj (n := n) (S := S)).symm yFlat i s = yFlat (i, s) := rfl

/-- Flattened trajectory residual formed from per-step residuals `stepRes`. -/
def trajResidual (stepRes : Fin (n + 1) → (X → ℝ) → (Fin (n + 1) → S → ℝ) → (S → ℝ))
    (x : X → ℝ) (yFlat : Fin (n + 1) × S → ℝ) : Fin (n + 1) × S → ℝ :=
  fun p ↦ stepRes p.1 x (packTraj.symm yFlat) p.2

lemma trajResidual_def (stepRes : Fin (n + 1) → (X → ℝ) → (Fin (n + 1) → S → ℝ) → (S → ℝ))
    (x : X → ℝ) (yFlat : Fin (n + 1) × S → ℝ) :
    trajResidual stepRes x yFlat = fun p ↦ stepRes p.1 x (packTraj.symm yFlat) p.2 := rfl

@[simp, grind =] lemma trajResidual_apply
    (stepRes : Fin (n + 1) → (X → ℝ) → (Fin (n + 1) → S → ℝ) → (S → ℝ))
    (x : X → ℝ) (yFlat : Fin (n + 1) × S → ℝ) (p : Fin (n + 1) × S) :
    trajResidual stepRes x yFlat p = stepRes p.1 x (packTraj.symm yFlat) p.2 := rfl

@[simp] theorem trajResidual_eq_zero_iff
    (stepRes : Fin (n + 1) → (X → ℝ) → (Fin (n + 1) → S → ℝ) → (S → ℝ))
    (x : X → ℝ) (yFlat : Fin (n + 1) × S → ℝ) :
    trajResidual stepRes x yFlat = 0 ↔ ∀ i, stepRes i x (packTraj.symm yFlat) = 0 := by
  simp [trajResidual_def, funext_iff, Prod.forall]

theorem trajResidual_packTraj_eq_zero_iff
    (stepRes : Fin (n + 1) → (X → ℝ) → (Fin (n + 1) → S → ℝ) → (S → ℝ))
    (x : X → ℝ) (y : Fin (n + 1) → S → ℝ) :
    trajResidual stepRes x (packTraj y) = 0 ↔ ∀ i, stepRes i x y = 0 := by simp

/-- Stacked ODE residual vector `r(x, y, t) = 0` at a fixed time grid `t`. -/
def odeResids
    (stepRes : Fin (n + 1) → (X → ℝ) → (Fin (n + 1) → S → ℝ) → (Fin (n + 1) → ℝ) → (S → ℝ))
    (t : Fin (n + 1) → ℝ) (x : X → ℝ) (yFlat : Fin (n + 1) × S → ℝ) : Fin (n + 1) × S → ℝ :=
  trajResidual (fun i x' y' ↦ stepRes i x' y' t) x yFlat

lemma odeResids_def
    (stepRes : Fin (n + 1) → (X → ℝ) → (Fin (n + 1) → S → ℝ) → (Fin (n + 1) → ℝ) → (S → ℝ))
    (t : Fin (n + 1) → ℝ) (x : X → ℝ) (yFlat : Fin (n + 1) × S → ℝ) :
    odeResids stepRes t x yFlat = trajResidual (fun i x' y' ↦ stepRes i x' y' t) x yFlat := rfl

@[simp, grind =] lemma odeResids_apply
    (stepRes : Fin (n + 1) → (X → ℝ) → (Fin (n + 1) → S → ℝ) → (Fin (n + 1) → ℝ) → (S → ℝ))
    (t : Fin (n + 1) → ℝ) (x : X → ℝ) (yFlat : Fin (n + 1) × S → ℝ) (p : Fin (n + 1) × S) :
    odeResids stepRes t x yFlat p = stepRes p.1 x (packTraj.symm yFlat) t p.2 := rfl

@[simp] theorem odeResids_eq_zero_iff
    (stepRes : Fin (n + 1) → (X → ℝ) → (Fin (n + 1) → S → ℝ) → (Fin (n + 1) → ℝ) → (S → ℝ))
    (t : Fin (n + 1) → ℝ) (x : X → ℝ) (yFlat : Fin (n + 1) × S → ℝ) :
    odeResids stepRes t x yFlat = 0 ↔ ∀ i, stepRes i x (packTraj.symm yFlat) t = 0 := by
  simp [odeResids_def]

/-- Augmented step residual over `S ⊕ Fin 1` treating `x`-dependent time steps `tMap x` as
augmented state variables (Section 2.2, line 195). -/
def augTimeStepRes
    (stepRes : Fin (n + 1) → (X → ℝ) → (Fin (n + 1) → S → ℝ) → (Fin (n + 1) → ℝ) → (S → ℝ))
    (tMap : (X → ℝ) → (Fin (n + 1) → ℝ)) :
    Fin (n + 1) → (X → ℝ) → (Fin (n + 1) → S ⊕ Fin 1 → ℝ) → (S ⊕ Fin 1 → ℝ) :=
  fun i x z ↦ Sum.elim
    (stepRes i x (fun j s ↦ z j (.inl s)) (fun j ↦ z j (.inr 0)))
    (fun _ ↦ z i (.inr 0) - tMap x i)

lemma augTimeStepRes_def
    (stepRes : Fin (n + 1) → (X → ℝ) → (Fin (n + 1) → S → ℝ) → (Fin (n + 1) → ℝ) → (S → ℝ))
    (tMap : (X → ℝ) → (Fin (n + 1) → ℝ)) (i : Fin (n + 1)) (x : X → ℝ)
    (z : Fin (n + 1) → S ⊕ Fin 1 → ℝ) :
    augTimeStepRes stepRes tMap i x z = Sum.elim
      (stepRes i x (fun j s ↦ z j (.inl s)) (fun j ↦ z j (.inr 0)))
      (fun _ ↦ z i (.inr 0) - tMap x i) := rfl

@[simp, grind =] lemma augTimeStepRes_apply_inl
    (stepRes : Fin (n + 1) → (X → ℝ) → (Fin (n + 1) → S → ℝ) → (Fin (n + 1) → ℝ) → (S → ℝ))
    (tMap : (X → ℝ) → (Fin (n + 1) → ℝ)) (i : Fin (n + 1)) (x : X → ℝ)
    (z : Fin (n + 1) → S ⊕ Fin 1 → ℝ) (s : S) :
    augTimeStepRes stepRes tMap i x z (.inl s) =
      stepRes i x (fun j s' ↦ z j (.inl s')) (fun j ↦ z j (.inr 0)) s := rfl

@[simp, grind =] lemma augTimeStepRes_apply_inr
    (stepRes : Fin (n + 1) → (X → ℝ) → (Fin (n + 1) → S → ℝ) → (Fin (n + 1) → ℝ) → (S → ℝ))
    (tMap : (X → ℝ) → (Fin (n + 1) → ℝ)) (i : Fin (n + 1)) (x : X → ℝ)
    (z : Fin (n + 1) → S ⊕ Fin 1 → ℝ) (u : Fin 1) :
    augTimeStepRes stepRes tMap i x z (.inr u) = z i (.inr 0) - tMap x i := rfl

theorem trajResidual_augTimeStepRes_eq_zero_iff
    (stepRes : Fin (n + 1) → (X → ℝ) → (Fin (n + 1) → S → ℝ) → (Fin (n + 1) → ℝ) → (S → ℝ))
    (tMap : (X → ℝ) → (Fin (n + 1) → ℝ)) (x : X → ℝ) (z : Fin (n + 1) → S ⊕ Fin 1 → ℝ) :
    trajResidual (augTimeStepRes stepRes tMap) x (packTraj z) = 0 ↔
      odeResids stepRes (fun j ↦ z j (.inr 0)) x (packTraj fun j s ↦ z j (.inl s)) = 0 ∧
        (fun j ↦ z j (.inr 0)) = tMap x := by
  rw [trajResidual_packTraj_eq_zero_iff, odeResids_eq_zero_iff]
  simp only [ContinuousLinearEquiv.symm_apply_apply, funext_iff, Sum.forall,
    augTimeStepRes_apply_inl, augTimeStepRes_apply_inr, Fin.forall_fin_one, Fin.isValue,
    Pi.zero_apply]
  exact ⟨fun h ↦ ⟨fun i s ↦ (h i).1 s, fun i ↦ sub_eq_zero.mp (h i).2⟩,
    fun h i ↦ ⟨h.1 i, sub_eq_zero.mpr (h.2 i)⟩⟩

theorem trajResidual_augTimeStepRes_sumElim_eq_zero_iff
    (stepRes : Fin (n + 1) → (X → ℝ) → (Fin (n + 1) → S → ℝ) → (Fin (n + 1) → ℝ) → (S → ℝ))
    (tMap : (X → ℝ) → (Fin (n + 1) → ℝ)) (x : X → ℝ) (y : Fin (n + 1) → S → ℝ) :
    trajResidual (augTimeStepRes stepRes tMap) x
        (packTraj fun i ↦ Sum.elim (y i) (fun _ ↦ tMap x i)) = 0 ↔
      odeResids stepRes (tMap x) x (packTraj y) = 0 := by
  rw [trajResidual_augTimeStepRes_eq_zero_iff]; simp

end TrajectoryPacking

/-! ### 2. Causality, Bounded Markov Memory, and Block Triangularity -/

section CausalityAndBlocks

variable {n : ℕ} {X S : Type*}

/-- A step residual family is causal when `stepRes i x y` depends only on `y j` for `j ≤ i`. -/
def IsCausalStep (stepRes : Fin (n + 1) → (X → ℝ) → (Fin (n + 1) → S → ℝ) → (S → ℝ)) : Prop :=
  ∀ i x y₁ y₂, (∀ j ≤ i, y₁ j = y₂ j) → stepRes i x y₁ = stepRes i x y₂

@[simp, grind =] lemma isCausalStep_iff
    (stepRes : Fin (n + 1) → (X → ℝ) → (Fin (n + 1) → S → ℝ) → (S → ℝ)) :
    IsCausalStep stepRes ↔
      ∀ i x y₁ y₂, (∀ j ≤ i, y₁ j = y₂ j) → stepRes i x y₁ = stepRes i x y₂ := Iff.rfl

/-- A step residual family has Markov order `k` when `stepRes i x y` depends only on `j ≤ i`
satisfying `i.1 ≤ j.1 + k`. -/
def HasMarkovOrder (k : ℕ)
    (stepRes : Fin (n + 1) → (X → ℝ) → (Fin (n + 1) → S → ℝ) → (S → ℝ)) : Prop :=
  ∀ i x y₁ y₂, (∀ j ≤ i, i.1 ≤ j.1 + k → y₁ j = y₂ j) → stepRes i x y₁ = stepRes i x y₂

@[simp, grind =] lemma hasMarkovOrder_iff (k : ℕ)
    (stepRes : Fin (n + 1) → (X → ℝ) → (Fin (n + 1) → S → ℝ) → (S → ℝ)) :
    HasMarkovOrder k stepRes ↔
      ∀ i x y₁ y₂, (∀ j ≤ i, i.1 ≤ j.1 + k → y₁ j = y₂ j) → stepRes i x y₁ = stepRes i x y₂ :=
  Iff.rfl

theorem HasMarkovOrder.isCausalStep {k : ℕ}
    {stepRes : Fin (n + 1) → (X → ℝ) → (Fin (n + 1) → S → ℝ) → (S → ℝ)}
    (h : HasMarkovOrder k stepRes) : IsCausalStep stepRes :=
  fun i x y₁ y₂ hEq ↦ h i x y₁ y₂ fun j hj _ ↦ hEq j hj

theorem HasMarkovOrder.mono {k₁ k₂ : ℕ}
    {stepRes : Fin (n + 1) → (X → ℝ) → (Fin (n + 1) → S → ℝ) → (S → ℝ)}
    (hk : k₁ ≤ k₂) (h : HasMarkovOrder k₁ stepRes) : HasMarkovOrder k₂ stepRes :=
  fun i x y₁ y₂ hEq ↦ h i x y₁ y₂ fun j hj hle ↦ hEq j hj (hle.trans (Nat.add_le_add_left hk _))

theorem augTimeStepRes_isCausalStep
    {stepRes : Fin (n + 1) → (X → ℝ) → (Fin (n + 1) → S → ℝ) → (Fin (n + 1) → ℝ) → (S → ℝ)}
    (tMap : (X → ℝ) → (Fin (n + 1) → ℝ))
    (hc : ∀ i x y₁ y₂ t₁ t₂,
      (∀ j ≤ i, y₁ j = y₂ j ∧ t₁ j = t₂ j) → stepRes i x y₁ t₁ = stepRes i x y₂ t₂) :
    IsCausalStep (augTimeStepRes stepRes tMap) := by
  intro i x z₁ z₂ hz
  ext p
  rcases p with s | u
  · simp only [augTimeStepRes_apply_inl]
    exact congr_fun (hc i x _ _ _ _ fun j hj ↦
      ⟨funext fun s' ↦ congr_fun (hz j hj) (.inl s'), congr_fun (hz j hj) (.inr 0)⟩) s
  · simp only [augTimeStepRes_apply_inr, congr_fun (hz i le_rfl) (.inr 0)]

/-- Per-step input Jacobian `∂r_i/∂x` of `stepRes` at `(x, y)`. -/
noncomputable def stepInputJac [DecidableEq X]
    (stepRes : Fin (n + 1) → (X → ℝ) → (Fin (n + 1) → S → ℝ) → (S → ℝ))
    (x : X → ℝ) (y : Fin (n + 1) → S → ℝ) (i : Fin (n + 1)) : Matrix S X ℝ :=
  coordJacobian (fun x' ↦ stepRes i x' y) x

lemma stepInputJac_def [DecidableEq X]
    (stepRes : Fin (n + 1) → (X → ℝ) → (Fin (n + 1) → S → ℝ) → (S → ℝ))
    (x : X → ℝ) (y : Fin (n + 1) → S → ℝ) (i : Fin (n + 1)) :
    stepInputJac stepRes x y i = coordJacobian (fun x' ↦ stepRes i x' y) x := rfl

@[simp, grind =] lemma stepInputJac_apply [DecidableEq X]
    (stepRes : Fin (n + 1) → (X → ℝ) → (Fin (n + 1) → S → ℝ) → (S → ℝ))
    (x : X → ℝ) (y : Fin (n + 1) → S → ℝ) (i : Fin (n + 1)) (r : S) (k : X) :
    stepInputJac stepRes x y i r k = fderiv ℝ (fun x' ↦ stepRes i x' y r) x (Pi.single k 1) := rfl

/-- Per-step state block Jacobian `∂r_i/∂y_j` of `stepRes` at `(x, y)`. -/
noncomputable def stepStateJac [DecidableEq S]
    (stepRes : Fin (n + 1) → (X → ℝ) → (Fin (n + 1) → S → ℝ) → (S → ℝ))
    (x : X → ℝ) (y : Fin (n + 1) → S → ℝ) (i j : Fin (n + 1)) : Matrix S S ℝ :=
  coordJacobian (fun w ↦ stepRes i x (Function.update y j w)) (y j)

lemma stepStateJac_def [DecidableEq S]
    (stepRes : Fin (n + 1) → (X → ℝ) → (Fin (n + 1) → S → ℝ) → (S → ℝ))
    (x : X → ℝ) (y : Fin (n + 1) → S → ℝ) (i j : Fin (n + 1)) :
    stepStateJac stepRes x y i j =
      coordJacobian (fun w ↦ stepRes i x (Function.update y j w)) (y j) := rfl

@[simp, grind =] lemma stepStateJac_apply [DecidableEq S]
    (stepRes : Fin (n + 1) → (X → ℝ) → (Fin (n + 1) → S → ℝ) → (S → ℝ))
    (x : X → ℝ) (y : Fin (n + 1) → S → ℝ) (i j : Fin (n + 1)) (r s : S) :
    stepStateJac stepRes x y i j r s =
      fderiv ℝ (fun w ↦ stepRes i x (Function.update y j w) r) (y j) (Pi.single s 1) := rfl

private noncomputable def mkNormedCLM {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E →ₗ[ℝ] F) (hf : Continuous f) : E →L[ℝ] F :=
  ⟨f, hf⟩

private noncomputable def mkNormedCLE {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃ₗ[ℝ] F) (hc1 : Continuous e) (hc2 : Continuous e.symm) : E ≃L[ℝ] F :=
  ⟨e, hc1, hc2⟩

private noncomputable def packTrajNormed [Fintype S] :
    (Fin (n + 1) → S → ℝ) ≃L[ℝ] (Fin (n + 1) × S → ℝ) :=
  mkNormedCLE
    { toFun := fun y p ↦ y p.1 p.2
      invFun := fun yFlat i s ↦ yFlat (i, s)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    (continuous_pi fun p ↦ (continuous_apply p.2).comp (continuous_apply p.1))
    (continuous_pi fun i ↦ continuous_pi fun s ↦ continuous_apply (i, s))

private noncomputable def packTrajCLM (n : ℕ) (S : Type*) [Fintype S] :
    (Fin (n + 1) → S → ℝ) →L[ℝ] (Fin (n + 1) × S → ℝ) :=
  (packTrajNormed (n := n) (S := S)).toContinuousLinearMap

private noncomputable def packTrajSymmCLM (n : ℕ) (S : Type*) [Fintype S] :
    (Fin (n + 1) × S → ℝ) →L[ℝ] (Fin (n + 1) → S → ℝ) :=
  (packTrajNormed (n := n) (S := S)).symm.toContinuousLinearMap

private noncomputable def stepUpdateCLM (n : ℕ) (S : Type*) [Fintype S] (j : Fin (n + 1)) :
    (S → ℝ) →L[ℝ] (Fin (n + 1) → S → ℝ) :=
  mkNormedCLM
    { toFun := fun v k ↦ if k = j then v else 0
      map_add' := fun u v ↦ by ext k s; by_cases h : k = j <;> simp [h]
      map_smul' := fun c v ↦ by ext k s; by_cases h : k = j <;> simp [h] }
    (LinearMap.continuous_of_finiteDimensional _)

private lemma stepUpdateCLM_apply_same [Fintype S] (j : Fin (n + 1)) (v : S → ℝ) :
    stepUpdateCLM n S j v j = v := by simp [stepUpdateCLM, mkNormedCLM]

private lemma stepUpdateCLM_apply_ne [Fintype S] {j k : Fin (n + 1)} (hkj : k ≠ j) (v : S → ℝ) :
    stepUpdateCLM n S j v k = 0 := by simp [stepUpdateCLM, mkNormedCLM, hkj]

private lemma hasFDerivAt_update [Fintype S]
    (y : Fin (n + 1) → S → ℝ) (j : Fin (n + 1)) (w₀ : S → ℝ) :
    HasFDerivAt (fun w ↦ Function.update y j w) (stepUpdateCLM n S j) w₀ := by
  have heq : (fun w ↦ Function.update y j w) = fun w ↦ y + stepUpdateCLM n S j (w - y j) := by
    ext w k s
    by_cases hkj : k = j
    · subst hkj; simp [stepUpdateCLM_apply_same]
    · simp [stepUpdateCLM_apply_ne hkj, hkj]
  rw [heq]
  have hid : HasFDerivAt (fun w : S → ℝ ↦ w - y j) (ContinuousLinearMap.id ℝ (S → ℝ)) w₀ :=
    (hasFDerivAt_id w₀).sub_const (y j)
  simpa using ((stepUpdateCLM n S j).hasFDerivAt.comp w₀ hid).const_add y

private lemma fderiv_comp_packTraj_update [Finite S] [DecidableEq S]
    {φ : (Fin (n + 1) → S → ℝ) → ℝ} {y : Fin (n + 1) → S → ℝ}
    (hφ : DifferentiableAt ℝ (φ ∘ packTraj.symm) (packTraj y)) (j : Fin (n + 1)) (s : S) :
    fderiv ℝ (fun w ↦ φ (Function.update y j w)) (y j) (Pi.single s 1) =
      fderiv ℝ (φ ∘ packTraj.symm) (packTraj y) (Pi.single (j, s) 1) := by
  cases nonempty_fintype S
  have hcomp : (fun w ↦ φ (Function.update y j w)) =
      (φ ∘ packTraj.symm) ∘ (fun w ↦ packTrajCLM n S (Function.update y j w)) := by ext w; rfl
  have hupd_self : packTrajCLM n S (Function.update y j (y j)) = packTraj y := by
    rw [Function.update_eq_self]; rfl
  have hφ' : DifferentiableAt ℝ (φ ∘ packTraj.symm)
      (packTrajCLM n S (Function.update y j (y j))) := by rwa [hupd_self]
  have hinj : HasFDerivAt (fun w ↦ packTrajCLM n S (Function.update y j w))
      ((packTrajCLM n S).comp (stepUpdateCLM n S j)) (y j) :=
    (packTrajCLM n S).hasFDerivAt.comp (y j) (hasFDerivAt_update y j (y j))
  have hL : ((packTrajCLM n S).comp (stepUpdateCLM n S j)) (Pi.single s (1 : ℝ)) =
      (Pi.single (j, s) (1 : ℝ) : Fin (n + 1) × S → ℝ) := by
    ext ⟨k, t⟩
    change stepUpdateCLM n S j (Pi.single s (1 : ℝ)) k t =
      (Pi.single (j, s) (1 : ℝ) : Fin (n + 1) × S → ℝ) (k, t)
    by_cases hkj : k = j
    · subst hkj; simp [stepUpdateCLM_apply_same, Pi.single_apply, Prod.ext_iff]
    · simp [stepUpdateCLM_apply_ne hkj, Prod.ext_iff, hkj]
  rw [hcomp, fderiv_comp (y j) hφ' hinj.differentiableAt, hinj.fderiv,
    ContinuousLinearMap.comp_apply, hL, hupd_self]

private lemma fderiv_apply_eq_zero_of_line_const [Finite S]
    {z v : Fin (n + 1) × S → ℝ} {φ : (Fin (n + 1) × S → ℝ) → ℝ}
    (hconst : ∀ t : ℝ, φ (z + t • v) = φ z) : fderiv ℝ φ z v = 0 := by
  cases nonempty_fintype S
  by_cases hd : DifferentiableAt ℝ φ z
  · have hg : HasFDerivAt (fun t : ℝ ↦ z + t • v)
        ((ContinuousLinearMap.id ℝ ℝ).smulRight v) (0 : ℝ) :=
      ((hasFDerivAt_id (0 : ℝ)).smul_const v).const_add z
    have hd0 : HasFDerivAt φ (fderiv ℝ φ z) (z + (0 : ℝ) • v) := by
      simpa using hd.hasFDerivAt
    have hcomp : HasFDerivAt (fun t : ℝ ↦ φ (z + t • v))
        ((fderiv ℝ φ z).comp ((ContinuousLinearMap.id ℝ ℝ).smulRight v)) (0 : ℝ) :=
      hd0.comp (0 : ℝ) hg
    have hconst' : HasFDerivAt (fun t : ℝ ↦ φ (z + t • v)) (0 : ℝ →L[ℝ] ℝ) (0 : ℝ) := by
      simp_rw [hconst]; exact hasFDerivAt_const (φ z) (0 : ℝ)
    simpa using congr_arg (fun T : ℝ →L[ℝ] ℝ ↦ T 1) (hcomp.unique hconst')
  · simp [fderiv_zero_of_not_differentiableAt hd]

theorem inputJac_trajResidual_apply [DecidableEq X]
    (stepRes : Fin (n + 1) → (X → ℝ) → (Fin (n + 1) → S → ℝ) → (S → ℝ))
    (x : X → ℝ) (y : Fin (n + 1) → S → ℝ) (p : Fin (n + 1) × S) (k : X) :
    inputJac (trajResidual stepRes) x (packTraj y) p k = stepInputJac stepRes x y p.1 p.2 k := by
  rw [inputJac_apply, stepInputJac_apply]
  simp only [trajResidual_apply, ContinuousLinearEquiv.symm_apply_apply]

theorem stateJac_trajResidual_apply [Finite S] [DecidableEq S]
    {stepRes : Fin (n + 1) → (X → ℝ) → (Fin (n + 1) → S → ℝ) → (S → ℝ)}
    {x : X → ℝ} {y : Fin (n + 1) → S → ℝ} {i j : Fin (n + 1)}
    (hdiff : DifferentiableAt ℝ (stepRes i x ∘ packTraj.symm) (packTraj y)) (r s : S) :
    stateJac (trajResidual stepRes) x (packTraj y) (i, r) (j, s) =
      stepStateJac stepRes x y i j r s := by
  cases nonempty_fintype S
  rw [stateJac_apply, stepStateJac_apply]
  exact (fderiv_comp_packTraj_update (φ := fun y' ↦ stepRes i x y' r)
    ((differentiableAt_pi.mp hdiff) r) j s).symm

theorem stepStateJac_eq_zero_of_lt [DecidableEq S]
    {stepRes : Fin (n + 1) → (X → ℝ) → (Fin (n + 1) → S → ℝ) → (S → ℝ)}
    (hc : IsCausalStep stepRes) (x : X → ℝ) (y : Fin (n + 1) → S → ℝ)
    {i j : Fin (n + 1)} (hij : i < j) : stepStateJac stepRes x y i j = 0 := by
  ext r s
  have hconst : ∀ w, stepRes i x (Function.update y j w) r = stepRes i x y r := fun w ↦
    congr_fun (hc i x (Function.update y j w) y fun k hk ↦
      Function.update_of_ne (ne_of_lt (lt_of_le_of_lt hk hij)) _ _) r
  simp [stepStateJac_apply, hconst]

theorem stepStateJac_eq_zero_of_markov [DecidableEq S] {k : ℕ}
    {stepRes : Fin (n + 1) → (X → ℝ) → (Fin (n + 1) → S → ℝ) → (S → ℝ)}
    (hm : HasMarkovOrder k stepRes) (x : X → ℝ) (y : Fin (n + 1) → S → ℝ)
    {i j : Fin (n + 1)} (hij : i < j ∨ j.1 + k < i.1) : stepStateJac stepRes x y i j = 0 := by
  ext r s
  have hconst : ∀ w, stepRes i x (Function.update y j w) r = stepRes i x y r := fun w ↦ by
    refine congr_fun (hm i x (Function.update y j w) y fun m hm_le _ ↦ ?_) r
    have hmj : m ≠ j := by
      rintro rfl; rcases hij with hlt | hlt <;> [exact (not_lt_of_ge hm_le) hlt; omega]
    exact Function.update_of_ne hmj w y
  simp [stepStateJac_apply, hconst]

theorem stateJac_trajResidual_eq_zero_of_markov [Finite S] [DecidableEq S] {k : ℕ}
    {stepRes : Fin (n + 1) → (X → ℝ) → (Fin (n + 1) → S → ℝ) → (S → ℝ)}
    (hm : HasMarkovOrder k stepRes) (x : X → ℝ) (y : Fin (n + 1) → S → ℝ)
    {i j : Fin (n + 1)} (hij : i < j ∨ j.1 + k < i.1) (r s : S) :
    stateJac (trajResidual stepRes) x (packTraj y) (i, r) (j, s) = 0 := by
  rw [stateJac_apply]
  refine fderiv_apply_eq_zero_of_line_const fun t ↦ congr_fun (hm i x _ y fun m hm_le _ ↦ ?_) r
  have hmj : m ≠ j := by
    rintro rfl; rcases hij with hlt | hlt <;> [exact (not_lt_of_ge hm_le) hlt; omega]
  ext u; simp [packTraj_symm_apply, Prod.ext_iff, hmj]

/-- Causality implies strict upper blocks `(i, r), (j, s)` (`i < j`) of `stateJac` vanish even
without differentiability of `stepRes i x` along earlier coordinates `≤ i`. -/
theorem stateJac_trajResidual_eq_zero_of_lt [Finite S] [DecidableEq S]
    {stepRes : Fin (n + 1) → (X → ℝ) → (Fin (n + 1) → S → ℝ) → (S → ℝ)}
    (hc : IsCausalStep stepRes) (x : X → ℝ) (y : Fin (n + 1) → S → ℝ)
    {i j : Fin (n + 1)} (hij : i < j) (r s : S) :
    stateJac (trajResidual stepRes) x (packTraj y) (i, r) (j, s) = 0 := by
  rw [stateJac_apply]
  refine fderiv_apply_eq_zero_of_line_const fun t ↦ congr_fun (hc i x _ y fun m hm_le ↦ ?_) r
  have hmj : m ≠ j := ne_of_lt (lt_of_le_of_lt hm_le hij)
  ext u; simp [packTraj_symm_apply, Prod.ext_iff, hmj]

theorem blockTriangular_transpose_stateJac_trajResidual [Finite S] [DecidableEq S]
    {stepRes : Fin (n + 1) → (X → ℝ) → (Fin (n + 1) → S → ℝ) → (S → ℝ)}
    (hc : IsCausalStep stepRes) (x : X → ℝ) (y : Fin (n + 1) → S → ℝ) :
    (stateJac (trajResidual stepRes) x (packTraj y))ᵀ.BlockTriangular Prod.fst := by
  rintro ⟨j, s⟩ ⟨i, r⟩ hij; exact stateJac_trajResidual_eq_zero_of_lt hc x y hij r s

theorem blockTriangular_toDual_stateJac_trajResidual [Finite S] [DecidableEq S]
    {stepRes : Fin (n + 1) → (X → ℝ) → (Fin (n + 1) → S → ℝ) → (S → ℝ)}
    (hc : IsCausalStep stepRes) (x : X → ℝ) (y : Fin (n + 1) → S → ℝ) :
    (stateJac (trajResidual stepRes) x (packTraj y)).BlockTriangular
      (OrderDual.toDual ∘ Prod.fst) :=
  Matrix.blockTriangular_transpose_iff.mp (blockTriangular_transpose_stateJac_trajResidual hc x y)

theorem det_stateJac_trajResidual_eq_prod [Fintype S] [DecidableEq S]
    {stepRes : Fin (n + 1) → (X → ℝ) → (Fin (n + 1) → S → ℝ) → (S → ℝ)}
    {x : X → ℝ} {y : Fin (n + 1) → S → ℝ} (hc : IsCausalStep stepRes)
    (hdiff : ∀ i, DifferentiableAt ℝ (stepRes i x ∘ packTraj.symm) (packTraj y)) :
    (stateJac (trajResidual stepRes) x (packTraj y)).det =
      ∏ i : Fin (n + 1), (stepStateJac stepRes x y i i).det := by
  rw [← Matrix.det_transpose,
    (blockTriangular_transpose_stateJac_trajResidual hc x y).det_fintype]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  let e : { p : Fin (n + 1) × S // p.1 = i } ≃ S :=
    { toFun := fun p ↦ p.1.2, invFun := fun s ↦ ⟨(i, s), rfl⟩
      left_inv := fun ⟨⟨k, s⟩, hk⟩ ↦ by subst hk; rfl, right_inv := fun _ ↦ rfl }
  rw [← Matrix.det_reindex_self e]
  have hmat : Matrix.reindex e e
      (((stateJac (trajResidual stepRes) x (packTraj y))ᵀ).toSquareBlock Prod.fst i) =
      (stepStateJac stepRes x y i i)ᵀ := by
    ext r s; simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.transpose_apply]
    exact stateJac_trajResidual_apply (hdiff i) s r
  rw [hmat, Matrix.det_transpose]

theorem isUnit_stateJac_trajResidual_iff [Fintype S] [DecidableEq S]
    {stepRes : Fin (n + 1) → (X → ℝ) → (Fin (n + 1) → S → ℝ) → (S → ℝ)}
    {x : X → ℝ} {y : Fin (n + 1) → S → ℝ} (hc : IsCausalStep stepRes)
    (hdiff : ∀ i, DifferentiableAt ℝ (stepRes i x ∘ packTraj.symm) (packTraj y)) :
    IsUnit (stateJac (trajResidual stepRes) x (packTraj y)) ↔
      ∀ i : Fin (n + 1), IsUnit (stepStateJac stepRes x y i i) := by
  rw [isUnit_stateJac_iff_det_ne_zero, det_stateJac_trajResidual_eq_prod hc hdiff,
    Finset.prod_ne_zero_iff]
  refine ⟨fun h i ↦ ?_, fun h i _ ↦ ?_⟩
  · exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (h i (Finset.mem_univ i)))
  · exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (h i))

end CausalityAndBlocks

/-! ### 3. Forward Substitution and Trajectory Sensitivity Propagation -/

section ForwardSubstitution

variable {n : ℕ} {X S : Type*}

private lemma eq_of_mulVec_eq_of_isUnit [Fintype S] [DecidableEq S]
    {A : Matrix S S ℝ} (hA : IsUnit A) {u v : S → ℝ} (h : A *ᵥ u = A *ᵥ v) : u = v := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  calc u = (1 : Matrix S S ℝ) *ᵥ u := (Matrix.one_mulVec _).symm
    _ = (A⁻¹ * A) *ᵥ u := by rw [Matrix.nonsing_inv_mul _ hdet]
    _ = A⁻¹ *ᵥ (A *ᵥ u) := (Matrix.mulVec_mulVec _ _ _).symm
    _ = A⁻¹ *ᵥ (A *ᵥ v) := by rw [h]
    _ = (A⁻¹ * A) *ᵥ v := Matrix.mulVec_mulVec _ _ _
    _ = v := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

private lemma differentiableAt_trajResidual_of_stepRes [Finite X] [Finite S]
    {stepRes : Fin (n + 1) → (X → ℝ) → (Fin (n + 1) → S → ℝ) → (S → ℝ)}
    {x : X → ℝ} {y : Fin (n + 1) → S → ℝ}
    (hr : ∀ i, DifferentiableAt ℝ (Function.uncurry (stepRes i)) (x, y)) :
    DifferentiableAt ℝ (Function.uncurry (trajResidual stepRes)) (x, packTraj y) := by
  cases nonempty_fintype X; cases nonempty_fintype S
  rw [differentiableAt_pi]
  intro ⟨i, r⟩
  change DifferentiableAt ℝ (fun p : (X → ℝ) × (Fin (n + 1) × S → ℝ) ↦
      Function.uncurry (stepRes i) (p.1, packTrajSymmCLM n S p.2) r) (x, packTraj y)
  have hpair : DifferentiableAt ℝ
      (fun p : (X → ℝ) × (Fin (n + 1) × S → ℝ) ↦ (p.1, packTrajSymmCLM n S p.2))
      (x, packTraj y) :=
    differentiableAt_fst.prodMk ((packTrajSymmCLM n S).differentiableAt.comp _ differentiableAt_snd)
  exact ((differentiableAt_pi.mp (hr i)) r).comp (x, packTraj y) hpair

private lemma differentiableAt_stepRes_comp_symm [Finite X] [Finite S]
    {stepRes : Fin (n + 1) → (X → ℝ) → (Fin (n + 1) → S → ℝ) → (S → ℝ)}
    {x : X → ℝ} {y : Fin (n + 1) → S → ℝ}
    (hr : ∀ i, DifferentiableAt ℝ (Function.uncurry (stepRes i)) (x, y)) (i : Fin (n + 1)) :
    DifferentiableAt ℝ (stepRes i x ∘ packTraj.symm) (packTraj y) := by
  cases nonempty_fintype X; cases nonempty_fintype S
  have hslice : DifferentiableAt ℝ (fun y' ↦ stepRes i x y') y :=
    DifferentiableAt.comp (g := Function.uncurry (stepRes i)) (f := fun y' ↦ (x, y')) y (hr i)
      ((differentiableAt_const x).prodMk differentiableAt_id)
  exact hslice.comp (packTraj y) (packTrajSymmCLM n S).differentiableAt

/-- Sequential forward substitution solving `(∂r_i/∂y_i) ẏ_i = -(∂r_i/∂x) ẋ - ∑_{j < i}
(∂r_i/∂y_j) ẏ_j` (`\label{eq:f_ic}`, Eq. (244)). -/
noncomputable def forwardSubst [Fintype X] [Fintype S] [DecidableEq X] [DecidableEq S]
    (stepRes : Fin (n + 1) → (X → ℝ) → (Fin (n + 1) → S → ℝ) → (S → ℝ))
    (x : X → ℝ) (y : Fin (n + 1) → S → ℝ) (xdot : X → ℝ) (i : Fin (n + 1)) : S → ℝ :=
  (stepStateJac stepRes x y i i)⁻¹ *ᵥ
    (-(stepInputJac stepRes x y i *ᵥ xdot) -
      ∑ j ∈ (Finset.Iio i).attach,
        stepStateJac stepRes x y i j.1 *ᵥ forwardSubst stepRes x y xdot j.1)
termination_by i.1
decreasing_by exact Fin.lt_def.mp (Finset.mem_Iio.mp j.2)

theorem forwardSubst_def [Fintype X] [Fintype S] [DecidableEq X] [DecidableEq S]
    (stepRes : Fin (n + 1) → (X → ℝ) → (Fin (n + 1) → S → ℝ) → (S → ℝ))
    (x : X → ℝ) (y : Fin (n + 1) → S → ℝ) (xdot : X → ℝ) (i : Fin (n + 1)) :
    forwardSubst stepRes x y xdot i =
      (stepStateJac stepRes x y i i)⁻¹ *ᵥ
        (-(stepInputJac stepRes x y i *ᵥ xdot) -
          ∑ j ∈ Finset.Iio i,
            stepStateJac stepRes x y i j *ᵥ forwardSubst stepRes x y xdot j) := by
  conv_lhs => rw [forwardSubst]
  rw [Finset.sum_attach (Finset.Iio i)
    fun j ↦ stepStateJac stepRes x y i j *ᵥ forwardSubst stepRes x y xdot j]

@[simp, grind =] lemma forwardSubst_apply [Fintype X] [Fintype S] [DecidableEq X] [DecidableEq S]
    (stepRes : Fin (n + 1) → (X → ℝ) → (Fin (n + 1) → S → ℝ) → (S → ℝ))
    (x : X → ℝ) (y : Fin (n + 1) → S → ℝ) (xdot : X → ℝ) (i : Fin (n + 1)) (s : S) :
    forwardSubst stepRes x y xdot i s =
      ((stepStateJac stepRes x y i i)⁻¹ *ᵥ
        (-(stepInputJac stepRes x y i *ᵥ xdot) -
          ∑ j ∈ Finset.Iio i,
            stepStateJac stepRes x y i j *ᵥ forwardSubst stepRes x y xdot j)) s := by
  rw [forwardSubst_def]

theorem forwardSubst_zero [Fintype X] [Fintype S] [DecidableEq X] [DecidableEq S]
    (stepRes : Fin (n + 1) → (X → ℝ) → (Fin (n + 1) → S → ℝ) → (S → ℝ))
    (x : X → ℝ) (y : Fin (n + 1) → S → ℝ) (xdot : X → ℝ) :
    forwardSubst stepRes x y xdot 0 =
      (stepStateJac stepRes x y 0 0)⁻¹ *ᵥ (-(stepInputJac stepRes x y 0 *ᵥ xdot)) := by
  rw [forwardSubst_def]; have hIio : Finset.Iio (0 : Fin (n + 1)) = ∅ := by ext j; simp
  simp [hIio]

theorem forwardSubst_eq_sub_sum [Fintype X] [Fintype S] [DecidableEq X] [DecidableEq S]
    {stepRes : Fin (n + 1) → (X → ℝ) → (Fin (n + 1) → S → ℝ) → (S → ℝ)}
    {x : X → ℝ} {y : Fin (n + 1) → S → ℝ} {xdot : X → ℝ} {i : Fin (n + 1)}
    (hunit : IsUnit (stepStateJac stepRes x y i i)) :
    stepStateJac stepRes x y i i *ᵥ forwardSubst stepRes x y xdot i =
      -(stepInputJac stepRes x y i *ᵥ xdot) -
        ∑ j ∈ Finset.Iio i, stepStateJac stepRes x y i j *ᵥ forwardSubst stepRes x y xdot j := by
  have hdet : IsUnit (stepStateJac stepRes x y i i).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  rw [forwardSubst_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- Two-step Markov forward substitution recurrence. -/
theorem forwardSubst_eq_markovTwo [Fintype X] [Fintype S] [DecidableEq X] [DecidableEq S]
    {stepRes : Fin (n + 1) → (X → ℝ) → (Fin (n + 1) → S → ℝ) → (S → ℝ)}
    {x : X → ℝ} {y : Fin (n + 1) → S → ℝ} {xdot : X → ℝ}
    (hm : HasMarkovOrder 2 stepRes) {i : Fin (n + 1)}
    (hunit : IsUnit (stepStateJac stepRes x y i i)) :
    stepStateJac stepRes x y i i *ᵥ forwardSubst stepRes x y xdot i =
      if i.1 = 0 then -(stepInputJac stepRes x y i *ᵥ xdot)
      else if i.1 = 1 then
        -(stepInputJac stepRes x y i *ᵥ xdot +
          stepStateJac stepRes x y i ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ *ᵥ
            forwardSubst stepRes x y xdot ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩)
      else
        -(stepInputJac stepRes x y i *ᵥ xdot +
          stepStateJac stepRes x y i ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ *ᵥ
            forwardSubst stepRes x y xdot ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ +
          stepStateJac stepRes x y i ⟨i.1 - 2, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ *ᵥ
            forwardSubst stepRes x y xdot ⟨i.1 - 2, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩) := by
  rw [forwardSubst_eq_sub_sum hunit]
  set f : Fin (n + 1) → S → ℝ := fun j ↦
    stepStateJac stepRes x y i j *ᵥ forwardSubst stepRes x y xdot j
  by_cases h0 : i.1 = 0
  · have hi0 : i = 0 := Fin.ext h0
    have hIio : Finset.Iio i = ∅ := by ext j; simp [hi0]
    simp [h0, hIio]
  · simp only [h0, ↓reduceIte]
    by_cases h1 : i.1 = 1
    · let j₁ : Fin (n + 1) := ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩
      have hIio : Finset.Iio i = {j₁} := by
        ext j; simp only [Finset.mem_Iio, Finset.mem_singleton, Fin.ext_iff, Fin.lt_def, j₁]; omega
      rw [hIio, Finset.sum_singleton]; simp only [h1, ↓reduceIte]
      ext s; simp only [j₁, h1, Pi.sub_apply, Pi.neg_apply, Pi.add_apply]; ring
    · let j₁ : Fin (n + 1) := ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩
      let j₂ : Fin (n + 1) := ⟨i.1 - 2, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩
      have hj_ne : j₁ ≠ j₂ := by simp only [ne_eq, Fin.ext_iff, j₁, j₂]; omega
      have hsub : {j₁, j₂} ⊆ Finset.Iio i := by
        intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Iio,
          Fin.lt_def] at hj ⊢; rcases hj with rfl | rfl <;> dsimp [j₁, j₂] <;> omega
      have hsum : ∑ j ∈ Finset.Iio i, f j = f j₁ + f j₂ := by
        rw [← Finset.sum_subset hsub, Finset.sum_pair hj_ne]
        intro j hj hnot
        have hlt : j.1 + 2 < i.1 := by
          simp only [Finset.mem_Iio, Fin.lt_def] at hj
          simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, j₁, j₂] at hnot; omega
        simp [f, stepStateJac_eq_zero_of_markov hm x y (Or.inr hlt)]
      rw [hsum]
      simp only [h1, ↓reduceIte]
      change -(stepInputJac stepRes x y i *ᵥ xdot) - (f j₁ + f j₂) =
        -(stepInputJac stepRes x y i *ᵥ xdot + f j₁ + f j₂)
      abel

theorem isForwardAdjointTangent_trajResidual_iff
    [Fintype X] [Fintype S] [DecidableEq X] [DecidableEq S]
    {stepRes : Fin (n + 1) → (X → ℝ) → (Fin (n + 1) → S → ℝ) → (S → ℝ)}
    {x : X → ℝ} {y : Fin (n + 1) → S → ℝ}
    (hc : IsCausalStep stepRes)
    (hdiff : ∀ i, DifferentiableAt ℝ (stepRes i x ∘ packTraj.symm) (packTraj y))
    (xdot : X → ℝ) (ydot : Fin (n + 1) → S → ℝ) :
    IsForwardAdjointTangent (trajResidual stepRes) x (packTraj y) xdot (packTraj ydot) ↔
      ∀ i : Fin (n + 1), stepStateJac stepRes x y i i *ᵥ ydot i =
        -(stepInputJac stepRes x y i *ᵥ xdot) -
          ∑ j ∈ Finset.Iio i, stepStateJac stepRes x y i j *ᵥ ydot j := by
  rw [isForwardAdjointTangent_iff, funext_iff, Prod.forall]
  refine forall_congr' fun i ↦ ?_
  have hsplit : (fun r ↦ (stateJac (trajResidual stepRes) x (packTraj y) *ᵥ packTraj ydot) (i, r)) =
      stepStateJac stepRes x y i i *ᵥ ydot i +
        ∑ j ∈ Finset.Iio i, stepStateJac stepRes x y i j *ᵥ ydot j := by
    ext r
    have hstep : ∑ j : Fin (n + 1),
        ∑ s : S, stateJac (trajResidual stepRes) x (packTraj y) (i, r) (j, s) * ydot j s =
        ∑ j : Fin (n + 1), (stepStateJac stepRes x y i j *ᵥ ydot j) r :=
      Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun s _ ↦ by
        rw [stateJac_trajResidual_apply (hdiff i) r s]
    have hci : insert i (Finset.Iio i) = Finset.Iic i := by
      ext k; simp [le_iff_lt_or_eq (a := k) (b := i)]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, packTraj_apply]
    rw [hstep, ← Finset.sum_subset (s₁ := Finset.Iic i) (Finset.subset_univ _)]
    · rw [← hci, Finset.sum_insert Finset.notMem_Iio_self, Pi.add_apply, Finset.sum_apply,
        Matrix.mulVec, dotProduct]
    · intro j _ hj
      simp [stepStateJac_eq_zero_of_lt hc x y (lt_of_not_ge (by simpa [Finset.mem_Iic] using hj))]
  have hrhs : (fun r ↦ jvpRhs (trajResidual stepRes) x (packTraj y) xdot (i, r)) =
      -(stepInputJac stepRes x y i *ᵥ xdot) := by
    ext r; simp [jvpRhs_apply, Matrix.mulVec, dotProduct]
  rw [funext_iff]
  constructor
  · intro h r
    have hr := h r; rw [congr_fun hsplit r, congr_fun hrhs r, Pi.add_apply] at hr
    exact eq_sub_of_add_eq hr
  · intro h r
    have hr := h r; rw [congr_fun hsplit r, congr_fun hrhs r, Pi.add_apply]
    exact (eq_add_of_sub_eq hr.symm).symm

theorem eq_forwardSubst_iff_isForwardAdjointTangent
    [Fintype X] [Fintype S] [DecidableEq X] [DecidableEq S]
    {stepRes : Fin (n + 1) → (X → ℝ) → (Fin (n + 1) → S → ℝ) → (S → ℝ)}
    {x : X → ℝ} {y : Fin (n + 1) → S → ℝ}
    (hc : IsCausalStep stepRes)
    (hdiff : ∀ i, DifferentiableAt ℝ (stepRes i x ∘ packTraj.symm) (packTraj y))
    (hunit : ∀ i, IsUnit (stepStateJac stepRes x y i i))
    (xdot : X → ℝ) (ydot : Fin (n + 1) → S → ℝ) :
    ydot = forwardSubst stepRes x y xdot ↔
      IsForwardAdjointTangent (trajResidual stepRes) x (packTraj y) xdot (packTraj ydot) := by
  rw [isForwardAdjointTangent_trajResidual_iff hc hdiff]
  refine ⟨by rintro rfl i; exact forwardSubst_eq_sub_sum (hunit i), fun h ↦ ?_⟩
  ext i s
  have hnat : ∀ k : ℕ, ∀ hk : k < n + 1,
      ydot ⟨k, hk⟩ = forwardSubst stepRes x y xdot ⟨k, hk⟩ := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      let idx : Fin (n + 1) := ⟨k, hk⟩
      have hprev : ∑ j ∈ Finset.Iio idx, stepStateJac stepRes x y idx j *ᵥ ydot j =
          ∑ j ∈ Finset.Iio idx,
            stepStateJac stepRes x y idx j *ᵥ forwardSubst stepRes x y xdot j :=
        Finset.sum_congr rfl fun j hj ↦ by rw [ih j.1 (Fin.lt_def.mp (Finset.mem_Iio.mp hj)) j.2]
      have heq := h idx
      rw [hprev, ← forwardSubst_eq_sub_sum (hunit idx)] at heq
      exact eq_of_mulVec_eq_of_isUnit (hunit idx) heq
  exact congr_fun (hnat i.1 i.2) s

theorem isForwardAdjointTangent_packTraj_forwardSubst
    [Fintype X] [Fintype S] [DecidableEq X] [DecidableEq S]
    {stepRes : Fin (n + 1) → (X → ℝ) → (Fin (n + 1) → S → ℝ) → (S → ℝ)}
    {x : X → ℝ} {y : Fin (n + 1) → S → ℝ}
    (hc : IsCausalStep stepRes)
    (hdiff : ∀ i, DifferentiableAt ℝ (stepRes i x ∘ packTraj.symm) (packTraj y))
    (hunit : ∀ i, IsUnit (stepStateJac stepRes x y i i)) (xdot : X → ℝ) :
    IsForwardAdjointTangent (trajResidual stepRes) x (packTraj y) xdot
      (packTraj (forwardSubst stepRes x y xdot)) :=
  (eq_forwardSubst_iff_isForwardAdjointTangent hc hdiff hunit xdot _).mp rfl

theorem packTraj_forwardSubst_eq_forwardAdjointTangent
    [Fintype X] [Fintype S] [DecidableEq X] [DecidableEq S]
    {stepRes : Fin (n + 1) → (X → ℝ) → (Fin (n + 1) → S → ℝ) → (S → ℝ)}
    {x : X → ℝ} {y : Fin (n + 1) → S → ℝ}
    (hc : IsCausalStep stepRes)
    (hdiff : ∀ i, DifferentiableAt ℝ (stepRes i x ∘ packTraj.symm) (packTraj y))
    (hunit : ∀ i, IsUnit (stepStateJac stepRes x y i i)) (xdot : X → ℝ) :
    packTraj (forwardSubst stepRes x y xdot) =
      forwardAdjointTangent (trajResidual stepRes) x (packTraj y) xdot :=
  (eq_forwardAdjointTangent_iff ((isUnit_stateJac_trajResidual_iff hc hdiff).mpr hunit)).mpr
    (isForwardAdjointTangent_packTraj_forwardSubst hc hdiff hunit xdot)

/-- **Single-JVP Right-Hand Side Theorem** (Section 2.2.1, line 252). -/
theorem forwardSubstRhs_eq_neg_fderiv
    [Fintype X] [Fintype S] [DecidableEq X] [DecidableEq S]
    {stepRes : Fin (n + 1) → (X → ℝ) → (Fin (n + 1) → S → ℝ) → (S → ℝ)}
    {x : X → ℝ} {y : Fin (n + 1) → S → ℝ} {i : Fin (n + 1)}
    (hr : DifferentiableAt ℝ (fun p : (X → ℝ) × (Fin (n + 1) → S → ℝ) ↦ stepRes i p.1 p.2)
      (x, y)) (xdot : X → ℝ) (ydot : Fin (n + 1) → S → ℝ) :
    -(stepInputJac stepRes x y i *ᵥ xdot) -
        ∑ j ∈ Finset.Iio i, stepStateJac stepRes x y i j *ᵥ ydot j =
      -fderiv ℝ (fun p : (X → ℝ) × (Fin (n + 1) → S → ℝ) ↦ stepRes i p.1 p.2) (x, y)
        (xdot, fun j ↦ if j < i then ydot j else 0) := by
  let yMask : Fin (n + 1) → S → ℝ := fun j ↦ if j < i then ydot j else 0
  have hyMask : yMask = ∑ j ∈ Finset.Iio i, stepUpdateCLM n S j (ydot j) := by
    ext k s
    rw [Finset.sum_apply, Finset.sum_apply]
    dsimp only [yMask]
    by_cases hki : k < i
    · simp only [hki, ↓reduceIte]
      rw [Finset.sum_eq_single k]
      · simp [stepUpdateCLM_apply_same]
      · intro j _ hjk; simp [stepUpdateCLM_apply_ne (Ne.symm hjk)]
      · intro hk; exact (hk (Finset.mem_Iio.mpr hki)).elim
    · simp only [hki, ↓reduceIte, Pi.zero_apply]
      symm
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      exact congr_fun (stepUpdateCLM_apply_ne (ne_of_gt (lt_of_lt_of_le (Finset.mem_Iio.mp hj)
        (not_lt.mp hki))) _) s
  have hsplit : (xdot, yMask) = (xdot, (0 : Fin (n + 1) → S → ℝ)) +
      ∑ j ∈ Finset.Iio i, ((0 : X → ℝ), stepUpdateCLM n S j (ydot j)) :=
    Prod.ext (by simp [Prod.fst_sum]) (by simp [hyMask, Prod.snd_sum])
  have hx_comp : HasFDerivAt (fun x' ↦ stepRes i x' y)
      ((fderiv ℝ (fun p : (X → ℝ) × (Fin (n + 1) → S → ℝ) ↦ stepRes i p.1 p.2) (x, y)).comp
        (.inl ℝ _ _)) x :=
    HasFDerivAt.comp (g := fun p : (X → ℝ) × (Fin (n + 1) → S → ℝ) ↦ stepRes i p.1 p.2)
      (f := fun x' ↦ (x', y)) x hr.hasFDerivAt ((hasFDerivAt_id x).prodMk (hasFDerivAt_const y x))
  have hy_comp : HasFDerivAt (fun y' ↦ stepRes i x y')
      ((fderiv ℝ (fun p : (X → ℝ) × (Fin (n + 1) → S → ℝ) ↦ stepRes i p.1 p.2) (x, y)).comp
        (.inr ℝ _ _)) y :=
    HasFDerivAt.comp (g := fun p : (X → ℝ) × (Fin (n + 1) → S → ℝ) ↦ stepRes i p.1 p.2)
      (f := fun y' ↦ (x, y')) y hr.hasFDerivAt ((hasFDerivAt_const x y).prodMk (hasFDerivAt_id y))
  have hx_term : stepInputJac stepRes x y i *ᵥ xdot =
      fderiv ℝ (fun p : (X → ℝ) × (Fin (n + 1) → S → ℝ) ↦ stepRes i p.1 p.2) (x, y) (xdot, 0) := by
    rw [stepInputJac_def, coordJacobian_mulVec hx_comp.differentiableAt, hx_comp.fderiv]; rfl
  have hy_term : ∀ j : Fin (n + 1), stepStateJac stepRes x y i j *ᵥ ydot j =
      fderiv ℝ (fun p : (X → ℝ) × (Fin (n + 1) → S → ℝ) ↦ stepRes i p.1 p.2) (x, y)
        (0, stepUpdateCLM n S j (ydot j)) := fun j ↦ by
    have hy_comp' : HasFDerivAt (fun y' ↦ stepRes i x y')
        ((fderiv ℝ (fun p : (X → ℝ) × (Fin (n + 1) → S → ℝ) ↦ stepRes i p.1 p.2) (x, y)).comp
          (.inr ℝ _ _)) (Function.update y j (y j)) := by
      rw [Function.update_eq_self]; exact hy_comp
    have hcomp := hy_comp'.comp (y j) (hasFDerivAt_update y j (y j))
    change coordJacobian ((fun y' ↦ stepRes i x y') ∘ Function.update y j) (y j) *ᵥ ydot j = _
    rw [coordJacobian_mulVec hcomp.differentiableAt, hcomp.fderiv]; rfl
  have hsum_eq : ∑ j ∈ Finset.Iio i, stepStateJac stepRes x y i j *ᵥ ydot j =
      ∑ j ∈ Finset.Iio i, fderiv ℝ (fun p : (X → ℝ) × (Fin (n + 1) → S → ℝ) ↦ stepRes i p.1 p.2)
        (x, y) (0, stepUpdateCLM n S j (ydot j)) :=
    Finset.sum_congr rfl fun j _ ↦ hy_term j
  rw [hsplit, map_add, map_sum, neg_add, ← hx_term, ← sub_eq_add_neg, hsum_eq]

/-- Trajectory sensitivity propagation along a differentiable implicit ODE trajectory `yMap`. -/
theorem fderiv_implicit_eq_forwardSubst
    [Fintype X] [Fintype S] [DecidableEq X] [DecidableEq S]
    {stepRes : Fin (n + 1) → (X → ℝ) → (Fin (n + 1) → S → ℝ) → (S → ℝ)}
    {yMap : (X → ℝ) → (Fin (n + 1) → S → ℝ)} {x : X → ℝ}
    (hc : IsCausalStep stepRes)
    (hr_ev : ∀ᶠ x' in 𝓝 x, ∀ i, stepRes i x' (yMap x') = 0)
    (hr : ∀ i, DifferentiableAt ℝ (Function.uncurry (stepRes i)) (x, yMap x))
    (hy : DifferentiableAt ℝ yMap x)
    (hunit : ∀ i, IsUnit (stepStateJac stepRes x (yMap x) i i)) (xdot : X → ℝ) :
    fderiv ℝ yMap x xdot = forwardSubst stepRes x (yMap x) xdot := by
  have htraj_ev : ∀ᶠ x' in 𝓝 x, trajResidual stepRes x' (packTraj (yMap x')) = 0 :=
    hr_ev.mono fun x' hx' ↦ (trajResidual_packTraj_eq_zero_iff stepRes x' (yMap x')).mpr hx'
  have hstep_diff := differentiableAt_stepRes_comp_symm hr
  have hJ : IsUnit (stateJac (trajResidual stepRes) x (packTraj (yMap x))) :=
    (isUnit_stateJac_trajResidual_iff hc hstep_diff).mpr hunit
  have hp : DifferentiableAt ℝ (packTraj ∘ yMap) x :=
    (packTrajCLM n S).differentiableAt.comp x hy
  have hf := fderiv_implicit_eq_forwardAdjointTangent htraj_ev
    (differentiableAt_trajResidual_of_stepRes hr) hp hJ xdot
  rw [← packTraj_forwardSubst_eq_forwardAdjointTangent hc hstep_diff hunit xdot] at hf
  have hcomp : fderiv ℝ (fun x' ↦ packTraj (yMap x')) x xdot = packTraj (fderiv ℝ yMap x xdot) := by
    have hf' : HasFDerivAt (fun x' ↦ packTrajCLM n S (yMap x'))
        ((packTrajCLM n S).comp (fderiv ℝ yMap x)) x :=
      (packTrajCLM n S).hasFDerivAt.comp x hy.hasFDerivAt
    change fderiv ℝ (fun x' ↦ packTrajCLM n S (yMap x')) x xdot = packTrajCLM n S _
    rw [hf'.fderiv]; rfl
  rw [hcomp] at hf
  exact packTraj.injective hf

end ForwardSubstitution

/-! ### 4. Reverse Substitution, VJP Accumulation, and Simultaneous Scalarization -/

section ReverseSubstitution

variable {n : ℕ} {X S : Type*}

/-- Backward recursive reverse substitution solving `(∂r_i/∂y_i)ᵀ λ_i = ȳ_i - ∑_{k > i}
(∂r_k/∂y_i)ᵀ λ_k` (`\label{eq:r_ic}`, Eq. (293)). -/
noncomputable def reverseSubst [Fintype S] [DecidableEq S]
    (stepRes : Fin (n + 1) → (X → ℝ) → (Fin (n + 1) → S → ℝ) → (S → ℝ))
    (x : X → ℝ) (y ybar : Fin (n + 1) → S → ℝ) (i : Fin (n + 1)) : S → ℝ :=
  ((stepStateJac stepRes x y i i)ᵀ)⁻¹ *ᵥ
    (ybar i -
      ∑ k ∈ (Finset.Ioi i).attach,
        (stepStateJac stepRes x y k.1 i)ᵀ *ᵥ reverseSubst stepRes x y ybar k.1)
termination_by n - i.1
decreasing_by
  have hk := Finset.mem_Ioi.mp k.2
  have _hlt := k.1.isLt
  omega

theorem reverseSubst_def [Fintype S] [DecidableEq S]
    (stepRes : Fin (n + 1) → (X → ℝ) → (Fin (n + 1) → S → ℝ) → (S → ℝ))
    (x : X → ℝ) (y ybar : Fin (n + 1) → S → ℝ) (i : Fin (n + 1)) :
    reverseSubst stepRes x y ybar i =
      ((stepStateJac stepRes x y i i)ᵀ)⁻¹ *ᵥ
        (ybar i - ∑ k ∈ Finset.Ioi i,
          (stepStateJac stepRes x y k i)ᵀ *ᵥ reverseSubst stepRes x y ybar k) := by
  conv_lhs => rw [reverseSubst]
  rw [Finset.sum_attach (Finset.Ioi i)
    fun k ↦ (stepStateJac stepRes x y k i)ᵀ *ᵥ reverseSubst stepRes x y ybar k]

@[simp, grind =] lemma reverseSubst_apply [Fintype S] [DecidableEq S]
    (stepRes : Fin (n + 1) → (X → ℝ) → (Fin (n + 1) → S → ℝ) → (S → ℝ))
    (x : X → ℝ) (y ybar : Fin (n + 1) → S → ℝ) (i : Fin (n + 1)) (s : S) :
    reverseSubst stepRes x y ybar i s =
      (((stepStateJac stepRes x y i i)ᵀ)⁻¹ *ᵥ
        (ybar i - ∑ k ∈ Finset.Ioi i,
          (stepStateJac stepRes x y k i)ᵀ *ᵥ reverseSubst stepRes x y ybar k)) s := by
  rw [reverseSubst_def]

theorem reverseSubst_last [Fintype S] [DecidableEq S]
    (stepRes : Fin (n + 1) → (X → ℝ) → (Fin (n + 1) → S → ℝ) → (S → ℝ))
    (x : X → ℝ) (y ybar : Fin (n + 1) → S → ℝ) :
    reverseSubst stepRes x y ybar (Fin.last n) =
      ((stepStateJac stepRes x y (Fin.last n) (Fin.last n))ᵀ)⁻¹ *ᵥ ybar (Fin.last n) := by
  rw [reverseSubst_def]
  have hIoi : Finset.Ioi (Fin.last n) = ∅ := by
    ext k; simp only [Finset.mem_Ioi, Finset.notMem_empty, iff_false, not_lt]; exact Fin.le_last k
  simp [hIoi]

theorem reverseSubst_eq_sub_sum [Fintype S] [DecidableEq S]
    {stepRes : Fin (n + 1) → (X → ℝ) → (Fin (n + 1) → S → ℝ) → (S → ℝ)}
    {x : X → ℝ} {y ybar : Fin (n + 1) → S → ℝ} {i : Fin (n + 1)}
    (hunit : IsUnit (stepStateJac stepRes x y i i)) :
    (stepStateJac stepRes x y i i)ᵀ *ᵥ reverseSubst stepRes x y ybar i =
      ybar i - ∑ k ∈ Finset.Ioi i,
        (stepStateJac stepRes x y k i)ᵀ *ᵥ reverseSubst stepRes x y ybar k := by
  have hdet : IsUnit ((stepStateJac stepRes x y i i)ᵀ).det := by
    rw [Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det _).mp hunit
  rw [reverseSubst_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- Two-step Markov reverse substitution recurrence. -/
theorem reverseSubst_eq_markovTwo [Fintype S] [DecidableEq S]
    {stepRes : Fin (n + 1) → (X → ℝ) → (Fin (n + 1) → S → ℝ) → (S → ℝ)}
    {x : X → ℝ} {y ybar : Fin (n + 1) → S → ℝ}
    (hm : HasMarkovOrder 2 stepRes) {i : Fin (n + 1)}
    (hunit : IsUnit (stepStateJac stepRes x y i i)) :
    (stepStateJac stepRes x y i i)ᵀ *ᵥ reverseSubst stepRes x y ybar i =
      if hlast : i.1 = n then ybar i
      else if hpen : i.1 + 1 = n then
        ybar i -
          (stepStateJac stepRes x y ⟨i.1 + 1, by omega⟩ i)ᵀ *ᵥ
            reverseSubst stepRes x y ybar ⟨i.1 + 1, by omega⟩
      else
        ybar i -
          (stepStateJac stepRes x y ⟨i.1 + 1, by omega⟩ i)ᵀ *ᵥ
            reverseSubst stepRes x y ybar ⟨i.1 + 1, by omega⟩ -
          (stepStateJac stepRes x y ⟨i.1 + 2, by omega⟩ i)ᵀ *ᵥ
            reverseSubst stepRes x y ybar ⟨i.1 + 2, by omega⟩ := by
  rw [reverseSubst_eq_sub_sum hunit]
  set g : Fin (n + 1) → S → ℝ := fun k ↦
    (stepStateJac stepRes x y k i)ᵀ *ᵥ reverseSubst stepRes x y ybar k
  by_cases hlast : i.1 = n
  · have hi_last : i = Fin.last n := Fin.ext hlast
    have hIoi : Finset.Ioi i = ∅ := by
      ext k; simp only [Finset.mem_Ioi, Finset.notMem_empty, iff_false, not_lt]
      exact hi_last ▸ Fin.le_last k
    simp [hlast, hIoi]
  · rw [dite_eq_right hlast]
    by_cases hpen : i.1 + 1 = n
    · let k₁ : Fin (n + 1) := ⟨i.1 + 1, by omega⟩
      have hIoi : Finset.Ioi i = {k₁} := by
        ext k; simp only [Finset.mem_Ioi, Finset.mem_singleton, Fin.ext_iff, Fin.lt_def, k₁]; omega
      rw [dite_eq_left hpen, hIoi, Finset.sum_singleton]
    · let k₁ : Fin (n + 1) := ⟨i.1 + 1, by omega⟩
      let k₂ : Fin (n + 1) := ⟨i.1 + 2, by omega⟩
      have hk_ne : k₁ ≠ k₂ := by simp only [ne_eq, Fin.ext_iff, k₁, k₂]; omega
      have hsub : {k₁, k₂} ⊆ Finset.Ioi i := by
        intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Ioi,
          Fin.lt_def] at hk ⊢; rcases hk with rfl | rfl <;> dsimp [k₁, k₂] <;> omega
      have hsum : ∑ k ∈ Finset.Ioi i, g k = g k₁ + g k₂ := by
        rw [← Finset.sum_subset hsub, Finset.sum_pair hk_ne]
        intro k hk hnot
        have hlt : i.1 + 2 < k.1 := by
          simp only [Finset.mem_Ioi, Fin.lt_def] at hk
          simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, k₁, k₂] at hnot; omega
        simp [g, stepStateJac_eq_zero_of_markov hm x y (Or.inr hlt)]
      rw [dite_eq_right hpen, hsum]
      change ybar i - (g k₁ + g k₂) = ybar i - g k₁ - g k₂
      abel

theorem isReverseAdjoint_trajResidual_iff
    [Fintype S] [DecidableEq S]
    {stepRes : Fin (n + 1) → (X → ℝ) → (Fin (n + 1) → S → ℝ) → (S → ℝ)}
    {x : X → ℝ} {y : Fin (n + 1) → S → ℝ}
    (hc : IsCausalStep stepRes)
    (hdiff : ∀ k, DifferentiableAt ℝ (stepRes k x ∘ packTraj.symm) (packTraj y))
    (ybar lam : Fin (n + 1) → S → ℝ) :
    IsReverseAdjoint (trajResidual stepRes) x (packTraj y) (packTraj ybar) (packTraj lam) ↔
      ∀ i : Fin (n + 1), (stepStateJac stepRes x y i i)ᵀ *ᵥ lam i =
        ybar i - ∑ k ∈ Finset.Ioi i, (stepStateJac stepRes x y k i)ᵀ *ᵥ lam k := by
  rw [isReverseAdjoint_iff, funext_iff, Prod.forall]
  refine forall_congr' fun i ↦ ?_
  have hsplit : (fun r ↦
        ((stateJac (trajResidual stepRes) x (packTraj y))ᵀ *ᵥ packTraj lam) (i, r)) =
      (stepStateJac stepRes x y i i)ᵀ *ᵥ lam i +
        ∑ k ∈ Finset.Ioi i, (stepStateJac stepRes x y k i)ᵀ *ᵥ lam k := by
    ext r
    have hstep : ∑ k : Fin (n + 1),
        ∑ s : S, stateJac (trajResidual stepRes) x (packTraj y) (k, s) (i, r) * lam k s =
        ∑ k : Fin (n + 1), ((stepStateJac stepRes x y k i)ᵀ *ᵥ lam k) r := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [stateJac_trajResidual_apply (hdiff k) s r]; rfl
    have hci : insert i (Finset.Ioi i) = Finset.Ici i := by
      ext k; simp only [Finset.mem_insert, Finset.mem_Ioi, Finset.mem_Ici, le_iff_lt_or_eq]
      exact ⟨by rintro (rfl | h) <;> [exact Or.inr rfl; exact Or.inl h],
        by rintro (h | rfl) <;> [exact Or.inr h; exact Or.inl rfl]⟩
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.transpose_apply,
      packTraj_apply]
    rw [hstep, ← Finset.sum_subset (s₁ := Finset.Ici i) (Finset.subset_univ _)]
    · rw [← hci, Finset.sum_insert Finset.notMem_Ioi_self, Pi.add_apply, Finset.sum_apply]
    · intro k _ hk
      simp [stepStateJac_eq_zero_of_lt hc x y (lt_of_not_ge (by simpa [Finset.mem_Ici] using hk))]
  rw [funext_iff]
  constructor
  · intro h r
    have hr := h r; rw [congr_fun hsplit r, Pi.add_apply, packTraj_apply] at hr
    exact eq_sub_of_add_eq hr
  · intro h r
    have hr := h r; rw [congr_fun hsplit r, Pi.add_apply, packTraj_apply]
    exact (eq_add_of_sub_eq hr.symm).symm

theorem eq_reverseSubst_iff_isReverseAdjoint
    [Fintype S] [DecidableEq S]
    {stepRes : Fin (n + 1) → (X → ℝ) → (Fin (n + 1) → S → ℝ) → (S → ℝ)}
    {x : X → ℝ} {y : Fin (n + 1) → S → ℝ}
    (hc : IsCausalStep stepRes)
    (hdiff : ∀ k, DifferentiableAt ℝ (stepRes k x ∘ packTraj.symm) (packTraj y))
    (hunit : ∀ i, IsUnit (stepStateJac stepRes x y i i))
    (ybar lam : Fin (n + 1) → S → ℝ) :
    lam = reverseSubst stepRes x y ybar ↔
      IsReverseAdjoint (trajResidual stepRes) x (packTraj y) (packTraj ybar) (packTraj lam) := by
  rw [isReverseAdjoint_trajResidual_iff hc hdiff]
  refine ⟨by rintro rfl i; exact reverseSubst_eq_sub_sum (hunit i), fun h ↦ ?_⟩
  ext i s
  have hback : ∀ d : ℕ, ∀ i : Fin (n + 1), n - i.1 = d →
      lam i = reverseSubst stepRes x y ybar i := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro i hd
      have htail : ∑ k ∈ Finset.Ioi i, (stepStateJac stepRes x y k i)ᵀ *ᵥ lam k =
          ∑ k ∈ Finset.Ioi i,
            (stepStateJac stepRes x y k i)ᵀ *ᵥ reverseSubst stepRes x y ybar k :=
        Finset.sum_congr rfl fun k hk ↦ by
          have hki : i < k := Finset.mem_Ioi.mp hk
          have _hk_lt := k.isLt
          rw [ih (n - k.1) (by omega) k rfl]
      have heq := h i
      rw [htail, ← reverseSubst_eq_sub_sum (hunit i)] at heq
      have hunitT : IsUnit (stepStateJac stepRes x y i i)ᵀ :=
        (Matrix.isUnit_iff_isUnit_det _).mpr <| by
          rw [Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det _).mp (hunit i)
      exact eq_of_mulVec_eq_of_isUnit hunitT heq
  exact congr_fun (hback (n - i.1) i rfl) s

theorem isReverseAdjoint_packTraj_reverseSubst
    [Fintype S] [DecidableEq S]
    {stepRes : Fin (n + 1) → (X → ℝ) → (Fin (n + 1) → S → ℝ) → (S → ℝ)}
    {x : X → ℝ} {y : Fin (n + 1) → S → ℝ}
    (hc : IsCausalStep stepRes)
    (hdiff : ∀ k, DifferentiableAt ℝ (stepRes k x ∘ packTraj.symm) (packTraj y))
    (hunit : ∀ i, IsUnit (stepStateJac stepRes x y i i)) (ybar : Fin (n + 1) → S → ℝ) :
    IsReverseAdjoint (trajResidual stepRes) x (packTraj y) (packTraj ybar)
      (packTraj (reverseSubst stepRes x y ybar)) :=
  (eq_reverseSubst_iff_isReverseAdjoint hc hdiff hunit ybar _).mp rfl

theorem packTraj_reverseSubst_eq_reverseAdjoint
    [Fintype S] [DecidableEq S]
    {stepRes : Fin (n + 1) → (X → ℝ) → (Fin (n + 1) → S → ℝ) → (S → ℝ)}
    {x : X → ℝ} {y : Fin (n + 1) → S → ℝ}
    (hc : IsCausalStep stepRes)
    (hdiff : ∀ k, DifferentiableAt ℝ (stepRes k x ∘ packTraj.symm) (packTraj y))
    (hunit : ∀ i, IsUnit (stepStateJac stepRes x y i i)) (ybar : Fin (n + 1) → S → ℝ) :
    packTraj (reverseSubst stepRes x y ybar) =
      reverseAdjoint (trajResidual stepRes) x (packTraj y) (packTraj ybar) :=
  (eq_reverseAdjoint_iff ((isUnit_stateJac_trajResidual_iff hc hdiff).mpr hunit)).mpr
    (isReverseAdjoint_packTraj_reverseSubst hc hdiff hunit ybar)

/-- Stepwise reverse-mode input VJP accumulation `x̄ = ∑ i, -(∂r_i/∂x)ᵀ λ_i`
(`\label{eq:xupdate}`, Eq. (305)). -/
noncomputable def reverseGradAccum [Fintype S] [DecidableEq X]
    (stepRes : Fin (n + 1) → (X → ℝ) → (Fin (n + 1) → S → ℝ) → (S → ℝ))
    (x : X → ℝ) (y lam : Fin (n + 1) → S → ℝ) : X → ℝ :=
  ∑ i : Fin (n + 1), -(stepInputJac stepRes x y i)ᵀ *ᵥ lam i

lemma reverseGradAccum_def [Fintype S] [DecidableEq X]
    (stepRes : Fin (n + 1) → (X → ℝ) → (Fin (n + 1) → S → ℝ) → (S → ℝ))
    (x : X → ℝ) (y lam : Fin (n + 1) → S → ℝ) :
    reverseGradAccum stepRes x y lam =
      ∑ i : Fin (n + 1), -(stepInputJac stepRes x y i)ᵀ *ᵥ lam i := rfl

@[simp, grind =] lemma reverseGradAccum_apply [Fintype S] [DecidableEq X]
    (stepRes : Fin (n + 1) → (X → ℝ) → (Fin (n + 1) → S → ℝ) → (S → ℝ))
    (x : X → ℝ) (y lam : Fin (n + 1) → S → ℝ) (k : X) :
    reverseGradAccum stepRes x y lam k =
      ∑ i : Fin (n + 1), (-(stepInputJac stepRes x y i)ᵀ *ᵥ lam i) k := by
  simp [reverseGradAccum_def, Finset.sum_apply]

@[simp] theorem reverseGradAccum_zero [Fintype S] [DecidableEq X]
    (stepRes : Fin (n + 1) → (X → ℝ) → (Fin (n + 1) → S → ℝ) → (S → ℝ))
    (x : X → ℝ) (y : Fin (n + 1) → S → ℝ) : reverseGradAccum stepRes x y 0 = 0 := by
  simp [reverseGradAccum_def]

theorem reverseGradAccum_eq_vjpInputGrad [Fintype S] [DecidableEq X]
    (stepRes : Fin (n + 1) → (X → ℝ) → (Fin (n + 1) → S → ℝ) → (S → ℝ))
    (x : X → ℝ) (y lam : Fin (n + 1) → S → ℝ) :
    reverseGradAccum stepRes x y lam =
      vjpInputGrad (trajResidual stepRes) x (packTraj y) (packTraj lam) := by
  ext k; rw [reverseGradAccum_apply, vjpInputGrad_apply]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.neg_apply,
    Matrix.transpose_apply, packTraj_apply, inputJac_trajResidual_apply, neg_mul,
    Finset.sum_neg_distrib]

/-- **Simultaneous Step-`i` VJP Scalarization Theorem** (Section 2.2.2, line 310). -/
theorem stepVjp_simultaneous_grad [Finite X] [Fintype S] [DecidableEq X] [DecidableEq S]
    {stepRes : Fin (n + 1) → (X → ℝ) → (Fin (n + 1) → S → ℝ) → (S → ℝ)}
    {x : X → ℝ} {y lam : Fin (n + 1) → S → ℝ} {i j : Fin (n + 1)}
    (hx : DifferentiableAt ℝ (fun x' ↦ stepRes i x' y) x)
    (hw : DifferentiableAt ℝ (fun w ↦ stepRes i x (Function.update y j w)) (y j)) :
    partialGradX (fun x' w ↦ stepRes i x' (Function.update y j w) ⬝ᵥ lam i) x (y j) =
        (stepInputJac stepRes x y i)ᵀ *ᵥ lam i ∧
      partialGradU (fun x' w ↦ stepRes i x' (Function.update y j w) ⬝ᵥ lam i) x (y j) =
        (stepStateJac stepRes x y i j)ᵀ *ᵥ lam i := by
  refine ⟨?_, ?_⟩
  · rw [partialGradX_def, stepInputJac_def]
    simpa [Function.update_eq_self] using coordGrad_dotProduct_const hx (lam i)
  · rw [partialGradU_def, stepStateJac_def]; exact coordGrad_dotProduct_const hw (lam i)

theorem fderiv_stepVjp_simultaneous [Fintype X] [Fintype S] [DecidableEq X] [DecidableEq S]
    {stepRes : Fin (n + 1) → (X → ℝ) → (Fin (n + 1) → S → ℝ) → (S → ℝ)}
    {x : X → ℝ} {y lam : Fin (n + 1) → S → ℝ} {i j : Fin (n + 1)}
    (hres : DifferentiableAt ℝ
      (fun p : (X → ℝ) × (S → ℝ) ↦ stepRes i p.1 (Function.update y j p.2)) (x, y j))
    (dx : X → ℝ) (dw : S → ℝ) :
    fderiv ℝ (fun p : (X → ℝ) × (S → ℝ) ↦
        stepRes i p.1 (Function.update y j p.2) ⬝ᵥ lam i) (x, y j) (dx, dw) =
      ((stepInputJac stepRes x y i)ᵀ *ᵥ lam i) ⬝ᵥ dx +
        ((stepStateJac stepRes x y i j)ᵀ *ᵥ lam i) ⬝ᵥ dw := by
  have hsum : (fun p : (X → ℝ) × (S → ℝ) ↦
      stepRes i p.1 (Function.update y j p.2) ⬝ᵥ lam i) =
      fun p ↦ ∑ s : S, lam i s * stepRes i p.1 (Function.update y j p.2) s := by
    ext p; simp [dotProduct, mul_comm]
  have hφ : DifferentiableAt ℝ
      (Function.uncurry fun x' w ↦ stepRes i x' (Function.update y j w) ⬝ᵥ lam i) (x, y j) := by
    change DifferentiableAt ℝ (fun p : (X → ℝ) × (S → ℝ) ↦
      stepRes i p.1 (Function.update y j p.2) ⬝ᵥ lam i) (x, y j)
    rw [hsum]
    exact DifferentiableAt.fun_sum fun s _ ↦ ((differentiableAt_pi.mp hres) s).const_mul (lam i s)
  have hx : DifferentiableAt ℝ (fun x' ↦ stepRes i x' y) x := by
    simpa [Function.update_eq_self] using DifferentiableAt.comp
      (g := fun p : (X → ℝ) × (S → ℝ) ↦ stepRes i p.1 (Function.update y j p.2))
      (f := fun x' ↦ (x', y j)) x hres (differentiableAt_id.prodMk (differentiableAt_const (y j)))
  have hw : DifferentiableAt ℝ (fun w ↦ stepRes i x (Function.update y j w)) (y j) :=
    DifferentiableAt.comp
      (g := fun p : (X → ℝ) × (S → ℝ) ↦ stepRes i p.1 (Function.update y j p.2))
      (f := fun w ↦ (x, w)) (y j) hres ((differentiableAt_const x).prodMk differentiableAt_id)
  obtain ⟨hgx, hgu⟩ := stepVjp_simultaneous_grad (lam := lam) hx hw
  change fderiv ℝ
      (Function.uncurry fun x' w ↦ stepRes i x' (Function.update y j w) ⬝ᵥ lam i)
      (x, y j) (dx, dw) = _
  rw [fderiv_uncurry_scalar hφ dx dw, hgx, hgu]

/-- **Composite Scalar Objective Adjoint Gradient Theorem** along an implicit ODE trajectory. -/
theorem coordGrad_objective_eq_add_reverseGradAccum
    [Finite X] [Fintype S] [DecidableEq X] [DecidableEq S]
    {ξ : (X → ℝ) → (Fin (n + 1) → S → ℝ) → ℝ}
    {stepRes : Fin (n + 1) → (X → ℝ) → (Fin (n + 1) → S → ℝ) → (S → ℝ)}
    {yMap : (X → ℝ) → (Fin (n + 1) → S → ℝ)} {x : X → ℝ} {lam : Fin (n + 1) → S → ℝ}
    (hc : IsCausalStep stepRes)
    (hr_ev : ∀ᶠ x' in 𝓝 x, ∀ i, stepRes i x' (yMap x') = 0)
    (hξ : DifferentiableAt ℝ (Function.uncurry ξ) (x, yMap x))
    (hr : ∀ i, DifferentiableAt ℝ (Function.uncurry (stepRes i)) (x, yMap x))
    (hy : DifferentiableAt ℝ yMap x)
    (hlam : ∀ i : Fin (n + 1),
      (stepStateJac stepRes x (yMap x) i i)ᵀ *ᵥ lam i =
        coordGrad (fun w ↦ ξ x (Function.update (yMap x) i w)) (yMap x i) -
          ∑ k ∈ Finset.Ioi i, (stepStateJac stepRes x (yMap x) k i)ᵀ *ᵥ lam k) :
    coordGrad (fun x' ↦ ξ x' (yMap x')) x =
      coordGrad (fun x' ↦ ξ x' (yMap x)) x + reverseGradAccum stepRes x (yMap x) lam := by
  cases nonempty_fintype X
  let ξFlat : (X → ℝ) → (Fin (n + 1) × S → ℝ) → ℝ := fun x' yFlat ↦ ξ x' (packTraj.symm yFlat)
  let ybar : Fin (n + 1) → S → ℝ :=
    fun i ↦ coordGrad (fun w ↦ ξ x (Function.update (yMap x) i w)) (yMap x i)
  have htraj_ev : ∀ᶠ x' in 𝓝 x, trajResidual stepRes x' (packTraj (yMap x')) = 0 :=
    hr_ev.mono fun x' hx' ↦ (trajResidual_packTraj_eq_zero_iff stepRes x' (yMap x')).mpr hx'
  have hξFlat : DifferentiableAt ℝ (Function.uncurry ξFlat) (x, packTraj (yMap x)) := by
    have hpair : DifferentiableAt ℝ
        (fun p : (X → ℝ) × (Fin (n + 1) × S → ℝ) ↦ (p.1, packTrajSymmCLM n S p.2))
        (x, packTraj (yMap x)) :=
      differentiableAt_fst.prodMk
        ((packTrajSymmCLM n S).differentiableAt.comp _ differentiableAt_snd)
    exact hξ.comp (x, packTraj (yMap x)) hpair
  have hstep_diff := differentiableAt_stepRes_comp_symm hr
  have hξ_slice : DifferentiableAt ℝ (fun yFlat ↦ ξ x (packTraj.symm yFlat))
      (packTraj (yMap x)) := by
    have hslice : DifferentiableAt ℝ (fun y' ↦ ξ x y') (yMap x) :=
      DifferentiableAt.comp (g := Function.uncurry ξ) (f := fun y' ↦ (x, y')) (yMap x) hξ
        ((differentiableAt_const x).prodMk differentiableAt_id)
    exact hslice.comp (packTraj (yMap x)) (packTrajSymmCLM n S).differentiableAt
  have hybar_eq : partialGradU ξFlat x (packTraj (yMap x)) = packTraj ybar := by
    ext ⟨i, s⟩
    rw [partialGradU_apply, packTraj_apply]
    dsimp only [ybar]
    rw [coordGrad_apply]
    exact (fderiv_comp_packTraj_update (φ := fun y' ↦ ξ x y') hξ_slice i s).symm
  have hrev : IsReverseAdjoint (trajResidual stepRes) x (packTraj (yMap x))
      (partialGradU ξFlat x (packTraj (yMap x))) (packTraj lam) := by
    rw [hybar_eq, isReverseAdjoint_trajResidual_iff hc hstep_diff]; exact hlam
  have hp : DifferentiableAt ℝ (packTraj ∘ yMap) x :=
    (packTrajCLM n S).differentiableAt.comp x hy
  have hobj := coordGrad_objective_eq_add_vjpInputGrad htraj_ev hξFlat
    (differentiableAt_trajResidual_of_stepRes hr) hp hrev
  have hgradX : partialGradX ξFlat x (packTraj (yMap x)) =
      coordGrad (fun x' ↦ ξ x' (yMap x)) x := by
    ext k; rw [partialGradX_apply, coordGrad_apply]; rfl
  have hobj_eq : coordGrad (fun x' ↦ ξFlat x' (packTraj (yMap x'))) x =
      coordGrad (fun x' ↦ ξ x' (yMap x')) x := by ext k; rw [coordGrad_apply, coordGrad_apply]; rfl
  rw [hobj_eq, hgradX, ← reverseGradAccum_eq_vjpInputGrad] at hobj
  exact hobj

end ReverseSubstitution

/-! ### 5. Concrete Nonlinear Implicit ODE Trajectory Witness -/

section Witness

/-- Concrete 2-step nonlinear implicit scalar ODE residual on `Fin 3 × Fin 1`:
`r₀(x, y) = y₀ - x₀` and `r_{i+1}(x, y) = y_{i+1} - y_i + y_{i+1}² - x₁` (`n = 2`). -/
def odeWitnessStepRes : Fin 3 → (Fin 2 → ℝ) → (Fin 3 → Fin 1 → ℝ) → (Fin 1 → ℝ) :=
  fun i x y _ ↦
    if _ : i.1 = 0 then y 0 0 - x 0
    else y i 0 - y ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ 0 + (y i 0) ^ 2 - x 1

lemma odeWitnessStepRes_def (i : Fin 3) (x : Fin 2 → ℝ) (y : Fin 3 → Fin 1 → ℝ) (s : Fin 1) :
    odeWitnessStepRes i x y s =
      if _ : i.1 = 0 then y 0 0 - x 0
      else y i 0 - y ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ 0 + (y i 0) ^ 2 - x 1 :=
  rfl

@[simp, grind =] lemma odeWitnessStepRes_apply_zero (x : Fin 2 → ℝ) (y : Fin 3 → Fin 1 → ℝ)
    (s : Fin 1) : odeWitnessStepRes 0 x y s = y 0 0 - x 0 := rfl

@[simp, grind =] lemma odeWitnessStepRes_apply_one (x : Fin 2 → ℝ) (y : Fin 3 → Fin 1 → ℝ)
    (s : Fin 1) : odeWitnessStepRes 1 x y s = y 1 0 - y 0 0 + (y 1 0) ^ 2 - x 1 := rfl

@[simp, grind =] lemma odeWitnessStepRes_apply_two (x : Fin 2 → ℝ) (y : Fin 3 → Fin 1 → ℝ)
    (s : Fin 1) : odeWitnessStepRes 2 x y s = y 2 0 - y 1 0 + (y 2 0) ^ 2 - x 1 := rfl

theorem hasMarkovOrder_odeWitnessStepRes : HasMarkovOrder 1 odeWitnessStepRes := by
  intro i x y₁ y₂ hEq; ext s
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, odeWitnessStepRes_apply_zero]
    rw [hEq 0 le_rfl (by decide)]
  · simp only [Fin.mk_one, Fin.isValue, odeWitnessStepRes_apply_one]
    rw [hEq 1 le_rfl (by decide), hEq 0 (by decide) (by decide)]
  · simp only [Fin.reduceFinMk, Fin.isValue, odeWitnessStepRes_apply_two]
    rw [hEq 2 le_rfl (by decide), hEq 1 (by decide) (by decide)]

theorem not_hasMarkovOrder_zero_odeWitnessStepRes : ¬ HasMarkovOrder 0 odeWitnessStepRes := by
  intro h
  have heq := congr_fun (h 1 0 0 (fun j _ ↦ if j = 0 then 1 else 0) fun j hj hle ↦ by
    fin_cases j <;> simp at hj hle ⊢; rfl) 0
  simp at heq

theorem isCausalStep_odeWitnessStepRes : IsCausalStep odeWitnessStepRes :=
  hasMarkovOrder_odeWitnessStepRes.isCausalStep

private def witnessInput : Fin 2 → ℝ := fun _ ↦ 1
private def witnessTraj : Fin 3 → Fin 1 → ℝ := fun _ _ ↦ 1
private def witnessXdot : Fin 2 → ℝ := fun _ ↦ 1
private def witnessYbar : Fin 3 → Fin 1 → ℝ := fun i _ ↦ if i = 2 then 9 else 0

private lemma odeWitness_diff_step (i : Fin 3) :
    DifferentiableAt ℝ (odeWitnessStepRes i witnessInput ∘ packTraj.symm)
      (packTraj witnessTraj) := by
  have hp : ∀ k : Fin 3, DifferentiableAt ℝ
      (fun yFlat : Fin 3 × Fin 1 → ℝ ↦ packTraj.symm yFlat k 0) (packTraj witnessTraj) :=
    fun k ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 × Fin 1 ↦ ℝ)
      (k, 0)).differentiableAt
  rw [differentiableAt_pi]; intro _; fin_cases i
  · exact (hp 0).sub_const _
  · exact (((hp 1).sub (hp 0)).add ((hp 1).pow 2)).sub_const _
  · exact (((hp 2).sub (hp 1)).add ((hp 2).pow 2)).sub_const _

private lemma odeWitness_stepInputJac_eq (j : Fin 2) :
    stepInputJac odeWitnessStepRes witnessInput witnessTraj 0 0 j = (if j = 0 then -1 else 0) ∧
      stepInputJac odeWitnessStepRes witnessInput witnessTraj 1 0 j = (if j = 1 then -1 else 0) ∧
      stepInputJac odeWitnessStepRes witnessInput witnessTraj 2 0 j =
        (if j = 1 then -1 else 0) := by
  have hp : ∀ k : Fin 2, HasFDerivAt (fun x' : Fin 2 → ℝ ↦ x' k)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) k) witnessInput := fun k ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) k).hasFDerivAt
  refine ⟨?_, ?_, ?_⟩
  · rw [stepInputJac_apply,
      show (fun x' ↦ odeWitnessStepRes 0 x' witnessTraj 0) = fun x' ↦ 1 - x' 0 from
        funext fun x' ↦ by simp [witnessTraj], fderiv_const_sub, (hp 0).fderiv]
    fin_cases j <;> norm_num [Pi.single_apply]
  · rw [stepInputJac_apply,
      show (fun x' ↦ odeWitnessStepRes 1 x' witnessTraj 0) = fun x' ↦ 1 - x' 1 from
        funext fun x' ↦ by simp [witnessTraj], fderiv_const_sub, (hp 1).fderiv]
    fin_cases j <;> norm_num [Pi.single_apply]
  · rw [stepInputJac_apply,
      show (fun x' ↦ odeWitnessStepRes 2 x' witnessTraj 0) = fun x' ↦ 1 - x' 1 from
        funext fun x' ↦ by simp [witnessTraj], fderiv_const_sub, (hp 1).fderiv]
    fin_cases j <;> norm_num [Pi.single_apply]

private lemma odeWitness_stepStateJac_vals :
    stepStateJac odeWitnessStepRes witnessInput witnessTraj 0 0 0 0 = 1 ∧
      stepStateJac odeWitnessStepRes witnessInput witnessTraj 1 0 0 0 = -1 ∧
      stepStateJac odeWitnessStepRes witnessInput witnessTraj 1 1 0 0 = 3 ∧
      stepStateJac odeWitnessStepRes witnessInput witnessTraj 2 0 0 0 = 0 ∧
      stepStateJac odeWitnessStepRes witnessInput witnessTraj 2 1 0 0 = -1 ∧
      stepStateJac odeWitnessStepRes witnessInput witnessTraj 2 2 0 0 = 3 := by
  have hp : ∀ w₀ : Fin 1 → ℝ, HasFDerivAt (fun w : Fin 1 → ℝ ↦ w 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)) w₀ := fun w₀ ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).hasFDerivAt
  have hdiag : ∀ i ∈ ({1, 2} : Finset (Fin 3)),
      stepStateJac odeWitnessStepRes witnessInput witnessTraj i i 0 0 = 3 := by
    intro i hi
    have hfun : (fun w ↦ odeWitnessStepRes i witnessInput (Function.update witnessTraj i w) 0) =
        fun w ↦ (w 0 - 1) + (w 0) ^ 2 - 1 := by
      ext w; fin_cases i <;> simp at hi <;> simp [witnessInput, witnessTraj]
    have hd :=
      (((hp (witnessTraj i)).sub_const 1).fun_add ((hp (witnessTraj i)).pow 2)).sub_const 1
    rw [stepStateJac_apply, hfun, hd.fderiv]; norm_num [witnessTraj, Pi.single_apply]
  have hsub : ∀ i ∈ ({1, 2} : Finset (Fin 3)), ∀ j : Fin 3, j.1 + 1 = i.1 →
      stepStateJac odeWitnessStepRes witnessInput witnessTraj i j 0 0 = -1 := by
    intro i hi j hj
    have hfun : (fun w ↦ odeWitnessStepRes i witnessInput (Function.update witnessTraj j w) 0) =
        fun w ↦ 1 - w 0 := by
      ext w
      fin_cases i <;> fin_cases j <;> simp at hi hj <;>
        simp [witnessInput, witnessTraj]
    rw [stepStateJac_apply, hfun, fderiv_const_sub, (hp (witnessTraj j)).fderiv]
    norm_num [Pi.single_apply]
  refine ⟨?_, hsub 1 (by simp) 0 rfl, hdiag 1 (by simp), ?_, hsub 2 (by simp) 1 rfl,
    hdiag 2 (by simp)⟩
  · rw [stepStateJac_apply,
      show (fun w ↦ odeWitnessStepRes 0 witnessInput (Function.update witnessTraj 0 w) 0) =
        fun w ↦ w 0 - 1 from funext fun w ↦ by simp [witnessInput],
      ((hp (witnessTraj 0)).sub_const 1).fderiv]
    norm_num [Pi.single_apply]
  · exact congr_fun (congr_fun (stepStateJac_eq_zero_of_markov hasMarkovOrder_odeWitnessStepRes
      witnessInput witnessTraj (i := 2) (j := 0) (Or.inr (by decide))) 0) 0

/-- Non-vacuity witness for discrete unsteady forward and reverse implicit AD on the 2-step
nonlinear ODE trajectory `odeWitnessStepRes`. -/
theorem exists_implicitUnsteadyWitness_fin3 :
    IsCausalStep odeWitnessStepRes ∧
      HasMarkovOrder 1 odeWitnessStepRes ∧
      trajResidual odeWitnessStepRes (fun _ ↦ 1) (packTraj fun _ _ ↦ 1) = 0 ∧
      IsUnit (stateJac (trajResidual odeWitnessStepRes) (fun _ ↦ 1) (packTraj fun _ _ ↦ 1)) ∧
      (stateJac (trajResidual odeWitnessStepRes) (fun _ ↦ 1)
        (packTraj fun _ _ ↦ 1)).det = 9 ∧
      forwardSubst odeWitnessStepRes (fun _ ↦ 1) (fun _ _ ↦ 1) (fun _ ↦ 1) 2 0 = 5 / 9 ∧
      reverseSubst odeWitnessStepRes (fun _ ↦ 1) (fun _ _ ↦ 1)
        (fun i _ ↦ if i = 2 then 9 else 0) 0 0 = 1 ∧
      reverseGradAccum odeWitnessStepRes (fun _ ↦ 1) (fun _ _ ↦ 1)
        (reverseSubst odeWitnessStepRes (fun _ ↦ 1) (fun _ _ ↦ 1)
          (fun i _ ↦ if i = 2 then 9 else 0)) 1 = 4 := by
  obtain ⟨hi00, hi10, hi20⟩ := odeWitness_stepInputJac_eq 0
  obtain ⟨hi01, hi11, hi21⟩ := odeWitness_stepInputJac_eq 1
  obtain ⟨hs00, hs10, hs11, hs20, hs21, hs22⟩ := odeWitness_stepStateJac_vals
  have hzero : trajResidual odeWitnessStepRes witnessInput (packTraj witnessTraj) = 0 := by
    rw [trajResidual_packTraj_eq_zero_iff]
    intro i; fin_cases i <;> ext s <;> simp [witnessInput, witnessTraj]
  have hunit_diag : ∀ i : Fin 3,
      IsUnit (stepStateJac odeWitnessStepRes witnessInput witnessTraj i i) := fun i ↦ by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    have h0 : (stepStateJac odeWitnessStepRes witnessInput witnessTraj 0 0).det ≠ 0 := by
      rw [Matrix.det_fin_one, hs00]; norm_num
    have h1 : (stepStateJac odeWitnessStepRes witnessInput witnessTraj 1 1).det ≠ 0 := by
      rw [Matrix.det_fin_one, hs11]; norm_num
    have h2 : (stepStateJac odeWitnessStepRes witnessInput witnessTraj 2 2).det ≠ 0 := by
      rw [Matrix.det_fin_one, hs22]; norm_num
    fin_cases i <;> [exact h0; exact h1; exact h2]
  have hunit := (isUnit_stateJac_trajResidual_iff isCausalStep_odeWitnessStepRes
    odeWitness_diff_step).mpr hunit_diag
  have hdet : (stateJac (trajResidual odeWitnessStepRes) witnessInput
      (packTraj witnessTraj)).det = 9 := by
    rw [det_stateJac_trajResidual_eq_prod isCausalStep_odeWitnessStepRes odeWitness_diff_step,
      Fin.prod_univ_three, Matrix.det_fin_one, Matrix.det_fin_one, Matrix.det_fin_one,
      hs00, hs11, hs22]; norm_num
  have hf0 : forwardSubst odeWitnessStepRes witnessInput witnessTraj witnessXdot 0 0 = 1 := by
    have h := congr_fun (forwardSubst_eq_sub_sum (hunit_diag 0) (xdot := witnessXdot)) 0
    have hIio : Finset.Iio (0 : Fin 3) = ∅ := by decide
    simp only [hIio, Finset.sum_empty, sub_zero, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
      Fin.sum_univ_two, Pi.neg_apply] at h
    rw [hs00, hi00, hi01, show witnessXdot 0 = 1 from rfl,
      show witnessXdot 1 = 1 from rfl] at h
    have h10 : ((1 : Fin 2) = 0) ↔ False := by decide
    simp only [h10, ↓reduceIte] at h
    linarith
  have hf1 : forwardSubst odeWitnessStepRes witnessInput witnessTraj witnessXdot 1 0 = 2 / 3 := by
    have h := congr_fun (forwardSubst_eq_sub_sum (hunit_diag 1) (xdot := witnessXdot)) 0
    have hIio : Finset.Iio (1 : Fin 3) = {0} := by decide
    simp only [hIio, Finset.sum_singleton, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
      Fin.sum_univ_two, Pi.sub_apply, Pi.neg_apply] at h
    rw [hs11, hs10, hi10, hi11, hf0, show witnessXdot 0 = 1 from rfl,
      show witnessXdot 1 = 1 from rfl] at h
    have h01 : ((0 : Fin 2) = 1) ↔ False := by decide
    simp only [h01, ↓reduceIte] at h
    linarith
  have hf2 : forwardSubst odeWitnessStepRes witnessInput witnessTraj witnessXdot 2 0 = 5 / 9 := by
    have h := congr_fun (forwardSubst_eq_sub_sum (hunit_diag 2) (xdot := witnessXdot)) 0
    have hIio : Finset.Iio (2 : Fin 3) = {0, 1} := by decide
    simp only [hIio, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1), Pi.add_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_one, Fin.sum_univ_two, Pi.sub_apply,
      Pi.neg_apply] at h
    rw [hs22, hs20, hs21, hi20, hi21, hf0, hf1, show witnessXdot 0 = 1 from rfl,
      show witnessXdot 1 = 1 from rfl] at h
    have h01 : ((0 : Fin 2) = 1) ↔ False := by decide
    simp only [h01, ↓reduceIte] at h
    linarith
  have hr2 : reverseSubst odeWitnessStepRes witnessInput witnessTraj witnessYbar 2 0 = 3 := by
    have h := congr_fun (reverseSubst_eq_sub_sum (hunit_diag 2) (ybar := witnessYbar)) 0
    have hIoi : Finset.Ioi (2 : Fin 3) = ∅ := by decide
    simp only [hIoi, Finset.sum_empty, sub_zero, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
      Matrix.transpose_apply] at h
    rw [hs22, show witnessYbar 2 0 = 9 from rfl] at h; linarith
  have hr1 : reverseSubst odeWitnessStepRes witnessInput witnessTraj witnessYbar 1 0 = 1 := by
    have h := congr_fun (reverseSubst_eq_sub_sum (hunit_diag 1) (ybar := witnessYbar)) 0
    have hIoi : Finset.Ioi (1 : Fin 3) = {2} := by decide
    simp only [hIoi, Finset.sum_singleton, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
      Matrix.transpose_apply, Pi.sub_apply] at h
    rw [hs11, hs21, hr2, show witnessYbar 1 0 = 0 from rfl] at h; linarith
  have hr0 : reverseSubst odeWitnessStepRes witnessInput witnessTraj witnessYbar 0 0 = 1 := by
    have h := congr_fun (reverseSubst_eq_sub_sum (hunit_diag 0) (ybar := witnessYbar)) 0
    have hIoi : Finset.Ioi (0 : Fin 3) = {1, 2} := by decide
    simp only [hIoi, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2), Pi.add_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.transpose_apply, Pi.sub_apply] at h
    rw [hs00, hs10, hs20, hr1, hr2, show witnessYbar 0 0 = 0 from rfl] at h; linarith
  have haccum : reverseGradAccum odeWitnessStepRes witnessInput witnessTraj
      (reverseSubst odeWitnessStepRes witnessInput witnessTraj witnessYbar) 1 = 4 := by
    rw [reverseGradAccum_apply, Fin.sum_univ_three]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.neg_apply,
      Matrix.transpose_apply]
    rw [hi01, hi11, hi21, hr0, hr1, hr2]; norm_num
  exact ⟨isCausalStep_odeWitnessStepRes, hasMarkovOrder_odeWitnessStepRes, hzero, hunit, hdet,
    hf2, hr0, haccum⟩

end Witness

end Papers.arxiv_2306_15243
