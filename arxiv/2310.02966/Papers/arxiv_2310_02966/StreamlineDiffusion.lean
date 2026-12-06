/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Teresa Chiri, Kenneth D Czuprynski,
   Ludmil T Zikatanov, "Weakly coupled systems of eikonal equations in path-planning problems"
   (arXiv metadata title: "Weakly coupled systems of eikonal equations for autonomous vehicles"),
   arXiv:2310.02966v2, https://arxiv.org/abs/2310.02966v2. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_02966.Model
public import PaperLib.NumericalAnalysis.FiniteElement.ConformingMesh.Basic
public import PaperLib.NumericalAnalysis.FiniteElement.ConformingMesh.BoundaryTrace
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.Gradient

/-!
# Streamline Diffusion Finite Element Formulation for Weakly Coupled Eikonal Systems

This module formalizes the artificial-viscosity regularization, gradient-norm Taylor
linearization, and streamline diffusion $P_1$ finite element weak forms for the weakly coupled
eikonal system (see `StreamlineWellPosedness.lean` for $P_1$ Hessian vanishing, conforming-mesh
Green integration by parts, coercivity, and unique solvability):

1. **Artificial viscosity & Taylor linearization**: `unitGradDir`, `norm_unitGradDir`,
   `taylor_linearization_norm`, classical artificial-viscosity PDE predicate
   `IsAugmentedClassicalSolution`, linearized convection-diffusion-reaction predicate
   `IsLinearizedClassicalSolution`, and links to `IsViscositySolution`.
2. **Streamline diffusion FEM spaces & stabilization tensors**: `Euc2`, `zeroOnSubsetSubmodule`,
   `affineTrialSpace`, `affineTrialEquiv`, stabilization parameter `streamlineNu`
   (`streamlineNu_pos`, `streamlineNu_le_one`), Petrov–Galerkin test functions `streamlineTest`,
   rank-one streamline tensor `streamlineTensor`, and symmetric positive-semidefinite stabilized
   diffusion tensor `stabilizedDiffTensor`.
3. **Weak forms and algebraic convection–streamline identity**: `streamlineRHS` ($l_k$),
   `couplingBilin` ($b_k$), `streamlineBilin` ($a_k$), and `convection_streamline_identity`.

## Main declarations

* `Papers.arxiv_2310_02966.unitGradDir`, `Papers.arxiv_2310_02966.norm_unitGradDir`,
  `Papers.arxiv_2310_02966.taylor_linearization_norm`,
  `Papers.arxiv_2310_02966.IsAugmentedClassicalSolution`,
  `Papers.arxiv_2310_02966.IsLinearizedClassicalSolution`.
* `Papers.arxiv_2310_02966.Euc2`, `Papers.arxiv_2310_02966.zeroOnSubsetSubmodule`,
  `Papers.arxiv_2310_02966.affineTrialSpace`, `Papers.arxiv_2310_02966.affineTrialEquiv`,
  `Papers.arxiv_2310_02966.streamlineNu`, `Papers.arxiv_2310_02966.streamlineNu_pos`,
  `Papers.arxiv_2310_02966.streamlineNu_le_one`, `Papers.arxiv_2310_02966.streamlineTest`,
  `Papers.arxiv_2310_02966.streamlineTensor`,
  `Papers.arxiv_2310_02966.isSymm_streamlineTensor`,
  `Papers.arxiv_2310_02966.dotProduct_streamlineTensor_mulVec`,
  `Papers.arxiv_2310_02966.stabilizedDiffTensor`,
  `Papers.arxiv_2310_02966.isSymm_stabilizedDiffTensor`,
  `Papers.arxiv_2310_02966.dotProduct_stabilizedDiffTensor_mulVec`,
  `Papers.arxiv_2310_02966.quadForm_stabilizedDiffTensor_ge`.
* `Papers.arxiv_2310_02966.streamlineRHS`, `Papers.arxiv_2310_02966.couplingBilin`,
  `Papers.arxiv_2310_02966.streamlineBilin`,
  `Papers.arxiv_2310_02966.convection_streamline_identity`.

## Source correspondence

Corresponds to Section IV (Eqs. (8)–(10)) and Subsection IV-A (Eqs. (11)–(16)) of
`arXiv:2310.02966v2`.
-/

public section

noncomputable section

namespace Papers.arxiv_2310_02966

open Bornology Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Gradient Matrix RealInnerProductSpace

/-! ### 1. Artificial Viscosity Regularization and Gradient-Norm Taylor Linearization -/

section ArtificialViscosityAndLinearization

/-- Unit gradient direction `‖p‖⁻¹ • p` (totalized to `0` at `p = 0`). -/
@[expose, nolint defsWithUnderscore]
def unitGradDir {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : E) : E :=
  ‖p‖⁻¹ • p

/-- Definitional unfolding of `unitGradDir`. -/
theorem unitGradDir_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : E) :
    unitGradDir p = ‖p‖⁻¹ • p := rfl

@[simp, grind =]
theorem unitGradDir_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    unitGradDir (0 : E) = 0 := by
  simp [unitGradDir]

/-- For any nonzero vector `p`, `unitGradDir p` has unit norm. -/
theorem norm_unitGradDir {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : E} (hp : p ≠ 0) :
    ‖unitGradDir p‖ = 1 := by
  rw [unitGradDir_def, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hp)]

/-- Pairing `unitGradDir p` with `p` recovers `‖p‖` for all `p` (including `p = 0`). -/
@[simp, grind =]
theorem inner_unitGradDir_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : E) :
    ⟪unitGradDir p, p⟫_ℝ = ‖p‖ := by
  by_cases hp : p = 0
  · subst hp; simp
  · rw [unitGradDir_def, real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hp), one_mul]

/-- Exact first-order Taylor expansion identity of the Euclidean norm at `p₀ ≠ 0`:
`‖p₀‖ + ⟪unitGradDir p₀, p - p₀⟫_ℝ = ⟪unitGradDir p₀, p⟫_ℝ`. -/
theorem taylor_linearization_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p₀ : E} (hp₀ : p₀ ≠ 0) (p : E) :
    ‖p₀‖ + ⟪unitGradDir p₀, p - p₀⟫_ℝ = ⟪unitGradDir p₀, p⟫_ℝ := by
  rw [inner_sub_right]
  nth_rw 2 [unitGradDir_def]
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hp₀), one_mul]
  ring

/-- Classical $C^2(\Omega)$ solution predicate for the artificial-viscosity regularized system
`-\varepsilon \Delta u_1 + \|\nabla u_1\| f_1 + \phi_1 u_1 = K_1 + \lambda R + \phi_1 u_2` and
`-\varepsilon \Delta u_2 + \|\nabla u_2\| f_2 + \phi_2 u_2 = K_2 + \phi_2 R + \phi_2 u_1`
on `Ω` subject to `SatisfiesEikonalBC G D R`. -/
@[expose, nolint defsWithUnderscore]
def IsAugmentedClassicalSolution {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (Ω G D : Set E) (eps : ℝ)
    (φ₁ φ₂ lam R K₁ K₂ f₁ f₂ : E → ℝ) (u₁ u₂ : E → ℝ) : Prop :=
  ContDiffOn ℝ 2 u₁ Ω ∧ ContDiffOn ℝ 2 u₂ Ω ∧
  (∀ x ∈ Ω, -eps * Δ u₁ x + ‖∇ u₁ x‖ * f₁ x + φ₁ x * u₁ x =
    K₁ x + lam x * R x + φ₁ x * u₂ x) ∧
  (∀ x ∈ Ω, -eps * Δ u₂ x + ‖∇ u₂ x‖ * f₂ x + φ₂ x * u₂ x =
    K₂ x + φ₂ x * R x + φ₂ x * u₁ x) ∧
  SatisfiesEikonalBC G D R (fun x ↦ (u₁ x, u₂ x))

/-- Definitional unfolding of `IsAugmentedClassicalSolution`. -/
theorem isAugmentedClassicalSolution_def {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (Ω G D : Set E) (eps : ℝ)
    (φ₁ φ₂ lam R K₁ K₂ f₁ f₂ : E → ℝ) (u₁ u₂ : E → ℝ) :
    IsAugmentedClassicalSolution Ω G D eps φ₁ φ₂ lam R K₁ K₂ f₁ f₂ u₁ u₂ =
      (ContDiffOn ℝ 2 u₁ Ω ∧ ContDiffOn ℝ 2 u₂ Ω ∧
      (∀ x ∈ Ω, -eps * Δ u₁ x + ‖∇ u₁ x‖ * f₁ x + φ₁ x * u₁ x =
        K₁ x + lam x * R x + φ₁ x * u₂ x) ∧
      (∀ x ∈ Ω, -eps * Δ u₂ x + ‖∇ u₂ x‖ * f₂ x + φ₂ x * u₂ x =
        K₂ x + φ₂ x * R x + φ₂ x * u₁ x) ∧
      SatisfiesEikonalBC G D R (fun x ↦ (u₁ x, u₂ x))) := rfl

/-- Classical $C^2(\Omega)$ solution predicate for the linearized convection-diffusion-reaction
system with frozen normalized gradient fields `β₁, β₂ : E → E`:
`-\varepsilon \Delta u_1 + \langle \beta_1, \nabla u_1 \rangle f_1 + \phi_1 u_1 =
  K_1 + \lambda R + \phi_1 u_2` and
`-\varepsilon \Delta u_2 + \langle \beta_2, \nabla u_2 \rangle f_2 + \phi_2 u_2 =
  K_2 + \phi_2 R + \phi_2 u_1`
on `Ω` subject to `SatisfiesEikonalBC G D R`. -/
@[expose, nolint defsWithUnderscore]
def IsLinearizedClassicalSolution {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (Ω G D : Set E) (eps : ℝ)
    (φ₁ φ₂ lam R K₁ K₂ f₁ f₂ : E → ℝ) (β₁ β₂ : E → E) (u₁ u₂ : E → ℝ) : Prop :=
  ContDiffOn ℝ 2 u₁ Ω ∧ ContDiffOn ℝ 2 u₂ Ω ∧
  (∀ x ∈ Ω, -eps * Δ u₁ x + ⟪β₁ x, ∇ u₁ x⟫_ℝ * f₁ x + φ₁ x * u₁ x =
    K₁ x + lam x * R x + φ₁ x * u₂ x) ∧
  (∀ x ∈ Ω, -eps * Δ u₂ x + ⟪β₂ x, ∇ u₂ x⟫_ℝ * f₂ x + φ₂ x * u₂ x =
    K₂ x + φ₂ x * R x + φ₂ x * u₁ x) ∧
  SatisfiesEikonalBC G D R (fun x ↦ (u₁ x, u₂ x))

/-- Definitional unfolding of `IsLinearizedClassicalSolution`. -/
theorem isLinearizedClassicalSolution_def {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (Ω G D : Set E) (eps : ℝ)
    (φ₁ φ₂ lam R K₁ K₂ f₁ f₂ : E → ℝ) (β₁ β₂ : E → E) (u₁ u₂ : E → ℝ) :
    IsLinearizedClassicalSolution Ω G D eps φ₁ φ₂ lam R K₁ K₂ f₁ f₂ β₁ β₂ u₁ u₂ =
      (ContDiffOn ℝ 2 u₁ Ω ∧ ContDiffOn ℝ 2 u₂ Ω ∧
      (∀ x ∈ Ω, -eps * Δ u₁ x + ⟪β₁ x, ∇ u₁ x⟫_ℝ * f₁ x + φ₁ x * u₁ x =
        K₁ x + lam x * R x + φ₁ x * u₂ x) ∧
      (∀ x ∈ Ω, -eps * Δ u₂ x + ⟪β₂ x, ∇ u₂ x⟫_ℝ * f₂ x + φ₂ x * u₂ x =
        K₂ x + φ₂ x * R x + φ₂ x * u₁ x) ∧
      SatisfiesEikonalBC G D R (fun x ↦ (u₁ x, u₂ x))) := rfl

/-- Fixed-point consistency of the Taylor linearization: `(u₁, u₂)` solves the nonlinear
artificial-viscosity system if and only if it solves the linearized system with frozen fields
`β_k = unitGradDir ∘ ∇u_k`. -/
theorem isAugmentedClassicalSolution_iff_linearized_unitGradDir {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (Ω G D : Set E) (eps : ℝ) (φ₁ φ₂ lam R K₁ K₂ f₁ f₂ : E → ℝ) (u₁ u₂ : E → ℝ) :
    IsAugmentedClassicalSolution Ω G D eps φ₁ φ₂ lam R K₁ K₂ f₁ f₂ u₁ u₂ ↔
      IsLinearizedClassicalSolution Ω G D eps φ₁ φ₂ lam R K₁ K₂ f₁ f₂
        (fun x ↦ unitGradDir (∇ u₁ x)) (fun x ↦ unitGradDir (∇ u₂ x)) u₁ u₂ := by
  simp only [isAugmentedClassicalSolution_def, isLinearizedClassicalSolution_def,
    inner_unitGradDir_self]

/-- At `eps = 0` on an open domain `Ω`, any classical solution of the augmented system is a
viscosity solution of the weakly coupled eikonal system. -/
theorem isViscositySolution_of_isAugmentedClassicalSolution_zero {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω G D : Set E} (hΩ : IsOpen Ω) {φ₁ φ₂ lam R K₁ K₂ f₁ f₂ u₁ u₂ : E → ℝ}
    (hsol : IsAugmentedClassicalSolution Ω G D 0 φ₁ φ₂ lam R K₁ K₂ f₁ f₂ u₁ u₂) :
    IsViscositySolution Ω φ₁ φ₂ lam R K₁ K₂ f₁ f₂ (fun x ↦ (u₁ x, u₂ x)) := by
  rcases hsol with ⟨hu₁, hu₂, heq₁, heq₂, _⟩
  refine isViscositySolution_of_classical hΩ (hu₁.differentiableOn (by norm_num))
    (hu₂.differentiableOn (by norm_num)) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · have h := heq₁ x hx
    simp only [neg_zero, zero_mul, zero_add] at h
    linarith
  · have h := heq₂ x hx
    simp only [neg_zero, zero_mul, zero_add] at h
    linarith

/-- At `eps = 0` on an open domain `Ω`, if `‖β_k x‖ ≤ 1` and `0 ≤ f_k x` on `Ω`, any classical
solution of the linearized system is a viscosity supersolution of the eikonal system. -/
theorem isViscositySupersolution_of_isLinearizedClassicalSolution_zero {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω G D : Set E} (hΩ : IsOpen Ω) {φ₁ φ₂ lam R K₁ K₂ f₁ f₂ : E → ℝ} {β₁ β₂ : E → E}
    {u₁ u₂ : E → ℝ}
    (hβ₁ : ∀ x ∈ Ω, ‖β₁ x‖ ≤ 1) (hβ₂ : ∀ x ∈ Ω, ‖β₂ x‖ ≤ 1)
    (hf₁ : ∀ x ∈ Ω, 0 ≤ f₁ x) (hf₂ : ∀ x ∈ Ω, 0 ≤ f₂ x)
    (hsol : IsLinearizedClassicalSolution Ω G D 0 φ₁ φ₂ lam R K₁ K₂ f₁ f₂ β₁ β₂ u₁ u₂) :
    IsViscositySupersolution Ω φ₁ φ₂ lam R K₁ K₂ f₁ f₂ (fun x ↦ (u₁ x, u₂ x)) := by
  rcases hsol with ⟨hu₁, hu₂, heq₁, heq₂, _⟩
  refine isViscositySupersolution_of_classical hΩ (hu₁.differentiableOn (by norm_num))
    (hu₂.differentiableOn (by norm_num)) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · have h := heq₁ x hx
    simp only [neg_zero, zero_mul, zero_add] at h
    have hin : ⟪β₁ x, ∇ u₁ x⟫_ℝ ≤ ‖∇ u₁ x‖ :=
      (real_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (hβ₁ x hx))
    nlinarith [hf₁ x hx]
  · have h := heq₂ x hx
    simp only [neg_zero, zero_mul, zero_add] at h
    have hin : ⟪β₂ x, ∇ u₂ x⟫_ℝ ≤ ‖∇ u₂ x‖ :=
      (real_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (hβ₂ x hx))
    nlinarith [hf₂ x hx]

end ArtificialViscosityAndLinearization

/-! ### 2. Streamline Diffusion Finite Element Spaces and Stabilization Tensors -/

section SpacesAndTensors

/-- Two-dimensional Euclidean state space `ℝ²` for the planar path-planning discretization. -/
@[nolint defsWithUnderscore]
abbrev Euc2 := EuclideanSpace ℝ (Fin 2)

/-- Conforming $P_1$ finite element subspace `V_{Γ; h}` of functions vanishing on `Γ : Set Euc2`.
-/
@[expose, nolint defsWithUnderscore]
def zeroOnSubsetSubmodule {Ω : Set Euc2}
    {mesh : Finset (Affine.Simplex ℝ Euc2 2)} {σ Q : ℝ}
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (Γ : Set Euc2) :
    Submodule ℝ (FiniteElement.ConformingScalarFE hmesh 1) where
  carrier := {v | ∀ x ∈ Γ, v x = 0}
  zero_mem' _ _ := rfl
  add_mem' h₁ h₂ x hx := by simp [h₁ x hx, h₂ x hx]
  smul_mem' r _ h x hx := by simp [h x hx]

/-- Definitional unfolding of `zeroOnSubsetSubmodule`. -/
theorem zeroOnSubsetSubmodule_def {Ω : Set Euc2} {mesh : Finset (Affine.Simplex ℝ Euc2 2)}
    {σ Q : ℝ} (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (Γ : Set Euc2) :
    (zeroOnSubsetSubmodule hmesh Γ : Set (FiniteElement.ConformingScalarFE hmesh 1)) =
      {v | ∀ x ∈ Γ, v x = 0} := rfl

@[simp, grind =]
theorem mem_zeroOnSubsetSubmodule_iff {Ω : Set Euc2} {mesh : Finset (Affine.Simplex ℝ Euc2 2)}
    {σ Q : ℝ} {hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q} {Γ : Set Euc2}
    {v : FiniteElement.ConformingScalarFE hmesh 1} :
    v ∈ zeroOnSubsetSubmodule hmesh Γ ↔ ∀ x ∈ Γ, v x = 0 := Iff.rfl

instance instCompleteSpaceZeroOnSubset {Ω : Set Euc2} {mesh : Finset (Affine.Simplex ℝ Euc2 2)}
    {σ Q : ℝ} (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (Γ : Set Euc2) :
    CompleteSpace (zeroOnSubsetSubmodule hmesh Γ) :=
  FiniteDimensional.completeSpace ℝ _

/-- Affine $P_1$ trial space `V_Γ(h) = g + V_{Γ; h}` of functions matching `g` on `Γ`. -/
@[expose, nolint defsWithUnderscore]
def affineTrialSpace {Ω : Set Euc2} {mesh : Finset (Affine.Simplex ℝ Euc2 2)} {σ Q : ℝ}
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (Γ : Set Euc2)
    (g : FiniteElement.ConformingScalarFE hmesh 1) :
    Set (FiniteElement.ConformingScalarFE hmesh 1) :=
  {u | u - g ∈ zeroOnSubsetSubmodule hmesh Γ}

/-- Definitional unfolding of `affineTrialSpace`. -/
theorem affineTrialSpace_def {Ω : Set Euc2} {mesh : Finset (Affine.Simplex ℝ Euc2 2)}
    {σ Q : ℝ} (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (Γ : Set Euc2)
    (g : FiniteElement.ConformingScalarFE hmesh 1) :
    affineTrialSpace hmesh Γ g = {u | u - g ∈ zeroOnSubsetSubmodule hmesh Γ} := rfl

@[simp, grind =]
theorem mem_affineTrialSpace_iff {Ω : Set Euc2} {mesh : Finset (Affine.Simplex ℝ Euc2 2)}
    {σ Q : ℝ} {hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q} {Γ : Set Euc2}
    {g u : FiniteElement.ConformingScalarFE hmesh 1} :
    u ∈ affineTrialSpace hmesh Γ g ↔ u - g ∈ zeroOnSubsetSubmodule hmesh Γ := Iff.rfl

/-- Membership in `affineTrialSpace hmesh Γ g` is pointwise equality with `g` on `Γ`. -/
theorem mem_affineTrialSpace_iff_eqOn {Ω : Set Euc2} {mesh : Finset (Affine.Simplex ℝ Euc2 2)}
    {σ Q : ℝ} {hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q} {Γ : Set Euc2}
    {g u : FiniteElement.ConformingScalarFE hmesh 1} :
    u ∈ affineTrialSpace hmesh Γ g ↔ ∀ x ∈ Γ, u x = g x := by
  simp [sub_eq_zero]

/-- Membership in `affineTrialSpace hmesh Γ g` as a coset `g + v` with `v ∈ V_{Γ; h}`. -/
theorem mem_affineTrialSpace_iff_exists {Ω : Set Euc2}
    {mesh : Finset (Affine.Simplex ℝ Euc2 2)} {σ Q : ℝ}
    {hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q} {Γ : Set Euc2}
    {g u : FiniteElement.ConformingScalarFE hmesh 1} :
    u ∈ affineTrialSpace hmesh Γ g ↔ ∃ v ∈ zeroOnSubsetSubmodule hmesh Γ, u = g + v := by
  refine ⟨fun hu ↦ ⟨u - g, hu, (add_sub_cancel g u).symm⟩, ?_⟩
  rintro ⟨v, hv, rfl⟩
  simpa using hv

/-- Canonical affine shift equivalence `V_{Γ; h} ≃ V_Γ(h)` mapping `v ↦ g + v`. -/
@[expose, nolint defsWithUnderscore]
def affineTrialEquiv {Ω : Set Euc2} {mesh : Finset (Affine.Simplex ℝ Euc2 2)} {σ Q : ℝ}
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (Γ : Set Euc2)
    (g : FiniteElement.ConformingScalarFE hmesh 1) :
    zeroOnSubsetSubmodule hmesh Γ ≃ affineTrialSpace hmesh Γ g where
  toFun v := ⟨g + v.1, by simp [v.2]⟩
  invFun u := ⟨u.1 - g, u.2⟩
  left_inv v := Subtype.ext (add_sub_cancel_left g v.1)
  right_inv u := Subtype.ext (add_sub_cancel g u.1)

@[simp, grind =]
theorem affineTrialEquiv_apply {Ω : Set Euc2} {mesh : Finset (Affine.Simplex ℝ Euc2 2)}
    {σ Q : ℝ} (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (Γ : Set Euc2)
    (g : FiniteElement.ConformingScalarFE hmesh 1) (v : zeroOnSubsetSubmodule hmesh Γ) :
    (affineTrialEquiv hmesh Γ g v : FiniteElement.ConformingScalarFE hmesh 1) = g + v.1 := rfl

@[simp, grind =]
theorem affineTrialEquiv_symm_apply {Ω : Set Euc2} {mesh : Finset (Affine.Simplex ℝ Euc2 2)}
    {σ Q : ℝ} (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (Γ : Set Euc2)
    (g : FiniteElement.ConformingScalarFE hmesh 1) (u : affineTrialSpace hmesh Γ g) :
    ((affineTrialEquiv hmesh Γ g).symm u : FiniteElement.ConformingScalarFE hmesh 1) =
      u.1 - g := rfl

/-- Streamline diffusion scaling weight `ν(β) = (‖β‖² + 1)^(-1/2)`. -/
@[expose, nolint defsWithUnderscore]
def streamlineNu (β : Euc2) : ℝ :=
  (‖β‖ ^ 2 + 1) ^ (-(1 / 2 : ℝ))

/-- Definitional unfolding of `streamlineNu`. -/
theorem streamlineNu_def (β : Euc2) :
    streamlineNu β = (‖β‖ ^ 2 + 1) ^ (-(1 / 2 : ℝ)) := rfl

/-- `streamlineNu β` is strictly positive for all `β : Euc2`. -/
theorem streamlineNu_pos (β : Euc2) : 0 < streamlineNu β := by
  rw [streamlineNu_def]
  exact Real.rpow_pos_of_pos (by positivity) _

/-- `streamlineNu β` is at most `1` for all `β : Euc2`. -/
theorem streamlineNu_le_one (β : Euc2) : streamlineNu β ≤ 1 := by
  rw [streamlineNu_def]
  exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg ‖β‖]) (by norm_num)

/-- Inverse square-root representation `streamlineNu β = (√(‖β‖² + 1))⁻¹`. -/
theorem streamlineNu_eq_inv_sqrt (β : Euc2) :
    streamlineNu β = (Real.sqrt (‖β‖ ^ 2 + 1))⁻¹ := by
  rw [streamlineNu_def, Real.rpow_neg (by positivity), Real.sqrt_eq_rpow]

/-- Uniform streamline velocity product bound `‖β‖ * streamlineNu β ≤ 1`. -/
theorem norm_mul_streamlineNu_le_one (β : Euc2) : ‖β‖ * streamlineNu β ≤ 1 := by
  rw [streamlineNu_eq_inv_sqrt, ← div_eq_mul_inv, div_le_one (Real.sqrt_pos.mpr (by positivity))]
  calc ‖β‖ = Real.sqrt (‖β‖ ^ 2) := (Real.sqrt_sq (norm_nonneg β)).symm
    _ ≤ Real.sqrt (‖β‖ ^ 2 + 1) := Real.sqrt_le_sqrt (by linarith)

/-- Petrov–Galerkin streamline diffusion test function
`v(x) + θ * h * streamlineNu (β x) * ⟪β x, v.grad x⟫_ℝ`. -/
@[expose, nolint defsWithUnderscore]
def streamlineTest {Ω : Set Euc2} {mesh : Finset (Affine.Simplex ℝ Euc2 2)} {σ Q : ℝ}
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (h θ : ℝ) (β : Euc2 → Euc2)
    (v : FiniteElement.ConformingScalarFE hmesh 1) (x : Euc2) : ℝ :=
  v x + θ * h * streamlineNu (β x) * ⟪β x, v.grad x⟫_ℝ

/-- Definitional unfolding of `streamlineTest`. -/
theorem streamlineTest_def {Ω : Set Euc2} {mesh : Finset (Affine.Simplex ℝ Euc2 2)} {σ Q : ℝ}
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (h θ : ℝ) (β : Euc2 → Euc2)
    (v : FiniteElement.ConformingScalarFE hmesh 1) (x : Euc2) :
    streamlineTest hmesh h θ β v x =
      v x + θ * h * streamlineNu (β x) * ⟪β x, v.grad x⟫_ℝ := rfl

@[simp, grind =]
theorem streamlineTest_zero {Ω : Set Euc2} {mesh : Finset (Affine.Simplex ℝ Euc2 2)} {σ Q : ℝ}
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (h θ : ℝ) (β : Euc2 → Euc2)
    (x : Euc2) :
    streamlineTest hmesh h θ β 0 x = 0 := by
  have hg : (0 : FiniteElement.ConformingScalarFE hmesh 1).grad x = 0 := by
    rw [← FiniteElement.ConformingFE.gradLM_apply, map_zero, Pi.zero_apply]
  simp [streamlineTest_def, hg]

@[simp, grind =]
theorem streamlineTest_add {Ω : Set Euc2} {mesh : Finset (Affine.Simplex ℝ Euc2 2)} {σ Q : ℝ}
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (h θ : ℝ) (β : Euc2 → Euc2)
    (v₁ v₂ : FiniteElement.ConformingScalarFE hmesh 1) (x : Euc2) :
    streamlineTest hmesh h θ β (v₁ + v₂) x =
      streamlineTest hmesh h θ β v₁ x + streamlineTest hmesh h θ β v₂ x := by
  have hg : (v₁ + v₂).grad x = v₁.grad x + v₂.grad x := by
    change (FiniteElement.ConformingFE.gradLM (v₁ + v₂)) x = _
    rw [map_add, Pi.add_apply]
    rfl
  simp only [streamlineTest_def, FiniteElement.ConformingFE.coe_add, Pi.add_apply, hg,
    inner_add_right]
  ring

@[simp, grind =]
theorem streamlineTest_smul {Ω : Set Euc2} {mesh : Finset (Affine.Simplex ℝ Euc2 2)} {σ Q : ℝ}
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (h θ : ℝ) (β : Euc2 → Euc2)
    (r : ℝ) (v : FiniteElement.ConformingScalarFE hmesh 1) (x : Euc2) :
    streamlineTest hmesh h θ β (r • v) x = r * streamlineTest hmesh h θ β v x := by
  have hg : (r • v).grad x = r • v.grad x := by
    change (FiniteElement.ConformingFE.gradLM (r • v)) x = _
    rw [map_smul, Pi.smul_apply]
    rfl
  simp only [streamlineTest_def, FiniteElement.ConformingFE.coe_smul, Pi.smul_apply, smul_eq_mul,
    hg, real_inner_smul_right]
  ring

/-- Rank-one streamline diffusion tensor `B_k(x) = f(x) β(x) ⊗ β(x)`. -/
@[expose, nolint defsWithUnderscore]
def streamlineTensor (β : Euc2 → Euc2) (f : Euc2 → ℝ) (x : Euc2) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ (β x).ofLp i * (β x).ofLp j * f x

/-- Definitional unfolding of `streamlineTensor`. -/
theorem streamlineTensor_def (β : Euc2 → Euc2) (f : Euc2 → ℝ) (x : Euc2) :
    streamlineTensor β f x = Matrix.of fun i j ↦ (β x).ofLp i * (β x).ofLp j * f x := rfl

@[simp, grind =]
theorem streamlineTensor_apply (β : Euc2 → Euc2) (f : Euc2 → ℝ) (x : Euc2) (i j : Fin 2) :
    streamlineTensor β f x i j = (β x).ofLp i * (β x).ofLp j * f x := rfl

/-- `streamlineTensor β f x` is symmetric. -/
theorem isSymm_streamlineTensor (β : Euc2 → Euc2) (f : Euc2 → ℝ) (x : Euc2) :
    (streamlineTensor β f x).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, streamlineTensor_apply]
  ring

/-- Quadratic pairing identity `u ⬝ᵥ B_k(x) v = (⟪β x, u⟫_ℝ * f x) * ⟪β x, v⟫_ℝ`. -/
theorem dotProduct_streamlineTensor_mulVec (β : Euc2 → Euc2) (f : Euc2 → ℝ) (x : Euc2)
    (u v : Euc2) :
    u.ofLp ⬝ᵥ (streamlineTensor β f x).mulVec v.ofLp =
      (⟪β x, u⟫_ℝ * f x) * ⟪β x, v⟫_ℝ := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, streamlineTensor_apply,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  ring

/-- Stabilized diffusion tensor `K_k(x) = ε I + θ h ν(β(x)) B_k(x)`. -/
@[expose, nolint defsWithUnderscore]
def stabilizedDiffTensor (eps h θ : ℝ) (β : Euc2 → Euc2) (f : Euc2 → ℝ) (x : Euc2) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  eps • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
    (θ * h * streamlineNu (β x)) • streamlineTensor β f x

/-- Definitional unfolding of `stabilizedDiffTensor`. -/
theorem stabilizedDiffTensor_def (eps h θ : ℝ) (β : Euc2 → Euc2) (f : Euc2 → ℝ) (x : Euc2) :
    stabilizedDiffTensor eps h θ β f x =
      eps • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        (θ * h * streamlineNu (β x)) • streamlineTensor β f x := rfl

/-- `stabilizedDiffTensor eps h θ β f x` is symmetric. -/
theorem isSymm_stabilizedDiffTensor (eps h θ : ℝ) (β : Euc2 → Euc2) (f : Euc2 → ℝ) (x : Euc2) :
    (stabilizedDiffTensor eps h θ β f x).IsSymm :=
  Matrix.IsSymm.add (Matrix.isSymm_one.smul eps)
    ((isSymm_streamlineTensor β f x).smul (θ * h * streamlineNu (β x)))

/-- Bilinear pairing identity for `stabilizedDiffTensor`:
`u ⬝ᵥ K_k(x) v = ε ⟪u, v⟫_ℝ + θ h ν(β(x)) (⟪β x, u⟫_ℝ * f x) ⟪β x, v⟫_ℝ`. -/
theorem dotProduct_stabilizedDiffTensor_mulVec (eps h θ : ℝ) (β : Euc2 → Euc2)
    (f : Euc2 → ℝ) (x : Euc2) (u v : Euc2) :
    u.ofLp ⬝ᵥ (stabilizedDiffTensor eps h θ β f x).mulVec v.ofLp =
      eps * ⟪u, v⟫_ℝ + (θ * h * streamlineNu (β x)) * ((⟪β x, u⟫_ℝ * f x) * ⟪β x, v⟫_ℝ) := by
  rw [stabilizedDiffTensor_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul,
    dotProduct_streamlineTensor_mulVec]
  have hdot : u.ofLp ⬝ᵥ v.ofLp = ⟪u, v⟫_ℝ := by
    simp only [dotProduct, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two]
    ring
  rw [hdot, smul_eq_mul, smul_eq_mul]

/-- Ellipticity lower bound `ε ‖u‖² ≤ u ⬝ᵥ K_k(x) u` whenever `0 ≤ θ`, `0 ≤ h`, and `0 ≤ f x`.
-/
theorem quadForm_stabilizedDiffTensor_ge {eps h θ : ℝ} (hθ : 0 ≤ θ) (hh : 0 ≤ h)
    {β : Euc2 → Euc2} {f : Euc2 → ℝ} {x : Euc2} (hf : 0 ≤ f x) (u : Euc2) :
    eps * ‖u‖ ^ 2 ≤ u.ofLp ⬝ᵥ (stabilizedDiffTensor eps h θ β f x).mulVec u.ofLp := by
  rw [dotProduct_stabilizedDiffTensor_mulVec, real_inner_self_eq_norm_sq]
  have hnu : 0 ≤ streamlineNu (β x) := (streamlineNu_pos (β x)).le
  have hst : 0 ≤ (θ * h * streamlineNu (β x)) * ((⟪β x, u⟫_ℝ * f x) * ⟪β x, u⟫_ℝ) := by
    have hsq : (⟪β x, u⟫_ℝ * f x) * ⟪β x, u⟫_ℝ = f x * ⟪β x, u⟫_ℝ ^ 2 := by ring
    rw [hsq]
    positivity
  linarith

end SpacesAndTensors

/-! ### 3. Weak Forms, Algebraic & Green IBP Identities, and Discrete Solvability -/

section WeakFormsAndWellPosedness

lemma exists_bound_scalarVal {Ω : Set Euc2} {mesh : Finset (Affine.Simplex ℝ Euc2 2)}
    {σ Q : ℝ} (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q)
    (v : FiniteElement.ConformingScalarFE hmesh 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : Euc2, ‖v x‖ ≤ M := by
  obtain ⟨M, hM⟩ := hmesh.isCompact_closure.exists_bound_of_continuousOn v.continuousOn_closure
  refine ⟨max M 0, le_max_right _ _, fun x ↦ ?_⟩
  by_cases hx : x ∈ closure Ω
  · exact (hM x hx).trans (le_max_left _ _)
  · rw [v.apply_eq_zero_of_notMem_closure hx, norm_zero]
    exact le_max_right _ _

lemma exists_bound_scalarGrad {Ω : Set Euc2} {mesh : Finset (Affine.Simplex ℝ Euc2 2)}
    {σ Q : ℝ} (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q)
    (v : FiniteElement.ConformingScalarFE hmesh 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : Euc2, ‖v.grad x‖ ≤ M := by
  have hbound : ∀ T : {S // S ∈ mesh}, ∃ M : ℝ, 0 ≤ M ∧
      ∀ x ∈ T.1.closedInterior,
        ‖gradient (FiniteElement.localPolyRep T.2
          (FiniteElement.ConformingFE.toSubmoduleLM v) : Euc2 → ℝ) x‖ ≤ M := by
    intro T
    have hcont : Continuous (gradient (FiniteElement.localPolyRep T.2
        (FiniteElement.ConformingFE.toSubmoduleLM v) : Euc2 → ℝ)) :=
      (InnerProductSpace.toDual ℝ Euc2).symm.continuous.comp
        (FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
          (FiniteElement.localPolyRep T.2
            (FiniteElement.ConformingFE.toSubmoduleLM v)).2).2
    obtain ⟨M, hM⟩ := (FiniteElement.isCompact_closedInterior T.1).exists_bound_of_continuousOn
      hcont.continuousOn
    exact ⟨max M 0, le_max_right _ _, fun x hx ↦ (hM x hx).trans (le_max_left _ _)⟩
  choose M hM_nn hM using hbound
  refine ⟨∑ T ∈ mesh.attach, M T, Finset.sum_nonneg fun T _ ↦ hM_nn T, fun x ↦ ?_⟩
  have hgrad_def : v.grad x = ∑ T ∈ mesh.attach,
      (interior T.1.closedInterior).indicator
        (gradient (FiniteElement.localPolyRep T.2
          (FiniteElement.ConformingFE.toSubmoduleLM v) : Euc2 → ℝ)) x := rfl
  rw [hgrad_def]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun T _ ↦ ?_)
  by_cases hx : x ∈ interior T.1.closedInterior
  · rw [Set.indicator_of_mem hx]
    exact hM T x (interior_subset hx)
  · rw [Set.indicator_of_notMem hx, norm_zero]
    exact hM_nn T

lemma aestronglyMeasurable_scalarGrad {Ω : Set Euc2}
    {mesh : Finset (Affine.Simplex ℝ Euc2 2)} {σ Q : ℝ}
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q)
    (v : FiniteElement.ConformingScalarFE hmesh 1) :
    AEStronglyMeasurable v.grad (volume.restrict Ω) :=
  (FiniteElement.memLp_piecewiseGrad hmesh
    (FiniteElement.ConformingFE.toSubmoduleLM v)).aestronglyMeasurable

lemma aestronglyMeasurable_streamlineNu :
    Continuous (fun z : Euc2 ↦ streamlineNu z) :=
  ((continuous_norm.pow 2).add continuous_const).rpow_const fun z ↦
    Or.inl (by simp only [Pi.add_apply, Pi.pow_apply]; positivity)

lemma abs_streamlineNu_mul_inner_le (β g : Euc2) :
    |streamlineNu β * ⟪β, g⟫_ℝ| ≤ ‖g‖ := by
  rw [abs_mul, abs_of_pos (streamlineNu_pos β)]
  calc streamlineNu β * |⟪β, g⟫_ℝ|
      ≤ streamlineNu β * (‖β‖ * ‖g‖) :=
        mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (streamlineNu_pos β).le
    _ = (‖β‖ * streamlineNu β) * ‖g‖ := by ring
    _ ≤ 1 * ‖g‖ := mul_le_mul_of_nonneg_right (norm_mul_streamlineNu_le_one β) (norm_nonneg _)
    _ = ‖g‖ := one_mul _

lemma integrableOn_mul_streamlineTest {Ω : Set Euc2}
    {mesh : Finset (Affine.Simplex ℝ Euc2 2)} {σ Q : ℝ}
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (h θ : ℝ)
    {β : Euc2 → Euc2} (hβ : AEStronglyMeasurable β (volume.restrict Ω))
    {g : Euc2 → ℝ} (hg : IntegrableOn g Ω volume)
    (v : FiniteElement.ConformingScalarFE hmesh 1) :
    IntegrableOn (fun x ↦ g x * streamlineTest hmesh h θ β v x) Ω volume := by
  obtain ⟨Mv, hMv_nn, hMv⟩ := exists_bound_scalarVal hmesh v
  obtain ⟨Mg, hMg_nn, hMg⟩ := exists_bound_scalarGrad hmesh v
  have hv_aes : AEStronglyMeasurable (v : Euc2 → ℝ) (volume.restrict Ω) :=
    (v.continuousOn_closure.mono subset_closure).aestronglyMeasurable hmesh.isOpen.measurableSet
  have hst_aes : AEStronglyMeasurable (streamlineTest hmesh h θ β v) (volume.restrict Ω) :=
    hv_aes.add <| (aestronglyMeasurable_const.mul
      (aestronglyMeasurable_streamlineNu.comp_aestronglyMeasurable hβ)).mul
      (hβ.inner (aestronglyMeasurable_scalarGrad hmesh v))
  refine (hg.norm.const_mul (Mv + |θ * h| * Mg)).mono
    (hg.aestronglyMeasurable.mul hst_aes) (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_abs,
    abs_of_nonneg (add_nonneg hMv_nn (mul_nonneg (abs_nonneg _) hMg_nn)),
    mul_comm (Mv + _), streamlineTest_def]
  have hterm : |θ * h * streamlineNu (β x) * ⟪β x, v.grad x⟫_ℝ| ≤ |θ * h| * Mg := by
    rw [mul_assoc (θ * h), abs_mul]
    exact mul_le_mul_of_nonneg_left
      ((abs_streamlineNu_mul_inner_le (β x) (v.grad x)).trans (hMg x)) (abs_nonneg _)
  exact mul_le_mul_of_nonneg_left
    ((abs_add_le _ _).trans (add_le_add (Real.norm_eq_abs (v x) ▸ hMv x) hterm))
    (abs_nonneg (g x))

lemma integrableOn_streamlineTensor_term {Ω : Set Euc2}
    {mesh : Finset (Affine.Simplex ℝ Euc2 2)} {σ Q : ℝ}
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (h θ : ℝ)
    {β : Euc2 → Euc2} (hβ : AEStronglyMeasurable β (volume.restrict Ω))
    {f : Euc2 → ℝ} (hf : AEStronglyMeasurable f (volume.restrict Ω))
    (hβf : IntegrableOn (fun x ↦ ‖β x‖ * |f x|) Ω volume)
    (u v : FiniteElement.ConformingScalarFE hmesh 1) :
    IntegrableOn (fun x ↦ (θ * h * streamlineNu (β x)) *
      ((u.grad x).ofLp ⬝ᵥ (streamlineTensor β f x).mulVec (v.grad x).ofLp)) Ω volume := by
  obtain ⟨Mu, _, hMu⟩ := exists_bound_scalarGrad hmesh u
  obtain ⟨Mv, _, hMv⟩ := exists_bound_scalarGrad hmesh v
  have haes : AEStronglyMeasurable (fun x ↦ (θ * h * streamlineNu (β x)) *
      ((u.grad x).ofLp ⬝ᵥ (streamlineTensor β f x).mulVec (v.grad x).ofLp))
      (volume.restrict Ω) := by
    simp_rw [dotProduct_streamlineTensor_mulVec]
    exact (aestronglyMeasurable_const.mul
      (aestronglyMeasurable_streamlineNu.comp_aestronglyMeasurable hβ)).mul
      (((hβ.inner (aestronglyMeasurable_scalarGrad hmesh u)).mul hf).mul
        (hβ.inner (aestronglyMeasurable_scalarGrad hmesh v)))
  refine (hβf.const_mul (|θ * h| * Mu * Mv)).mono haes (.of_forall fun x ↦ ?_)
  rw [dotProduct_streamlineTensor_mulVec, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (by positivity) (mul_nonneg (norm_nonneg _) (abs_nonneg _)))]
  have h1 : |streamlineNu (β x) * ⟪β x, u.grad x⟫_ℝ| ≤ Mu :=
    (abs_streamlineNu_mul_inner_le (β x) (u.grad x)).trans (hMu x)
  have h2 : |⟪β x, v.grad x⟫_ℝ| ≤ ‖β x‖ * Mv :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hMv x) (norm_nonneg _))
  calc |(θ * h * streamlineNu (β x)) * ((⟪β x, u.grad x⟫_ℝ * f x) * ⟪β x, v.grad x⟫_ℝ)|
      = |θ * h| * |streamlineNu (β x) * ⟪β x, u.grad x⟫_ℝ| * |f x| * |⟪β x, v.grad x⟫_ℝ| := by
        simp only [abs_mul]; ring
    _ ≤ |θ * h| * Mu * |f x| * (‖β x‖ * Mv) := by gcongr
    _ = |θ * h| * Mu * Mv * (‖β x‖ * |f x|) := by ring

lemma integrableOn_convection_term {Ω : Set Euc2}
    {mesh : Finset (Affine.Simplex ℝ Euc2 2)} {σ Q : ℝ}
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q)
    {β : Euc2 → Euc2} (hβ : AEStronglyMeasurable β (volume.restrict Ω))
    {f : Euc2 → ℝ} (hf : AEStronglyMeasurable f (volume.restrict Ω))
    (hβf : IntegrableOn (fun x ↦ ‖β x‖ * |f x|) Ω volume)
    (u v : FiniteElement.ConformingScalarFE hmesh 1) :
    IntegrableOn (fun x ↦ ⟪β x, u.grad x⟫_ℝ * f x * v x) Ω volume := by
  obtain ⟨Mu, hMu_nn, hMu⟩ := exists_bound_scalarGrad hmesh u
  obtain ⟨Mv, hMv_nn, hMv⟩ := exists_bound_scalarVal hmesh v
  have hv_aes : AEStronglyMeasurable (v : Euc2 → ℝ) (volume.restrict Ω) :=
    (v.continuousOn_closure.mono subset_closure).aestronglyMeasurable hmesh.isOpen.measurableSet
  have haes : AEStronglyMeasurable (fun x ↦ ⟪β x, u.grad x⟫_ℝ * f x * v x)
      (volume.restrict Ω) :=
    ((hβ.inner (aestronglyMeasurable_scalarGrad hmesh u)).mul hf).mul hv_aes
  refine (hβf.const_mul (Mu * Mv)).mono haes (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (mul_nonneg hMu_nn hMv_nn)
      (mul_nonneg (norm_nonneg _) (abs_nonneg _))), abs_mul, abs_mul]
  calc |⟪β x, u.grad x⟫_ℝ| * |f x| * |v x|
      ≤ (‖β x‖ * Mu) * |f x| * Mv := by
        gcongr
        · exact (abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_left (hMu x) (norm_nonneg _))
        · exact Real.norm_eq_abs (v x) ▸ hMv x
    _ = Mu * Mv * (‖β x‖ * |f x|) := by ring

lemma integrableOn_stabilizedDiffTensor_term {Ω : Set Euc2}
    {mesh : Finset (Affine.Simplex ℝ Euc2 2)} {σ Q : ℝ}
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (eps h θ : ℝ)
    {β : Euc2 → Euc2} (hβ : AEStronglyMeasurable β (volume.restrict Ω))
    {f : Euc2 → ℝ} (hf : AEStronglyMeasurable f (volume.restrict Ω))
    (hβf : IntegrableOn (fun x ↦ ‖β x‖ * |f x|) Ω volume)
    (u v : FiniteElement.ConformingScalarFE hmesh 1) :
    IntegrableOn (fun x ↦ (u.grad x).ofLp ⬝ᵥ
      (stabilizedDiffTensor eps h θ β f x).mulVec (v.grad x).ofLp) Ω volume := by
  simp_rw [dotProduct_stabilizedDiffTensor_mulVec, ← dotProduct_streamlineTensor_mulVec]
  have hdiff : IntegrableOn (fun x ↦ eps * ⟪u.grad x, v.grad x⟫_ℝ) Ω volume := by
    obtain ⟨Mu, hMu_nn, hMu⟩ := exists_bound_scalarGrad hmesh u
    obtain ⟨Mv, hMv_nn, hMv⟩ := exists_bound_scalarGrad hmesh v
    have hvol : IntegrableOn (fun _ : Euc2 ↦ (1 : ℝ)) Ω volume :=
      continuousOn_const.integrableOn_compact hmesh.isCompact_closure |>.mono_set subset_closure
    refine (hvol.const_mul (|eps| * Mu * Mv)).mono
      (aestronglyMeasurable_const.mul ((aestronglyMeasurable_scalarGrad hmesh u).inner
        (aestronglyMeasurable_scalarGrad hmesh v))) (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, mul_one,
      abs_of_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) hMu_nn) hMv_nn), abs_mul]
    calc |eps| * |⟪u.grad x, v.grad x⟫_ℝ|
        ≤ |eps| * (Mu * Mv) := mul_le_mul_of_nonneg_left
          ((abs_real_inner_le_norm _ _).trans
            (mul_le_mul (hMu x) (hMv x) (norm_nonneg _) hMu_nn)) (abs_nonneg _)
      _ = |eps| * Mu * Mv := by ring
  exact hdiff.add (integrableOn_streamlineTensor_term hmesh h θ hβ hf hβf u v)

lemma continuous_grad_localPolyRep {Ω : Set Euc2}
    {mesh : Finset (Affine.Simplex ℝ Euc2 2)} {σ Q : ℝ}
    {hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q}
    {T : Affine.Simplex ℝ Euc2 2} (hT : T ∈ mesh)
    (v : FiniteElement.ConformingScalarFE hmesh 1) :
    Continuous (∇ (FiniteElement.localPolyRep hT
      (FiniteElement.ConformingFE.toSubmoduleLM v) : Euc2 → ℝ)) :=
  (InnerProductSpace.toDual ℝ Euc2).symm.continuous.comp
    (FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
      (FiniteElement.localPolyRep hT (FiniteElement.ConformingFE.toSubmoduleLM v)).2).2

lemma integrableOn_boundary_streamline_facet {Ω : Set Euc2}
    {mesh : Finset (Affine.Simplex ℝ Euc2 2)} {σ Q : ℝ}
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (h θ : ℝ)
    {β : Euc2 → Euc2}
    {b : Affine.Simplex ℝ Euc2 2 × Fin 3} (hb : b ∈ FiniteElement.boundaryMeshFacets Ω mesh)
    (hβb : AEStronglyMeasurable β ((μHE[1]).restrict (FiniteElement.simplexFace b.1 b.2)))
    (u v : FiniteElement.ConformingScalarFE hmesh 1) :
    let hT := (FiniteElement.mem_boundaryMeshFacets_iff.mp hb).1
    let pu : Euc2 → ℝ := FiniteElement.localPolyRep hT (FiniteElement.ConformingFE.toSubmoduleLM u)
    let pv : Euc2 → ℝ := FiniteElement.localPolyRep hT (FiniteElement.ConformingFE.toSubmoduleLM v)
    IntegrableOn (fun x ↦ (v x + θ * h * streamlineNu (β x) * ⟪β x, ∇ pv x⟫_ℝ) *
      ⟪∇ pu x, FiniteElement.simplexOutwardNormal b.1 b.2⟫_ℝ)
      (FiniteElement.simplexFace b.1 b.2) μHE[1] := by
  intro hT pu pv
  have _ : IsFiniteMeasure ((μHE[1]).restrict (FiniteElement.simplexFace b.1 b.2)) :=
    ⟨by simp [FiniteElement.euclideanHausdorffMeasure_simplexFace_lt_top b.1 b.2]⟩
  have hcp := FiniteElement.isCompact_simplexFace b.1 b.2
  have hmeas := FiniteElement.measurableSet_simplexFace b.1 b.2
  have hsub : FiniteElement.simplexFace b.1 b.2 ⊆ closure Ω :=
    (FiniteElement.mem_boundaryMeshFacets_iff.mp hb).2.trans frontier_subset_closure
  obtain ⟨Mv, hMv⟩ := hcp.exists_bound_of_continuousOn (v.continuousOn_closure.mono hsub)
  obtain ⟨Mgu, hMgu⟩ := hcp.exists_bound_of_continuousOn
    (continuous_grad_localPolyRep hT u).continuousOn
  obtain ⟨Mgv, hMgv⟩ := hcp.exists_bound_of_continuousOn
    (continuous_grad_localPolyRep hT v).continuousOn
  have hv_aes : AEStronglyMeasurable (v : Euc2 → ℝ)
      ((μHE[1]).restrict (FiniteElement.simplexFace b.1 b.2)) :=
    (v.continuousOn_closure.mono hsub).aestronglyMeasurable_of_subset_isCompact hcp hmeas Subset.rfl
  have haes : AEStronglyMeasurable (fun x ↦ (v x + θ * h * streamlineNu (β x) * ⟪β x, ∇ pv x⟫_ℝ) *
      ⟪∇ pu x, FiniteElement.simplexOutwardNormal b.1 b.2⟫_ℝ)
      ((μHE[1]).restrict (FiniteElement.simplexFace b.1 b.2)) :=
    (hv_aes.add <| (aestronglyMeasurable_const.mul
      (aestronglyMeasurable_streamlineNu.comp_aestronglyMeasurable hβb)).mul
      (hβb.inner (continuous_grad_localPolyRep hT v).aestronglyMeasurable)).mul
      ((continuous_grad_localPolyRep hT u).inner continuous_const).aestronglyMeasurable
  refine (memLp_top_of_bound haes
    ((max Mv 0 + |θ * h| * max Mgv 0) * max Mgu 0) ?_).integrable le_top
  refine (ae_restrict_iff' hmeas).mpr (.of_forall fun x hx ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have h1 : |v x + θ * h * streamlineNu (β x) * ⟪β x, ∇ pv x⟫_ℝ| ≤
      max Mv 0 + |θ * h| * max Mgv 0 := by
    rw [mul_assoc (θ * h)]
    refine (abs_add_le _ _).trans (add_le_add ((Real.norm_eq_abs (v x) ▸ hMv x hx).trans
      (le_max_left _ _)) ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((abs_streamlineNu_mul_inner_le (β x) (∇ pv x)).trans
      ((hMgv x hx).trans (le_max_left _ _))) (abs_nonneg _)
  have h2 : |⟪∇ pu x, FiniteElement.simplexOutwardNormal b.1 b.2⟫_ℝ| ≤ max Mgu 0 :=
    (abs_real_inner_le_norm _ _).trans <| by
      rw [FiniteElement.norm_simplexOutwardNormal, mul_one]
      exact (hMgu x hx).trans (le_max_left _ _)
  exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)

lemma gradient_localPolyRep_add {Ω : Set Euc2}
    {mesh : Finset (Affine.Simplex ℝ Euc2 2)} {σ Q : ℝ}
    {hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q}
    {T : Affine.Simplex ℝ Euc2 2} (hT : T ∈ mesh)
    (v₁ v₂ : FiniteElement.ConformingScalarFE hmesh 1) (x : Euc2) :
    gradient (FiniteElement.localPolyRep hT
        (FiniteElement.ConformingFE.toSubmoduleLM (v₁ + v₂)) : Euc2 → ℝ) x =
      gradient (FiniteElement.localPolyRep hT
        (FiniteElement.ConformingFE.toSubmoduleLM v₁) : Euc2 → ℝ) x +
      gradient (FiniteElement.localPolyRep hT
        (FiniteElement.ConformingFE.toSubmoduleLM v₂) : Euc2 → ℝ) x := by
  rw [map_add, map_add, FiniteElement.gradient_polyFun_add]

lemma gradient_localPolyRep_smul {Ω : Set Euc2}
    {mesh : Finset (Affine.Simplex ℝ Euc2 2)} {σ Q : ℝ}
    {hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q}
    {T : Affine.Simplex ℝ Euc2 2} (hT : T ∈ mesh) (r : ℝ)
    (v : FiniteElement.ConformingScalarFE hmesh 1) (x : Euc2) :
    gradient (FiniteElement.localPolyRep hT
        (FiniteElement.ConformingFE.toSubmoduleLM (r • v)) : Euc2 → ℝ) x =
      r • gradient (FiniteElement.localPolyRep hT
        (FiniteElement.ConformingFE.toSubmoduleLM v) : Euc2 → ℝ) x := by
  rw [map_smul, map_smul, FiniteElement.gradient_polyFun_smul]

lemma integrableOn_mul_scalarVal {Ω : Set Euc2}
    {mesh : Finset (Affine.Simplex ℝ Euc2 2)} {σ Q : ℝ}
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q)
    {φ : Euc2 → ℝ} (hφ : IntegrableOn φ Ω volume)
    (u : FiniteElement.ConformingScalarFE hmesh 1) :
    IntegrableOn (fun x ↦ φ x * u x) Ω volume := by
  obtain ⟨Mu, hMu_nn, hMu⟩ := exists_bound_scalarVal hmesh u
  have hu_aes : AEStronglyMeasurable (u : Euc2 → ℝ) (volume.restrict Ω) :=
    (u.continuousOn_closure.mono subset_closure).aestronglyMeasurable hmesh.isOpen.measurableSet
  refine (hφ.norm.const_mul Mu).mono (hφ.aestronglyMeasurable.mul hu_aes) (.of_forall fun x ↦ ?_)
  simp only [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg hMu_nn, mul_comm Mu]
  exact mul_le_mul_of_nonneg_left (Real.norm_eq_abs (u x) ▸ hMu x) (abs_nonneg (φ x))

/-- Linear right-hand side functional
`l_k(v) = ∫_Ω F(x) (v(x) + θ h ν(β(x)) ⟪β(x), ∇v(x)⟫) dx`. -/
@[expose, nolint defsWithUnderscore]
def streamlineRHS {Ω : Set Euc2} {mesh : Finset (Affine.Simplex ℝ Euc2 2)} {σ Q : ℝ}
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (h θ : ℝ)
    (β : Euc2 → Euc2) (hβ : AEStronglyMeasurable β (volume.restrict Ω))
    (F : Euc2 → ℝ) (hF : IntegrableOn F Ω volume) :
    FiniteElement.ConformingScalarFE hmesh 1 →ₗ[ℝ] ℝ where
  toFun v := ∫ x in Ω, F x * streamlineTest hmesh h θ β v x
  map_add' v₁ v₂ := by
    simp_rw [streamlineTest_add, mul_add]
    exact integral_add
      (integrableOn_mul_streamlineTest hmesh h θ hβ hF v₁)
      (integrableOn_mul_streamlineTest hmesh h θ hβ hF v₂)
  map_smul' r v := by
    have hpt : (fun x ↦ F x * streamlineTest hmesh h θ β (r • v) x) =
        fun x ↦ r * (F x * streamlineTest hmesh h θ β v x) := by
      ext x; rw [streamlineTest_smul]; ring
    rw [hpt, RingHom.id_apply, smul_eq_mul, integral_const_mul]

/-- Definitional unfolding of `streamlineRHS`. -/
theorem streamlineRHS_def {Ω : Set Euc2} {mesh : Finset (Affine.Simplex ℝ Euc2 2)} {σ Q : ℝ}
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (h θ : ℝ)
    (β : Euc2 → Euc2) (hβ : AEStronglyMeasurable β (volume.restrict Ω))
    (F : Euc2 → ℝ) (hF : IntegrableOn F Ω volume)
    (v : FiniteElement.ConformingScalarFE hmesh 1) :
    streamlineRHS hmesh h θ β hβ F hF v =
      ∫ x in Ω, F x * streamlineTest hmesh h θ β v x := rfl

/-- Domain-integral bilinear form constructor from a pointwise integrand. -/
@[expose, nolint defsWithUnderscore]
def mkIntegralBilin {V : Type*} [AddCommGroup V] [Module ℝ V]
    (Ω : Set Euc2) (F : V → V → Euc2 → ℝ)
    (hint : ∀ u v, IntegrableOn (F u v) Ω volume)
    (hadd_r : ∀ u v₁ v₂ x, F u (v₁ + v₂) x = F u v₁ x + F u v₂ x)
    (hsmul_r : ∀ u r v x, F u (r • v) x = r * F u v x)
    (hadd_l : ∀ u₁ u₂ v x, F (u₁ + u₂) v x = F u₁ v x + F u₂ v x)
    (hsmul_l : ∀ r u v x, F (r • u) v x = r * F u v x) :
    V →ₗ[ℝ] V →ₗ[ℝ] ℝ where
  toFun u :=
    { toFun := fun v ↦ ∫ x in Ω, F u v x
      map_add' := fun v₁ v₂ ↦ by
        simp_rw [funext (hadd_r u v₁ v₂)]
        exact integral_add (hint u v₁) (hint u v₂)
      map_smul' := fun r v ↦ by
        simp_rw [funext (hsmul_r u r v), RingHom.id_apply, smul_eq_mul, integral_const_mul] }
  map_add' u₁ u₂ := by
    ext v
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, funext (hadd_l u₁ u₂ v)]
    exact integral_add (hint u₁ v) (hint u₂ v)
  map_smul' r u := by
    ext v
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
      smul_eq_mul, funext (hsmul_l r u v), integral_const_mul]

/-- Facet-sum bilinear form constructor from a facetwise integrand over `μHE[1]`. -/
@[expose, nolint defsWithUnderscore]
def mkFacetSumBilin {V : Type*} [AddCommGroup V] [Module ℝ V]
    (s : Finset (Affine.Simplex ℝ Euc2 2 × Fin 3))
    (G : ∀ b ∈ s, V → V → Euc2 → ℝ)
    (hint : ∀ (b : Affine.Simplex ℝ Euc2 2 × Fin 3) (hb : b ∈ s) (u v : V),
      IntegrableOn (G b hb u v) (FiniteElement.simplexFace b.1 b.2) μHE[1])
    (hadd_r : ∀ b hb u v₁ v₂ x, G b hb u (v₁ + v₂) x = G b hb u v₁ x + G b hb u v₂ x)
    (hsmul_r : ∀ b hb u r v x, G b hb u (r • v) x = r * G b hb u v x)
    (hadd_l : ∀ b hb u₁ u₂ v x, G b hb (u₁ + u₂) v x = G b hb u₁ v x + G b hb u₂ v x)
    (hsmul_l : ∀ b hb r u v x, G b hb (r • u) v x = r * G b hb u v x) :
    V →ₗ[ℝ] V →ₗ[ℝ] ℝ where
  toFun u :=
    { toFun := fun v ↦ ∑ b ∈ s.attach,
        ∫ x in FiniteElement.simplexFace b.1.1 b.1.2, G b.1 b.2 u v x ∂μHE[1]
      map_add' := fun v₁ v₂ ↦ by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun b _ ↦ by
          simp_rw [funext (hadd_r b.1 b.2 u v₁ v₂)]
          exact integral_add (hint b.1 b.2 u v₁) (hint b.1 b.2 u v₂)
      map_smul' := fun r v ↦ by
        rw [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ ↦ by
          simp_rw [funext (hsmul_r b.1 b.2 u r v), integral_const_mul] }
  map_add' u₁ u₂ := by
    ext v
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ ↦ by
      simp_rw [funext (hadd_l b.1 b.2 u₁ u₂ v)]
      exact integral_add (hint b.1 b.2 u₁ v) (hint b.1 b.2 u₂ v)
  map_smul' r u := by
    ext v
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
      smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ ↦ by
      simp_rw [funext (hsmul_l b.1 b.2 r u v), integral_const_mul]

lemma scalarGrad_add {Ω : Set Euc2} {mesh : Finset (Affine.Simplex ℝ Euc2 2)} {σ Q : ℝ}
    {hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q}
    (u₁ u₂ : FiniteElement.ConformingScalarFE hmesh 1) (x : Euc2) :
    (u₁ + u₂).grad x = u₁.grad x + u₂.grad x := by
  change (FiniteElement.ConformingFE.gradLM (u₁ + u₂)) x = _
  rw [map_add, Pi.add_apply]; rfl

lemma scalarGrad_smul {Ω : Set Euc2} {mesh : Finset (Affine.Simplex ℝ Euc2 2)} {σ Q : ℝ}
    {hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q} (r : ℝ)
    (u : FiniteElement.ConformingScalarFE hmesh 1) (x : Euc2) :
    (r • u).grad x = r • u.grad x := by
  change (FiniteElement.ConformingFE.gradLM (r • u)) x = _
  rw [map_smul, Pi.smul_apply]; rfl

/-- Coupling bilinear form
`b_k(u, v) = ∫_Ω φ(x) u(x) (v(x) + θ h ν(β(x)) ⟪β(x), ∇v(x)⟫) dx`. -/
@[expose, nolint defsWithUnderscore]
def couplingBilin {Ω : Set Euc2} {mesh : Finset (Affine.Simplex ℝ Euc2 2)} {σ Q : ℝ}
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (h θ : ℝ)
    (β : Euc2 → Euc2) (hβ : AEStronglyMeasurable β (volume.restrict Ω))
    (φ : Euc2 → ℝ) (hφ : IntegrableOn φ Ω volume) :
    FiniteElement.ConformingScalarFE hmesh 1 →ₗ[ℝ]
      FiniteElement.ConformingScalarFE hmesh 1 →ₗ[ℝ] ℝ :=
  mkIntegralBilin Ω (fun u v x ↦ φ x * u x * streamlineTest hmesh h θ β v x)
    (fun u v ↦ integrableOn_mul_streamlineTest hmesh h θ hβ
      (integrableOn_mul_scalarVal hmesh hφ u) v)
    (fun u v₁ v₂ x ↦ by rw [streamlineTest_add]; ring)
    (fun u r v x ↦ by rw [streamlineTest_smul]; ring)
    (fun u₁ u₂ v x ↦ by simp only [FiniteElement.ConformingFE.coe_add, Pi.add_apply]; ring)
    (fun r u v x ↦ by
      simp only [FiniteElement.ConformingFE.coe_smul, Pi.smul_apply, smul_eq_mul]; ring)

/-- Definitional unfolding of `couplingBilin`. -/
theorem couplingBilin_def {Ω : Set Euc2} {mesh : Finset (Affine.Simplex ℝ Euc2 2)} {σ Q : ℝ}
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (h θ : ℝ)
    (β : Euc2 → Euc2) (hβ : AEStronglyMeasurable β (volume.restrict Ω))
    (φ : Euc2 → ℝ) (hφ : IntegrableOn φ Ω volume)
    (u v : FiniteElement.ConformingScalarFE hmesh 1) :
    couplingBilin hmesh h θ β hβ φ hφ u v =
      ∫ x in Ω, φ x * u x * streamlineTest hmesh h θ β v x := rfl

/-- Stabilized diffusion bilinear form `∫_Ω ⟪∇u, K_k ∇v⟫ dx`. -/
@[expose, nolint defsWithUnderscore]
def stabilizedDiffBilin {Ω : Set Euc2} {mesh : Finset (Affine.Simplex ℝ Euc2 2)}
    {σ Q : ℝ} (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (eps h θ : ℝ)
    (β : Euc2 → Euc2) (hβ : AEStronglyMeasurable β (volume.restrict Ω))
    (f : Euc2 → ℝ) (hf : AEStronglyMeasurable f (volume.restrict Ω))
    (hβf : IntegrableOn (fun x ↦ ‖β x‖ * |f x|) Ω volume) :
    FiniteElement.ConformingScalarFE hmesh 1 →ₗ[ℝ]
      FiniteElement.ConformingScalarFE hmesh 1 →ₗ[ℝ] ℝ :=
  mkIntegralBilin Ω
    (fun u v x ↦ (u.grad x).ofLp ⬝ᵥ
      (stabilizedDiffTensor eps h θ β f x).mulVec (v.grad x).ofLp)
    (integrableOn_stabilizedDiffTensor_term hmesh eps h θ hβ hf hβf)
    (fun u v₁ v₂ x ↦ by rw [scalarGrad_add, WithLp.ofLp_add, Matrix.mulVec_add, dotProduct_add])
    (fun u r v x ↦ by
      rw [scalarGrad_smul, WithLp.ofLp_smul, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul])
    (fun u₁ u₂ v x ↦ by rw [scalarGrad_add, WithLp.ofLp_add, add_dotProduct])
    (fun r u v x ↦ by rw [scalarGrad_smul, WithLp.ofLp_smul, smul_dotProduct, smul_eq_mul])

/-- Galerkin convection bilinear form `∫_Ω ⟪β, ∇u⟫ f v dx`. -/
@[expose, nolint defsWithUnderscore]
def convectionBilin {Ω : Set Euc2} {mesh : Finset (Affine.Simplex ℝ Euc2 2)} {σ Q : ℝ}
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q)
    (β : Euc2 → Euc2) (hβ : AEStronglyMeasurable β (volume.restrict Ω))
    (f : Euc2 → ℝ) (hf : AEStronglyMeasurable f (volume.restrict Ω))
    (hβf : IntegrableOn (fun x ↦ ‖β x‖ * |f x|) Ω volume) :
    FiniteElement.ConformingScalarFE hmesh 1 →ₗ[ℝ]
      FiniteElement.ConformingScalarFE hmesh 1 →ₗ[ℝ] ℝ :=
  mkIntegralBilin Ω (fun u v x ↦ ⟪β x, u.grad x⟫_ℝ * f x * v x)
    (integrableOn_convection_term hmesh hβ hf hβf)
    (fun u v₁ v₂ x ↦ by simp only [FiniteElement.ConformingFE.coe_add, Pi.add_apply]; ring)
    (fun u r v x ↦ by
      simp only [FiniteElement.ConformingFE.coe_smul, Pi.smul_apply, smul_eq_mul]; ring)
    (fun u₁ u₂ v x ↦ by rw [scalarGrad_add, inner_add_right]; ring)
    (fun r u v x ↦ by rw [scalarGrad_smul, real_inner_smul_right]; ring)

/-- Boundary artificial-viscosity facet bilinear form. -/
@[expose, nolint defsWithUnderscore]
def boundaryStreamlineBilin {Ω : Set Euc2} {mesh : Finset (Affine.Simplex ℝ Euc2 2)}
    {σ Q : ℝ} (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (h θ : ℝ)
    (β : Euc2 → Euc2)
    (hβb : ∀ b ∈ FiniteElement.boundaryMeshFacets Ω mesh,
      AEStronglyMeasurable β ((μHE[1]).restrict (FiniteElement.simplexFace b.1 b.2))) :
    FiniteElement.ConformingScalarFE hmesh 1 →ₗ[ℝ]
      FiniteElement.ConformingScalarFE hmesh 1 →ₗ[ℝ] ℝ :=
  mkFacetSumBilin (FiniteElement.boundaryMeshFacets Ω mesh)
    (fun b hb u v x ↦ (v x + θ * h * streamlineNu (β x) *
      ⟪β x, ∇ (FiniteElement.localPolyRep (FiniteElement.mem_boundaryMeshFacets_iff.mp hb).1
        (FiniteElement.ConformingFE.toSubmoduleLM v) : Euc2 → ℝ) x⟫_ℝ) *
      ⟪∇ (FiniteElement.localPolyRep (FiniteElement.mem_boundaryMeshFacets_iff.mp hb).1
        (FiniteElement.ConformingFE.toSubmoduleLM u) : Euc2 → ℝ) x,
        FiniteElement.simplexOutwardNormal b.1 b.2⟫_ℝ)
    (fun b hb u v ↦ integrableOn_boundary_streamline_facet hmesh h θ hb (hβb b hb) u v)
    (fun b hb u v₁ v₂ x ↦ by
      simp only [FiniteElement.ConformingFE.coe_add, Pi.add_apply]
      rw [gradient_localPolyRep_add _ v₁ v₂ x, inner_add_right]; ring)
    (fun b hb u r v x ↦ by
      simp only [FiniteElement.ConformingFE.coe_smul, Pi.smul_apply, smul_eq_mul]
      rw [gradient_localPolyRep_smul _ r v x, real_inner_smul_right]; ring)
    (fun b hb u₁ u₂ v x ↦ by rw [gradient_localPolyRep_add _ u₁ u₂ x, inner_add_left]; ring)
    (fun b hb r u v x ↦ by rw [gradient_localPolyRep_smul _ r u x, real_inner_smul_left]; ring)

/-- Streamline diffusion bilinear form `a_k(u, v)` on `ConformingScalarFE hmesh 1`, including
the stabilized diffusion tensor `K_k`, Galerkin convection, streamline-weighted reaction, and
the artificial-viscosity boundary integral over `FiniteElement.boundaryMeshFacets Ω mesh`. -/
@[expose, nolint defsWithUnderscore]
def streamlineBilin {Ω : Set Euc2} {mesh : Finset (Affine.Simplex ℝ Euc2 2)} {σ Q : ℝ}
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (eps h θ : ℝ)
    (β : Euc2 → Euc2) (hβ : AEStronglyMeasurable β (volume.restrict Ω))
    (hβb : ∀ b ∈ FiniteElement.boundaryMeshFacets Ω mesh,
      AEStronglyMeasurable β ((μHE[1]).restrict (FiniteElement.simplexFace b.1 b.2)))
    (f : Euc2 → ℝ) (hf : AEStronglyMeasurable f (volume.restrict Ω))
    (hβf : IntegrableOn (fun x ↦ ‖β x‖ * |f x|) Ω volume)
    (φ : Euc2 → ℝ) (hφ : IntegrableOn φ Ω volume) :
    FiniteElement.ConformingScalarFE hmesh 1 →ₗ[ℝ]
      FiniteElement.ConformingScalarFE hmesh 1 →ₗ[ℝ] ℝ :=
  stabilizedDiffBilin hmesh eps h θ β hβ f hf hβf +
    convectionBilin hmesh β hβ f hf hβf +
    couplingBilin hmesh h θ β hβ φ hφ -
    eps • boundaryStreamlineBilin hmesh h θ β hβb

/-- Definitional unfolding of `streamlineBilin`. -/
theorem streamlineBilin_def {Ω : Set Euc2} {mesh : Finset (Affine.Simplex ℝ Euc2 2)} {σ Q : ℝ}
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (eps h θ : ℝ)
    (β : Euc2 → Euc2) (hβ : AEStronglyMeasurable β (volume.restrict Ω))
    (hβb : ∀ b ∈ FiniteElement.boundaryMeshFacets Ω mesh,
      AEStronglyMeasurable β ((μHE[1]).restrict (FiniteElement.simplexFace b.1 b.2)))
    (f : Euc2 → ℝ) (hf : AEStronglyMeasurable f (volume.restrict Ω))
    (hβf : IntegrableOn (fun x ↦ ‖β x‖ * |f x|) Ω volume)
    (φ : Euc2 → ℝ) (hφ : IntegrableOn φ Ω volume)
    (u v : FiniteElement.ConformingScalarFE hmesh 1) :
    streamlineBilin hmesh eps h θ β hβ hβb f hf hβf φ hφ u v =
      (∫ x in Ω, (u.grad x).ofLp ⬝ᵥ
        (stabilizedDiffTensor eps h θ β f x).mulVec (v.grad x).ofLp) +
      (∫ x in Ω, ⟪β x, u.grad x⟫_ℝ * f x * v x) +
      (∫ x in Ω, φ x * u x * streamlineTest hmesh h θ β v x) -
      eps * ∑ b ∈ (FiniteElement.boundaryMeshFacets Ω mesh).attach,
        ∫ x in FiniteElement.simplexFace b.1.1 b.1.2,
          (v x + θ * h * streamlineNu (β x) *
            ⟪β x, ∇ (FiniteElement.localPolyRep (FiniteElement.mem_boundaryMeshFacets_iff.mp b.2).1
              (FiniteElement.ConformingFE.toSubmoduleLM v) : Euc2 → ℝ) x⟫_ℝ) *
            ⟪∇ (FiniteElement.localPolyRep (FiniteElement.mem_boundaryMeshFacets_iff.mp b.2).1
              (FiniteElement.ConformingFE.toSubmoduleLM u) : Euc2 → ℝ) x,
              FiniteElement.simplexOutwardNormal b.1.1 b.1.2⟫_ℝ ∂μHE[1] := rfl

/-- **Algebraic convection–streamline decomposition**: decomposes the Petrov–Galerkin weighted
convection–reaction pairing into the rank-one `streamlineTensor` stabilization term, the
Galerkin convection term, and the streamline-weighted reaction term. -/
theorem convection_streamline_identity {Ω : Set Euc2}
    {mesh : Finset (Affine.Simplex ℝ Euc2 2)} {σ Q : ℝ}
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (h θ : ℝ)
    {β : Euc2 → Euc2} (hβ : AEStronglyMeasurable β (volume.restrict Ω))
    {f : Euc2 → ℝ} (hf : AEStronglyMeasurable f (volume.restrict Ω))
    (hβf : IntegrableOn (fun x ↦ ‖β x‖ * |f x|) Ω volume)
    {φ : Euc2 → ℝ} (hφ : IntegrableOn φ Ω volume)
    (u v : FiniteElement.ConformingScalarFE hmesh 1) :
    (∫ x in Ω, (⟪β x, u.grad x⟫_ℝ * f x + φ x * u x) *
        streamlineTest hmesh h θ β v x) =
      (∫ x in Ω, (θ * h * streamlineNu (β x)) *
        ((u.grad x).ofLp ⬝ᵥ (streamlineTensor β f x).mulVec (v.grad x).ofLp)) +
      (∫ x in Ω, ⟪β x, u.grad x⟫_ℝ * f x * v x) +
      (∫ x in Ω, φ x * u x * streamlineTest hmesh h θ β v x) := by
  have hpt : (fun x ↦ (⟪β x, u.grad x⟫_ℝ * f x + φ x * u x) *
        streamlineTest hmesh h θ β v x) =
      fun x ↦ ((θ * h * streamlineNu (β x)) *
        ((u.grad x).ofLp ⬝ᵥ (streamlineTensor β f x).mulVec (v.grad x).ofLp) +
        ⟪β x, u.grad x⟫_ℝ * f x * v x) +
        φ x * u x * streamlineTest hmesh h θ β v x := by
    ext x; rw [dotProduct_streamlineTensor_mulVec, streamlineTest_def]; ring
  have hint1 := integrableOn_streamlineTensor_term hmesh h θ hβ hf hβf u v
  have hint2 := integrableOn_convection_term hmesh hβ hf hβf u v
  have hint3 := integrableOn_mul_streamlineTest hmesh h θ hβ
    (integrableOn_mul_scalarVal hmesh hφ u) v
  rw [hpt]
  exact (integral_add (hint1.add hint2) hint3).trans (congrArg (· + _) (integral_add hint1 hint2))

end WeakFormsAndWellPosedness

end Papers.arxiv_2310_02966

end
