module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pritpal Matharu, Bartosz Protas,
   "Adjoint-Based Enforcement of State Constraints in PDE Optimization Problems",
   arXiv:2312.01929 (v2), https://arxiv.org/abs/2312.01929v2, DOI:
   https://doi.org/10.1016/j.jcp.2024.113298. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.Gateaux
public import Mathlib.Analysis.InnerProductSpace.Dual

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Abstract Constrained PDE Optimization, Tangent Projections, and Projected Gradient Flows

This module formalizes the infinite-dimensional optimization formulations, Hilbert-space Riesz
gradients, tangent-subspace orthogonal projections, and discrete projected gradient descent drift
bounds underlying adjoint-based state-constrained PDE optimization (`arXiv:2312.01929v2`,
Sections 1, 3.1, 3.2, and 6) under standard Lean axioms:

1. Equivalence and duality between the constrained state-control problem **(A)**, the augmented
   Lagrangian saddle formulation **(B)**, and the reduced manifold formulation **(C)** over
   infinite-dimensional Banach/normed state spaces `X` and control spaces `Y`.
2. Hilbert-space Riesz representers and Riesz gradients (`rieszRepresenter`, `rieszGrad`),
   codimension-1 tangent subspaces and explicit orthogonal projection operators
   (`tangentSubspace1`, `lagrangeMultiplier1`, `tangentProj1`), unconditional symmetry/idempotence,
   exact agreement with `Submodule.starProjection`, normal-vector scale invariance, and the general
   codimension-`m` tangent projector (`tangentSubspaceM`, `tangentProjM`).
3. Discrete projected gradient flow (`projGradStep`, `projGradFlow`, `projGradStepM`,
   `projGradFlowM`), subspace invariance, first-order objective descent, and quantitative
   $O(\tau_n^2)$ single-step and cumulative constraint drift bounds for both scalar and
   codimension-`m` differentiable constraints with Lipschitz derivatives.

## Main declarations

* `IsFeasibleA`, `IsGlobalMinimizerA`, `IsLocalMinimizerA`, `lagrangian`, `IsSaddlePointB`,
  `reducedObjective`, `reducedConstraint`, `constraintManifold`, `IsGlobalMinimizerC`,
  `IsLocalMinimizerC`: Problem (A), (B), and (C) formulations.
* `isLUB_range_lagrangian_of_isFeasibleA`, `not_isFeasibleA_imp_lagrangian_unbounded`,
  `IsSaddlePointB.isGlobalMinimizerA`, `IsSaddlePointB.hasGateauxDerivAt_eq_zero`,
  `isGlobalMinimizerA_iff_isGlobalMinimizerC`, `isLocalMinimizerA_iff_isLocalMinimizerC`:
  duality and equivalence theorems between Problems (A), (B), and (C).
* `rieszRepresenter`, `rieszRepresenterLIE`, `rieszGrad`, `tangentSubspace1`,
  `lagrangeMultiplier1`, `tangentProj1`, `tangentProj1CLM`, `tangentProj1_smul_normal`,
  `starProjection_tangentSubspace1`, `tangentSubspaceM`, `tangentProjM`,
  `tangentProjM_finOne_eq_tangentProj1`: Riesz representers and tangent projections.
* `projGradStep`, `projGradFlow`, `projGradStepM`, `projGradFlowM`, `projGradFlow_mem_submodule`,
  `hasDerivAt_projGradStep`, `exists_projGradStep_lt`, `abs_projGradStep_constraint_sub_le`,
  `abs_projGradFlow_constraint_sub_le`, `abs_projGradStepM_constraint_sub_le`: discrete projected
  gradient flows and $O(\tau_n^2)$ drift.

## Source correspondence

* `mp23a_v14x.tex` (`arXiv:2312.01929v2`):
  - `\label{sec:Introduction}` (Problems (A), (B), (C),
    Figure `\label{fig:M}`)
  - `\label{sec:grad}`
  - `\label{sec:proj}` (`\label{eq:Riesz2}`, codimension-$m$ remark)
  - `\label{sec:final}` (`m + 1` adjoint solves for codimension-$m$ state constraints)

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_01929

open Filter Set Metric ContinuousLinearMap
open scoped Topology RealInnerProductSpace

/-! ### Section 1: Constrained PDE Optimization Formulations (A), (B), and (C) -/

section ProblemFormulations

section FormulationsAB

variable {X Y : Type*} {m : ℕ}

/-- Feasibility predicate for Problem (A): both the weak PDE residual `S u φ : X →L[ℝ] ℝ` and the
`m` scalar constraints `c u φ : EuclideanSpace ℝ (Fin m)` vanish at `(u, φ)`. -/
def IsFeasibleA [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : X → Y → (X →L[ℝ] ℝ)) (c : X → Y → EuclideanSpace ℝ (Fin m)) (u : X) (φ : Y) : Prop :=
  S u φ = 0 ∧ c u φ = 0

@[simp, grind =]
theorem isFeasibleA_iff [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : X → Y → (X →L[ℝ] ℝ)) (c : X → Y → EuclideanSpace ℝ (Fin m)) (u : X) (φ : Y) :
    IsFeasibleA S c u φ ↔ S u φ = 0 ∧ c u φ = 0 := by rfl

/-- Global minimizer of Problem (A): `(u₀, φ₀)` is feasible and minimizes `j` over all feasible
state-control pairs `(u, φ)`. -/
def IsGlobalMinimizerA [NormedAddCommGroup X] [NormedSpace ℝ X]
    (j : X → Y → ℝ) (S : X → Y → (X →L[ℝ] ℝ))
    (c : X → Y → EuclideanSpace ℝ (Fin m)) (u₀ : X) (φ₀ : Y) : Prop :=
  IsFeasibleA S c u₀ φ₀ ∧ ∀ u φ, IsFeasibleA S c u φ → j u₀ φ₀ ≤ j u φ

@[simp, grind =]
theorem isGlobalMinimizerA_iff [NormedAddCommGroup X] [NormedSpace ℝ X]
    (j : X → Y → ℝ) (S : X → Y → (X →L[ℝ] ℝ))
    (c : X → Y → EuclideanSpace ℝ (Fin m)) (u₀ : X) (φ₀ : Y) :
    IsGlobalMinimizerA j S c u₀ φ₀ ↔
      IsFeasibleA S c u₀ φ₀ ∧ ∀ u φ, IsFeasibleA S c u φ → j u₀ φ₀ ≤ j u φ := by rfl

/-- Local minimizer of Problem (A): `(u₀, φ₀)` is feasible and is a local minimum of
`fun p : X × Y ↦ j p.1 p.2` restricted to `{p : X × Y | IsFeasibleA S c p.1 p.2}`. -/
def IsLocalMinimizerA [NormedAddCommGroup X] [NormedSpace ℝ X] [TopologicalSpace Y]
    (j : X → Y → ℝ) (S : X → Y → (X →L[ℝ] ℝ))
    (c : X → Y → EuclideanSpace ℝ (Fin m)) (u₀ : X) (φ₀ : Y) : Prop :=
  IsFeasibleA S c u₀ φ₀ ∧
    IsLocalMinOn (fun p : X × Y ↦ j p.1 p.2) {p : X × Y | IsFeasibleA S c p.1 p.2} (u₀, φ₀)

@[simp, grind =]
theorem isLocalMinimizerA_iff [NormedAddCommGroup X] [NormedSpace ℝ X] [TopologicalSpace Y]
    (j : X → Y → ℝ) (S : X → Y → (X →L[ℝ] ℝ))
    (c : X → Y → EuclideanSpace ℝ (Fin m)) (u₀ : X) (φ₀ : Y) :
    IsLocalMinimizerA j S c u₀ φ₀ ↔
      IsFeasibleA S c u₀ φ₀ ∧
        IsLocalMinOn (fun p : X × Y ↦ j p.1 p.2)
          {p : X × Y | IsFeasibleA S c p.1 p.2} (u₀, φ₀) := by rfl

/-- Augmented objective functional (Lagrangian) for Problem (B):
`L(u, φ, λ, μ) = j(u, φ) + S(u, φ)(λ) + ⟪μ, c(u, φ)⟫`. -/
noncomputable def lagrangian [NormedAddCommGroup X] [NormedSpace ℝ X]
    (j : X → Y → ℝ) (S : X → Y → (X →L[ℝ] ℝ))
    (c : X → Y → EuclideanSpace ℝ (Fin m)) (u : X) (φ : Y)
    (lam : X) (mu : EuclideanSpace ℝ (Fin m)) : ℝ :=
  j u φ + S u φ lam + inner ℝ mu (c u φ)

theorem lagrangian_def [NormedAddCommGroup X] [NormedSpace ℝ X]
    (j : X → Y → ℝ) (S : X → Y → (X →L[ℝ] ℝ)) (c : X → Y → EuclideanSpace ℝ (Fin m))
    (u : X) (φ : Y) (lam : X) (mu : EuclideanSpace ℝ (Fin m)) :
    lagrangian j S c u φ lam mu = j u φ + S u φ lam + inner ℝ mu (c u φ) := by rfl

@[simp, grind =]
theorem lagrangian_zero [NormedAddCommGroup X] [NormedSpace ℝ X]
    (j : X → Y → ℝ) (S : X → Y → (X →L[ℝ] ℝ))
    (c : X → Y → EuclideanSpace ℝ (Fin m)) (u : X) (φ : Y) :
    lagrangian j S c u φ 0 0 = j u φ := by simp [lagrangian_def]

/-- At any feasible state-control pair, the Lagrangian equals the primal objective `j u φ`. -/
theorem lagrangian_of_isFeasibleA [NormedAddCommGroup X] [NormedSpace ℝ X]
    {j : X → Y → ℝ} {S : X → Y → (X →L[ℝ] ℝ)}
    {c : X → Y → EuclideanSpace ℝ (Fin m)} {u : X} {φ : Y} (h : IsFeasibleA S c u φ)
    (lam : X) (mu : EuclideanSpace ℝ (Fin m)) : lagrangian j S c u φ lam mu = j u φ := by
  rcases h with ⟨hS, hc⟩; simp [lagrangian_def, hS, hc]

/-- Saddle point for Problem (B): `(u₀, φ₀, lam₀, mu₀)` maximizes `lagrangian` over multipliers
`(lam, mu)` and minimizes `lagrangian` over primal variables `(u, φ)`. -/
def IsSaddlePointB [NormedAddCommGroup X] [NormedSpace ℝ X]
    (j : X → Y → ℝ) (S : X → Y → (X →L[ℝ] ℝ))
    (c : X → Y → EuclideanSpace ℝ (Fin m)) (u₀ : X) (φ₀ : Y)
    (lam₀ : X) (mu₀ : EuclideanSpace ℝ (Fin m)) : Prop :=
  (∀ lam mu, lagrangian j S c u₀ φ₀ lam mu ≤ lagrangian j S c u₀ φ₀ lam₀ mu₀) ∧
    (∀ u φ, lagrangian j S c u₀ φ₀ lam₀ mu₀ ≤ lagrangian j S c u φ lam₀ mu₀)

@[simp, grind =]
theorem isSaddlePointB_iff [NormedAddCommGroup X] [NormedSpace ℝ X]
    (j : X → Y → ℝ) (S : X → Y → (X →L[ℝ] ℝ))
    (c : X → Y → EuclideanSpace ℝ (Fin m)) (u₀ : X) (φ₀ : Y)
    (lam₀ : X) (mu₀ : EuclideanSpace ℝ (Fin m)) :
    IsSaddlePointB j S c u₀ φ₀ lam₀ mu₀ ↔
      (∀ lam mu, lagrangian j S c u₀ φ₀ lam mu ≤ lagrangian j S c u₀ φ₀ lam₀ mu₀) ∧
        (∀ u φ, lagrangian j S c u₀ φ₀ lam₀ mu₀ ≤ lagrangian j S c u φ lam₀ mu₀) := by rfl

/-- At a feasible pair `(u, φ)`, the supremum (least upper bound) of `lagrangian` over all
multipliers `(lam, mu)` is `j u φ`. -/
theorem isLUB_range_lagrangian_of_isFeasibleA [NormedAddCommGroup X] [NormedSpace ℝ X]
    {j : X → Y → ℝ} {S : X → Y → (X →L[ℝ] ℝ)}
    {c : X → Y → EuclideanSpace ℝ (Fin m)} {u : X} {φ : Y} (h : IsFeasibleA S c u φ) :
    IsLUB (Set.range fun p : X × EuclideanSpace ℝ (Fin m) ↦ lagrangian j S c u φ p.1 p.2)
      (j u φ) := by
  refine ⟨?_, fun b hb ↦ hb ⟨(0, 0), by simp [lagrangian_of_isFeasibleA h]⟩⟩
  rintro _ ⟨p, rfl⟩; dsimp only; rw [lagrangian_of_isFeasibleA h]

/-- At any infeasible pair `(u, φ)`, the Lagrangian is unbounded above as a function of the
multipliers `(lam, mu)`. -/
theorem not_isFeasibleA_imp_lagrangian_unbounded [NormedAddCommGroup X] [NormedSpace ℝ X]
    {j : X → Y → ℝ} {S : X → Y → (X →L[ℝ] ℝ)}
    {c : X → Y → EuclideanSpace ℝ (Fin m)} {u : X} {φ : Y} (h : ¬ IsFeasibleA S c u φ) :
    ∀ M : ℝ, ∃ lam : X, ∃ mu : EuclideanSpace ℝ (Fin m), M < lagrangian j S c u φ lam mu := by
  intro M
  rw [isFeasibleA_iff, not_and_or] at h
  rcases h with hS | hc
  · obtain ⟨v, hv⟩ : ∃ v : X, S u φ v ≠ 0 := by
      by_contra hall; push Not at hall; exact hS (ContinuousLinearMap.ext hall)
    let alpha : ℝ := (M - j u φ + 1) / S u φ v
    refine ⟨alpha • v, 0, ?_⟩
    rw [lagrangian_def]
    simp only [inner_zero_left, add_zero, map_smul, smul_eq_mul]
    have hval : alpha * S u φ v = M - j u φ + 1 := div_mul_cancel₀ _ hv
    linarith
  · have hnorm : ‖c u φ‖ ^ 2 ≠ 0 := fun hsq ↦
      hc (norm_eq_zero.mp (by nlinarith [norm_nonneg (c u φ)]))
    let beta : ℝ := (M - j u φ + 1) / ‖c u φ‖ ^ 2
    refine ⟨0, beta • c u φ, ?_⟩
    rw [lagrangian_def]
    simp only [map_zero, add_zero, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
    have hval : beta * ‖c u φ‖ ^ 2 = M - j u φ + 1 := div_mul_cancel₀ _ hnorm
    linarith

/-- Any saddle point `(u₀, φ₀, lam₀, mu₀)` of Problem (B) satisfies Problem (A) feasibility. -/
theorem IsSaddlePointB.isFeasibleA [NormedAddCommGroup X] [NormedSpace ℝ X]
    {j : X → Y → ℝ} {S : X → Y → (X →L[ℝ] ℝ)}
    {c : X → Y → EuclideanSpace ℝ (Fin m)} {u₀ : X} {φ₀ : Y} {lam₀ : X}
    {mu₀ : EuclideanSpace ℝ (Fin m)} (h : IsSaddlePointB j S c u₀ φ₀ lam₀ mu₀) :
    IsFeasibleA S c u₀ φ₀ := by
  by_contra hnf
  obtain ⟨lam, mu, hlt⟩ :=
    not_isFeasibleA_imp_lagrangian_unbounded (j := j) hnf (lagrangian j S c u₀ φ₀ lam₀ mu₀)
  exact (not_lt_of_ge (h.1 lam mu)) hlt

/-- At any saddle point of Problem (B), the saddle value equals `j u₀ φ₀`. -/
theorem IsSaddlePointB.lagrangian_eq [NormedAddCommGroup X] [NormedSpace ℝ X]
    {j : X → Y → ℝ} {S : X → Y → (X →L[ℝ] ℝ)}
    {c : X → Y → EuclideanSpace ℝ (Fin m)} {u₀ : X} {φ₀ : Y} {lam₀ : X}
    {mu₀ : EuclideanSpace ℝ (Fin m)} (h : IsSaddlePointB j S c u₀ φ₀ lam₀ mu₀) :
    lagrangian j S c u₀ φ₀ lam₀ mu₀ = j u₀ φ₀ :=
  lagrangian_of_isFeasibleA h.isFeasibleA lam₀ mu₀

/-- Every saddle point of Problem (B) gives a global minimizer of Problem (A). -/
theorem IsSaddlePointB.isGlobalMinimizerA [NormedAddCommGroup X] [NormedSpace ℝ X]
    {j : X → Y → ℝ} {S : X → Y → (X →L[ℝ] ℝ)}
    {c : X → Y → EuclideanSpace ℝ (Fin m)} {u₀ : X} {φ₀ : Y} {lam₀ : X}
    {mu₀ : EuclideanSpace ℝ (Fin m)} (h : IsSaddlePointB j S c u₀ φ₀ lam₀ mu₀) :
    IsGlobalMinimizerA j S c u₀ φ₀ := by
  refine ⟨h.isFeasibleA, fun u φ hfeas ↦ ?_⟩
  calc
    j u₀ φ₀ = lagrangian j S c u₀ φ₀ lam₀ mu₀ := h.lagrangian_eq.symm
    _ ≤ lagrangian j S c u φ lam₀ mu₀ := h.2 u φ
    _ = j u φ := lagrangian_of_isFeasibleA hfeas lam₀ mu₀

/-- First-order Gâteaux stationarity of the Lagrangian in both primal variables `(u, φ)` and dual
multipliers `(lam, mu)` at any saddle point of Problem (B). -/
theorem IsSaddlePointB.hasGateauxDerivAt_eq_zero
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {j : X → Y → ℝ} {S : X → Y → (X →L[ℝ] ℝ)}
    {c : X → Y → EuclideanSpace ℝ (Fin m)} {u₀ : X} {φ₀ : Y} {lam₀ : X}
    {mu₀ : EuclideanSpace ℝ (Fin m)} (h : IsSaddlePointB j S c u₀ φ₀ lam₀ mu₀)
    {L_primal' : (X × Y) →L[ℝ] ℝ} {L_dual' : (X × EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ}
    (h_primal : HasGateauxDerivAt (fun p : X × Y ↦ lagrangian j S c p.1 p.2 lam₀ mu₀)
      L_primal' (u₀, φ₀))
    (h_dual : HasGateauxDerivAt
      (fun q : X × EuclideanSpace ℝ (Fin m) ↦ lagrangian j S c u₀ φ₀ q.1 q.2)
      L_dual' (lam₀, mu₀)) :
    L_primal' = 0 ∧ L_dual' = 0 := by
  have hmin : IsLocalMin (fun p : X × Y ↦ lagrangian j S c p.1 p.2 lam₀ mu₀) (u₀, φ₀) := by
    rw [IsLocalMin, IsMinFilter]; exact Filter.Eventually.of_forall fun p ↦ h.2 p.1 p.2
  have hmax : IsLocalMax
      (fun q : X × EuclideanSpace ℝ (Fin m) ↦ lagrangian j S c u₀ φ₀ q.1 q.2) (lam₀, mu₀) := by
    rw [IsLocalMax, IsMaxFilter]; exact Filter.Eventually.of_forall fun q ↦ h.1 q.1 q.2
  exact ⟨hmin.hasGateauxDerivAt_eq_zero h_primal, hmax.hasGateauxDerivAt_eq_zero h_dual⟩

end FormulationsAB

section FormulationC

variable {X Y : Type*} {m : ℕ}

/-- Reduced objective functional `J(φ) = j(u(φ), φ)` for Problem (C). -/
def reducedObjective (j : X → Y → ℝ) (uSol : Y → X) (φ : Y) : ℝ := j (uSol φ) φ

theorem reducedObjective_def (j : X → Y → ℝ) (uSol : Y → X) :
    reducedObjective j uSol = fun φ ↦ j (uSol φ) φ := by rfl

@[simp, grind =]
theorem reducedObjective_apply (j : X → Y → ℝ) (uSol : Y → X) (φ : Y) :
    reducedObjective j uSol φ = j (uSol φ) φ := by rfl

/-- Reduced constraint map `φ ↦ c(u(φ), φ)` for Problem (C). -/
def reducedConstraint (c : X → Y → EuclideanSpace ℝ (Fin m)) (uSol : Y → X) (φ : Y) :
    EuclideanSpace ℝ (Fin m) := c (uSol φ) φ

theorem reducedConstraint_def (c : X → Y → EuclideanSpace ℝ (Fin m)) (uSol : Y → X) :
    reducedConstraint c uSol = fun φ ↦ c (uSol φ) φ := by rfl

@[simp, grind =]
theorem reducedConstraint_apply (c : X → Y → EuclideanSpace ℝ (Fin m)) (uSol : Y → X) (φ : Y) :
    reducedConstraint c uSol φ = c (uSol φ) φ := by rfl

/-- Constraint manifold `M = {φ ∈ Y | c(u(φ), φ) = 0}` for Problem (C). -/
def constraintManifold (c : X → Y → EuclideanSpace ℝ (Fin m)) (uSol : Y → X) : Set Y :=
  {φ : Y | c (uSol φ) φ = 0}

@[simp, grind =]
theorem mem_constraintManifold_iff (c : X → Y → EuclideanSpace ℝ (Fin m)) (uSol : Y → X) (φ : Y) :
    φ ∈ constraintManifold c uSol ↔ c (uSol φ) φ = 0 := by rfl

/-- Global minimizer of Problem (C): `φ₀ ∈ M` and `J(φ₀) ≤ J(φ)` for all `φ ∈ M`. -/
def IsGlobalMinimizerC (j : X → Y → ℝ) (c : X → Y → EuclideanSpace ℝ (Fin m)) (uSol : Y → X)
    (φ₀ : Y) : Prop :=
  φ₀ ∈ constraintManifold c uSol ∧
    ∀ φ ∈ constraintManifold c uSol, reducedObjective j uSol φ₀ ≤ reducedObjective j uSol φ

@[simp, grind =]
theorem isGlobalMinimizerC_iff (j : X → Y → ℝ) (c : X → Y → EuclideanSpace ℝ (Fin m))
    (uSol : Y → X) (φ₀ : Y) :
    IsGlobalMinimizerC j c uSol φ₀ ↔
      φ₀ ∈ constraintManifold c uSol ∧
        ∀ φ ∈ constraintManifold c uSol,
          reducedObjective j uSol φ₀ ≤ reducedObjective j uSol φ := by rfl

/-- Local minimizer of Problem (C): `φ₀ ∈ M` and `reducedObjective j uSol` attains a local minimum
on `constraintManifold c uSol` at `φ₀`. -/
def IsLocalMinimizerC [TopologicalSpace Y]
    (j : X → Y → ℝ) (c : X → Y → EuclideanSpace ℝ (Fin m)) (uSol : Y → X) (φ₀ : Y) : Prop :=
  φ₀ ∈ constraintManifold c uSol ∧
    IsLocalMinOn (reducedObjective j uSol) (constraintManifold c uSol) φ₀

@[simp, grind =]
theorem isLocalMinimizerC_iff [TopologicalSpace Y]
    (j : X → Y → ℝ) (c : X → Y → EuclideanSpace ℝ (Fin m)) (uSol : Y → X) (φ₀ : Y) :
    IsLocalMinimizerC j c uSol φ₀ ↔
      φ₀ ∈ constraintManifold c uSol ∧
        IsLocalMinOn (reducedObjective j uSol) (constraintManifold c uSol) φ₀ := by rfl

/-- When the PDE operator `S u φ = 0` uniquely determines `u = uSol φ`, feasibility in Problem (A)
is equivalent to `u = uSol φ` and `φ ∈ constraintManifold c uSol`. -/
theorem isFeasibleA_iff_eq_uSol [NormedAddCommGroup X] [NormedSpace ℝ X]
    {S : X → Y → (X →L[ℝ] ℝ)} {c : X → Y → EuclideanSpace ℝ (Fin m)}
    {uSol : Y → X} (huniq : ∀ u φ, S u φ = 0 ↔ u = uSol φ) (u : X) (φ : Y) :
    IsFeasibleA S c u φ ↔ u = uSol φ ∧ φ ∈ constraintManifold c uSol := by
  rw [isFeasibleA_iff, huniq u φ, mem_constraintManifold_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by rwa [← h1]⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by rwa [h1]⟩⟩

/-- Exact equivalence between global minimizers of Problem (A) and Problem (C) when `S u φ = 0`
uniquely defines `u = uSol φ`. -/
theorem isGlobalMinimizerA_iff_isGlobalMinimizerC [NormedAddCommGroup X] [NormedSpace ℝ X]
    {j : X → Y → ℝ} {S : X → Y → (X →L[ℝ] ℝ)}
    {c : X → Y → EuclideanSpace ℝ (Fin m)} {uSol : Y → X}
    (huniq : ∀ u φ, S u φ = 0 ↔ u = uSol φ) (φ₀ : Y) :
    IsGlobalMinimizerA j S c (uSol φ₀) φ₀ ↔ IsGlobalMinimizerC j c uSol φ₀ := by
  rw [isGlobalMinimizerA_iff, isGlobalMinimizerC_iff, isFeasibleA_iff_eq_uSol huniq]
  simp only [true_and, reducedObjective_apply]
  constructor
  · rintro ⟨hmem, hmin⟩
    exact ⟨hmem, fun φ hφ ↦ hmin (uSol φ) φ ((isFeasibleA_iff_eq_uSol huniq _ _).mpr ⟨rfl, hφ⟩)⟩
  · rintro ⟨hmem, hmin⟩
    refine ⟨hmem, fun u φ hfeas ↦ ?_⟩
    rcases (isFeasibleA_iff_eq_uSol huniq u φ).mp hfeas with ⟨rfl, hφ⟩
    exact hmin φ hφ

/-- Equivalence between local minimizers of Problem (A) and Problem (C) when `S u φ = 0` uniquely
defines `u = uSol φ` and `uSol` is continuous at `φ₀`. -/
theorem isLocalMinimizerA_iff_isLocalMinimizerC
    [NormedAddCommGroup X] [NormedSpace ℝ X] [TopologicalSpace Y]
    {j : X → Y → ℝ} {S : X → Y → (X →L[ℝ] ℝ)}
    {c : X → Y → EuclideanSpace ℝ (Fin m)} {uSol : Y → X}
    (huniq : ∀ u φ, S u φ = 0 ↔ u = uSol φ) {φ₀ : Y} (hcont : ContinuousAt uSol φ₀) :
    IsLocalMinimizerA j S c (uSol φ₀) φ₀ ↔ IsLocalMinimizerC j c uSol φ₀ := by
  rw [isLocalMinimizerA_iff, isLocalMinimizerC_iff, isFeasibleA_iff_eq_uSol huniq]
  simp only [true_and]
  constructor
  · rintro ⟨hmem, hmin⟩
    refine ⟨hmem, ?_⟩
    change ∀ᶠ φ in 𝓝[constraintManifold c uSol] φ₀, j (uSol φ₀) φ₀ ≤ j (uSol φ) φ
    have htend : Tendsto (fun φ ↦ (uSol φ, φ)) (𝓝[constraintManifold c uSol] φ₀)
        (𝓝[{p : X × Y | IsFeasibleA S c p.1 p.2}] (uSol φ₀, φ₀)) :=
      (hcont.prodMk continuousAt_id).continuousWithinAt.tendsto_nhdsWithin fun φ hφ ↦
        (isFeasibleA_iff_eq_uSol huniq (uSol φ) φ).mpr ⟨rfl, hφ⟩
    exact htend.eventually hmin
  · rintro ⟨hmem, hmin⟩
    refine ⟨hmem, ?_⟩
    change ∀ᶠ p : X × Y in 𝓝[{p : X × Y | IsFeasibleA S c p.1 p.2}] (uSol φ₀, φ₀),
      j (uSol φ₀) φ₀ ≤ j p.1 p.2
    have hmap : Tendsto (Prod.snd : X × Y → Y)
        (𝓝[{p : X × Y | IsFeasibleA S c p.1 p.2}] (uSol φ₀, φ₀))
        (𝓝[constraintManifold c uSol] φ₀) :=
      continuous_snd.continuousWithinAt.tendsto_nhdsWithin fun p hp ↦
        ((isFeasibleA_iff_eq_uSol huniq p.1 p.2).mp hp).2
    have hev := hmap.eventually hmin
    have hmem_ev : ∀ᶠ p : X × Y in 𝓝[{p : X × Y | IsFeasibleA S c p.1 p.2}] (uSol φ₀, φ₀),
        IsFeasibleA S c p.1 p.2 := eventually_mem_nhdsWithin
    filter_upwards [hev, hmem_ev] with p hp hfeas
    rcases (isFeasibleA_iff_eq_uSol huniq p.1 p.2).mp hfeas with ⟨hu, _⟩
    rwa [hu]

end FormulationC

end ProblemFormulations

/-! ### Section 2: Hilbert-Space Riesz Gradients and Tangent Projections -/

section RieszRepresenters

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Fréchet–Riesz representer of a bounded linear functional `L : Y →L[ℝ] ℝ` in a real Hilbert
space `Y`. -/
noncomputable def rieszRepresenter (L : Y →L[ℝ] ℝ) : Y :=
  (InnerProductSpace.toDual ℝ Y).symm L

theorem rieszRepresenter_def (L : Y →L[ℝ] ℝ) :
    rieszRepresenter L = (InnerProductSpace.toDual ℝ Y).symm L := by rfl

@[simp, grind =]
theorem inner_rieszRepresenter_left (L : Y →L[ℝ] ℝ) (v : Y) :
    inner ℝ (rieszRepresenter L) v = L v := by simp [rieszRepresenter_def]

@[simp, grind =]
theorem inner_rieszRepresenter_right (L : Y →L[ℝ] ℝ) (v : Y) :
    inner ℝ v (rieszRepresenter L) = L v := by
  rw [real_inner_comm, inner_rieszRepresenter_left]

/-- Uniqueness characterization of the Riesz representer. -/
theorem rieszRepresenter_eq_iff {L : Y →L[ℝ] ℝ} {g : Y} :
    rieszRepresenter L = g ↔ ∀ v : Y, inner ℝ g v = L v := by
  refine ⟨by rintro rfl v; exact inner_rieszRepresenter_left L v, fun hv ↦ ?_⟩
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_rieszRepresenter_left, hv v]

/-- Linear isometric equivalence `(Y →L[ℝ] ℝ) ≃ₗᵢ[ℝ] Y` given by `rieszRepresenter`. -/
noncomputable def rieszRepresenterLIE : (Y →L[ℝ] ℝ) ≃ₗᵢ[ℝ] Y :=
  { (InnerProductSpace.toDual ℝ Y).symm.toLinearEquiv with
    map_smul' := fun c L ↦ by
      simp only [RingHom.id_apply, LinearEquiv.toFun_eq_coe,
        LinearIsometryEquiv.coe_toLinearEquiv]
      exact (InnerProductSpace.toDual ℝ Y).symm.map_smul c L
    norm_map' := fun L ↦ (InnerProductSpace.toDual ℝ Y).symm.norm_map L }

@[simp, grind =]
theorem rieszRepresenterLIE_apply (L : Y →L[ℝ] ℝ) :
    rieszRepresenterLIE L = rieszRepresenter L := by rfl

@[simp]
theorem rieszRepresenterLIE_symm_apply (g : Y) (v : Y) :
    rieszRepresenterLIE.symm g v = inner ℝ g v := by rfl

@[simp]
theorem norm_rieszRepresenter (L : Y →L[ℝ] ℝ) : ‖rieszRepresenter L‖ = ‖L‖ := by
  exact (InnerProductSpace.toDual ℝ Y).symm.norm_map L

@[simp]
theorem rieszRepresenter_zero : rieszRepresenter (0 : Y →L[ℝ] ℝ) = 0 := by
  exact (InnerProductSpace.toDual ℝ Y).symm.map_zero

@[simp]
theorem rieszRepresenter_add (L₁ L₂ : Y →L[ℝ] ℝ) :
    rieszRepresenter (L₁ + L₂) = rieszRepresenter L₁ + rieszRepresenter L₂ := by
  exact (InnerProductSpace.toDual ℝ Y).symm.map_add L₁ L₂

@[simp]
theorem rieszRepresenter_smul (c : ℝ) (L : Y →L[ℝ] ℝ) :
    rieszRepresenter (c • L) = c • rieszRepresenter L := by simp [rieszRepresenter_def]

/-- Riesz gradient `∇J(φ) ∈ Y` of a scalar functional `J : Y → ℝ` at `φ`, defined as the Riesz
representer of the Gâteaux derivative `gateauxDeriv ℝ J φ`. -/
noncomputable def rieszGrad (J : Y → ℝ) (φ : Y) : Y :=
  rieszRepresenter (gateauxDeriv ℝ J φ)

theorem rieszGrad_def (J : Y → ℝ) (φ : Y) :
    rieszGrad J φ = rieszRepresenter (gateauxDeriv ℝ J φ) := by rfl

/-- When `J` has Gâteaux derivative `J'` at `φ`, `rieszGrad J φ` satisfies the Riesz identity
`⟪rieszGrad J φ, v⟫ = J' v`. -/
theorem inner_rieszGrad_of_hasGateauxDerivAt {J : Y → ℝ} {J' : Y →L[ℝ] ℝ} {φ : Y}
    (hJ : HasGateauxDerivAt J J' φ) (v : Y) : inner ℝ (rieszGrad J φ) v = J' v := by
  rw [rieszGrad_def, hJ.gateauxDeriv, inner_rieszRepresenter_left]

/-- When `J` has Gâteaux derivative `J'` at `φ`, `rieszGrad J φ = rieszRepresenter J'`. -/
theorem rieszGrad_eq_rieszRepresenter_of_hasGateauxDerivAt {J : Y → ℝ} {J' : Y →L[ℝ] ℝ} {φ : Y}
    (hJ : HasGateauxDerivAt J J' φ) : rieszGrad J φ = rieszRepresenter J' := by
  rw [rieszGrad_def, hJ.gateauxDeriv]

/-- When `J` has Fréchet derivative `J'` at `φ`, `rieszGrad J φ` satisfies
`⟪rieszGrad J φ, v⟫ = J' v`. -/
theorem inner_rieszGrad_of_hasFDerivAt {J : Y → ℝ} {J' : Y →L[ℝ] ℝ} {φ : Y}
    (hJ : HasFDerivAt J J' φ) (v : Y) : inner ℝ (rieszGrad J φ) v = J' v :=
  inner_rieszGrad_of_hasGateauxDerivAt hJ.hasGateauxDerivAt v

end RieszRepresenters

section TangentProjections

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Codimension-1 tangent subspace orthogonal to a normal element `Nφ : Y`. -/
noncomputable def tangentSubspace1 (Nφ : Y) : Submodule ℝ Y := (ℝ ∙ Nφ)ᗮ

@[simp, grind =]
theorem mem_tangentSubspace1_iff (Nφ v : Y) :
    v ∈ tangentSubspace1 Nφ ↔ inner ℝ Nφ v = 0 := by
  exact Submodule.mem_orthogonal_singleton_iff_inner_right

/-- Scalar Lagrange multiplier `ζ = ⟪Φ, Nφ⟫ / ⟪Nφ, Nφ⟫` associated with orthogonal projection
onto the hyperplane orthogonal to `Nφ` (evaluating to `0` when `Nφ = 0`). -/
noncomputable def lagrangeMultiplier1 (Nφ Φ : Y) : ℝ := inner ℝ Φ Nφ / inner ℝ Nφ Nφ

theorem lagrangeMultiplier1_def (Nφ Φ : Y) :
    lagrangeMultiplier1 Nφ Φ = inner ℝ Φ Nφ / inner ℝ Nφ Nφ := by rfl

/-- Explicit codimension-1 orthogonal projection `P_{T_M} Φ = Φ - ζ • Nφ` onto the hyperplane
orthogonal to `Nφ`. -/
noncomputable def tangentProj1 (Nφ Φ : Y) : Y := Φ - lagrangeMultiplier1 Nφ Φ • Nφ

theorem tangentProj1_def (Nφ Φ : Y) :
    tangentProj1 Nφ Φ = Φ - lagrangeMultiplier1 Nφ Φ • Nφ := by rfl

@[simp]
theorem tangentProj1_zero_left (Φ : Y) : tangentProj1 0 Φ = Φ := by
  simp [tangentProj1_def, lagrangeMultiplier1_def]

@[simp]
theorem tangentProj1_zero_right (Nφ : Y) : tangentProj1 Nφ 0 = 0 := by
  simp [tangentProj1_def, lagrangeMultiplier1_def]

@[simp]
theorem tangentProj1_self (Nφ : Y) : tangentProj1 Nφ Nφ = 0 := by
  by_cases h : Nφ = 0
  · simp [h]
  · have hne : inner ℝ Nφ Nφ ≠ 0 := inner_self_ne_zero.mpr h
    rw [tangentProj1_def, lagrangeMultiplier1_def, div_self hne, one_smul, sub_self]

/-- Unconditional orthogonality of `tangentProj1 Nφ Φ` to the normal vector `Nφ` (including when
`Nφ = 0`). -/
@[simp]
theorem inner_tangentProj1_normal (Nφ Φ : Y) : inner ℝ (tangentProj1 Nφ Φ) Nφ = 0 := by
  by_cases h : Nφ = 0
  · simp [h]
  · have hne : inner ℝ Nφ Nφ ≠ 0 := inner_self_ne_zero.mpr h
    rw [tangentProj1_def, lagrangeMultiplier1_def, inner_sub_left, inner_smul_left,
      RCLike.conj_to_real, div_mul_cancel₀ _ hne, sub_self]

/-- Every projected vector `tangentProj1 Nφ Φ` lies in `tangentSubspace1 Nφ`. -/
theorem tangentProj1_mem_tangentSubspace1 (Nφ Φ : Y) :
    tangentProj1 Nφ Φ ∈ tangentSubspace1 Nφ := by
  rw [mem_tangentSubspace1_iff, real_inner_comm]
  exact inner_tangentProj1_normal Nφ Φ

/-- Fixed points of `tangentProj1 Nφ` are precisely vectors orthogonal to `Nφ`. -/
theorem tangentProj1_eq_self_iff {Nφ Φ : Y} :
    tangentProj1 Nφ Φ = Φ ↔ inner ℝ Nφ Φ = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← h, real_inner_comm]; exact inner_tangentProj1_normal Nφ Φ
  · rw [real_inner_comm] at h; simp [tangentProj1_def, lagrangeMultiplier1_def, h]

@[simp]
theorem tangentProj1_idem (Nφ Φ : Y) :
    tangentProj1 Nφ (tangentProj1 Nφ Φ) = tangentProj1 Nφ Φ :=
  tangentProj1_eq_self_iff.mpr (by rw [real_inner_comm]; exact inner_tangentProj1_normal Nφ Φ)

/-- Self-adjointness (symmetry) of `tangentProj1 Nφ`. -/
theorem inner_tangentProj1_left (Nφ Φ Ψ : Y) :
    inner ℝ (tangentProj1 Nφ Φ) Ψ = inner ℝ Φ (tangentProj1 Nφ Ψ) := by
  rw [tangentProj1_def, tangentProj1_def, inner_sub_left, inner_sub_right,
    inner_smul_left, inner_smul_right, RCLike.conj_to_real,
    lagrangeMultiplier1_def, lagrangeMultiplier1_def]
  simp only [real_inner_comm Ψ Nφ]; ring

/-- Pythagorean identity for `tangentProj1 Nφ`. -/
theorem norm_sq_eq_norm_sq_tangentProj1_add (Nφ Φ : Y) :
    ‖Φ‖ ^ 2 = ‖tangentProj1 Nφ Φ‖ ^ 2 + ‖Φ - tangentProj1 Nφ Φ‖ ^ 2 := by
  have horth : inner ℝ (tangentProj1 Nφ Φ) (Φ - tangentProj1 Nφ Φ) = 0 := by
    have hdiff : Φ - tangentProj1 Nφ Φ = lagrangeMultiplier1 Nφ Φ • Nφ := by
      rw [tangentProj1_def, sub_sub_cancel]
    rw [hdiff, inner_smul_right, inner_tangentProj1_normal, mul_zero]
  have hsum := norm_add_sq_real (tangentProj1 Nφ Φ) (Φ - tangentProj1 Nφ Φ)
  rw [add_sub_cancel, horth] at hsum; linarith

/-- Contraction (non-expansiveness) of `tangentProj1 Nφ`. -/
theorem norm_tangentProj1_le (Nφ Φ : Y) : ‖tangentProj1 Nφ Φ‖ ≤ ‖Φ‖ := by
  have hsq : ‖tangentProj1 Nφ Φ‖ ^ 2 ≤ ‖Φ‖ ^ 2 := by
    rw [norm_sq_eq_norm_sq_tangentProj1_add Nφ Φ]
    linarith [sq_nonneg ‖Φ - tangentProj1 Nφ Φ‖]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Explicit Lagrange-multiplier characterization of the kernel of `tangentProj1`. -/
theorem tangentProj1_eq_zero_iff_lagrangeMultiplier1 (Nφ Φ : Y) :
    tangentProj1 Nφ Φ = 0 ↔ Φ = lagrangeMultiplier1 Nφ Φ • Nφ := by
  rw [tangentProj1_def, sub_eq_zero]

/-- Unconditional kernel characterization of `tangentProj1`: `tangentProj1 Nφ Φ = 0` iff `Φ` is a
scalar multiple of `Nφ`. -/
theorem tangentProj1_eq_zero_iff (Nφ Φ : Y) :
    tangentProj1 Nφ Φ = 0 ↔ ∃ ζ : ℝ, Φ = ζ • Nφ := by
  by_cases hN : Nφ = 0
  · subst hN; simp [tangentProj1_zero_left]
  · refine ⟨fun h ↦ ⟨lagrangeMultiplier1 Nφ Φ,
      (tangentProj1_eq_zero_iff_lagrangeMultiplier1 Nφ Φ).mp h⟩, ?_⟩
    rintro ⟨ζ, rfl⟩
    rw [tangentProj1_def, lagrangeMultiplier1_def, inner_smul_left, RCLike.conj_to_real]
    rw [mul_div_cancel_right₀ _ (inner_self_ne_zero.mpr hN), sub_self]

/-- Normal scale invariance: scaling a normal vector by any nonzero constant `c : ℝ` leaves the
codimension-1 tangent projection `tangentProj1` invariant. -/
theorem tangentProj1_smul_normal {c : ℝ} (hc : c ≠ 0) (Nφ Φ : Y) :
    tangentProj1 (c • Nφ) Φ = tangentProj1 Nφ Φ := by
  rw [tangentProj1_def, tangentProj1_def, lagrangeMultiplier1_def, lagrangeMultiplier1_def,
    inner_smul_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  by_cases hN : Nφ = 0
  · simp [hN]
  · have hne : inner ℝ Nφ Nφ ≠ 0 := inner_self_ne_zero.mpr hN
    have hcoeff : c * inner ℝ Φ Nφ / (c * (c * inner ℝ Nφ Nφ)) * c =
        inner ℝ Φ Nφ / inner ℝ Nφ Nφ := by field_simp [hc, hne]
    rw [smul_smul, hcoeff]

/-- Codimension-`m` tangent subspace orthogonal to a family `N : Fin m → Y` of normal elements. -/
noncomputable def tangentSubspaceM {m : ℕ} (N : Fin m → Y) : Submodule ℝ Y :=
  (Submodule.span ℝ (Set.range N))ᗮ

@[simp, grind =]
theorem mem_tangentSubspaceM_iff {m : ℕ} (N : Fin m → Y) (v : Y) :
    v ∈ tangentSubspaceM N ↔ ∀ i : Fin m, inner ℝ (N i) v = 0 := by
  rw [tangentSubspaceM, Submodule.mem_orthogonal]
  refine ⟨fun hv i ↦ hv (N i) (Submodule.subset_span ⟨i, rfl⟩), fun hv u hu ↦ ?_⟩
  induction hu using Submodule.span_induction with
  | mem _ h => rcases h with ⟨i, rfl⟩; exact hv i
  | zero => simp
  | add _ _ _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
  | smul c _ _ hx => rw [inner_smul_left, RCLike.conj_to_real, hx, mul_zero]

section CompleteTangentProjections

variable [CompleteSpace Y]

/-- Every codimension-1 tangent subspace `tangentSubspace1 Nφ` is closed and hence admits an
orthogonal projection in a Hilbert space. -/
instance instHasOrthogonalProjectionTangentSubspace1 (Nφ : Y) :
    (tangentSubspace1 Nφ).HasOrthogonalProjection := by
  exact @Submodule.HasOrthogonalProjection.ofCompleteSpace ℝ Y _ _ _ (tangentSubspace1 Nφ)
    (ℝ ∙ Nφ).instOrthogonalCompleteSpace

/-- Every codimension-`m` tangent subspace `tangentSubspaceM N` is closed and hence admits an
orthogonal projection in a Hilbert space. -/
instance instHasOrthogonalProjectionTangentSubspaceM {m : ℕ} (N : Fin m → Y) :
    (tangentSubspaceM N).HasOrthogonalProjection := by
  exact @Submodule.HasOrthogonalProjection.ofCompleteSpace ℝ Y _ _ _ (tangentSubspaceM N)
    (Submodule.span ℝ (Set.range N)).instOrthogonalCompleteSpace

/-- Exact agreement between `tangentProj1 Nφ` and Mathlib's `Submodule.starProjection` onto
`tangentSubspace1 Nφ`. -/
theorem starProjection_tangentSubspace1 (Nφ Φ : Y) :
    (tangentSubspace1 Nφ).starProjection Φ = tangentProj1 Nφ Φ := by
  refine Submodule.eq_starProjection_of_mem_orthogonal
    (tangentProj1_mem_tangentSubspace1 Nφ Φ) ?_
  rw [tangentProj1_def, sub_sub_cancel, tangentSubspace1,
    (ℝ ∙ Nφ).orthogonal_orthogonal_eq_closure]
  exact Submodule.le_topologicalClosure _
    (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self Nφ))

/-- Linearity of `tangentProj1 Nφ` bundled as a continuous linear operator `Y →L[ℝ] Y`. -/
noncomputable def tangentProj1CLM (Nφ : Y) : Y →L[ℝ] Y :=
  (tangentSubspace1 Nφ).starProjection

@[simp, grind =]
theorem tangentProj1CLM_apply (Nφ Φ : Y) :
    tangentProj1CLM Nφ Φ = tangentProj1 Nφ Φ := by
  exact starProjection_tangentSubspace1 Nφ Φ

/-- Operator norm of `tangentProj1CLM Nφ` is at most `1`. -/
theorem norm_tangentProj1CLM_le (Nφ : Y) : ‖tangentProj1CLM Nφ‖ ≤ 1 := by
  exact (tangentSubspace1 Nφ).starProjection_norm_le

/-- Orthogonal projection `Y →L[ℝ] Y` onto the codimension-`m` tangent subspace
`tangentSubspaceM N`. -/
noncomputable def tangentProjM {m : ℕ} (N : Fin m → Y) : Y →L[ℝ] Y :=
  (tangentSubspaceM N).subtypeL.comp (tangentSubspaceM N).orthogonalProjectionOnto

/-- Agreement between `tangentProjM` and `Submodule.starProjection` on `tangentSubspaceM N`. -/
theorem tangentProjM_eq_starProjection {m : ℕ} (N : Fin m → Y) :
    tangentProjM N = (tangentSubspaceM N).starProjection := by rfl

/-- Every projected vector `tangentProjM N Φ` lies in `tangentSubspaceM N`. -/
theorem tangentProjM_mem_tangentSubspaceM {m : ℕ} (N : Fin m → Y) (Φ : Y) :
    tangentProjM N Φ ∈ tangentSubspaceM N := by
  exact (tangentSubspaceM N).starProjection_apply_mem Φ

@[simp]
theorem inner_tangentProjM_normal {m : ℕ} (N : Fin m → Y) (Φ : Y) (i : Fin m) :
    inner ℝ (tangentProjM N Φ) (N i) = 0 := by
  rw [real_inner_comm]
  exact (mem_tangentSubspaceM_iff N (tangentProjM N Φ)).mp
    (tangentProjM_mem_tangentSubspaceM N Φ) i

@[simp]
theorem tangentProjM_idem {m : ℕ} (N : Fin m → Y) (Φ : Y) :
    tangentProjM N (tangentProjM N Φ) = tangentProjM N Φ := by
  exact (tangentSubspaceM N).starProjection_eq_self_iff.mpr (tangentProjM_mem_tangentSubspaceM N Φ)

/-- Self-adjointness (symmetry) of `tangentProjM N`. -/
theorem inner_tangentProjM_left {m : ℕ} (N : Fin m → Y) (Φ Ψ : Y) :
    inner ℝ (tangentProjM N Φ) Ψ = inner ℝ Φ (tangentProjM N Ψ) := by
  have h₁ : inner ℝ (tangentProjM N Φ) (Ψ - tangentProjM N Ψ) = 0 := by
    rw [real_inner_comm]
    exact (tangentSubspaceM N).starProjection_inner_eq_zero Ψ (tangentProjM N Φ)
      (tangentProjM_mem_tangentSubspaceM N Φ)
  have h₂ : inner ℝ (Φ - tangentProjM N Φ) (tangentProjM N Ψ) = 0 :=
    (tangentSubspaceM N).starProjection_inner_eq_zero Φ (tangentProjM N Ψ)
      (tangentProjM_mem_tangentSubspaceM N Ψ)
  rw [inner_sub_right, sub_eq_zero] at h₁
  rw [inner_sub_left, sub_eq_zero] at h₂
  exact h₁.trans h₂.symm

/-- Contraction (non-expansiveness) of `tangentProjM N`. -/
theorem norm_tangentProjM_le {m : ℕ} (N : Fin m → Y) (Φ : Y) :
    ‖tangentProjM N Φ‖ ≤ ‖Φ‖ := by
  exact (tangentSubspaceM N).norm_starProjection_apply_le Φ

@[simp]
theorem tangentProjM_finOne_eq_tangentProj1 (Nφ Φ : Y) :
    tangentProjM ![Nφ] Φ = tangentProj1 Nφ Φ := by
  have hsub : tangentSubspaceM ![Nφ] = tangentSubspace1 Nφ := by
    ext v; simp [mem_tangentSubspaceM_iff, mem_tangentSubspace1_iff]
  refine Submodule.eq_starProjection_of_mem_orthogonal ?_ ?_
  · rw [hsub]; exact tangentProj1_mem_tangentSubspace1 Nφ Φ
  · rw [hsub, tangentProj1_def, sub_sub_cancel, tangentSubspace1,
      (ℝ ∙ Nφ).orthogonal_orthogonal_eq_closure]
    exact Submodule.le_topologicalClosure _
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self Nφ))

end CompleteTangentProjections

end TangentProjections

private lemma abs_sub_le_pow_of_hasDerivWithinAt {f f' : ℝ → ℝ} {ε M : ℝ} {k : ℕ}
    (hε : 0 ≤ ε)
    (hf : ∀ t ∈ Icc 0 ε, HasDerivWithinAt f (f' t) (Icc 0 ε) t)
    (hf0 : f 0 = 0)
    (hM : ∀ t ∈ Icc 0 ε, |f' t| ≤ M * t ^ k) :
    |f ε| ≤ (M / (k + 1 : ℝ)) * ε ^ (k + 1) := by
  by_cases hε0 : ε = 0
  · subst hε0; simp [hf0]
  let B : ℝ → ℝ := fun t ↦ (M / (k + 1 : ℝ)) * t ^ (k + 1)
  have hB : ∀ t : ℝ, HasDerivAt B (M * t ^ k) t := fun t ↦ by
    have hpow : HasDerivAt (fun x : ℝ ↦ x ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * t ^ k) t := by
      simpa [Nat.add_sub_cancel] using hasDerivAt_pow (k + 1) t
    have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
    convert (hpow.const_mul (M / (k + 1 : ℝ))) using 1
    simp only [Nat.cast_add, Nat.cast_one]; field_simp [hk]
  have hcont_f : ContinuousOn f (Icc 0 ε) := fun t ht ↦ (hf t ht).continuousWithinAt
  have hB0 : B 0 = 0 := by simp [B]
  have hupper : ∀ t ∈ Icc 0 ε, f t ≤ B t :=
    image_le_of_deriv_right_le_deriv_boundary
      (f := f) (f' := f') (a := 0) (b := ε) hcont_f
      (fun t ht ↦ (hf t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
      (by linarith [hf0, hB0]) (fun t _ ↦ (hB t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hB t).hasDerivWithinAt)
      (fun t ht ↦ (abs_le.mp (hM t (Ico_subset_Icc_self ht))).2)
  have hlower : ∀ t ∈ Icc 0 ε, (fun s ↦ -f s) t ≤ B t :=
    image_le_of_deriv_right_le_deriv_boundary
      (f := fun s ↦ -f s) (f' := fun s ↦ -f' s) (a := 0) (b := ε) hcont_f.neg
      (fun t ht ↦ ((hf t (Ico_subset_Icc_self ht)).neg).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ht))
      (by linarith [hf0, hB0]) (fun t _ ↦ (hB t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hB t).hasDerivWithinAt)
      (fun t ht ↦ by linarith [(abs_le.mp (hM t (Ico_subset_Icc_self ht))).1])
  have hεmem : ε ∈ Icc 0 ε := ⟨hε, le_rfl⟩
  exact abs_le.mpr ⟨by linarith [hlower ε hεmem], hupper ε hεmem⟩

/-! ### Section 3: Discrete Projected Gradient Flow and Quantitative $O(\tau_n^2)$ Drift -/

section ProjectedGradientFlow

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Single discrete projected gradient descent step `φ - τ • P_{T_M}(∇J(φ))`. -/
noncomputable def projGradStep (gradJ normalC : Y → Y) (τ : ℝ) (φ : Y) : Y :=
  φ - τ • tangentProj1 (normalC φ) (gradJ φ)

theorem projGradStep_def (gradJ normalC : Y → Y) (τ : ℝ) (φ : Y) :
    projGradStep gradJ normalC τ φ = φ - τ • tangentProj1 (normalC φ) (gradJ φ) := by rfl

@[simp]
theorem projGradStep_zero (gradJ normalC : Y → Y) (φ : Y) :
    projGradStep gradJ normalC 0 φ = φ := by simp [projGradStep_def]

/-- Discrete projected gradient flow sequence generated by iterating `projGradStep`. -/
noncomputable def projGradFlow (gradJ normalC : Y → Y) (τ : ℕ → ℝ) (φ₀ : Y) : ℕ → Y
  | 0 => φ₀
  | n + 1 => projGradStep gradJ normalC (τ n) (projGradFlow gradJ normalC τ φ₀ n)

@[simp]
theorem projGradFlow_zero (gradJ normalC : Y → Y) (τ : ℕ → ℝ) (φ₀ : Y) :
    projGradFlow gradJ normalC τ φ₀ 0 = φ₀ := by rfl

@[simp]
theorem projGradFlow_succ (gradJ normalC : Y → Y) (τ : ℕ → ℝ) (φ₀ : Y) (n : ℕ) :
    projGradFlow gradJ normalC τ φ₀ (n + 1) =
      projGradStep gradJ normalC (τ n) (projGradFlow gradJ normalC τ φ₀ n) := by rfl

/-- Subspace invariance of the projected gradient flow: if a linear subspace `S` contains `φ₀`,
`gradJ φ`, and `normalC φ` for every `φ ∈ S`, then all iterates of `projGradFlow` remain in `S`. -/
theorem projGradFlow_mem_submodule {gradJ normalC : Y → Y} (S : Submodule ℝ Y)
    (h0 : ∀ φ, φ ∈ S → gradJ φ ∈ S) (hN : ∀ φ, φ ∈ S → normalC φ ∈ S)
    {τ : ℕ → ℝ} {φ₀ : Y} (hφ₀ : φ₀ ∈ S) :
    ∀ n : ℕ, projGradFlow gradJ normalC τ φ₀ n ∈ S := by
  intro n
  induction n with
  | zero => exact hφ₀
  | succ n ih =>
      rw [projGradFlow_succ, projGradStep_def, tangentProj1_def]
      exact S.sub_mem ih (S.smul_mem _ (S.sub_mem (h0 _ ih) (S.smul_mem _ (hN _ ih))))

section CompleteFlowAnalysis

variable [CompleteSpace Y]

/-- Codimension-`m` discrete projected gradient step using `tangentProjM`. -/
noncomputable def projGradStepM {m : ℕ} (gradJ : Y → Y) (normalC : Y → Fin m → Y)
    (τ : ℝ) (φ : Y) : Y := φ - τ • tangentProjM (normalC φ) (gradJ φ)

theorem projGradStepM_def {m : ℕ} (gradJ : Y → Y) (normalC : Y → Fin m → Y) (τ : ℝ) (φ : Y) :
    projGradStepM gradJ normalC τ φ = φ - τ • tangentProjM (normalC φ) (gradJ φ) := by rfl

/-- Codimension-`m` discrete projected gradient flow sequence. -/
noncomputable def projGradFlowM {m : ℕ} (gradJ : Y → Y) (normalC : Y → Fin m → Y)
    (τ : ℕ → ℝ) (φ₀ : Y) : ℕ → Y
  | 0 => φ₀
  | n + 1 => projGradStepM gradJ normalC (τ n) (projGradFlowM gradJ normalC τ φ₀ n)

@[simp]
theorem projGradFlowM_zero {m : ℕ} (gradJ : Y → Y) (normalC : Y → Fin m → Y)
    (τ : ℕ → ℝ) (φ₀ : Y) : projGradFlowM gradJ normalC τ φ₀ 0 = φ₀ := by rfl

@[simp]
theorem projGradFlowM_succ {m : ℕ} (gradJ : Y → Y) (normalC : Y → Fin m → Y)
    (τ : ℕ → ℝ) (φ₀ : Y) (n : ℕ) :
    projGradFlowM gradJ normalC τ φ₀ (n + 1) =
      projGradStepM gradJ normalC (τ n) (projGradFlowM gradJ normalC τ φ₀ n) := by rfl

/-- Directional derivative of `τ ↦ J (projGradStep gradJ normalC τ φ)` at `τ = 0` equals
`-‖tangentProj1 (normalC φ) (gradJ φ)‖ ^ 2`. -/
theorem hasDerivAt_projGradStep {J : Y → ℝ} {J' : Y →L[ℝ] ℝ} {gradJ normalC : Y → Y}
    {φ : Y} (hJ : HasGateauxDerivAt J J' φ) (hgrad : gradJ φ = rieszRepresenter J') :
    HasDerivAt (fun τ ↦ J (projGradStep gradJ normalC τ φ))
      (-‖tangentProj1 (normalC φ) (gradJ φ)‖ ^ 2) 0 := by
  let d : Y := tangentProj1 (normalC φ) (gradJ φ)
  have hline : HasDerivAt (fun t : ℝ ↦ J (φ + t • d)) (J' d) 0 := hJ d
  have hneg : HasDerivAt (fun τ : ℝ ↦ -τ) (-1 : ℝ) 0 := (hasDerivAt_id (0 : ℝ)).neg
  have hcomp := HasDerivAt.comp (0 : ℝ) (by simpa [neg_zero] using hline) hneg
  have heq : (fun τ : ℝ ↦ J (φ + (-τ) • d)) = (fun τ ↦ J (projGradStep gradJ normalC τ φ)) := by
    ext τ; simp [projGradStep_def, d, sub_eq_add_neg, neg_smul]
  have hinner : J' d = ‖d‖ ^ 2 := by
    rw [← inner_rieszRepresenter_left J' d, ← hgrad]
    calc
      inner ℝ (gradJ φ) d = inner ℝ (gradJ φ) (tangentProj1 (normalC φ) d) := by simp [d]
      _ = inner ℝ d d := (inner_tangentProj1_left (normalC φ) (gradJ φ) d).symm
      _ = ‖d‖ ^ 2 := real_inner_self_eq_norm_sq d
  change HasDerivAt ((fun t : ℝ ↦ J (φ + t • d)) ∘ fun τ : ℝ ↦ -τ) (J' d * (-1)) 0 at hcomp
  rw [show ((fun t : ℝ ↦ J (φ + t • d)) ∘ fun τ : ℝ ↦ -τ) =
      (fun τ ↦ J (projGradStep gradJ normalC τ φ)) from heq, hinner, mul_neg_one] at hcomp
  exact hcomp

/-- First-order objective descent: if `tangentProj1 (normalC φ) (gradJ φ) ≠ 0`, then for all
sufficiently small `τ > 0`, `J (projGradStep gradJ normalC τ φ) < J φ`. -/
theorem exists_projGradStep_lt {J : Y → ℝ} {J' : Y →L[ℝ] ℝ} {gradJ normalC : Y → Y}
    {φ : Y} (hJ : HasGateauxDerivAt J J' φ) (hgrad : gradJ φ = rieszRepresenter J')
    (hne : tangentProj1 (normalC φ) (gradJ φ) ≠ 0) :
    ∃ δ > 0, ∀ τ, 0 < τ → τ < δ → J (projGradStep gradJ normalC τ φ) < J φ := by
  have hd := hasDerivAt_projGradStep (normalC := normalC) hJ hgrad
  have hneg : -‖tangentProj1 (normalC φ) (gradJ φ)‖ ^ 2 < 0 :=
    neg_lt_zero.mpr (sq_pos_of_pos (norm_pos_iff.mpr hne))
  have hev : ∀ᶠ τ : ℝ in 𝓝[>] 0,
      τ⁻¹ * (J (projGradStep gradJ normalC τ φ) - J φ) < 0 := by
    simpa using hd.tendsto_slope_zero_right.eventually (Iio_mem_nhds hneg)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  rcases hev with ⟨δ, hδ, hprop⟩
  refine ⟨δ, hδ, fun τ hτ0 hτδ ↦ ?_⟩
  have hlt := hprop (by simpa [Real.dist_eq, abs_of_pos hτ0] using hτδ) hτ0
  have hsub : J (projGradStep gradJ normalC τ φ) - J φ < 0 := by
    nlinarith [inv_pos.mpr hτ0, mul_inv_cancel₀ hτ0.ne']
  linarith

/-- Quantitative $O(\tau^2)$ per-step constraint drift: along a projected gradient step
`φ - τ • d` with `d = tangentProj1 (normalC φ) (gradJ φ)`, if `normalC φ` is the Riesz representer
of `C' φ` and `C'` is `L`-Lipschitz along the segment `[φ, φ - τ • d]`, then
`|C (projGradStep gradJ normalC τ φ) - C φ| ≤ (L / 2) * ‖d‖ ^ 2 * τ ^ 2`. -/
theorem abs_projGradStep_constraint_sub_le {C : Y → ℝ} {C' : Y → Y →L[ℝ] ℝ}
    {gradJ normalC : Y → Y} {φ : Y} {τ L : ℝ} (hτ : 0 ≤ τ)
    (hC : ∀ t ∈ Icc 0 τ,
      HasFDerivAt C (C' (φ - t • tangentProj1 (normalC φ) (gradJ φ)))
        (φ - t • tangentProj1 (normalC φ) (gradJ φ)))
    (hN : normalC φ = rieszRepresenter (C' φ))
    (hL : ∀ t ∈ Icc 0 τ,
      ‖C' (φ - t • tangentProj1 (normalC φ) (gradJ φ)) - C' φ‖ ≤
        L * t * ‖tangentProj1 (normalC φ) (gradJ φ)‖) :
    |C (projGradStep gradJ normalC τ φ) - C φ| ≤
      (L / 2) * ‖tangentProj1 (normalC φ) (gradJ φ)‖ ^ 2 * τ ^ 2 := by
  let d : Y := tangentProj1 (normalC φ) (gradJ φ)
  let γ : ℝ → Y := fun t ↦ φ - t • d
  let f : ℝ → ℝ := fun t ↦ C (γ t) - C φ
  let f' : ℝ → ℝ := fun t ↦ -(C' (γ t) d)
  have hd0 : C' φ d = 0 := by
    rw [← inner_rieszRepresenter_left (C' φ) d, ← hN, real_inner_comm]
    exact inner_tangentProj1_normal (normalC φ) (gradJ φ)
  have hγ : ∀ t : ℝ, HasDerivAt γ (-d) t := fun t ↦ by
    have hsmul : HasDerivAt (fun s : ℝ ↦ s • d) d t := by
      simpa using (hasDerivAt_id t).smul_const d
    convert (hasDerivAt_const t φ).sub hsmul using 1; simp
  have hf : ∀ t ∈ Icc 0 τ, HasDerivWithinAt f (f' t) (Icc 0 τ) t := fun t ht ↦ by
    have hcomp := (hC t ht).comp_hasDerivAt t (hγ t)
    have hval : C' (γ t) (-d) = f' t := by simp [f', map_neg]
    rw [hval] at hcomp
    exact (hcomp.sub_const (C φ)).hasDerivWithinAt
  have hM : ∀ t ∈ Icc 0 τ, |f' t| ≤ (L * ‖d‖ ^ 2) * t ^ 1 := fun t ht ↦ by
    have hdiff : f' t = -((C' (γ t) - C' φ) d) := by simp [f', hd0]
    rw [hdiff, abs_neg, pow_one]
    calc
      |(C' (γ t) - C' φ) d| = ‖(C' (γ t) - C' φ) d‖ := rfl
      _ ≤ ‖C' (γ t) - C' φ‖ * ‖d‖ := ContinuousLinearMap.le_opNorm _ d
      _ ≤ (L * t * ‖d‖) * ‖d‖ := mul_le_mul_of_nonneg_right (hL t ht) (norm_nonneg d)
      _ = (L * ‖d‖ ^ 2) * t := by ring
  have hbound := abs_sub_le_pow_of_hasDerivWithinAt (k := 1) hτ hf (by simp [f, γ]) hM
  have hfτ : f τ = C (projGradStep gradJ normalC τ φ) - C φ := by
    simp [f, γ, projGradStep_def, d]
  rw [hfτ] at hbound
  calc
    |C (projGradStep gradJ normalC τ φ) - C φ|
        ≤ (L * ‖d‖ ^ 2 / ((1 : ℕ) + 1 : ℝ)) * τ ^ (1 + 1) := hbound
    _ = (L / 2) * ‖d‖ ^ 2 * τ ^ 2 := by ring

/-- Global Lipschitz-derivative specialization of the $O(\tau^2)$ per-step constraint drift bound,
bounding the projected step norm by `‖gradJ φ‖`. -/
theorem abs_projGradStep_constraint_sub_le_of_lipschitz {C : Y → ℝ} {C' : Y → Y →L[ℝ] ℝ}
    {gradJ normalC : Y → Y} {φ : Y} {τ : ℝ} {L : NNReal} (hτ : 0 ≤ τ)
    (hC : ∀ ψ, HasFDerivAt C (C' ψ) ψ)
    (hN : normalC φ = rieszRepresenter (C' φ))
    (hL : LipschitzWith L C') :
    |C (projGradStep gradJ normalC τ φ) - C φ| ≤
      ((L : ℝ) / 2) * ‖gradJ φ‖ ^ 2 * τ ^ 2 := by
  have hstep := abs_projGradStep_constraint_sub_le (C := C) (C' := C') (gradJ := gradJ)
    (normalC := normalC) (φ := φ) (τ := τ) (L := (L : ℝ)) hτ (fun t _ ↦ hC _) hN (fun t ht ↦ by
      have hdist := hL.dist_le_mul (φ - t • tangentProj1 (normalC φ) (gradJ φ)) φ
      rw [dist_eq_norm, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg ht.1] at hdist
      simpa [mul_assoc] using hdist)
  have hnorm : ‖tangentProj1 (normalC φ) (gradJ φ)‖ ^ 2 ≤ ‖gradJ φ‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
      (norm_tangentProj1_le (normalC φ) (gradJ φ))
  have hLnn : (0 : ℝ) ≤ (L : ℝ) / 2 := div_nonneg L.coe_nonneg (by norm_num)
  exact hstep.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnorm hLnn)
    (sq_nonneg τ))

/-- Cumulative `N`-step constraint drift bound for `projGradFlow` by induction over steps
`n < N`. -/
theorem abs_projGradFlow_constraint_sub_le {C : Y → ℝ} {C' : Y → Y →L[ℝ] ℝ}
    {gradJ normalC : Y → Y} {τ : ℕ → ℝ} {φ₀ : Y} {L : NNReal}
    (hτ : ∀ n, 0 ≤ τ n) (hC : ∀ ψ, HasFDerivAt C (C' ψ) ψ)
    (hN : ∀ ψ, normalC ψ = rieszRepresenter (C' ψ)) (hL : LipschitzWith L C') :
    ∀ N : ℕ, |C (projGradFlow gradJ normalC τ φ₀ N) - C φ₀| ≤
      ∑ n ∈ Finset.range N,
        ((L : ℝ) / 2) * ‖gradJ (projGradFlow gradJ normalC τ φ₀ n)‖ ^ 2 * τ n ^ 2 := by
  intro N
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ, projGradFlow_succ]
      have hstep := abs_projGradStep_constraint_sub_le_of_lipschitz
        (gradJ := gradJ) (normalC := normalC) (φ := projGradFlow gradJ normalC τ φ₀ N)
        (hτ N) hC (hN _) hL
      have htri : |C (projGradStep gradJ normalC (τ N)
          (projGradFlow gradJ normalC τ φ₀ N)) - C φ₀| ≤
          |C (projGradStep gradJ normalC (τ N) (projGradFlow gradJ normalC τ φ₀ N)) -
              C (projGradFlow gradJ normalC τ φ₀ N)| +
            |C (projGradFlow gradJ normalC τ φ₀ N) - C φ₀| := by
        simpa using abs_sub_le
          (C (projGradStep gradJ normalC (τ N) (projGradFlow gradJ normalC τ φ₀ N)))
          (C (projGradFlow gradJ normalC τ φ₀ N)) (C φ₀)
      linarith

/-- Quantitative $O(\tau^2)$ per-step drift bound for every scalar component `i : Fin m` of a
codimension-`m` constraint along `projGradStepM`, when `normalC φ i` is the Riesz representer of
`C' i φ` for each `i`. -/
theorem abs_projGradStepM_constraint_sub_le {m : ℕ} {C : Fin m → Y → ℝ}
    {C' : Fin m → Y → Y →L[ℝ] ℝ} {gradJ : Y → Y} {normalC : Y → Fin m → Y}
    {φ : Y} {τ : ℝ} {L : NNReal} (hτ : 0 ≤ τ) (i : Fin m)
    (hC : ∀ ψ, HasFDerivAt (C i) (C' i ψ) ψ)
    (hN : normalC φ i = rieszRepresenter (C' i φ))
    (hL : LipschitzWith L (C' i)) :
    |C i (projGradStepM gradJ normalC τ φ) - C i φ| ≤
      ((L : ℝ) / 2) * ‖gradJ φ‖ ^ 2 * τ ^ 2 := by
  let d : Y := tangentProjM (normalC φ) (gradJ φ)
  let γ : ℝ → Y := fun t ↦ φ - t • d
  let f : ℝ → ℝ := fun t ↦ C i (γ t) - C i φ
  let f' : ℝ → ℝ := fun t ↦ -(C' i (γ t) d)
  have hd0 : C' i φ d = 0 := by
    rw [← inner_rieszRepresenter_left (C' i φ) d, ← hN, real_inner_comm]
    exact inner_tangentProjM_normal (normalC φ) (gradJ φ) i
  have hγ : ∀ t : ℝ, HasDerivAt γ (-d) t := fun t ↦ by
    have hsmul : HasDerivAt (fun s : ℝ ↦ s • d) d t := by
      simpa using (hasDerivAt_id t).smul_const d
    convert (hasDerivAt_const t φ).sub hsmul using 1; simp
  have hf : ∀ t ∈ Icc 0 τ, HasDerivWithinAt f (f' t) (Icc 0 τ) t := fun t _ ↦ by
    have hcomp := (hC (γ t)).comp_hasDerivAt t (hγ t)
    have hval : C' i (γ t) (-d) = f' t := by simp [f', map_neg]
    rw [hval] at hcomp
    exact (hcomp.sub_const (C i φ)).hasDerivWithinAt
  have hM : ∀ t ∈ Icc 0 τ, |f' t| ≤ ((L : ℝ) * ‖d‖ ^ 2) * t ^ 1 := fun t ht ↦ by
    have hdiff : f' t = -((C' i (γ t) - C' i φ) d) := by simp [f', hd0]
    have hdist := hL.dist_le_mul (γ t) φ
    rw [dist_eq_norm, dist_eq_norm, show γ t - φ = -(t • d) by simp [γ], norm_neg, norm_smul,
      Real.norm_of_nonneg ht.1] at hdist
    rw [hdiff, abs_neg, pow_one]
    calc
      |(C' i (γ t) - C' i φ) d| = ‖(C' i (γ t) - C' i φ) d‖ := rfl
      _ ≤ ‖C' i (γ t) - C' i φ‖ * ‖d‖ := ContinuousLinearMap.le_opNorm _ d
      _ ≤ ((L : ℝ) * (t * ‖d‖)) * ‖d‖ := mul_le_mul_of_nonneg_right hdist (norm_nonneg d)
      _ = ((L : ℝ) * ‖d‖ ^ 2) * t := by ring
  have hbound := abs_sub_le_pow_of_hasDerivWithinAt (k := 1) hτ hf (by simp [f, γ]) hM
  have hfτ : f τ = C i (projGradStepM gradJ normalC τ φ) - C i φ := by
    simp [f, γ, projGradStepM_def, d]
  rw [hfτ] at hbound
  have hnorm : ‖d‖ ^ 2 ≤ ‖gradJ φ‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (norm_tangentProjM_le (normalC φ) (gradJ φ))
  have hLnn : (0 : ℝ) ≤ (L : ℝ) / 2 := div_nonneg L.coe_nonneg (by norm_num)
  calc
    |C i (projGradStepM gradJ normalC τ φ) - C i φ|
        ≤ ((L : ℝ) * ‖d‖ ^ 2 / ((1 : ℕ) + 1 : ℝ)) * τ ^ (1 + 1) := hbound
    _ = ((L : ℝ) / 2) * ‖d‖ ^ 2 * τ ^ 2 := by ring
    _ ≤ ((L : ℝ) / 2) * ‖gradJ φ‖ ^ 2 * τ ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnorm hLnn) (sq_nonneg τ)

end CompleteFlowAnalysis

end ProjectedGradientFlow

end Papers.arxiv_2312_01929
