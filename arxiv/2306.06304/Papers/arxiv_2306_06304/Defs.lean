module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santiago Badia, Wei Li, Alberto F. Martín,
   "Finite element interpolated neural networks for solving forward and inverse problems",
   arXiv:2306.06304, https://arxiv.org/abs/2306.06304v2, DOI:
   https://doi.org/10.1016/j.cma.2023.116505. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.PseudoDimension
public import TauCeti.Analysis.InnerProductSpace.LaxMilgram

import PaperLib.NumericalAnalysis.FiniteElement.Galerkin
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Variational Lifting, Nodal Finite Element Spaces, and FEINN Loss Functionals

Foundational definitions and algebraic-analytic APIs for finite element interpolated neural
networks (FEINNs) following Badia, Li, and Martín (`arXiv:2306.06304v2`):

1. **Continuous variational lifting and weak PDE residual (§2.1)**: shifted right-hand side
   functional `FiniteElement.liftedRhs`, continuous weak residual `FiniteElement.weakResidual`,
   weak lifted solution predicate `FiniteElement.IsWeakLiftedSolution`, Lax–Milgram lifted and
   full solutions `FiniteElement.weakLiftedSolution` and `FiniteElement.fullWeakSolution`, and
   the a priori stability estimate `FiniteElement.norm_weakLiftedSolution_le`.
2. **Nodal Lagrangian finite element spaces and interpolation (§2.2)**: bundled nodal finite
   element space `FiniteElement.NodalLagrangeSpace` with distinct evaluation nodes in
   `EuclideanSpace ℝ (Fin d)`, continuous nodal shape functions satisfying the Kronecker delta
   identity, linearly independent basis elements in `U`, degree-of-freedom isomorphism
   `FiniteElement.NodalLagrangeSpace.dofEquiv`, nodal interpolant
   `FiniteElement.NodalLagrangeSpace.interp`, continuous nodal interpolant
   `FiniteElement.NodalLagrangeSpace.interpCont`, injective linear pushforward
   `FiniteElement.NodalLagrangeSpace.mapLinearInj`, and planar reference-triangle `P₁` witness
   `FiniteElement.planarP1LagrangeSpace`.
3. **Discrete Petrov–Galerkin / Galerkin residual, stiffness matrix, and load vector (§2.2, §2.5)**:
   discrete residual functional `FiniteElement.discreteResidual`, discrete weak solution predicate
   `FiniteElement.IsDiscreteWeakSolution`, Petrov–Galerkin stiffness matrix
   `FiniteElement.feStiffnessMatrix`, lifted load vector `FiniteElement.feLoadVec`, residual
   coordinate vector `FiniteElement.discreteResidualCoord` and Euclidean representation
   `FiniteElement.discreteResidualEuclid`, dual coordinate equivalence
   `FiniteElement.dualCoordEquiv`, and the algebraic residual identity
   `FiniteElement.discreteResidualCoord_elemOfDofs`.
4. **Parameterized neural networks and FEINN forward and inverse losses (§2.3, §2.4, §4)**:
   Euclidean-parameterized network realizations `NeuralNetwork.ANNChain.paramRealizeEuclid` and
   `NeuralNetwork.ANNChain.paramRealizeScalar` with joint continuity and architecture surjectivity,
   nodal degree-of-freedom evaluation `FiniteElement.nodalDofMap`, lifted FEINN trial state
   `FiniteElement.feinnFullState`, forward loss functionals `FiniteElement.feinnLoss` and
   `FiniteElement.feinnParamLoss`, and PDE-constrained inverse penalty functionals
   `FiniteElement.feinnInverseLoss` and `FiniteElement.feinnInverseStateLoss`.

## Main declarations

* `FiniteElement.liftedRhs`, `FiniteElement.weakResidual`, `FiniteElement.IsWeakLiftedSolution`,
  `FiniteElement.weakLiftedSolution`, `FiniteElement.fullWeakSolution`,
  `FiniteElement.norm_weakLiftedSolution_le`
* `FiniteElement.NodalLagrangeSpace`, `FiniteElement.NodalLagrangeSpace.space`,
  `FiniteElement.NodalLagrangeSpace.basis`, `FiniteElement.NodalLagrangeSpace.dofEquiv`,
  `FiniteElement.NodalLagrangeSpace.elemOfDofs`, `FiniteElement.NodalLagrangeSpace.elemCont`,
  `FiniteElement.NodalLagrangeSpace.interp`, `FiniteElement.NodalLagrangeSpace.interpCont`,
  `FiniteElement.NodalLagrangeSpace.mapLinearInj`, `FiniteElement.planarP1LagrangeSpace`
* `FiniteElement.discreteResidual`, `FiniteElement.IsDiscreteWeakSolution`,
  `FiniteElement.feStiffnessMatrix`, `FiniteElement.feLoadVec`,
  `FiniteElement.discreteResidualCoord`, `FiniteElement.discreteResidualEuclid`,
  `FiniteElement.dualCoordEquiv`, `FiniteElement.discreteResidualCoord_elemOfDofs`
* `NeuralNetwork.ANNChain.paramRealizeEuclid`, `NeuralNetwork.ANNChain.paramRealizeScalar`,
  `NeuralNetwork.ANNChain.exists_paramRealizeScalar_eq_of_dims_eq`
* `FiniteElement.nodalDofMap`, `FiniteElement.feinnFullState`, `FiniteElement.feinnLoss`,
  `FiniteElement.feinnParamLoss`, `FiniteElement.feinnInverseLoss`,
  `FiniteElement.feinnInverseStateLoss`

All declarations below live inside `namespace Papers.arxiv_2306_06304`.

## Source correspondence

* `method-forward.tex`:
  * `\label{subsec:cont-prob}`,
    `\label{eq:conv_diff_react_weak_residual}`: `FiniteElement.liftedRhs`,
    `FiniteElement.weakResidual`, `FiniteElement.IsWeakLiftedSolution`,
    `FiniteElement.weakLiftedSolution`, `FiniteElement.fullWeakSolution`,
    `FiniteElement.norm_weakLiftedSolution_le`
  * `\label{sec:fem-appr}`,
    `\label{subsec:forward_loss}`: `FiniteElement.NodalLagrangeSpace`,
    `FiniteElement.NodalLagrangeSpace.interp`, `FiniteElement.discreteResidual`,
    `FiniteElement.IsDiscreteWeakSolution`, `FiniteElement.feStiffnessMatrix`,
    `FiniteElement.feLoadVec`, `FiniteElement.discreteResidualCoord`,
    `FiniteElement.discreteResidualEuclid`, `FiniteElement.dualCoordEquiv`,
    `FiniteElement.discreteResidualCoord_elemOfDofs`
  * `\label{subsec:nns}`, `\label{eq:nn_structure}`:
    `NeuralNetwork.ANNChain.paramRealizeEuclid`, `NeuralNetwork.ANNChain.paramRealizeScalar`,
    `NeuralNetwork.ANNChain.exists_paramRealizeScalar_eq_of_dims_eq`
  * `\label{subsec:feinns}`, `\label{eq:feinn_forward_loss}`:
    `FiniteElement.nodalDofMap`, `FiniteElement.feinnFullState`,
    `FiniteElement.feinnLoss`, `FiniteElement.feinnParamLoss`
* `method-inverse.tex`:
  * `\label{sec:method_inverse}`, `\label{eq:inverse_loss}`:
    `FiniteElement.feinnInverseLoss`, `FiniteElement.feinnInverseStateLoss`

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2306_06304

/-! ### 1. Continuous Variational Lifting and Weak PDE Residual (§2.1) -/

namespace FiniteElement

section ContinuousLifting

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- The Dirichlet-lifted right-hand side functional `v ↦ ℓ v.1 - a u_bar v.1` on the zero-trace
test subspace `U_tilde`. -/
def liftedRhs (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U)
    (U_tilde : Submodule ℝ U) (u_bar : U) : StrongDual ℝ U_tilde :=
  (ℓ - a u_bar).comp U_tilde.subtypeL

theorem liftedRhs_def (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U)
    (U_tilde : Submodule ℝ U) (u_bar : U) :
    liftedRhs a ℓ U_tilde u_bar = (ℓ - a u_bar).comp U_tilde.subtypeL :=
  rfl

@[simp, grind =]
theorem liftedRhs_apply (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U)
    (U_tilde : Submodule ℝ U) (u_bar : U) (v : U_tilde) :
    liftedRhs a ℓ U_tilde u_bar v = ℓ v.1 - a u_bar v.1 :=
  rfl

@[simp, grind =]
theorem liftedRhs_zero_right (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U)
    (U_tilde : Submodule ℝ U) :
    liftedRhs a ℓ U_tilde 0 = ℓ.comp U_tilde.subtypeL := by
  ext v
  simp

/-- Dual operator-norm bound `‖liftedRhs a ℓ U_tilde u_bar‖ ≤ ‖ℓ‖ + ‖a‖ * ‖u_bar‖`. -/
theorem norm_liftedRhs_le (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U)
    (U_tilde : Submodule ℝ U) (u_bar : U) :
    ‖liftedRhs a ℓ U_tilde u_bar‖ ≤ ‖ℓ‖ + ‖a‖ * ‖u_bar‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [liftedRhs_apply, Real.norm_eq_abs]
  have hℓ : |ℓ v.1| ≤ ‖ℓ‖ * ‖v‖ := by
    simpa only [Real.norm_eq_abs, Submodule.norm_coe] using ℓ.le_opNorm v.1
  have ha : |a u_bar v.1| ≤ ‖a‖ * ‖u_bar‖ * ‖v‖ := by
    simpa only [Real.norm_eq_abs, Submodule.norm_coe] using a.le_opNorm₂ u_bar v.1
  calc
    |ℓ v.1 - a u_bar v.1| ≤ |ℓ v.1| + |a u_bar v.1| := abs_sub _ _
    _ ≤ ‖ℓ‖ * ‖v‖ + ‖a‖ * ‖u_bar‖ * ‖v‖ := add_le_add hℓ ha
    _ = (‖ℓ‖ + ‖a‖ * ‖u_bar‖) * ‖v‖ := by ring

/-- The continuous weak PDE residual functional `v ↦ ℓ v.1 - a (u_bar + u_tilde.1) v.1` in
`StrongDual ℝ U_tilde` associated with a Dirichlet lifting `u_bar` and zero-trace trial state
`u_tilde : U_tilde`. -/
def weakResidual (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U)
    (U_tilde : Submodule ℝ U) (u_bar : U) (u_tilde : U_tilde) : StrongDual ℝ U_tilde :=
  (ℓ - a (u_bar + u_tilde.1)).comp U_tilde.subtypeL

theorem weakResidual_def (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U)
    (U_tilde : Submodule ℝ U) (u_bar : U) (u_tilde : U_tilde) :
    weakResidual a ℓ U_tilde u_bar u_tilde =
      (ℓ - a (u_bar + u_tilde.1)).comp U_tilde.subtypeL :=
  rfl

@[simp, grind =]
theorem weakResidual_apply (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U)
    (U_tilde : Submodule ℝ U) (u_bar : U) (u_tilde v : U_tilde) :
    weakResidual a ℓ U_tilde u_bar u_tilde v = ℓ v.1 - a (u_bar + u_tilde.1) v.1 :=
  rfl

/-- Decomposition of `weakResidual` into `liftedRhs` minus the restricted bilinear action of
`u_tilde`. -/
theorem weakResidual_eq_liftedRhs_sub (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U)
    (U_tilde : Submodule ℝ U) (u_bar : U) (u_tilde : U_tilde) :
    weakResidual a ℓ U_tilde u_bar u_tilde =
      liftedRhs a ℓ U_tilde u_bar - (a u_tilde.1).comp U_tilde.subtypeL := by
  ext v
  simp only [weakResidual_apply, sub_apply, liftedRhs_apply,
    ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, map_add, add_apply]
  ring

/-- Difference of two continuous weak residuals cancels both `ℓ` and the Dirichlet lifting
`u_bar`. -/
theorem weakResidual_sub_weakResidual (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U)
    (U_tilde : Submodule ℝ U) (u_bar : U) (u₁ u₂ : U_tilde) :
    weakResidual a ℓ U_tilde u_bar u₁ - weakResidual a ℓ U_tilde u_bar u₂ =
      (a (u₂.1 - u₁.1)).comp U_tilde.subtypeL := by
  ext v
  simp only [sub_apply, weakResidual_apply, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply, map_add, map_sub, add_apply]
  ring

/-- Vanishing of `weakResidual` is equivalent to the lifted variational equation on `U_tilde`. -/
theorem weakResidual_eq_zero_iff (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U)
    (U_tilde : Submodule ℝ U) (u_bar : U) (u_tilde : U_tilde) :
    weakResidual a ℓ U_tilde u_bar u_tilde = 0 ↔
      ∀ v ∈ U_tilde, a u_tilde.1 v = ℓ v - a u_bar v := by
  rw [ContinuousLinearMap.ext_iff]
  constructor
  · intro h v hv
    have hv₀ := h ⟨v, hv⟩
    simp only [weakResidual_apply, zero_apply, map_add, add_apply] at hv₀
    linarith
  · rintro h ⟨v, hv⟩
    have hv₀ := h v hv
    simp only [weakResidual_apply, zero_apply, map_add, add_apply]
    linarith

/-- Variational weak-solution predicate for the Dirichlet-lifted homogeneous trial component
`u_tilde : U_tilde`: `a(u_tilde, v) = ℓ(v) - a(u_bar, v)` for all `v ∈ U_tilde`. -/
def IsWeakLiftedSolution (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U)
    (U_tilde : Submodule ℝ U) (u_bar : U) (u_tilde : U_tilde) : Prop :=
  ∀ v ∈ U_tilde, a u_tilde.1 v = ℓ v - a u_bar v

theorem isWeakLiftedSolution_def (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U)
    (U_tilde : Submodule ℝ U) (u_bar : U) (u_tilde : U_tilde) :
    IsWeakLiftedSolution a ℓ U_tilde u_bar u_tilde =
      (∀ v ∈ U_tilde, a u_tilde.1 v = ℓ v - a u_bar v) :=
  rfl

@[simp, grind =]
theorem isWeakLiftedSolution_iff {a : U →L[ℝ] U →L[ℝ] ℝ} {ℓ : StrongDual ℝ U}
    {U_tilde : Submodule ℝ U} {u_bar : U} {u_tilde : U_tilde} :
    IsWeakLiftedSolution a ℓ U_tilde u_bar u_tilde ↔
      ∀ v ∈ U_tilde, a u_tilde.1 v = ℓ v - a u_bar v :=
  Iff.rfl

/-- `u_tilde` satisfies the lifted variational form if and only if its weak PDE residual vanishes
in `StrongDual ℝ U_tilde`. -/
theorem isWeakLiftedSolution_iff_weakResidual_eq_zero (a : U →L[ℝ] U →L[ℝ] ℝ)
    (ℓ : StrongDual ℝ U) (U_tilde : Submodule ℝ U) (u_bar : U) (u_tilde : U_tilde) :
    IsWeakLiftedSolution a ℓ U_tilde u_bar u_tilde ↔
      weakResidual a ℓ U_tilde u_bar u_tilde = 0 :=
  isWeakLiftedSolution_iff.trans (weakResidual_eq_zero_iff a ℓ U_tilde u_bar u_tilde).symm

end ContinuousLifting

section CompleteLifting

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {a : U →L[ℝ] U →L[ℝ] ℝ} {U_tilde : Submodule ℝ U} [CompleteSpace U_tilde]

/-- The unique Lax–Milgram zero-trace weak solution `u_tilde : U_tilde` solving
`a(u_tilde, v) = ℓ(v) - a(u_bar, v)` for all `v ∈ U_tilde` when the restricted form on `U_tilde`
is coercive. -/
def weakLiftedSolution (ha : IsCoercive (a.bilinearComp U_tilde.subtypeL U_tilde.subtypeL))
    (ℓ : StrongDual ℝ U) (u_bar : U) : U_tilde :=
  ha.solutionOfFunctional (liftedRhs a ℓ U_tilde u_bar)

theorem weakLiftedSolution_def
    (ha : IsCoercive (a.bilinearComp U_tilde.subtypeL U_tilde.subtypeL))
    (ℓ : StrongDual ℝ U) (u_bar : U) :
    weakLiftedSolution ha ℓ u_bar = ha.solutionOfFunctional (liftedRhs a ℓ U_tilde u_bar) :=
  rfl

/-- The full lifted weak solution `u = u_bar + u_tilde ∈ U` satisfying the inhomogeneous Dirichlet
data carried by `u_bar`. -/
def fullWeakSolution (ha : IsCoercive (a.bilinearComp U_tilde.subtypeL U_tilde.subtypeL))
    (ℓ : StrongDual ℝ U) (u_bar : U) : U :=
  u_bar + (weakLiftedSolution ha ℓ u_bar).1

theorem fullWeakSolution_def
    (ha : IsCoercive (a.bilinearComp U_tilde.subtypeL U_tilde.subtypeL))
    (ℓ : StrongDual ℝ U) (u_bar : U) :
    fullWeakSolution ha ℓ u_bar = u_bar + (weakLiftedSolution ha ℓ u_bar).1 :=
  rfl

/-- `weakLiftedSolution ha ℓ u_bar` satisfies the lifted variational problem on `U_tilde`. -/
theorem isWeakLiftedSolution_weakLiftedSolution
    (ha : IsCoercive (a.bilinearComp U_tilde.subtypeL U_tilde.subtypeL))
    (ℓ : StrongDual ℝ U) (u_bar : U) :
    IsWeakLiftedSolution a ℓ U_tilde u_bar (weakLiftedSolution ha ℓ u_bar) := by
  rw [isWeakLiftedSolution_iff, weakLiftedSolution_def]
  intro v hv
  have h := ha.apply_solutionOfFunctional_eq (liftedRhs a ℓ U_tilde u_bar) ⟨v, hv⟩
  simpa only [ContinuousLinearMap.bilinearComp_apply, Submodule.subtypeL_apply,
    liftedRhs_apply] using h

/-- Uniqueness of the zero-trace lifted weak solution under coercivity on `U_tilde`. -/
theorem eq_weakLiftedSolution
    (ha : IsCoercive (a.bilinearComp U_tilde.subtypeL U_tilde.subtypeL))
    {ℓ : StrongDual ℝ U} {u_bar : U} {u_tilde : U_tilde}
    (hu : IsWeakLiftedSolution a ℓ U_tilde u_bar u_tilde) :
    u_tilde = weakLiftedSolution ha ℓ u_bar := by
  rw [weakLiftedSolution_def]
  refine ha.eq_solutionOfFunctional fun v ↦ ?_
  simpa only [ContinuousLinearMap.bilinearComp_apply, Submodule.subtypeL_apply,
    liftedRhs_apply] using isWeakLiftedSolution_iff.mp hu v.1 v.2

/-- Existence and uniqueness of `u_tilde : U_tilde` solving `IsWeakLiftedSolution` when `a` is
coercive on `U_tilde`. -/
theorem existsUnique_isWeakLiftedSolution
    (ha : IsCoercive (a.bilinearComp U_tilde.subtypeL U_tilde.subtypeL))
    (ℓ : StrongDual ℝ U) (u_bar : U) :
    ∃! u_tilde : U_tilde, IsWeakLiftedSolution a ℓ U_tilde u_bar u_tilde :=
  ⟨weakLiftedSolution ha ℓ u_bar, isWeakLiftedSolution_weakLiftedSolution ha ℓ u_bar,
    fun _ hu ↦ eq_weakLiftedSolution ha hu⟩

@[simp, grind =]
theorem weakResidual_weakLiftedSolution
    (ha : IsCoercive (a.bilinearComp U_tilde.subtypeL U_tilde.subtypeL))
    (ℓ : StrongDual ℝ U) (u_bar : U) :
    weakResidual a ℓ U_tilde u_bar (weakLiftedSolution ha ℓ u_bar) = 0 :=
  (isWeakLiftedSolution_iff_weakResidual_eq_zero a ℓ U_tilde u_bar _).mp
    (isWeakLiftedSolution_weakLiftedSolution ha ℓ u_bar)

@[simp]
theorem fullWeakSolution_sub_u_bar_mem
    (ha : IsCoercive (a.bilinearComp U_tilde.subtypeL U_tilde.subtypeL))
    (ℓ : StrongDual ℝ U) (u_bar : U) :
    fullWeakSolution ha ℓ u_bar - u_bar ∈ U_tilde := by
  rw [fullWeakSolution_def, add_sub_cancel_left]
  exact (weakLiftedSolution ha ℓ u_bar).2

@[simp, grind =]
theorem apply_fullWeakSolution_eq
    (ha : IsCoercive (a.bilinearComp U_tilde.subtypeL U_tilde.subtypeL))
    (ℓ : StrongDual ℝ U) (u_bar : U) {v : U} (hv : v ∈ U_tilde) :
    a (fullWeakSolution ha ℓ u_bar) v = ℓ v := by
  have h := isWeakLiftedSolution_iff.mp
    (isWeakLiftedSolution_weakLiftedSolution ha ℓ u_bar) v hv
  rw [fullWeakSolution_def, map_add, add_apply]
  linarith

/-- Lax–Milgram a priori stability bound for the zero-trace weak lifted solution:
`‖weakLiftedSolution ha ℓ u_bar‖ ≤ (‖ℓ‖ + ‖a‖ * ‖u_bar‖) / γ` when `a(v, v) ≥ γ ‖v‖²` on `U_tilde`
with `γ > 0`. -/
theorem norm_weakLiftedSolution_le
    (ha : IsCoercive (a.bilinearComp U_tilde.subtypeL U_tilde.subtypeL))
    (ℓ : StrongDual ℝ U) (u_bar : U) {γ : ℝ} (hγ : 0 < γ)
    (hcoer : ∀ v : U_tilde, γ * ‖v‖ ^ 2 ≤ a v.1 v.1) :
    ‖weakLiftedSolution ha ℓ u_bar‖ ≤ (‖ℓ‖ + ‖a‖ * ‖u_bar‖) / γ := by
  rw [weakLiftedSolution_def]
  have h1 : ‖ha.solutionOfFunctional (liftedRhs a ℓ U_tilde u_bar)‖ ≤
      ‖liftedRhs a ℓ U_tilde u_bar‖ / γ :=
    ha.norm_solutionOfFunctional_le hγ
      (fun v ↦ by simpa only [ContinuousLinearMap.bilinearComp_apply, Submodule.subtypeL_apply]
        using hcoer v)
      (liftedRhs a ℓ U_tilde u_bar)
  exact h1.trans (div_le_div_of_nonneg_right (norm_liftedRhs_le a ℓ U_tilde u_bar) hγ.le)

end CompleteLifting

/-! ### 2. Nodal Lagrangian Finite Element Space and Interpolant (§2.2) -/

/-- A nodal Lagrangian finite element space in `ℝ^d` with `N` degrees of freedom embedded in a
real vector space `U`, coupling distinct evaluation nodes `node : Fin N → ℝ^d`, continuous
pointwise nodal shape functions `shapeCont` satisfying the Kronecker delta relation at the nodes,
and linearly independent basis elements `shape : Fin N → U`. -/
@[ext]
structure NodalLagrangeSpace (d N : ℕ) (U : Type*) [AddCommGroup U] [Module ℝ U] where
  /-- Lagrangian evaluation nodes `n_i ∈ ℝ^d`. -/
  node : Fin N → EuclideanSpace ℝ (Fin d)
  /-- Distinctness of the Lagrangian nodes. -/
  node_injective : Function.Injective node
  /-- Continuous point-evaluable nodal shape functions `φ^i : ℝ^d → ℝ`. -/
  shapeCont : Fin N → EuclideanSpace ℝ (Fin d) → ℝ
  /-- Continuity of each nodal shape function on `ℝ^d`. -/
  continuous_shapeCont : ∀ i, Continuous (shapeCont i)
  /-- Kronecker delta property `φ^i(n_j) = δ_{ij}` at the Lagrangian nodes. -/
  shapeCont_node : ∀ i j : Fin N, shapeCont i (node j) = if i = j then 1 else 0
  /-- Abstract finite element basis elements `φ^i ∈ U`. -/
  shape : Fin N → U
  /-- Linear independence of `shape` in `U`. -/
  linearIndependent_shape : LinearIndependent ℝ shape

namespace NodalLagrangeSpace

section ModuleAPI

variable {d N : ℕ} {U : Type*} [AddCommGroup U] [Module ℝ U]
  (S : NodalLagrangeSpace d N U)

/-- Finite-dimensional subspace `U_h = span_ℝ {φ^1, ..., φ^N} ≤ U` spanned by `S.shape`. -/
def space : Submodule ℝ U :=
  Submodule.span ℝ (Set.range S.shape)

theorem space_def : S.space = Submodule.span ℝ (Set.range S.shape) :=
  rfl

@[simp]
theorem shape_mem_space (i : Fin N) : S.shape i ∈ S.space :=
  Submodule.subset_span (Set.mem_range_self i)

/-- `S.space` is finite-dimensional over `ℝ`. -/
instance finiteDimensional_space : FiniteDimensional ℝ S.space :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range S.shape)

/-- Canonical `Module.Basis (Fin N) ℝ S.space` induced by linear independence of `S.shape`. -/
def basis : Module.Basis (Fin N) ℝ S.space :=
  Module.Basis.span S.linearIndependent_shape

theorem basis_def : S.basis = Module.Basis.span S.linearIndependent_shape :=
  rfl

@[simp, grind =]
theorem coe_basis_apply (i : Fin N) : (S.basis i : U) = S.shape i :=
  congrArg Subtype.val (Module.Basis.span_apply S.linearIndependent_shape i)

@[simp, grind =]
theorem mk_shape_eq_basis (i : Fin N) (h : S.shape i ∈ S.space) :
    (⟨S.shape i, h⟩ : S.space) = S.basis i := by
  ext
  exact (S.coe_basis_apply i).symm

/-- Every element of `S.space` is a real linear combination `∑ i, c i • S.shape i`. -/
theorem mem_space_iff {u : U} :
    u ∈ S.space ↔ ∃ c : Fin N → ℝ, ∑ i : Fin N, c i • S.shape i = u := by
  constructor
  · intro hu
    refine ⟨S.basis.equivFun ⟨u, hu⟩, ?_⟩
    have hval := congrArg S.space.subtype (S.basis.sum_equivFun ⟨u, hu⟩)
    simpa only [map_sum, map_smul, Submodule.subtype_apply, S.coe_basis_apply] using hval
  · rintro ⟨c, rfl⟩
    exact Submodule.sum_mem S.space fun i _ ↦ S.space.smul_mem (c i) (S.shape_mem_space i)

open Module in
/-- Dimension of `S.space` equals the number of degrees of freedom `N`. -/
theorem finrank_space : finrank ℝ S.space = N := by
  rw [finrank_eq_card_basis S.basis, Fintype.card_fin]

/-- Linear isomorphism `S.space ≃ₗ[ℝ] (Fin N → ℝ)` mapping a finite element function to its
vector of nodal degrees of freedom. -/
def dofEquiv : S.space ≃ₗ[ℝ] (Fin N → ℝ) :=
  S.basis.equivFun

theorem dofEquiv_def : S.dofEquiv = S.basis.equivFun :=
  rfl

@[simp, grind =]
theorem dofEquiv_basis (i : Fin N) : S.dofEquiv (S.basis i) = Pi.single i 1 := by
  ext j
  simp [dofEquiv_def, Pi.single_apply, eq_comm]

theorem dofEquiv_mk_shape (i : Fin N) {h : S.shape i ∈ S.space} :
    S.dofEquiv ⟨S.shape i, h⟩ = Pi.single i 1 := by
  simp

theorem dofEquiv_mk_shape_apply (i j : Fin N) {h : S.shape i ∈ S.space} :
    S.dofEquiv ⟨S.shape i, h⟩ j = if j = i then 1 else 0 := by
  simp [Pi.single_apply]

/-- Synthesis map assembling a degree-of-freedom vector `c : Fin N → ℝ` into the finite element
function `∑ i, c i • S.shape i ∈ U`. -/
def elemOfDofs (c : Fin N → ℝ) : U :=
  ∑ i : Fin N, c i • S.shape i

theorem elemOfDofs_def (c : Fin N → ℝ) : S.elemOfDofs c = ∑ i : Fin N, c i • S.shape i :=
  rfl

@[simp]
theorem elemOfDofs_mem_space (c : Fin N → ℝ) : S.elemOfDofs c ∈ S.space :=
  Submodule.sum_mem S.space fun i _ ↦ S.space.smul_mem (c i) (S.shape_mem_space i)

@[simp, grind =]
theorem elemOfDofs_zero : S.elemOfDofs 0 = 0 := by
  simp [elemOfDofs_def]

theorem elemOfDofs_add (c₁ c₂ : Fin N → ℝ) :
    S.elemOfDofs (c₁ + c₂) = S.elemOfDofs c₁ + S.elemOfDofs c₂ := by
  simp [elemOfDofs_def, add_smul, Finset.sum_add_distrib]

theorem elemOfDofs_smul (r : ℝ) (c : Fin N → ℝ) :
    S.elemOfDofs (r • c) = r • S.elemOfDofs c := by
  simp [elemOfDofs_def, mul_smul, Finset.smul_sum]

theorem elemOfDofs_sub (c₁ c₂ : Fin N → ℝ) :
    S.elemOfDofs (c₁ - c₂) = S.elemOfDofs c₁ - S.elemOfDofs c₂ := by
  simp [elemOfDofs_def, sub_smul, Finset.sum_sub_distrib]

@[simp, grind =]
theorem dofEquiv_elemOfDofs (c : Fin N → ℝ) {h : S.elemOfDofs c ∈ S.space} :
    S.dofEquiv ⟨S.elemOfDofs c, h⟩ = c := by
  have heq : (⟨S.elemOfDofs c, h⟩ : S.space) = ∑ i : Fin N, c i • S.basis i := by
    ext
    simp [elemOfDofs_def]
  rw [heq, map_sum]
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

@[simp, grind =]
theorem elemOfDofs_dofEquiv (u_h : S.space) :
    S.elemOfDofs (S.dofEquiv u_h) = u_h.1 := by
  rw [elemOfDofs_def, dofEquiv_def]
  have hval := congrArg S.space.subtype (S.basis.sum_equivFun u_h)
  simpa only [map_sum, map_smul, Submodule.subtype_apply, S.coe_basis_apply] using hval

/-- Injectivity of the degree-of-freedom synthesis map `S.elemOfDofs`. -/
theorem elemOfDofs_injective : Function.Injective S.elemOfDofs := by
  intro c₁ c₂ h
  have hsub : (⟨S.elemOfDofs c₁, S.elemOfDofs_mem_space c₁⟩ : S.space) =
      ⟨S.elemOfDofs c₂, S.elemOfDofs_mem_space c₂⟩ := Subtype.ext h
  simpa using congrArg S.dofEquiv hsub

/-- Pointwise continuous representation `x ↦ ∑ i, c i * S.shapeCont i x` of the finite element
function with degree-of-freedom vector `c`. -/
def elemCont (c : Fin N → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin N, c i * S.shapeCont i x

theorem elemCont_def (c : Fin N → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    S.elemCont c x = ∑ i : Fin N, c i * S.shapeCont i x :=
  rfl

/-- Every continuous nodal expansion `S.elemCont c` is continuous on `ℝ^d`. -/
theorem continuous_elemCont (c : Fin N → ℝ) : Continuous (S.elemCont c) := by
  have hcont := S.continuous_shapeCont
  change Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ ∑ i : Fin N, c i * S.shapeCont i x
  fun_prop

@[simp, grind =]
theorem elemCont_node (c : Fin N → ℝ) (j : Fin N) :
    S.elemCont c (S.node j) = c j := by
  simp [elemCont_def, S.shapeCont_node]

@[simp, grind =]
theorem elemCont_zero : S.elemCont 0 = 0 := by
  ext x
  simp [elemCont_def]

theorem elemCont_add (c₁ c₂ : Fin N → ℝ) :
    S.elemCont (c₁ + c₂) = S.elemCont c₁ + S.elemCont c₂ := by
  ext x
  simp [elemCont_def, add_mul, Finset.sum_add_distrib]

theorem elemCont_smul (r : ℝ) (c : Fin N → ℝ) :
    S.elemCont (r • c) = r • S.elemCont c := by
  ext x
  simp [elemCont_def, mul_assoc, Finset.mul_sum]

theorem elemCont_sub (c₁ c₂ : Fin N → ℝ) :
    S.elemCont (c₁ - c₂) = S.elemCont c₁ - S.elemCont c₂ := by
  ext x
  simp [elemCont_def, sub_mul, Finset.sum_sub_distrib]

/-- Nodal Lagrangian finite element interpolant `π_h(w) = ∑_{i=1}^N w(n_i) φ^i ∈ U`. -/
def interp (w : EuclideanSpace ℝ (Fin d) → ℝ) : U :=
  S.elemOfDofs (fun i ↦ w (S.node i))

theorem interp_def (w : EuclideanSpace ℝ (Fin d) → ℝ) :
    S.interp w = S.elemOfDofs (fun i ↦ w (S.node i)) :=
  rfl

theorem interp_eq_sum (w : EuclideanSpace ℝ (Fin d) → ℝ) :
    S.interp w = ∑ i : Fin N, w (S.node i) • S.shape i :=
  rfl

@[simp]
theorem interp_mem_space (w : EuclideanSpace ℝ (Fin d) → ℝ) : S.interp w ∈ S.space :=
  S.elemOfDofs_mem_space _

@[simp, grind =]
theorem dofEquiv_interp (w : EuclideanSpace ℝ (Fin d) → ℝ) {h : S.interp w ∈ S.space} :
    S.dofEquiv ⟨S.interp w, h⟩ = fun i ↦ w (S.node i) :=
  S.dofEquiv_elemOfDofs _

@[simp, grind =]
theorem interp_zero : S.interp 0 = 0 :=
  S.elemOfDofs_zero

theorem interp_add (w₁ w₂ : EuclideanSpace ℝ (Fin d) → ℝ) :
    S.interp (w₁ + w₂) = S.interp w₁ + S.interp w₂ :=
  S.elemOfDofs_add _ _

theorem interp_smul (r : ℝ) (w : EuclideanSpace ℝ (Fin d) → ℝ) :
    S.interp (r • w) = r • S.interp w :=
  S.elemOfDofs_smul r _

theorem interp_sub (w₁ w₂ : EuclideanSpace ℝ (Fin d) → ℝ) :
    S.interp (w₁ - w₂) = S.interp w₁ - S.interp w₂ :=
  S.elemOfDofs_sub _ _

/-- Two functions agreeing at every Lagrangian node have identical nodal interpolants. -/
theorem interp_congr_nodes {w₁ w₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : ∀ i : Fin N, w₁ (S.node i) = w₂ (S.node i)) :
    S.interp w₁ = S.interp w₂ := by
  rw [interp_def, interp_def]
  congr 1
  exact funext h

/-- Exact nodal characterization of `S.interp`: `π_h(w) = ∑_i c_i φ^i` if and only if
`w(n_i) = c_i` at every Lagrangian node `n_i`. -/
theorem interp_eq_elemOfDofs_iff {w : EuclideanSpace ℝ (Fin d) → ℝ} {c : Fin N → ℝ} :
    S.interp w = S.elemOfDofs c ↔ ∀ i : Fin N, w (S.node i) = c i := by
  rw [interp_def, S.elemOfDofs_injective.eq_iff, funext_iff]

@[simp, grind =]
theorem interp_elemCont (c : Fin N → ℝ) : S.interp (S.elemCont c) = S.elemOfDofs c := by
  rw [interp_eq_elemOfDofs_iff]
  exact S.elemCont_node c

/-- Recovering any finite element function `u_h ∈ S.space` by nodal interpolation of its
continuous nodal representation `S.elemCont (S.dofEquiv u_h)`. -/
theorem interp_elemCont_dofEquiv (u_h : S.space) :
    S.interp (S.elemCont (S.dofEquiv u_h)) = u_h.1 := by
  rw [S.interp_elemCont, S.elemOfDofs_dofEquiv]

/-- Pointwise continuous nodal interpolant `x ↦ ∑ i, w(n_i) φ^i(x)` on `ℝ^d`. -/
def interpCont (w : EuclideanSpace ℝ (Fin d) → ℝ) : EuclideanSpace ℝ (Fin d) → ℝ :=
  S.elemCont (fun i ↦ w (S.node i))

theorem interpCont_def (w : EuclideanSpace ℝ (Fin d) → ℝ) :
    S.interpCont w = S.elemCont (fun i ↦ w (S.node i)) :=
  rfl

/-- Continuity of the pointwise nodal interpolant `S.interpCont w` on `ℝ^d`. -/
theorem continuous_interpCont (w : EuclideanSpace ℝ (Fin d) → ℝ) :
    Continuous (S.interpCont w) :=
  S.continuous_elemCont _

@[simp, grind =]
theorem interpCont_node (w : EuclideanSpace ℝ (Fin d) → ℝ) (j : Fin N) :
    S.interpCont w (S.node j) = w (S.node j) :=
  S.elemCont_node _ j

@[simp, grind =]
theorem interp_interpCont (w : EuclideanSpace ℝ (Fin d) → ℝ) :
    S.interp (S.interpCont w) = S.interp w := by
  rw [interpCont_def, S.interp_elemCont, interp_def]

/-- Pushforward of a `NodalLagrangeSpace` along an injective `ℝ`-linear map `f : U →ₗ[ℝ] V`,
preserving nodes and continuous shape functions while mapping `shape i ↦ f (shape i)`. -/
def mapLinearInj {V : Type*} [AddCommGroup V] [Module ℝ V]
    (f : U →ₗ[ℝ] V) (hf : Function.Injective f) : NodalLagrangeSpace d N V where
  node := S.node
  node_injective := S.node_injective
  shapeCont := S.shapeCont
  continuous_shapeCont := S.continuous_shapeCont
  shapeCont_node := S.shapeCont_node
  shape i := f (S.shape i)
  linearIndependent_shape := S.linearIndependent_shape.map' f (LinearMap.ker_eq_bot.mpr hf)

@[simp, grind =]
theorem node_mapLinearInj {V : Type*} [AddCommGroup V] [Module ℝ V]
    (f : U →ₗ[ℝ] V) (hf : Function.Injective f) :
    (S.mapLinearInj f hf).node = S.node :=
  rfl

@[simp, grind =]
theorem shapeCont_mapLinearInj {V : Type*} [AddCommGroup V] [Module ℝ V]
    (f : U →ₗ[ℝ] V) (hf : Function.Injective f) :
    (S.mapLinearInj f hf).shapeCont = S.shapeCont :=
  rfl

@[simp, grind =]
theorem shape_mapLinearInj {V : Type*} [AddCommGroup V] [Module ℝ V]
    (f : U →ₗ[ℝ] V) (hf : Function.Injective f) (i : Fin N) :
    (S.mapLinearInj f hf).shape i = f (S.shape i) :=
  rfl

@[simp, grind =]
theorem elemOfDofs_mapLinearInj {V : Type*} [AddCommGroup V] [Module ℝ V]
    (f : U →ₗ[ℝ] V) (hf : Function.Injective f) (c : Fin N → ℝ) :
    (S.mapLinearInj f hf).elemOfDofs c = f (S.elemOfDofs c) := by
  simp [elemOfDofs_def, map_sum, map_smul]

@[simp, grind =]
theorem interp_mapLinearInj {V : Type*} [AddCommGroup V] [Module ℝ V]
    (f : U →ₗ[ℝ] V) (hf : Function.Injective f) (w : EuclideanSpace ℝ (Fin d) → ℝ) :
    (S.mapLinearInj f hf).interp w = f (S.interp w) :=
  S.elemOfDofs_mapLinearInj f hf _

@[simp, grind =]
theorem space_mapLinearInj {V : Type*} [AddCommGroup V] [Module ℝ V]
    (f : U →ₗ[ℝ] V) (hf : Function.Injective f) :
    (S.mapLinearInj f hf).space = S.space.map f := by
  rw [space_def, space_def, Submodule.map_span, ← Set.range_comp]
  rfl

end ModuleAPI

section NormedComplete

variable {d N : ℕ} {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- Every finite-dimensional nodal finite element subspace `S.space` of a real normed space `U` is
complete. -/
instance completeSpace_space (S : NodalLagrangeSpace d N U) : CompleteSpace S.space :=
  FiniteDimensional.completeSpace ℝ S.space

end NormedComplete

end NodalLagrangeSpace

section PlanarP1Witness

/-- Vertices `(0, 0)`, `(1, 0)`, `(0, 1)` of the planar reference triangle in `ℝ²`. -/
def planarRefNode : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | ⟨0, _⟩ => WithLp.toLp 2 ![0, 0]
  | ⟨1, _⟩ => WithLp.toLp 2 ![1, 0]
  | ⟨2, _⟩ => WithLp.toLp 2 ![0, 1]

/-- Affine `P₁` nodal shape functions `1 - x₀ - x₁`, `x₀`, `x₁` on `ℝ²`. -/
def planarRefShape : Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ
  | ⟨0, _⟩ => fun x ↦ 1 - x 0 - x 1
  | ⟨1, _⟩ => fun x ↦ x 0
  | ⟨2, _⟩ => fun x ↦ x 1

@[simp, grind =]
theorem planarRefShape_node (i j : Fin 3) :
    planarRefShape i (planarRefNode j) = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> norm_num [planarRefShape, planarRefNode]

/-- Concrete planar `P₁` reference-triangle instance of `NodalLagrangeSpace` (`d = 2`, `N = 3`) in
`EuclideanSpace ℝ (Fin 2) → ℝ`, witnessing joint consistency of all nodal axioms on a
two-dimensional multi-node element. -/
def planarP1LagrangeSpace : NodalLagrangeSpace 2 3 (EuclideanSpace ℝ (Fin 2) → ℝ) where
  node := planarRefNode
  node_injective := by
    intro i j h
    by_contra hne
    have h1 := congrArg (planarRefShape i) h
    simp only [planarRefShape_node, ↓reduceIte, hne] at h1
    exact one_ne_zero h1
  shapeCont := planarRefShape
  continuous_shapeCont := by
    intro i
    fin_cases i
    · change Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ 1 - x.ofLp 0 - x.ofLp 1
      exact (continuous_const.sub ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _))).sub
        ((continuous_apply 1).comp (PiLp.continuous_ofLp 2 _))
    · change Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0
      exact (continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)
    · change Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 1
      exact (continuous_apply 1).comp (PiLp.continuous_ofLp 2 _)
  shapeCont_node := planarRefShape_node
  shape := planarRefShape
  linearIndependent_shape := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have hev := congrFun hc (planarRefNode j)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      planarRefShape_node, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte] at hev
    exact hev

open Module in
/-- The planar `P₁` reference-triangle finite element space has dimension `3`. -/
@[simp]
theorem finrank_planarP1LagrangeSpace : finrank ℝ planarP1LagrangeSpace.space = 3 :=
  planarP1LagrangeSpace.finrank_space

end PlanarP1Witness

/-! ### 3. Discrete Petrov–Galerkin Residual, Stiffness Matrix, and Load Vector (§2.2, §2.5) -/

section DiscreteProblem

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- Discrete Petrov–Galerkin / Galerkin residual functional
`v_h ↦ ℓ v_h.1 - a (u_bar_h + w_h) v_h.1` in `StrongDual ℝ V_h`. -/
def discreteResidual (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U)
    (u_bar_h : U) (V_h : Submodule ℝ U) (w_h : U) : StrongDual ℝ V_h :=
  (ℓ - a (u_bar_h + w_h)).comp V_h.subtypeL

theorem discreteResidual_def (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U)
    (u_bar_h : U) (V_h : Submodule ℝ U) (w_h : U) :
    discreteResidual a ℓ u_bar_h V_h w_h = (ℓ - a (u_bar_h + w_h)).comp V_h.subtypeL :=
  rfl

@[simp, grind =]
theorem discreteResidual_apply (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U)
    (u_bar_h : U) (V_h : Submodule ℝ U) (w_h : U) (v_h : V_h) :
    discreteResidual a ℓ u_bar_h V_h w_h v_h = ℓ v_h.1 - a (u_bar_h + w_h) v_h.1 :=
  rfl

/-- Difference of two discrete residuals cancels both `ℓ` and the discrete lifting `u_bar_h`. -/
theorem discreteResidual_sub_discreteResidual (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U)
    (u_bar_h : U) (V_h : Submodule ℝ U) (w₁ w₂ : U) :
    discreteResidual a ℓ u_bar_h V_h w₁ - discreteResidual a ℓ u_bar_h V_h w₂ =
      (a (w₂ - w₁)).comp V_h.subtypeL := by
  ext v_h
  simp only [sub_apply, discreteResidual_apply, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply, map_add, map_sub, add_apply]
  ring

/-- Vanishing of `discreteResidual` on `V_h` is equivalent to the discrete weak variational
identity against all test functions `v_h ∈ V_h`. -/
theorem discreteResidual_eq_zero_iff (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U)
    (u_bar_h : U) (V_h : Submodule ℝ U) (w_h : U) :
    discreteResidual a ℓ u_bar_h V_h w_h = 0 ↔
      ∀ v_h ∈ V_h, a w_h v_h = ℓ v_h - a u_bar_h v_h := by
  rw [ContinuousLinearMap.ext_iff]
  constructor
  · intro h v_h hv_h
    have hv₀ := h ⟨v_h, hv_h⟩
    simp only [discreteResidual_apply, zero_apply, map_add, add_apply] at hv₀
    linarith
  · rintro h ⟨v_h, hv_h⟩
    have hv₀ := h v_h hv_h
    simp only [discreteResidual_apply, zero_apply, map_add, add_apply]
    linarith

/-- Discrete Petrov–Galerkin / Galerkin weak-solution predicate: `u_tilde_h ∈ U_tilde_h` and
`a(u_tilde_h, v_h) = ℓ(v_h) - a(u_bar_h, v_h)` for all `v_h ∈ V_h`. -/
def IsDiscreteWeakSolution (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U)
    (u_bar_h : U) (U_tilde_h V_h : Submodule ℝ U) (u_tilde_h : U) : Prop :=
  u_tilde_h ∈ U_tilde_h ∧ ∀ v_h ∈ V_h, a u_tilde_h v_h = ℓ v_h - a u_bar_h v_h

theorem isDiscreteWeakSolution_def (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U)
    (u_bar_h : U) (U_tilde_h V_h : Submodule ℝ U) (u_tilde_h : U) :
    IsDiscreteWeakSolution a ℓ u_bar_h U_tilde_h V_h u_tilde_h =
      (u_tilde_h ∈ U_tilde_h ∧ ∀ v_h ∈ V_h, a u_tilde_h v_h = ℓ v_h - a u_bar_h v_h) :=
  rfl

@[simp, grind =]
theorem isDiscreteWeakSolution_iff {a : U →L[ℝ] U →L[ℝ] ℝ} {ℓ : StrongDual ℝ U}
    {u_bar_h : U} {U_tilde_h V_h : Submodule ℝ U} {u_tilde_h : U} :
    IsDiscreteWeakSolution a ℓ u_bar_h U_tilde_h V_h u_tilde_h ↔
      u_tilde_h ∈ U_tilde_h ∧ ∀ v_h ∈ V_h, a u_tilde_h v_h = ℓ v_h - a u_bar_h v_h :=
  Iff.rfl

/-- `u_tilde_h` is a discrete weak solution if and only if `u_tilde_h ∈ U_tilde_h` and its
discrete residual vanishes in `StrongDual ℝ V_h`. -/
theorem isDiscreteWeakSolution_iff_discreteResidual_eq_zero (a : U →L[ℝ] U →L[ℝ] ℝ)
    (ℓ : StrongDual ℝ U) (u_bar_h : U) (U_tilde_h V_h : Submodule ℝ U) (u_tilde_h : U) :
    IsDiscreteWeakSolution a ℓ u_bar_h U_tilde_h V_h u_tilde_h ↔
      u_tilde_h ∈ U_tilde_h ∧ discreteResidual a ℓ u_bar_h V_h u_tilde_h = 0 :=
  and_congr_right' (discreteResidual_eq_zero_iff a ℓ u_bar_h V_h u_tilde_h).symm

/-- Petrov–Galerkin / Galerkin stiffness matrix `A_{ij} = a(φ_trial j, φ_test i)`. -/
def feStiffnessMatrix {N : ℕ} (a : U →L[ℝ] U →L[ℝ] ℝ) (φ_trial φ_test : Fin N → U) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ a (φ_trial j) (φ_test i)

theorem feStiffnessMatrix_def {N : ℕ} (a : U →L[ℝ] U →L[ℝ] ℝ) (φ_trial φ_test : Fin N → U) :
    feStiffnessMatrix a φ_trial φ_test = Matrix.of fun i j ↦ a (φ_trial j) (φ_test i) :=
  rfl

@[simp, grind =]
theorem feStiffnessMatrix_apply {N : ℕ} (a : U →L[ℝ] U →L[ℝ] ℝ)
    (φ_trial φ_test : Fin N → U) (i j : Fin N) :
    feStiffnessMatrix a φ_trial φ_test i j = a (φ_trial j) (φ_test i) :=
  rfl

/-- Lifted discrete right-hand side load vector `f_i = ℓ(φ_test i) - a(u_bar_h, φ_test i)`. -/
def feLoadVec {N : ℕ} (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U)
    (u_bar_h : U) (φ_test : Fin N → U) : Fin N → ℝ :=
  fun i ↦ ℓ (φ_test i) - a u_bar_h (φ_test i)

theorem feLoadVec_def {N : ℕ} (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U)
    (u_bar_h : U) (φ_test : Fin N → U) :
    feLoadVec a ℓ u_bar_h φ_test = fun i ↦ ℓ (φ_test i) - a u_bar_h (φ_test i) :=
  rfl

@[simp, grind =]
theorem feLoadVec_apply {N : ℕ} (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U)
    (u_bar_h : U) (φ_test : Fin N → U) (i : Fin N) :
    feLoadVec a ℓ u_bar_h φ_test i = ℓ (φ_test i) - a u_bar_h (φ_test i) :=
  rfl

/-- Coordinate residual vector `[r_h(w_h)]_i = ℓ(φ_test i) - a(u_bar_h + w_h, φ_test i)` against
test shape functions `φ_test : Fin N → U`. -/
def discreteResidualCoord {N : ℕ} (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U)
    (u_bar_h : U) (φ_test : Fin N → U) (w_h : U) : Fin N → ℝ :=
  fun i ↦ ℓ (φ_test i) - a (u_bar_h + w_h) (φ_test i)

theorem discreteResidualCoord_def {N : ℕ} (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U)
    (u_bar_h : U) (φ_test : Fin N → U) (w_h : U) :
    discreteResidualCoord a ℓ u_bar_h φ_test w_h =
      fun i ↦ ℓ (φ_test i) - a (u_bar_h + w_h) (φ_test i) :=
  rfl

@[simp, grind =]
theorem discreteResidualCoord_apply {N : ℕ} (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U)
    (u_bar_h : U) (φ_test : Fin N → U) (w_h : U) (i : Fin N) :
    discreteResidualCoord a ℓ u_bar_h φ_test w_h i =
      ℓ (φ_test i) - a (u_bar_h + w_h) (φ_test i) :=
  rfl

/-- Euclidean `ℓ²` representation `r_h(w_h) ∈ EuclideanSpace ℝ (Fin N)` of the discrete residual
vector. -/
def discreteResidualEuclid {N : ℕ} (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U)
    (u_bar_h : U) (φ_test : Fin N → U) (w_h : U) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (discreteResidualCoord a ℓ u_bar_h φ_test w_h)

theorem discreteResidualEuclid_def {N : ℕ} (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U)
    (u_bar_h : U) (φ_test : Fin N → U) (w_h : U) :
    discreteResidualEuclid a ℓ u_bar_h φ_test w_h =
      WithLp.toLp 2 (discreteResidualCoord a ℓ u_bar_h φ_test w_h) :=
  rfl

@[simp, grind =]
theorem ofLp_discreteResidualEuclid {N : ℕ} (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U)
    (u_bar_h : U) (φ_test : Fin N → U) (w_h : U) :
    (discreteResidualEuclid a ℓ u_bar_h φ_test w_h).ofLp =
      discreteResidualCoord a ℓ u_bar_h φ_test w_h :=
  rfl

theorem discreteResidualEuclid_apply {N : ℕ} (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U)
    (u_bar_h : U) (φ_test : Fin N → U) (w_h : U) (i : Fin N) :
    discreteResidualEuclid a ℓ u_bar_h φ_test w_h i =
      ℓ (φ_test i) - a (u_bar_h + w_h) (φ_test i) :=
  rfl

@[simp, grind =]
theorem discreteResidualEuclid_eq_zero_iff {N : ℕ} (a : U →L[ℝ] U →L[ℝ] ℝ)
    (ℓ : StrongDual ℝ U) (u_bar_h : U) (φ_test : Fin N → U) (w_h : U) :
    discreteResidualEuclid a ℓ u_bar_h φ_test w_h = 0 ↔
      discreteResidualCoord a ℓ u_bar_h φ_test w_h = 0 := by
  constructor
  · intro h
    simpa [discreteResidualEuclid_def] using congrArg WithLp.ofLp h
  · intro h
    rw [discreteResidualEuclid_def, h, WithLp.toLp_zero]

/-- Matrix-vector action of `feStiffnessMatrix` equals the bilinear pairing of `S_trial.elemOfDofs`
against `φ_test`. -/
theorem mulVec_feStiffnessMatrix_apply {d N : ℕ} (a : U →L[ℝ] U →L[ℝ] ℝ)
    (S_trial : NodalLagrangeSpace d N U) (φ_test : Fin N → U) (c : Fin N → ℝ) (i : Fin N) :
    (feStiffnessMatrix a S_trial.shape φ_test).mulVec c i =
      a (S_trial.elemOfDofs c) (φ_test i) := by
  rw [S_trial.elemOfDofs_def, map_sum, sum_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [feStiffnessMatrix_apply, map_smul, smul_apply, smul_eq_mul, mul_comm]

/-- Algebraic form `r_h(∑_j c_j φ_trial^j) = f - A c` of the discrete residual coordinate vector
in terms of the lifted load vector `feLoadVec` and stiffness matrix `feStiffnessMatrix`. -/
theorem discreteResidualCoord_elemOfDofs {d N : ℕ} (a : U →L[ℝ] U →L[ℝ] ℝ)
    (ℓ : StrongDual ℝ U) (u_bar_h : U) (S_trial : NodalLagrangeSpace d N U)
    (φ_test : Fin N → U) (c : Fin N → ℝ) :
    discreteResidualCoord a ℓ u_bar_h φ_test (S_trial.elemOfDofs c) =
      feLoadVec a ℓ u_bar_h φ_test -
        (feStiffnessMatrix a S_trial.shape φ_test).mulVec c := by
  ext i
  rw [discreteResidualCoord_apply, Pi.sub_apply, feLoadVec_apply,
    mulVec_feStiffnessMatrix_apply, map_add, add_apply]
  ring

/-- Linear isomorphism `V_h' ≃ₗ[ℝ] (Fin N → ℝ)` induced by a finite basis `b_test` of the test
subspace `V_h`, sending `R ∈ StrongDual ℝ V_h` to `i ↦ R (b_test i)`. -/
def dualCoordEquiv {N : ℕ} (V_h : Submodule ℝ U) (b_test : Module.Basis (Fin N) ℝ V_h) :
    StrongDual ℝ V_h ≃ₗ[ℝ] (Fin N → ℝ) :=
  have : FiniteDimensional ℝ V_h := Module.Finite.of_basis b_test
  { toFun := fun R i ↦ R (b_test i)
    map_add' := fun R₁ R₂ ↦ by ext i; rfl
    map_smul' := fun r R ↦ by ext i; rfl
    invFun := fun c ↦ (b_test.constr ℝ c).toContinuousLinearMap
    left_inv := fun R ↦
      ContinuousLinearMap.coe_inj.mp (b_test.ext fun i ↦ by simp)
    right_inv := fun c ↦ by
      ext i
      simp }

@[simp, grind =]
theorem dualCoordEquiv_apply {N : ℕ} (V_h : Submodule ℝ U)
    (b_test : Module.Basis (Fin N) ℝ V_h) (R : StrongDual ℝ V_h) (i : Fin N) :
    dualCoordEquiv V_h b_test R i = R (b_test i) :=
  rfl

@[simp, grind =]
theorem dualCoordEquiv_symm_apply_basis {N : ℕ} (V_h : Submodule ℝ U)
    (b_test : Module.Basis (Fin N) ℝ V_h) (c : Fin N → ℝ) (i : Fin N) :
    (dualCoordEquiv V_h b_test).symm c (b_test i) = c i := by
  change ((b_test.constr ℝ c) : V_h → ℝ) (b_test i) = c i
  exact b_test.constr_basis ℝ c i

@[simp, grind =]
theorem dualCoordEquiv_discreteResidual {N : ℕ} (a : U →L[ℝ] U →L[ℝ] ℝ)
    (ℓ : StrongDual ℝ U) (u_bar_h : U) (V_h : Submodule ℝ U)
    (b_test : Module.Basis (Fin N) ℝ V_h) (w_h : U) :
    dualCoordEquiv V_h b_test (discreteResidual a ℓ u_bar_h V_h w_h) =
      discreteResidualCoord a ℓ u_bar_h (fun i ↦ (b_test i : U)) w_h :=
  rfl

/-- Under a basis `b_test` of `V_h`, `discreteResidual` vanishes in `StrongDual ℝ V_h` if and only
if its coordinate residual vector against `fun i ↦ (b_test i : U)` vanishes in `Fin N → ℝ`. -/
theorem discreteResidual_eq_zero_iff_discreteResidualCoord_eq_zero {N : ℕ}
    (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U) (u_bar_h : U)
    (V_h : Submodule ℝ U) (b_test : Module.Basis (Fin N) ℝ V_h) (w_h : U) :
    discreteResidual a ℓ u_bar_h V_h w_h = 0 ↔
      discreteResidualCoord a ℓ u_bar_h (fun i ↦ (b_test i : U)) w_h = 0 := by
  rw [← (dualCoordEquiv V_h b_test).map_eq_zero_iff, dualCoordEquiv_discreteResidual]

end DiscreteProblem

end FiniteElement

/-! ### 4. Parameterized Neural Networks and FEINN Forward / Inverse Losses (§2.3, §2.4, §4) -/

namespace NeuralNetwork

open _root_.NeuralNetwork

namespace ANNChain

open _root_.NeuralNetwork.ANNChain

private lemma continuous_uncurry_eval_ofParams {m n : ℕ} :
    Continuous fun p : (Fin (n * (m + 1)) → ℝ) × (Fin m → ℝ) ↦
      (AffineLayer.ofParams p.1).eval p.2 := by
  refine continuous_pi fun i ↦ ?_
  have heq : (fun p : (Fin (n * (m + 1)) → ℝ) × (Fin m → ℝ) ↦
      (AffineLayer.ofParams p.1).eval p.2 i) =
      fun p ↦ (∑ j : Fin m, p.1 (finProdFinEquiv (i, j.castSucc)) * p.2 j) +
        p.1 (finProdFinEquiv (i, Fin.last m)) := by
    ext p
    exact AffineLayer.eval_ofParams_apply p.1 p.2 i
  rw [heq]
  fun_prop

private lemma continuous_uncurry_realize_ofParams {d m : ℕ} (c₀ : ANNChain d m)
    {ρ : ℝ → ℝ} (hρ : Continuous ρ) :
    Continuous fun p : (Fin c₀.paramCount → ℝ) × (Fin d → ℝ) ↦
      (c₀.ofParams p.1).realize ρ p.2 := by
  induction c₀ with
  | single L₀ => exact continuous_uncurry_eval_ofParams
  | @cons d k m head₀ tail₀ ih =>
    have hθ_head : Continuous fun p : (Fin (cons head₀ tail₀).paramCount → ℝ) × (Fin d → ℝ) ↦
        (fun r ↦ p.1 (Fin.castAdd tail₀.paramCount r), p.2) :=
      Continuous.prodMk
        (continuous_pi fun r ↦ (continuous_apply _).comp continuous_fst)
        continuous_snd
    have hθ_tail : Continuous fun p : (Fin (cons head₀ tail₀).paramCount → ℝ) × (Fin d → ℝ) ↦
        fun q ↦ p.1 (Fin.natAdd (k * (d + 1)) q) :=
      continuous_pi fun q ↦ (continuous_apply _).comp continuous_fst
    exact ih.comp (Continuous.prodMk hθ_tail
      ((continuous_multidimAct hρ).comp (continuous_uncurry_eval_ofParams.comp hθ_head)))

/-- Euclidean-space realization `ℝ^d → ℝ^m` of a template layer chain `c₀ : ANNChain d m`
populated with trainable parameter vector `θ : EuclideanSpace ℝ (Fin c₀.paramCount)` and scalar
activation `ρ : ℝ → ℝ`. -/
def paramRealizeEuclid {d m : ℕ} (c₀ : ANNChain d m) (ρ : ℝ → ℝ)
    (θ : EuclideanSpace ℝ (Fin c₀.paramCount))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 ((c₀.ofParams θ.ofLp).realize ρ x.ofLp)

theorem paramRealizeEuclid_def {d m : ℕ} (c₀ : ANNChain d m) (ρ : ℝ → ℝ)
    (θ : EuclideanSpace ℝ (Fin c₀.paramCount)) (x : EuclideanSpace ℝ (Fin d)) :
    ANNChain.paramRealizeEuclid c₀ ρ θ x = WithLp.toLp 2 ((c₀.ofParams θ.ofLp).realize ρ x.ofLp) :=
  rfl

@[simp, grind =]
theorem ofLp_paramRealizeEuclid {d m : ℕ} (c₀ : ANNChain d m) (ρ : ℝ → ℝ)
    (θ : EuclideanSpace ℝ (Fin c₀.paramCount)) (x : EuclideanSpace ℝ (Fin d)) :
    (ANNChain.paramRealizeEuclid c₀ ρ θ x).ofLp = (c₀.ofParams θ.ofLp).realize ρ x.ofLp :=
  rfl

theorem paramRealizeEuclid_apply {d m : ℕ} (c₀ : ANNChain d m) (ρ : ℝ → ℝ)
    (θ : EuclideanSpace ℝ (Fin c₀.paramCount)) (x : EuclideanSpace ℝ (Fin d)) (i : Fin m) :
    ANNChain.paramRealizeEuclid c₀ ρ θ x i = (c₀.ofParams θ.ofLp).realize ρ x.ofLp i :=
  rfl

/-- Joint continuity of `(θ, x) ↦ ANNChain.paramRealizeEuclid c₀ ρ θ x` when `ρ` is continuous. -/
theorem continuous_uncurry_paramRealizeEuclid {d m : ℕ} (c₀ : ANNChain d m)
    {ρ : ℝ → ℝ} (hρ : Continuous ρ) :
    Continuous fun p : EuclideanSpace ℝ (Fin c₀.paramCount) × EuclideanSpace ℝ (Fin d) ↦
      ANNChain.paramRealizeEuclid c₀ ρ p.1 p.2 :=
  (PiLp.continuous_toLp 2 _).comp ((continuous_uncurry_realize_ofParams c₀ hρ).comp
    (Continuous.prodMk
      ((PiLp.continuous_ofLp 2 _).comp continuous_fst)
      ((PiLp.continuous_ofLp 2 _).comp continuous_snd)))

/-- Spatial continuity of `x ↦ ANNChain.paramRealizeEuclid c₀ ρ θ x` when `ρ` is continuous. -/
theorem continuous_paramRealizeEuclid {d m : ℕ} (c₀ : ANNChain d m)
    {ρ : ℝ → ℝ} (hρ : Continuous ρ) (θ : EuclideanSpace ℝ (Fin c₀.paramCount)) :
    Continuous (ANNChain.paramRealizeEuclid c₀ ρ θ) :=
  (ANNChain.continuous_uncurry_paramRealizeEuclid c₀ hρ).comp
    (Continuous.prodMk continuous_const continuous_id)

/-- Parameter continuity of `θ ↦ ANNChain.paramRealizeEuclid c₀ ρ θ x` when `ρ` is continuous. -/
theorem continuous_paramRealizeEuclid_left {d m : ℕ} (c₀ : ANNChain d m)
    {ρ : ℝ → ℝ} (hρ : Continuous ρ) (x : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun θ ↦ ANNChain.paramRealizeEuclid c₀ ρ θ x) :=
  (ANNChain.continuous_uncurry_paramRealizeEuclid c₀ hρ).comp
    (Continuous.prodMk continuous_id continuous_const)

/-- Scalar network realization `N(θ) : ℝ^d → ℝ` of a scalar-output template chain
`c₀ : ANNChain d 1` at parameter vector `θ : EuclideanSpace ℝ (Fin c₀.paramCount)`. -/
def paramRealizeScalar {d : ℕ} (c₀ : ANNChain d 1) (ρ : ℝ → ℝ)
    (θ : EuclideanSpace ℝ (Fin c₀.paramCount)) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (c₀.ofParams θ.ofLp).realize ρ x.ofLp 0

theorem paramRealizeScalar_def {d : ℕ} (c₀ : ANNChain d 1) (ρ : ℝ → ℝ)
    (θ : EuclideanSpace ℝ (Fin c₀.paramCount)) (x : EuclideanSpace ℝ (Fin d)) :
    ANNChain.paramRealizeScalar c₀ ρ θ x = (c₀.ofParams θ.ofLp).realize ρ x.ofLp 0 :=
  rfl

@[simp, grind =]
theorem paramRealizeScalar_apply {d : ℕ} (c₀ : ANNChain d 1) (ρ : ℝ → ℝ)
    (θ : EuclideanSpace ℝ (Fin c₀.paramCount)) (x : EuclideanSpace ℝ (Fin d)) :
    ANNChain.paramRealizeScalar c₀ ρ θ x = (c₀.ofParams θ.ofLp).realize ρ x.ofLp 0 :=
  rfl

theorem paramRealizeScalar_eq_paramRealizeEuclid_apply {d : ℕ} (c₀ : ANNChain d 1) (ρ : ℝ → ℝ)
    (θ : EuclideanSpace ℝ (Fin c₀.paramCount)) (x : EuclideanSpace ℝ (Fin d)) :
    ANNChain.paramRealizeScalar c₀ ρ θ x = ANNChain.paramRealizeEuclid c₀ ρ θ x 0 :=
  rfl

/-- Joint continuity of `(θ, x) ↦ ANNChain.paramRealizeScalar c₀ ρ θ x` when `ρ` is continuous. -/
theorem continuous_uncurry_paramRealizeScalar {d : ℕ} (c₀ : ANNChain d 1)
    {ρ : ℝ → ℝ} (hρ : Continuous ρ) :
    Continuous fun p : EuclideanSpace ℝ (Fin c₀.paramCount) × EuclideanSpace ℝ (Fin d) ↦
      ANNChain.paramRealizeScalar c₀ ρ p.1 p.2 :=
  ((continuous_apply (0 : Fin 1)).comp (PiLp.continuous_ofLp 2 _)).comp
    (ANNChain.continuous_uncurry_paramRealizeEuclid c₀ hρ)

/-- Spatial continuity of `x ↦ ANNChain.paramRealizeScalar c₀ ρ θ x` when `ρ` is continuous. -/
theorem continuous_paramRealizeScalar {d : ℕ} (c₀ : ANNChain d 1)
    {ρ : ℝ → ℝ} (hρ : Continuous ρ) (θ : EuclideanSpace ℝ (Fin c₀.paramCount)) :
    Continuous (ANNChain.paramRealizeScalar c₀ ρ θ) :=
  (ANNChain.continuous_uncurry_paramRealizeScalar c₀ hρ).comp
    (Continuous.prodMk continuous_const continuous_id)

/-- Parameter continuity of `θ ↦ ANNChain.paramRealizeScalar c₀ ρ θ x` when `ρ` is continuous. -/
theorem continuous_paramRealizeScalar_left {d : ℕ} (c₀ : ANNChain d 1)
    {ρ : ℝ → ℝ} (hρ : Continuous ρ) (x : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun θ ↦ ANNChain.paramRealizeScalar c₀ ρ θ x) :=
  (ANNChain.continuous_uncurry_paramRealizeScalar c₀ hρ).comp
    (Continuous.prodMk continuous_id continuous_const)

/-- Every bundled network `Φ : ANN` sharing the architecture tuple `Φ.dims = c₀.dims`
(`Φ.inDim = d`, `Φ.outDim = 1`) has Euclidean scalar realization equal to
`ANNChain.paramRealizeScalar c₀ ρ θ` for some parameter vector
`θ : EuclideanSpace ℝ (Fin c₀.paramCount)`. -/
theorem exists_paramRealizeScalar_eq_of_dims_eq {d : ℕ} (c₀ : ANNChain d 1) (ρ : ℝ → ℝ)
    (Φ : ANN) (hdims : Φ.dims = c₀.dims) (hin : Φ.inDim = d) (hout : Φ.outDim = 1) :
    ∃ θ : EuclideanSpace ℝ (Fin c₀.paramCount),
      Φ.realizeEuclidScalar ρ hin hout = ANNChain.paramRealizeScalar c₀ ρ θ := by
  rcases Φ with ⟨m, n, c⟩
  cases hin
  cases hout
  rw [ANN.dims_mk] at hdims
  obtain ⟨θ_raw, hθ⟩ := c₀.exists_ofParams_eq_of_dims_eq c hdims
  refine ⟨WithLp.toLp 2 θ_raw, ?_⟩
  ext x
  rw [ANN.realizeEuclidScalar_apply, paramRealizeScalar_apply, ANN.realizeAt_rfl,
    ANN.realize_mk, WithLp.ofLp_toLp, hθ]

end ANNChain

end NeuralNetwork

namespace FiniteElement

section FEINNAlgebraic

variable {d N : ℕ} {U : Type*} [AddCommGroup U] [Module ℝ U]

/-- Parameter-to-DoF map `u_h(θ)_i = N(θ)(n_i)` evaluating the scalar neural network at the
Lagrangian nodes of `S`. -/
def nodalDofMap (S : NodalLagrangeSpace d N U) (c₀ : NeuralNetwork.ANNChain d 1)
    (ρ : ℝ → ℝ) (θ : EuclideanSpace ℝ (Fin c₀.paramCount)) : Fin N → ℝ :=
  fun i ↦ NeuralNetwork.ANNChain.paramRealizeScalar c₀ ρ θ (S.node i)

theorem nodalDofMap_def (S : NodalLagrangeSpace d N U) (c₀ : NeuralNetwork.ANNChain d 1)
    (ρ : ℝ → ℝ) (θ : EuclideanSpace ℝ (Fin c₀.paramCount)) :
    nodalDofMap S c₀ ρ θ = fun i ↦ NeuralNetwork.ANNChain.paramRealizeScalar c₀ ρ θ (S.node i) :=
  rfl

@[simp, grind =]
theorem nodalDofMap_apply (S : NodalLagrangeSpace d N U) (c₀ : NeuralNetwork.ANNChain d 1)
    (ρ : ℝ → ℝ) (θ : EuclideanSpace ℝ (Fin c₀.paramCount)) (i : Fin N) :
    nodalDofMap S c₀ ρ θ i = NeuralNetwork.ANNChain.paramRealizeScalar c₀ ρ θ (S.node i) :=
  rfl

/-- Nodal interpolation of `NeuralNetwork.ANNChain.paramRealizeScalar c₀ ρ θ` coincides with
synthesizing `nodalDofMap`
in `S`. -/
theorem interp_paramRealizeScalar_eq_elemOfDofs_nodalDofMap
    (S : NodalLagrangeSpace d N U) (c₀ : NeuralNetwork.ANNChain d 1)
    (ρ : ℝ → ℝ) (θ : EuclideanSpace ℝ (Fin c₀.paramCount)) :
    S.interp (NeuralNetwork.ANNChain.paramRealizeScalar c₀ ρ θ) =
      S.elemOfDofs (nodalDofMap S c₀ ρ θ) :=
  rfl

/-- Parameter continuity of `nodalDofMap S c₀ ρ` when `ρ` is continuous. -/
theorem continuous_nodalDofMap (S : NodalLagrangeSpace d N U)
    (c₀ : NeuralNetwork.ANNChain d 1) {ρ : ℝ → ℝ} (hρ : Continuous ρ) :
    Continuous (nodalDofMap S c₀ ρ) :=
  continuous_pi fun i ↦ NeuralNetwork.ANNChain.continuous_paramRealizeScalar_left c₀ hρ (S.node i)

/-- Full FEINN trial state `u_bar_h + π_h(w_N)` combining the discrete Dirichlet lifting `u_bar_h`
with the zero-trace nodal interpolation of a scalar field `w_N : ℝ^d → ℝ`. -/
def feinnFullState (u_bar_h : U) (S_trial : NodalLagrangeSpace d N U)
    (w_N : EuclideanSpace ℝ (Fin d) → ℝ) : U :=
  u_bar_h + S_trial.interp w_N

theorem feinnFullState_def (u_bar_h : U) (S_trial : NodalLagrangeSpace d N U)
    (w_N : EuclideanSpace ℝ (Fin d) → ℝ) :
    feinnFullState u_bar_h S_trial w_N = u_bar_h + S_trial.interp w_N :=
  rfl

@[simp, grind =]
theorem feinnFullState_eq (u_bar_h : U) (S_trial : NodalLagrangeSpace d N U)
    (w_N : EuclideanSpace ℝ (Fin d) → ℝ) :
    feinnFullState u_bar_h S_trial w_N = u_bar_h + S_trial.interp w_N :=
  rfl

/-- Subtracting the Dirichlet lifting `u_bar_h` from `feinnFullState` lands in `S_trial.space`. -/
theorem feinnFullState_sub_u_bar_h_mem (u_bar_h : U) (S_trial : NodalLagrangeSpace d N U)
    (w_N : EuclideanSpace ℝ (Fin d) → ℝ) :
    feinnFullState u_bar_h S_trial w_N - u_bar_h ∈ S_trial.space := by
  rw [feinnFullState_def, add_sub_cancel_left]
  exact S_trial.interp_mem_space w_N

end FEINNAlgebraic

section FEINNLosses

variable {d N : ℕ} {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- Forward FEINN loss functional `L(w_N) = ‖R_h(π_h(w_N))‖_Y` measuring the discrete residual of
the nodal interpolation `S_trial.interp w_N` in a chosen residual norm `normY` on `V_h'`. -/
def feinnLoss (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U) (u_bar_h : U)
    (S_trial : NodalLagrangeSpace d N U) (V_h : Submodule ℝ U)
    (normY : StrongDual ℝ V_h → ℝ) (w_N : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  normY (discreteResidual a ℓ u_bar_h V_h (S_trial.interp w_N))

theorem feinnLoss_def (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U) (u_bar_h : U)
    (S_trial : NodalLagrangeSpace d N U) (V_h : Submodule ℝ U)
    (normY : StrongDual ℝ V_h → ℝ) (w_N : EuclideanSpace ℝ (Fin d) → ℝ) :
    feinnLoss a ℓ u_bar_h S_trial V_h normY w_N =
      normY (discreteResidual a ℓ u_bar_h V_h (S_trial.interp w_N)) :=
  rfl

@[simp, grind =]
theorem feinnLoss_apply (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U) (u_bar_h : U)
    (S_trial : NodalLagrangeSpace d N U) (V_h : Submodule ℝ U)
    (normY : StrongDual ℝ V_h → ℝ) (w_N : EuclideanSpace ℝ (Fin d) → ℝ) :
    feinnLoss a ℓ u_bar_h S_trial V_h normY w_N =
      normY (discreteResidual a ℓ u_bar_h V_h (S_trial.interp w_N)) :=
  rfl

/-- Parameter-space forward FEINN loss functional `θ ↦ L(N(θ))` on
`EuclideanSpace ℝ (Fin c₀.paramCount)`. -/
def feinnParamLoss (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U) (u_bar_h : U)
    (S_trial : NodalLagrangeSpace d N U) (V_h : Submodule ℝ U)
    (normY : StrongDual ℝ V_h → ℝ) (c₀ : NeuralNetwork.ANNChain d 1) (ρ : ℝ → ℝ)
    (θ : EuclideanSpace ℝ (Fin c₀.paramCount)) : ℝ :=
  feinnLoss a ℓ u_bar_h S_trial V_h normY (NeuralNetwork.ANNChain.paramRealizeScalar c₀ ρ θ)

theorem feinnParamLoss_def (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U) (u_bar_h : U)
    (S_trial : NodalLagrangeSpace d N U) (V_h : Submodule ℝ U)
    (normY : StrongDual ℝ V_h → ℝ) (c₀ : NeuralNetwork.ANNChain d 1) (ρ : ℝ → ℝ)
    (θ : EuclideanSpace ℝ (Fin c₀.paramCount)) :
    feinnParamLoss a ℓ u_bar_h S_trial V_h normY c₀ ρ θ =
      feinnLoss a ℓ u_bar_h S_trial V_h normY (NeuralNetwork.ANNChain.paramRealizeScalar c₀ ρ θ) :=
  rfl

@[simp, grind =]
theorem feinnParamLoss_apply (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U) (u_bar_h : U)
    (S_trial : NodalLagrangeSpace d N U) (V_h : Submodule ℝ U)
    (normY : StrongDual ℝ V_h → ℝ) (c₀ : NeuralNetwork.ANNChain d 1) (ρ : ℝ → ℝ)
    (θ : EuclideanSpace ℝ (Fin c₀.paramCount)) :
    feinnParamLoss a ℓ u_bar_h S_trial V_h normY c₀ ρ θ =
      normY (discreteResidual a ℓ u_bar_h V_h
        (S_trial.interp (NeuralNetwork.ANNChain.paramRealizeScalar c₀ ρ θ))) :=
  rfl

/-- Three-stage factorization `θ ↦ u_h(θ) ↦ R_h(u_h) ↦ ‖R_h(u_h)‖_Y` of `feinnParamLoss` through
`nodalDofMap` and `elemOfDofs`. -/
theorem feinnParamLoss_eq_normY_elemOfDofs (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U)
    (u_bar_h : U) (S_trial : NodalLagrangeSpace d N U) (V_h : Submodule ℝ U)
    (normY : StrongDual ℝ V_h → ℝ) (c₀ : NeuralNetwork.ANNChain d 1) (ρ : ℝ → ℝ)
    (θ : EuclideanSpace ℝ (Fin c₀.paramCount)) :
    feinnParamLoss a ℓ u_bar_h S_trial V_h normY c₀ ρ θ =
      normY (discreteResidual a ℓ u_bar_h V_h
        (S_trial.elemOfDofs (nodalDofMap S_trial c₀ ρ θ))) :=
  rfl

/-- PDE-constrained FEINN inverse loss functional
`L(Λ_N, u_N) = ‖d_obs - D(u_N)‖_{ℓ²} + α ‖R_h(π_Λ(Λ_N), π_h(u_N))‖_Y` combining Euclidean data
misfit with a penalized discrete PDE residual. -/
def feinnInverseLoss {Λ_type Λ_h : Type*} {M : ℕ}
    (π_Λ : Λ_type → Λ_h) (S_u : NodalLagrangeSpace d N U) (V_h : Submodule ℝ U)
    (R_param : Λ_h → U → StrongDual ℝ V_h)
    (D_op : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin M))
    (d_obs : EuclideanSpace ℝ (Fin M)) (normY : StrongDual ℝ V_h → ℝ) (α : ℝ)
    (Λ_N : Λ_type) (u_N : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ‖d_obs - D_op u_N‖ + α * normY (R_param (π_Λ Λ_N) (S_u.interp u_N))

theorem feinnInverseLoss_def {Λ_type Λ_h : Type*} {M : ℕ}
    (π_Λ : Λ_type → Λ_h) (S_u : NodalLagrangeSpace d N U) (V_h : Submodule ℝ U)
    (R_param : Λ_h → U → StrongDual ℝ V_h)
    (D_op : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin M))
    (d_obs : EuclideanSpace ℝ (Fin M)) (normY : StrongDual ℝ V_h → ℝ) (α : ℝ)
    (Λ_N : Λ_type) (u_N : EuclideanSpace ℝ (Fin d) → ℝ) :
    feinnInverseLoss π_Λ S_u V_h R_param D_op d_obs normY α Λ_N u_N =
      ‖d_obs - D_op u_N‖ + α * normY (R_param (π_Λ Λ_N) (S_u.interp u_N)) :=
  rfl

@[simp, grind =]
theorem feinnInverseLoss_apply {Λ_type Λ_h : Type*} {M : ℕ}
    (π_Λ : Λ_type → Λ_h) (S_u : NodalLagrangeSpace d N U) (V_h : Submodule ℝ U)
    (R_param : Λ_h → U → StrongDual ℝ V_h)
    (D_op : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin M))
    (d_obs : EuclideanSpace ℝ (Fin M)) (normY : StrongDual ℝ V_h → ℝ) (α : ℝ)
    (Λ_N : Λ_type) (u_N : EuclideanSpace ℝ (Fin d) → ℝ) :
    feinnInverseLoss π_Λ S_u V_h R_param D_op d_obs normY α Λ_N u_N =
      ‖d_obs - D_op u_N‖ + α * normY (R_param (π_Λ Λ_N) (S_u.interp u_N)) :=
  rfl

/-- State-space FEINN inverse loss functional where the measurement operator `D_state : U → ℝ^M`
is evaluated on the lifted interpolated state `feinnFullState u_bar_h S_u u_N`. -/
def feinnInverseStateLoss {Λ_type Λ_h : Type*} {M : ℕ}
    (π_Λ : Λ_type → Λ_h) (u_bar_h : U) (S_u : NodalLagrangeSpace d N U)
    (V_h : Submodule ℝ U) (R_param : Λ_h → U → StrongDual ℝ V_h)
    (D_state : U → EuclideanSpace ℝ (Fin M))
    (d_obs : EuclideanSpace ℝ (Fin M)) (normY : StrongDual ℝ V_h → ℝ) (α : ℝ)
    (Λ_N : Λ_type) (u_N : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ‖d_obs - D_state (feinnFullState u_bar_h S_u u_N)‖ +
    α * normY (R_param (π_Λ Λ_N) (S_u.interp u_N))

theorem feinnInverseStateLoss_def {Λ_type Λ_h : Type*} {M : ℕ}
    (π_Λ : Λ_type → Λ_h) (u_bar_h : U) (S_u : NodalLagrangeSpace d N U)
    (V_h : Submodule ℝ U) (R_param : Λ_h → U → StrongDual ℝ V_h)
    (D_state : U → EuclideanSpace ℝ (Fin M))
    (d_obs : EuclideanSpace ℝ (Fin M)) (normY : StrongDual ℝ V_h → ℝ) (α : ℝ)
    (Λ_N : Λ_type) (u_N : EuclideanSpace ℝ (Fin d) → ℝ) :
    feinnInverseStateLoss π_Λ u_bar_h S_u V_h R_param D_state d_obs normY α Λ_N u_N =
      ‖d_obs - D_state (feinnFullState u_bar_h S_u u_N)‖ +
        α * normY (R_param (π_Λ Λ_N) (S_u.interp u_N)) :=
  rfl

@[simp, grind =]
theorem feinnInverseStateLoss_apply {Λ_type Λ_h : Type*} {M : ℕ}
    (π_Λ : Λ_type → Λ_h) (u_bar_h : U) (S_u : NodalLagrangeSpace d N U)
    (V_h : Submodule ℝ U) (R_param : Λ_h → U → StrongDual ℝ V_h)
    (D_state : U → EuclideanSpace ℝ (Fin M))
    (d_obs : EuclideanSpace ℝ (Fin M)) (normY : StrongDual ℝ V_h → ℝ) (α : ℝ)
    (Λ_N : Λ_type) (u_N : EuclideanSpace ℝ (Fin d) → ℝ) :
    feinnInverseStateLoss π_Λ u_bar_h S_u V_h R_param D_state d_obs normY α Λ_N u_N =
      ‖d_obs - D_state (u_bar_h + S_u.interp u_N)‖ +
        α * normY (R_param (π_Λ Λ_N) (S_u.interp u_N)) :=
  rfl

/-- `feinnInverseStateLoss` specializes `feinnInverseLoss` to the state-level observation map
`w ↦ D_state (feinnFullState u_bar_h S_u w)`. -/
theorem feinnInverseStateLoss_eq_feinnInverseLoss {Λ_type Λ_h : Type*} {M : ℕ}
    (π_Λ : Λ_type → Λ_h) (u_bar_h : U) (S_u : NodalLagrangeSpace d N U)
    (V_h : Submodule ℝ U) (R_param : Λ_h → U → StrongDual ℝ V_h)
    (D_state : U → EuclideanSpace ℝ (Fin M))
    (d_obs : EuclideanSpace ℝ (Fin M)) (normY : StrongDual ℝ V_h → ℝ) (α : ℝ)
    (Λ_N : Λ_type) (u_N : EuclideanSpace ℝ (Fin d) → ℝ) :
    feinnInverseStateLoss π_Λ u_bar_h S_u V_h R_param D_state d_obs normY α Λ_N u_N =
      feinnInverseLoss π_Λ S_u V_h R_param
        (fun w ↦ D_state (feinnFullState u_bar_h S_u w)) d_obs normY α Λ_N u_N :=
  rfl

end FEINNLosses

end FiniteElement

end Papers.arxiv_2306_06304
