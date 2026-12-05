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

public import PaperLib.Analysis.Calculus.AdjointSensitivity.FirstOrder

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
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
# Implicit Algorithmic Differentiation for Nonlinear Residual and Fixed-Point Equations

This module formalizes Section 2.1 ("Nonlinear Functions") of Ning and McDonnell,
*Automating Steady and Unsteady Adjoints: Efficiently Utilizing Implicit and Algorithmic
Differentiation* (`arXiv:2306.15243`), building on
`PaperLib.Analysis.Calculus.AdjointSensitivity.FirstOrder`.

In the paper's `(x, y)` convention, `x : X → ℝ` denotes solver inputs and `y : Y → ℝ` denotes
implicit states satisfying `r x (y x) = 0` (noting that Section 2.1.2, line 156 writes `r(y, x)`
in informal prose, whereas `(x, y)` is used everywhere else in Section 2.1). Bridging `r` to
`AdjointSensitivity` via `flip r` identifies the paper's adjoint multiplier `λ` solving
`(∂r/∂y)ᵀ λ = ȳ` with `-ξ` in `AdjointSensitivity.IsFirstOrderAdjoint`.

## Main declarations

* `inputJac`, `stateJac`,
  `coordJacobian_residual_comp`, `jacobian_residual_chain_rule`,
  `coordJacobian_eq_neg_inv_stateJac_mul_inputJac`,
  `exists_implicitStateBranch`: input and state partial Jacobians, total residual
  chain rule, implicit Jacobian formula `dy/dx = -(∂r/∂y)⁻¹ (∂r/∂x)`, and local $C^n$ implicit
  state branches.
* `jvpRhs`, `jvpRhs_eq_neg_fderiv`,
  `jvpRhs_eq_fderiv_neg`, `jvpRhs_eq_sum_cols`,
  `IsForwardAdjointTangent`, `forwardAdjointTangent`,
  `existsUnique_isForwardAdjointTangent`,
  `coordJacobian_mulVec_eq_forwardAdjointTangent`,
  `fderiv_implicit_eq_forwardAdjointTangent`,
  `jvp_implicit_eq_forwardAdjointTangent`: forward-mode implicit AD right-hand
  side, matrix-free forward directional pass, column-sum expansion, forward linear system, and
  implicit JVP formulas.
* `IsReverseAdjoint`, `reverseAdjoint`,
  `existsUnique_isReverseAdjoint`,
  `IsReverseAdjoint.isFirstOrderAdjoint_neg`,
  `IsReverseAdjoint.neg_eq_firstOrderAdjoint`,
  `vjpInputGrad`, `vjpInputGrad_eq_coordGrad_neg_dotProduct`,
  `coordGrad_neg_dotProduct_eq_vjpInputGrad`,
  `vjpInputGrad_eq_sum_rows`, `vjpInputGrad_eq_sum_coordGrad`,
  `transpose_coordJacobian_mulVec_eq_vjp`,
  `coordGrad_objective_of_isReverseAdjoint`: reverse-mode adjoint system, scalarized
  single-pass VJP identity, row-sum expansion, implicit VJP propagation, and full composite scalar
  objective gradient rule.
* `fixedPointResidual`, `inputJac_fixedPointResidual`,
  `stateJac_fixedPointResidual`,
  `isForwardAdjointTangent_fixedPoint_iff`,
  `isReverseAdjoint_fixedPoint_iff`,
  `coordJacobian_fixedPoint_eq`: fixed-point reformulation `r(x, y) = f(x, y) - y`
  and direct forward/reverse characterizations in terms of `f`.
* `nonlinearResidualFin2`,
  `exists_implicitBranch_coordJacobian_nonlinear_fin2`,
  `exists_isForwardAdjointTangent_nonlinear_fin2`,
  `exists_not_isForwardAdjointTangent_nonlinear_fin2`,
  `exists_isReverseAdjoint_nonlinear_fin2`,
  `exists_not_isReverseAdjoint_nonlinear_fin2`,
  `exists_isForwardAdjointTangent_fixedPoint_fin2`: concrete nonlinear `Fin 2 → ℝ`
  witnesses for implicit branches, explicit sensitivity entries, forward/reverse adjoints, and
  fixed-point systems.

## Source correspondence

Corresponds to `implicitad.tex`, Section 2.1
(`\label{sec:nonlinear}`, lines 60–179):
* `\label{eq:genresid}`, `\label{eq:jacobian1}` (lines 63–80): `inputJac`,
  `stateJac`, `jacobian_residual_chain_rule`, `coordJacobian_eq_neg_inv_stateJac_mul_inputJac`,
  `exists_implicitStateBranch`.
* Section 2.1.1, `\label{eq:forwardlin}` (lines 85–120): `jvpRhs`,
  `jvpRhs_eq_neg_fderiv`, `jvpRhs_eq_sum_cols`, `IsForwardAdjointTangent`, `forwardAdjointTangent`,
  `jvp_implicit_eq_forwardAdjointTangent`.
* Section 2.1.2, `\label{eq:vjp}` (lines 122–159):
  `IsReverseAdjoint`, `reverseAdjoint`, `vjpInputGrad`, `vjpInputGrad_eq_coordGrad_neg_dotProduct`,
  `vjpInputGrad_eq_sum_rows`, `transpose_coordJacobian_mulVec_eq_vjp`,
  `coordGrad_objective_of_isReverseAdjoint`.
* Section 2.1.3 (lines 160–179): `fixedPointResidual`, `inputJac_fixedPointResidual`,
  `stateJac_fixedPointResidual`, `isForwardAdjointTangent_fixedPoint_iff`,
  `isReverseAdjoint_fixedPoint_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2306_15243

open AdjointSensitivity Filter Set Topology
open scoped ContDiff Matrix

/-! ### 1. Partial Jacobians, Total Residual Chain Rule, and Smooth Implicit State Branches -/

section PartialJacobians

variable {X Y : Type*}

/-- Input partial Jacobian `∂r/∂x` of a residual `r : (X → ℝ) → (Y → ℝ) → (Y → ℝ)` at `(x, y)`. -/
noncomputable def inputJac [DecidableEq X]
    (r : (X → ℝ) → (Y → ℝ) → (Y → ℝ)) (x : X → ℝ) (y : Y → ℝ) : Matrix Y X ℝ :=
  AdjointSensitivity.partialJacU (flip r) y x

lemma inputJac_def [DecidableEq X]
    (r : (X → ℝ) → (Y → ℝ) → (Y → ℝ)) (x : X → ℝ) (y : Y → ℝ) :
    inputJac r x y = AdjointSensitivity.partialJacU (flip r) y x := rfl

theorem inputJac_eq_coordJacobian [DecidableEq X]
    (r : (X → ℝ) → (Y → ℝ) → (Y → ℝ)) (x : X → ℝ) (y : Y → ℝ) :
    inputJac r x y = coordJacobian (fun x' ↦ r x' y) x := by rw [inputJac_def, partialJacU_def]; rfl

@[simp, grind =] lemma inputJac_apply [DecidableEq X]
    (r : (X → ℝ) → (Y → ℝ) → (Y → ℝ)) (x : X → ℝ) (y : Y → ℝ) (i : Y) (j : X) :
    inputJac r x y i j = fderiv ℝ (fun x' ↦ r x' y i) x (Pi.single j 1) := by
  rw [inputJac_def, partialJacU_apply]; rfl

lemma inputJac_row [DecidableEq X]
    (r : (X → ℝ) → (Y → ℝ) → (Y → ℝ)) (x : X → ℝ) (y : Y → ℝ) (i : Y) :
    inputJac r x y i = coordGrad (fun x' ↦ r x' y i) x := by
  rw [inputJac_eq_coordJacobian, coordJacobian_row]

/-- Square state partial Jacobian `∂r/∂y` of `r : (X → ℝ) → (Y → ℝ) → (Y → ℝ)` at `(x, y)`. -/
noncomputable def stateJac [DecidableEq Y]
    (r : (X → ℝ) → (Y → ℝ) → (Y → ℝ)) (x : X → ℝ) (y : Y → ℝ) : Matrix Y Y ℝ :=
  AdjointSensitivity.partialJacX (flip r) y x

lemma stateJac_def [DecidableEq Y]
    (r : (X → ℝ) → (Y → ℝ) → (Y → ℝ)) (x : X → ℝ) (y : Y → ℝ) :
    stateJac r x y = AdjointSensitivity.partialJacX (flip r) y x := rfl

theorem stateJac_eq_coordJacobian [DecidableEq Y]
    (r : (X → ℝ) → (Y → ℝ) → (Y → ℝ)) (x : X → ℝ) (y : Y → ℝ) :
    stateJac r x y = coordJacobian (fun y' ↦ r x y') y := by rw [stateJac_def, partialJacX_def]; rfl

@[simp, grind =] lemma stateJac_apply [DecidableEq Y]
    (r : (X → ℝ) → (Y → ℝ) → (Y → ℝ)) (x : X → ℝ) (y : Y → ℝ) (i j : Y) :
    stateJac r x y i j = fderiv ℝ (fun y' ↦ r x y' i) y (Pi.single j 1) := by
  rw [stateJac_def, partialJacX_apply]; rfl

/-- Invertibility of `stateJac r x y` is equivalent to nonvanishing of its determinant. -/
theorem isUnit_stateJac_iff_det_ne_zero [Fintype Y] [DecidableEq Y]
    (r : (X → ℝ) → (Y → ℝ) → (Y → ℝ)) (x : X → ℝ) (y : Y → ℝ) :
    IsUnit (stateJac r x y) ↔ (stateJac r x y).det ≠ 0 := by
  rw [stateJac_def, isUnit_partialJacX_iff_det_ne_zero]

@[simp] theorem inputJac_state_only [DecidableEq X]
    (h : (Y → ℝ) → (Y → ℝ)) (x : X → ℝ) (y : Y → ℝ) :
    inputJac (fun _ y' ↦ h y') x y = 0 := by rw [inputJac_eq_coordJacobian, coordJacobian_const]

@[simp] theorem stateJac_input_only [DecidableEq Y]
    (g : (X → ℝ) → (Y → ℝ)) (x : X → ℝ) (y : Y → ℝ) :
    stateJac (fun x' _ ↦ g x') x y = 0 := by rw [stateJac_eq_coordJacobian, coordJacobian_const]

@[simp] theorem stateJac_snd [Finite Y] [DecidableEq Y] (x : X → ℝ) (y : Y → ℝ) :
    stateJac (fun (_ : X → ℝ) y' ↦ y') x y = 1 := by
  cases nonempty_fintype Y
  have hf : HasFDerivAt (fun y' : Y → ℝ ↦ y') (ContinuousLinearMap.id ℝ (Y → ℝ)) y :=
    hasFDerivAt_id y
  ext i j
  rw [stateJac_eq_coordJacobian, coordJacobian_apply_eq_fderiv hf.differentiableAt, hf.fderiv]
  simp [Matrix.one_apply, Pi.single_apply]

theorem inputJac_neg [Finite X] [DecidableEq X]
    (r : (X → ℝ) → (Y → ℝ) → (Y → ℝ)) (x : X → ℝ) (y : Y → ℝ) :
    inputJac (fun x' y' ↦ -r x' y') x y = -inputJac r x y := by
  cases nonempty_fintype X; ext i j
  rw [inputJac_row, Matrix.neg_apply, inputJac_row, ← Pi.neg_apply, ← coordGrad_neg]; rfl

theorem stateJac_neg [Finite Y] [DecidableEq Y]
    (r : (X → ℝ) → (Y → ℝ) → (Y → ℝ)) (x : X → ℝ) (y : Y → ℝ) :
    stateJac (fun x' y' ↦ -r x' y') x y = -stateJac r x y := by
  cases nonempty_fintype Y; ext i j
  rw [stateJac_eq_coordJacobian, Matrix.neg_apply, stateJac_eq_coordJacobian, coordJacobian_row,
    coordJacobian_row, ← Pi.neg_apply, ← coordGrad_neg]; rfl

theorem inputJac_add [Finite X] [DecidableEq X]
    {r₁ r₂ : (X → ℝ) → (Y → ℝ) → (Y → ℝ)} {x : X → ℝ} {y : Y → ℝ}
    (hr₁ : DifferentiableAt ℝ (fun x' ↦ r₁ x' y) x)
    (hr₂ : DifferentiableAt ℝ (fun x' ↦ r₂ x' y) x) :
    inputJac (fun x' y' ↦ r₁ x' y' + r₂ x' y') x y = inputJac r₁ x y + inputJac r₂ x y := by
  cases nonempty_fintype X; ext i j
  rw [inputJac_row, Matrix.add_apply, inputJac_row, inputJac_row, ← Pi.add_apply,
    ← coordGrad_add ((differentiableAt_pi.mp hr₁) i) ((differentiableAt_pi.mp hr₂) i)]; rfl

theorem inputJac_sub [Finite X] [DecidableEq X]
    {r₁ r₂ : (X → ℝ) → (Y → ℝ) → (Y → ℝ)} {x : X → ℝ} {y : Y → ℝ}
    (hr₁ : DifferentiableAt ℝ (fun x' ↦ r₁ x' y) x)
    (hr₂ : DifferentiableAt ℝ (fun x' ↦ r₂ x' y) x) :
    inputJac (fun x' y' ↦ r₁ x' y' - r₂ x' y') x y = inputJac r₁ x y - inputJac r₂ x y := by
  cases nonempty_fintype X; ext i j
  rw [inputJac_row, Matrix.sub_apply, inputJac_row, inputJac_row, ← Pi.sub_apply,
    ← coordGrad_sub ((differentiableAt_pi.mp hr₁) i) ((differentiableAt_pi.mp hr₂) i)]; rfl

theorem stateJac_add [Finite Y] [DecidableEq Y]
    {r₁ r₂ : (X → ℝ) → (Y → ℝ) → (Y → ℝ)} {x : X → ℝ} {y : Y → ℝ}
    (hr₁ : DifferentiableAt ℝ (fun y' ↦ r₁ x y') y)
    (hr₂ : DifferentiableAt ℝ (fun y' ↦ r₂ x y') y) :
    stateJac (fun x' y' ↦ r₁ x' y' + r₂ x' y') x y = stateJac r₁ x y + stateJac r₂ x y := by
  cases nonempty_fintype Y; ext i j
  rw [stateJac_eq_coordJacobian, Matrix.add_apply, stateJac_eq_coordJacobian,
    stateJac_eq_coordJacobian, coordJacobian_row, coordJacobian_row, coordJacobian_row,
    ← Pi.add_apply,
    ← coordGrad_add ((differentiableAt_pi.mp hr₁) i) ((differentiableAt_pi.mp hr₂) i)]; rfl

theorem stateJac_sub [Finite Y] [DecidableEq Y]
    {r₁ r₂ : (X → ℝ) → (Y → ℝ) → (Y → ℝ)} {x : X → ℝ} {y : Y → ℝ}
    (hr₁ : DifferentiableAt ℝ (fun y' ↦ r₁ x y') y)
    (hr₂ : DifferentiableAt ℝ (fun y' ↦ r₂ x y') y) :
    stateJac (fun x' y' ↦ r₁ x' y' - r₂ x' y') x y = stateJac r₁ x y - stateJac r₂ x y := by
  cases nonempty_fintype Y; ext i j
  rw [stateJac_eq_coordJacobian, Matrix.sub_apply, stateJac_eq_coordJacobian,
    stateJac_eq_coordJacobian, coordJacobian_row, coordJacobian_row, coordJacobian_row,
    ← Pi.sub_apply,
    ← coordGrad_sub ((differentiableAt_pi.mp hr₁) i) ((differentiableAt_pi.mp hr₂) i)]; rfl

private lemma differentiableAt_uncurry_flip [Finite X] [Finite Y] {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f : (X → ℝ) → (Y → ℝ) → Z} {x : X → ℝ} {y : Y → ℝ}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (x, y)) :
    DifferentiableAt ℝ (Function.uncurry (flip f)) (y, x) := by
  cases nonempty_fintype X; cases nonempty_fintype Y
  have heq : Function.uncurry (flip f) = Function.uncurry f ∘ Prod.swap := rfl
  rw [heq]
  exact DifferentiableAt.comp (y, x) hf (differentiableAt_snd.prodMk differentiableAt_fst)

/-- Total coordinate Jacobian chain rule `d(r(x, y(x)))/dx = ∂r/∂x + (∂r/∂y)(dy/dx)`. -/
theorem coordJacobian_residual_comp [Finite X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {r : (X → ℝ) → (Y → ℝ) → (Y → ℝ)} {y : (X → ℝ) → (Y → ℝ)} {x : X → ℝ}
    (hr : DifferentiableAt ℝ (Function.uncurry r) (x, y x)) (hy : DifferentiableAt ℝ y x) :
    coordJacobian (fun x' ↦ r x' (y x')) x =
      inputJac r x (y x) + stateJac r x (y x) * coordJacobian y x := by
  rw [inputJac_def, stateJac_def]
  exact coordJacobian_comp_stateMap (differentiableAt_uncurry_flip hr) hy

/-- **Total Residual Chain Rule** (Eq. (2)): along any differentiable state map
`y` solving `r x' (y x') = 0` near `x`, `∂r/∂x + (∂r/∂y)(dy/dx) = 0`. -/
theorem jacobian_residual_chain_rule [Finite X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {r : (X → ℝ) → (Y → ℝ) → (Y → ℝ)} {y : (X → ℝ) → (Y → ℝ)} {x : X → ℝ}
    (hr_ev : ∀ᶠ x' in 𝓝 x, r x' (y x') = 0)
    (hr : DifferentiableAt ℝ (Function.uncurry r) (x, y x)) (hy : DifferentiableAt ℝ y x) :
    inputJac r x (y x) + stateJac r x (y x) * coordJacobian y x = 0 := by
  rw [← coordJacobian_residual_comp hr hy, coordJacobian_congr hr_ev, coordJacobian_const]

/-- **Implicit State Jacobian Formula** (Eq. (3)): along any differentiable
branch `y` solving `r x' (y x') = 0` near `x` with invertible state Jacobian `stateJac r x (y x)`,
`dy/dx = -(∂r/∂y)⁻¹ (∂r/∂x)`. -/
theorem coordJacobian_eq_neg_inv_stateJac_mul_inputJac
    [Finite X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {r : (X → ℝ) → (Y → ℝ) → (Y → ℝ)} {y : (X → ℝ) → (Y → ℝ)} {x : X → ℝ}
    (hr_ev : ∀ᶠ x' in 𝓝 x, r x' (y x') = 0)
    (hr : DifferentiableAt ℝ (Function.uncurry r) (x, y x)) (hy : DifferentiableAt ℝ y x)
    (hJ : IsUnit (stateJac r x (y x))) :
    coordJacobian y x = -(stateJac r x (y x))⁻¹ * inputJac r x (y x) := by
  have hJ' : IsUnit (AdjointSensitivity.partialJacX (flip r) (y x) x) := by rwa [← stateJac_def]
  rw [AdjointSensitivity.coordJacobian_eq_sensitivityMatrix hr_ev
    (differentiableAt_uncurry_flip hr) hy hJ',
    AdjointSensitivity.sensitivityMatrix_def, ← stateJac_def, ← inputJac_def]

/-- **Smooth Implicit State Branch Theorem**: given a $C^n$ (`n ≠ 0`) residual `r(x, y) = 0` on an
open set `Ω` with `(x₀, y₀) ∈ Ω`, `r x₀ y₀ = 0`, and invertible `stateJac r x₀ y₀`, there exist
open neighborhoods `U` of `x₀` and `V ⊆ Ω` of `(x₀, y₀)` and a $C^n$ implicit state branch `yMap`
on `U` uniquely parametrizing the solutions of `r x y = 0` in `V`. -/
theorem exists_implicitStateBranch [Fintype X] [Fintype Y] [DecidableEq Y]
    {r : (X → ℝ) → (Y → ℝ) → (Y → ℝ)} {Ω : Set ((X → ℝ) × (Y → ℝ))} {n : ℕ∞ω}
    {x₀ : X → ℝ} {y₀ : Y → ℝ}
    (hΩ : IsOpen Ω) (hr : ContDiffOn ℝ n (Function.uncurry r) Ω) (hn : n ≠ 0)
    (hmem : (x₀, y₀) ∈ Ω) (hzero : r x₀ y₀ = 0) (hJ : IsUnit (stateJac r x₀ y₀)) :
    ∃ (U : Set (X → ℝ)) (V : Set ((X → ℝ) × (Y → ℝ))) (yMap : (X → ℝ) → (Y → ℝ)),
      IsOpen U ∧ IsOpen V ∧ (x₀, y₀) ∈ V ∧ V ⊆ Ω ∧ x₀ ∈ U ∧ yMap x₀ = y₀ ∧
      ContDiffOn ℝ n yMap U ∧
      (∀ x ∈ U, (x, yMap x) ∈ V ∧ r x (yMap x) = 0 ∧ IsUnit (stateJac r x (yMap x))) ∧
      (∀ x y, (x, y) ∈ V → (r x y = 0 ↔ x ∈ U ∧ y = yMap x)) := by
  have hΩ' : IsOpen (Prod.swap ⁻¹' Ω) := hΩ.preimage continuous_swap
  have hr' : ContDiffOn ℝ n (Function.uncurry (flip r)) (Prod.swap ⁻¹' Ω) :=
    hr.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn fun _ hp ↦ hp
  have hJ' : IsUnit (AdjointSensitivity.partialJacX (flip r) y₀ x₀) := by rwa [← stateJac_def]
  obtain ⟨U, V', yMap, hU, hV', hy₀x₀, hV'Ω, hx₀U, hy₀, hcd, hbranch, huniq⟩ :=
    AdjointSensitivity.exists_implicitStateMap hΩ' hr' hn hmem hzero hJ'
  refine ⟨U, Prod.swap ⁻¹' V', yMap, hU, hV'.preimage continuous_swap, hy₀x₀,
    fun p hp ↦ hV'Ω hp, hx₀U, hy₀, hcd, fun x hx ↦ ?_, fun x y hxy ↦ huniq y x hxy⟩
  obtain ⟨hmemV, hz, hunit⟩ := hbranch x hx
  rw [← stateJac_def] at hunit
  exact ⟨hmemV, hz, hunit⟩

end PartialJacobians

/-! ### 2. Forward Mode Implicit Algorithmic Differentiation -/

section ForwardMode

variable {X Y : Type*}

/-- Forward-mode right-hand side `b = -(∂r/∂x) ẋ` (Eq. (6)). -/
noncomputable def jvpRhs [Fintype X] [DecidableEq X]
    (r : (X → ℝ) → (Y → ℝ) → (Y → ℝ)) (x : X → ℝ) (y : Y → ℝ) (xdot : X → ℝ) : Y → ℝ :=
  -(inputJac r x y *ᵥ xdot)

lemma jvpRhs_def [Fintype X] [DecidableEq X]
    (r : (X → ℝ) → (Y → ℝ) → (Y → ℝ)) (x : X → ℝ) (y : Y → ℝ) (xdot : X → ℝ) :
    jvpRhs r x y xdot = -(inputJac r x y *ᵥ xdot) := rfl

@[simp, grind =] lemma jvpRhs_apply [Fintype X] [DecidableEq X]
    (r : (X → ℝ) → (Y → ℝ) → (Y → ℝ)) (x : X → ℝ) (y : Y → ℝ) (xdot : X → ℝ) (j : Y) :
    jvpRhs r x y xdot j = -(inputJac r x y *ᵥ xdot) j := rfl

@[simp] theorem jvpRhs_zero [Fintype X] [DecidableEq X]
    (r : (X → ℝ) → (Y → ℝ) → (Y → ℝ)) (x : X → ℝ) (y : Y → ℝ) :
    jvpRhs r x y 0 = 0 := by rw [jvpRhs_def, Matrix.mulVec_zero, neg_zero]

/-- Matrix-free single forward pass for `jvpRhs`: `b = -Df_y(x)(ẋ)` without forming `∂r/∂x`. -/
theorem jvpRhs_eq_neg_fderiv [Fintype X] [Finite Y] [DecidableEq X]
    {r : (X → ℝ) → (Y → ℝ) → (Y → ℝ)} {x : X → ℝ} {y : Y → ℝ}
    (hr : DifferentiableAt ℝ (fun x' ↦ r x' y) x) (xdot : X → ℝ) :
    jvpRhs r x y xdot = -fderiv ℝ (fun x' ↦ r x' y) x xdot := by
  rw [jvpRhs_def, inputJac_eq_coordJacobian, coordJacobian_mulVec hr]

/-- Dual-seed forward directional pass with initial seed `-ẋ`: `b = Df_y(x)(-ẋ)`. -/
theorem jvpRhs_eq_fderiv_neg [Fintype X] [Finite Y] [DecidableEq X]
    {r : (X → ℝ) → (Y → ℝ) → (Y → ℝ)} {x : X → ℝ} {y : Y → ℝ}
    (hr : DifferentiableAt ℝ (fun x' ↦ r x' y) x) (xdot : X → ℝ) :
    jvpRhs r x y xdot = fderiv ℝ (fun x' ↦ r x' y) x (-xdot) := by
  rw [jvpRhs_eq_neg_fderiv hr, map_neg]

/-- Weighted column-sum expansion `b = ∑ i, (-ẋ i) • (∂r/∂x_i)` (Eq. (7)). -/
theorem jvpRhs_eq_sum_cols [Fintype X] [DecidableEq X]
    (r : (X → ℝ) → (Y → ℝ) → (Y → ℝ)) (x : X → ℝ) (y : Y → ℝ) (xdot : X → ℝ) :
    jvpRhs r x y xdot = ∑ i : X, (-xdot i) • (fun j ↦ inputJac r x y j i) := by
  ext j; simp [jvpRhs_apply, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

/-- Forward-mode implicit AD linear equation `(∂r/∂y) ẏ = b` (Eq. (8)). -/
def IsForwardAdjointTangent [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (r : (X → ℝ) → (Y → ℝ) → (Y → ℝ)) (x : X → ℝ) (y : Y → ℝ) (xdot : X → ℝ) (ydot : Y → ℝ) :
    Prop := stateJac r x y *ᵥ ydot = jvpRhs r x y xdot

@[simp, grind =] lemma isForwardAdjointTangent_iff
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (r : (X → ℝ) → (Y → ℝ) → (Y → ℝ)) (x : X → ℝ) (y : Y → ℝ) (xdot : X → ℝ) (ydot : Y → ℝ) :
    IsForwardAdjointTangent r x y xdot ydot ↔ stateJac r x y *ᵥ ydot = jvpRhs r x y xdot := Iff.rfl

/-- Equivalence between `IsForwardAdjointTangent` and `AdjointSensitivity.IsForwardTangent`. -/
theorem isForwardAdjointTangent_iff_isForwardTangent
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (r : (X → ℝ) → (Y → ℝ) → (Y → ℝ)) (x : X → ℝ) (y : Y → ℝ) (xdot : X → ℝ) (ydot : Y → ℝ) :
    IsForwardAdjointTangent r x y xdot ydot ↔
      AdjointSensitivity.IsForwardTangent (flip r) y x xdot ydot := by
  rw [isForwardAdjointTangent_iff, jvpRhs_def, isForwardTangent_iff, ← stateJac_def,
    ← inputJac_def, add_eq_zero_iff_eq_neg]

/-- Closed-form forward-mode implicit tangent `ẏ = (∂r/∂y)⁻¹ b`. -/
noncomputable def forwardAdjointTangent [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (r : (X → ℝ) → (Y → ℝ) → (Y → ℝ)) (x : X → ℝ) (y : Y → ℝ) (xdot : X → ℝ) : Y → ℝ :=
  (stateJac r x y)⁻¹ *ᵥ jvpRhs r x y xdot

lemma forwardAdjointTangent_def [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (r : (X → ℝ) → (Y → ℝ) → (Y → ℝ)) (x : X → ℝ) (y : Y → ℝ) (xdot : X → ℝ) :
    forwardAdjointTangent r x y xdot = (stateJac r x y)⁻¹ *ᵥ jvpRhs r x y xdot := rfl

@[simp, grind =] lemma forwardAdjointTangent_apply
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (r : (X → ℝ) → (Y → ℝ) → (Y → ℝ)) (x : X → ℝ) (y : Y → ℝ) (xdot : X → ℝ) (j : Y) :
    forwardAdjointTangent r x y xdot j = ((stateJac r x y)⁻¹ *ᵥ jvpRhs r x y xdot) j := rfl

theorem forwardAdjointTangent_eq_forwardTangent
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (r : (X → ℝ) → (Y → ℝ) → (Y → ℝ)) (x : X → ℝ) (y : Y → ℝ) (xdot : X → ℝ) :
    forwardAdjointTangent r x y xdot = AdjointSensitivity.forwardTangent (flip r) y x xdot := by
  rw [forwardAdjointTangent_def, jvpRhs_def, forwardTangent_def, sensitivityMatrix_def,
    ← stateJac_def, ← inputJac_def, Matrix.mulVec_neg, Matrix.neg_mul, Matrix.neg_mulVec,
    Matrix.mulVec_mulVec]

theorem isForwardAdjointTangent_forwardAdjointTangent
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {r : (X → ℝ) → (Y → ℝ) → (Y → ℝ)} {x : X → ℝ} {y : Y → ℝ}
    (hJ : IsUnit (stateJac r x y)) (xdot : X → ℝ) :
    IsForwardAdjointTangent r x y xdot (forwardAdjointTangent r x y xdot) := by
  have hJ' : IsUnit (AdjointSensitivity.partialJacX (flip r) y x) := by rwa [← stateJac_def]
  rw [isForwardAdjointTangent_iff_isForwardTangent, forwardAdjointTangent_eq_forwardTangent]
  exact isForwardTangent_forwardTangent hJ' xdot

theorem eq_forwardAdjointTangent_iff
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {r : (X → ℝ) → (Y → ℝ) → (Y → ℝ)} {x : X → ℝ} {y : Y → ℝ}
    {xdot : X → ℝ} {ydot : Y → ℝ} (hJ : IsUnit (stateJac r x y)) :
    ydot = forwardAdjointTangent r x y xdot ↔ IsForwardAdjointTangent r x y xdot ydot := by
  have hJ' : IsUnit (AdjointSensitivity.partialJacX (flip r) y x) := by rwa [← stateJac_def]
  rw [forwardAdjointTangent_eq_forwardTangent, forwardTangent_def,
    isForwardAdjointTangent_iff_isForwardTangent]
  exact eq_sensitivityMatrix_mulVec_iff_isForwardTangent hJ'

/-- Unique solvability of the forward-mode implicit linear system when `stateJac r x y` is
invertible. -/
theorem existsUnique_isForwardAdjointTangent
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {r : (X → ℝ) → (Y → ℝ) → (Y → ℝ)} {x : X → ℝ} {y : Y → ℝ}
    (hJ : IsUnit (stateJac r x y)) (xdot : X → ℝ) :
    ∃! ydot : Y → ℝ, IsForwardAdjointTangent r x y xdot ydot :=
  ⟨forwardAdjointTangent r x y xdot, isForwardAdjointTangent_forwardAdjointTangent hJ xdot,
    fun _ hydot ↦ (eq_forwardAdjointTangent_iff hJ).mpr hydot⟩

/-- Along any differentiable branch `y` solving `r x' (y x') = 0` near `x`, the directional
derivative `fderiv ℝ y x xdot` satisfies the forward tangent equation (Eq. (5)). -/
theorem isForwardAdjointTangent_fderiv_implicit
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {r : (X → ℝ) → (Y → ℝ) → (Y → ℝ)} {y : (X → ℝ) → (Y → ℝ)} {x xdot : X → ℝ}
    (hr_ev : ∀ᶠ x' in 𝓝 x, r x' (y x') = 0)
    (hr : DifferentiableAt ℝ (Function.uncurry r) (x, y x)) (hy : DifferentiableAt ℝ y x) :
    IsForwardAdjointTangent r x (y x) xdot (fderiv ℝ y x xdot) := by
  have hchain := congr_arg (· *ᵥ xdot) (jacobian_residual_chain_rule hr_ev hr hy)
  rw [Matrix.add_mulVec, Matrix.zero_mulVec, ← Matrix.mulVec_mulVec, coordJacobian_mulVec hy,
    add_comm] at hchain
  rw [isForwardAdjointTangent_iff, jvpRhs_def]
  exact eq_neg_of_add_eq_zero_left hchain

/-- Implicit JVP in matrix form `(dy/dx) ẋ = forwardAdjointTangent r x (y x) ẋ` (Eq. (4)). -/
theorem coordJacobian_mulVec_eq_forwardAdjointTangent
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {r : (X → ℝ) → (Y → ℝ) → (Y → ℝ)} {y : (X → ℝ) → (Y → ℝ)} {x : X → ℝ}
    (hr_ev : ∀ᶠ x' in 𝓝 x, r x' (y x') = 0)
    (hr : DifferentiableAt ℝ (Function.uncurry r) (x, y x)) (hy : DifferentiableAt ℝ y x)
    (hJ : IsUnit (stateJac r x (y x))) (xdot : X → ℝ) :
    coordJacobian y x *ᵥ xdot = forwardAdjointTangent r x (y x) xdot := by
  rw [coordJacobian_mulVec hy, eq_forwardAdjointTangent_iff hJ]
  exact isForwardAdjointTangent_fderiv_implicit hr_ev hr hy

/-- Implicit JVP in Fréchet form `Df(y)(x)(ẋ) = forwardAdjointTangent r x (y x) ẋ` (Eq. (4)). -/
theorem fderiv_implicit_eq_forwardAdjointTangent
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {r : (X → ℝ) → (Y → ℝ) → (Y → ℝ)} {y : (X → ℝ) → (Y → ℝ)} {x : X → ℝ}
    (hr_ev : ∀ᶠ x' in 𝓝 x, r x' (y x') = 0)
    (hr : DifferentiableAt ℝ (Function.uncurry r) (x, y x)) (hy : DifferentiableAt ℝ y x)
    (hJ : IsUnit (stateJac r x (y x))) (xdot : X → ℝ) :
    fderiv ℝ y x xdot = forwardAdjointTangent r x (y x) xdot := by
  rw [← coordJacobian_mulVec hy]
  exact coordJacobian_mulVec_eq_forwardAdjointTangent hr_ev hr hy hJ xdot

/-- Combined matrix-vector and Fréchet JVP identities along a differentiable implicit branch `y`
(Eq. (4)). -/
theorem jvp_implicit_eq_forwardAdjointTangent
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {r : (X → ℝ) → (Y → ℝ) → (Y → ℝ)} {y : (X → ℝ) → (Y → ℝ)} {x : X → ℝ}
    (hr_ev : ∀ᶠ x' in 𝓝 x, r x' (y x') = 0)
    (hr : DifferentiableAt ℝ (Function.uncurry r) (x, y x)) (hy : DifferentiableAt ℝ y x)
    (hJ : IsUnit (stateJac r x (y x))) (xdot : X → ℝ) :
    coordJacobian y x *ᵥ xdot = forwardAdjointTangent r x (y x) xdot ∧
      fderiv ℝ y x xdot = forwardAdjointTangent r x (y x) xdot :=
  ⟨coordJacobian_mulVec_eq_forwardAdjointTangent hr_ev hr hy hJ xdot,
    fderiv_implicit_eq_forwardAdjointTangent hr_ev hr hy hJ xdot⟩

end ForwardMode

/-! ### 3. Reverse Mode Implicit Algorithmic Differentiation -/

section ReverseMode

variable {X Y : Type*}

/-- Reverse-mode implicit adjoint linear equation `(∂r/∂y)ᵀ λ = ȳ` (Eq. (12)). -/
def IsReverseAdjoint [Fintype Y] [DecidableEq Y]
    (r : (X → ℝ) → (Y → ℝ) → (Y → ℝ)) (x : X → ℝ) (y ybar lam : Y → ℝ) : Prop :=
  (stateJac r x y)ᵀ *ᵥ lam = ybar

@[simp, grind =] lemma isReverseAdjoint_iff [Fintype Y] [DecidableEq Y]
    (r : (X → ℝ) → (Y → ℝ) → (Y → ℝ)) (x : X → ℝ) (y ybar lam : Y → ℝ) :
    IsReverseAdjoint r x y ybar lam ↔ (stateJac r x y)ᵀ *ᵥ lam = ybar := Iff.rfl

/-- Closed-form reverse-mode adjoint multiplier `λ = ((∂r/∂y)ᵀ)⁻¹ ȳ`. -/
noncomputable def reverseAdjoint [Fintype Y] [DecidableEq Y]
    (r : (X → ℝ) → (Y → ℝ) → (Y → ℝ)) (x : X → ℝ) (y ybar : Y → ℝ) : Y → ℝ :=
  ((stateJac r x y)ᵀ)⁻¹ *ᵥ ybar

lemma reverseAdjoint_def [Fintype Y] [DecidableEq Y]
    (r : (X → ℝ) → (Y → ℝ) → (Y → ℝ)) (x : X → ℝ) (y ybar : Y → ℝ) :
    reverseAdjoint r x y ybar = ((stateJac r x y)ᵀ)⁻¹ *ᵥ ybar := rfl

@[simp, grind =] lemma reverseAdjoint_apply [Fintype Y] [DecidableEq Y]
    (r : (X → ℝ) → (Y → ℝ) → (Y → ℝ)) (x : X → ℝ) (y ybar : Y → ℝ) (j : Y) :
    reverseAdjoint r x y ybar j = (((stateJac r x y)ᵀ)⁻¹ *ᵥ ybar) j := rfl

theorem isReverseAdjoint_reverseAdjoint [Fintype Y] [DecidableEq Y]
    {r : (X → ℝ) → (Y → ℝ) → (Y → ℝ)} {x : X → ℝ} {y : Y → ℝ}
    (hJ : IsUnit (stateJac r x y)) (ybar : Y → ℝ) :
    IsReverseAdjoint r x y ybar (reverseAdjoint r x y ybar) := by
  have hdet : IsUnit ((stateJac r x y)ᵀ).det := by
    rw [Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det _).mp hJ
  rw [isReverseAdjoint_iff, reverseAdjoint_def, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

theorem eq_reverseAdjoint_iff [Fintype Y] [DecidableEq Y]
    {r : (X → ℝ) → (Y → ℝ) → (Y → ℝ)} {x : X → ℝ} {y ybar lam : Y → ℝ}
    (hJ : IsUnit (stateJac r x y)) :
    lam = reverseAdjoint r x y ybar ↔ IsReverseAdjoint r x y ybar lam := by
  refine ⟨fun h ↦ h ▸ isReverseAdjoint_reverseAdjoint hJ ybar, fun hlam ↦ ?_⟩
  have hdet : IsUnit ((stateJac r x y)ᵀ).det := by
    rw [Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det _).mp hJ
  calc
    lam = (1 : Matrix Y Y ℝ) *ᵥ lam := (Matrix.one_mulVec _).symm
    _ = (((stateJac r x y)ᵀ)⁻¹ * (stateJac r x y)ᵀ) *ᵥ lam := by
      rw [Matrix.nonsing_inv_mul _ hdet]
    _ = ((stateJac r x y)ᵀ)⁻¹ *ᵥ ((stateJac r x y)ᵀ *ᵥ lam) := (Matrix.mulVec_mulVec _ _ _).symm
    _ = reverseAdjoint r x y ybar := by rw [hlam, reverseAdjoint_def]

/-- Unique solvability of the reverse-mode adjoint linear system when `stateJac r x y` is
invertible. -/
theorem existsUnique_isReverseAdjoint [Fintype Y] [DecidableEq Y]
    {r : (X → ℝ) → (Y → ℝ) → (Y → ℝ)} {x : X → ℝ} {y : Y → ℝ}
    (hJ : IsUnit (stateJac r x y)) (ybar : Y → ℝ) :
    ∃! lam : Y → ℝ, IsReverseAdjoint r x y ybar lam :=
  ⟨reverseAdjoint r x y ybar, isReverseAdjoint_reverseAdjoint hJ ybar,
    fun _ hlam ↦ (eq_reverseAdjoint_iff hJ).mpr hlam⟩

/-- Sign-convention equivalence between `IsReverseAdjoint` with `ȳ = ∂ξ/∂y` and
`AdjointSensitivity.IsFirstOrderAdjoint` evaluated at `-λ`. -/
theorem isFirstOrderAdjoint_flip_neg_iff [Fintype Y] [DecidableEq Y]
    (ξ : (X → ℝ) → (Y → ℝ) → ℝ) (r : (X → ℝ) → (Y → ℝ) → (Y → ℝ)) (x : X → ℝ) (y lam : Y → ℝ) :
    AdjointSensitivity.IsFirstOrderAdjoint (flip ξ) (flip r) y x (-lam) ↔
      IsReverseAdjoint r x y (partialGradU ξ x y) lam := by
  have hgrad : partialGradX (flip ξ) y x = partialGradU ξ x y := by
    rw [partialGradX_def, partialGradU_def]; rfl
  rw [isFirstOrderAdjoint_iff, isReverseAdjoint_iff, ← stateJac_def, hgrad, Matrix.mulVec_neg,
    neg_inj]

/-- If `λ` solves `(∂r/∂y)ᵀ λ = ∂ξ/∂y`, then `-λ` satisfies `IsFirstOrderAdjoint` on `flip`. -/
theorem IsReverseAdjoint.isFirstOrderAdjoint_neg [Fintype Y] [DecidableEq Y]
    {ξ : (X → ℝ) → (Y → ℝ) → ℝ} {r : (X → ℝ) → (Y → ℝ) → (Y → ℝ)} {x : X → ℝ} {y lam : Y → ℝ}
    (h : IsReverseAdjoint r x y (partialGradU ξ x y) lam) :
    AdjointSensitivity.IsFirstOrderAdjoint (flip ξ) (flip r) y x (-lam) :=
  (isFirstOrderAdjoint_flip_neg_iff ξ r x y lam).mpr h

/-- Under invertible `stateJac r x y`, any `λ` solving `IsReverseAdjoint r x y (∂ξ/∂y) λ` satisfies
`-λ = AdjointSensitivity.firstOrderAdjoint (flip ξ) (flip r) y x`. -/
theorem IsReverseAdjoint.neg_eq_firstOrderAdjoint [Fintype Y] [DecidableEq Y]
    {ξ : (X → ℝ) → (Y → ℝ) → ℝ} {r : (X → ℝ) → (Y → ℝ) → (Y → ℝ)} {x : X → ℝ} {y lam : Y → ℝ}
    (h : IsReverseAdjoint r x y (partialGradU ξ x y) lam) (hJ : IsUnit (stateJac r x y)) :
    -lam = AdjointSensitivity.firstOrderAdjoint (flip ξ) (flip r) y x := by
  have hJ' : IsUnit (AdjointSensitivity.partialJacX (flip r) y x) := by rwa [← stateJac_def]
  exact (eq_firstOrderAdjoint_iff_isFirstOrderAdjoint hJ').mpr h.isFirstOrderAdjoint_neg

/-- Reverse-mode vector-Jacobian product `x̄ = -(∂r/∂x)ᵀ λ` (Eq. (13)). -/
noncomputable def vjpInputGrad [Fintype Y] [DecidableEq X]
    (r : (X → ℝ) → (Y → ℝ) → (Y → ℝ)) (x : X → ℝ) (y lam : Y → ℝ) : X → ℝ :=
  -(inputJac r x y)ᵀ *ᵥ lam

lemma vjpInputGrad_def [Fintype Y] [DecidableEq X]
    (r : (X → ℝ) → (Y → ℝ) → (Y → ℝ)) (x : X → ℝ) (y lam : Y → ℝ) :
    vjpInputGrad r x y lam = -(inputJac r x y)ᵀ *ᵥ lam := rfl

@[simp, grind =] lemma vjpInputGrad_apply [Fintype Y] [DecidableEq X]
    (r : (X → ℝ) → (Y → ℝ) → (Y → ℝ)) (x : X → ℝ) (y lam : Y → ℝ) (j : X) :
    vjpInputGrad r x y lam j = (-(inputJac r x y)ᵀ *ᵥ lam) j := rfl

@[simp] theorem vjpInputGrad_zero [Fintype Y] [DecidableEq X]
    (r : (X → ℝ) → (Y → ℝ) → (Y → ℝ)) (x : X → ℝ) (y : Y → ℝ) :
    vjpInputGrad r x y 0 = 0 := by rw [vjpInputGrad_def, Matrix.mulVec_zero]

/-- Row-covector form `x̄ᵀ = -λᵀ (∂r/∂x)` expressed via `Matrix.vecMul` (Eq. (13)). -/
theorem vjpInputGrad_eq_neg_vecMul [Fintype Y] [DecidableEq X]
    (r : (X → ℝ) → (Y → ℝ) → (Y → ℝ)) (x : X → ℝ) (y lam : Y → ℝ) :
    vjpInputGrad r x y lam = (-lam) ᵥ* inputJac r x y := by
  rw [vjpInputGrad_def, Matrix.neg_mulVec, Matrix.mulVec_transpose, Matrix.neg_vecMul]

/-- **Single-Pass Reverse Scalarization** (Section 2.1.2, line 156): the input VJP equals the
coordinate gradient of the scalar function `h(x') = -λ ⬝ᵥ r(x', y)` with `y` and `λ` held
constant. -/
theorem vjpInputGrad_eq_coordGrad_neg_dotProduct [Finite X] [Fintype Y] [DecidableEq X]
    {r : (X → ℝ) → (Y → ℝ) → (Y → ℝ)} {x : X → ℝ} {y : Y → ℝ}
    (hr : DifferentiableAt ℝ (fun x' ↦ r x' y) x) (lam : Y → ℝ) :
    vjpInputGrad r x y lam = coordGrad (fun x' ↦ -(lam ⬝ᵥ r x' y)) x := by
  have hcomm : (fun x' ↦ -(lam ⬝ᵥ r x' y)) = fun x' ↦ -(r x' y ⬝ᵥ lam) := by
    ext x'; rw [dotProduct_comm]
  rw [hcomm, coordGrad_neg, coordGrad_dotProduct_const hr lam, ← inputJac_eq_coordJacobian,
    vjpInputGrad_def, Matrix.neg_mulVec]

/-- Symmetric orientation of `vjpInputGrad_eq_coordGrad_neg_dotProduct` rewriting `coordGrad` of
`x' ↦ -(lam ⬝ᵥ r x' y)` to `vjpInputGrad r x y lam`. -/
theorem coordGrad_neg_dotProduct_eq_vjpInputGrad [Finite X] [Fintype Y] [DecidableEq X]
    {r : (X → ℝ) → (Y → ℝ) → (Y → ℝ)} {x : X → ℝ} {y : Y → ℝ}
    (hr : DifferentiableAt ℝ (fun x' ↦ r x' y) x) (lam : Y → ℝ) :
    coordGrad (fun x' ↦ -(lam ⬝ᵥ r x' y)) x = vjpInputGrad r x y lam :=
  (vjpInputGrad_eq_coordGrad_neg_dotProduct hr lam).symm

/-- Weighted row-sum expansion `x̄ = ∑ i, (-λ i) • (∂r_i/∂x)` in terms of the rows of `inputJac`
(Eq. (14)). -/
theorem vjpInputGrad_eq_sum_rows [Fintype Y] [DecidableEq X]
    (r : (X → ℝ) → (Y → ℝ) → (Y → ℝ)) (x : X → ℝ) (y lam : Y → ℝ) :
    vjpInputGrad r x y lam = ∑ i : Y, (-lam i) • inputJac r x y i := by
  ext j; simp [vjpInputGrad_apply, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

/-- Weighted row-sum expansion `x̄ = ∑ i, (-λ i) • ∇_x r_i(x, y)` in terms of component gradients
(Eq. (14)). -/
theorem vjpInputGrad_eq_sum_coordGrad [Fintype Y] [DecidableEq X]
    (r : (X → ℝ) → (Y → ℝ) → (Y → ℝ)) (x : X → ℝ) (y lam : Y → ℝ) :
    vjpInputGrad r x y lam = ∑ i : Y, (-lam i) • coordGrad (fun x' ↦ r x' y i) x := by
  simp_rw [← inputJac_row]; exact vjpInputGrad_eq_sum_rows r x y lam

/-- **Reverse-Mode Implicit VJP Theorem** (Eqs. (10)–(13)): along any differentiable branch `y`
solving `r x' (y x') = 0` near `x`, if `(∂r/∂y)ᵀ λ = ȳ`, then `(dy/dx)ᵀ ȳ = -(∂r/∂x)ᵀ λ`. -/
theorem transpose_coordJacobian_mulVec_eq_vjp
    [Finite X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {r : (X → ℝ) → (Y → ℝ) → (Y → ℝ)} {y : (X → ℝ) → (Y → ℝ)}
    {x : X → ℝ} {ybar lam : Y → ℝ}
    (hr_ev : ∀ᶠ x' in 𝓝 x, r x' (y x') = 0)
    (hr : DifferentiableAt ℝ (Function.uncurry r) (x, y x)) (hy : DifferentiableAt ℝ y x)
    (hlam : IsReverseAdjoint r x (y x) ybar lam) :
    (coordJacobian y x)ᵀ *ᵥ ybar = vjpInputGrad r x (y x) lam := by
  cases nonempty_fintype X
  rw [isReverseAdjoint_iff] at hlam
  have hid_jac : partialJacX (fun (y' : Y → ℝ) (_ : X → ℝ) ↦ y') (y x) x = 1 := by
    rw [← stateJac_snd x (y x), stateJac_def]; rfl
  have hξ : (partialJacX (flip r) (y x) x)ᵀ *ᵥ (-lam) =
      -(partialJacX (fun (y' : Y → ℝ) (_ : X → ℝ) ↦ y') (y x) x)ᵀ *ᵥ ybar := by
    rw [← stateJac_def, Matrix.mulVec_neg, hlam, hid_jac, Matrix.transpose_one, Matrix.neg_mulVec,
      Matrix.one_mulVec]
  have hred := AdjointSensitivity.transpose_coordJacobian_reduced_mulVec
    (r := fun (y' : Y → ℝ) (_ : X → ℝ) ↦ y') (g := flip r) (xMap := y) (u := x)
    (v := ybar) (ξ := -lam) hr_ev differentiable_fst.differentiableAt
    (differentiableAt_uncurry_flip hr) hy hξ
  have hconst : partialGradU (fun (y' : Y → ℝ) (_ : X → ℝ) ↦ y' ⬝ᵥ ybar) (y x) x = 0 := by
    rw [partialGradU_def, coordGrad_const]
  rw [hconst, zero_add, ← inputJac_def, Matrix.mulVec_neg] at hred
  rw [vjpInputGrad_def, Matrix.neg_mulVec]
  exact hred

/-- Closed-form reverse-mode implicit VJP evaluated at `reverseAdjoint r x (y x) ybar`
(Eq. (11)). -/
theorem transpose_coordJacobian_mulVec_eq_vjp_reverseAdjoint
    [Finite X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {r : (X → ℝ) → (Y → ℝ) → (Y → ℝ)} {y : (X → ℝ) → (Y → ℝ)} {x : X → ℝ}
    (hr_ev : ∀ᶠ x' in 𝓝 x, r x' (y x') = 0)
    (hr : DifferentiableAt ℝ (Function.uncurry r) (x, y x)) (hy : DifferentiableAt ℝ y x)
    (hJ : IsUnit (stateJac r x (y x))) (ybar : Y → ℝ) :
    (coordJacobian y x)ᵀ *ᵥ ybar =
      vjpInputGrad r x (y x) (reverseAdjoint r x (y x) ybar) :=
  transpose_coordJacobian_mulVec_eq_vjp hr_ev hr hy (isReverseAdjoint_reverseAdjoint hJ ybar)

/-- **Composite Scalar Objective Adjoint Gradient Rule**: for a differentiable objective
`ξ(x, y)` with both explicit `x`-dependence and implicit `y(x)`-dependence (`r x' (y x') = 0` near
`x`), if `(∂r/∂y)ᵀ λ = ∂ξ/∂y`, then `∇_x (ξ(x, y(x))) = ∂ξ/∂x - (∂r/∂x)ᵀ λ`. -/
theorem coordGrad_objective_of_isReverseAdjoint
    [Finite X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {ξ : (X → ℝ) → (Y → ℝ) → ℝ} {r : (X → ℝ) → (Y → ℝ) → (Y → ℝ)}
    {y : (X → ℝ) → (Y → ℝ)} {x : X → ℝ} {lam : Y → ℝ}
    (hr_ev : ∀ᶠ x' in 𝓝 x, r x' (y x') = 0)
    (hξ : DifferentiableAt ℝ (Function.uncurry ξ) (x, y x))
    (hr : DifferentiableAt ℝ (Function.uncurry r) (x, y x)) (hy : DifferentiableAt ℝ y x)
    (hlam : IsReverseAdjoint r x (y x) (partialGradU ξ x (y x)) lam) :
    coordGrad (fun x' ↦ ξ x' (y x')) x =
      partialGradX ξ x (y x) - (inputJac r x (y x))ᵀ *ᵥ lam := by
  have hgrad : partialGradU (flip ξ) (y x) x = partialGradX ξ x (y x) := by
    rw [partialGradU_def, partialGradX_def]; rfl
  have h := AdjointSensitivity.coordGrad_reduced_of_isFirstOrderAdjoint
    (c := flip ξ) (g := flip r) (xMap := y) (u := x) (lam := -lam)
    hr_ev (differentiableAt_uncurry_flip hξ) (differentiableAt_uncurry_flip hr) hy
    hlam.isFirstOrderAdjoint_neg
  rw [hgrad, ← inputJac_def, Matrix.mulVec_neg, ← sub_eq_add_neg] at h
  exact h

/-- Equivalent form of `coordGrad_objective_of_isReverseAdjoint` written via `vjpInputGrad`. -/
theorem coordGrad_objective_eq_add_vjpInputGrad
    [Finite X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {ξ : (X → ℝ) → (Y → ℝ) → ℝ} {r : (X → ℝ) → (Y → ℝ) → (Y → ℝ)}
    {y : (X → ℝ) → (Y → ℝ)} {x : X → ℝ} {lam : Y → ℝ}
    (hr_ev : ∀ᶠ x' in 𝓝 x, r x' (y x') = 0)
    (hξ : DifferentiableAt ℝ (Function.uncurry ξ) (x, y x))
    (hr : DifferentiableAt ℝ (Function.uncurry r) (x, y x)) (hy : DifferentiableAt ℝ y x)
    (hlam : IsReverseAdjoint r x (y x) (partialGradU ξ x (y x)) lam) :
    coordGrad (fun x' ↦ ξ x' (y x')) x =
      partialGradX ξ x (y x) + vjpInputGrad r x (y x) lam := by
  rw [coordGrad_objective_of_isReverseAdjoint hr_ev hξ hr hy hlam, vjpInputGrad_def,
    Matrix.neg_mulVec, sub_eq_add_neg]

end ReverseMode

/-! ### 4. Fixed-Point Problems -/

section FixedPoint

variable {X Y : Type*}

/-- Residual `r(x, y) = f(x, y) - y` associated with the fixed-point equation `y = f(x, y)`
(Eq. (16)). -/
def fixedPointResidual (f : (X → ℝ) → (Y → ℝ) → (Y → ℝ)) (x : X → ℝ) (y : Y → ℝ) : Y → ℝ :=
  f x y - y

lemma fixedPointResidual_def (f : (X → ℝ) → (Y → ℝ) → (Y → ℝ)) (x : X → ℝ) (y : Y → ℝ) :
    fixedPointResidual f x y = f x y - y := rfl

@[simp, grind =] lemma fixedPointResidual_apply
    (f : (X → ℝ) → (Y → ℝ) → (Y → ℝ)) (x : X → ℝ) (y : Y → ℝ) (j : Y) :
    fixedPointResidual f x y j = f x y j - y j := rfl

/-- Zero-residual equivalence `fixedPointResidual f x y = 0 ↔ f x y = y` (Eqs. (15)–(16)). -/
@[simp] theorem fixedPointResidual_eq_zero_iff
    (f : (X → ℝ) → (Y → ℝ) → (Y → ℝ)) (x : X → ℝ) (y : Y → ℝ) :
    fixedPointResidual f x y = 0 ↔ f x y = y := sub_eq_zero

/-- Input partial Jacobian of `fixedPointResidual f` equals `inputJac f` directly (Eq. (17)). -/
@[simp] theorem inputJac_fixedPointResidual [Finite X] [DecidableEq X]
    (f : (X → ℝ) → (Y → ℝ) → (Y → ℝ)) (x : X → ℝ) (y : Y → ℝ) :
    inputJac (fixedPointResidual f) x y = inputJac f x y := by
  cases nonempty_fintype X; ext i j
  rw [inputJac_apply, inputJac_apply]
  change fderiv ℝ (fun x' ↦ f x' y i - y i) x (Pi.single j 1) = _; rw [fderiv_sub_const]

/-- State partial Jacobian of `fixedPointResidual f` equals `stateJac f x y - 1` (Eq. (18)). -/
theorem stateJac_fixedPointResidual [Finite Y] [DecidableEq Y]
    {f : (X → ℝ) → (Y → ℝ) → (Y → ℝ)} {x : X → ℝ} {y : Y → ℝ}
    (hf : DifferentiableAt ℝ (fun y' ↦ f x y') y) :
    stateJac (fixedPointResidual f) x y = stateJac f x y - 1 := by
  rw [show fixedPointResidual f = fun x' y' ↦ f x' y' - y' from rfl,
    stateJac_sub hf differentiableAt_id, stateJac_snd]

@[simp] theorem jvpRhs_fixedPointResidual [Fintype X] [DecidableEq X]
    (f : (X → ℝ) → (Y → ℝ) → (Y → ℝ)) (x : X → ℝ) (y : Y → ℝ) (xdot : X → ℝ) :
    jvpRhs (fixedPointResidual f) x y xdot = jvpRhs f x y xdot := by
  rw [jvpRhs_def, jvpRhs_def, inputJac_fixedPointResidual]

@[simp] theorem vjpInputGrad_fixedPointResidual [Finite X] [Fintype Y] [DecidableEq X]
    (f : (X → ℝ) → (Y → ℝ) → (Y → ℝ)) (x : X → ℝ) (y lam : Y → ℝ) :
    vjpInputGrad (fixedPointResidual f) x y lam = vjpInputGrad f x y lam := by
  rw [vjpInputGrad_def, vjpInputGrad_def, inputJac_fixedPointResidual]

/-- Forward-mode tangent characterization for a fixed-point problem expressed directly in terms of
`f` without forming `fixedPointResidual f`. -/
theorem isForwardAdjointTangent_fixedPoint_iff
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {f : (X → ℝ) → (Y → ℝ) → (Y → ℝ)} {x : X → ℝ} {y : Y → ℝ}
    (hf : DifferentiableAt ℝ (fun y' ↦ f x y') y) (xdot : X → ℝ) (ydot : Y → ℝ) :
    IsForwardAdjointTangent (fixedPointResidual f) x y xdot ydot ↔
      (stateJac f x y - 1) *ᵥ ydot = jvpRhs f x y xdot := by
  rw [isForwardAdjointTangent_iff, stateJac_fixedPointResidual hf, jvpRhs_fixedPointResidual]

/-- Reverse-mode adjoint characterization for a fixed-point problem expressed directly in terms of
`f` without forming `fixedPointResidual f`. -/
theorem isReverseAdjoint_fixedPoint_iff [Fintype Y] [DecidableEq Y]
    {f : (X → ℝ) → (Y → ℝ) → (Y → ℝ)} {x : X → ℝ} {y : Y → ℝ}
    (hf : DifferentiableAt ℝ (fun y' ↦ f x y') y) (ybar lam : Y → ℝ) :
    IsReverseAdjoint (fixedPointResidual f) x y ybar lam ↔
      (stateJac f x y - 1)ᵀ *ᵥ lam = ybar := by
  rw [isReverseAdjoint_iff, stateJac_fixedPointResidual hf]

/-- Implicit Jacobian formula along a differentiable fixed-point branch solving `f x' (y x') = y x'`
near `x`. -/
theorem coordJacobian_fixedPoint_eq [Finite X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {f : (X → ℝ) → (Y → ℝ) → (Y → ℝ)} {y : (X → ℝ) → (Y → ℝ)} {x : X → ℝ}
    (hf_ev : ∀ᶠ x' in 𝓝 x, f x' (y x') = y x')
    (hf : DifferentiableAt ℝ (Function.uncurry f) (x, y x)) (hy : DifferentiableAt ℝ y x)
    (hJ : IsUnit (stateJac f x (y x) - 1)) :
    coordJacobian y x = -(stateJac f x (y x) - 1)⁻¹ * inputJac f x (y x) := by
  cases nonempty_fintype X
  have hr_ev : ∀ᶠ x' in 𝓝 x, fixedPointResidual f x' (y x') = 0 :=
    hf_ev.mono fun x' hx' ↦ (fixedPointResidual_eq_zero_iff f x' (y x')).mpr hx'
  have hr : DifferentiableAt ℝ (Function.uncurry (fixedPointResidual f)) (x, y x) :=
    hf.sub differentiableAt_snd
  have hfY : DifferentiableAt ℝ (fun y' ↦ f x y') (y x) :=
    DifferentiableAt.comp (g := Function.uncurry f) (y x) hf
      ((differentiableAt_const x).prodMk differentiableAt_id)
  have hJ' : IsUnit (stateJac (fixedPointResidual f) x (y x)) := by
    rwa [stateJac_fixedPointResidual hfY]
  rw [coordJacobian_eq_neg_inv_stateJac_mul_inputJac hr_ev hr hy hJ',
    stateJac_fixedPointResidual hfY, inputJac_fixedPointResidual]

end FixedPoint

/-! ### 5. Non-Vacuity and Non-Tautology Witnesses on `Fin 2 → ℝ` -/

section Witnesses

/-- Concrete nonlinear residual on `Fin 2 → ℝ` with components `r₀(x, y) = y₀² - x₀` and
`r₁(x, y) = y₁ + y₀ - x₁`. -/
def nonlinearResidualFin2 (x y : Fin 2 → ℝ) : Fin 2 → ℝ :=
  Pi.single 0 ((y 0) ^ 2 - x 0) + Pi.single 1 (y 1 + y 0 - x 1)

lemma nonlinearResidualFin2_def (x y : Fin 2 → ℝ) :
    nonlinearResidualFin2 x y =
      Pi.single 0 ((y 0) ^ 2 - x 0) + Pi.single 1 (y 1 + y 0 - x 1) := rfl

@[simp, grind =] lemma nonlinearResidualFin2_apply_zero (x y : Fin 2 → ℝ) :
    nonlinearResidualFin2 x y 0 = (y 0) ^ 2 - x 0 := by simp [nonlinearResidualFin2_def]

@[simp, grind =] lemma nonlinearResidualFin2_apply_one (x y : Fin 2 → ℝ) :
    nonlinearResidualFin2 x y 1 = y 1 + y 0 - x 1 := by simp [nonlinearResidualFin2_def]

private def baseInputFin2 : Fin 2 → ℝ := Pi.single 0 4 + Pi.single 1 3
private def baseStateFin2 : Fin 2 → ℝ := Pi.single 0 2 + Pi.single 1 1

private lemma nonlinearResidualFin2_base_eq_zero :
    nonlinearResidualFin2 baseInputFin2 baseStateFin2 = 0 := by
  rw [funext_iff, Fin.forall_fin_two]
  refine ⟨?_, ?_⟩ <;> norm_num [baseInputFin2, baseStateFin2, Pi.single_apply]

private lemma contDiff_uncurry_nonlinearResidualFin2 :
    ContDiff ℝ ∞ (Function.uncurry nonlinearResidualFin2) := by
  let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
  let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
  rw [contDiff_pi, Fin.forall_fin_two]
  refine ⟨?_, ?_⟩
  · change ContDiff ℝ ∞ fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ nonlinearResidualFin2 p.1 p.2 0
    simp only [nonlinearResidualFin2_apply_zero]
    exact ((p0.contDiff.comp contDiff_snd).pow 2).sub (p0.contDiff.comp contDiff_fst)
  · change ContDiff ℝ ∞ fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ nonlinearResidualFin2 p.1 p.2 1
    simp only [nonlinearResidualFin2_apply_one]
    exact ((p1.contDiff.comp contDiff_snd).add (p0.contDiff.comp contDiff_snd)).sub
      (p1.contDiff.comp contDiff_fst)

private lemma inputJac_nonlinearResidualFin2 (x y : Fin 2 → ℝ) :
    inputJac nonlinearResidualFin2 x y = -1 := by
  have hp0 : HasFDerivAt (fun x' : Fin 2 → ℝ ↦ x' 0)
      (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)).hasFDerivAt
  have hp1 : HasFDerivAt (fun x' : Fin 2 → ℝ ↦ x' 1)
      (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)).hasFDerivAt
  have heq0 : (fun x' : Fin 2 → ℝ ↦ nonlinearResidualFin2 x' y 0) =
      fun x' ↦ (y 0) ^ 2 - x' 0 := by ext x'; exact nonlinearResidualFin2_apply_zero x' y
  have heq1 : (fun x' : Fin 2 → ℝ ↦ nonlinearResidualFin2 x' y 1) =
      fun x' ↦ y 1 + y 0 - x' 1 := by ext x'; exact nonlinearResidualFin2_apply_one x' y
  rw [← Matrix.ext_iff, Fin.forall_fin_two]
  refine ⟨Fin.forall_fin_two.mpr ?_, Fin.forall_fin_two.mpr ?_⟩
  · constructor <;>
      · rw [inputJac_apply, heq0, fderiv_const_sub, hp0.fderiv]
        norm_num [Matrix.one_apply, Pi.single_apply]
  · constructor <;>
      · rw [inputJac_apply, heq1, fderiv_const_sub, hp1.fderiv]
        norm_num [Matrix.one_apply, Pi.single_apply]

private lemma stateJac_nonlinearResidualFin2_base_apply :
    stateJac nonlinearResidualFin2 baseInputFin2 baseStateFin2 0 0 = 4 ∧
      stateJac nonlinearResidualFin2 baseInputFin2 baseStateFin2 0 1 = 0 ∧
      stateJac nonlinearResidualFin2 baseInputFin2 baseStateFin2 1 0 = 1 ∧
      stateJac nonlinearResidualFin2 baseInputFin2 baseStateFin2 1 1 = 1 := by
  have hp0 : HasFDerivAt (fun y' : Fin 2 → ℝ ↦ y' 0)
      (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)) baseStateFin2 :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)).hasFDerivAt
  have hp1 : HasFDerivAt (fun y' : Fin 2 → ℝ ↦ y' 1)
      (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)) baseStateFin2 :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)).hasFDerivAt
  have hf0 := (hp0.pow 2).sub_const (baseInputFin2 0)
  have hf1 := (hp1.fun_add hp0).sub_const (baseInputFin2 1)
  have heq0 : (fun y' : Fin 2 → ℝ ↦ nonlinearResidualFin2 baseInputFin2 y' 0) =
      fun y' ↦ (y' 0) ^ 2 - baseInputFin2 0 :=
    funext fun y' ↦ nonlinearResidualFin2_apply_zero baseInputFin2 y'
  have heq1 : (fun y' : Fin 2 → ℝ ↦ nonlinearResidualFin2 baseInputFin2 y' 1) =
      fun y' ↦ y' 1 + y' 0 - baseInputFin2 1 :=
    funext fun y' ↦ nonlinearResidualFin2_apply_one baseInputFin2 y'
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [stateJac_apply, heq0, hf0.fderiv]; norm_num [baseStateFin2, Pi.single_apply]
  · rw [stateJac_apply, heq0, hf0.fderiv]; norm_num [Pi.single_apply]
  · rw [stateJac_apply, heq1, hf1.fderiv]; norm_num [Pi.single_apply]
  · rw [stateJac_apply, heq1, hf1.fderiv]; norm_num [Pi.single_apply]

private lemma isUnit_stateJac_nonlinearResidualFin2_base :
    IsUnit (stateJac nonlinearResidualFin2 baseInputFin2 baseStateFin2) := by
  obtain ⟨h00, h01, h10, h11⟩ := stateJac_nonlinearResidualFin2_base_apply
  rw [isUnit_stateJac_iff_det_ne_zero, Matrix.det_fin_two, h00, h01, h10, h11]; norm_num

/-- Non-vacuity witness: `nonlinearResidualFin2` admits a smooth local implicit state branch around
`x₀ = (4, 3)`, `y₀ = (2, 1)` whose coordinate Jacobian at `x₀` has exact entries
`(1/4, 0; -1/4, 1)`. -/
theorem exists_implicitBranch_coordJacobian_nonlinear_fin2 :
    ∃ (U : Set (Fin 2 → ℝ)) (yMap : (Fin 2 → ℝ) → (Fin 2 → ℝ)),
      IsOpen U ∧ (Pi.single 0 4 + Pi.single 1 3) ∈ U ∧
      yMap (Pi.single 0 4 + Pi.single 1 3) = Pi.single 0 2 + Pi.single 1 1 ∧
      ContDiffOn ℝ ∞ yMap U ∧ (∀ x ∈ U, nonlinearResidualFin2 x (yMap x) = 0) ∧
      coordJacobian yMap (Pi.single 0 4 + Pi.single 1 3) =
        Matrix.of fun i j : Fin 2 ↦
          if i = 0 then (if j = 0 then (1 / 4 : ℝ) else 0)
          else (if j = 0 then (-1 / 4 : ℝ) else 1) := by
  obtain ⟨U, _, yMap, hU, _, _, _, hxU, hy0, hcd, hbranch, _⟩ :=
    exists_implicitStateBranch isOpen_univ contDiff_uncurry_nonlinearResidualFin2.contDiffOn
      (by simp) (Set.mem_univ (baseInputFin2, baseStateFin2))
      nonlinearResidualFin2_base_eq_zero isUnit_stateJac_nonlinearResidualFin2_base
  refine ⟨U, yMap, hU, hxU, hy0, hcd, fun x hx ↦ (hbranch x hx).2.1, ?_⟩
  have hr_ev : ∀ᶠ x' in 𝓝 baseInputFin2, nonlinearResidualFin2 x' (yMap x') = 0 :=
    Filter.Eventually.mono (hU.mem_nhds hxU) fun x hx ↦ (hbranch x hx).2.1
  have hr_diff : DifferentiableAt ℝ (Function.uncurry nonlinearResidualFin2)
      (baseInputFin2, yMap baseInputFin2) :=
    contDiff_uncurry_nonlinearResidualFin2.contDiffAt.differentiableAt (by simp)
  have hy_diff : DifferentiableAt ℝ yMap baseInputFin2 :=
    (hcd.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp)
  have hchain := jacobian_residual_chain_rule hr_ev hr_diff hy_diff
  rw [hy0, inputJac_nonlinearResidualFin2] at hchain
  obtain ⟨h00, h01, h10, h11⟩ := stateJac_nonlinearResidualFin2_base_apply
  have e00 := congr_arg (fun M ↦ M 0 0) hchain; have e01 := congr_arg (fun M ↦ M 0 1) hchain
  have e10 := congr_arg (fun M ↦ M 1 0) hchain; have e11 := congr_arg (fun M ↦ M 1 1) hchain
  simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.one_apply, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.zero_apply, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero,
    h00, h01, h10, h11] at e00 e01 e10 e11
  change coordJacobian yMap baseInputFin2 = _
  rw [← Matrix.ext_iff, Fin.forall_fin_two]
  simp only [Fin.forall_fin_two, Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Positive non-vacuity witness for `IsForwardAdjointTangent` on the nonlinear system
`nonlinearResidualFin2` at `x₀ = (4, 3)`, `y₀ = (2, 1)`. -/
theorem exists_isForwardAdjointTangent_nonlinear_fin2 :
    ∃ ydot : Fin 2 → ℝ,
      IsForwardAdjointTangent nonlinearResidualFin2
        (Pi.single 0 4 + Pi.single 1 3) (Pi.single 0 2 + Pi.single 1 1)
        (Pi.single 0 4 + Pi.single 1 4) ydot := by
  refine ⟨Pi.single 0 1 + Pi.single 1 3, ?_⟩
  obtain ⟨h00, h01, h10, h11⟩ := stateJac_nonlinearResidualFin2_base_apply
  rw [isForwardAdjointTangent_iff, jvpRhs_def, inputJac_nonlinearResidualFin2]
  change stateJac nonlinearResidualFin2 baseInputFin2 baseStateFin2 *ᵥ
      (Pi.single 0 1 + Pi.single 1 3) =
    -((-1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (Pi.single 0 4 + Pi.single 1 4))
  rw [funext_iff, Fin.forall_fin_two]
  refine ⟨?_, ?_⟩ <;>
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.neg_apply, Matrix.one_apply,
        Pi.neg_apply, Pi.add_apply, Pi.single_apply, Fin.isValue, ↓reduceIte, zero_ne_one,
        one_ne_zero, h00, h01, h10, h11]
      norm_num

/-- Negative non-tautology witness for `IsForwardAdjointTangent` on `nonlinearResidualFin2`. -/
theorem exists_not_isForwardAdjointTangent_nonlinear_fin2 :
    ∃ ydot : Fin 2 → ℝ,
      ¬ IsForwardAdjointTangent nonlinearResidualFin2
        (Pi.single 0 4 + Pi.single 1 3) (Pi.single 0 2 + Pi.single 1 1)
        (Pi.single 0 4 + Pi.single 1 4) ydot := by
  refine ⟨0, ?_⟩
  rw [isForwardAdjointTangent_iff, Matrix.mulVec_zero, jvpRhs_def, inputJac_nonlinearResidualFin2,
    Matrix.neg_mulVec, Matrix.one_mulVec, neg_neg]
  intro h; have h0 := congr_fun h 0; norm_num [Pi.single_apply] at h0

/-- Positive non-vacuity witness for `IsReverseAdjoint` on `nonlinearResidualFin2` at
`x₀ = (4, 3)`, `y₀ = (2, 1)`. -/
theorem exists_isReverseAdjoint_nonlinear_fin2 :
    ∃ lam : Fin 2 → ℝ,
      IsReverseAdjoint nonlinearResidualFin2
        (Pi.single 0 4 + Pi.single 1 3) (Pi.single 0 2 + Pi.single 1 1)
        (Pi.single 0 5 + Pi.single 1 1) lam := by
  refine ⟨Pi.single 0 1 + Pi.single 1 1, ?_⟩
  obtain ⟨h00, h01, h10, h11⟩ := stateJac_nonlinearResidualFin2_base_apply
  rw [isReverseAdjoint_iff]
  change (stateJac nonlinearResidualFin2 baseInputFin2 baseStateFin2)ᵀ *ᵥ
      (Pi.single 0 1 + Pi.single 1 1) = Pi.single 0 5 + Pi.single 1 1
  rw [funext_iff, Fin.forall_fin_two]
  refine ⟨?_, ?_⟩ <;>
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply,
        Pi.add_apply, Pi.single_apply, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero,
        h00, h01, h10, h11]
      norm_num

/-- Negative non-tautology witness for `IsReverseAdjoint` on `nonlinearResidualFin2`. -/
theorem exists_not_isReverseAdjoint_nonlinear_fin2 :
    ∃ lam : Fin 2 → ℝ,
      ¬ IsReverseAdjoint nonlinearResidualFin2
        (Pi.single 0 4 + Pi.single 1 3) (Pi.single 0 2 + Pi.single 1 1)
        (Pi.single 0 5 + Pi.single 1 1) lam := by
  refine ⟨0, ?_⟩
  rw [isReverseAdjoint_iff, Matrix.mulVec_zero]
  intro h; have h0 := congr_fun h 0; norm_num [Pi.single_apply] at h0

/-- Fixed-point non-vacuity witness: `f(x, y) = nonlinearResidualFin2 x y + y` has fixed point
`y₀ = (2, 1)` at `x₀ = (4, 3)` and forward tangent `ydot = (1, 3)` for `xdot = (4, 4)`. -/
theorem exists_isForwardAdjointTangent_fixedPoint_fin2 :
    let f : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x y ↦ nonlinearResidualFin2 x y + y
    f (Pi.single 0 4 + Pi.single 1 3) (Pi.single 0 2 + Pi.single 1 1) =
        Pi.single 0 2 + Pi.single 1 1 ∧
      ∃ ydot : Fin 2 → ℝ,
        IsForwardAdjointTangent (fixedPointResidual f)
          (Pi.single 0 4 + Pi.single 1 3) (Pi.single 0 2 + Pi.single 1 1)
          (Pi.single 0 4 + Pi.single 1 4) ydot := by
  intro f
  have hres : fixedPointResidual f = nonlinearResidualFin2 := by
    ext x y i; simp [f, fixedPointResidual_apply]
  refine ⟨?_, ?_⟩
  · rw [← fixedPointResidual_eq_zero_iff, hres]; exact nonlinearResidualFin2_base_eq_zero
  · rw [hres]; exact exists_isForwardAdjointTangent_nonlinear_fin2

end Witnesses

end Papers.arxiv_2306_15243
